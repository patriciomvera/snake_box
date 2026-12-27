import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s31348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 57349) (lf 57349)) (node (lf 1302559) (lf 9371810759746200797200) (lf 1302559) (lf 1302559)) (node (lf 69823216705567) (lf 9371954912317672259668) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810645) (lf 114359947362366) (lf 1810645) (lf 1810645))) (node (node (lf 40134926082057) (lf 3424597) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786647049) (lf 6862999530218191224862) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135164195684672269221896) (lf 122606687879206) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16443547845)) (node (node (lf 10671480967) (lf 734173610880778264) (lf 10671480967) (lf 10671480967)) (node (lf 12953460881) (lf 918844280247222312) (lf 12953460881) (lf 12953460881)) (node (lf 131405532717199) (lf 140752455139384) (lf 131405532717199) (lf 131405532717199)) (lf 16040943823)) (node (node (lf 99516071190661) (lf 13087752250) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957927) (lf 9371846809433940754486) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777863) (lf 87970325970956) (lf 1777863) (lf 1777863)) (lf 140754267570412))) (node (node (node (lf 1204363) (lf 3178801) (lf 1204363) (lf 1204363)) (node (lf 123705863954577) (lf 837753097467265048) (lf 123705863954577) (lf 123705863954577)) (node (lf 1153027619828400288) (lf 1004417075240370184) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1585320401457315920) (lf 792723698531827748) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 2885787659) (lf 3514795) (lf 2885787659) (lf 2885787659)) (node (lf 1532075) (lf 7822257243650597011486) (lf 1532075) (lf 1532075)) (node (lf 8560226109437932765320) (lf 1004396186398179364) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040911015)) (node (node (lf 10035244958226898321416) (lf 10940039198) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 133602945163411) (lf 1144037459110920232) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750395921) (lf 1071986468652433516) (lf 53331750395921) (lf 53331750395921)) (lf 7852564565)) (node (node (lf 3691241495) (lf 13826023502) (lf 3691241495) (lf 3691241495)) (node (lf 3825655849) (lf 7822320309438543102010) (lf 3825655849) (lf 3825655849)) (node (lf 729173) (lf 936826793187852302) (lf 729173) (lf 729173)) (lf 17249067233))) (node (node (node (lf 10000343173) (lf 3178813) (lf 10000343173) (lf 10000343173)) (node (lf 1351843) (lf 100065759117336) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 122604942245900) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 8560081975002093977638) (lf 1925349) (lf 1925349))) (node (node (lf 1140957195) (lf 3244399) (lf 1140957195) (lf 1140957195)) (node (lf 15906152589) (lf 819754091852234792) (lf 15906152589) (lf 15906152589)) (node (lf 59928820162629) (lf 1044957720237375526) (lf 59928820162629) (lf 59928820162629)) (lf 8255283307)) (node (node (lf 97317584773257) (lf 548904) (lf 97317584773257) (lf 97317584773257)) (node (lf 7852204085) (lf 7527136372163099492404) (lf 7852204085) (lf 7852204085)) (node (lf 1008921229322158224) (lf 1044923083607834632) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17114783975)) (node (node (lf 10330573028832560988168) (lf 6715299469142098378768) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717040857240) (lf 139650460008506) (lf 101717040857240) (lf 101717040857240)) (node (lf 1007709) (lf 9002839851673342902292) (lf 1007709) (lf 1007709)) (lf 3547567))) (node (node (node (lf 4765048839) (lf 3211591) (lf 4765048839) (lf 4765048839)) (node (lf 10847144912192639614982) (lf 8265096191712208519192) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893181639) (lf 1004417075643023374) (lf 13893181639) (lf 13893181639)) (node (lf 7852597349) (lf 1153035865225297962) (lf 7852597349) (lf 7852597349))) (node (node (lf 43432789811215) (lf 3219847) (lf 43432789811215) (lf 43432789811215)) (node (lf 96768433111182) (lf 12214255656) (lf 96768433111182) (lf 96768433111182)) (node (lf 130305886822541) (lf 122607358165040) (lf 130305886822541) (lf 130305886822541)) (lf 200118431940684)) (node (node (lf 12013723795) (lf 1008913531129298998) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 9371954894725486215220) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406084) (lf 7674674271766769500168) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523833451)) (node (node (lf 1269787) (lf 954842291477217296) (lf 1269787) (lf 1269787)) (node (lf 137451504287898) (lf 116561655005256) (lf 137451504287898) (lf 137451504287898)) (node (lf 1728667) (lf 140748629737510) (lf 1728667) (lf 1728667)) (lf 3473689)))) (node (node (node (node (lf 90119) (lf 3162407) (lf 90119) (lf 90119)) (node (lf 10551960982613777367054) (lf 113259361976336) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592305) (lf 1004384089891045384) (lf 4362592305) (lf 4362592305)) (node (lf 778319) (lf 1044949473497514064) (lf 778319) (lf 778319))) (node (node (lf 110511187370119) (lf 3424599) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112224777) (lf 7600869293167915466782) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614661) (lf 122607895838776) (lf 114912455614661) (lf 114912455614661)) (lf 7449944167)) (node (node (lf 7600770206283894702214) (lf 878304192119652376) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 92487031319406406334308386) (lf 13422362664) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8781650092566125297806) (lf 129757338239038) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 17114718415)) (node (node (lf 810731505810817156) (lf 12885426211) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107986675685277862) (lf 7822347328837284118582) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 2023635) (lf 6494001588452941152268) (lf 2023635) (lf 2023635)) (lf 140753864851676))) (node (node (node (lf 1597587) (lf 3162419) (lf 1597587) (lf 1597587)) (node (lf 123708011454617) (lf 10200875032) (lf 123708011454617) (lf 123708011454617)) (node (lf 1614019) (lf 1099000913752653832) (lf 1614019) (lf 1614019)) (node (lf 8302034753247350751392) (lf 8560118002699601379364) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 5033517067) (lf 3228003) (lf 5033517067) (lf 5033517067)) (node (lf 15772115115) (lf 105563719991326) (lf 15772115115) (lf 15772115115)) (node (lf 1663051) (lf 122606552858660) (lf 1663051) (lf 1663051)) (lf 7047274569)) (node (node (lf 10035389090457605734408) (lf 1144021518340046878) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8929061900174174208146) (lf 7822239241346715402292) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 114912858316945) (lf 6493884492663606050824) (lf 114912858316945) (lf 114912858316945)) (lf 16443662517)) (node (node (lf 12282175639) (lf 14228676692) (lf 12282175639) (lf 12282175639)) (node (lf 3825639465) (lf 8265060181606887161914) (lf 3825639465) (lf 3825639465)) (node (lf 6510288921) (lf 801728704534691860) (lf 6510288921) (lf 6510288921)) (lf 141304291655872))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 8264979098121896673304) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 1044957718492545036) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925351) (lf 8560118003799113007142) (lf 1925351) (lf 1925351))) (node (node (lf 9731940491) (lf 3195253) (lf 9731940491) (lf 9731940491)) (node (lf 129753781928076) (lf 918833285130780712) (lf 129753781928076) (lf 129753781928076)) (node (lf 100344237589254090412032012) (lf 1004399485335765034) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7181262891)) (node (node (lf 6493974569610265067656) (lf 900818892459933748) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 7852171301) (lf 9371810779537410097204) (lf 7852171301) (lf 7852171301)) (node (lf 1745107) (lf 7674584199774221926408) (lf 1745107) (lf 1745107)) (lf 7986913337)) (node (node (lf 101715631349909) (lf 711647908646338576) (lf 101715631349909) (lf 101715631349909)) (node (lf 4228341811) (lf 7822338327135587500096) (lf 4228341811) (lf 4228341811)) (node (lf 1007691) (lf 1153049057888632852) (lf 1007691) (lf 1007691)) (lf 3293449))) (node (node (node (lf 10134610055) (lf 3424585) (lf 10134610055) (lf 10134610055)) (node (lf 127005875298439) (lf 810734797835272222) (lf 127005875298439) (lf 127005875298439)) (node (lf 13893165191) (lf 140752454795278) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 1153022671622438962) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961593089371192508422) (lf 3408255) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 130853696225422) (lf 918836583665713192) (lf 130853696225422) (lf 130853696225422)) (node (lf 8707854109071898132620) (lf 1044957720908464176) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15906676941)) (node (node (lf 1677893651) (lf 13087719478) (lf 1677893651) (lf 1677893651)) (node (lf 1098977826827436180) (lf 7527109351664846848054) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002017000365523092) (lf 7674728314962298044424) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056427)) (node (node (lf 483355) (lf 6862999522521609830416) (lf 483355) (lf 483355)) (node (lf 532539) (lf 139651399532616) (lf 532539) (lf 532539)) (node (lf 9224371956932425629850) (lf 96767761170480) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391773)))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 1138821) (lf 1138821)) (node (lf 999887088878043286) (lf 139647641436176) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 106115288670369) (lf 1004393985495842824) (lf 106115288670369) (lf 106115288670369)) (node (lf 1827023) (lf 6272640672762163413028) (lf 1827023) (lf 1827023))) (node (node (lf 110511187435657) (lf 3391835) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728185999369) (lf 9371756724247253647390) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035269) (lf 127557510103144) (lf 128107132035269) (lf 128107132035269)) (lf 7449927751)) (node (node (lf 44531361898509) (lf 86864103235614) (lf 44531361898509) (lf 44531361898509)) (node (lf 102816619602099) (lf 1144026463994478632) (lf 102816619602099) (lf 102816619602099)) (node (lf 44535523156041) (lf 1062972120760156228) (lf 44535523156041) (lf 44535523156041)) (lf 7852679219)) (node (node (lf 954862087250813060) (lf 1144021520621748288) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1107986125593821334) (lf 9371900852629469298742) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826967) (lf 8560081960708442816524) (lf 1826967) (lf 1826967)) (lf 14093884496544365527102))) (node (node (node (lf 2483101701) (lf 3309875) (lf 2483101701) (lf 2483101701)) (node (lf 1008911880453079192) (lf 7379508360984463310872) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 46734412161093) (lf 122606285062156) (lf 46734412161093) (lf 46734412161093)) (node (lf 876645) (lf 8560226089090658467876) (lf 876645) (lf 876645))) (node (node (lf 13624254603) (lf 3211625) (lf 13624254603) (lf 13624254603)) (node (lf 11879669901) (lf 112160789856286) (lf 11879669901) (lf 11879669901)) (node (lf 13893214411) (lf 1071979317867429924) (lf 13893214411) (lf 13893214411)) (lf 7047028777)) (node (node (lf 88520417992841) (lf 107214866432040) (lf 88520417992841) (lf 88520417992841)) (node (lf 3557187621) (lf 7084387492795500675124) (lf 3557187621) (lf 3557187621)) (node (lf 123709085556937) (lf 7674485120582419595272) (lf 123709085556937) (lf 123709085556937)) (lf 134705544077493)) (node (node (lf 12282224791) (lf 1144037463741677664) (lf 12282224791) (lf 12282224791)) (node (lf 3825541145) (lf 8265069188806141919290) (lf 3825541145) (lf 3825541145)) (node (lf 15101272277) (lf 6789140490831622602772) (lf 15101272277) (lf 15101272277)) (lf 3219847))) (node (node (node (lf 13221798021) (lf 3506497) (lf 13221798021) (lf 13221798021)) (node (lf 10773348927598900822020) (lf 8265006119719660945432) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670170696942895236) (lf 122606285078542) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 8560226090190170095654) (lf 1990891) (lf 1990891))) (node (node (lf 13758505101) (lf 3375481) (lf 13758505101) (lf 13758505101)) (node (lf 16040468651) (lf 1144013269854748712) (lf 16040468651) (lf 16040468651)) (node (lf 114912724082885) (lf 1004410480452206634) (lf 114912724082885) (lf 114912724082885)) (lf 16040943819)) (node (node (lf 7674638256168252850312) (lf 12080021539) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 101716973740181) (lf 9371846808334429126708) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 6567788562548890320904) (lf 1744981) (lf 1744981)) (lf 1693418338862825560)) (node (node (lf 101715631349897) (lf 8264852992934283558928) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959840795) (lf 9371873836529263165504) (lf 3959840795) (lf 3959840795)) (node (lf 1827037) (lf 882795697656070180) (lf 1827037) (lf 1827037)) (lf 3440913))) (node (node (node (lf 13356032135) (lf 3391821) (lf 13356032135) (lf 13356032135)) (node (lf 22542605918217) (lf 900806791724859422) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 1004396185324437524) (lf 57729259987013) (lf 57729259987013)) (node (lf 6778560549) (lf 1153035865762168882) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731956871) (lf 79167521841168) (lf 9731956871) (lf 9731956871)) (node (lf 1369129474381381648) (lf 12482723880) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 61028197556295) (lf 140752455073840) (lf 61028197556295) (lf 61028197556295)) (lf 1957999)) (node (node (lf 5704458261) (lf 954870335869190202) (lf 5704458261) (lf 5704458261)) (node (lf 34638441930791) (lf 9371783759039157452854) (lf 34638441930791) (lf 34638441930791)) (node (lf 680007) (lf 9002947931467330224136) (lf 680007) (lf 680007)) (lf 17114816699)) (node (node (lf 12550660251) (lf 6863008529720864587792) (lf 12550660251) (lf 12550660251)) (node (lf 35738356244535) (lf 123158993305676) (lf 35738356244535) (lf 35738356244535)) (node (lf 794717) (lf 140749300826160) (lf 794717) (lf 794717)) (lf 3359007)))) (node (node (node (node (lf 1138823) (lf 3195179) (lf 1138823) (lf 1138823)) (node (lf 88521357598865) (lf 7084261376612771282968) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115221553312) (lf 122604673810440) (lf 106115221553312) (lf 106115221553312)) (node (lf 12986944728738600517712) (lf 8560036937906308562980) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 900803498022609030) (lf 3408225) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1342130966965346338) (lf 8264961087021922041886) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 128107668971721) (lf 134155385176180) (lf 128107668971721) (lf 128107668971721)) (lf 16577798375)) (node (node (lf 26939175837705) (lf 878307491057238046) (lf 26939175837705) (lf 26939175837705)) (node (lf 133603213615283) (lf 1008922871206674472) (lf 133603213615283) (lf 133603213615283)) (node (lf 44535523123217) (lf 1062977070374420584) (lf 44535523123217) (lf 44535523123217)) (lf 16846315699)) (node (node (lf 1677910023) (lf 13423370312) (lf 1677910023) (lf 1677910023)) (node (lf 35737953558569) (lf 7600923351756606799930) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798002143725928598) (lf 9002947933666353479692) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1153061709118619870))) (node (node (node (lf 2483200005) (lf 3506487) (lf 2483200005) (lf 2483200005)) (node (lf 303139) (lf 6863008534118911098904) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 1004399483322499084) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 765703200279183398) (lf 942187) (lf 942187))) (node (node (lf 11476885643) (lf 3244397) (lf 11476885643) (lf 11476885643)) (node (lf 15906201741) (lf 9371900839435329765406) (lf 15906201741) (lf 15906201741)) (node (lf 13893197963) (lf 1004399485067329574) (lf 13893197963) (lf 13893197963)) (lf 128108541542600)) (node (node (lf 114908697043081) (lf 116561319460904) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987412517) (lf 8264979113515059462196) (lf 64324987412517) (lf 64324987412517)) (node (lf 1008921229322191048) (lf 792721504474628104) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 974903)) (node (node (lf 31337759285257) (lf 17047249022) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719513) (lf 116560715481146) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272217) (lf 747678906165018644) (lf 15101272217) (lf 15101272217)) (lf 3285391))) (node (node (node (lf 2617319431) (lf 3227973) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 8265042148516679974936) (lf 1368103) (lf 1368103)) (node (lf 6912811079) (lf 1004399483456716814) (lf 6912811079) (lf 6912811079)) (node (lf 1990819) (lf 1153019372550635562) (lf 1990819) (lf 1990819))) (node (node (lf 17043571204107) (lf 3473785) (lf 17043571204107) (lf 17043571204107)) (node (lf 11476983951) (lf 918834384642424872) (lf 11476983951) (lf 11476983951)) (node (lf 114912724033677) (lf 1071979318270083114) (lf 114912724033677) (lf 114912724033677)) (lf 1941613)) (node (node (lf 3422740499) (lf 837769597188259894) (lf 3422740499) (lf 3422740499)) (node (lf 134702322573461) (lf 8265096207105371308084) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632852) (lf 7674638242969750470664) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1693418338057388088)) (node (node (lf 7969822190145161576596) (lf 819734300642836496) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 102816351084699) (lf 112163608428616) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827019) (lf 140748495519780) (lf 1827019) (lf 1827019)) (lf 3277077))) (node (node (node (lf 13745036271621) (lf 3440975) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727649128487) (lf 1008893184392364062) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874309) (lf 1004410478975811604) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 1044942872669356094) (lf 15638241445) (lf 15638241445))) (node (node (lf 13892722831) (lf 878304191582781456) (lf 13892722831) (lf 13892722831)) (node (lf 1369129474381381648) (lf 927847081589604392) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 100949364644900102929465358) (lf 122607895035960) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1648378493627318350)) (node (node (lf 83418980840614172431630340) (lf 1008913531397734458) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855638) (lf 105565330604086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 581655) (lf 738678309214519308) (lf 581655) (lf 581655)) (lf 17248985325)) (node (node (lf 221197) (lf 8264979093723850162192) (lf 221197) (lf 221197)) (node (lf 69823350956087) (lf 123159127523406) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305045) (lf 101165807681592) (lf 15101305045) (lf 15101305045)) (lf 3490079))))) (node (node (node (node (node (lf 90117) (lf 3260709) (lf 90117) (lf 90117)) (node (lf 10551960965571011592206) (lf 7822320286348798918672) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823216672799) (lf 139652204838996) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810637) (lf 127554087092286) (lf 1810637) (lf 1810637))) (node (node (lf 79791760605864921497911300) (lf 3473749) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128485) (lf 7084360459103108497438) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527523827993837576) (lf 122606956314666) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16443547813)) (node (node (lf 113810124955783) (lf 878288798956634136) (lf 113810124955783) (lf 113810124955783)) (node (lf 1466419) (lf 927851479636181032) (lf 1466419) (lf 1466419)) (node (lf 131405532684431) (lf 122608700391486) (lf 131405532684431) (lf 131405532684431)) (lf 140203773452495)) (node (node (lf 117108257235077) (lf 1144021520219095098) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957911) (lf 8265060179407863906358) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023641) (lf 936836692819181580) (lf 2023641) (lf 2023641)) (lf 140754267570396))) (node (node (node (lf 1335435) (lf 3211569) (lf 1335435) (lf 1335435)) (node (lf 123708011454623) (lf 864774695634141208) (lf 123708011454623) (lf 123708011454623)) (node (lf 565315) (lf 1044957718224109576) (lf 565315) (lf 565315)) (node (lf 141302345441441) (lf 8560081973902582349860) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1812062219) (lf 3539297) (lf 1812062219) (lf 1812062219)) (node (lf 1400971) (lf 102265185058846) (lf 1400971) (lf 1400971)) (node (lf 8560262138234951729288) (lf 1004399484933111844) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16577781927)) (node (node (lf 10035389073414974177288) (lf 10603749406) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 6863008549520194945170) (lf 17046683688) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750363153) (lf 1099008066416705644) (lf 53331750363153) (lf 53331750363153)) (lf 7852433461)) (node (node (lf 10268893331) (lf 1008922875703066708) (lf 10268893331) (lf 10268893331)) (node (lf 3825655833) (lf 8265042167208377647162) (lf 3825655833) (lf 3825655833)) (node (lf 5973385241) (lf 738678309751390228) (lf 5973385241) (lf 5973385241)) (lf 17249067201))) (node (node (node (lf 11074084997) (lf 3195197) (lf 11074084997) (lf 11074084997)) (node (lf 1368227) (lf 9371765728147973521432) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 1004410478438940684) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 6789203551122010554406) (lf 1990885) (lf 1990885))) (node (node (lf 1140957189) (lf 3285391) (lf 1140957189) (lf 1140957189)) (node (lf 96768433094796) (lf 837768490630152232) (lf 96768433094796) (lf 96768433094796)) (node (lf 59929625501773) (lf 1062972118746890278) (lf 59929625501773) (lf 59929625501773)) (lf 7315742763)) (node (node (lf 114909770817673) (lf 1597480) (lf 114909770817673) (lf 114909770817673)) (node (lf 31339638464533) (lf 7600923348458071916596) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008921229187940496) (lf 140748226887688) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17114783927)) (node (node (lf 10330573028832560971784) (lf 6862873421732043227152) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105565532897432) (lf 7527172407557188288576) (lf 105565532897432) (lf 105565532897432)) (node (lf 761883) (lf 1044916484390240276) (lf 761883) (lf 761883)) (lf 3383707))) (node (node (node (lf 9597689991) (lf 3342663) (lf 9597689991) (lf 9597689991)) (node (lf 12282290311) (lf 116558433779736) (lf 12282290311) (lf 12282290311)) (node (lf 15503794375) (lf 1044957718626762766) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 8560090987698906873904) (lf 7047258181) (lf 7047258181))) (node (node (lf 43432789794827) (lf 3416479) (lf 43432789794827) (lf 43432789794827)) (node (lf 130853696258214) (lf 1144014369366392872) (lf 130853696258214) (lf 130853696258214)) (node (lf 8707854109071898132676) (lf 950367285326413872) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906726093)) (node (node (lf 12013756563) (lf 12214255651) (lf 12013756563) (lf 12013756563)) (node (lf 828761849185206420) (lf 139650057355316) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8117540287063797563540) (lf 936823494652968968) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8523833403)) (node (node (lf 253979) (lf 1008885487810969616) (lf 253979) (lf 253979)) (node (lf 137451504222362) (lf 9371900862525073948744) (lf 137451504222362) (lf 137451504222362)) (node (lf 2056395) (lf 882798996190953514) (lf 2056395) (lf 2056395)) (lf 3490073)))) (node (node (node (node (lf 155655) (lf 3211559) (lf 155655) (lf 155655)) (node (lf 86441664369572064459407374) (lf 116557896908816) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356228145) (lf 116009215262728) (lf 35738356228145) (lf 35738356228145)) (node (lf 1040479) (lf 140751448309840) (lf 1040479) (lf 1040479))) (node (node (lf 84122371432581) (lf 3490135) (lf 84122371432581) (lf 84122371432581)) (node (lf 31339370061833) (lf 7822230222052832739358) (lf 31339370061833) (lf 31339370061833)) (node (lf 128106595147973) (lf 14966587454) (lf 128106595147973) (lf 128106595147973)) (lf 7047274567)) (node (node (lf 1187857) (lf 1008913529116033048) (lf 1187857) (lf 1187857)) (node (lf 92487031301390908245950482) (lf 954875276826345512) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8781650092566125265038) (lf 130856849883198) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1144045712696983758)) (node (node (lf 954846693886673028) (lf 12886237248) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107986675685277846) (lf 113261912113206) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1728663) (lf 747674508118507532) (lf 1728663) (lf 1728663)) (lf 2089087))) (node (node (node (lf 7158066364012550996100) (lf 3195187) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123708011454609) (lf 1143997876691861528) (lf 123708011454609) (lf 123708011454609)) (node (lf 1630403) (lf 140752454746120) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005191840) (lf 9002839860469435924516) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 9597722763) (lf 3260771) (lf 9597722763) (lf 9597722763)) (node (lf 12550758539) (lf 9371810767442782191646) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 1004417077119418404) (lf 5302231115) (lf 5302231115)) (lf 7047274537)) (node (node (lf 79724190736521) (lf 102258474024995) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929061901273685835922) (lf 8264961099116549947444) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085573321) (lf 7674476113383164837896) (lf 123709085573321) (lf 123709085573321)) (lf 16443547861)) (node (node (lf 10671546515) (lf 15033720928) (lf 10671546515) (lf 10671546515)) (node (lf 3825639449) (lf 112162668904506) (lf 3825639449) (lf 3825639449)) (node (lf 729161) (lf 936836693356052500) (lf 729161) (lf 729161)) (lf 3162371))) (node (node (node (lf 13221601413) (lf 3375425) (lf 13221601413) (lf 13221601413)) (node (lf 10773132748219717271556) (lf 102264782405656) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8412670172896167502018) (lf 1071979316256817164) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 1153022670817132582) (lf 1990887) (lf 1990887))) (node (node (lf 112709673787531) (lf 3228021) (lf 112709673787531) (lf 112709673787531)) (node (lf 129754184581260) (lf 954862082686615592) (lf 129754184581260) (lf 129754184581260)) (node (lf 100344827939109294114947084) (lf 1004400584847409194) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040960235)) (node (node (lf 7674566190327676371080) (lf 900827139937992756) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7852171285) (lf 7822320306140008218676) (lf 7852171285) (lf 7852171285)) (node (lf 1728707) (lf 8560027915313891016712) (lf 1728707) (lf 1728707)) (lf 7986815033)) (node (node (lf 101715094446217) (lf 6641539514444890226704) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228341803) (lf 112163071557696) (lf 4228341803) (lf 4228341803)) (node (lf 614427) (lf 792723705108496420) (lf 614427) (lf 614427)) (lf 3244301))) (node (node (node (lf 11208351879) (lf 3457353) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981061849222) (lf 819741997224230942) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503777927) (lf 116009215361044) (lf 15503777927) (lf 15503777927)) (node (lf 7315693605) (lf 1044932977064656946) (lf 7315693605) (lf 7315693605))) (node (node (lf 87420906365067) (lf 3441023) (lf 87420906365067) (lf 87420906365067)) (node (lf 130853293572238) (lf 927843783054671912) (lf 130853293572238) (lf 130853293572238)) (node (lf 8707854107422429315212) (lf 1062972119417978928) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1941733)) (node (node (lf 5704425491) (lf 878307492936286266) (lf 5704425491) (lf 5704425491)) (node (lf 1098979476296204436) (lf 7822257256844736544822) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 729159) (lf 8560226073697495678984) (lf 729159) (lf 729159)) (lf 2056379)) (node (node (lf 3959676955) (lf 8264952072126085890064) (lf 3959676955) (lf 3959676955)) (node (lf 483381) (lf 113263388508236) (lf 483381) (lf 483381)) (node (lf 1810525) (lf 882802294725836848) (lf 1810525) (lf 1810525)) (lf 3440925)))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 1204357) (lf 1204357)) (node (lf 999887088878043278) (lf 711652306692849688) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 141300197695665) (lf 1004396184519131144) (lf 141300197695665) (lf 141300197695665)) (node (lf 2089183) (lf 6494001601647080685604) (lf 2089183) (lf 2089183))) (node (node (lf 684626317392527492) (lf 3539291) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 89464347826477860678582280) (lf 6863008537417445982238) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912455598217) (lf 127558315409512) (lf 114912455598217) (lf 114912455598217)) (lf 7449927719)) (node (node (lf 26939175854089) (lf 107212987236382) (lf 26939175854089) (lf 26939175854089)) (node (lf 100617462112403) (lf 1008919572671741992) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750412365) (lf 1099000917779185732) (lf 53331750412365) (lf 53331750412365)) (lf 8255332403)) (node (node (lf 1237015) (lf 1008916280780783688) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 123157516910646) (lf 1515577) (lf 1515577)) (node (lf 2023623) (lf 936825693676224524) (lf 2023623) (lf 2023623)) (lf 14093884494345342271550))) (node (node (node (lf 4630585349) (lf 3326259) (lf 4630585349) (lf 4630585349)) (node (lf 1008911880453079184) (lf 8264952076524132401176) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 46734143692805) (lf 1004392886252634124) (lf 46734143692805) (lf 46734143692805)) (node (lf 942181) (lf 1153035864822644772) (lf 942181) (lf 942181))) (node (node (lf 10403045515) (lf 3342697) (lf 10403045515) (lf 10403045515)) (node (lf 15906250923) (lf 113260301500446) (lf 15906250923) (lf 15906250923)) (node (lf 15772262603) (lf 1099000915631702052) (lf 15772262603) (lf 15772262603)) (lf 13282128667113555558440)) (node (node (lf 114908697059465) (lf 105564055535656) (lf 114908697059465) (lf 114908697059465)) (node (lf 3557187605) (lf 7527109350565335220276) (lf 3557187605) (lf 3557187605)) (node (lf 114912724066449) (lf 720657313366704136) (lf 114912724066449) (lf 114912724066449)) (lf 1103514964915290292)) (node (node (lf 12282159239) (lf 17046683683) (lf 12282159239) (lf 12282159239)) (node (lf 94298575369917379513745432) (lf 113262180548666) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14564368585) (lf 9002749779680795328532) (lf 14564368585) (lf 14564368585)) (lf 3227907))) (node (node (node (lf 7231862348606289805445) (lf 3522881) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148056197) (lf 105563317338136) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172895966150788) (lf 1004392886386851854) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 1153035864956862502) (lf 1925315) (lf 1925315))) (node (node (lf 13758472325) (lf 3408249) (lf 13758472325) (lf 13758472325)) (node (lf 11879637135) (lf 837769590141796392) (lf 11879637135) (lf 11879637135)) (node (lf 130305886871749) (lf 1004417077522071594) (lf 130305886871749) (lf 130305886871749)) (lf 16040943787)) (node (node (lf 7674638256168252833928) (lf 12080930868) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 134702591025331) (lf 112162266251316) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135043605) (lf 7674593206973476683784) (lf 64327135043605) (lf 64327135043605)) (lf 1693418338862825528)) (node (node (lf 119309428007049) (lf 86871082516496) (lf 119309428007049) (lf 119309428007049)) (node (lf 8254873651) (lf 116561118134336) (lf 8254873651) (lf 8254873651)) (node (lf 1810635) (lf 936838893184614436) (lf 1810635) (lf 1810635)) (lf 3457297))) (node (node (node (lf 7305658333200028598407) (lf 3440973) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 918821190502776862) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 1004399483859370004) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709733) (lf 1153049059901898802) (lf 15906709733) (lf 15906709733))) (node (node (lf 113809185431687) (lf 79169333821456) (lf 113809185431687) (lf 113809185431687)) (node (lf 167130062790696) (lf 1144016568389681192) (lf 167130062790696) (lf 167130062790696)) (node (lf 61028197556239) (lf 122607492382770) (lf 61028197556239) (lf 61028197556239)) (lf 69826438324303)) (node (node (lf 46732801155093) (lf 1008908577555300387) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638307680295) (lf 7379562420672666271798) (lf 34638307680295) (lf 34638307680295)) (node (lf 778311) (lf 1153035862943596552) (lf 778311) (lf 778311)) (lf 16846315707)) (node (node (lf 12550627475) (lf 8264961079325340647440) (lf 12550627475) (lf 12550627475)) (node (lf 35738356244511) (lf 9371954907919625748556) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820749) (lf 936846589766008882) (lf 6241820749) (lf 6241820749)) (lf 3408159)))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 1204359) (lf 1204359)) (node (lf 106113677910169) (lf 86871619387416) (lf 106113677910169) (lf 106113677910169)) (node (lf 140750441873584) (lf 936823494854443016) (lf 140750441873584) (lf 140750441873584)) (node (lf 12986944728738600517712) (lf 1153012775078117412) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 900803498022609028) (lf 3440993) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1342130965958639626) (lf 100066161770526) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 128107132035209) (lf 17181179987) (lf 128107132035209) (lf 128107132035209)) (lf 15638257863)) (node (node (lf 44531361882121) (lf 1008895937332641822) (lf 44531361882121) (lf 44531361882121)) (node (lf 133602810945683) (lf 14227767336) (lf 133602810945683) (lf 133602810945683)) (node (lf 53331750412305) (lf 1071984269629177960) (lf 53331750412305) (lf 53331750412305)) (lf 9224480056519836713138)) (node (node (lf 3691192343) (lf 13691805772) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558553) (lf 7822284280641524072506) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777753) (lf 1153035863212032012) (lf 1777753) (lf 1777753)) (lf 1153061709118554334))) (node (node (node (lf 4630683653) (lf 3522871) (lf 4630683653) (lf 4630683653)) (node (lf 319523) (lf 7084369463003828371480) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 1004400582834143244) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942147) (lf 7231889380094826070054) (lf 942147) (lf 942147))) (node (node (lf 13624500363) (lf 3260781) (lf 13624500363) (lf 13624500363)) (node (lf 11879620749) (lf 123155906297886) (lf 11879620749) (lf 11879620749)) (node (lf 8634004080183119200394) (lf 1004403883113906214) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15638249672)) (node (node (lf 97317584773261) (lf 123158389325864) (lf 97317584773261) (lf 97317584773261)) (node (lf 64324987412501) (lf 102266661453876) (lf 64324987412501) (lf 64324987412501)) (node (lf 8265082710607389065360) (lf 828750301493657608) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 8523800631)) (node (node (lf 10330428896601853558792) (lf 5829855753602429288464) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288703129) (lf 9371900854828492554298) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564270233) (lf 765693304674533396) (lf 14564270233) (lf 14564270233)) (lf 3293443))) (node (node (node (lf 1543626759) (lf 3260741) (lf 1543626759) (lf 1543626759)) (node (lf 10846928731713944436742) (lf 109961363914776) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 6912860231) (lf 1004403881503293454) (lf 6912860231) (lf 6912860231)) (node (lf 8929278100447367282850) (lf 1044928579018145834) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 43431850270731) (lf 3506553) (lf 43431850270731) (lf 43431850270731)) (node (lf 16040419495) (lf 927841584031383592) (lf 16040419495) (lf 16040419495)) (node (lf 130306155323533) (lf 1099000916034355242) (lf 130306155323533) (lf 130306155323533)) (lf 200118431989860)) (node (node (lf 82814444134824463330082835) (lf 878304194132918326) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973625493) (lf 116560312827956) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771093) (lf 8560081958509419560968) (lf 134704738771093) (lf 134704738771093)) (lf 1693417238545760312)) (node (node (lf 7969822186296669536392) (lf 837748699420753936) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 138001260109995) (lf 8265069196502723313736) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056415) (lf 792724804620124198) (lf 2056415) (lf 2056415)) (lf 3375385))) (node (node (node (lf 22541666230281) (lf 3457359) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999399) (lf 10603528222) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120437257) (lf 1044957719029415956) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 1153049061915164752) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671480971) (lf 9663963152) (lf 10671480971) (lf 10671480971)) (node (lf 1581233) (lf 1008911876090232872) (lf 1581233) (lf 1581233)) (node (lf 100949364644900102929432590) (lf 1004417078461595704) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1648386740300103758)) (node (node (lf 99516071190675) (lf 12482723875) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104703966975552176150) (lf 9371810780636921724982) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 974871) (lf 747685508469276684) (lf 974871) (lf 974871)) (lf 17248985309)) (node (node (lf 172045) (lf 102264245534736) (lf 172045) (lf 172045)) (node (lf 69823350956063) (lf 9371954909019137376334) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305037) (lf 882806692772347960) (lf 15101305037) (lf 15101305037)) (lf 3522847))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 155653) (lf 155653)) (node (lf 10551960982613777399830) (lf 109960827043856) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 139653010145376) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 17181179966) (lf 1826911) (lf 1826911))) (node (node (lf 84122371432583) (lf 3539285) (lf 84122371432583) (lf 84122371432583)) (node (lf 31338833158153) (lf 7379508364282998194206) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485877768) (lf 122607358967856) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15369543845)) (node (node (lf 13892706439) (lf 107212584583192) (lf 13892706439) (lf 13892706439)) (node (lf 32439284441139) (lf 954873077803057192) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092566125297862) (lf 122609505796158) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17114718439)) (node (node (lf 117110136316053) (lf 954870336271843392) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669491) (lf 112162400469046) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777815) (lf 1044923083876270092) (lf 1777815) (lf 1777815)) (lf 140754267504860))) (node (node (node (lf 1597579) (lf 3244337) (lf 1597579) (lf 1597579)) (node (lf 106113677861009) (lf 954846689523728408) (lf 106113677861009) (lf 106113677861009)) (node (lf 581699) (lf 1062972116733624328) (lf 581699) (lf 581699)) (node (lf 141302345375905) (lf 8560090981101837107236) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 2885804043) (lf 3162467) (lf 2885804043) (lf 2885804043)) (node (lf 1925291) (lf 9371783745845017919518) (lf 1925291) (lf 1925291)) (node (lf 8560262142083443769480) (lf 1004400584444756004) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15503777959)) (node (node (lf 10035389090457605750796) (lf 13087522846) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8929061901273753084066) (lf 6863008549512073887796) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 114912858317001) (lf 720652915320127496) (lf 114912858317001) (lf 114912858317001)) (lf 13724904574675183108148)) (node (node (lf 10671562903) (lf 1008922877850550356) (lf 10671562903) (lf 10671562903)) (node (lf 4362543157) (lf 109963645616186) (lf 4362543157) (lf 4362543157)) (node (lf 6510288969) (lf 747685509006147604) (lf 6510288969) (lf 6510288969)) (lf 141304358772929))) (node (node (node (lf 13221568645) (lf 3244349) (lf 13221568645) (lf 13221568645)) (node (lf 1400995) (lf 7084387477402337886232) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 936825693877698572) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 801731997298212902) (lf 1876163) (lf 1876163))) (node (node (lf 5167521805) (lf 3482023) (lf 5167521805) (lf 5167521805)) (node (lf 129754184630436) (lf 864790088797028392) (lf 129754184630436) (lf 129754184630436)) (node (lf 59928551661581) (lf 1071979318001647654) (lf 59928551661581) (lf 59928551661581)) (lf 8255299691)) (node (node (lf 114910844559497) (lf 139651063988264) (lf 114910844559497) (lf 114910844559497)) (node (lf 64325255864357) (lf 7822284277342989189172) (lf 64325255864357) (lf 64325255864357)) (node (lf 696403) (lf 6125057697579801018376) (lf 696403) (lf 696403)) (lf 16577781943)) (node (node (lf 101715094462601) (lf 7822104113566684741648) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565532881048) (lf 109964048269376) (lf 105565532881048) (lf 105565532881048)) (node (lf 680011) (lf 140747420975124) (lf 680011) (lf 680011)) (lf 3178761))) (node (node (node (lf 11208302727) (lf 3375433) (lf 11208302727) (lf 11208302727)) (node (lf 15503646887) (lf 123155503644696) (lf 15503646887) (lf 15503646887)) (node (lf 13490512007) (lf 1062972117136277518) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 8560118009296671146032) (lf 7047258149) (lf 7047258149))) (node (node (lf 43432789794823) (lf 3359103) (lf 43432789794823) (lf 43432789794823)) (node (lf 1071953479747289230) (lf 864793387331960872) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8117504253868195217548) (lf 1004410480854859824) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1941739)) (node (node (lf 7748434236364146507923) (lf 12215148598) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319140) (lf 7084387493895012302902) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9003002018649834406036) (lf 1044909887320473608) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2089211)) (node (node (lf 221203) (lf 9664004112) (lf 221203) (lf 221203)) (node (lf 1126002723126591642) (lf 123158724870216) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1663131) (lf 140748898172970) (lf 1663131) (lf 1663131)) (lf 3522841)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521357615247) (lf 123154966773776) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362543153) (lf 122606285029384) (lf 4362543153) (lf 4362543153)) (node (lf 778271) (lf 1099005863165591656) (lf 778271) (lf 778271))) (node (node (lf 110510650499205) (lf 3539287) (lf 110510650499205) (lf 110510650499205)) (node (lf 57728186064937) (lf 8264952079822667284510) (lf 57728186064937) (lf 57728186064937)) (node (lf 110514274869385) (lf 122608701145156) (lf 110514274869385) (lf 110514274869385)) (lf 7047274535)) (node (node (lf 9346855575561) (lf 10939990040) (lf 9346855575561) (lf 9346855575561)) (node (lf 92487031319405306755432466) (lf 1008918473160097832) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8781650092016033906830) (lf 134155384815678) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1990771)) (node (node (lf 954862087250813074) (lf 12885450816) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9076626847213796245654) (lf 8265096208204882935862) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827015) (lf 8560036924712169029644) (lf 1827015) (lf 1827015)) (lf 14093884496544902529118))) (node (node (node (lf 1089541) (lf 3227955) (lf 1089541) (lf 1089541)) (node (lf 864779649745617040) (lf 6862999526919656341528) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1663171) (lf 1004380791624548364) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005126304) (lf 1044925280483262500) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 10403029131) (lf 3309923) (lf 10403029131) (lf 10403029131)) (node (lf 15772115115) (lf 109961766567966) (lf 15772115115) (lf 15772115115)) (node (lf 7181279307) (lf 1044957720103157796) (lf 7181279307) (lf 7181279307)) (lf 7047258185)) (node (node (lf 88520417992845) (lf 102265520603176) (lf 88520417992845) (lf 88520417992845)) (node (lf 1482805) (lf 100067638165556) (lf 1482805) (lf 1482805)) (node (lf 114912858284177) (lf 8559919828922833928200) (lf 114912858284177) (lf 114912858284177)) (lf 16443547829)) (node (node (lf 12282159251) (lf 15033983072) (lf 12282159251) (lf 12282159251)) (node (lf 4362543145) (lf 9371864826031473524794) (lf 4362543145) (lf 4362543145)) (node (lf 5973286937) (lf 1044923084413141012) (lf 5973286937) (lf 5973286937)) (lf 3187075))) (node (node (node (lf 11074183301) (lf 3408193) (lf 11074183301) (lf 11074183301)) (node (lf 10773348927599102173218) (lf 9371783742546483036184) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 7822338331541218279556) (lf 1099000914021089292) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 1044926379994890278) (lf 1892547) (lf 1892547))) (node (node (lf 13758472331) (lf 3277173) (lf 13758472331) (lf 13758472331)) (node (lf 11879669927) (lf 1008905279020367912) (lf 11879669927) (lf 11879669927)) (node (lf 100344827939107644646129676) (lf 1004403883382341674) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 15906726059)) (node (node (lf 7674638247921714299016) (lf 954870335466537012) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 64324987297813) (lf 8265042163909842763828) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990867) (lf 1153011673687425032) (lf 1990867) (lf 1990867)) (lf 7852597305)) (node (node (lf 119307280490633) (lf 6715326490739862650896) (lf 119307280490633) (lf 119307280490633)) (node (lf 8254906427) (lf 9371864829330008408128) (lf 8254906427) (lf 8254906427)) (node (lf 1007643) (lf 801730904363253796) (lf 1007643) (lf 1007643)) (lf 3244303))) (node (node (node (lf 13355835527) (lf 3342667) (lf 13355835527) (lf 13355835527)) (node (lf 26940786663461) (lf 837756396002148382) (lf 26940786663461) (lf 26940786663461)) (node (lf 8486430125394151096454) (lf 1004392886789505044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 140749434241074) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731956875) (lf 3506559) (lf 9731956875) (lf 9731956875)) (node (lf 1450033) (lf 954865381221548072) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898083468) (lf 1071979318672736304) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15906676941)) (node (node (lf 1677893637) (lf 918836589504331834) (lf 1677893637) (lf 1677893637)) (node (lf 1499191) (lf 8264979114614571089974) (lf 1499191) (lf 1499191)) (node (lf 974937) (lf 8707800026287440527368) (lf 974937) (lf 974937)) (lf 17114816755)) (node (node (lf 10671579283) (lf 98965710602256) (lf 10671579283) (lf 10671579283)) (node (lf 532533) (lf 8265096220299510841420) (lf 532533) (lf 532533)) (node (lf 6510321749) (lf 936845490254381104) (lf 6510321749) (lf 6510321749)) (lf 3473693)))) (node (node (node (node (lf 1335429) (lf 3457321) (lf 1335429) (lf 1335429)) (node (lf 999887088878010510) (lf 6641539518842936737816) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 141300197695649) (lf 1004399483054063624) (lf 141300197695649) (lf 141300197695649)) (node (lf 1826975) (lf 6789149506826970382372) (lf 1826975) (lf 1826975))) (node (node (lf 7379382255801213173892) (lf 3318163) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 7084369466302363254814) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 129757338665068) (lf 128107668906181) (lf 128107668906181)) (lf 6912794663)) (node (node (lf 44531361898505) (lf 837759151492251678) (lf 44531361898505) (lf 44531361898505)) (node (lf 133602945179827) (lf 13825065000) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535523155985) (lf 1071979320820219984) (lf 44535523155985) (lf 44535523155985)) (lf 16443662515)) (node (node (lf 1677910035) (lf 13422362659) (lf 1677910035) (lf 1677910035)) (node (lf 31339772813337) (lf 9371954895824997842998) (lf 31339772813337) (lf 31339772813337)) (node (lf 1630359) (lf 1044912086343729164) (lf 1630359) (lf 1630359)) (lf 141304358985967))) (node (node (node (lf 2483134469) (lf 3359031) (lf 2483134469) (lf 2483134469)) (node (lf 8265006124671624741008) (lf 98966247473176) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 46734412128261) (lf 1004393985764278284) (lf 46734412128261) (lf 46734412128261)) (node (lf 876647) (lf 1153055656032239652) (lf 876647) (lf 876647))) (node (node (lf 11476787339) (lf 3178861) (lf 11476787339) (lf 11476787339)) (node (lf 11476967565) (lf 8265096195010743402526) (lf 11476967565) (lf 11476967565)) (node (lf 13758980235) (lf 140752454975524) (lf 13758980235) (lf 13758980235)) (lf 128108541542600)) (node (node (lf 114909770817679) (lf 109962102112296) (lf 114909770817679) (lf 114909770817679)) (node (lf 7852171315) (lf 7600896326860307644468) (lf 7852171315) (lf 7852171315)) (node (lf 123709085556881) (lf 7674512142180183867400) (lf 123709085556881) (lf 123709085556881)) (lf 2023543)) (node (node (lf 1253401) (lf 17046986878) (lf 1253401) (lf 1253401)) (node (lf 106115288719541) (lf 9371873833230728282170) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564368537) (lf 1153011674492731412) (lf 14564368537) (lf 14564368537)) (lf 3252619))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 15369412773) (lf 9371810764144247308312) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 1004393985898496014) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 6567833617236861780010) (lf 1925283) (lf 1925283))) (node (node (lf 918813498284261508) (lf 3424633) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040468647) (lf 864791188308672552) (lf 16040468647) (lf 16040468647)) (node (lf 112713566560397) (lf 1044957720505810986) (lf 112713566560397) (lf 112713566560397)) (lf 15772246187)) (node (node (lf 1204243) (lf 12080144436) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 7822347327737772490804) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632900) (lf 8560036922513145774088) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1693418338862694456)) (node (node (lf 6789122479188201341064) (lf 9371657637358869921808) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638576115755) (lf 123158187999296) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056413) (lf 1044925284241702948) (lf 2056413) (lf 2056413)) (lf 3522833))) (node (node (node (lf 1122313) (lf 3457357) (lf 1122313) (lf 1122313)) (node (lf 31339370061863) (lf 927828389891735582) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729796874311) (lf 1004403881905946644) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443580645) (lf 1153055656971763762) (lf 16443580645) (lf 16443580645))) (node (node (lf 10671497359) (lf 837748699420712976) (lf 10671497359) (lf 10671497359)) (node (lf 167129056083984) (lf 900825483422728232) (lf 167129056083984) (lf 167129056083984)) (node (lf 100949364644900102929465414) (lf 1004410480989077554) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 69826438291535)) (node (node (lf 5704425477) (lf 1008908582051905594) (lf 5704425477) (lf 5704425477)) (node (lf 30239992635415) (lf 7527136373262611120182) (lf 30239992635415) (lf 30239992635415)) (node (lf 778263) (lf 1152999579327774732) (lf 778263) (lf 778263)) (lf 16846250171)) (node (node (lf 12550627467) (lf 100065222246416) (lf 12550627467) (lf 12550627467)) (node (lf 69823350956091) (lf 139651667968076) (lf 69823350956091) (lf 69823350956091)) (node (lf 761941) (lf 1098976176351641650) (lf 761941) (lf 761941)) (lf 3440927)))) (node (node (node (node (lf 1335431) (lf 3260715) (lf 1335431) (lf 1335431)) (node (lf 123705863954585) (lf 810731499300388888) (lf 123705863954585) (lf 123705863954585)) (node (lf 140750441873568) (lf 950373879711924232) (lf 140750441873568) (lf 140750441873568)) (node (lf 1585320401457348696) (lf 6567833613938326896676) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1138699) (lf 3473761) (lf 1138699) (lf 1138699)) (node (lf 10994736881380117200906) (lf 9371765731446508404766) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560262142083443769540) (lf 17181696160) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15638257831)) (node (node (lf 44533509398541) (lf 1008913529518686238) (lf 44533509398541) (lf 44533509398541)) (node (lf 102816619585683) (lf 1144030862041055272) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750395977) (lf 1099005867393450088) (lf 53331750395977) (lf 53331750395977)) (lf 2007157)) (node (node (lf 2080563219) (lf 1144026463994478627) (lf 2080563219) (lf 2080563219)) (node (lf 4362543159) (lf 105565599039546) (lf 4362543159) (lf 4362543159)) (node (lf 6510288981) (lf 1153049057351761932) (lf 6510288981) (lf 6510288981)) (lf 1153061708850118878))) (node (node (node (lf 4630814725) (lf 3277113) (lf 4630814725) (lf 4630814725)) (node (lf 352291) (lf 7379517368183718068248) (lf 352291) (lf 352291)) (node (lf 117111747322053) (lf 1004403881369075724) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 8560054953404329705510) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7453250302387237781643) (lf 3342701) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15906250917) (lf 9371954882630858309662) (lf 15906250917) (lf 15906250917)) (node (lf 1679437) (lf 122606687076390) (lf 1679437) (lf 1679437)) (lf 15638233288)) (node (node (lf 114909770817677) (lf 327715) (lf 114909770817677) (lf 114909770817677)) (node (lf 3825639461) (lf 9371783757939645825076) (lf 3825639461) (lf 3825639461)) (node (lf 941365585509941392) (lf 87970057535496) (lf 941365585509941392) (lf 941365585509941392)) (lf 17114783987)) (node (node (lf 10330573011789929414664) (lf 684626310882066448) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105565532897460) (lf 123157785346106) (lf 105565532897460) (lf 105565532897460)) (node (lf 761939) (lf 801722101693562900) (lf 761939) (lf 761939)) (lf 3326211))) (node (node (node (lf 2617368583) (lf 3293509) (lf 2617368583) (lf 2617368583)) (node (lf 10847144912192706764834) (lf 112160387203096) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 5302181895) (lf 122605076463630) (lf 5302181895) (lf 5302181895)) (node (lf 1876069) (lf 140748897370154) (lf 1876069) (lf 1876069))) (node (node (lf 17043571204103) (lf 3539321) (lf 17043571204103) (lf 17043571204103)) (node (lf 16040419471) (lf 954863182198259752) (lf 16040419471) (lf 16040419471)) (node (lf 130306960629957) (lf 1004400585250062384) (lf 130306960629957) (lf 130306960629957)) (lf 1639370194860933196)) (node (node (lf 10403094675) (lf 1008906378532012067) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025317) (lf 9371900851529957670964) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 7674647250169005228040) (lf 121510330671253) (lf 121510330671253)) (lf 2056315)) (node (node (lf 7969822190145161576584) (lf 918813493921382416) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 102816283967642) (lf 113263120072776) (lf 102816283967642) (lf 102816283967642)) (node (lf 1826971) (lf 828753601639153702) (lf 1826971) (lf 1826971)) (lf 3408153))) (node (node (node (lf 40133852274697) (lf 3375445) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112241161) (lf 1144001175226744862) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 1062972117538930708) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 1153052360450097232) (lf 15906676933) (lf 15906676933))) (node (node (lf 113810124955787) (lf 10939924496) (lf 113810124955787) (lf 113810124955787)) (node (lf 1450129) (lf 12885426216) (lf 1450129) (lf 1450129)) (node (lf 131405666967751) (lf 1044957721445335096) (lf 131405666967751) (lf 131405666967751)) (lf 140203773485263)) (node (node (lf 117108257235091) (lf 12483584058) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407757334) (lf 8265042165009354391606) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038938879508502) (lf 765699906978791436) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16443613405)) (node (node (lf 761869) (lf 9371783738148436525072) (lf 761869) (lf 761869)) (node (lf 34638576148511) (lf 139651802185806) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843421) (lf 1044936279357980728) (lf 1843421) (lf 1843421)) (lf 3178789))))) (node (node (node (node (node (lf 548869) (lf 3326245) (lf 548869) (lf 548869)) (node (lf 10551960982613777399822) (lf 112159850332176) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592313) (lf 1004379691844468744) (lf 4362592313) (lf 4362592313)) (node (lf 794719) (lf 1044942876427747396) (lf 794719) (lf 794719))) (node (node (lf 110510650499207) (lf 3359063) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728185999397) (lf 7527082316872943042590) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527527676485861384) (lf 122607493185586) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1892455)) (node (node (lf 13892837519) (lf 837759151089598488) (lf 13892837519) (lf 13892837519)) (node (lf 92484965266054652776169490) (lf 1008916274136809512) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8191291231262545068174) (lf 127558314950718) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16040911055)) (node (node (lf 117110136283269) (lf 1008913531800387648) (lf 117110136283269) (lf 117110136283269)) (node (lf 828762948696850582) (lf 9371864823832450269238) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1728711) (lf 140748226920460) (lf 1728711) (lf 1728711)) (lf 137455329968348))) (node (node (node (lf 1335443) (lf 3309873) (lf 1335443) (lf 1335443)) (node (lf 123705863905425) (lf 1008889885857480728) (lf 123705863905425) (lf 123705863905425)) (node (lf 614467) (lf 1071979315988381704) (lf 614467) (lf 614467)) (node (lf 9445746397716005191888) (lf 1153019372147982372) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 2885902347) (lf 3195235) (lf 2885902347) (lf 2885902347)) (node (lf 12550758539) (lf 7822284265248361283614) (lf 12550758539) (lf 12550758539)) (node (lf 8560262142083443753096) (lf 1004403882979688484) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1908841)) (node (node (lf 10035389090457605750792) (lf 1144003926154002462) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8929043885775664726162) (lf 7084369478396991160372) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085573325) (lf 6124949611188743929864) (lf 123709085573325) (lf 123709085573325)) (lf 16443662549)) (node (node (lf 10268893319) (lf 14228414548) (lf 10268893319) (lf 10268893319)) (node (lf 31339638497305) (lf 9371846811632964010042) (lf 31339638497305) (lf 31339638497305)) (node (lf 794713) (lf 792721505279934484) (lf 794713) (lf 794713)) (lf 17248821441))) (node (node (node (lf 10000375941) (lf 3277117) (lf 10000375941) (lf 10000375941)) (node (lf 1466531) (lf 7379535382582227583000) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 1004417075508805644) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 8560090982201348735014) (lf 1876131) (lf 1876131))) (node (node (lf 9887797105876965343236) (lf 3178869) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 129754184630412) (lf 900818886352863272) (lf 129754184630412) (lf 129754184630412)) (node (lf 100344827939109294114947140) (lf 140752454991910) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449960491)) (node (node (lf 114910844690577) (lf 837768497676632116) (lf 114910844690577) (lf 114910844690577)) (node (lf 3557072917) (lf 105565196386356) (lf 3557072917) (lf 3557072917)) (node (lf 679955) (lf 6493992579054663139336) (lf 679955) (lf 679955)) (lf 1144050111280365750)) (node (node (lf 88520954912905) (lf 83572547584016) (lf 88520954912905) (lf 88520954912905)) (node (lf 1531963) (lf 9371846814931498893376) (lf 1531963) (lf 1531963)) (node (lf 1007699) (lf 1153035863748902932) (lf 1007699) (lf 1007699)) (lf 3227913))) (node (node (node (lf 13355786375) (lf 3408201) (lf 13355786375) (lf 13355786375)) (node (lf 15503515783) (lf 139648178307096) (lf 15503515783) (lf 15503515783)) (node (lf 15503843527) (lf 1071979316391034894) (lf 15503843527) (lf 15503843527)) (node (lf 7852630117) (lf 1153035865627951152) (lf 7852630117) (lf 7852630117))) (node (node (lf 9961376916589078724614) (lf 3383707) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130853696258190) (lf 900822184887795752) (lf 130853696258190) (lf 130853696258190)) (node (lf 8707800064226900869260) (lf 1004417077924724784) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15906726093)) (node (node (lf 1220629) (lf 12214362166) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319124) (lf 7379535399074901999670) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9002984002601856041108) (lf 140746615668744) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2056435)) (node (node (lf 221195) (lf 1143993478645350416) (lf 221195) (lf 221195)) (node (lf 1126002723126591642) (lf 9371954905720602493000) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056347) (lf 828759099197292592) (lf 2056347) (lf 2056347)) (lf 3375389)))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 1106053) (lf 1106053)) (node (lf 8191075032088930599054) (lf 9371954874934276915216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1441187619047669808) (lf 1004392885984198664) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1843423) (lf 140753058922600) (lf 1843423) (lf 1843423))) (node (node (lf 110511187370117) (lf 3359067) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727649128457) (lf 98966650126366) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035271) (lf 122609506451536) (lf 128107132035271) (lf 128107132035271)) (lf 7986864231)) (node (node (lf 26939175854093) (lf 13087473688) (lf 26939175854093) (lf 26939175854093)) (node (lf 92487031319406406267060242) (lf 13690830888) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1712209) (lf 17181696062) (lf 1712209) (lf 1712209)) (lf 8255348851)) (node (node (lf 954862087049461892) (lf 13087801408) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107986675685179542) (lf 116560447045686) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 2023647) (lf 765688906628022284) (lf 2023647) (lf 2023647)) (lf 14093884496544902398014))) (node (node (node (lf 1409359877) (lf 3277107) (lf 1409359877) (lf 1409359877)) (node (lf 1008894837821472912) (lf 7084360455804573614104) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1613893) (lf 1004384090159480844) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 140748494716964) (lf 843877) (lf 843877))) (node (node (lf 11476770955) (lf 3342691) (lf 11476770955) (lf 11476770955)) (node (lf 11879669925) (lf 8265060166213724373022) (lf 11879669925) (lf 11879669925)) (node (lf 99740291179273090748661770) (lf 1062972118612672548) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7047258153)) (node (node (lf 114908697059469) (lf 102259078152232) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339638579237) (lf 9371765743541136310324) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085573265) (lf 1152998479547695112) (lf 123709085573265) (lf 123709085573265)) (lf 16443416757)) (node (node (lf 10671546503) (lf 1144037461594194016) (lf 10671546503) (lf 10671546503)) (node (lf 4362543129) (lf 7822347331036307374138) (lf 4362543129) (lf 4362543129)) (node (lf 729113) (lf 140748226986004) (lf 729113) (lf 729113)) (lf 3195139))) (node (node (node (lf 13221666949) (lf 3440961) (lf 13221666949) (lf 13221666949)) (node (lf 10773348921001831055364) (lf 7527136356769936703512) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412634141899923931268) (lf 140752454778892) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 8560172046994641551398) (lf 1892515) (lf 1892515))) (node (node (lf 9731940485) (lf 3252619) (lf 9731940485) (lf 9731940485)) (node (lf 11879669903) (lf 12080021544) (lf 11879669903) (lf 11879669903)) (node (lf 100344827939109294114897932) (lf 122606955511850) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16846282987)) (node (node (lf 7674638256168252850316) (lf 1008913530995081268) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716973740197) (lf 109963242962996) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728659) (lf 6494001586253917896712) (lf 1728659) (lf 1728659)) (lf 7852466233)) (node (node (lf 119309428007061) (lf 6862900443329807499280) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959840811) (lf 113262583201856) (lf 3959840811) (lf 3959840811)) (node (lf 104576584825608356753915930) (lf 828752502127525924) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3375377))) (node (node (node (lf 11208417415) (lf 3375437) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174565) (lf 864777994169024542) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 1004393986301149204) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 8560226096787239862322) (lf 7852564517) (lf 7852564517))) (node (node (lf 87420906365063) (lf 3539327) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416572945) (lf 1008908577555300392) (lf 35737416572945) (lf 35737416572945)) (node (lf 61028331806735) (lf 1099000916437008432) (lf 61028331806735) (lf 61028331806735)) (lf 1941709)) (node (node (lf 3556974613) (lf 954865386523361338) (lf 3556974613) (lf 3556974613)) (node (lf 31339772796967) (lf 102266795671606) (lf 31339772796967) (lf 31339772796967)) (node (lf 729111) (lf 8781587002582412951560) (lf 729111) (lf 729111)) (lf 17114816747)) (node (node (lf 10671579275) (lf 9371756716550672252944) (lf 10671579275) (lf 10671579275)) (node (lf 173727132631092) (lf 116561923440716) (lf 173727132631092) (lf 173727132631092)) (node (lf 6510321741) (lf 1044931881311469616) (lf 6510321741) (lf 6510321741)) (lf 3522845)))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 1597573) (lf 1597573)) (node (lf 999886538786652302) (lf 6862900447727854010392) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 141300197630113) (lf 1004403881100640264) (lf 141300197630113) (lf 141300197630113)) (node (lf 1843297) (lf 7674593222366639472676) (lf 1843297) (lf 1843297))) (node (node (lf 900799099506311300) (lf 3375457) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1342104577679573002) (lf 7822239229252087496734) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 128106595131529) (lf 130856850292846) (lf 128106595131529) (lf 128106595131529)) (lf 16040927463)) (node (node (lf 44533509398543) (lf 864780749256523806) (lf 44533509398543) (lf 44533509398543)) (node (lf 102816485367955) (lf 1144027563506122792) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750412361) (lf 140752455336016) (lf 53331750412361) (lf 53331750412361)) (lf 16577880243)) (node (node (lf 2080579607) (lf 13422362691) (lf 2080579607) (lf 2080579607)) (node (lf 3825655861) (lf 139650191573046) (lf 3825655861) (lf 3825655861)) (node (lf 2023575) (lf 140746884104204) (lf 2023575) (lf 2023575)) (lf 141304358953199))) (node (node (node (lf 4630618117) (lf 3424567) (lf 4630618117) (lf 4630618117)) (node (lf 1008911880453030032) (lf 9371756720948718764056) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 97926681079912863791333380) (lf 1004396184787566604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942183) (lf 6567806593440074252326) (lf 942183) (lf 942183))) (node (node (lf 13624270987) (lf 3195245) (lf 13624270987) (lf 13624270987)) (node (lf 15906201765) (lf 116558836432926) (lf 15906201765) (lf 15906201765)) (node (lf 15772278987) (lf 1004396186532397094) (lf 15772278987) (lf 15772278987)) (lf 15638249700)) (node (node (lf 88520417976457) (lf 109964249595944) (lf 88520417976457) (lf 88520417976457)) (node (lf 29140480991253) (lf 7822257255745224917044) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085524113) (lf 1153002877594271752) (lf 123709085524113) (lf 123709085524113)) (lf 1040503)) (node (node (lf 31337759301641) (lf 17046683715) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107974297) (lf 8265096210403906191418) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272265) (lf 6567788569145960087572) (lf 15101272265) (lf 15101272265)) (lf 3260675))) (node (node (node (lf 1006706695) (lf 3178821) (lf 1006706695) (lf 1006706695)) (node (lf 1026919682161262724) (lf 7822320290746845429784) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5302198343) (lf 1004396184921784334) (lf 5302198343) (lf 5302198343)) (node (lf 1990851) (lf 8560090984400371990570) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 16040468623) (lf 900819985864507432) (lf 16040468623) (lf 16040468623)) (node (lf 130306155323589) (lf 1062972119015325738) (lf 130306155323589) (lf 130306155323589)) (lf 9224444023324234301610)) (node (node (lf 3422724115) (lf 13087703092) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573477) (lf 113261777895476) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762089264516544363790356) (lf 7674611221371986198536) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 13872483031964266987576)) (node (node (lf 7969714099905612644488) (lf 810727101253877776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 94905178124557991190806554) (lf 139650862661696) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810587) (lf 1098968479770247204) (lf 1810587) (lf 1810587)) (lf 3358995))) (node (node (node (lf 13745036271623) (lf 3359055) (lf 13745036271623) (lf 13745036271623)) (node (lf 26940786663433) (lf 954849988058611742) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259986953) (lf 122605479116820) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 1153035866164822072) (lf 15638241477) (lf 15638241477))) (node (node (lf 113810124972175) (lf 837748700024881168) (lf 113810124972175) (lf 113810124972175)) (node (lf 167130062790672) (lf 918839882200645672) (lf 167130062790672) (lf 167130062790672)) (node (lf 100948774286038799349235726) (lf 1071979318806954034) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1648386740300103782)) (node (node (lf 5704687637) (lf 1008908577555374138) (lf 5704687637) (lf 5704687637)) (node (lf 93696104730989123407855654) (lf 7822284278442500816950) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 974919) (lf 6493920523659648335884) (lf 974919) (lf 974919)) (lf 17249034485)) (node (node (lf 837756402512576650) (lf 9371765723749927010320) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356211743) (lf 116562057658446) (lf 35738356211743) (lf 35738356211743)) (node (lf 761933) (lf 140749435043890) (lf 761933) (lf 761933)) (lf 3473695)))) (node (node (node (node (lf 1597575) (lf 3326251) (lf 1597575) (lf 1597575)) (node (lf 106113677910161) (lf 819738698689347608) (lf 106113677910161) (lf 106113677910161)) (node (lf 140750441808032) (lf 936823495659749384) (lf 140750441808032) (lf 140750441808032)) (node (lf 1585320401457348688) (lf 6789194542823244169252) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1006739467) (lf 3490145) (lf 1006739467) (lf 1006739467)) (node (lf 10994736881380117200906) (lf 7084387480700872769566) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7969930299079227113608) (lf 1004393987374891044) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040911047)) (node (node (lf 44533509398537) (lf 10603487262) (lf 44533509398537) (lf 44533509398537)) (node (lf 133603213631667) (lf 15033172008) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535388905489) (lf 140753059438696) (lf 44535388905489) (lf 44535388905489)) (lf 7852679253)) (node (node (lf 2080563207) (lf 1144026468625399884) (lf 2080563207) (lf 2080563207)) (node (lf 31339772715033) (lf 9371810782835944980538) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973385289) (lf 87970460188686) (lf 5973385289) (lf 5973385289)) (lf 1148555360443678942))) (node (node (node (lf 9463472261) (lf 3391803) (lf 9463472261) (lf 9463472261)) (node (lf 417827) (lf 8264961083723387158552) (lf 417827) (lf 417827)) (node (lf 125907840344261) (lf 116007872479244) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 6789194543922755797030) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3162479) (lf 1155085) (lf 1155085)) (node (lf 15906250893) (lf 139648580960286) (lf 15906250893) (lf 15906250893)) (node (lf 42336231399437) (lf 1004417077253636134) (lf 42336231399437) (lf 42336231399437)) (lf 7449976939)) (node (node (lf 114910844559501) (lf 1335336) (lf 114910844559501) (lf 114910844559501)) (node (lf 3825639445) (lf 7379562419573154644020) (lf 3825639445) (lf 3825639445)) (node (lf 1008921229322190992) (lf 936836692550746120) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16577880247)) (node (node (lf 10330573028832560988180) (lf 6641512492847125954576) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 864792845495992472) (lf 9371954898024021098554) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761931) (lf 1153019371074240532) (lf 761931) (lf 761931)) (lf 3350935))) (node (node (node (lf 4764852231) (lf 3342661) (lf 4764852231) (lf 4764852231)) (node (lf 10847144904496058220550) (lf 113259898847256) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98531217785703672605851654) (lf 1004410478573158414) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315726437) (lf 1153029268155433002) (lf 7315726437) (lf 7315726437))) (node (node (lf 43431850270727) (lf 3187075) (lf 43431850270727) (lf 43431850270727)) (node (lf 16040386703) (lf 1008906378532012072) (lf 16040386703) (lf 16040386703)) (node (lf 121509793800333) (lf 1004403883784994864) (lf 121509793800333) (lf 121509793800333)) (lf 1639370194860933196)) (node (node (lf 12013707411) (lf 1008906378532118582) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 123157382692916) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 8560090965708674318344) (lf 134704470204565) (lf 134704470204565)) (lf 8523833459)) (node (node (lf 7969822190145161560200) (lf 927820693310341136) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 137451504287914) (lf 8265096218100487585864) (lf 137451504287914) (lf 137451504287914)) (node (lf 1728715) (lf 936839992696242214) (lf 1728715) (lf 1728715)) (lf 3424537))) (node (node (node (lf 40134926016521) (lf 3391829) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339370061861) (lf 6715425577628246376478) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135754527527676485877828) (lf 122606553661476) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676901) (lf 1153055658985029712) (lf 15906676901) (lf 15906676901))) (node (node (lf 13892706443) (lf 13087408144) (lf 13892706443) (lf 13892706443)) (node (lf 12953460881) (lf 1144019866924613672) (lf 12953460881) (lf 12953460881)) (node (lf 131405666967695) (lf 1071979319209607224) (lf 131405666967695) (lf 131405666967695)) (lf 17114718443)) (node (node (lf 117110136283283) (lf 12482797626) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730988573316399126) (lf 109963377180726) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827033) (lf 792721504743063564) (lf 1827033) (lf 1827033)) (lf 1153058959936815324)) (node (node (lf 1279072873453092876) (lf 105562780467216) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 69823216705591) (lf 123159530176596) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832804045) (lf 140749837697080) (lf 14832804045) (lf 14832804045)) (lf 3195173))))))
set_option maxRecDepth 524288 in
private def p31348 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8f41e7871102ae0c34798882d119e206a45dc6bf0d121f0e36d863d116a237c452478983fa3584120835b1e86095c33c8d6b09421e223dccf3907891e260fe8d6106b619a43c0cb4f0d622b3a3a7c7810baa1e221e9c06d0b3107f60fe867f117a34ac12083d30e9e3c4412b47ad8852114a3a7c8bd1e110f4e6ae823f03fa3bdc6ac840d0cd20adc7928d5687a301c42cc41fd9dfa3d0c02884291dee3564206836f1ae235b43d68667117a34ac33481fd097a114c78f85510b660f441aa8d5d0e221c9446487b11046031417b43d1983a3c520fecefd1e8622f469581fd1e2235720fecefd1e86014421784291dee3564206836f1ae235b43d68667117a34ac1c98669183e306c181871106ce059c37088b911761ed43dc88cb108e1c941f785510e9e0f4c1e881fd08a6155c43e87c3111e173c254860309d11b861b78d711ada199c3704efd86de35c46b68667117a34ac6b484c51dfa1ee445d86e09dfb22f46958ef71ab210343d6866903f634d4120804d04ae0d546ae88471dfa0fba42dc42308761c9442d88c311993c961e78f311e473c941f748bd9dee356420682c10f5a0ad46ab88bd051a09d46b58f0d9aa63c1634e86b6917b0dbc6b88d6d0cce1b0c77b88bd1ab12cce25e80d4917b1b6c17986dd116d1eb63348ef71ab219e412a8d6b051a2b3a1b7c36f056e0ad469587ad1e0a0a846958d6d0cd23d0c6b484e7098a2cca3d6c68304820f1c45e825700263c2c3d648bd86ae1eb677e8d5c8dbb2384411436f9aae08f434186691dee356412088bd1ada1b0c1638f0d00923cc412b881710360d841ae83570f5a1ed469a8d611aba208445a882d02ae103417b8f29061a0bcc085836d06de18cc1468d530dba35ac25e869d01aa00641354f0d9aae1a0c77b8241079e0b1c6ae804906ae095a45ec2c11a5622f4782c3611e0922f61608d2b0d06090478682568cd309041968f451e460f1c79f8257002622f46b886691e160adc6ae83cf1aad22f619682411e7e095c02688bc9e7f3d14791867f1e7e355c7a4c3cb1ac522f61a58d348f7f1efc45e4f4791be20227a2c23d1aae0adc79fc6691e7e35c2791c32d04823d1433f8257009a34d41a58f229e8b19a46b88f3f1aae35b43338e9f116a1eb440b8f309e870904028868504ad3d0633384c50dbd3cfe1968241066a0d2c6ae8d35009a057c12b864305420ca2334cd6d065a09043418257002600b40248051009a34ac6b48d350cd21b0c6ab83331aba0a847854f3d8d2e1ada334cd6d0cd2131421186830dba22e43da8859087615441998eed1ab920363da880c9e7718f43df88ae9e73072469f4503885601b4281869f08d93cde36182989e6b202446f88209e67196c01582690cb600ac3a281b3071d3cc679782991a561b0c1608d6c9e5f028414b4f2d90163cae47088189e53055c1834f278f7220ba792cf1710813c8e6b88f218ef235ca78fc42900a21a142274f1d8476097278dc7ad1e33202412e4f1791be205a789c80b09db238441544e789da174c2734ef784820aec6958f0d1dee35a43428257057a35b415d8d2b055e355c0508f131e093c5630085649e270cb4361823d06b60d541b08d611aba35c41e78711053a205c40d87ad0f6a210441683ef073a0c2277bc2bb1a560abc6ab80a1057a35b4361823d0cd2131477b8f111aba0f3c14e88170f5a22d436f4f1186aa3c12787c8cf10b13bde15d8d2b006e0af46b684c50cd2108c1578d571e1a0284361823d0482095c32186831ae21b7c45a88b90f5a1ed440b8859053a10ec1e383cf0aa6357477b8d349e1b01347824f0b8e2a0ca2784c04d1e0f34ac782c1fb1a693c0e0268d3500923c060fd8d2a9dff1eb4414830d1dfb0f246b14efb919e200277cc66b0072094277bc15f065122a63da88a90c793bd62fc85b10c513bce47387f09de319f43bf4eef8afa1fd446b88889ddb1c541ab87329dd735241a38d349dcb3bac7728a070a222822775ca0517b214545ee4ee9875a0e741d78a1e9dcf0e841d88a3a9dcb147c28c8bea9dc70164346825e9dc302ec2f44edf8e6e1d6476ec40f11aa235c42746bd8d7a2ab276dc8d91db323144354ed78c1e16dc29b86288d7b1ac453d46bb8d7a18fc35d4ed58c1e15242d885989a9709e41368d4a9da7183c29384b10a0d339624a848b0b31338e6728ce30b3130fe61f8c410b313b463ba87730cb53b3e74e8217094f07bc01544a1894e160425046d18852157c34084528d9f1b4436785e89d9b16ec0ed4ecb8b760772764c8991d8f238c43f4ec58bea155c0ff8ec391023b0646b87ea9d7f17c40ff861b1d7b1fa447188989d7712ac2644eb9897214322bac57b0aea1e3a75bc61108c212c429285069d6b1dac759c2a107c53ac6230850a9d5f1184756c60f0a56141a755c7710f353aa630785310bf6189a753c76b0f0d3a960e08ea38fe2239c3ed4ea18c1a07ac3b1820707bf1e3c0efc7f9114223b20eac1df0b0a07521eec3df0bce0f7274fc6c30db53a760d581ed042d3a6e33a86b48dc71b8c374865a9d3318340f18e8e9d2f1b94375865a9d2b07c41084e93860a0de2748c5af07461d52747c3f71d153a36303859d0bda1872745c1a104093a262f78521099118662d48618816302b405885e89d0f08f41e582989d0b057c1934e838472093a740c04701a9) (ReplayFast.packedGroup 6 0xa5a2b3c1fd1a9200d42b34ef9848e0d4c38a83269d3f1dac0bc485d912a217242cc1fb1a6a34fc1a881c903191f660bc806f05660f8a3d8c24703fa3524196834910b20c9a3c4c7fd11be205c14c434d83fa3524332823904a2093c74f834c88a7057c69a806f08a635b40fd8567857e34aa229c15f03fa3bac69a8013004201bc6a482390cd63be440088cf117207ec69f8d2b02760ac406a8d57097a1ec21a6c2731aa50c6e0528d6f05ae34c20bcc06f1e3201bc0fe8d490636091c2b383250e2a35c4191815f1a6a0d3411c866f0072094440188c30fb205541df81fb036a34ac22981788acf0e046a9838507060db418d806f048e07f46a48c1d1842159c6b887151e16057c69a8eeb00721e2477e8d6b1e322cc277ec1fd1a9208e4332868d04e63c1c1284b31878a1ccc3008efc8acf358c1c28383063601bc78d8f291ad607f46a483490ace2cc41e58d57056234ac0fd87b91a69159e0fe8d4906921c7460e8c2107d234fc35d83c519ca16ec0e48d690ace34d42a98b369e5307f46a483811aa60db43468273116a3c1e3fe88df1e0d3c6e0378f19882635ca783c1fd1a9208e478c4efd8b6a3bf42b1478983fa352411c865d0cea09446b587fd0d1a09cc78d44df83fa352411c8c1d184211446728d6b0d1a09cc12e431b83fa35241a98d710cde0d4469a8039065a01bc123823904a21ff446f8809102e0c6c26f878906560db41c08d631aa61ed41588d569e030b3c6b78d310d262cce02e82608f6b0f2c14c82970c6a0024130478983fa352411c866f065a00e41288801119e22e401080131a7e04ec15880d51aae0afc3da4453802600840fe8d49047219bc01c82511002233c45c85531ad20ac46ab84530cfa35b469f86c302762ccc36f44538aa635a42a88029002607f46a4866f08a61e243dac4bd1ada1ec636186de89bf0d44783431b80de0cb41a88d3506a635c418a81fd1a9208e4337803904a2200c46188cd00e235cc20983c306361c6438686570c86091c60e8c210e4a15442a98d691e02012c22884530b76137c25280b10d73119401540718c96190c35b406f848e07f46a48239183a30846ac87b104da0a0c6a98d6b07021a74135801b00de01c4191832b065a0d441a986430e2e34d46b880390cde094440286b9112a11bc672885d1ad2108c2a9843880e335640fe8d490f6209b46a98381048e0a0c6b5869d04d601bc038801b047230746108f29064e0cb41a883531a6a35c401c866f0f6a0942794c6430e2e0c642cc83c10b761ae23d8cd590f62358a792c6731e09122e052848a9e2334c40528f109d0f1b1c74347b18f623c5620487ff0dba0bca788c1fd1a923d242454e8382be063a3d8c1fd1a9208e445a8d7106a61ec46b6866b049a093c775802d007a057c7928d688f63091c38a87b106a607f46a48239183a308433d86690496093c77586710cca3a146b48d6b070a10a4027855f19ca1142334c67b03fa3524016803d007200d46b48d351a5610a42af8668916b08e4337834904991ed640088cf108a0f1c6b1840907dd125640088cf108a0fba245c239052d0a5605081fd1a92358c11c829507960a5a14ac7fd03fa352401a8d6304723074610881b0f6a20b445a8d53052a094412586330cba19bc332867104de35c46b58d691ac21aec35b848b092a192c3278699079616643d88d5d06e60c223d8c353070605841934295916a354c40c87b110161ff414a81fd1a9200d405f8d631d060b22784c677077a0f141c18385039e3bf667285990d361ae2741c32d03fa352411c8efd1ae23c24741862f04ba0db41b98d5d048e1c547428eea9e1319ec19681fd1a923074610826f04e635846b58eeb0d6e1aec198864b0c9e1a6c34c8d5d1d0a1ccc1c18f038b66166277ec1fd0692352245ac7fd052a07f46a48035017e090c77e8d6b0d3a3c246ae8f031e2a3c446b488b51ada3a6e33986b6916b108c0fe8d49006a22d442b86c3098a3d0421b8d7108de3a6a788c1fd1e220b22792c55f031d3c4634e824303fa352478883491ae13c560fe8d490cd619bc3388d6d1ae235a4788c71508523a5a781c69d03fa352411c8f029e133bf46b5869d0ffa07f46a4803504723bfc781c2510cba1ada77fc1fd0662352277ec7fd03fa352401a82390cca3a0c12882871d3e358277bc07104d51b4602786d09d3f0cb412181fd1a923bac19883491aba35c41c087151d09307e0fa81f30055306e004829a95971c0432d48cb8c061e0a464c8e711a1231e3638d6e8f571eac00648bd821e0bc242dc1f307c11ebe3d7800c90b31c546b847e584760dc412e825b0d2601746b782dd1a611f0646488e111611e262a885531ad21b86214866989c2114a26ec5b30ac9134e26e84d30bd107f678181fc8c7707041b7c7c10fc907f61b78d71117a35b433387891a6a07f46b086690482307437086390c761c446ae834f1e86095c6b486790aa600ec6b586db11721ed442c84390d622b2c30085688dc30dbc6b888bd1ada199c3c48d3503fa358433486e11aba0d3c7a18d690aa600ec42d8725098a232c69587b5056a22e474f8d568dc31e2469a8669047e055c77f836f1ae222f46b686670f1234d433488b5118e1c942a885531ad210a43428453097a1b8245ec7891a6a07f46b0836f1ae219a4120867f04ae0adc1a78d571aba)) (q (ReplayFast.packedGroup 6 0x15623c4c87f11c6219a386c8d711011b7e2fa85450b3a156436ecec91d191a962ac81bf0d4721fc47187dc8cd308142bd878e8c6f06a40ec462f91421fe22aec8e30fd1137e3aa84c5913e228446d44958fe2102e473884a87b706a43a1838a868b1fc447387e68687069474a43398c1e3bd2197c45709010c6e0f78210849f00f4127429f8bfe10f42b14295875e16bc0e042618d4a1a8c2cc41798ee2058e3a187988017090c3528ef6800f194432a8163065100060008d591ac607f46a48179000e35ac1418f1509bd001e0bc81fd1a9208e4003800b0cba19dc128803d1ad1002e0bc800b1e19001e0bc8d6300023564204800709290976152865a80df236c45087e2801700046ac81fd1a9209b40378d5d1ac60dcc003823909be1ff446f88091052096c005830682f301bc77f8d5c800f358c03783c91ab900066b1806f1aba0f240378d5d000235c438881fd1a9219bc19c823904c2355c12e8d5305a6001c69880a5053e206c4678801105a05e4186425d84c2355c0378d5d000235c438881fd1a920ce46b1823906e60c2441788c3101e207414a8d3105ae35bc363869304b90a56052805d0f620a7a130c06f1aba00046b8871103fa352419c8d6304720b3c16682d11a62354c6b7837300ba1a4c1848f1304c100060fe8d49052a00043358f211ad90a566b1806f1aba07f46a482390c6a001c6a98373052a35bc16882d71aae34c41ea805d04c2202c470881906350a560378d5d1ac60f240fe8d490472001c6a9863500de35746b183730d8e355c1678d3100ba098440588e1105618e41988308800f0b3416a88c71aad00066b1806f1aba0004343800706e6354c16a8d6f0d120a52003c687000e35bc16a8d530d1a0a566b586750d6d001e31b8d6300de35740fe8d4904721a4c6a982cd05a6355c69883d5014a0a7c40d88cf105a0c3c184834502ae0cb41978d350f723582000cd6300de35740fe8d4904720d0c6b68001115e2124409881f000e355c16782cd1a62354c02e837304c100061a18d6d1ac601bc6ae81fd1a92000447087ff103220ac0038d57079201bc6ae8d63059a354c1b981fd1a920cc411c830702f30014128400784720f5479b40019016001c6b586751ac601bc6ae81fd1a9208e435b869d1aa60dcc13080010529001e40583431ada07f46a4823902f2358414a8007007a00e431e8d691a6a1c34340835f0abe1cca0bccd6300de35740fe8d4904720cbc0bc82871aae0f5479b856704990d0e334829580de35740fe8d490662358c1e4823904a21ff446f8809102e0a641ed8d571aa60b3c1b98b331a6109761308009053d01be6b183431aa613143fe88df102e20240378d6103fa352414a8d5904fe08e41b887e504ba096c6ab863518350d0e6b1806f1ac20a546ac840b0aba0d0c0fe8d4904fe08e436f8d5705b234c436e8d2b057235b433582f30c5e093236ec06f1ac207f46a482951ab209fc36e46df898a1ff446f88170dbe0b7c78846df9d0e35ba36ec10f098a0bc4317c6dd0ffd15760fe8d49052a3564262806f1ac2358c20583c7067a1252262c06f1ac207f46a482951ab209fc19e84de87b70b3418d8d56868b34fc20b8d72868701bc6b081fd1a920d0c1a28d3507b635c214ac06f1ac207f46a48239067a13146ab82b3056235b414a8d2a87b7091c1ed44c580de35842ae84c51aa515760378d6103fa352419e823905a634c46b180a5080e0f2c791829687b31b1c1ec44df83fa352411c84de8ab7017411c855b04be18bc31a824d0ace0f622adc2391012202c46f88e10ffa2064126863107b113160fe8d4904de08e46b18371067a131446f87fd09bf093445a824b0cd635c43348d6c88a7230c42343db82be0d6478543d9814a0a6a1a6c5f90ac90a56335803504a21ff446f880902f307f46a482cd1aa6358c13787e480df01bc78c83d90702354c6b18179063e0e141c1831106da01bc14a83db1aae07f46a48239069a1ff446f880905a23c021a6c1fd1a9234d401c8eeb04723074610834c87b707f46a48d3500723bac11c8c1d1842131446f87fd069b09441a6866f1ad6114c6b8429587b20e046a98d6306da01bc0fe8d4904720f6c15982bf1aae34ac26288df0529131640488170f690c6e0fe8d4904720c6a1edc3d90702354c6b18179063a0e141c1831106da01bc12381fd1a9208e46b6866b0ab61ff440088df119e202440b88b90f121ed46958d5707b6137c6b484c505a235bc35f86de89bf0db4214855d0556137a2aec55f0aba1e1a3d8c63504c1137e0fe8d490472013c015805509be098433b868d1ad5156e0fe8d4907b205e418e83110ab600d43c48d2a8ab707f46a4866b07b205e418f8311047230746108251069a0d246b58d710cea3c2439986b70d76156c34d849e8f13011c79c818888a719d459843d983fa35241ec8d2b006a114c77c8d710cde091c11c87b104a2200c46188cd03f6216469a855106a23a14386872487b30f646b681fd1a92114c77c8d710cde05e41e3806f04720ac46ab87b10f120f646b6806f0562355c36184530f6207f46a48179078e08e40018039053a34d440b835111be21041f7840507791e26361878904a1159e78b87fc87b307f46a484531df235c43378179078e01bc11c8e9f0fb20f646ab8d630f62159c12887fd11be205c18dce870636) (ReplayFast.packedGroup 6 0x9ae121826a8c5b183c316462b8c1e18aa314c60f0c51189e30786268ad315242b445638a92158a25dc42d09751136214844c9a9302b4740444f8852113a283c6110a0d11b6215846c8a13184428445058c221412285c6110a151436308850c8f3f184c3cf479b8c261e6a0fec1fd1a910ca612383288657091c1954327848e0c9a191c24706450c9612383249d0b091c74242158c2a0852107c615041d084630a821084271854109479d8c261e723efc5b70fbd357639e8d5c9d5316dc7544e9d8c2a3a727f0c1a303ad3ee628f8fb8842f185410b4fdf88c616627eec2030b9613da7eac4610a5a129230cc5a90c0e070477586188c7718ec4514f8f8ef2139a78ac5490e563e3a241c6b10905227e30884610b3121ae0ec81dd02fa3d7a414c61510511f8e217849e8fbf183c2fd85310c511e6630987710f311e263c4847e8f6b181c3da889f1136228446b88db0fbe3f222b0c6071e29120e2a480810b5e0ec47ea857b0aee07043f087e3118a228443588db09061d6c217871d0ac103ae07580ef00553f6e1888f649f9316bc1d880810d623f227ecc4a1093e19d434d86b68c3b181c30e4fd787421ce43aa4fd58a9216bc1d886b11fa61d642bc88d911b62314450886b0fc6120c0dd842f02ce158a7e9c5af0762020435881c100de1d627e8c21d0fb13f3e30681970409102e205840e9f9b059c6a94fcb8d621d623b4c7690ece196a434c8d710d1215677581ba8fdf21543f74f018bae3c027e4cfad03813f1e0d282190122075a7e2c75911a22396473860b11ca1e3a416c8cf10593f0e3b1860b07fe1cec3c74fc18be23efe3b181e9080220ae415856f0ada0f7a3e8c07f0fa13ef61d08fbb8e721d627dcc6b100fe10c42434f318b6a3cc20b1c61502c53ede05f84ca9d6318540838eb08aaf15142ab4fb58c2a17f42dc821d0c553ece0b785f50e461a927d8c5f51f5f05c435244958c1a12527d6c57b0eb13eae3658f568fa33e4c093886911ae1f427d4c45709093dd62fb8f749f4f089c76b4fa584820d927d1c43108fd22be026818a8fe30fec39b83ad0c1a065c2d788af0fe11eee00688950f753e862f881e31e1318347844f718622070c0f981f51ee13cc63978f309f3f065c0df4f538a9218047a94f9d80f60702745c60d08063a2a0bcc61302f13e6e2a281670ab13e660ea81d703520ef27cbc59503ad1f5642a87d490ef239c43b41c38ed621fa0ddc1c30ade06ea1a1c60f043a0d0a7cac5450b4205dc39185f50ab134d62a48d34853f152414f4f938d6216ac03f84570a3212127c8c31107b5206630388189f1f110c2b04f8d8e5a1e1a26ec5490c021cbc26e4f8b83623a527c4c64d00553a560f886151d2a3c4410b4f498b463d22798c5490c023cc2457c8e7109623443ed840f0eb20a3c0e041598c7a056445788491065206640c8f409f0f066c1bd827d03810f6e1db83da9f0b183c3d081789f0710041efc60b07bd3db62d78f6c9f0306f4760c5f7018a1f7c76081fe9eff3d843aa4f7d830e05fc0154f7b8c2a06c40f882169ef316542c9838a9eef18043c34f75818a07fa7b9c4b10bd13dc60d483b7070e0e2c2c18f5f04c6076c7b7c18100551fc63f888e5040a17343c74f6d837e01bc3aa4f6b87ba0e261668387870e165c1c44f698bea05c40cb86a49e433c843a843df87be08127b3c7431e9f184c3d18f4e9ecb17542eb83e08acb152439785649ec712c42a147d98c2a1f6224ac205092a103a417c5d70ba220ba765c0911d953d8676388d29ebf022c042802a9ebb1c8c3aa483f91c620fa464c8c906f120d647388349eb71bfc7ab47b18a8a17b474687230f61232646488349eb3203c468488791ce221c2be4f578e7a1d0432d4f558b9a1fe240cc819081d1fa62e687e89ea716d42b2485390aa214a43dc8c510f53d4606284ca9e9f1d943cc4f4d80fa07027a5c72f0c021e0a7a4c171037d3ce63078f389e8b0eec0ea4e938e720e5c7494f418b4e17c430e43778c0e1ce43b183ff0f1e205c30e415986ee0df40ac830c9e731e9c79c4f3f8f423ce62fe862a9e6306142b24f299da20f841f1831f0fc93c862bb84849e370bfc20d4f198b4a148c30d4f158be21ed2788c0f5046d3c362eb85e70f0d0d362a4834c9e131ed40cb88a3040a1fee42a87fa9e0f17ec29a86289e03179c3c14eff8692389a77ec7f51def0de441bc8d7106d3bd62f885a90f6a06fc775c89b1d3f235c3ef466991ce19a26f4c5fd1ae71dac3c14d6f9096214447388a10fe2227c10285c30c39102e20588e49adb185474a4d698c2a0d0a6b1c6130422179c3cc4847908e1fc26b0c76f0eda196a6aec54d0eda1c6a6acc6130ee21e7a6abc4550b31354e2a485649a6b10f42b04d319bf210346f44c1d8a92158260dc8a1113d026e75181be81330264007809a9667184c3cc4b318bfa1e0a466c6ff0e0a196a463c07d090122e616d83dc91030c441ee487f86220f8242cc39506f120ae305882a908f239c44b46698c1619a241dc615105f06c4108482b8c3a225c47386698fe22394334482983de03ac10746a58b461514352481d90aa20ea40cc89f1142214240bc897101f239c472480986220e2a400c10d03fd1fe6305873b07f21e3a3f4c60b0e76100c3c747e5855a196a3ecc1b11d291ee613283908f6b16a430e47b19d92))) (q (q (ReplayFast.packedGroup 6 0x3cde1c9841a90fb0ed47b54801832e078c2d181710bea3cdc2ac887d110a3bcc3f7880104053f9e38e8fe6a19b3a8c74550cb82de0eac46f50c9818a030442fc43710be003205ac0b50055431e339874ea18b0f241f74ebd9d7a15821cac395037d3e761d88f9ca187409c44b50c186f220d43ed50bf885a17a285ec5ed0705077e0ef8792a17717b48399066a173165c10b50b784c600aa85ace8d07fa07ac44b8ef31fc542ce2c288098b062022858c839106e18bc3f4c8eb0fd142be0f881c2915f0c440e1836706ca057445750ad8e6e1d52855c67b0e6542a6365865aa14f01ec1d886189ed70c447b5841a9117222c42e8436a14b1dc41f0506581c2419427c50a381c2048a826c0e104051c0e0f5904c8dfb1c0c37e865aa14319f42274e8b83c63a2a84fc1e30409427623685989fe706847f94f619ec21d42844c39321111f5e3eb88daa1371cec43088eaa0db41b4101509988d2041476950978aa6121a84ac7fb11b9424e75e861ca123236c847cc1b0c3942361cb8754a11721c43aa508980ea0772843c1a903b942162308504a10717242654dfb886237ea840c4ab109141fe2c1859703ad1136025844ca0fb165c0ec4ef588ae3bd27ffc5ed0b3a14742188ffea00b40142ac507b88a219f42745079842e41de07d8101005541d63588fbca087410c3c34f2180fe1ac47905073908e0e0a838c31f0e351a1634287aca0df165c0ee506d8af213da835c5131de941a621784a2a0cf0ff40f58fe2a0cb172c101506388c214fa830c49f085e155a82fc42f0e3a307282ed0350fb9416e2ae81fea0b33bac30d50578b26143281ac0c5206941560cd83a31e91414e2f18786a0a3038445b504f9efe1562826c4011f9d412e025844ea09311ac76a47198e323a1243cce9f10f1411e2cb8210a08b115c070904510f13cde79b8558a08b21a424250178b5a1c742b4842f090e405c24050438bc613aa820c7430f3d209e3dd88269fe707ac7f9503f812a006c0c4503d90f61fda81dc7690bd13e6e38e8f9aa0730eac0df90378af61d5281ac5f70aba21b40ff85cb099140ce7ca87231efd40c6816902f8dc61e1a816c73f062a1c6a815c5c90f1940a62e6878e85570aac1f150279de6203c3f4c7e91d1540963d090238eca3eb2810c3ab0e4605cc7b64d4b8b62352a80fc1f1042d407602080949ff300840c448e1835a3fe243cc7f510f2238280dc8b100de3a4280cc4551da5405e2bc874d038140563b190138e6e1e3a7e6c71d1f991406367850109753eee1d18fba9163066c1d181c09113222445850119ade0252473c1b311cd3e3e69a843d1f1d403e07c8150a01b065c0f18202a0173b242aa50098be218740f188971de6080a1a2c3450405401e40b861ca00b3b1c44c861ca00721d444150018bda1c8c7f64fff8aae3b1c44c83828f1317cc21887890aad3ff60d5802a9ff717942864ff9862605927fbc681089d3fd67b085549fe71d8c1fe83de9fe312ac27b4fef8b9613da7f6c3831d9215627f5c1ab02c93fa62b48f1f06d53f9e36c874e9fbb1d943cd4ec58bee05c47a484311d893ee63dd888a9f5b1d0c5994f878b66354a7a0ce9f10e216bc7d68f489e6f1a8c0de4f2f8eca2cca78ccef3112e188277ac4ab09e9186e2f8861a9dcf0c441c34ee3809e113a767c0f51ef53b1635185569d7f118424e4ea19dd615826b7c041008a158a6a5c5f90c4d239e0d6802a91c70e7c7c348e18c123f72435c5b510d51f4628c87d091bf181c77a48d78c0e35ba46ac6151d9d233e2a28ec4918b181c75f48c38b3e3ee245fc5a706ed22de2008ea09167181c78c424f8ce2093a456c6071e8122ae1d68ee6914f09dc6a548a584fa3b8a450c23d1e5d225611e8f36840f1834103425b8476096a310c6070c410c3e11f830e861708fc1854309847e0c22186c23f06190c1e11f830684bf08ec12f429b847a0a6a14bc23d052d0a7611e829c853308f414c4437884610da21cc423087110ee211843a849b08e412642518472094227bc60909ed15662a285588aab15142aa461f8c0e187a3c7c60b0f1d082e306820a8407183410142098c1a08223c8c60b0f211e36305878c89f7182427d44f58c1213d227cc60909f1092e11c824a8faf22843eb47b3919e1eca3e3c8cf0f8d222647088888f5f23843d7484391c2210a3ffc8e10ffd224e47088b690eb231443a47d3918a1f4a40ac8c51029218646b886090e3235c46a486391c6218a436c8e310e12126473886c82b7239c0ad44af909212ba3dec8490f79224642488b290bf212442f47c9912a1f2241ec8c31079223646f888c8f57237c3d5488f91be22fa31ec8ab0c792236452863c911722b431e4889914e18f22e7c8930b9d21b644785ce90c722442e7457d911a15f2430c8890af91f5e445857c895f21b4257445f90c2117a3dec86308bd056e3eb815a801b1ef400647b78f6e00323d9c7b300193f9639b8f838ec607ac7c14fe38342081630682048c3716a41c1c6070c3505861a9871502c20e0c1934d358b6617fc69a47938c161e4a748c7391d213a3e3068e8e9e2b180478a4f078c1e3c1a7e3c5bb1f8d0c6e30a831a9e7f184c79f43d9847a0f62776c6831dd93c2e1238f0a9d57184c7554eb98c223ae212bc24104ad112e214844a88a310a4228471b8a9a1c6a0b2c54f02c9) (ReplayFast.packedGroup 6 0x3d3c3d187650f3642ec48582551eb638d448583031eca1e8c49d835d08360abc4c083c9079e397249dce3512160c0c7b287a30e9e0af415b82c108360d6c4c083c9079e363c0fd8dba9217180471a83030f461d943cd8f4f12161b2c3be86eb22c6459c72d490b9c6a3d3c3d187650f361d3c396890b0dfe458a485ce350f461d3c396871d060642ec30185fd0c0217ac7a787350b061d943cd87ad05f6107c20d82c505960e4c1dd86d3015e3d5c06a8137027a3f6448589ad133214744cd490ba18e0004879893b121602044c94fed8b3a3fb285dc6030c02008c00a8241048a42ec3be82c505920c0406a50bb8482009c00a8e5b86ca0da41dd818a9c6b3d3c39e87a322d2180472d86470e66254c12083031c69396e8b88f4f0e821e8c8b791731cb60fac85d4e5b87920f3c72d517d8faa228a85dcf67165a45cc3d18f4f0e8245bc8b891690c0617f430085d70e7a164c2cb85830eca1e6c4ab8acf1d2e1ac43a78b4f0e661a0434184a3093a0b140a29117042e42ea8b9c30322d23d9430185fd0c021e8c7b39173060245b28bdc21b042145c618191691eca180c2fe86010f463d9c8bd841f083645b41e0821b22fa45cc1828b8513ea2e4c8b88b8ea17727b45af8b5316b642ec547517d967627b45af8b5316b62a3c59690bb8a42169c85d517b8f461d94168879aa2f3031409451699e9e160c3d187650f3642ac3c286cb22d209148b584290ac60b44739cf4f0f46107c20d81c91ce545a618183dd1e9e1e8c3b2879b0f0a1b2c2c190ab1de2459c2c485970c2645a48b58e73004a10b42f481f70436107c16b8214a2d31e8c3b287850dde1e8c8558f4f0b061d943cd87850d963bc48b18241004645a406a82fb058545a618183dd1e9e1e8c3b2879b0f0a1b2c2c190ab1de2459c2c4861306021bbc20f8225043e39cc121802303ee45a417051778a4e189a8bac2291e7145ce59d8bbd177227ec5d5917182ee3f9a8b7ceff0d6d45b620f841b044a0f028b5cf4f0b061e8c3b2879b21561e147788faaa0e741cc1014e738b061d943008e731de318043958ef1183939ce8b580251ce543c687887589c5f38bc1b98e1aa2d718043b28f570e5645ac3bf4e7584fa384a734c7330d6e39a2739c58322c6459c7ab801f22b939a67348e750e9a39ca8b5c583227a307433e9166a2d314042f45167804e00a47ab5165808e063a8b1c015002e3d5a8b0c5f90b6218aa34cc6990e8d457e4e3852114b945760c4802b0852158a8adc5a70c39456627c85bf0705455e2f78382a2ab02ac06a5153815e0352444c8890d6545460268568a29f01340288562a1cf068439c85a70806439c861d0c30c393f364388e9f1f9908fe11d823f06f5453678b8298928f091c12283dd128d452e3fb887b0fea1834070845710c2171427b51498e123aaa82dc7f3018a17dc82d51478b5e06fa7e6c5af1d223f340df513d983a44f46a95145882a3d3c3b2873d0e82450e74b8784a28307c4117513f9aa630740af913d809e06222eac5d50bae0f8a89dc2a10589077e20181df1d1544e6062851f024506be74e81af042e23542f284690a0d06be2ca81af0a0e12e625c802aa26f179410b51358b660a7a38cc0470096158a075c1ab01d5129e1f1871907b903ae07582138356085410981af094d44ce7ab879ca26303b4897c0f10055416682c8f48a25b2ccc895cf5b0f3543f629190fca25316a430e48918d6622444035127843e411a892c1f10425448e2c285950945448644d861a898b3a442628560a2071e8c3a74dcd832e433a544c7610de61e32543ca870a262a226d4cda90666440a6d4cda9068e3732870c1a11f862074870511f9f862ae20d5c1ed03560842802c5ed20093fae0f68fea84170ff40d08e9303d620e4317820aa23b065c86c511b85420b1a88cc6030dde1e127f3c59d0bea14840628383118a22642e5886d1d8e132c7f38558a193030c864511789fe14fa88ac19b11bd444e01f80d4a2230b6c16250338b4240ca845d08b0fe94416749910520cd443e15083dca21b178c3cd510b83e60c9a855cf4f0eca1cf43c190ab0f093ff60d78ffca21303d410951078bf6441a04dc1710b46078c04d4d638f4a358a823c0f50429358e823862b0b0616146b147d78fae1d62823c5d70baa411c5994faf8bea066c7d751078a6a18b27bfcf7f0aa93a4e0d08e92a20b18bc41c51038662368a749c3fd1d25026e0d0809b1fc539c677285411ce129862d38a60a203065c04d8fcea1ff013c3d650fd80fa1862530c5a10b5e2982874c499091e166234dc69b0d321662872c5ed0ab1431e2d385af0b562962801c5f30996400c2ac4eff8cea431a71ace35066a3bfa71ad0e51c6937d68748df4a1f71c8c87d50d7a1ae0e0a874c33521d143ee2f6904ea1d7066c0df4df5a1d637d287cc5a10e4617cc82750f78862155a87ac7370e722e42879c75521e313141c150ef8e6e1ce45ca50ed814a0a5a875c3311bad43a61a48dcca1cf170c2e083dea1cb0cc473a50e385420b0a40ec81d11dd43861ff8e92a1bf16dc3154f599eb23f0a77bcef711d543767958822a1b7169c46250d982de237a1cac16f07293e0e39b81971f05435e47288969d933b247ca50d58762064603d81ba831b0644009818ca1a740b432d50d18a42031446250cf82e2237a7b5c1071d6d)) (q (ReplayFast.packedGroup 6 0x176c30786150ba208c46ca85db0b2217442bf80da805f0b0433386110c1e1854157802f0076037c1198db7027a03446668cd3081a2bec57c851315ed037e2ed85910ba215fc1dd80db9906076a01dc02f04a618443078615026e071c11982f9019a00ec3e38c568077184430a803b01b6272407189de81b7184430a80d901b629d201dc4050c22183c01d809700aa019465b80df022e150466940df880a17742ed86130c1e279c4f182f10be22094759880d13b622fc12d403b98e2184430a857f053e00ec4e488f313be23c44f080e502d605d441382f08077184430a811719a6124c66884230076037c58a42f9826e24e462b891119a6045c17c49118c1e184429f40df81c2037c4888a7705e605ac413402f990e00bc63847c780c6042217cc6110c1e278c4ef851313b900be3078615046208bc202810b026e04f4068812d1826334c62b8057005e0be441287c7010611bc23d8f1f19a1321e16085db0ba2320e1b08786855f0abc66482bb186d0abe15782b5187130c62c6858f0b2215fc61f48939abe0bc2333cc31056a0b0415d8c83192a32146db8c89081a1b0c179882110463c5c4498299079e321c1ab8c990cce1b6a6dbc5db0ba236561ae8786806b00d41254d779aee33f466f8283194d363e2dc862a9b17068420190b106fd35de6bb8ce9050e328a6bbc27f051a32b26afd0dd0535354602e868d05ea3cd412f4d4f82de0e9c46f4d478b72089c7834beb81c2146c78c82069327115c28b84f692b3087c884494785fe089420c493b8e2a0c9a49cc03f02564552496c92d17b2145c5f5492d8a2614745ee48bb8c0640ea228c4970cee011422848418a2a428a32fc5591d863dd2208c5a50a2e0e0a059c15d016600aa192c65f117509462da808b0306075a011c0450cee125c227401d9e9e1cf43d182510e9e007419286450eca1e1430087330e3a3d9c48283930776008a128c8410c0600741928f4f0bae10442fe8429005209443a0873d0f461d943cd8f671d361c2417d8eb5083e0cac11289391ce1104649688410c0200741928029002e062c3be85d704a23d3c3a0873d0f463d9c208841b078224ec75a832a927700a400b818b1eca0da44c082b71cb200a400b818b1352243c0b883cb1b791046014864508220acc15e85d506d60cac734492d9082180400e83250052005c0c5877d1e9e1cf43d18f67083a107c1e082b3057a17541958368908300741928f4f0852194c2c187a3108242ac2b182fb1ce5210642087a312170eec482c2fb0835210600e8325002e00a4012801f1e9e160c3b287a310823d2c8ae48418eca1e8c3c1871d003a0c947b383d592d2243c1d18023935225a47d7890e803b0074122824104861e8c180841f058604b4170401d9e9e1d043d1916f048a090400a8023003a0bb416282c30dde035200ec251048e09041ea801d05f638721eac245048e0f74128892d07aa091c12887a31cd90f56122824707960bec72a401d87aa091400a8243048e00741398905050e38dc72280931c860f2c1dd81cb1216251a1eac245048e0f7412082431c4a391c7358e57079624b413682fb1cc50c961288f4f0e821cf43d187650f363d9c17d841f083645bc42086e90e1245142eb85fd0d020f5449c853912761cb48b68ee51cde3ad4192493b8f463d3c39e8741132524e62c9858312711a0633e86810e9d24e6251849d028614fa1eac7a305f621047a787410e7a3d9c1ea916d0e5a264a1eac7a30eca210437482fb0836107c8a285fd0bd63d3c39e8741127625641ea8f6712720f043968e97220524e61dd81d11a8a2b3c58d8723127135166a3828304f20a3c6a24d479a8e0a241398d4e9a8f39d46a349598e821cf44ac89939d2e1d3a4acc68306ba1cca49dc7650f4618047a5916a9273279458f8b1b161e14840bb8fec92170d1c6db46e98c061ba43c24905920a0a241398d50920b391c1388d5e90833d3c3d1876522550f563d187650f361bfc7a787410e7a1e8c3b2879b1eae3a5c3a7868305f644421bac72d06c90a760e3809284a338d47a787410e7a1e8c3b28f6712161e143c1871d0e5e24ec74d829d048a0acc15c8e9708360e4c1dd835f04a225a41b9837507aa114c49c8fb11209114e13982791c410f566e181fb1b2909467b38f4f0e7a1d043d1876512161e1471a8e5b1d361e0c49d86eb0dde1cbc3cd86cb22c61eb4196840504a239347278e19007a19c44c990c484a31d943d1890b0f0638d43c2829d0566106c1af8f4f0e821cf415c8f671cb624ec19684051c3609444018453218a362c0fd8db884a31994128824d007200d41418d76853b3d9c7a7873d0e821e8c3b2890b0f0a38d472d8e9b0f0624ec37586ef0e5e1e6c36591630f5a0cb4202829d07aa38f471c8e111b1e38ea1eac30307ba1e1472e83730792256214ec30307ba3d9c7a7873d0e821e8c3b2890b0f0a38d472d8e9b0f0624ec37586ef0e5e1e6c36591630f5a0cb4202884107aa0a746dd8e2c853b0f3c14e8e2f12b121064208e1b053b199414e48419c9e210470c4dbb9cf22106338829d879e0fbc6dd884510823bec78b825100060a721eac3d506e625664ac895b1d2d396e121826b003e3a5a6ddc6390c620f3c1f788451df620b412880050619363e1e483ef0cca00f44c9c8451df6094249dc2bd06ba106a485ce350606) (ReplayFast.packedGroup 6 0x32da15ec64101ae156c16a82bd057e30d215ec2bd0d86330a320c64110860b5c6324843857e0b5c616480d9a320afc62446418db21b0c16a82d70579159e6258cd91a360afc33283cb1a420934361864088fb050c19685671896336415f83cb1a421b0c335847c8c8345343fe45678c22184c34b870b0c821ada15ec2bd18ca19ac1e5847d8532159c12642bd814a156c14d8cc3103619ac77d824c828700bc2ee85db1866050c650847d057a32c44068ca305fa0b5c1f18ca918a60f2c06f89da901b199c17682c48ccf1a5c30886130d961c2a15ecca1057a101417d8ca319521bc430886151d0e0b9c1718f17015601ac410810902160bc22b2c3b703b9130e349825e88fb11f40a1802f194217742ed8eb30c262bcc1e58ca888fb00bc0a18ca11866130c2ed85dd1d6618442c785910c2a159423e866719520f2c53689db01be100c6298ad301560424035838e8ccf089463f447d995a18442c6860f0c2a15fc63f822f01a204f409b8cab094a303c23e8b071606144c5804565995a163430786150afe0eec63f822f195204f409b83cb19561294607847d15cd130e01782bd8c26183c3d48cb4828700bc61982b119460af40a1449380ba1a3412f42bd865a1854654840905e6208c42183ef080229ea0a1c02f18660ac415c86130c2a0a8453e8ca30c262bcc6578c330c22184c58b814319621afc15e8c9f05b2314c07084ef13ce32ac09e8c7e8287163c309859105b6130c654402f805e0adc15a84930285130e1fe840915c62bfc260c3b5071d124e62083c9098230ea15ec6130c2a29f434986f71182223c40688211e3a23cc17a42bb8c2a29ea0a1c02f056a0adc15084c10c262bcc30a8a6d0b1e164462083fb08062b9456983b50715036e2018ad28077078c2f881fe805f00bc01d8c370cce16342c7860f0b2218542bf80db080a050c117810b060204c461c8c2d014a0bc44108f17052e0f2c61f41438cce00bc01d85d101b618442ec860f044a050c62382bb0a7e150424984ea8577184430786ef0a7d050e0a189e4837318443078b130a2a2c320a1c6110c1e2c7c0a0c51b1629036e308860f0c2a08c411981d10122050c0a08c3d188e30e42068afb15f2145c57a403b805e036c61c8c37065a17742ed86130c2a0b1c15d8c4d098630f420681b906aa0f9461d803b079e1c445368af307de211441690e7061106e661e8c070c1e16442bf8c2f03b606e451385f10579130e0178c4d186e095412985dd0bb617442bf834f06b60f9461d8c2f1aa60f3c57685530dde1eb462142bd987a30dc2ee85db0b1e184c2c88615057a0d541f28c3b00760f3c5368af3144216a4861838b15a50af62ee85db0c26183c30a8c2f0372284c5158a2707c63efc51042bb980e30dc2ee85db0b2215fc1ae835706c2076c61e83e5187630bc0dc83cf1441036e33382bd0bb6183c2c886150ba215fc3c3878506ba0d8420b81db046100ee61b85dd0bb6183c1f284c3187500be2ee85db0c1e0b0415d802f0076036c26083e519ba130e1e78aee81b70b0415d803b005e199c06d84c10c2217742ed83e519ba0f3c06f8aeb13b604f40688ce70a262ba2260c5db0ba20be206dc2c1057600ec675802f0cce184430a8c59025a02ac084805500d632e42608565104e2764261836d04b6202c79580db112927663098beb15e5209e2ee85db1d651596308861514ea146c09287cf0fa621dc44e861f0c4216fc4ec44c38bba176c67083cb08060f8c56944c1857631640968827098613048738564898327744ed80db8802338201dc6670c2200ec06d84c1104e130c56c85650e6e22dc4ee89db027a03440968ae918c2144c57549dd8bba176c4ee4ad98986439c41349d98ad613da261c6110c262c5c4f3813d01a204b42618b10904f184430a8a75139204f4068812d098629ca2b2c61113b22b6c09e80d1025a2b64261c51318c1130606d803b0582199c12a82530c26183c30a85d10afe2c8453c89e3027a03440968b0d18ca318426084c303c6317c3d68737104e2b7c2018fe30fe615740ff81670ac9209e30a860f14f2184c59085dd0bb622dc4ee8aee81b700ec01780db104e2fac641c737116d2fae0f586110c26183c5908b170a362fac44b8ef30796081a5f5c6130c1e2c844efc5a70c4123ce309860f164207ac1fe85a70c26183c590861117d62c5a478c59d2179209e2ee85db0c26209c1f18af2904f0b042ee85db0c1e1744478882715dd23c608582c104a6090430885dd0bb6163c307859111e20fec20183e315ca2bac4988ad3076a146c1c5838f0626098c01580ab019a14fc63048f18c2217742ed88f10af61cec1048ef3112e23cc5758adb13bb0c441f248f38ada146c31048f191e21844575851b0bb617443c3872f15da169c2f68beb0b9a435a478c5dd0bb6174441340db805e0b042ee85db0c2a174406d8a6d104f0f9417cc3570f0d036e16082f8807700bc16086670bba176c01d813701b63acc06f82f98bb617441e583cf0f0e0d5c679429f8c1e185411940df8c22185453680e115d5036e160860f0c2a037c119403b805e029416086670076101414f810b11260bc436188211e2e036c14b429f8cce00bc01d8405014a0b0406f8113184a1b0c14d80e59e2e208417940df880a02942ee85db11263acc36189db01b70f2c684403b8582)))) (q (q (q (ReplayFast.packedGroup 6 0x2a92054cd01081a33c2053cc850812322a052c2b70f0d0166134838c80ab04c47af82a3017900e61f48af08063184c30a86410c2618540188a6f08022bfa018c6130c2a0fcc1fa8a7c805f100c1ff8a9e8047183c30a82fd0465002602c84c2800b0ff45cf4003828600bc196800905da000c002803104961ff43ff8f471e2e208c01180550596312c33380391891015601781430012000c002832d0062092c3fe8f471e2e1ffc4118023057202bc02a409d8c26183c3d4405585ea18442ed86150ba2042c089809d02120b7416c8055198a342c12d837306e233dc67f83530f0d0276309860f05e610143d48c6880470bb411c82c50586008c04e80a50cce029c17a811318c6229462a40a785ea042c08f86150c2202ac08480550d96184c307870b0d0e097c65f84db222d0296662805904be18d40548298813b184430a809d015601ac084810b05be0bc42048d0a813b029408b8c6680bb1b2c02e402399b2199c66a88a5196e0b7c6678c570812044c1784005800600241768143005e0cb401182c50586001466c8c27013a00f4633855b198a00fc0538d1b0cca09343fe8f17022f122c054c3cb1a15029e03280970936345408b89e4807b184430a80a8800b184430a8667000a3354611803d0152318a01ec6670ab6029466040058cca09343ff8823007a0014179403d8c221854053803d015302ac054403d8cca09343ff8823007a0bca053c6110c1e136c09c853e807b199412687ff104600f417a40a58d961844309805d8d421c2a01ec10b0079008e0018143065a008c15c8c4b0cce3124332824d0ffa3d1c01cc03905b630d201cc68d04be017416e8c2c804700240a1832d00721ffc4118022813b04dc64b400588123062001c32d0286002405283b300060014011c2cf05e61014204840d0c1e18546458c19004633e201cc239049e092c12688b50072199433582bc807b10143078615081a00f408b8c510046316a01ec60f0c2a323c67d802383a208d2002c32d0766001417982f5023e10246824005865a00c4125880510ba0ae41d9800508de008c1678910804712f406884d90062183c30a8023046610141794023992a32343358436800b184430781b901a21502001c32d0286002405283b305da00bc16280030ffa20147a38f17111e21743e48005004619c401e809d014e0f6423d843909b606e221cccd31d0e34121ecc6110c2a10dc25e81b905ea042c089811f18c202ac084805500d6130c65f41b98c22183c29c40a780ea18442c6860f0afe11bc24f84db0a7e042c09e812f0106015c628409d804600f433886d907660274237847d014d02760dc84370c22183c17a810b07b2027428c852317f10f66308860f09b614ea04ec6110c2a02720dcc6110c1e185425e82f5021614ec0dc809d99a6308436383d90536318404e87c68373184430785210a2a147c5ed40a982561f1a053c02308de10e421b85450be612f424886c707b20a6414d80a9014e181417a81b9099621bc43b88490ec61bec37b869109ed12466098cd50936334c17a81b98a4206e2002c003065a012c270867d089e11bc23e800480070cb412580030499001633e804b09c2113c00286c70ffa3c5c14d809d01aa0b3e08582f4800b3354167800488fb1994344889104990b3e2488cd3023e0bd2011ccd11d0e340a002cc13092e3352001c66f0cca19c431986310cba0cb40168003000a00c401c82cf0536206c416802318f2344c1ac8cf5079e0c32011c4e1089e11f43688d1d004630a223ecc09092e31ea1d9c239104a208477d8f17049e092c1268003006200e432e86310cca19bc33582bd05720a6c167ccd118e2336c270855f21fd0af62b38d18814b00241768143005e0b2c19686130c1e029412687ff1046313c17980df880a1ea2052c66f189a1de462740098b1a163c2c8857f01be0af400482b1187d00261968143057a124c3fe8f1701be002466780a50ab6317416b8d0a814b0b3c052829b0d8630c415f8d088013124c3fe8f171e8e11f436383d90536002426182cf98ba0b4c65e42bd99c2037e2ee85db1d66050c19682bd01be0ac424987fd1e8e1afc16682cf186a30b402e825a81bf0af40a1832d18720ae4675866b049a1ff47a380df19720ecc35fc36d01b613be309861507fe0ff453e43b39e3a096c349805d19da0b7462c40df865a0ae4675866b049a1ff4401883d111e02bc12282db05b233b462c86db0c221afc1d980df15d6276c2778c85027a339a1d9c36d065a184430983c919ba0e041898cdf080e0ecc0da87bf08022c5c4a280e10056033c4f347bf8c1e18545378913083200ac067822e8d7f1afc30a826b01b61a1c37b83ff080229aa36dc5db0ba2006c13180db0792337419587150f0d036e309861514da036c57942bd828600bc19682bd18720b1466483cb0db61ff47a38f171d0e33b414c82970c6a0024052825f18b20b7c65c46db847216342c785910afe093c12588b519c600e467784e10da231ca15ec143065a1b6c15e44938472093c125824d006200e4332866f0cd620342b382bf1886301c617849318991b6e309861505f611f41e5864195ca29b41fd8af28acf309463e8d231a22124e2af845088fb30dc15f8cd70cd61afc12688070f7e1b6a15ec143065a11f42b382bd19aa199412687fd1e8e0b5c62b82d50926) (ReplayFast.packedGroup 6 0x30e40fd8c728153000c19680a506ae0d840548cdf19d6337463980ab03f60aba055c1570d860f3c14c881b105a0e8418340a9814a0d5c2c885dd06c2059412a8253048202a40558139058e10a400180db019a1cbc3d640db85e6036c0154139815610a405480a506ae16442ee836102ca09541298241054a0a8c179811f8e52196a055c0a9014a0d5c2c885dd06c20594017825504a6090400180ab058e0a8c179826b01b7019435b80e481570014120802f014a0d841ab85910bba059405484190afe094c308858d0c1e02ac032813704d6025c34e82f3093a033429f40ab800609540548f0501c902a605283610063000c12a824b006202a417c82b5007a3cf4172403183f600c2054c0a904ea09dc60b40a999760a2c608402f800a095408f82630b1e16441c5835506ae01541968405005e099420c800304d218443098615004a194c35b870b01ca0b9c0988108814b176c2e8878680ab176c2e880a4805f176c2e88ce118e600bc0528cc8805f0f2c0fd8c39058233ac7918894800b00bc0028c8a805f0014670802f000a000c02a80db03a204e460c869d050232a412a86b680ab00bc0028003197a09dc60c81d101b500be06d802f013a02a2017c003000a0aec0a1858d0b2218542bf802f122e246402a81db053e05ec055826301e201ca02ac6151232245c2ee81c711c201520a1c24f19c100be0018005005e0aec1b88143049f33e413a828b049d050e001858f0b220ecc123831319f20e3c13f828b04c632a460c814306ae0d540558451130a343463b85531a050ece2c786130c1e16442bf838d0486098c1d981db02f602ac4b589911f82261a1d9c5910b1e0e3413182430bba184c30785d10afe071c47080ab12d626444c38fbf085217b42b1898486e3001467042bb8576338217cc2f9197609e467e42f984ea0a3466042bb99f20a34683402f8bba176c15083e5005e0d5c15d405580aa0a7a053c39f013500be01780a685eb30341408c7e85e71934133802a859f00fc032809304d603247c440af8d3a09aa053c2a1000635dc1628f2504b500be2ee85db05420f941a982ba800b17742ed8eb30c1e1854002802f015e0edc11880a6805f001401782ce85e30a8c85b42cf8b1e164413482bb06ba0d4c39687290722090c132865b1d2e0af615282c48577176c309860f0ba20a763d4878284d3176c2c785910ba20e3c1c5824304ca0c5474b878706ae1cb412e82c4815717742ec860f0b2218542bf8231046601540ed818100560a8c07680c9017901562ee85d9026e0152017c6130c2a25ac4c88401123100163098615015609a40178005155509a605586130c2a2a545bd840116c9096e12d8cdf194609bc65c425b84b6327c13f8cba84b709d41368ca6849f32f460c824d8d3a0194135424b98ea09d463742399a360a3467f4235990a1054678411f8b1e164426040e5823e0394611413998320a3c683411f851e0a2c67e4117822632e460a82711945044e089826d04ee303a089cc110502327a072c28d051e305a06dc60f0c2a08c202ec5dd0bb621fa01ac03500ba327c1418cc080bb09e41368cac806b328c6748273197100c661e82751869000e0188003017e17742ed858f0b220bec7598035058601746708cc902720f2c06d81fb07160d54639405d800602fc01882fb0bb61774759803505860b1c02e825504a60904202858f0b22039417888211e2e047c11a811301da03c408b86490ca61b2c01582e304d60c4c1c5423585e2208478b8ccf19f2028444988a10d8e0f3c6858cf30cce0d5c683874d1a19047e09c834f199e33cc1e788a080bb184430982e100ba0b9a072c003017e00c417d8035058609541298241058e176c2ee8eb30bb2042c087811f01ca02f462e82e70d96045a072c03105f6000c05f85db0bba3acc01a82c30216047c20c811904a603946098063053a07ec638411f8c1e18541dd8139045e322a072c0030232042c05f803105f600d41618253080a10640728c1900c60a740fd8c7681cb0f2c07288a0806b047c151803105f61014001832d0bb6174411a8ce1006a0adc6ca4235823e0a8c01882fb000608d46708405065a00d63088615195200d43ff8823117a0bc462e810b023204240318c18846b047c2ed85dd1d66000c15b85db0ba20aec17c858f0c26183c2c8838b0472092c11a8b2115e642d4571424b95da2b740dc8b1c8473184c307823516423e840fd8a2b030a31da11ac58f0b220e2c30782350372439c577423595a63f0456f41b98e763fca0a1c5d10afe0d541ab8d52823f0a8c15285db0bba00c475982fb000602fc0a1811f0595050e01885db0bba3acc09c82450b1e184c2c88615037208d453e891307fe050c5354235837200c42ed85dd1d6604e4122858f0c2616441fe8401128a050c57141b98062176c2ee8eb3027209142c7859101b624c40a1c38b071e0c541328e968273184c30a83b501b613bc535840115c5047e122825304aa0adc6db81178b1e184c2c88615023e04e453e891307fe045c53541398b1e184c2c883fd0802251408b8ae2823f163c2c880db1262045e1c58313062a3cca089c6130c2a27244f3840113b500c62ee85db02263acc0184113813a343a057c409080e337a055c61501560fec1fc83f5152502ae309861501562dc41f98a9c8157184c30a83f107ee)) (q (ReplayFast.packedGroup 6 0x125c11a489587ba0e0417148938a1214342308542911f17a4367888e9123184c3b88ee107c5223e38484ba90ff0ec41d58ace90bb354c2d98fe890871ac4243483d84820d8a416c51d1409209638e8f8690472f048338b96904335bc0eb480d874a0ebc5184807881a37aa402c3fb0f8e15bc76f47c9832e1cdc3e487bf9de6203c3df48038b82420a3ffc32907211ff63a284671da91f261d785af11a21f6c3aa834b02711f1e39b83fb081e125442585cd11c91efe1fd90130b9a3f3a002c3f3032e001475182948f7b3bcc40782070b9a404a3c7c5af075e1d62318c631072e2de23c4c7a11e5d1d5e39c873716f51d4e215854b0b311bee30985490c021d9405846f78192033c01546e18b6a05f47f046558b42195236dc2d50f3d1b0e07882630cdd1afe166838e8d2f0c5c0b2c1a302c91a362c1907c80e7069c039438d848e090c1c646718b023e5a337c46500e50aee0488309057519ae252849f0cee1eb2333c5a11eb919962a285f310c51976390871f061a18f6793863c8acb06a42b2456d8ea615b43ad46559fea1d6a320c36b06c61c54195463581fe3ae2319c1a70112075a318c5ab0be610c43918f7e8c0b1d94599912d0b063bc22ecc5b70a5618a22e8c1b10429164607c87090a15163e76d847e8aff182c40788870b8e404a2b3c52f0c5216042c285070bca083a2adc5f321ed151e3278243048a195438582e28a7709e46a845018be2430a1cac19b072913d62d78f9c89df16bc80d44cf8b4e4002261c59f0f110bce12182f2898319d479e44b98b5e3eea257c5af1161056e2a3815a884f109c257449b884a1ef222fc42508bd125e34b8e9a892717ec8bb4491834a45ea246c3b521650f660d283d8822716c4089448b8b7245d223ec2231ac511ee2d98f1488a31d8c1fa901288731dac7a54421863235721f8c50b0a1211a425c43d9843635b21e7c5491e050f2e28b845709e90ece2f480b70a01019e033848d08d9092e29084cf049623c21b8c1f10c2a1dac30185e886c307c4107435f8956264a1abcd31080e10246f343098c9a191435b43078b6217e460e42f9885a10ac29780f90a0d0bde214842b0c9a19142db85370d6e127211cc53304710bd611c8998859f179c3c242359a8a08d44538e190502355215dc429085616ec25142af88021e3c145c57b040909a6180842084b71dac3c2424f8c26152c21581558e860552126c76b0bd1092e43a889c847310a421580910b76127a11acd451ab6388c1388e4082ab06a42cc414383620e3a09cc3af228d04de15082c506ae0f72089c5f90ac5043e2dc8f3e81db0ff47d040db8ac2205c7e140ab8b82173478440a98b5e3d647dd406f809619f4370405593fa0ff44fb403d848e09141f240358e76362a018c23b114900be74d878680471c44186400583d63f3a001c003000a3272001c00305f60272002c00305f6008a001c003000a00bc01a803106ba00f417a841518560a0465a4031805e00142e885db0f0610543c38035000632140188f2500aa0a3c6064055806a000c0548281184500c62e885db0f0e00d40018113049200c40548279051e304201ac035007b001411a802e806b001401783b5006a0934055806f0bb6174401e84150f0e00c463f403d80de176c2e88782806b02ac0378005005e0eec1da80030bba16440548279006a32a465e824104a60d3c1ad806502ca09ac06d82a305e500d60378005005e0ed401a803d00aa0b84173806501cb1a8413540558bb6174415c8786806b000c03780ab015209e4002802f076a101407682450546015401a8c3300ca0b641358c530c9a043c17b8825105a04dc1a881fb01c904de659832d06d232940208711079200ac0aa830c80ab01bc02a40ed800a00bc1dd83b50bba1644161824104a60d3c1ad816501b631bc0fd8c3481b7019413580930d420bcc07682e6815300bc656835b014a31ec16080a88157000c002802f076a092409b8415015501be06d802f06ba00141da8003015601ba09bcc7f04da0a0c640824d19250396636826d050631bc1268c7a81b700bc002835f0b2217741a9816506ba0eec1da80030e5a1de416282cb048a00f416780351e7a0ba2055ccb504da0a0c663824d1a3d01be017835f0b2217741a9816506ba1c7400283bb076a0e4c2ed8eb3000633746398ce100ea184c30a83c901561a9c1268cb906e628e45b88a930e6e16bc0cb81c100de1d5a055c03504860b3c0fd8c38815307ec6244031856e199c171402f800a000c2ec858f0b2217440178d7704b6090c34e803100ca09ac1c5841906263a6c16282cb054600fc09b802b012e10a424d84e301a900c601880a919460a1460a40a9851609fc607403199be329c1408c16805f0014202800304a600bc05482b7058202ac0188ccd187a028409c82f901ca019413586a104721b1c14d8f1710420bdc08580931912071c0fd8c74806302ac05482c10006095414680db02863c1406d80310155050e62481fb18f504e63338f2505c5036e00180a9056e00bc2ed85dd1d660d541d080db16de0f2c1e48cca81b7176c2ee80051d66101419686130c1e18546678cf3079e2dc45498b6d0be2078c41583ef0ebe21144168308815702a416082b700060cb466f8cc918720284055835506c233746778711079e0a5c40d882d07420c22055c0a90582) (ReplayFast.packedGroup 6 0x1e7c4668ce1848e09141ee4c95901a32545184cdf88120bf46f84cb382ce237a64ac8ad0b4e0ebc19683c7032e226c74f8c951f3e059c26e880b219e2e3a518c3e914620ebc0cb90d9167532ae1e28dfe91933a3c46487f4975f2dac6528bae97c71c9c65e48c9875e232464a4a3187d202ac1d781970b4e22b444d8e9f1f3e059c26e8a31219e2eea518c32d075e065c44d8c9514612c0e2998cb294b318047c34a478e5e3dda51ec601160528c63b2898112fa2dbc867904117721bfc382872f08f6434a406cbe5147a20341f68a30901b28f4406819721b22d3a51eca5917c6291c45688971de63a644058a3c948f0fa45234be3832e0ebc8678cdd01560ebc0cb81e3115a237c44b889b02ce3bcc74f82030382035c03a8cab0f5210e45f14cab97c21dac39786010ad23a9c6a9867d0b061e7c65584d709c2052a655c429084232ac2274cdd87d22e9252cc5a70b5e296266dc31106d133660b380bf0075335e1c9875899ab32e45e243e78e8635641c882db07cd334e173806b04d52cfe33e867b18392c9e59f8ac50d2e2c9a668c3a315a932e635d8e0f103f1ac457e47d78d622c7a32ec3a9197117ce0cb8ea5040511662f985a10a8a068439c860d0d62195434b8c110fae23444698459106a203c7638379202643dc3b0865c8d2f16ac83a429983e61a5a11ec23d0e6e183410283df0fea1fec3b0875f10e2218447782990eaa1d642128793103e19843448f3a999f41ec272444d8d7638346d681fb0aa6361470384d9089912561fb81a10929333629a83388f8320dc1bc87258606443a155c2ab00551ace39287c10d65332e065814a999319140154c95832e3252663c3c31bfd18de1db8636998b0a9c1f24cc38622356445c839099830c343fa44458e320352029c4451ade1c648a78052997f144477a4cbd919a410265dc31103860f741228c1e9957005446640ab8b4e0fec39b81970f7e02ac44b8cab07bd32e6358856c996f2f643588b0e996b0ebc8804cb381a2054a658c5270c5120e639c81a1107132b625982ad0dad20e61bc8839183618bc6564caf9882234446d8ef3183632b67478cab8b861872654c5a721e5329e2b7903689fb184c3a181a91ab213f42cc4ca58e124102651c1671f3d14ee39c839d07ee06841be8759081e14ec1044ca188aa41a264fc3251005327621784a099330a842ea4c979d321ce41ce908a992b1ce41fb830c991f0eb4177840e991b144c7f84c8b87ee2dba5bdcb49072e2dea644cb4707522bf232ec1570cb931f61fd8c7c95eb2dcc1d08af4990f2de41d08afc990b2de41cb8b46990312ac62b4c7f834e119263ec7370f8e15bc6304c7b8e8a3f7a63ccc011e622d8263bc61108c2153439f859898eb0bbc58f4c73875a0e7456f47e38a1e1f8a638cd6f03b531be3a18d5898db19f42254c5581ae3152634c83518d119ae230852d0cd5047e396811e98d323443334c6786821d42632c5b70a56189a631c2c505861b647db4c4f9e3e313c2274c619dba1d5262fc3f71016290a62ec77111220f8c62dc6d50975316628a8eba98af145427b4c5585da05221a6c5b10699314e2db84610a56127a628c25505891ae621586b888ef11dc4304c4f8cfa0b12626c7cf0249231e28f88c6989716c438c8b16986b1da461a4b67a04a2d9a1dfcdff204a0efa624c4b70e020a9436b475b90e221a43ad905f08fd213e427840e981b0ebc2d7873707f6303231ac4610c69311e6958d2f0c4a3492621c7430f39310639c839d0ea930fe2558664861b0ebc4388e9f106e12e47488139052a0de41be871102ae0c3261ec3fb07ee2e52619c3f3186530ee3c3902d1d2d0c361868f130061202e188910e89db202c276830c98731cb439488cc91930fdc4644ad98e56354a464c739032e23241a583352182451a464c739032e3a444648ad8986f1cac3758786986b1e143c187271d2d30ce1fb8b6c9863054c27f8148985f012434a4c2d868e38aa615c26104d51d1e32686570e8e1d4a614c69b0d69309e323864f0d6d30962d0904e984717242644c2183520e3a464c333119128961c783870e7e0ca24e2ca2500fe271260cc80f0f251a160288684982f01f45734c158132350a609c6810895304639b876308023f12607d0b108060de2606c75511a23bcc40790291f9d3026296900e980f3e0c5194beb8e8a1cfc74b4bdf8d363a6a5edc4ff0a712cce8338ae2962f16c41a68ff70225119623283ce9627090412282c2961b203c8094b038e5e2172580c15f07c12bee15985d495f30e04170467f8cfe095a56ec737032e3f4a56dc5830b0a0e2a56cc1971ed92aae07084f680ab0154200840313e1024e0318092953f1ce439b8ae291e71ce44794a95832e413253ac67b0cfa15a2537c2fb083127762d085ab17bd03ce07981508d2b1a0c12b463d86f20df418686950c791fa63fa87e893b30e8c39c8871106e3a441bc871d06060d9a4c8c7f51d3e13d24c2c7650f09251615082e69263184423083ce85c70a8417146558d6217cc21886548c6b18d42858919820a00aa450c5a70bde1c8c45044df8e6e137a489c25305952446200901485e30ba417882e691e71cdc5cb48e5965a22f62d3861d113621c474f9038916b25944b4802a9163128c83184a0914f080c06b850c914b1ce484648a18a3a10c48058382913b))) (q (q (ReplayFast.packedGroup 6 0xfb456748519c1e1ea42fe85b90c5207740a2840d1bdd112e0878b1e80730b4401c43759e3e0dd4225481587da2b423ebc8ad112e203c39b83fb0f7a1e4c40c80d70de20bb44a247bf8ac63fdc6a9450387f6380a27ed08f10a111de39b84770eb2170484844778e6e3f12204c3e916dd0f161f98c8a85a30234358846f0d76380c204847685270fa41f68b3a847b1c8c32a4005800a28a4002808d08de1aec35883ad1bfa0f141e1880b1955001604682d1000a078c1df8b22800b0ebc0cb808d08de08f435d85fd05a216ac35887f101023f4c6fe800503821cd42bb83c507861f6c3f08ef3102a3b64242850f0c5216140f18fcf17820c441c8840904b20a4a23bc2fd1bdd0efe1d781970b56183439b87bf07f60f7c46887db1f9e171c3ac829508ee1fd2168cb67047b0234237823d078a070c35d8dfd0d6228a458f911d159d08f611e82d110163ba2168c23d011a11bc35d83bf0fae0b421dfc23d115a225c7798e99077e202c57043bf811a11bc11e86bb0d620b4666d8dfc847b023451883e915e217c43da8a4a83870e941d683af143902360e185fd011a3b5c11e8b09075a17f476b8b0909fa17f42dc86291dae043c2dc82d10aca0edc0a2835685a32fa41fd873717c2252c5bf423d811a3cc40e1810f0bfa3b5c46483fb0d762da470141c3811a0efc0e182d10a0608f24a7c3ed129d08f611e8cbb07f6339a11ec0910b76159463990ef187a3cc41e381e30f52326c6a182fd054237c46f28b9303423a643fa883706fa09dc5908b190b4208f24a5c5a112950a660bd8298929706843f490b10f8e21c41be82791f79140e04682d1077e140c49bc3ed16bd140e7c88c730a0620260d0873907ee3a643e0c7c10fe9140e7c88b9285a3070c04682d1115a225c7798503101222b444b8ef3126e078c2d385bb01222064103820505da035c0c981510292075c28780bf1293059c46248099d320fec5cb4503915a22642ae88971de624dc0f185bb012206a40eb8167007602fc3d48cdf12910b4604681c3077e140c168880901220ef476581d503461192404c76b08f6202445688971de63a641f68ac0926f22b444b8ef316d50b46281893705a1252640c8c55040d24de45688971de624dc1a8910e926f078c2dd809120fe18cc0eb8d5903261c14101826b01ae24d617e82a105c1014e2dd818300a5202604883ad077a34ec76581d50b2e060c12b8dcf04e20a046ee86db1bcd140e2dd80910ed606a42b281d7049e09461288465831e011c1f3c04d079f0bf4871425182ba057c1f3424f83521d0c15f8d590b76093c309876b0a9211ec30083cf08ca09442318c1f0d9e0f9c18f865a83870efc04681c310122df42818be707f60fb45a683b7160e0eb46fc480983c6068439c83f7073a3a6424a83ed0fea2d3443888371e620df44ee875904f22c1a281cf9107da2d320e1cb4b011a2024042808b077e25241df808d1012022c0428503076e252c1d68935126e307c0e1494b8f5237fa4a4c3ed129625245d0cc1f1d6920265a588090a061ea435d8e0f16d30fb43c04809811a06a41df8565076e2022281c503169722b444b8ef31d322dfa281c3bf011a3e4427ec3ed169d0afe123824307210ac63a18d590a9206a430985b50b32140c0eb8167049e18043b584fd0296054405f82bf05621e1c1f183dd03c2436c393872b048e1bf449644fd8b6a152427e853895af1ce46348e92901b05240a980d70a1e13da1dfc08d19ba0efc1f485bb012220340f18b6d1866068439c839d1d3212541f687f5167221c441b8f3106fa2edc2d0875904f22bba406c56507da2ce21dfccdd07d20fb404683bf0b4e16ec048880d1e622d2c5b48533115a225c44c8ef31d8e2b5c2f68ba107263b2c0ea859502ce41825d0cb69174220641768b0296d31f245b44847908e3a625d0c3f716d20bf45814b4b969602325b5c3931d96064c0f1840704092d2e2d385ef0c3a225c77983bf1d322dba56bce9916d5203659287c99d32211c45643bf87da02442dd85651675023604683bf0bfa3b5c52d43bf811a17f476b81970b5e0ebc40683bf119230343df87c90e3a1f6c7cf8f4902ce0d345a548c987da2d421dfc7a1077d203604685fd1dae20341e38b6703c6232456b4b818e5e0d3256bc80b17021fc456b4b679e7e160c3c4480d875e16bc04685fd1dae20345b381e307d244045d3816702e230345d0871d06992d9e04683af0f424094663480d87e60fdc1fd8b67174d02360468c5f101a0fb45194cc38e4e41c265dc3ed16c1203662f83af101a317c1d783c5081232ea62fc08d1986317c1d68a2699cf1ea47024cc3875e317e62f8cc31bf2336e40583c29987102440583c319770bf46f34c5f811a28c61f48bbc811b023451882dc946f0fb451b480d878a37e216ec3ed146902366738a31101a02343d48e0507f6317a046c08d07860b4617e8356811b1dac188874320820f7466182d105ba06cc046890f197502360468149008e01240258cdb0982448a673ca311955338e1d285a707ee32bc19a8838992b1d9464a4cab87d2292a64ac74320820e3c16a83568b2311842c846c3810e06cc3614a31901a28c464a8ce3075e1ea46554ce3915a0ebc2d38197113621c474f8f9f02ce338c86c90cf16b5338e3b5847b0c0216cc6a985630e3a1c9c21487550e6a) (ReplayFast.packedGroup 6 0x157411c8167007602fc0a580d7040606845bc4239812216ec5848533047218cc0eb86710326129424f8203184e110406b8ccb0055093e2dd8091077a3e6476585950346127c220818e810b159431b808b010a05ec01584b50196333a11ec05f000a08f42998bc4847b140c2da805f13ba024469a843d1fb1017e0028bcb049e11fc2818005047a017c0878757074218c45e943a180be140c002823d021e093c23f8bd317ae2de44c6898908060e8457e423d849e11fc281800500be17f42dc86290a1e14bc450832d17a62bf4644823c91432f4c5a38afd179e18dc35884570eb7059c261424f800a093c2fe875a8ccf096437882e480bf017c333447f800a2f2c28188a1000a017c23f8f31158a2f5419c850f0a5e2d04468887716962d0a5a6c2fd22752d2e2d58afd19122f3c3588c1108ae12ac65f84f7173a1bc406b82fd12892d0e5e88457095632fc27b86f101ae0bf44a283eb173d2d06002850308fe22842d58b410e6e210c57e4b41958a00145eb4ad588ce1662562c503000a017c0878bd491430014300824f0eb73b5c5e2447f9e622d1a02fc75b0c2e093c02f8503000a11fc4508bc9127b3b2474648a1800a140c30b805f049e1d6c23f88a117a5210e35883a90eb111fe2d38b41168a14742f78fff08620e0c0b3889b10e221a456286b108fe210c243475b8c2e093c02f85a70a060014300875b0be2187444d88710b6a11bc2d38b27113e1c7460e8d531e86013c22786431d0a37d244fc65d114a2b523adc0050a06185c12788510c0216d40d485490c261d0c2cc8455103e2f2c2d3851d0bde0e0c44d86c190d216d43ad90890909093e002824f17a90a1634d86b6849f093c00285a713ba0a1444f86c0850b0a1428185bb0122169c02f800503523b2c0eb839302ce227c5e68b4117921cdc87d489f850a169c02f80050bde18745a388991d8e3e545e946c18d822f32142c05f113e1ea4281860100a611ec04885a7000a0ef412b8dff1a8637645bd82850a022b5244fc0051796140c04881a91d960e4c23d805f0c02014c12b85a7000a17bc3d4861d1a86376444d8871168e0d243aa856d0e6e0a2457f480d8ec61992127c24f0ccf00145ea424f800a140c12780911789093e1278005179511965a3866717a509462a285571942221a127c05f0bde140c002824f077a07544068bc51d96068c2328250901b140c02f824f077a07540b385ef0b4e00140c18bc508f6095c128861d1132157401d80bf079d09462d380051279093e02f87650a0600140d4824f178a16ec7cc825100be001422ccb4705630fac5ce424f8a06116412782b088b3140c0d485b500be3e640b386130e8615242cc84550bde169c0028bc5113e187444b889910ee157401d80bf08b22d0c1f58b9888b312ac17e880c87430e8422c46c18a022dd202fc00500be2f521bfc30306fd15f62c1906e80bf017c2d585f10c3a226c438857d0d2e001457e457d8be2017c2d5861d113621a4438846f0a063cc400286c116ee2dd47ff84310a3a059c56a86b1090e15f4421c0750aee335c0ea46c18be2017c2d5861d113621a42818f31000a1b0403a8bcb0a3a16ac5e98afd0862210a360c503076e00145e5850303aa059c79880051ffe2f4a02fc00513ba017c5ea42ab983e0aaa02fc503012216ec2b28f31000a2f2c5bc8bd315fa078c2f885a70c3a225c77981a1040618342a28739110e017c22a8989131a226c43888991d8e21b47de8fd70d4e1a2c357871f094a128c7ea850f085e2f3c2ab84ab01c605d40b58849098e1b047dc4b09834605ec0eb493d8c3a225c7798b7920ce2e72403cc670eb1140e49e8005100e140c88387a10c063b5c5e2819717ae1cdc7e98afc95ef1c7414e4add82e21562511c19707563eca464c015004e0622281c00514a623242fe8ed7000a2d9c2818005119217f476b8a23178a065c2d78afd17a60ec47624a4f8806026a511ca23119200142d885fd09062bf2511c8c90bfa3b5c4eec0051789252e1d18fcd0fd125063d48438927b001452948c9800a201c52948ab8f521e12428c46f0f5232e2419c71d2159201e002880717aa17c43da8afc902b12fc3324807832e00144038afd17aa2f4c1d890ce900f065c0028afd17aa2f141d888df1a9e059c26e8b468faf354c2b485b31e3d1eb63b29041178a1c24356c517179d1aa63d68f8d0cfa1eb22becb731f462dda281cbcd17862bdc56e8a4e8897112c51183a9145d112e1d583b115890dd64558cd114450c3e03a848485a30fb45b1414587da0fa459c408d81a2052201cc6f7058d0016168844b073a2b84046800505a200e42258503074a0e741c983c708de1aec0d4857d0d5a1aa43a68acf128224f45918f3106222c6c1878b1f0bfa351c2dc8629196e0dd40ee8431028a201a187c5f507f6078c30b882b0dbe1ea43b0875f02d637dc79d8833061d15f61c988508a070e7457083a51f222b3a225c1e305a2001404685ab0c1a1f5c2258503153e2b845918b1f03420fdc74c85fd0b7218a41ef87fb0a5e171c2be84571629140e3eb803905a20014046846f0a062c7c6a38cb711923cc418883b716360dd46fd45038896023423786bb05a200146fe83b70a062052225c7d705a2112c00247d780720b4400289dd12961f5c59149dd915a225c7798e9905a22b824a5cf911193)) (q (ReplayFast.packedGroup 6 0x83c3b4825d0bd70ee41c986510e3612ec38e85e90bd6169c654873908fe29aa327c257044a02441808b030b7603cc33582bb05720b2c58286b70d9a128c25d865b0b2616343b3871b0efa17a2296c0910d6e448a079c0f305730904121864f0c8e024418086b7046a24fa079c2bb044a02443708301160632f406780c90dee1ae4319847b0c0232ec3688091044a0c0437b80f3019e032435c913100e60bcc3b487870f061b9415c87a30e160b9a1a2c5a721e100ee0f18345007503ce29680f2999717c401d855d1132187a664c1e30b4e17c4839420b96be082c5de4cc78b4e402265ec091044a0c040a486e10c02014c8984bdf822e2f7c11a4cbb812216ec24f84a3025e1adc34e8072997308940488f44996f088476b4c89a2fa0492634cc6919110a5e14b8f2d1e3932be33f82c699471cdc39c8b2e83bb07740ec8063008202ca650c2411992095a64ec1a504360852410c5b50306208264dc1a5224d12161d990b8836f16b42bc81b709092d2e28d8b4a9927277c40b845089f321dc40784f8992316bc1d78754883b0ed420e435d86ba1a52063c09f018d322e70f8e2904f23852644cdcb1b9e0a346ea4c6998d20a0c13f8dfc98d337bc1438de698cf375c6d185531ba1317e130909c98ab1d942fe87a10f0530ee39d837c9867149475f4c278bde148430f4c198c1217bc840477f8c021d943bf4c1782ba06222b8c40500bd13ee2b884f110c513e627d84f90aee40aa2b3c0f70ace08842e985d70a0e16541074c1187723b2a5f3c897101e114444d873703360fe41864bdd834a087410a4bd18026003c193864b04d52f3603d8c1697931c445ea43499b820d246d84bc382e244025cfc19721952e662f888be971317c430e48a787f61ef2338c1930b2a229a2dfcd61197915ae43b8ef30ce107363fb81cd10f615ac27d42098412225c2df45678442159a5bec59d21c905960f98164914316744504b7b8e7e41c22adc59f0ab518ce2dd863296ef0e8c7e6465f8bea197a5bac5ab1e412dce2d7903896d714648a54b698b463b125a5c52317b9188682b879c8b8712cc36b42af83d6203c7798763055d0f7e0d083de8b7f038428d8b270c42170c2df856b040e40f45554b438e12356231bc0e10a36187c44b879f1de621dc37886368cd30fec3344b418a360822593c51b0c3e082444b4791800211a4808428b9de6203c3c887930b9a0a2a582c2c70cfe0b0a4f0c9e100fa2c12584c2a105fa0b1a565c42d085213aa1ccc399081d1ab63568bc4873f01ec1cf43df8e760f7a1cfc39f0381082643b8ef301c2082410385791fdd2b1603a8c9c93bb1d0c15f8cbc8d531d948208c390e0a30ea2c8c52d0b21038e07186f51f71012e02586a8930f16ec89181da8acb169c2b2447599c611d246bd0310e52196c3969030907b152c85f48399832225a388cbc50a4627fa0b2c31d02c91ace1318ee68c1b091c41e45bd811e3b3229dc0891d9914a607c85290962142223ac5a7195e0e741fb88390e22068446b840f0e72183429d861d1d1a18842e185bd1d1e1fd4438883710c21d641be84750cc21a2c13c86b28a77225c44d8ef3106a21c429d491989ce13a42af905291c3065c09c47b18b4e2cb43d88b8e914317b42aa489f8a362e2a428c3b119451eb63088f72888f111c2b1475781321aec11a46db81fe246235fc2e105ce099456546378c6e1afa360c70917111afe28d90648ce3038483286378af213ea2bec4b10a4a42122b2c3ab1f3d10fe03f86b109090ef628d85ef0706225c7798877047312ac070906c839b1fdc779887b112e4562042c43f09c5017e281805f1a8e00140428bd482971bc42324085810a08e423780050d76207c0a583bd0b5611bc2f8861d1bfa226c4388b270682227a0a5c0050472207c23786bb010a16ac02f86030a06351c0d4814b0a1e17c41c188511926324444d8743039a2f4c49e8b46839b16ac2da8d570d81052e28180050472207c23786bb00be351c42887ad1c11032e6b58e3104e23942042c50300be351c0028bd5010a08e400285f10b56187444d887116f21a5c57e40bd8e3a3a9a042c50300be351c0028bd50a0602f403a83b703523cc411c85ab08de017c3018d47000a17c430e889b10d221443a1838d01a2021428785290b562bf45e786b11f5102160458ccf085a179425a80851ebe073447040bd8a060edc0d4823900be00142b2857d03aa16041c6817b030218dc065814b0472140c02f8d47000a261c0d4857d071a44c40a486bf049e00ac25a80bd0bce21441d0c6db071d052e6a389870741032e6a38987076e07540c0817b035215f41c68f3108de180c065814b199e12d489740cb9a8e261c1db81d5030205ec0d4857d071a15942c080ca8c6f140c1db81d502ce017c79882390b56351c00285f10c3a22647638bd30ab21c7430188510eca18c637787868197032c01580f1049d11fe2f89093007511963b290408743032c097802b049f098c039423d9ec2156211cc3a10472017c4ee85330a0608f412743a18a06017c6a3800517aa140c4ee80910b7606a40eb81671d960e4c11c805f0a6608f400285a703c617c430e88971132226c779855d10e200ec05f814b01ae080c2bd84648473017c2818d47000a2f540f1850313ba02442dd856500be14cc00285a70be2187444b88991de6) (q (ReplayFast.packedGroup 6 0x432469a8557171d32a61d288f307260eec3ac8ca7165a2b8438e87230d622e3c5bf85b50c0234d4651cd53170a32260b38f74982b17c41d28c150b4e23cc052838316fe226c4388947185b0e4c6588758982b02945bf851701f22e2a1d2c3a518592ad645688991d8e17c455a4133834a086441481331ebd2ad660a80c5170a0fb40fd8b2d0f123cc438e8b7d171d0e961d283e916de0a8455a4c159912187a5a6c0bf018a2e14377860309ce1e1c217871d11410e965a68b7908120e945c9896512d21a725efc2390fcd2d361d2848b17250e9600e83a515362de460a83c51ab22f7c4fa83ed169a2cb260ac79f0e122e2c2f883ed164e2cb44fa8b4d08111e7e3b2879e969b1c144b28969187210844668e9704aa2d325efc5f1078a35643b88bde874b185c2c187350b4e30545c783a5003a2de411988ad19461a3444d839310e21d5438e8ca899631ac457043a58e6a165c2c183a5185b00745bc43a58b4e22b444d8871185a0e943aa871d194632a63008d5299470614626c3ed16590e961c983a503b606145964c2d81222dfc57083ad1f95305649e8b2d003a2de43b2873d0e8225944b483e916de3a5c64c8eb505421e1475385e50f2e303e36b811e8243035c0904bed81ea4492427ce9f109d2f7e31b870917152e0e17f841e961707c45b783e9224e2de2406c55d085e07a40ff80bf0cf200745c28b97097e2032581cf371f3d19e630186ef208519ae0d2866a850b19e41424ad7848e090c1c34ab583e21dc41f140cb956a385c13e80ca956b092414480ca955f078c07085f2953f1cdc3c94a878bfe10f42714a77820e1e7c2f185e70a1a165410b46058f42181242ac8550c390eae39183ab18490b361888ee7059a0f7253ac10d0379295e29f8d350a81280e0b3834c892b078c24a40ad815a03522a6c54d0651278676d8f92938b00fc0eb41558c260552447c243048a0b923cac6130f2a223a49fc0c51ae90cae009832a86930d241a58c2c9117022404782aa8f6308646b447898c061bbc753477d834a08741b0438988260e22370c5fb19610b3616684188da306c410d8491083208540ee82d30b060e3a366c1f11d691a7662a85fd0f421dac3c2867b0f123eac75546738e3a3152335c21d0b722f740ee82108c9f169c8038450837f066c1d181be8c7f35bc3df46338bf235bc58b4039862600e22f5c1b10acd163628991571832225a2b3c2111e22085a296c4231115133e53a85691aa613842d9904a8103133c4f0808100f6280a267c9c514ad058635d867502c20d4c38a86b70d3616cc39944998932369c6d1826d1b49126624c81fb1af112660fd8d7f04da35ea247c4990d750f9e1cd90ea868b14dc2db8626864f089c6c742bb8b5a3d3215cc5bb0d7200ac044849e84d7042c03e8c14826704cc0f6820e84af03842b58c4c84a308a46c7423990ee3bcc0f1823882bf14bc2b3415d8e76303a097c12f1b6a0ccc713412f868e0cc46df40f388c6128a052c0f3221e0292079c0a5128e0aec1dc83bb057203cc11280910b7604bc0ae81d703460c9c321864b0a5a3d0c1e7415d844a03cc15c894707760aec09780a502be0f9c0c7412f819e3a0c12840a5928e04bc05283bb09162d7a097c2250572251c15d812f04a2059c1808091160603cc05280cf07720e4c0ae80eb09162e0c5578ba915ae2fb2128c0910b7618cc0eb81a30ded057611283b905760e4c075848b003a057487790f9171a2edc8708c0084172b341f58aee825f251c1dd8c9b0122089418081530a6e05241dc80a5025d057654c8aaf156a2af439d90f8825f035c55d820b1725045e0ae81f6814b169c1128091060203cc2dd82b9057602940d381a30dee17c40a9850f0292035c0d481a50326181c1c188971132226c7638871022e33247ca8a7b15362a3c7de873919721a9c0b38250822f331c55b40a5844a024418085bb03ae0294067804d059616ec04882251d960ee405281d70602033c0a9850f02ce0eec1c980f30be2045c353801d0689045e04885bb044a075c052804f0946118c2c98ecb07720134067801307760aec15c8e970ece0c041e78323083e1de438d40a5a24e007408b863f044a3b2c1dc83bb012216ec0eb80f3031e006c13585f1014a0c0458181670726169c09781e308fe187405f889702923bcc06b820303421ec2097c257046a3d0c250850f025d095e54f8a7714e643e4534412f956e133c54740a5844a3b2c1dd83b9012216ec0eb81170c860c0458180f30cd6059c1c986a70ce619d40c780a5025e123c0a8815301ae02fc88181ab04ae17c41a2c34519460d1426790f484af00ec5438abf156e2ac439b90f8807711fc2b7803a825f16ec2a783b90b32440c34c4117844a3b2c1dc83bb072602442dd81d701e60c0458190ff04ae04bc23184a3093e1a9c34e850f0bd61a6c30981170b1a17b42f78b0a8bd7153c0c7458d953e0d12097c2251d960ee41dd80910b76075c079818f003609ac0af815d0a9e008412b8301160643fc335816705760ae432780bf0d9a0b143b48e970d6e2f7c25084a30a1e04bc2c9858d041e17aa366c2251d960eec0488301160616ec0eb80f321fe063c010854f02ba057c32783b9003609ac12b866b017e08940488301160616ec0eb80f321fe059c76582bb05721adc11a84a10946143c09785930b1a) (ReplayFast.packedGroup 6 0x3fc5b7803b148205c42f885a90706226c74f901f032606f4092c07b15c103fe01d8a4102e217c42d483831132181c1f480ff16f1037e5c989f5087e00ec52085f10b520e0c44d8e9f10d21c7406f8b6f0c0203a45c28d3501df2dfc03e901702ce06ec0de874d036d03a601d8a410be216a41c188990aba0fac59681e911363a7c4388f7502ce13745bf8fc915c1037e4fa803b14822e4c21f85f1203e064c8538ae081132e1469a8b7e80b718042f4404b87d244945b7403b8076313401d84090076012c02d829113e9016e01d80df1536016c5c982270ae1012e14c805b172616e4044896512d2012c11380e9153606943be8829026603bc7b781d681d3089c233404b80b62e4c044803b074a2e5c4b3896313ea037c54d83fb03c63cc45c780e901ba03640708b8b0a4e14ac5c28b7f018a167c21888cf02ea05ac3d9881b171e2e145bf84310ed617f41e390ed0542012c3128c131cbd012e6be804b1bc503a60f1850f040e1fdc3fd887b0fa623bc09280c5170a14c42938b7f1716115c071caab0b92404a06fc05b06862e4a02dc0df00b62dba06fc3e90075016e1d28b970112143c01d85f10c3e225c02d80d7114e2a6c07a840d13e9016e01d83a5172e037c4fa80e316de0d8454d83fb00b5038e1d28b97007602242878c9280b73cc45c7859d01be27d41d28b97007617c4044850f0c3e226c43888991d8e21b444b8ef30c2e10144b389630ed60d8454d81e3114e19a4102828b00b617243b0875f0af6067407481750f52131c3a888a10d12198c45480e311821be2263c71d0aa61e0c3a786030db2131c5c240e98b3a17c436f847f0aae00dc04f866d01c61ecc3e680e888cf15c401d4361834a08641b040df8076102406f8a9b034a407a06fc10b074a2e5c01d85f10112143c30f88991d8e157444b8ef30c2e101410083fb03c62d04102823305162e2c0c9856f0de23cc45c780df08ce059c0ec85810b7612de7b1850c88cf078c2f886df08fe3dd42ab871d017e2e141f8c42f0cf1037e01d85f10112143c30f88a310a60e4c148840e811300ec20283a5172e25944b48089172617c406f89f508ce2a6c11983fb03c63f04593882b16de2e2c3ae82991e622e3c746889711323bcc453828b1d8e081406b86f1169a064c21f850b07e2360c2c08181138910fe21f852316fd119e01d808917260e945cb85f10c9e117e3668b6e881b2ad4148c2ef15c1037e01d8089172617c41d28b9701be2a6c10c864f01f72fb45b740df807602245c983a5172e17c420283fb03c620ac3ae80df0f52446206fc3a5172e02245c98fc116de2e1406f8253019e0f3a06fc0df03c600ec0448b93074a2e5c7988b8f1d1a22642f883fb1056225c14586f1114e035c4368fc116de0a643af87610b9225944b3896912c60fc45c585130dea0bf41508e6718c6398420690ed1cee0d7440d8e7f0e4222a206fc03b01120e9406f40898b7203ec4fa8227011103ee07d85fd043a2a6c01d83a5172e0fec1f48b6f08be0a2c378829088bf00ec4258c8f15c10a463b5896512d21ef406b80e105422e2c284850b0bca12dc23383e5023e0c6474b8ea681f716e4044c5fd0c5100ee0058b9309162de2005c3a50be22de401d800b22b6226c43888f30b4e089418080a516fe30b4016c41916f1002e005808916dd002e4fa85f1005a2dfc459889707b22a6c291861712ca25a417d82a105ce0b8437886a10ad62e2c3808eb501f617942a1800b0a0d03ee15085d507ba1bbc75a8ea703e6047c49d4089874a2e5c7e08c9d153500b62d382911d8e21b42ae85f101f60e945cb85bb087e0e0c44b889b1de621c464e8a9b1f822dbc27c85590112076c0c981a70346332482680dd01b22e2c75b8b85018a3dd41d288f308de2e5c4b2896712d2258c3b582ab005a117c5c7860100a5117e407860b0a8a05ac44387af08be1a2c34887510f1a154c6114089874a2e5c64e8a9b1f8202245b74559874a2e5c7e08b6f01f6059c86d8f75017e2e1437782fb223513e61d288f30b7603ec1c983bb19521d54596904d0e3a3e545c58b8f1d6e180465144f1885e059c81a42918be2226414889f511662dfc30f843f8a42227c75b8b848523089444c85f10c3a187c2d2850f16fe024417f815081ff3b1c2ac85570e3a203207dc1e303d22a6c1ec8b6e808b0f7402283e280772de41d28b9700762dbc07d8fc1153503ee5b783a5172e1d8c0f48c1513ea035c2f8860b12ca25a40d2821b020e040407d849103562e2c44f802b0bae20845c785a711e6277c2a288971132226c42484f90aba3b1c43884f11f2a221c5968ca90302190402181d4808b07cc49d403b96f230544fa83d91536078c2d380d7198e17c430e88990aba226c4388ca910d215e457086af00762dfc291843e80770ea459682990be2169c1d2861d11461f5444d887101ae331c0c988f312ca25a423785bb008a1d443b5803b1116076a01dc71d198e067c0ce85a702ce061401d8721171d011606b86a705220a34093850f0a42227c5c28461020a03fc61984a5008a22d2357cae1182a27d41ec8a9b03c6169c1d280d7198e17c430e88990aba226c4388ca9033e06740c988f30eb2329c35786b10e3a2dfc2dd803b02ce076c044c089011e25a44b28ba080772dfc2f8861d11323b1c2ae81e312ce258c7ba803b170a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fd43fb88691d3e1f4c0864111807616bc520410d807629040cb81bd02ce07ec0899135024610bc5bf80d701c2120480c8b8a820700b44fa803b1482012c4008b8f0bf216c40f18197209a080c5c580d70a4e3adc3c88ed281ff27d401d8a410096022454d8801171e078c0cb802d170a031407f8b7f0b5a01f47c085f90b62059c3198c4b188d03fe0448a9b13ea2e1401d8a41009620045c7802d0bf216c404a80c1171614ac3d386268183031411c87cf1081025601d8a41024a27d2044c02d00ef088c6b68585074900b6025803b148227d44b38963172617c42d4861b11323b1c56e8b8f01122e1401680c1165a05bc1f58b6f03e201dc5bf8d35226a1c9c3b58e8507c101de30d88a30faa226c74f88690b5201f40de81bb032615e40ca8199036e407c240866301ae025403b40c1809600ec5208b930be216a430d88991d8e2b745c78089170a17fc44d886913ea03fc69a80c116fe059c03e8569085e32c424340ff809600ec5208b930be216a430d88991d8e2b743978b8e8183012c01d8a41172617c42d4861b11323b1c56e8b8f01122e1444d8e9f13ea34d45bf807d01d206ea04ac0c301821eac42b843a805b02245c2803b14822e4c30d88a30faa226c74f88971de616a44fa8a9b045e065c0f18fcf209a080c5c580d71d6e2dfc03e82bb037a0e4c0fd8407005a04a2044c03b14822e4c30d889b1d3e27d4044819709ea2b82044c04b007629045c985f10b52186c44c8ec715ba2e3c04480950e5e239204ac095009600ec5208b930be216a430d88991d8e2b745c7816702de137459640e987622b8204aca9b097a00ec52089f516fe150c03e809501d200fc00040e9807629044fa8b7f00fa12f42a180c5013234aa04ac9f5097a150c01d8a411726186c45187d516fe01f489c809501ae012c2f885a911323b1c56e8b8f12ca25a47fe80e9203e2dba04ac9f5007629045bf807d0032004404a8000811327d406284bd1726012c01d8a4101122dfc2a1807d1b3235c4077c03f012a037e00c80d48113012c01d8a410be216a430d88991d8e2b745c789f50b6618046a984f11839012e01d8a4113ea1c740258a9b032e078c04480df00fa2dfc0778b930be2186c44b88991de61574101810d016e07fc5c7816714b103be4fa803b1482037c03e8b7f00ea02240258a9b0e3a03bc5c287df01fe3aa2077c1e30076290406280ef171e05c42d188cf016e10bc3f38c5304722e2a077c0c50bee078c01d8a41032e0c1c1a6842f02ce40d47ba87f30fda0cbc10188751716035c26484a91d5d037e044804b1536078c01d8a41032e1c744fa80df171e03bc5c285f7018a040c183834d085e059c81a8f750fe6219c3ee87ed065e080c0de88751716035c2d684c906c22dfc2548eac820727d40778b850bee02240258a9b03c600ec5208197172608bc30d8619112e228c1c98ef30faa3f3c8bc8407005b0bb401640ef93ea012c54d808901be2e3c01d8a41032e1c7469a8b7f0b5a040c0de8167069a03bc5c988692241040e4fa804b1536022406f8b8f0e3a34d40f1803b1482065c3ed8e9f1de6226c82682030c362e2c06b8b931da6149c1a68469203a000206fc1e3007629040cb85f502e2168c0de87db0fba3a7c779855d1d8e226c82680b71eea155c30d8b8b017e2e142178b93096217ec29384e48113012c54d81e3007629040cb871d13ea037c0448b8f02e2168c0de87db0fba3bcc2ae8203022202da044c9f50e3a012c287803b01122e4c2d885f90c52189c07fc7a70459037e0f1803b1482065c03e811b022a2dfc10187f30aba02dc5c780891a6a2e4c5c28c89069902de2fa817103fd012e4fa803b1482049402540798bea157476381ff0aae07940f3866d10bd012e03c850f009627d405b8b7901be2e4c2fe822301fb1e9c31640df820e227a05bc409080a01e401d8a41016e2e3c0b8804b13ea037c5c982370a42227c5c280fd020612c41b8854f18d6302c02088b481bf1dac0f8850f007629042d181710bea185438e896512d217f439183af165a06ec6f48ea70fba0dbc3d08ec711ba23cc2ab8759085e1a9c23c8b7f0b6e12742c3846108c60f8c1f085e901760c643718c5a80f3037c5c980ff00f22de207fc71d044617f41d287a70b0a1e0c2f3821080f30fa422f40778246231403c807d00ee07940f3885e81bf02dc5c780ff08bd02de02580d7016e041c06f40898a46148404440df807629045c985a90e3a27d45c5889f14ae186c44d88691d3e0d7c06f8b8486bf00ec520861b11461f5444c886d112e21dc06284ab0522315c1af8123085e11545bf80750b66127a077c71d0076290406fcd350bfe03ba05bc04b0e3a16c42fc834d016e0e945bc40b78a9218544b2896907d20fb45b78b2d03e23a9c3b587890dca17a405b84bb02063df2025c0df0096117c206843f87d22de2206c5b1074b088c79c43618076290422a846116fe16b4463432f8fda21d43f58869007629041488b851a6a2dfc2d6807d0a320cba148c5f7018a3162025c0df05222de438e8361171e012c3d086250c462e5c479860b07d22dbc80f803b14820ebc2d181710bea15140c9859502721f6c3ee836f110e3b1c46e85570eb210bc23886a7093a2dfa1b0cde908110a4638e82230bfa3ce43d385850f06179c10740df93ea2e4c06f843f171e) (ReplayFast.packedGroup 6 0x216221fc73f063e0e2a21dc1810d1910e61ce849487431d0c1d0443598de0c441da88b91dcd10ce0cb894a881b06848588c3a81831454060440990de132a107c1a501ea083a1e8c7210e3e2222166c3b505990e261da831107ba0e2420c43c58b0a449a1cfc1e317be3dd21ccc0e10a32115c0cb887905750e562d6807d20890dc61d7821086d30f4462f4361802a232458b435f8c961d14194838a8083010481f432f8e5e1dfa195ce49050638fa101c203112e15bc1c1421183c6168c5e141e78b520e520f2c5a9036f066c1cf4199804a00a40fb883c832b1cbc30084dd0ad21f5c850832b06d1055e0f19100827316d460e402382ae008a094c2ef07310496113805e823708840514115a0ee2352086c19b16ed03ee1fd828a80a301448a840e99076179c82040a381ea174204dc3f70736026a044c3f707fa2e72041c7672059012e30186ef04b500ee0b88556806708c4281402d80762904016816702e22e3c0b78b2d17022e4c2f884dd16fe1ed4570402d805a00cc5c985fd00962de43d3822b068a4584316910716fe2e3c287852f170a2e2c22b8cb10985012e0198b93005a012c5cb8083153608845b3408380662e4c0258b9712ca25a4041869d0789020e0f1803b148200cc5c985fd005a012c5cb87a1068a2dfc2d68cb4809700ec520804b1536065c0f183fb040a1fd474f8138809700cc5c9802d04420fa407d403381062dbc0198b790076290430b804b11363a7c09c88e103263a5454d4083887e00ce016808316de0c040198b8f0c0225944b4801d172e02242008a9b043e449c2c2810c8113020c5b7801d172e1d8c01d8a410ac22c3444b4083805a020c54d821f17d9020e01d8a41032e03a446f403380762904750803b148200cc44d8560806700ec52080331716020c0748f48810700b401d8a41032e2a6c07b81931616085a03cc8390ac100ce01d8a41005a01e45bc811b01122e5c08a870d16fa17c401d8a410b52155c33685450c0e00b4085896712c63d240de80330e3e1d248ad83b110c2225c22d845d101e020c3e28a89111901e60448b97022a00ec5208139007629042b088990aba225c40785f10b521c342ab8079006600dc42a80b70b9a101c2ba4079807629040cc88990e1a2df42f885a90aae10bc5bf81250cda00b44b3896301462e1403c8533017e039e37784e6811304545bf85f1007629042d4870d0aae10bc01680e70f462de447083e902720ebc7a08a9b16de064c0dd86a703e235b403a80890941039e08a8b7f0e1a2df438e85f1007629042d48557085e012c092866d02522e1428984350146416400e83af16f1028e28988990aba225c43b803b148215e40ca819920d613dc05180e682531d9446541258076290401685cb095212ac5c286030a66139405f8ebd016d04562f8803b148216a43868557085e2df438e855b0a2e2e1430d88990aba04542e581ff017e19e208dc193032e449c54d41158076290428b861b1132157444b887708ae17c42d4870d0aae10cc5be866d0a8a181c1e589930222028c073819520b21d2443040a3813e028c05b40e78a8a17c4303802d021600ec520896712c61ecc3e6811502363ee438780e6823717c430386c501cf21240f180e6822b16a4303868f01ce065c430411180ae06640de410d81ea03ac38c8d6f0291040e1808095843e1062044c135042d012e01d8561148100b601d8a410112236c60d85611726234c76388d1101e00b4287804b0b5e02545bc8103171e352c19c87a1045a2e5c228845e820717d456e40958bfa00b428781028113012c01d8a4113ea16bc0868b93012a2e3c2fa817110022b7454d888506de02245bc847d022102560868b93005a143c02580951a95044647980e90ea9025601d8a410f4e1e8404a8b78821b00ec52085af005a143c02589f50be2148c290889f0ac22dfc5c284b10afa22647638add171e16cc21e8a87092e30ca04ac8f3192102261d78ca7027100b60448b790076290404a802d00960fa45b787a1172e30343668a9a812b27d401d8a41021a01f45bf8111165a02540b3817109ba2e3a04ac111165a00ec52085af13ea02545c280c501122de4016804b07d22dbc2fe843904b62e3c36c865f0b96400a088c08907da2de2086c08916f231340448b79007629041d785af012a2e142fb802d009604340dd87dd1d8e0fa456e8b6f08722e3a086c03b1482059c0b88b81171d02560448b79005a012c01d8a4113ea3aa45bf85ad00fa02545c785b109262e2c22b83af07da2cb408682bb0376059c089842f09023b6446c8ca6821b00ec5208b7f08ae27d403e85ad005a1f8476c8481085e1cbc183409593ea00ec520802d1d522dfc03e85ad01122de402585f502e22b74442836f075e06ea044c02d007629044fa808916de07a404a8111021a2e2c3d38ea916fe01f408a82231536065c8268b6b208a1d2c55741158f4e012c01d8a4113ea45845c785f515ba220c76c8f9315c104362fd852702071e9c02589f5007629046a5862d171e088c4008a9a812b02245b781e9005a012c01d8a4113ea2e1406280ff171e02542d881030fce1fb477987d302460e9406b8a9b01821c0c5c58b970f4a1c248868620820707a47ba83eb02ce2e0459640ff82e2168c32f408981fe022454d8111012a27d401d8a41009620045c7802d0206)) (q (ReplayFast.packedGroup 6 0x1be60b88ec11e91048e09188f089d33a7c2748167037d15ae2c985830ad512162c484848deb180456c46c7836241e21a6c3071dc60d32350cded1a7e04646c1429b867210546a54271814209c414d45d98bfa176233bc76d0ede2334899466390fe28d2329c0111ff118f60d48369072109463d282508c6719dc33a8c1c8c4708940d48c108c4308746c74345868a08b22a6c54f0a9917fe1db81da8ba705c45ad45d18c4a150a2cfc25506c9161e1d6839d14d515fe2918bd88ae73a5c12d4349978a147c4ff434196a62d3c28f89ec867b0d2419f833d068236ca14dc6c700123cb414d457183e242922acc771225913ee2b984fa88ef169c23b41bf8b5e06fa01dc5a300750cee2d8863280470cec011432b8ee60caa17cc2f90009152e2bc863c8a13180c46b44f98c0640c2178c88f05e113a60cd89d888eb174c62e445b8c02246211ec5a10479111e39b857e849717bc12544118b56210a0aec1a102b90f560fa8890877f16a47cf432b8e7e330a146c7450f710a1e0e1844a84ff17e4625427b9d2e2fac13ac265071d09ce3b98b7a84df17fc223426d84de09b4645827504f6388a137c26f065609fc1438e4084df3854709828d1c3109b6136827304dd0e268af8a6485ef16ec04781d6849b13a42a0844109d508260d88a2482eb1c2453b40c38e1206940838a77042e164c7fd4029831e00ac0d3886a803f17d4061817503fd0016014876b0a96268412682f7003e00744d6898f000a17c447f86210c6e08243a183f70059007e17b824d0a96268400f840500be26b44dc88ff0c42104200fc2f7049a00a42a589ad131e26e400f8b8321ce00b439b85a71712226c438838905fe255c20c893d100e0ee44d4859f0ba1007e2a5898f0052194c326870b0402009400f84f885ef093401482f7077e17f44c787a71e72122c6b991610a121c7424683d4877f152c10089a1004a007c4dc83fb0ae2042447f80e11b3d0bde5b3824d8052152c22d84750b0e0bdc1df817912d2152c014858705ee116c23a83bf02f215641fb839d0e72068412681e10f823a3a1dfc2010f4208c41df855992c21ce40d083f71d320e743e043bf9f22253a17bc58708ea116c014854b04022684012801f135a26e412683fb03c20bdc312855913320efc48782270212198c47f80e11b410bde0148475135a09340f08587137217f42a582f713320efc48783270b72121c025853c85ef26b42a582011342005c012801f1d520bdc311899b01aa0424070893e8b0f116c4c7455985ee0bd4116447588b600a42a582010c2e1564119810b0d421ea44c7847512d23e442c346a18d42152c22d8029131e26e40bc86af915a211c01646a188b6152c01490e7131e25a41f6880b12ad116e014854b0402194c012864d003e007438586a10d5e1bd422d84f9821213e222dc22505fe169c5c4889b1d3e21c48738737121e116c581817108360e4c3ac89690ba20ed42cf894c8deb00744dc46af8d4200a43b5854b135a17f4245822b0f0616b448788ff0e3a20044d446a18f4e26b420b86530c9a00a400e870b0a960804012801f0d42243c112810912891a8620b8197198e035c4a2469da1ce00b2348c3b508311a3e484847d12d60ebc3d085ad0eca058c4b8895b0cd319cc7d746638a3223fa32fc7390336221a2cac16f117916362d381712009159e2b3829d8bae179c14e454b924a1b34014c02913010936307842d0a9617f4126420783c6081a2c3c3ed12ad15ae04884a288b716a40b78b0288230fec104412391461f5409144079f42065c20390ce87cf05c41f3430981a21bbc584420380fa311a0e6c5f103c6146c07081cd0ad6080a17ac5bb085210ac184849c805300a42f889a10b2a169c2c3845b11da306c1c184110a1e0bd4310445b88b6249410d801d13723f0c01683b914dd161e2ca89a10052116c492801d13721d8c0f485a70c2e005c012890f0ac2036c44c802d0aba06c4893862111fe161c4cd853f01aa16340628c448b0f243c214842d0c061bbc2718acb0a8202fc2cf80b7135103a607482df0429116e2d38fc1171226e444b8ef320ce3d9c0164029935a16542458595078e005c014890f0b5a1e9c2c389a9031626e40b887371f06116c49289570446107401683ff1b89161e2fe860f08fa161a2cfc5b30c0210a400b80290b3e158a313c76307fe435a2e8c5d11331188e47f82f71359188628d88fe8c3708640d290468c3316ec0aa459f8b3e30722e8c6b1128516b621480170052044c183859f8e5e06222cac3e9131d161e3b281988b03152c21585b502a915d610c80a28adf088466645598c2e08c2277c71d09dd07ae0f58a948a57066c84d8fc28a2f1dac30a81f1107914263b58429002e195c01486450f4e1e0c0c481130e65140e10f80a289f30bec4a244f583c6416c84f44f1979a2932272ca11157e03845fe42cf8bae0b3a263c76b098d0fce1f98bc0898f3d943c244c38c02307224fc5fb0c4d0e560cb8394890f17f431344798e861ea21adc35b1d020b0a234c1e90b5a10c40628171119d119e0cd83a3228e3bac8ad44618ec6404c40b915a847708ec3498f3a860b0ffc39d83051f85117e1108bec85770fe40cd82bb0afe1f6a1e2c3c5074911763d0898488b705bc2fa83aa84df09bc73240838e52020a228c2d3071d0c1640e819b060a) (ReplayFast.packedGroup 6 0x1484062800b003a309c665889b10e2300c09b8b5a81030e540ee8077018208940058bef0bee0bfc4a383b90102187c44b889b1de621c40458ccb0b823a2c59481378b4e0cfa045c94707720bfc112800b0c2e02fc88780a505422c140458bd102a605245ed82e28103144c1d3808117ed002e1ec8ab717de04dc00e840506fe282c61388970016409c60143a78a3a2f8209bc3bb059a0c441128a0b018a1484665816710fa0d9c20b8779026d0e5603b848b17fd0dfe1dd894681bf13b475340dba2a60b12060c0c1003a300c03b848b17fe1b445dc40c180ee03045dc8ab709163f045ff40c180ee122c00e8c0117761ba455c408181223022007c00f01bd01de04080db00ee03045314239818a17dc25582390811030604080db0f4e1dac2fe878503ba3ad45f780ef1416031400e8ab718062c6c03d80c117ee319404c8d671a5e100c1608d49005a353469b837f068e2d6a077c7a704562e0a040c39501b61e9c2fe822321be07745f783c5141603146c380ef01010e565dc8a63072a17020c8c3a70321036e531840b0d9a036a23ece9f036d102e5ff840b003a16a455b802d0a02300a205cbff01b6102c1bfcce106220ed44408ee71ef20dfc45782ad04ca0b6416d850d000a047a1bfc5e30bca0f82146c25906fd036e5dc80db07d62d6a06dca6317fe0074146802d01b6300a146c01d0ac2225c40781dd17de14a444d88710bde140c17d8a0b18061d8c3e2426b8fd6094674f90d48453178c2f28eb283bb07743e787a7009507760ee8bb883d706a414641dd83d61f3c2fd82511a8e16e41148a0b0c52269c4d48c030a4e2fdc39b9051156e06941f58b5b17ba12441dd81dc84a31f3c12887a714c61f7c5f0910704d6282a128c7cf0446094453183959f062ada128cc0303d71f3c23e87a50bf609440f5822b1d52282c5318be100fa3d9c62a84ef005907ae75485fb0c5618b4883859b0a1e149c5058a63156e2f845fb8197072a07ac1cc874b16d51f3e25e808d811a2ffa0f7c1ef0d8d02060408d4289bf1e9c482426d835641dc10a408d84da137c00e826d011a14a460186d1843606943e683b9042a2b5c08380050da11f362f888bf00590c3e18781d48dd33f04601408d84da023426fc3e917a502361368bef003a300c2f88a630ac20234374889b10e2225c40783eb078e185c3b184df05f62d6c50587c5876a26a439b878d0de22c6c2d483b100f6215485681670e3a1f1226fc4df076a1f22374c5030a53300c7e08ab6811b158444d8e9f0b5214a40468a0b0f9a1ba45c847cd81b600b2046c2ff224e087c07a810303260e4c0e0807501191f261178a6e8f8b2b5c1b5836704a60c4c83b82f08dd3079458e45298a522a5c7e08b908ceb035c46a45298be2187444b8ef3101e419c88f40bd817a42b2136cbb904da1b3455b450981a6244a136c6e917de09b42f8876b0a521d0c63787090612282c31b8bf6851b1dac188828d07ba0ab4284426d97de09b43748bd30be214a43e287c90532080430b8309221e1e24505823306b23be434686748f8b1f243e645298c2e14a2376c3ed16b51ba62b28bee8dcf1bc4171433f867e0d2c85646d38772251a360c50d000919d63b886370d8235622e0c01d1805145e32d86ed18a109b63e28bef14c609b428b85c1166e0db433a8b9b115a226c43883af12e225bc2d486170c0617ac2f386a90c062eec57b90ac8ceb2e6c45688971de6185c1188aa10156065c0f1805f1776282c3b2904d175d1706136851707da2e6a28bc26d0f8a185c7c5826d0f8a185c5f785170a5231bc44086d319c21dac3a68709000a1422294c7a90095145e30b826d0462298c3e2818d0b82158444b8ef30a2e31bc1f68a8b032e078c02f8709141641345aa45178b82185c3d485170a5117065a28b9f154d145e05585c11b5d0e1e37382a5058d09b653187c517de0e1c5dc81b10c061dac28b81f10fb23dec8578ce107c20f8c18f86e9082e105416c838f0e8a1b8c79487870d0619d41368b1a8dd31dac3018d730dd21cca1c3cbb90c2e0e1c205452995722e7c5ae438799c21dac18882cd076a22041c3822f055a099416d85090a5200122b2c6ef0f12443c17d82a109db3bb4162440b8ac2226c74f8b5b156e05bc2b2427787f20e6c2d4840a80131d7c13b84ed00111f361f68b288f8b2ee4531802d17de131438e87888b8305bc54544fd87721b42205c40b081e170427e47c1a19a12ba3d6c3e91981102e3fc839b081503f62fe80fc83af16e410e81a503ad05462fd87ac829f054401f814e8c7f16d40e5863e8f232b34563851d15911d9e3b583e48a0b10ac216850500090c5e18b885a8c1b18043b387270f05137e3c88b368317137c5c44027802a009c0c5860c8f73182461f47b78f6e09e413b8d2c8f6f349c1478d8c8f5f34a46c4827d1b21016e2a4805a8e7f196439f802b06421c6a3d5c64b0e8a1ffa109d07704251db63b68ad08f232a2c5ae8fbf16b11dfe08380048efb18042b44773915a2db23b7c1971a9d1db67e08a688b17162c2c4838a8e9b1c143a08d5881d31d0c0d880e9071d1d2627488ea8c63180c318470f8b4e2292386c9e50a422c3a29dc3bb0131069e112808b03a9039e0d3853a80af1dac15540318a66039a011c739098a0e8c25c8169095e015c3db87bb1e4e2044011803106f5))) (q (q (ReplayFast.packedGroup 6 0x1043978c1d085e2e040b385ad0a92183c4fd80c508c6337423d8495005a06c4041853798f612ce3b4886a892b04343f588eb1eaa07fa231c07d0a3e41740dd443d865e0b941d78041215e14dc01641dd85ca0fa4020872f0b6217e469a81dd074f33742418af0865f0b942d783af00822e040b38405074e0cbc55f815707d20fdc5e08409901600b21d3c0410e760e66366862a85cb0b941d68a2885cb10140208b8102ce09fc50d81870e5e0cbc53383e914960d842fc85b1183a3a9c8508a5d073224340bf85ad0a92183c172802d01060c4430f42e5921a077c20684950de20964176913105c90e6650d822d138e17641cf8a5e86c301043978788865f0cbc403427f87d2080e3668a4a83bb07c43164041880a17e4020833b03ba1e841f68a35151e2d8c1d7881083871f941f1404187da0b741d781c306c216b40208a8f102218145b1404187da12ac1f681c305ba117c5a78b5304fe01044f68341018a080a0e1c1c3080a16c421e83a7073210241f684630966204454744b387d20c2459e4463939620444f7440987320fb44df8309081110f61cc856f09d90e662d685b10bf21524307840502160e643ef8ea90a6211ec89a8d35087a08b47c7865311921c9c3bc84e30e3212cc7fe865b08c61a6c24e4399838616c4202810b067608b437083a705ba0fb41cc8a8510222d421ccca8f07322d5a19dc6cd05250106020833a84ff16c42fc871901aa194c13f439f8a2a0e7a206c403081911d62f284748aa31dd4656403181a200c201dc5f5007509be2da826e889b1544226454b8aee152a186c19b061918d6670888a8bbf1b4435f42ab99c20aaa282c5050c6911d62ef8474875716bc32f417382e60eaa252c6b90949229e0588444913f1334192856c91231d1482448118b5e078c60683fb0e3a280c88042bb8b5e0aea2ffc1a90bfd1d9e0d08efd1d311cee3978c54865f1e846a5872f065e135c183462d8ed61524307872f148e134c183453783361cec1fc862d221e1d741818810810f0bf458982a1189e14dc1e783550ece05340438c1e8197032c000488d8bf215243078ea9087a014c2988f8f01620ae2444c74302e9220e410826c82cb05f40b246c38bf21cbc5c0817f030e015c1838ea70d8642821d3cf3f0f420e9c11648078e5e0c1c5c081870bfa1e8419781dd2141187e3b5861f100d21fe0c181a904da06940c1817d039204541318a2490fb18443a28ad490f3144c3c446c1885610b436048758eca180437a8be31aa519de33b912c90d73a5c523486793da0fac4fd4151a132307c0a8485f951e0fac55142e585420b9227cc76909f121663848a5e90af1bc407d4855826244c40c181da8ae30a842b845078856141a137c18304dd213e1ee910b07c510868208ad709dd0e6e1f58a8e86f3108413bc4ef1ab107061478dac80f30fa44fe4009873643640044007800e1b3a004c56111363a7c44b880f106a16a439d83f90736066c13b883918761fe403c8379038205a4004484796be0fac5de420f8432083a421c507000921061f58b2e907b0fac5b0483987364452368c243048a0b820fcc42f0da104860f081f90242085a415c005226120761db866a8c13182484046d18952138a1b2c71d05390a9e368836480b30aa4153865b00561d1402c459f8e5a167a1b1c18104a60d8a40dc0f122621bdc12983ce902f0fe41fa8b6c90233bdc3fc480d83722ef20efc73b03bd201e63d8e968fff034433c47f187d227ea376c3e90dd91fb62808b248f9f06943d647c5954a3a645b847ad87160e3c189826302291e960c086e88e970fb454646ed87da2cf2374c25306d51b467cd83628d470fe41f3839b109d033606680d31ffa41e2316c1f11d65156e5d6855b174d18ae1f48bc08c3f06cc4738c1f1989168e39d860b1d16068477743e78b460f9a1c6c765010606a41db8743071a410427786450d5100e6041876503520edc3a1838d20820e841ed838f04f600e2074c3b7043203a229ac53518a917be277851c8bc7154c26645738ba61d3464c85728ba71ca421045c19872303a2b8ccd305c514d63968c390a3a1e12294c5f51e921a8c01d41438e86050a28ec79d0dca3d5a11cc5150471068e6ed8def04fa34e200dc01b03464272289c2c5185e0b1a277c709000a2332276c3ed13d912c61f483ed13d112ae1f48b3a893f0fb4547440b87d62a32204c3e907da28b21e2c9c11d3226ea1d3c535093d0e561f48aa2868b1dc475941538016022e5e9808b02a60d1455b834307d22ee21a2c15300162f4c045812514160d14016843905de2c6a0a9c00b072a2adc0a98bd2872b2f4c5ff88ad112e3bcc0f18e8f005a0d161f48bb910161bb219fc7a11d5630e46f4403984c60b6c01c4085896215f4380870718ee196c371808483cf1794449408b811601dc0a9c3e90d9a2ee2045c07714c6022c0a98ab683bb0d1486f415387d22ee40a981370059054e7c28c030fe22c6a09bc1e30e72066c1f68e8f07ee1eb2060c107226e3aba045c07714c2298c5ff8561112e226c779883510e23a7c045802d0e720fa474c84b903ce2ee455b8be7180615c418188e31635022e5ff8a6300160fa45dc808b1f162ada045c56111363a7c1d7819711c2436440585d281033a5c06f407797a6002e03b80c107b22adc0ee8395010201dc0608bef1416) (ReplayFast.packedGroup 6 0x1e0a069c10f01a61fc2087c12109da034e04380d3007a0fa4087815312f625fc57883ad02670bbc11d410f821e048604380d3007a054c0308408821f0fa41f68b3b010e034c1fd85fd07da00f40a9895712a60dc451a85b900c200b40d4810f16ae443c1508eb5063e178443e8e971d4e037c38e82ed18fa0eb4567410f810e0fb408740618a8a0fec0f1839d03be05741ef84390d8a1c4c030410f87f603843de884b191e2b3a069c0870402043c3d080d30bfa183c3b28199024231543c2872d0e520fa44be85ee8243034c149410f8c56034e06983ad021e3e14591410f81a60e7401640d381a6043c47f88fd067e2842087c4ed01a7034c7c2880b05a1034e043803d02a600b42d087391d3210e43fa82ef10e21d5438e8c55164502f61f48a8080831cdc1f3819b0fb614a441a8423047e0102043c087017a0e5409085b9010e02f42fe83ed007a054c5478925124216840698fa71a8e089c5568ab10c5210c4287852f1566115c7b8802d155a29ec35e858f0d2d034e1f68087017a2a3c01e815313a604cc0698ab11246247c405802d03ba0bbc53d40d3810e02f4090810f155a04cc1f68a8f053200f40a985f5124224943b585fd0a62168431886ef0e3a42b44698ec70aaa10bc27184e7096a034c15c410f807a054c04380bd13a604cc1f68a8f0b42202c01683f9021e29ea099c087017a0eb453d4121810e02f41ca8087017a00f40a983ed151e247c4918a1b101604ca07fc71d02a102f605e861b01fe1fc405e816301fe00f40a9821d05260fa40908ba512f625f44c0897f0fbe20745d58af1005a0bbc0ee416387260e740168ad705c9048605e80ff052600f40a985a107d225f44c0881d005a0fe4578810f85de1ac476f40ff868602f605e803d02a617f41f6827f01fe32dc1108cdd132e26543ec813281ff09fc1f4803d02a60fb436689fb12f625fc09980ff05de2bc207fc1b1007a054c0a8871d02e22bc403d90d50fba1f842ae8ec70fa600ec090842f016e3dd405f8679175502f607f810f07d202f401e815307da25ec4bf811b02670104016410f995603fe22f80bd87d202f436689fa817b00f40a9827f07d20ebc0b8833b0e6e01f40dd87dd06de3b1c46e803b0f1e11c435882bb005a42bc57840878bfa02f407f8327010e00f46a38153044e043c5fa8227021e0be42fe85b90c5214bc2878fa7136a2fa45fe813308ae2c8c0eb86b10eb503fe1f480ff02c600f40a983ed04be19cc0a8425f9206285c50a8901067d058e55f80ff87d202f41108b671782117c05ec3e905161d9412f85fd0c1e1e8407f8fb503320fb405e89150a6903fe1f480ff007a054c3b287a11386273c1d781630cd227c207fc3e9154600f40a987650f4217f43078f2f0d1e1e6c3a0873d223231543c284850e3a3a5c0f0890701fe25b2172cbdd0efe19aa145c25f0c5505462fa815084bf17f43b5825f0f421d343cc879b0e7a1c24002826d84b6338474b425f84be0d0c55f425f880a097c5b386cd0459097e3668abe84770fec0f187c718fa2014207819d033e1c7c390884b109a203c14587bd0aba404c34480d9003e1d847dc406183be103434987e910e21cdc2d087550eb2168c3908279084a018411d881304bd077606283f90bea168439b8c611dbe103c38f884b109a203c2ae886d0ff22a7c2e685c9064a178c7ba404182e20ebc2fa804107d2168439b83f90d4641540cd830d0fb60dbc223852911d620d446e87f9153e30ec3ac87610d1209e423883d082a305c41d780418d4a15ec612403d80823cc41f6803d095502f654080bd1679044e3d08b6281c7069413640bd8f421882043c7a1157d00f60208087017a00b40d485b10c1e152463d8165065611ec2fc8fa700a600f43b58f3107da255c4a9865b1d2e0aa479482ab0c6a179405682630cde1b5c16b82c6817b021c2fc80411f4e00f479885b1073a0b940f183ed1d320fdc0d0895712a625444aa89ed16a61fcc3fa84f50bee031443688710c0a059c1688d530226077c1ef871d085e17243af889e810f021c0208f31080a0b9409284ec810f00f40208f310b6217e4085808705ca0fb41fd8b530682031475a81f5088a365c6c086251b25021e043802d1f0a02f40204087821600f436680411e621ce41ce808705a20fe424f81e307da1fa40ef902707be25444aa8b4f16a60d04438886f0ebe16ac0628c9f0eb1021e0208f3107da255c4a98604807b1dac0208087226a34d42988ea902fa0bd43bc888d150e179401e408783ba0104137876b1e62152404382e507da0fec4ab8953169e05445ab84570a32038410387f70ff621ec47780e285cb1b340208f31093d07760208d471e6213b2043c041010e00b47c280bd9e620b42043c087073a1b340208f310bf21bbc24f83ed0fd22d3c43885ab0179021e3b580411e620b443d0911880830b941d780410b5a0cbc1f4881103ba2a8c4908361074e021c361802c810f0e9c17283af065e20440ee8361156217dc02083e9154624845c0817f030e059c2fc85b10e5e30742d68495017e44c404343a785ca0ebc197881103ba0d8455885f700822e042fc83e9154616c40b389d3018a1254204436185ca0ebc197881103ba0fa41b08aa283bb0b941f485f90b6210f40ee8cb7074d07760ee82e5065e0fa421e8bab0bee25f41d785f90b62)) (q (ReplayFast.packedGroup 6 0x22b444d88710b4e01e401e880b221e32642c38ce106323ad40e3874d005a169c620871d1d4e249474b41c7880a0a7438e8c41215a2a72040c3e907da020459d40ffa2620bc2040c0ff07da020404381a900c2071c17e820f115a225c779820701ae1b440eb8c6f0e9a1c240f641d7915a225c779820701ae251442b8b62838f03fc1f68081010e06a40308079007a101411981c703ae083e1fd8b6318de1d0c3a68709057e07b600281dd8542443c75a831f1d2e144c78641d7915a225c779820701ae0a848878af906ad071e03c803d080a08cc07f876b07da020404381a900c222b444d88710542443c75a8ce1063a0c7c2f081f5038e0fec5b18c6f074213bc1c986eb1e1a1c7439586830ada0b243c0916505ee1ae430c41c785da00f42028e0510321ea41c983a0829b053411941498e3a051614e8eb48267140401640ff80c222b444b8ef301fe020603c849e80c300f406183e900c20eb4639880b15dd01861f4803d177a030c405808103ae04cc04380c305323cc401682fd054200f403081df081a26944d181448267021c0618f3103ae02044058149007a27cc4ae895f15be04cc5c64149807a01840a48438828b206c3334129807a1d2a040c087007a101409483e907da075c0ee80810e861e7c3848005038e27e401c8144838f1d0c3cf8709000a1c140d482bf1f220a8488789eb0baa0c7c17e805f1d2e071c06f408187d200f40f68f31177a00f42e9874d054232648878ce10606083c1fb89f312c20bf4040420f807a31cc01687390ecd07b601e8c7307da05144048b2a83bb075c1f683e90252021c01e8405135e26c45078bbf16c231e43b585a11ee20a845ca90ef187a31cc74c87670fea0c0c43881ed07c9075e03c803d1575071e3b290410e1200143a181a9057e184c2a485b510ea05540be81830392071c42a83a1071e098c1b4802b08f61bec210814d0e4e122426141638ef20af408f41598ba61d3430186e31d4e30e42a8811e8253058c03c803d080a042c119808701860a6409481a9076e0c447c886b3071626c43b5843b055504a6094802d007a31d421c412981861dac03c803d1236247455e874d0ba60d1464c82a11d2e1794093c5c11d4d030e01e893680f3021c03c80c303ba0cb40ac86cd115a228c429889b10e2225c40788350be2193c2d3878b007a1014094812715a6075c4f841278e6e1e2c202839d07f21fe46208759081e2a7c3b0875f0e3a1984344829d041e276c13c8126825307740ac86cd115a226c43885f10c9e169c3c5803d080a15d41db812115ae23e44ed83ad025107b61b28c4083bb169c2f8864f0d9a0564456889b10e21e2c01e840507da12c456181d7841e0eb4419829c82b30cec79886cd115a226c43885f10c9e169c0eb802d076e2b5c0cc83ad130205620ebc8ad1146214c44d8871113221b444b880f0be2193c2d38737073a0fe43fc8c410eb22a7c64785c90eba1d843af871d0d1224ac4978aed0c620c941e88ae90a463d420ccc64f15e1056609083b70f1600f42028129a15a1c7412f87a520ed049e47b88f502b227c2061c079010e00f43c58127025242bc1db8ad7024215d40d2840507d227e44bc8aef04be030c17780d7020e41dc5d887d10b7a2e8a0a4ca0b05de2c62094c03d0d9a0512093c7370f16069401e8405024e086441487b1041e03d40f683e9028a0a745b6897912ea3cc417e871d073a3d7c5db8aef029217d40688c251752059c32a8fc71745049e01e86cd102e0fa40a289f916da3cc45db8aef0b420e7401e897712e61cdc177812903ba31844258ba90e3a203c318875d202504860bd83131fd5038e38e863081870edc0d2818102f61f3c0719077022a164c0e3824e80f3021c11d88ad11323b1c06186cd00f2075c0cc81531f2a12aa03cc6cd018615d403c86cd018622b445187d5113621a40d2803d080a08fc1db8ad707d2260c57982ef04be041c0808bb5024e0604090425f834a0edc56b808304f6085c3d482ce824f260c0d2851b1f262e9c0738ecd00ea023c33a8126847f1b3437640c38d9a0e64016861b07d227ec3b280c30c3622b444d88710b4e310438e83e9007a18c429f8bab15e21484456889b10e2169c39c839d0eb21a9c1f488a30faa226443682ef0d2e2ecc8bc8ba5158a0a4211dc6cd02c5075e0d28743057e0edc06180050f5a06041c68f2f0ef61ba20ccc1a50e860afc061800510fe16d443a4163807a28c2090c17b0229044e2448598821f428416540d38c661ada04dc7651949021e04d80d3010e17c43278a4a81a700f420286cd0462043c069805f1435043e40582dc81a7026c45688a310a6225c77985a70d9a021c1e280d3191e0fec50d40d39426140450f40879956021c01e8405040208c43b5809b0be222b444b805f1de6034c07f874318de271c31b885881ff3a6401640d3810e026c45688971de63a64521880b146d026e01e8a64810f32ac3668a1a807b00f4202808701a604940a980ff07f60dc404d8caa81ff026c01e815301fe054438e8c550c5503fe04d8405010e034c0928caa813700f4202808701a604940a9809b07f60dc403083ed081228d204dc76b007a101404380d3024a054c07f810f14ce026c204410f807a021c0a985a11f0a3154016871d192d03fe01e8405010e17f4069812502a60fb40898a3501fe) (ReplayFast.packedGroup 6 0x2952094c1b10146185c09b8743057e17ac44485d7025104de051861700121ea42f58f010102294a087cf1f021d040e28d81228147007405140cd8e620cea051c6170206028c2f8856111363a7c36680cd005a079459188bf15e1033630b86cd0146158444b880f10ee22641068103021617c404181b1076a04dc4a18b2304f61cdc7868217020e050458a80cd15e21d8c3c681e909f503360d883b50106250c13d8f0d042e041c58a80d715ae185c27b8c8d09522c3c3018203019a0c4c2cf4137876a06c40f68ad70106158444d8e9f10e208347e490d502ce05c41b5815304aa13744cc84b28207185c0518561041a225c4078137005a1b3408189fb1f86284209bc6170146158444d8e9f10e22264763855d112e203c43b820d0b5218542f880830a0606c485783b515ae284447d88ff13f61cdc3b181e90f1a09ec4f28f0d07623f2410b8759215a281406b81070d12198409b8a0914161bcc27d8c8d007602dc38f8232835f0a740d7412b8e560c92049c12b0125093e270824e8047008c0df4059848a016219fc4250a9502162928084805300a40c4427b95ae09ea193c18510fd006e2a7801a800f153400342f18cae1cfa126c7b70f5d040e4ac91270206175c2c281930726237c86781671aa6002a106c71d0e5e0c9a101c3b503622b5c0f684f8829f041c002907681eb094c1b580470585028e53388ad112e226443b880f040617c42d3873701460cfc486890f03d21d8c7e1878d005a1bc404183b5036207b417d8a6f1d2e106c07a8e9d05e103d648781b103da24340418e97138e185406b8107041a297c27d84f7190212a452e8603019a153c189859f1175033636380cd0499028e48682ff043e03d40518bed029e00b4525850f0c4d0cfe4e3915f0a46146c52d8f6b14bd053e14e814f01d50bc610b82f11e1a094c0b1433b830e0daa197c679170d04de2a48083026d0c9e2c6800a83b716ec0ed432588921df218ed055005906f62a281710076221c23981bc861b002452940b5848a02d446a43078cee0c1c0024033840200ca01ec73900790aee15d802c860f1c2462141db876e06a40c0808f03b50be61a18b9c85eb068482642ef8c1614aa144cd391bde0a246e542138356084a172c5c910061f8c26642dd97ea2ac41578baa85a328d4547870316750af60cb85a920110aee5548b9d220a2d1a15cc92d17ca2fc42888bf8854b1da438d8e96853b10ac2168842838b1bac28e406580ca07141dc81d31855045e08b8562852b0e8c51942938eca4462148c00913fd0a2e0048afc84ff00245ea410987fe100c551406982120f4c034810884bf097c13ac5210afd097e4168a06849f19f4825407d80f601f2049c03f012501f603e8b06847f093c11f83f317ad093e5548abf07ea2a8a11fc3fb08022e7211dc30709ae0ce2119c0370a5907e62a2803b03f2173a107c189182e2c02103c21f0fb107b63a2827483bb2f142188bca80830bf449a826503b900d60ef80410069075e32b884e838f100c1ef41c38a92229a0cccc490cb505d6446817d2269054676881c281873f0c08688ea817b278432e40ab8446107a043c2a5059101e61d4903280c30694417888280830964373403d872e40ca004c061075e06d401e8405001201e411880bd018622b4043889b1d3e202c0a880ab07d2065c20383bf00be0a540a981670c02010426e877d1aa610a42c182bf0d5213c44fe415187d202f4004880b00f22a8a09bc47b0b6614da061c0bd007a00244058a30817b00f403081b5080a01e41188009017a1d943a190410e12030c2f883ed026e0fa402f840702a6052459a863713d105263b290410e1200143828eb50656338474b80fb1e1904de1f68079151d02f606183ed00c202f40558b62817b030c1f688ad113621c403c80610b5e0ebc01e8405152202f40a490ac80f300f42028061036a01e400483ed1f1612aa03cc405007a002403081b50bd6175c0d880790e8605d415f8129800a1aa203cc405007a002403081b50bd6179c3d48079053903ee3958be280130fa4004408780c2020638e872f0b1a054a004c02d00121d9403083af036a10140cd8137010222b441c84c52196433c44d81670e3a054c300810d0b06021c59d863107862172043c6cd1d4e338454786eb06f102060308137001200f45de8765007a0a8436685d507c6338448e85e50252174c0934009801200b2020c061075e16140c98cb31aa5002603083af036a00f4202819b008222b426290cf0012225c44d871d02a63bcc300810d028a16142b387c480831ce403083af007a10140408bbf07da0fe40208b39061a054c47587f90eba1ea47a5408180c204dc1d7803d080a1b3455e83ed00822a344a0815280f33d2c38e815102a501861f4808100c203ec04383db062a0edc03c87650842191401c407987d201e401e8405046603ec040808700c206a41db8c9480c3066435780608333071c03c8aa281f701840e380fb075a17c40cc81c701f60eb41f48af281f701840eb85a707d222b444b8ef31d32071c04088a310a6226c4388087007a10143d48bc107f603ec3de90ad08ee103c37880d70e3a0bb4447874f15e2260401686eb0dca09e41db80830cb6099472541d7838e01e41ca41c7838e018445688971de63a642048080824f1d343b582a11d2e049a0e3c08100c2)))) (q (q (q (ReplayFast.packedGroup 6 0xb64360811e820f08941664101805a430c50840f7848e09041534037803a00da079c22504d100de005803701e624f459d40f3806e2f04005803701e63a3444d8e9f0b3a14044fd802d076a03dc5d28623149605c41df83b115e103de2ce87371d1a226c74f88991d8e225c30380f7128e292a07bc197037903ce01b8097154500de01b80c7815e3f0404fc3eb16c500de01b809f1f820dfc50840b58c06021204fc03706fe025c4e940378016025c30b80b51d1a3f0444b8ef320ce00dc11789f7076a29ba01bc0b5001603cc746889b1d3e2264763855d112e3bcc7e081e90b3a15142f8860702e23e840cb900d016e00ec10683cd0792056c0888037013e108c2178849097e031c3e587b30ffe2672079cfc114cd03a606880db81061bbc1c3850905960b1c12a82a30cb6239c0f640b5812e2afc04b89d30ec607a40058545012e17c43038e8d112e2264424855d1d8e286c106803b016e10bc25f87ff156102be04b839a81470d641a980e6812f1b34015c02b005e00245ce402b805e002401583eb168d00ae2d381e9005e028c0048097015e27fc45688990aba3b1c7988153016a059c015802d17322f5c3b28afd001222b444d8871113221b44c689890b4e3ef47eb86610d561c7438f85530c622f2c0628e89049612b43e140b58be2002486886df03fe155c5e5871d017e0fc2015c1db02420edc4c7898b01ce07bc0154097812e059c051818502a617c42d38009005e02bc388838311323b1c5be871d0c2e1aec03580db0f521d9405a40db8e9e39ec3778542815f186c0514097805e02bc04b80a31e621d940a980b58be2169c00487110706226c434887113fe2f1457e88c316ea038c5e540af812e169c01780a3034a17c4004821901d21aec0358f3102a602d41c1889b1c1221c4434844d0e3a02ba05ac6ad01ee0852057c7510ada15dc1c9830f15e9025e051802f0c2e1ea404b85f10b4e00243888383113621a443887a900121aec0358dc91cf607ec2a18d9d09b61d3c38e87510e6e28045e38b7515fd025e004821919a901ae40f8bc480cb146c5e7406380fe425a023c2471f4900fe06d82ca805f00740bd80a3005e072c1dd813707b2086c0d28615092206ac10a831b0bc20c8c0318065030200fc2098da91c0a37dc6f083c906e62c9201fc0a302f60eec017821b0356069418d821500c6060430a84910bc201941ec81370646072c04b810b0c2e00fc08385470282053c04785411be6377c7008dd31b560dcc19b8b2c807f028c0bd83bb005e086c0d581a50636085403181810c2a12442f08065026e074c3a381cb042a018c0d58499007e24e437780b5058900be17d80a307b205ec1dd8137043606ac19184910bce17942f085d7034a0c6c10a80970216185430b806b020e0404002854700562084005802f028202bc0238049009a1a8417b8540808f050400283bb0216185c08c85410a7e16ec17b8441094603cc0b380470b261b7c275871d0e361b8a08ccdf31bbe38046e9837306622cb2057c6bb00e21a6487482f7008e1a82017c0a3043606942488215020e151c00281ab06360404015809702f601ac2f081370c2a185c017810b049202bc024804d0346093417b8119023a15040fe402f8bce17842eb82350d7601c434c8ce50b7643a434d8fd9005d02be35d85bb050901ae05184910bc2175c10d81a5042a06ac1dd810b026e185430b824300d6053c08380af185620842dd81cf00162d2c2a08dab1c1237b40008177051e2b3a0c0c043194105ee051821b14dd025e05183d9012e063c433409782f6063c051813707760f6410d81a5193a04040d5818103b216ec04b8013008619020bdc0a304360eec0c781d502f606060c08c9d11fa053a0c7cc9b014504de09b80a3043620bc0d281911042079209bc0a30436069410a882f03560ee456b81371042053a09bc0a3026e0ee410d81ab15ae064c0c7801709f9064e10d81a5042a0f641dc81ab041201ac1af883b0bce0c6c0ec81d50b762b6c1948f0b0c860bc435a804305a631a456741378146069410d83b9042a06ac56b814f0436069410a8691030204da0c8c21b034a08540d583b915ae053a09bc3b90d1a1142051c217037e05bc0518191026e0a1c30b8009032504de30b8191026e002411b821707d61f645ce42178466064600e86cd026e06fc10b83eb13f6158444d8e9f02de06441f58af0842f085c0df80a316c60a74567856104a2226a14ec0a3037e059c0b8800b0c022b3c2b0889b10e216a42f886630f6a42b44128b4e842f04dc05189ec837f1b340df8a4a83cb24f400541bf87d6028c51a4137842e04dc05186170012079414381bf02de064e1f590d9222a064c74a8b648467028c1014217814604dc101c009168d079609b80a300123b3c22c41bf826e028c0048a2f07d61b3452241378a06087c05182ff07821062094c6ef0e9d028e36680a3001204a409b8a4516ca16a42b087390746131444b889b222a1c7441a88711d3e059c25c81bf0606238c57241bf87860d9a09bc1370eca080c2b0889b1d3e04a405181e502a61cbc3188217037e059c1e18a3c842f04a4016420381460c320cac0bf1292133a09bc0a3026e158409486170f5202043a786ef11363a7c0f281530c1a06540b381bf005907962b0889b1d3e0c7209bc0a3025217c40048a3b117e) (ReplayFast.packedGroup 6 0x22541c2838105c2036c03880490f4e01a478082cf0dd6024a024c0d7045e445c20f80b5020a08bc0f085d71e1a44f42cd85b30132012408e810314f201f42f941038e1a040a08eca270712040e0ca86a0816b002c01b8a79159a288c5134071801e0a84887838105c20e1444a8eb50d9a1dac01083b9016a1e9c03480711e0102d615082e11d6a175c0f9910f0d9a08bc20f80b5020604163bc85128207175c786913d0b661d5c028867e81b71bbc43c40b58d9a08bc150800b0aca063406f9117092e02d41c481711b4e369413c8dac81271c74005818d0e660c7c1ee82b7025e28747b48a6880e31c5477687331dfe1bac11a8093059501264f189bd13ae2e7c4e4400f8ed600743668eb505420bec88780ff078200840f9884f01b618c4780848b0c96194432b8071001610542b886f10e16003c17084ff020a0aac02480e5806e040a024c04905863d0c0c0824d094202d40d1811d04be274450781df13e5012602491130469003e0728bd1001e2c1209bcd7315f61d3a091c5a70315047e16f889c80d3183c2a485b1053613fc0344025937a08444e44021804a006400880210555041e633828905060a046a04103959a00f456f40dd85f6037207fc2a11d660f740f98ef881ef44fc42d913c81b717542da81391aa63d0c02784a70586036c16240e780a20f3a06ec2a1221e32641a98351069e354c2b482c5058616cc12740db89c202b205ace091bbe09e46f6408f8b52065c31d9128810b061c0bf80fe80bb1ac45d2403f823e293201bc01d007e00dc005859d0be2187444b88991d8e3e54042811916c604dc51a8957055e0ee40d4805d16750216005859d0be2187444c8ec71f2a00fc083405d85420bec88785d501be0c7c13d403f807e007401b810b001616742a280970be2185c303861d112e226444d8ef30aba3b1c438805d010a078c00f802d218606844d989b72012413447980d701ba0364272886116463ef434b868b17d2126c75b800d17ea05ac86840858016167401b803f0ed6021436f871d011e0784759408f812e43443188ab0810b185c2f880970016167401b810b007e187444c8ec700ba226c438876b02ce05c405a83171436249401683bb010a16ec07382ab011e29ec7eb8fbd0e3a1a9c1b58685116102d601f876b062e002c0b881670c2e17c404b859d006e042c30e88991d8e017444d88711436249401683bb010a039c1558441011e261c3538fbd14f502162f880970016167401b861d113621a44388aad0a46064201fc15b065a00dc005859d012e17c4004861d112e22642ae8ec702f6078c00f803f0dbe11fc2ab90d10e3a02fc217866d010a0fbc4228f0f086e11bc05a801d0cf2156a05ac78b017e19e416e40858be2002c2ce83bb0c3a226476380f7112e3bcc7e09067010a0074197408587763d9c04181a903da0bec33c899f04f6018e16582c704aa097201fc17b03c617c4005859d02b60eec01b861d11323b1c07b889b10d221c444b810b012e059c042801d17822604813802d010606a40f682fb04f62bc40318ba50b76076c7668075020602d416e803f077a09540c28bb2816b260406d80b5017e2ecc070812282072604290851b05ba02d45d9408582ce05ec0f185f1001616740ad83bb006e187444c8ec701ee226c4348871112e3bcc08580971f82419c0168f67010606a44dc82fb03da09ec591806317d216ec7668075010a076c5fa803f077a09540c28bfc810b26e4085860301b602fc04284e502062ff2031c59d0a462dd43588062830b1da40cc417b82f6242c0ad417b8be2002c2ce80370c3a025c0bd86df154617c444c8ec70b3a155c217871d0aba025c0c2417b812e2a8c0b387a30be2002c2ce815b077600dc30e88991d8e03dc44d886910e2225c407810b0a8a025c30b860703d22afc1bb87630e6e00b4424878d035212a437882fb02f62ac429080c5183206445598ecd112601d406b812282f7059c0d486f1124a167406d80bf02f60644766857d00ea2acc2798122832329ec55686bd00c62dd20bdc1a9124a148c28d8aad156616ec05a415b82b605ec04b80370016286c04b817101023f9c3a786ef1561056e005859d006e17c430e811902f6185c04b810b045e007420e815a82f700dc005859d0be2187444c855d1d8e05ec0b88081023200ec21780970be22a8c0c2c1e903fe434405f8679156105ee3d1800b0b3a025c0bd83b502b6286a0bdc0370c2e025c08587c882b7047c5334141950229fc1bb8a90826f2d8c813802c82670cd40ae4121811e141208fc5f11f82430c51c411991363a7c44c855d112e3bcc0f18171032e403453a80b6806f002c49e80368223180c8174037822200dc4f64111801624f408c800b022200dc2ce85f1003a2cb48618b628233002c49e86d30016044401b8a350cc63732088c00b006e24f4083c097151d00de0838037020300745084037820e00dc005859d012e17c430b878b13a63a3408088991d8e0176166822f077603dc188848d1dce01747ed88810352162c15382d905b6098436082ad056e047c753410786fe00dc088810700163a3444d8e9f005a415400e8a66820f0ed4083843514ce08344574111806e0464088800b0b3a04ca08cc37f006e002c088859d0be2187444d8e9f063a025c50d4111876a3b9c56b888105b6041c4578265055a)) (q (ReplayFast.packedGroup 6 0x3aa038c02b003a301202ac50307810016015801d00aa2aec0028bbd180a3e0c532405d907a102c1f58c0680ab00ac1dd80dd008700ac0028bbc8057009400e818f0086001402a88ad112e3bcc4078af1011e00ac1da805d14fa3f0c535405d8be23efc599405587720eec0da85f10b4e015405785f11f7e01fc8828ad080ab01ec57990c314d9010e012801d0086063c0028055076a031c050405580aa00b42f888bf157e03b453340558be22f048ad88971de62a8c745802c8087063c002839307760ee40528043005a0e6c026d0e70131010e2d3805d00862f042808aa280872dc40388a92804b009402a804d000a010c1da8ad3003a2b8c2458a1f0f4e3e0c0498a6a8087015402680a7013e010c05585b1074a02d41f58ad08157002c02a8043013e029c0f487a7009a0e4c04980ab016b3e0c057c3eb14d102ae05a819714f9010e3d3848b0085027e0538025009a027a053c0550f4e009402680050726276c03d8ac3012605bc53685af1446078c7cf800b0fb61f7414d8ef30aba2a547ba8aeb0a4e2ba2012c055009a0e4c24585fd0156029c00e80250b622e041d28167015e030c53e85af07fa055a057ca2b0372284a012c01d015607a402a87a7091601341c9800b015e066c05a83ff012608440cd80251f5e1be438e812914e502d64f38fb10df21c740948b10815f1e9c245809314561d8c0e38a12815701340028af0814f0154245836d0781027e1f58a1d07722b0202ac055009a027c01583b5005900ae0da800507823d9c105802b014e0fac3b640a795862e7c536409f80aa06d4026800507260db41e0809f163e066c01580370be216a487e91150c3a059c44b84dd1de62b9c8338a70813f276c4f1802b01da272202ac04d00aa0eec5144055800a013402a809f144e0ee456f409f80f600ac03f8f670772023e5158fc1142501fe1f58ac080f72b4c1dc8a2080ab0134002805507d62b3a02acaef005629b4873801d15e5013602683b5005a013404780a700aa01fc2d7807b0f4e17f400283930f82066c0db87db0fba20d42ae80ab03d20ffc61d8259013e02bc11190df0a7634f2057c7a707760bec55886ef1d5214243a7835d0ead027e7ba86f9013d02ae0498aa280ff0ed401687a70bfa0eec05583ff0372286c11183a501fa437c247853b14b61ac403f8d6481570eec0028a4a80ab01341dd808f014e271c3d380551f06024c4e940558726001402683bb076a023c4e385af003a1e9c4f880550126273a053c04d076a00b4002804d011e1e9c00e8101014e2f0403d85fd0156088c86f853b1a8502ae03d84af0fb63bcc8338abe814f013400e83bb14cd015602a8157014e027e0b38b810015024e17d80aa811f01341da80050726024c04f808f001e28340158fc113a5023e4fd8bbd00f600ac2f8808f1545027e1dd8a4b14ca00ac7e08a1a81270014026801d07760e4c5338a1100f6301401585f1011e2afa007c5af001e00b2026c2fb0126027c3d380ab003a001405780b507d6039451a804d151d03964e58f83137d02d600e8b63003a024c04f800507d602be3d380ab072602bc59d87370f4e02ac2fe83932066002c2d889fb1546292c03d85af09062abc5d28c65176502be5528b3d13fa29340f1816f00f616bc51181bb155e002c3ee8bb50b6215742498f751759027e002809f012e211a04fc093003a0014072809f015e102c05a83eb009a28ca057c5f11f7e02ba072cbbd0143292c551876f1675024e00e800509160ee405080930436107a050c3b9082a024c04b80a101bb0fac5af40a18922175c0d2809716da25d44bc8b39007a220c00540938126028406e87cd081503763b181e91f82071c1f58b2a816b0fac4f540a1957e210404cd10516c5024e5e08aa30d3a2ef2038c0710e6e15b43ac85a716da04cc59c407191a2236c8138c1b0ee5003e0078fc2809b1c0c0cb89908087408c1e0400f88fa23aa002c00f060200741e38005009a010c1b68207076a024c03880b50a92209c150910f0612144c44a816107021de437282e1083e04b4098813501f20f3c3858f430d0e128415c8e611b36394c050829681271e9c115841e80e3010c1da8005001e0c0475a88270542443c18485e10a2622540b083810ef20b8420f8131026a047c07c8f4309420ae40008e5304fa39ea026c3b9008700143b580fe800b1dac007830119c21b3475a82a1221e175c0f98f011e1a10543d38071076a0ee41c0889505c2125c07c80f1000a1bdc15583cf00a2013402180b5001600dc53281711b4e070469940719d6a3c340f9910f05421dac0108ce1001e0c0403883c106320d3c1e780cf00fa0b8407c8005103501f61798e5a80e33ad478686e51e021e9c20a81f305421dac0108ce10c62003c180801d07760294427806918da192c32b800b0ae21c2c7af8c3122ca0b04072800b0d76041a037c0cf0312133a034c76b0c62180409c8f531d4e093c024c04f021d003e3b5800f076a01242098317026e3be41ee82b3098d012600780490bfa1e9c0348d728093012400783b5003a0e4c366910f01ba0c0c01b8a7915be05745904049801e0124034c353221d0126366800f01ba003c1dd822f0ed60084318800b1d6a0a848878f0d06b60d3c161806f2226041c792849705c5003e17d876b001e00841dc83930d9a3ad4150910f03e6) (ReplayFast.packedGroup 6 0x3e0c55d402780fe002c0148025003a010c6028027013e2aea013ca99147e3e0c5b6400b8016202c00580270c021cbc3c4800510ba05fc0c380470ed6291c0078021221e023c18c802e804f01fc0058005004e003c1808eb500f60a848878c9903ea07cc18c80df0ef203d4047802f80fa24d2005c07f001e0c04002802f012a3d9c014802500ba2ef4014802516be01fc005800f06020014049841a801701fc014802500162d7c014802502ee3e5439188851d8e0dbc4698b7314c900be0178029004a211a017c02500520074021807f005e054c01b8049151900de012802900fe0074021802f02a601245958b61052a1c940ae402fa1de00bc5958b6114660a545278a8c805f17d401e8173147d00a6077800e804b00bc39b8005001e0c040148041004a3d9c04a803700fe01343978047115a225c4078051124a2a8c3b1878d0de203a40428a3c80a3003c1808005115a22642ae88971de600bc0148041004a3d9c04a807f009a3f04037900d01ae260400280370e5e011c041800f060203a40288a3d0b0a06cc0d6818709863df437b806280df001401b872f008e020c0078301121203a40288a3d0b0a06cc0d6818709863df437b913100c7043c22182a3096609941704051800a00dc39780470106003c18080e904f607b451e8cd900c500be0078301000a009404a8f67157e003c1808005004a02547b3807f115a226c74f8029008200dc026872f008e169c53389b901d228f4428802e809b22b444b8ef305a22d8a012c09700de01340288041000a026401681090be2025c30b915b08c2226c01284e91f422a4a04cc097157e22b444b8ef3104501be02887650f463d2c01b40518b4e0104014801d012e17c40a08b631f821fb2020c06f101600a401b800f06020014037841919c2106c3008eb503e60104096808f079e2c243bc80508083255c020406f806e18043b5801d001e0c04002806f0e5e291c023878910ba1bac372818702fe3ad453782a10452443c04781f505c20c641aa82e705e60f3c38584b3027a141a037c0370c0201fc3b5800f06023ad415081f3008a3a9c03783cf00a232ba021c043001d00a604c807f012e0cb401483eb014229b2014c029013201fc7e08b9f1495026600780051e3600dc03f809280931dac196800f000a0c2475a82a103e6011402440298052026400e83eb012e29345cf8aa48133003c0028f1b006e00a4049c32d001e0c0400283091d6a0a840f9810500931dac300832d1d4e026403780e7041d00a601b8601065a003c1808005044a03cc3d180a5014e00a4054804902721de404940a98b6a003c00281a70f7d00a62da80cf0f7e05f401440a7801e0c0430080d10dde024e03482ca8053059c04b80bf019200a42d3847e8053249c49480288087087c021403b9d8e157405b88150075023e07c882a80ff003c002894680b3024c12f8a0c80af180461a400f800a137c007402f95e23e0c591400f800a003c02c8ad70362010c10d802f141a0bec02b81ed011e26b45de81e901ba020c13d8b1f00c602fc02a800b0e5e12cc786859f04aa0334189907880e31da48a1402f805e0166021800f045e0164038807f0e6e06a400281ed15ae241417d80a71e62020c00585f5141a2aec4d68bbd03c60abc82888b704f6018c3f38bf901ae02fc0ff81670152095415a85de8153058c1b540a7808608bc02c8071108d01fe7b38c0480e3003c7b380371e6222b444d887100e2217c03f87370b4e078c7e08b3b15e20ea42088123174a1c741a58d3521a22eaa03fc0a713a501c67988b6307d62f02034c5b51e86453c34a813880b30014021800f045e06a417d8eb50bae10fc413876b120a01642da80690386446c13d8779085204e2034c2a110160bec06d40599d6a175c002800f035210fc88782a110160bec2b280df04f6005c0568b04806b453c38c82ca805706a421f831111020a642cf836300b1003e01682fb000a01c4021803500ae02a40158069015600bc03f800f177901fe0028aef07fe1d8c182807f159902ae034801d005e3012034c043006a08ba015c0a9008600d402b801d00d20014015802f141900ae4ea89cf00560ffc3b1807f139502a60218035045e023e0178a6480d300d417d800500d201c63d3841a80d30804117804280af3ad403d87a7228100d6245804d006a01c40214035805a01ec02182fb003a013410d848b0e7202a404f82fb003a122c0028eb50542443c67080690aca175c0f9830301be002c36c86eb0dca1de401e8035054226c45b0808f01ea0c6402b86db0cb6099c17040a98342283c85881b90806077c4fc86f1221e0a34171404d800a2414021821b0f46105c02680371e6201a40548a9307d629fa054c0a9157d013602184170f4600b401b8f3100d2439c0268bc080d33cc43b58ce10542075c79886010ed63ad4150910f104e213c022871700d231fc0298c1e81532e6455140a79f8227ea04fc80d1809024e13a809281331f5c19e409397ca147c5f8408f957a2fcc11c8bfa80ff1d24809407b800a2412038c21b157501560b8826b016d010e0028a6e807f3f5c84a8fe28057273c4ea8305139900965248a170b4e00fa002c02501de00ac58f802b003a00940028c9b008601541da90ef043e0c041c9807114ca26b44d5802d03360ffc0548fc311d620dc1be845304a6))) (q (q (ReplayFast.packedGroup 6 0x6e002801b0521015e0418fb480370014042801b0012089c18682210bfa2aa44c48bd71f061cdc5ce876b008e0cb402b8408808f0c340cb8013089640840b78f6d02a61c742d880f68037021400280930012017c2fe8ed715522f5c5e2815f0b562f3c22b801b02a6151422f811b173a00b41778a53008e3ed200dc98b1702061c00d4093800a017c009800915520fac3668b9c811f00245eb40838012020c03f8087812e0216002827e8107002404180850f4e0be2042c0090f4e2aa2041c009008e01fe0028aa8808f1e8402383eb0025011e02387a717ad011e10e81e90ec600147988153008e00b47e188e911d621c403f8bc50d2e0a2a03fc5d90fbe2f3c3dc8bca808f00144c5804680fb17f43c340579f06078c0cb85af0e6e182c1d18403038e409c3f490b102ae171c3b0875f11a205a443087550eb2198419f400b8016015a038c00b00e1004600580108057002c015407b80160442037c00b0a2d01b600582aa80cf002c109406380160562030c00b024d0176005826c80b3002c0a84051801605d2026c00b0229012600585728073002c01c404780162072021c00b0389010600581ea807b002c83c4037801619da01ac00b0ab1009e0058c38804b002c60f401b801603aa00cc00b1d2d005e005865a80270014101400b800a00244c740078b0206a43b28025002606a423d85810eca001c19589dc800f1d9482087430c26004c63f81a9126211ec2da8581001e002c7b380010c0215240aa887501f613bc19381391a6a0bc403384890df6005c02d83b30176001a00bc0010e86184c0098c7f0eca160400781a9126203ec23d904109de0bc437d85490b6a055430081390912019c43a832700163d9c05980b9000f001c1d0814d210d004e04d800f1e6215242da81550e86184c0d4801b08da0da403680131ef6050c10a863d03923c2c7a940138a9216d40aa800f08da1d0c30980190352006c00985810c021d9443a80fb208204e400b81f700b61e5426a84d109a6116a00bc7650c020cac4ee8b3f0f0d004e3b285b51de20c1a005c7650c021e843c2860d1de242a43ce40079e62180403483b9001e00040d485b50a92005c0148057000e2c141628beb0dde3a5c3bc800b054a3a6c04e859903860c8409c8091091202c42524007802e001c030800f002e00a402b82fd0052001c00b80131e62180403483b9001e00d4393809d006e009c19c40378b7e1ea201ac029000e005c0098f310c0201a41dc800103521e1c5f5800b1262027401383390f521e7c378802f801209fc1488aa9039a2f3a014c601186d009e0078001035216d43008549004e04e43c38beb0226002a013c6010a921c9c3bc865b059202c40e185c309b2045c3674007802e004c798860100d20ee41c9800f035216d40e48f530dea1c74393865b00e23a5c16282c902760a7c0e185c3226a1bc426080070b7e0b5416b87a907222f7439a8009047e01ac2b688d1101e1e4c6e18e2d068e2d22012c6590c8e277200bc3b9002b00244c540139e62180403483b9001e00040d485b50ed60cac00a82a1160a0b1406d83e3004a1bac37280d30bba1d4c0e1865b0486004c11a80910c7d0056150876b035216d41f185dd004a1d4c1dc828b00021dac1f18ce1183e16d4195800f1d2e179430087870e56196c36b8f3100d20b2412d80d3002a002400b4025870a0f7200bc3b9002e009419c847904ee1ea2012c3b9027607240e880ad226a098c06582910a322f1200bc3b90e022f3a00ac32b001e338474b876b07c6179430087870e56196c36b86f11e6201a416480bf03e20bb41dc850f027e1c040048aa9179e095c1484013801224ca008c2450fc9003e798800f002200040d485b50a9205943b587450c9a0aac23588270b3100460048458801f0ee40d481ec801718043bc86ef089e04e2000c1a90b6a3cc43008549030609bc029914f1ea6002c014801110fa000401a8779090e0ae40074001802206a42a485b5004e1d142cc869f10fa00a47988015002e180438c914f030604ac7a98727004a09bc0298d6f00260bf47728001005e0b243bc8e611c66394c73e82711b3500be15087aa801f38cc00783471b8d00462da8015002e180438c914f030604ac7a98727002100a60c18f530e4e04ac30081a91042014c1378017002a16d401780711d2e00a401a402f8a9216d40d486011042014c137887d0a72089c29e400b8a9216d40d48015002e180438c914f030604ac7a98727004e00940298c291ade2084137800b046a032c0a3802900e221f429e4029828e1742012c2610023196c74b8086801706a4137860100a62084005821d04320162005c00b0a1e15242da81a90022005400b826f0c021c648a7818302563d4c3938025004e014c00980591dca352c3fe87770ef2196c2f482c9055207da005c5490b6a06a40088015002e09bc3008719229e060c0958f530e4e0094013800b077220840298013044e00a4300854905721ea443e8070805318042a487650bd20ae40fb86fd18dd0096012865b1d2e1b5416440278c0206a400583b903063d4c300805304de184430780290ef2009a014c5db0c26183c30088aa804f14e415c8d16804b192443e84ba801716d4005400f8d761e043c88e7a8017060c638400580fe003c1808005004e02547b3800b005200946028bbd14ca) (ReplayFast.packedGroup 6 0x7cc01280d706f61ae412c8072800b00dc000805f010e00fc0268003000a00e403d4045800201145a1870901f2164c114850c808b011c01b8085000222b444d8871112e21dc3b2800d008200c465f86f1208200b434b804480bf000401b8085010e00fc026800303c6003402088ad112e3bcc43b8fdd1e5e1bc43a1802d1fc601d401e91491dfe1a04018856b197e011a026c1b5006500de01b8000801b0004026800c807f002403f403180120172006c03f0a66021425e80010eca0344149863100623e3c38e842f001a023201fc00900be021402385a5000200fc303807f1712225c44d887700c601bc01681a10e12017422b83cb0b8a1ce4430406f80c6000401f807f002a1d0c37f8705006601ec1ed83b7062a308416d82d500dd01ee0428001002624f4003815280c7021402385a5000200fc03f8b89113621c444b8ef300c600b4232800080bf021402385a5000200fc004807f0de202145c488971de6226c438806300be00b2031c085002a0004833804f0e9a35643b8873d00c601ec009871d0e1d017e0a580008083002402f4005800a0102017c005005d0086002802080230014008407d800a0aea019c005006501e6002829080eb0014044406d800a3212035c005131501a6002898880cf00144c64065800a245a030c0050461017e0028bca80bb00145e74059800a1ea202bc0051505003e0028a1880170014003800f0f52002a02ac0050f52382a028c4b70a1500fe043803798aa00fc33d87a1006e00560028014809f00145ce40478012011a026c7a10525011e0028bc4808b0014145401d800a1d9419683eb173a05e415080450039010604180890059007e01f801f18a900fe2fe845c806b1dc42fe87a11662117433d8034807b338401a403b8a420212015c1e305e9008604b8a50803f19ec3bc8036803b3c0475a401b99c21dc464c82a1221e0f8c18c85e500c1005e00281448023005c0088bc8802f021429089fe80230214008857d1795004603289fe801b1b7445040038006299c004801d14a5000e3c58001800a00240018b47056200240478001005a003404b90e715510036000802d0ed600240018b47011e0054042801b001a17f42d883970022294c02a81e30fd2409c0ae88710fce0ccc19a88a51eea16ac5e5805117890046219801680031dac0048003168e023c0008a530e6e004404285fd008e005e3668aa88023025c5cf8aa88003007c3b58009000600540158085003600342fe8055024a0cac0b28001001e1cac00b806d0042016400c80110bca1b5c378803b0abe01a428982c905da02fc06a909909c62f3c287825680771c745a38afd00d20b2406a9099226a2f3c05e8bc4805700240018b470c2e1ea449e8bd30c020cac007805c803f1dac139801f0c2e051200fc009002a0214006807d001e0062001c009011e1cdc0018617012e169c3d48aa91f8214045c48b9d005a226c438801f0e3a02043aa8a53072600aa00fc3110ed63c041f040038012000c0478015010a006c00685490b6217e400f8aa900ae1cbc2618a53085e00ec0f8876b215e3a9c02d84d3005a1b642548bcb021a03142fb8873099900ee5c0817f0e5e16c4261804f0bf22e74061802d0362019c01e814f009a3c0478682630c4a06bc01d86cb11221c2a01dc2e905660baa00fc0850012003400d808f040217e42d8810b17023cc4397816714a608b47c18b9d1d4e08ec59f8bcb069a0e7c2ec8bce801b001404585f5010a00ec2fd84bd0036023c305801f061a05c401f873702e60db402f8075001a010455486ef00f21c74035823c80f33c343a78625107501d639b85f502e6004c3b590af1552038c4004041811e05c4305804080bf023c305830d007e1cdc2fa8173002605c42fd810b0fbe14c411690af00832e743b1804121aa0a2a020c1e90bea1f741b78ec70dde07e201fc30d005a066c2a2831d06ea1f6c1b7852907562374217845509721a9c2388bc50b6e14c424e401f800a00ec04580850036023c020801f005a00fc5ce8fc311da18bc7458054807f01542d081e308061e2438e803f05150106002808b011e004c39b80790515007e1b684bd011e00541968055008200360f182010e6e17d44c689890a8a182c5ce823f0ec63f9482882af190624440cf819d0fce0364474801f107e218c3dd800d1062109c31c86c906160f5a01dc0050116021400d808f0c16042c0048bcb0bea031404987370b4200ec2dc805503c6017c5ce87631fca41440dc82af190624442bc8bcf005a21943f380d711d207fc3328167095217fc7578075178a0d240ee848080bf022c4058bcb00760a643b5805503c6168439b80c50bea151400a810b005a409c0ef85a3038e234443786f108aa172402f8bcb06920774264405f8b7216842fa805f0db201f438e8c870ea9017e2e480c5099608e4172850f02422f3a02ac057155100ee39b80c50bea17f4186817100762e7402a8aa9215e00b418e837503361f6c3ee8c2516d21be4407886d0e3a2f142e585cd0f1a3a9c37886d900be132a02ac1e300aa0a2a01dc0c50bea151430581e91f061d8c23480b700762aa45e287e70fba182418e8bcf03620302049c01b000a02140048bcb0116023c00983eb173a004c0bb85f50e6e3e540b990f9110a294c64287ef1fa22aa40f18f7480bf143c28a8eb1179d)) (q (ReplayFast.packedGroup 4 0x1c01f876b00520f1c30b8009000200f40168005000601a4033856111363a7c4388897106a0af40d085f108ce05b400680d90045001e00381e30c2e18043b5832b0052052475a8ce10bca002c0308059115a00cc0258071112e00543a28ef300aa14fc2a189310e0e19c2003c1490012019430b800b001e185c003801680171dac014800a800f1c742f88097001202042ca8056800b021400080830402002400280130eca003408588ad127a225c44d81531de621c4003802d00fa0684015870f198e00c438e80d71d6a1c2431881e6800b0024798807700021d940418201010a0014008804f216a00b42328ca5004100460048f3100ee021474688971de6003400285ed00d6000430980830ba63e4400d802d0b06165c2c485930e821e5c0d0802b00320044664803101ae3264150910f00a23a9c17580a31855006e3b8863700350086378802e80372d0c0184015801a00ec020400f80120084007400d80f200160048037010a0004456889710ee3bcc043803f03c61d940068041000a3f8c102802d0af24104378906b0e1200c2002c001006e021c01f804d000600140228091001a164423a801b010a22b444d8871112e20d42d38087007e00043b28613002a004c03d893d005a01b40a981a10e721c3c2a4860100a6016c804833507aa) (q (ReplayFast.packedGroup 2 0x43b2800900d600fc0038085000a3eb400e802d00263cc40248077216a013a003c00900d617f43d08c55006a40940034003801201ac000801f0005001e005807c800700fc0048003001e225c7798085000216bc3b2900d1f420464070815300ba001c65280750059003e2b080848017009c0218984800f) (ReplayFast.packedGroup 0 0x12000c0358087003e0002001c00d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31348 : (runProg 6 (evenMask 217) (s31348,get4 s31348 0) p31348).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h30 h56 h60 h64 h78 h84 h86 h87 h95 h120 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s31348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z724,Z4867,Z724,Z724⟩,⟨Z1588,Z5856,Z1588,Z1588⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z7371 u16 16) u95 95),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z161,Z3710,Z161,Z161⟩,⟨Z1001,Z5236,Z1001,Z1001⟩,⟨Z1859,(R Z6240 u16 16),Z1859,Z1859⟩,(R u113 Z2556 113)⟩,⟨⟨(R u87 Z343 87),Z4054,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u86 Z1241 86),(R Z5382 u84 84),(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨Z2038,(R Z6568 u64 64),Z2038,Z2038⟩,(R u87 Z2829 87)⟩,⟨⟨Z499,(R (R Z4540 u56 56) u120 120),Z499,Z499⟩,⟨Z1388,Z5679,Z1388,Z1388⟩,⟨(R u107 Z2228 107),(R (R Z6924 u16 16) u95 95),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u126 (R Z3206 u94 94) 126)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3545,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z812,(R Z4941 u84 84),Z812,Z812⟩,⟨(R Z1677 u94 94),Z6008,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7426 u95 95),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z200 1),Z3763,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 (R u86 Z1070 86) 87),Z5262,(R u87 (R u86 Z1070 86) 87),(R u87 (R u86 Z1070 86) 87)⟩,⟨Z1886,Z6300,Z1886,Z1886⟩,(R u113 Z2614 113)⟩,⟨⟨(R Z374 u16 16),(R (R Z4238 u56 56) u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1296,(R Z5411 u84 84),Z1296,Z1296⟩,⟨Z2064,Z6692,Z2064,Z2064⟩,(R u60 Z2960 60)⟩,⟨⟨(R u43 Z531 43),(R (R Z4660 u56 56) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u60 Z1422 60),Z5719,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7146 u95 95),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u126 Z3293 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3598,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4998 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1770,(R Z6072 u95 95),Z1770,Z1770⟩,⟨(R u113 Z2507 113),Z7507,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3821,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u86 Z1140 86),(R Z5340 u84 84),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1955,Z6384,Z1955,Z1955⟩,(R u49 Z2686 49)⟩,⟨⟨Z396,(R (R (R Z4299 u56 56) u84 84) u120 120),Z396,Z396⟩,⟨(R u30 Z1320 30),Z5609,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R Z2100 u120 120),(R Z6774 u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z590 u16 16),Z4739,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5749 u56 56) u120 120),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2300 45),Z7255,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z962 u23 23),Z5042,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u107 Z1815 107),Z6148,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2524 49),(R Z7622 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z309,Z3868,Z309,Z309⟩,⟨(R (R u87 Z1195 87) u95 95),(R (R (R Z5359 u56 56) u84 84) u120 120),(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨Z1988,(R Z6464 u95 95),Z1988,Z1988⟩,(R (R (R Z2760 u22 22) u56 56) u62 62)⟩,⟨⟨(R u65 Z446 65),Z4496,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,Z5646,Z1353,Z1353⟩,⟨Z2202,Z6842,Z2202,Z2202⟩,(R u45 Z3119 45)⟩,⟨⟨Z618,(R Z4793 u84 84),Z618,Z618⟩,⟨(R (R Z1515 u94 94) u95 95),(R (R Z5803 u56 56) u120 120),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u109 Z2324 109),(R (R Z7319 u16 16) u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3498,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z749 u16 16),(R (R Z4885 u56 56) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u30 Z1627 30),Z5964,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7383 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z176,Z3719,Z176,Z176⟩,⟨Z1005,Z5240,Z1005,Z1005⟩,⟨Z1864,(R Z6256 u16 16),Z1864,Z1864⟩,(R u49 Z2576 49)⟩,⟨⟨Z348,Z4080,Z348,Z348⟩,⟨Z1276,(R (R (R Z5386 u56 56) u84 84) u120 120),Z1276,Z1276⟩,⟨Z2046,(R Z6616 u95 95),Z2046,Z2046⟩,(R u87 Z2833 87)⟩,⟨⟨(R Z506 u78 78),(R (R Z4573 u56 56) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1408 u95 95),Z5687,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u107 Z2233 107),Z6947,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z822,(R (R (R Z4948 u56 56) u84 84) u120 120),Z822,Z822⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6024,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2483,Z7448,Z2483,Z2483⟩⟩,⟨⟨(R u1 Z213 1),Z3769,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1077 86),(R (R Z5273 u56 56) u120 120),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z1890,(R Z6320 u95 95),Z1890,Z1890⟩,(R u60 Z2636 60)⟩,⟨⟨(R Z379 u16 16),Z4252,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1305,Z5592,Z1305,Z1305⟩,⟨Z2079,Z6719,Z2079,Z2079⟩,(R u126 Z2979 126)⟩,⟨⟨(R u107 Z548 107),(R (R Z4680 u56 56) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u60 Z1428 60),Z5727,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u43 Z2249 43),(R Z7177 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z883,Z5007,Z883,Z883⟩,⟨Z1777,Z6084,Z1777,Z1777⟩,⟨(R u113 Z2511 113),Z7526,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3843,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R u86 Z1146 86) u94 94),(R Z5344 u84 84),(R (R u86 Z1146 86) u94 94),(R (R u86 Z1146 86) u94 94)⟩,⟨Z1965,Z6404,Z1965,Z1965⟩,(R u49 Z2700 49)⟩,⟨⟨Z400,Z4434,Z400,Z400⟩,⟨(R u30 Z1325 30),Z5616,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6787,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u60 Z3056 60)⟩,⟨⟨Z603,(R Z4768 u84 84),Z603,Z603⟩,⟨(R u30 Z1467 30),Z5762,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u45 Z2309 45),(R Z7286 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3654,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z982,(R Z5195 u84 84),Z982,Z982⟩,⟨(R u107 Z1828 107),(R Z6168 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),(R Z7696 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3882,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R u87 Z1199 87) u95 95),(R Z5365 u84 84),(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨Z1993,Z6476,Z1993,Z1993⟩,(R u126 Z2777 126)⟩,⟨⟨(R u14 Z460 14),(R (R Z4500 u56 56) u120 120),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R Z1358 u94 94),Z5655,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2206,Z6863,Z2206,Z2206⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4827,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u30 (R u14 Z1522 14) 30),(R (R Z5813 u56 56) u120 120),(R u30 (R u14 Z1522 14) 30),(R u30 (R u14 Z1522 14) 30)⟩,⟨(R u109 Z2328 109),(R (R Z7335 u16 16) u95 95),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z773 u95 95),(R (R Z4900 u56 56) u120 120),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1668,Z5976,Z1668,Z1668⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7398,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z185,Z3735,Z185,Z185⟩,⟨Z1009,Z5246,Z1009,Z1009⟩,⟨Z1875,(R Z6274 u16 16),Z1875,Z1875⟩,(R u49 Z2587 49)⟩,⟨⟨Z357,(R Z4189 u84 84),Z357,Z357⟩,⟨Z1281,(R Z5396 u84 84),Z1281,Z1281⟩,⟨Z2050,Z6640,Z2050,Z2050⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z511 u78 78),Z4588,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1412 u95 95),Z5697,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u107 Z2237 107),Z6977,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3560,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z826 u78 78),Z4982,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1742,(R Z6040 u16 16),Z1742,Z1742⟩,⟨(R u49 Z2491 49),Z7474,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3794,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1124 86),(R (R Z5288 u56 56) u120 120),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u109 Z1918 109),Z6340,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u60 Z2648 60)⟩,⟨⟨Z384,(R Z4272 u84 84),Z384,Z384⟩,⟨(R u30 Z1312 30),Z5598,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2086,Z6742,Z2086,Z2086⟩,Z2992⟩,⟨⟨(R u107 Z557 107),Z4708,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u60 Z1433 60),Z5733,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u107 Z2269 107),Z7192,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3618,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z908 u22 22),Z5016,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1781,(R Z6108 u16 16),Z1781,Z1781⟩,⟨(R u113 Z2515 113),Z7552,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u86 Z289 86),Z3858,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u87 Z1178 87),(R Z5351 u84 84),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1970,Z6424,Z1970,Z1970⟩,(R u113 Z2719 113)⟩,⟨⟨Z404,(R (R Z4453 u56 56) u120 120),Z404,Z404⟩,⟨Z1336,Z5624,Z1336,Z1336⟩,⟨Z2155,Z6795,Z2155,Z2155⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z608,Z4779,Z608,Z608⟩,⟨(R u30 Z1472 30),Z5773,(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u109 Z2313 109),(R Z7300 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z992,(R Z5199 u84 84),Z992,Z992⟩,⟨Z1840,Z6184,Z1840,Z1840⟩,⟨(R u49 Z2532 49),(R Z7722 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u87 Z332 87),(R Z3985 u84 84),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R Z1222 u22 22) u23 23),(R (R (R Z5369 u56 56) u84 84) u120 120),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2008,(R Z6492 u64 64),Z2008,Z2008⟩,Z2787⟩,⟨⟨(R u14 Z472 14),Z4532,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1365,Z5662,Z1365,Z1365⟩,⟨(R u43 Z2216 43),Z6872,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u109 Z660 109),Z4838,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1573,(R (R Z5828 u56 56) u120 120),Z1573,Z1573⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7342 u16 16) u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3519,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z808,Z4927,Z808,Z808⟩,⟨(R (R Z1672 u94 94) u95 95),(R Z6000 u95 95),(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,⟨(R Z2456 u64 64),Z7406,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z192 u84 84),Z3759,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z1064 u22 22) u23 23),Z5253,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1880,(R Z6288 u16 16),Z1880,Z1880⟩,(R u113 Z2603 113)⟩,⟨⟨Z365,Z4216,Z365,Z365⟩,⟨Z1287,(R Z5403 u84 84),Z1287,Z1287⟩,⟨Z2056,Z6676,Z2056,Z2056⟩,(R u113 Z2937 113)⟩,⟨⟨(R u43 Z521 43),(R (R Z4608 u56 56) u120 120),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1418,Z5710,Z1418,Z1418⟩,⟨(R u107 Z2241 107),Z7025,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3260 u95 95)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4991,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,Z6056,Z1755,Z1755⟩,⟨(R u49 Z2499 49),(R Z7493 u95 95),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3813,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 Z1131 86),Z5302,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨(R u109 Z1931 109),Z6356,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R Z2678 u84 84) u124 124)⟩,⟨⟨Z392,(R Z4292 u84 84),Z392,Z392⟩,⟨Z1316,Z5603,Z1316,Z1316⟩,⟨(R Z2096 u120 120),(R Z6767 u16 16),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z579,(R (R Z4720 u56 56) u120 120),Z579,Z579⟩,⟨Z1445,(R (R Z5739 u56 56) u120 120),Z1445,Z1445⟩,⟨(R u107 Z2275 107),(R Z7207 u95 95),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,Z5024,Z936,Z936⟩,⟨(R u43 Z1792 43),Z6124,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2519 113),(R Z7587 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z302,Z3862,Z302,Z302⟩,⟨(R u87 Z1186 87),(R Z5355 u84 84),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1982,Z6440,Z1982,Z1982⟩,Z2734⟩,⟨⟨(R u1 Z420 1),Z4470,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1343,Z5638,Z1343,Z1343⟩,⟨Z2178,Z6823,Z2178,Z2178⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z614,(R Z4787 u84 84),Z614,Z614⟩,⟨Z1509,(R (R Z5792 u56 56) u120 120),Z1509,Z1509⟩,⟨(R u109 Z2319 109),(R (R Z7306 u16 16) u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3417⟩⟩,⟨⟨⟨Z152,Z3683,Z152,Z152⟩,⟨Z996,(R Z5203 u84 84),Z996,Z996⟩,⟨Z1849,Z6208,Z1849,Z1849⟩,⟨(R u113 Z2552 113),(R Z7798 u95 95),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u87 Z336 87),Z4008,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R Z1227 u22 22) u56 56),(R Z5375 u84 84),(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨Z2020,(R Z6540 u95 95),Z2020,Z2020⟩,(R (R Z2810 u23 23) u56 56)⟩,⟨⟨Z483,Z4536,Z483,Z483⟩,⟨Z1383,(R (R Z5668 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u43 Z2223 43),(R Z6917 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u30 (R u14 Z679 14) 30),Z4854,(R u30 (R u14 Z679 14) 30),(R u30 (R u14 Z679 14) 30)⟩,⟨Z1579,(R (R Z5843 u56 56) u120 120),Z1579,Z1579⟩,⟨(R u109 Z2356 109),(R (R Z7354 u16 16) u95 95),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z746 u16 16),Z4870,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1591,(R (R Z5859 u56 56) u120 120),Z1591,Z1591⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7372 u16 16) u95 95),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z164,Z3712,Z164,Z164⟩,⟨Z1002,Z5237,Z1002,Z1002⟩,⟨Z1861,(R Z6244 u16 16),Z1861,Z1861⟩,(R u113 Z2557 113)⟩,⟨⟨Z344,Z4056,Z344,Z344⟩,⟨Z1254,(R Z5383 u84 84),Z1254,Z1254⟩,⟨Z2041,(R Z6604 u95 95),Z2041,Z2041⟩,Z2830⟩,⟨⟨Z500,Z4552,Z500,Z500⟩,⟨Z1389,Z5682,Z1389,Z1389⟩,⟨(R u107 Z2229 107),(R Z6926 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u126 (R Z3207 u94 94) 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z813,(R Z4942 u84 84),Z813,Z813⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6012,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2480,Z7429,Z2480,Z2480⟩⟩,⟨⟨(R u1 Z205 1),Z3764,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u87 (R u86 Z1071 86) 87),(R (R Z5264 u56 56) u120 120),(R u87 (R u86 Z1071 86) 87),(R u87 (R u86 Z1071 86) 87)⟩,⟨Z1887,Z6304,Z1887,Z1887⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z375 u16 16),(R (R Z4239 u56 56) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1301,(R (R (R Z5414 u56 56) u84 84) u120 120),Z1301,Z1301⟩,⟨Z2067,Z6696,Z2067,Z2067⟩,(R u60 Z2962 60)⟩,⟨⟨(R u107 Z542 107),Z4674,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u60 Z1423 60),Z5720,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u43 Z2246 43),(R Z7173 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u126 Z3294 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3599,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5001,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1771,Z6076,Z1771,Z1771⟩,⟨(R u113 Z2508 113),Z7512,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u14 Z258 14),Z3823,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R (R u86 Z1142 86) u94 94),(R Z5341 u84 84),(R (R u86 Z1142 86) u94 94),(R (R u86 Z1142 86) u94 94)⟩,⟨Z1957,Z6388,Z1957,Z1957⟩,(R u49 Z2688 49)⟩,⟨⟨Z397,(R (R (R Z4300 u56 56) u84 84) u120 120),Z397,Z397⟩,⟨Z1321,Z5610,Z1321,Z1321⟩,⟨(R Z2101 u120 120),(R (R Z6778 u16 16) u64 64),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z591 u16 16),Z4740,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5753,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2301 45),(R Z7267 u95 95),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3651,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z979 87),(R (R Z5043 u56 56) u120 120),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u107 Z1818 107),Z6152,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2525 49),Z7638,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z315,Z3875,Z315,Z315⟩,⟨(R (R u87 Z1196 87) u95 95),(R Z5362 u84 84),(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨Z1990,Z6466,Z1990,Z1990⟩,(R u126 Z2768 126)⟩,⟨⟨(R u65 Z449 65),(R (R Z4497 u56 56) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1354 u94 94),(R (R Z5649 u56 56) u120 120),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2203,(R Z6857 u95 95),Z2203,Z2203⟩,(R u45 Z3121 45)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z4794 u84 84),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R (R Z1516 u94 94) u95 95),Z5806,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u109 Z2325 109),(R Z7325 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3500,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z750,(R (R Z4890 u56 56) u120 120),Z750,Z750⟩,⟨Z1630,(R Z5966 u16 16),Z1630,Z1630⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7387 u16 16) u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z178,Z3722,Z178,Z178⟩,⟨Z1006,Z5241,Z1006,Z1006⟩,⟨Z1866,(R (R Z6264 u16 16) u95 95),Z1866,Z1866⟩,(R u49 Z2578 49)⟩,⟨⟨Z353,Z4104,Z353,Z353⟩,⟨Z1278,(R Z5391 u84 84),Z1278,Z1278⟩,⟨Z2047,(R Z6620 u95 95),Z2047,Z2047⟩,(R Z2834 u120 120)⟩,⟨⟨(R Z507 u78 78),(R (R Z4574 u56 56) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1409 u95 95),(R (R Z5689 u56 56) u120 120),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u107 Z2234 107),(R Z6951 u95 95),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3555,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z823,(R Z4951 u84 84),Z823,Z823⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6028 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2484,Z7451,Z2484,Z2484⟩⟩,⟨⟨(R u65 Z221 65),Z3771,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1082 87),Z5276,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u45 Z1892 45),Z6328,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u60 Z2637 60)⟩,⟨⟨Z380,(R Z4269 u84 84),Z380,Z380⟩,⟨Z1306,Z5593,Z1306,Z1306⟩,⟨Z2080,Z6725,Z2080,Z2080⟩,(R u126 Z2989 126)⟩,⟨⟨(R u107 Z551 107),(R (R Z4694 u56 56) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u60 Z1429 60),(R (R Z5728 u56 56) u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7182 u16 16),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z904 u22 22),(R (R Z5008 u56 56) u120 120),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1778,Z6092,Z1778,Z1778⟩,⟨(R u113 Z2512 113),(R Z7530 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z277,Z3845,Z277,Z277⟩,⟨(R (R u86 Z1147 86) u94 94),(R Z5346 u84 84),(R (R u86 Z1147 86) u94 94),(R (R u86 Z1147 86) u94 94)⟩,⟨Z1967,Z6408,Z1967,Z1967⟩,(R u113 Z2708 113)⟩,⟨⟨Z401,Z4436,Z401,Z401⟩,⟨(R u30 Z1326 30),Z5619,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6788,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u60 Z3061 60)⟩,⟨⟨Z605,Z4771,Z605,Z605⟩,⟨(R u30 Z1468 30),(R (R Z5764 u56 56) u120 120),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u45 Z2310 45),(R Z7295 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z986 u84 84),(R Z5196 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u107 Z1830 107),(R Z6170 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2529 49),(R Z7707 u95 95),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z328,Z3883,Z328,Z328⟩,⟨(R (R u87 Z1200 87) u95 95),(R Z5366 u84 84),(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨Z1994,Z6480,Z1994,Z1994⟩,(R u126 (R u86 Z2778 86) 126)⟩,⟨⟨(R u14 Z466 14),Z4516,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1359 u94 94),Z5657,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2212 43),Z6869,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u45 Z634 45),Z4833,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 (R u14 Z1525 14) 30),(R (R Z5819 u56 56) u120 120),(R u30 (R u14 Z1525 14) 30),(R u30 (R u14 Z1525 14) 30)⟩,⟨Z2329,(R Z7336 u16 16),Z2329,Z2329⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z774 u95 95),(R Z4921 u84 84),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1669,Z5980,Z1669,Z1669⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7399,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3741,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1014,Z5247,Z1014,Z1014⟩,⟨Z1876,(R Z6276 u16 16),Z1876,Z1876⟩,(R u49 Z2588 49)⟩,⟨⟨Z359,(R Z4192 u84 84),Z359,Z359⟩,⟨Z1283,(R Z5398 u84 84),Z1283,Z1283⟩,⟨Z2051,Z6648,Z2051,Z2051⟩,(R u49 Z2911 49)⟩,⟨⟨Z512,Z4604,Z512,Z512⟩,⟨Z1413,(R (R Z5698 u56 56) u120 120),Z1413,Z1413⟩,⟨(R u107 Z2238 107),(R Z7010 u95 95),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3561,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z827 u78 78),Z4986,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1746,Z6044,Z1746,Z1746⟩,⟨(R u49 Z2492 49),(R Z7478 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3800,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u86 Z1125 86),(R (R Z5294 u56 56) u120 120),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u109 Z1924 109),Z6344,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2651 u56 56)⟩,⟨⟨Z386,(R Z4274 u84 84),Z386,Z386⟩,⟨(R u30 Z1313 30),Z5600,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2088,(R Z6748 u16 16),Z2088,Z2088⟩,(R Z2996 u124 124)⟩,⟨⟨(R u107 Z558 107),(R (R Z4717 u56 56) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1434,(R (R Z5734 u56 56) u120 120),Z1434,Z1434⟩,⟨(R u107 Z2270 107),Z7200,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3321⟩⟩,⟨⟨⟨Z87,Z3619,Z87,Z87⟩,⟨(R u86 Z926 86),(R (R Z5017 u56 56) u120 120),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1782,Z6112,Z1782,Z1782⟩,⟨(R u113 Z2516 113),(R Z7556 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u86 Z292 86),Z3859,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u87 Z1180 87),(R Z5352 u84 84),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1975,Z6428,Z1975,Z1975⟩,(R u113 Z2720 113)⟩,⟨⟨Z405,(R (R Z4454 u56 56) u120 120),Z405,Z405⟩,⟨Z1337,(R (R Z5628 u56 56) u120 120),Z1337,Z1337⟩,⟨Z2175,Z6800,Z2175,Z2175⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z611,(R (R Z4780 u56 56) u120 120),Z611,Z611⟩,⟨(R u30 Z1473 30),(R (R Z5775 u56 56) u120 120),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u109 Z2315 109),(R Z7301 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3395⟩⟩,⟨⟨⟨Z139,Z3674,Z139,Z139⟩,⟨Z993,(R Z5200 u84 84),Z993,Z993⟩,⟨Z1841,Z6188,Z1841,Z1841⟩,⟨(R u113 Z2549 113),(R Z7726 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z333,(R Z3987 u84 84),Z333,Z333⟩,⟨(R (R (R Z1223 u22 22) u23 23) u56 56),(R Z5372 u84 84),(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R (R Z1223 u22 22) u23 23) u56 56)⟩,⟨Z2012,(R Z6504 u95 95),Z2012,Z2012⟩,Z2801⟩,⟨⟨Z475,Z4533,Z475,Z475⟩,⟨Z1371,Z5663,Z1371,Z1371⟩,⟨(R u43 Z2219 43),(R Z6873 u64 64),(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u109 Z663 109),Z4844,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1575,Z5831,Z1575,Z1575⟩,⟨(R u45 Z2334 45),(R Z7347 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z809,(R (R Z4933 u56 56) u120 120),Z809,Z809⟩,⟨(R (R Z1673 u94 94) u95 95),Z6005,(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R Z2457 u16 16),(R Z7410 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z193 u84 84),Z3760,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5254 u56 56) u120 120),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1882,(R (R Z6289 u16 16) u64 64),Z1882,Z1882⟩,(R u113 Z2604 113)⟩,⟨⟨Z366,Z4234,Z366,Z366⟩,⟨Z1290,(R (R (R Z5404 u56 56) u84 84) u120 120),Z1290,Z1290⟩,⟨Z2058,Z6680,Z2058,Z2058⟩,Z2942⟩,⟨⟨(R u43 Z522 43),(R (R Z4636 u56 56) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1419,Z5711,Z1419,Z1419⟩,⟨Z2242,(R Z7026 u64 64),Z2242,Z2242⟩,(R Z3261 u95 95)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4992,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,Z6060,Z1756,Z1756⟩,⟨(R u49 Z2502 49),Z7494,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3814,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1133 86),(R (R Z5303 u56 56) u120 120),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1939,Z6364,Z1939,Z1939⟩,(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,⟨⟨Z393,(R Z4296 u84 84),Z393,Z393⟩,⟨Z1317,(R (R Z5604 u56 56) u120 120),Z1317,Z1317⟩,⟨Z2097,(R Z6769 u16 16),Z2097,Z2097⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z586 u16 16),Z4734,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1451,Z5742,Z1451,Z1451⟩,⟨(R u107 Z2277 107),(R Z7219 u95 95),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3637,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z957 u23 23),(R (R Z5025 u56 56) u120 120),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u43 Z1801 43),Z6132,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2521 113),(R Z7607 u95 95),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z304,Z3863,Z304,Z304⟩,⟨(R u87 Z1187 87),(R Z5356 u84 84),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1985,Z6444,Z1985,Z1985⟩,(R (R (R Z2756 u22 22) u56 56) u62 62)⟩,⟨⟨Z429,Z4472,Z429,Z429⟩,⟨Z1347,(R (R Z5639 u56 56) u120 120),Z1347,Z1347⟩,⟨Z2197,Z6824,Z2197,Z2197⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z615,(R Z4788 u84 84),Z615,Z615⟩,⟨Z1510,Z5797,Z1510,Z1510⟩,⟨(R u109 Z2320 109),(R Z7308 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3432⟩⟩,⟨⟨⟨Z158,Z3684,Z158,Z158⟩,⟨Z998,(R (R (R Z5204 u56 56) u84 84) u120 120),Z998,Z998⟩,⟨Z1850,Z6216,Z1850,Z1850⟩,⟨(R u113 Z2553 113),(R Z7836 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4033 u56 56) u120 120),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 (R u86 Z1229 86) 87),(R Z5377 u84 84),(R u87 (R u86 Z1229 86) 87),(R u87 (R u86 Z1229 86) 87)⟩,⟨Z2021,Z6548,Z2021,Z2021⟩,(R (R Z2811 u23 23) u56 56)⟩,⟨⟨Z488,(R (R Z4537 u56 56) u120 120),Z488,Z488⟩,⟨Z1384,Z5671,Z1384,Z1384⟩,⟨(R u43 Z2224 43),(R Z6918 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u126 Z3196 126)⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R (R Z4855 u56 56) u120 120),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1582,Z5846,Z1582,Z1582⟩,⟨(R u109 Z2357 109),(R Z7355 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z747 u16 16),(R (R Z4872 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1625,(R (R Z5865 u56 56) u120 120),Z1625,Z1625⟩,⟨Z2382,(R (R (R Z7376 u16 16) u64 64) u95 95),Z2382,Z2382⟩⟩,⟨⟨Z172,Z3715,Z172,Z172⟩,⟨Z1003,Z5238,Z1003,Z1003⟩,⟨Z1862,(R Z6248 u16 16),Z1862,Z1862⟩,(R u113 Z2558 113)⟩,⟨⟨(R u87 Z345 87),(R Z4060 u84 84),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1255,(R Z5384 u84 84),Z1255,Z1255⟩,⟨Z2043,(R Z6608 u95 95),Z2043,Z2043⟩,(R u87 Z2831 87)⟩,⟨⟨Z501,Z4568,Z501,Z501⟩,⟨Z1390,(R (R Z5683 u56 56) u120 120),Z1390,Z1390⟩,⟨(R u107 Z2230 107),(R Z6927 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u126 (R Z3208 u94 94) 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z820,(R Z4946 u84 84),Z820,Z820⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6016,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2481,Z7439,Z2481,Z2481⟩⟩,⟨⟨(R u1 Z206 1),Z3765,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 (R u86 Z1072 86) 87),Z5267,(R u87 (R u86 Z1072 86) 87),(R u87 (R u86 Z1072 86) 87)⟩,⟨Z1888,Z6308,Z1888,Z1888⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z377 u16 16),(R (R Z4240 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1302,Z5587,Z1302,Z1302⟩,⟨Z2076,(R Z6715 u16 16),Z2076,Z2076⟩,(R Z2971 u62 62)⟩,⟨⟨(R u107 Z545 107),Z4676,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u60 Z1426 60),(R (R Z5721 u56 56) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u43 Z2247 43),(R Z7174 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3601,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5002,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1772,Z6077,Z1772,Z1772⟩,⟨(R u113 Z2509 113),(R Z7514 u95 95),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3830,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R (R u86 Z1143 86) u94 94),(R Z5342 u84 84),(R (R u86 Z1143 86) u94 94),(R (R u86 Z1143 86) u94 94)⟩,⟨Z1962,Z6392,Z1962,Z1962⟩,(R u49 Z2692 49)⟩,⟨⟨Z398,(R Z4312 u84 84),Z398,Z398⟩,⟨Z1322,Z5611,Z1322,Z1322⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6779,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 Z3045 107)⟩,⟨⟨Z599,Z4745,Z599,Z599⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5757 u56 56) u120 120),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2306 45),(R (R Z7271 u64 64) u95 95),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3652,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z980 87),(R (R Z5047 u56 56) u120 120),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u107 Z1819 107),Z6156,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2526 49),Z7647,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z318,Z3880,Z318,Z318⟩,⟨(R u87 Z1197 87),(R Z5363 u84 84),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1991,Z6468,Z1991,Z1991⟩,(R u126 (R u86 Z2769 86) 126)⟩,⟨⟨Z455,(R (R Z4498 u56 56) u120 120),Z455,Z455⟩,⟨(R Z1355 u94 94),Z5653,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2204,(R Z6858 u95 95),Z2204,Z2204⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (R (R Z4795 u56 56) u84 84) u120 120),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R Z1517 u94 94),(R (R Z5807 u56 56) u120 120),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2326 109),(R (R Z7331 u16 16) u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z752,(R (R Z4894 u56 56) u120 120),Z752,Z752⟩,⟨(R u30 Z1636 30),(R Z5968 u16 16),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7390 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z180,Z3724,Z180,Z180⟩,⟨Z1007,Z5242,Z1007,Z1007⟩,⟨Z1867,(R Z6268 u16 16),Z1867,Z1867⟩,(R u49 Z2579 49)⟩,⟨⟨Z354,(R (R Z4106 u56 56) u120 120),Z354,Z354⟩,⟨Z1279,(R Z5392 u84 84),Z1279,Z1279⟩,⟨Z2048,(R Z6624 u95 95),Z2048,Z2048⟩,Z2893⟩,⟨⟨(R Z508 u78 78),(R (R Z4575 u56 56) u120 120),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1410,Z5693,Z1410,Z1410⟩,⟨(R u107 Z2235 107),Z6954,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z35,Z3557,Z35,Z35⟩,⟨(R Z824 u78 78),Z4980,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6032,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2485,(R Z7463 u95 95),Z2485,Z2485⟩⟩,⟨⟨(R u65 Z225 65),Z3773,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1083 87),(R (R Z5281 u56 56) u120 120),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u45 Z1898 45),Z6332,(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u60 Z2642 60)⟩,⟨⟨Z381,(R Z4270 u84 84),Z381,Z381⟩,⟨Z1307,(R (R Z5594 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2082,Z6726,Z2082,Z2082⟩,(R u126 Z2990 126)⟩,⟨⟨(R u107 Z554 107),(R (R Z4696 u56 56) u120 120),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u60 Z1431 60),Z5731,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u43 Z2251 43),(R Z7183 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z905 u22 22),Z5011,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1779,Z6096,Z1779,Z1779⟩,⟨(R u113 Z2513 113),(R Z7541 u95 95),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u86 Z283 86),Z3847,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u87 Z1175 87),(R Z5347 u84 84),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1968,Z6412,Z1968,Z1968⟩,(R u113 Z2714 113)⟩,⟨⟨Z402,Z4448,Z402,Z402⟩,⟨Z1327,Z5620,Z1327,Z1327⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6792 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u60 Z3067 60)⟩,⟨⟨Z606,Z4772,Z606,Z606⟩,⟨(R u30 Z1470 30),Z5767,(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u45 Z2311 45),(R Z7296 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z990,(R Z5197 u84 84),Z990,Z990⟩,⟨Z1833,Z6176,Z1833,Z1833⟩,⟨(R u49 Z2530 49),(R (R Z7711 u64 64) u95 95),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3885,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1201,(R Z5367 u84 84),Z1201,Z1201⟩,⟨Z1995,Z6484,Z1995,Z1995⟩,(R u86 Z2779 86)⟩,⟨⟨(R u14 Z470 14),Z4522,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1360,Z5658,Z1360,Z1360⟩,⟨(R u43 Z2213 43),Z6870,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u109 Z657 109),(R (R Z4834 u56 56) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 (R u14 Z1531 14) 30),Z5823,(R u30 (R u14 Z1531 14) 30),(R u30 (R u14 Z1531 14) 30)⟩,⟨(R u45 Z2330 45),(R Z7337 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3512,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z775 u95 95),Z4924,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1670,Z5984,Z1670,Z1670⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7401,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z189,Z3756,Z189,Z189⟩,⟨Z1042,Z5248,Z1042,Z1042⟩,⟨Z1877,(R Z6280 u16 16),Z1877,Z1877⟩,(R u49 Z2591 49)⟩,⟨⟨Z360,Z4210,Z360,Z360⟩,⟨Z1284,(R (R (R Z5399 u56 56) u84 84) u120 120),Z1284,Z1284⟩,⟨Z2053,Z6664,Z2053,Z2053⟩,(R u113 Z2928 113)⟩,⟨⟨(R u43 Z516 43),(R (R Z4605 u56 56) u120 120),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1416,Z5701,Z1416,Z1416⟩,⟨(R u107 Z2239 107),(R Z7011 u95 95),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3239⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z828,(R (R Z4987 u56 56) u120 120),Z828,Z828⟩,⟨Z1749,Z6048,Z1749,Z1749⟩,⟨(R u49 Z2495 49),(R Z7488 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3810,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1127 86),Z5298,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u109 Z1925 109),(R Z6348 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z388,(R Z4278 u84 84),Z388,Z388⟩,⟨(R u30 Z1314 30),Z5601,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2090,Z6758,Z2090,Z2090⟩,Z2999⟩,⟨⟨Z565,(R (R Z4718 u56 56) u120 120),Z565,Z565⟩,⟨Z1440,Z5737,Z1440,Z1440⟩,⟨(R u107 Z2272 107),(R Z7201 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3322⟩⟩,⟨⟨⟨Z88,Z3620,Z88,Z88⟩,⟨(R u86 Z927 86),Z5020,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1784,Z6116,Z1784,Z1784⟩,⟨(R u113 Z2517 113),Z7567,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3860,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1181 87),(R Z5353 u84 84),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1976,Z6432,Z1976,Z1976⟩,(R u113 Z2726 113)⟩,⟨⟨Z406,(R (R Z4455 u56 56) u120 120),Z406,Z406⟩,⟨Z1341,Z5632,Z1341,Z1341⟩,⟨Z2176,Z6801,Z2176,Z2176⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z612,Z4783,Z612,Z612⟩,⟨Z1477,(R (R Z5779 u56 56) u120 120),Z1477,Z1477⟩,⟨(R u109 Z2316 109),(R Z7302 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3399⟩⟩,⟨⟨⟨Z141,Z3675,Z141,Z141⟩,⟨Z994,(R Z5201 u84 84),Z994,Z994⟩,⟨Z1843,Z6196,Z1843,Z1843⟩,⟨(R u113 Z2550 113),(R Z7732 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u87 Z334 87),Z4005,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R (R Z1224 u22 22) u23 23) u56 56),(R Z5373 u84 84),(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R (R Z1224 u22 22) u23 23) u56 56)⟩,⟨Z2017,Z6508,Z2017,Z2017⟩,Z2804⟩,⟨⟨(R u14 Z477 14),Z4534,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1374,Z5664,Z1374,Z1374⟩,⟨(R u43 Z2221 43),(R Z6900 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u109 Z664 109),(R (R Z4845 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1576,(R (R Z5834 u56 56) u120 120),Z1576,Z1576⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7351 u16 16),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3522,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z810,(R Z4939 u84 84),Z810,Z810⟩,⟨(R (R Z1674 u94 94) u95 95),Z6006,(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7423,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z194,Z3761,Z194,Z194⟩,⟨(R Z1067 u22 22),Z5257,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1884,(R (R Z6292 u16 16) u64 64),Z1884,Z1884⟩,(R u113 Z2605 113)⟩,⟨⟨Z369,Z4236,Z369,Z369⟩,⟨Z1292,(R Z5407 u84 84),Z1292,Z1292⟩,⟨Z2060,Z6684,Z2060,Z2060⟩,Z2946⟩,⟨⟨(R u43 Z525 43),Z4645,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u60 Z1420 60),(R (R Z5713 u56 56) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u43 Z2243 43),(R Z7030 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3262 u95 95)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3585,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4993,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1768,Z6064,Z1768,Z1768⟩,⟨(R u49 Z2505 49),Z7496,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z244,Z3817,Z244,Z244⟩,⟨(R u86 Z1134 86),Z5306,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1943,(R Z6372 u95 95),Z1943,Z1943⟩,(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,⟨⟨Z394,(R (R (R Z4297 u56 56) u84 84) u120 120),Z394,Z394⟩,⟨(R u30 Z1318 30),Z5607,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R Z2098 u120 120),(R (R Z6771 u16 16) u95 95),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z587 u16 16),(R Z4735 u84 84),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5743 u56 56) u120 120),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2298 45),(R Z7240 u95 95),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z958 u23 23),(R (R Z5032 u56 56) u120 120),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u43 Z1802 43),(R Z6140 u95 95),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2522,(R (R Z7611 u64 64) u95 95),Z2522,Z2522⟩⟩,⟨⟨Z305,Z3864,Z305,Z305⟩,⟨(R u87 Z1190 87),(R Z5357 u84 84),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1986,Z6452,Z1986,Z1986⟩,(R (R Z2757 u22 22) u56 56)⟩,⟨⟨(R u65 Z437 65),Z4493,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1348,Z5642,Z1348,Z1348⟩,⟨Z2199,Z6833,Z2199,Z2199⟩,Z3105⟩,⟨⟨Z616,(R Z4791 u84 84),Z616,Z616⟩,⟨(R (R Z1513 u94 94) u95 95),(R (R Z5798 u56 56) u120 120),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u109 Z2321 109),(R Z7310 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3433⟩⟩,⟨⟨⟨Z159,Z3707,Z159,Z159⟩,⟨Z999,(R Z5207 u84 84),Z999,Z999⟩,⟨Z1856,Z6220,Z1856,Z1856⟩,⟨(R u113 Z2554 113),(R Z7841 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z341,(R (R Z4034 u56 56) u120 120),Z341,Z341⟩,⟨(R u87 (R u86 Z1230 86) 87),(R (R (R Z5378 u56 56) u84 84) u120 120),(R u87 (R u86 Z1230 86) 87),(R u87 (R u86 Z1230 86) 87)⟩,⟨Z2028,Z6552,Z2028,Z2028⟩,Z2827⟩,⟨⟨Z489,(R (R Z4538 u56 56) u120 120),Z489,Z489⟩,⟨Z1385,Z5675,Z1385,Z1385⟩,⟨(R u43 Z2225 43),(R Z6919 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u30 (R u14 Z691 14) 30),Z4858,(R u30 (R u14 Z691 14) 30),(R u30 (R u14 Z691 14) 30)⟩,⟨Z1584,(R (R Z5849 u56 56) u120 120),Z1584,Z1584⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7357 u16 16),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3496,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z748 u16 16),(R (R Z4879 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u30 Z1626 30),Z5956,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7378 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z174,Z3716,Z174,Z174⟩,⟨Z1004,Z5239,Z1004,Z1004⟩,⟨Z1863,(R Z6252 u16 16),Z1863,Z1863⟩,Z2575⟩,⟨⟨(R u87 Z346 87),Z4078,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1275,(R Z5385 u84 84),Z1275,Z1275⟩,⟨Z2044,(R Z6612 u95 95),Z2044,Z2044⟩,(R u87 Z2832 87)⟩,⟨⟨Z505,Z4572,Z505,Z505⟩,⟨(R Z1407 u95 95),Z5686,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u107 Z2232 107),(R (R Z6931 u16 16) u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z821,(R Z4947 u84 84),Z821,Z821⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6020,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2482,(R Z7443 u64 64),Z2482,Z2482⟩⟩,⟨⟨(R u1 Z211 1),Z3767,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u86 Z1076 86),Z5271,(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1889,Z6312,Z1889,Z1889⟩,Z2628⟩,⟨⟨(R Z378 u16 16),Z4250,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1304,Z5588,Z1304,Z1304⟩,⟨Z2077,Z6717,Z2077,Z2077⟩,(R u126 Z2978 126)⟩,⟨⟨(R u107 Z547 107),(R (R Z4678 u56 56) u120 120),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1427,Z5724,Z1427,Z1427⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7176 u16 16),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3602,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5003,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1775,Z6080,Z1775,Z1775⟩,⟨(R u113 Z2510 113),Z7517,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3842,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R u86 Z1145 86) u94 94),(R Z5343 u84 84),(R (R u86 Z1145 86) u94 94),(R (R u86 Z1145 86) u94 94)⟩,⟨Z1964,(R Z6400 u64 64),Z1964,Z1964⟩,(R u49 Z2694 49)⟩,⟨⟨Z399,Z4426,Z399,Z399⟩,⟨(R u30 Z1324 30),(R (R Z5613 u56 56) u120 120),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6781,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z3047 u124 124)⟩,⟨⟨Z602,(R (R Z4747 u56 56) u120 120),Z602,Z602⟩,⟨Z1466,Z5760,Z1466,Z1466⟩,⟨(R u45 Z2307 45),(R Z7282 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3653,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z981 87),(R (R Z5053 u56 56) u120 120),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u107 Z1827 107),Z6160,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2527 49),(R Z7677 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3881,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R u87 Z1198 87) u95 95),(R Z5364 u84 84),(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨Z1992,Z6472,Z1992,Z1992⟩,(R u86 Z2770 86)⟩,⟨⟨Z459,(R (R Z4499 u56 56) u120 120),Z459,Z459⟩,⟨(R Z1356 u94 94),Z5654,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2205,(R (R Z6862 u64 64) u95 95),Z2205,Z2205⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R Z4798 u84 84),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R Z1518 u95 95),Z5810,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u109 Z2327 109),(R Z7333 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z772,Z4897,Z772,Z772⟩,⟨(R (R Z1650 u16 16) u64 64),Z5972,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7391 u16 16) u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z182,Z3733,Z182,Z182⟩,⟨Z1008,(R (R Z5243 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1869,(R Z6272 u16 16),Z1869,Z1869⟩,(R u49 Z2586 49)⟩,⟨⟨Z356,(R (R Z4108 u56 56) u120 120),Z356,Z356⟩,⟨Z1280,(R (R (R Z5393 u56 56) u84 84) u120 120),Z1280,Z1280⟩,⟨Z2049,(R (R Z6628 u64 64) u95 95),Z2049,Z2049⟩,(R u49 Z2898 49)⟩,⟨⟨(R Z510 u78 78),(R (R Z4576 u56 56) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1411 u95 95),(R (R Z5694 u56 56) u120 120),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u107 Z2236 107),(R Z6963 u95 95),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3559,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z825 u78 78),Z4981,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1731,Z6036,Z1731,Z1731⟩,⟨(R u49 Z2490 49),(R (R Z7467 u64 64) u95 95),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3774,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 Z1122 86),Z5287,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1913,Z6336,Z1913,Z1913⟩,(R u60 Z2643 60)⟩,⟨⟨Z383,(R Z4271 u84 84),Z383,Z383⟩,⟨Z1309,Z5597,Z1309,Z1309⟩,⟨Z2084,(R Z6730 u64 64),Z2084,Z2084⟩,(R u126 Z2991 126)⟩,⟨⟨(R u107 Z556 107),Z4706,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u60 Z1432 60),Z5732,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z7187 u16 16) u64 64),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z906 u22 22),Z5013,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1780,(R Z6100 u64 64),Z1780,Z1780⟩,⟨(R u113 Z2514 113),Z7547,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3854,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u87 Z1177 87),(R (R (R Z5348 u56 56) u84 84) u120 120),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1969,(R Z6420 u95 95),Z1969,Z1969⟩,(R u113 Z2718 113)⟩,⟨⟨Z403,Z4452,Z403,Z403⟩,⟨Z1335,(R (R Z5621 u56 56) u120 120),Z1335,Z1335⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6794,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u60 Z3068 60)⟩,⟨⟨Z607,Z4773,Z607,Z607⟩,⟨(R u30 Z1471 30),(R (R Z5770 u56 56) u120 120),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 Z2312 45),(R Z7297 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3671,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z991,(R Z5198 u84 84),Z991,Z991⟩,⟨Z1837,Z6180,Z1837,Z1837⟩,⟨(R u49 Z2531 49),Z7718,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z331,Z3886,Z331,Z331⟩,⟨Z1218,(R Z5368 u84 84),Z1218,Z1218⟩,⟨Z2006,Z6488,Z2006,Z2006⟩,(R u126 (R u86 Z2780 86) 126)⟩,⟨⟨(R u14 Z471 14),Z4530,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1362,(R (R Z5659 u56 56) u120 120),Z1362,Z1362⟩,⟨(R u43 Z2214 43),Z6871,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u109 Z659 109),Z4837,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R u30 (R Z1541 u22 22) 30) u62 62),(R (R Z5824 u56 56) u120 120),(R (R u30 (R Z1541 u22 22) 30) u62 62),(R (R u30 (R Z1541 u22 22) 30) u62 62)⟩,⟨(R u45 Z2331 45),(R Z7338 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z776 u95 95),Z4926,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1671,Z5992,Z1671,Z1671⟩,⟨Z2435,Z7405,Z2435,Z2435⟩⟩,⟨⟨(R Z190 u84 84),Z3758,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1063 u22 22) u23 23),Z5252,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1879,(R Z6284 u16 16),Z1879,Z1879⟩,(R u113 Z2602 113)⟩,⟨⟨Z363,Z4214,Z363,Z363⟩,⟨Z1286,(R Z5402 u84 84),Z1286,Z1286⟩,⟨Z2054,(R Z6672 u64 64),Z2054,Z2054⟩,(R u113 Z2934 113)⟩,⟨⟨(R u43 Z519 43),(R (R Z4607 u56 56) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u60 Z1417 60),(R (R Z5704 u56 56) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u107 Z2240 107),(R (R Z7015 u64 64) u95 95),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3242⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z829 u78 78),Z4990,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1754,Z6052,Z1754,Z1754⟩,⟨(R u49 Z2496 49),Z7490,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3811,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1128 86),(R (R Z5299 u56 56) u120 120),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u109 Z1930 109),Z6352,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,⟨⟨Z390,(R Z4280 u84 84),Z390,Z390⟩,⟨Z1315,Z5602,Z1315,Z1315⟩,⟨Z2093,(R Z6763 u64 64),Z2093,Z2093⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z573,(R (R Z4719 u56 56) u120 120),Z573,Z573⟩,⟨Z1442,Z5738,Z1442,Z1442⟩,⟨(R u107 Z2273 107),Z7204,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z933 u84 84),Z5023,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u43 Z1789 43),Z6120,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2518 113),Z7583,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z300,Z3861,Z300,Z300⟩,⟨(R u87 Z1184 87),(R Z5354 u84 84),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1981,Z6436,Z1981,Z1981⟩,Z2731⟩,⟨⟨(R u1 Z414 1),(R (R Z4456 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1342,(R (R Z5634 u56 56) u120 120),Z1342,Z1342⟩,⟨Z2177,Z6812,Z2177,Z2177⟩,(R u60 Z3076 60)⟩,⟨⟨Z613,(R Z4786 u84 84),Z613,Z613⟩,⟨Z1492,(R (R Z5785 u56 56) u120 120),Z1492,Z1492⟩,⟨(R u109 Z2317 109),(R Z7305 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3401⟩⟩,⟨⟨⟨Z146,Z3680,Z146,Z146⟩,⟨Z995,(R Z5202 u84 84),Z995,Z995⟩,⟨Z1847,(R Z6204 u95 95),Z1847,Z1847⟩,⟨(R u113 Z2551 113),(R Z7758 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z335,Z4007,Z335,Z335⟩,⟨(R (R (R Z1225 u22 22) u23 23) u56 56),(R Z5374 u84 84),(R (R (R Z1225 u22 22) u23 23) u56 56),(R (R (R Z1225 u22 22) u23 23) u56 56)⟩,⟨Z2018,Z6524,Z2018,Z2018⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨(R u14 Z478 14),Z4535,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1382,Z5666,Z1382,Z1382⟩,⟨(R u43 Z2222 43),Z6905,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u126 Z3185 126)⟩,⟨⟨(R Z665 u78 78),Z4848,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1578,(R (R Z5839 u56 56) u120 120),Z1578,Z1578⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7352 u16 16) u64 64),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3525,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z811,(R Z4940 u84 84),Z811,Z811⟩,⟨(R (R Z1675 u94 94) u95 95),Z6007,(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7424,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3762,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1068 u23 23),Z5258,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1885,Z6296,Z1885,Z1885⟩,(R u113 Z2613 113)⟩,⟨⟨Z372,(R (R Z4237 u56 56) u120 120),Z372,Z372⟩,⟨Z1293,(R (R (R Z5408 u56 56) u84 84) u120 120),Z1293,Z1293⟩,⟨Z2062,(R Z6688 u64 64),Z2062,Z2062⟩,(R u60 Z2949 60)⟩,⟨⟨(R u43 Z530 43),Z4648,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1421,Z5716,Z1421,Z1421⟩,⟨(R u43 Z2244 43),(R (R Z7060 u16 16) u95 95),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3263 u95 95)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4997,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1769,(R Z6070 u95 95),Z1769,Z1769⟩,⟨(R u113 Z2506 113),Z7502,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z247,Z3818,Z247,Z247⟩,⟨(R u86 Z1137 86),(R (R Z5309 u56 56) u120 120),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z1950,Z6380,Z1950,Z1950⟩,(R u49 Z2682 49)⟩,⟨⟨Z395,(R (R (R Z4298 u56 56) u84 84) u120 120),Z395,Z395⟩,⟨(R u30 Z1319 30),Z5608,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R Z2099 u120 120),(R Z6773 u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z588 u16 16),Z4738,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1462 u124 124),Z5746,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2299 45),(R Z7247 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3641,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z959 u23 23),(R (R Z5038 u56 56) u120 120),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1807,Z6144,Z1807,Z1807⟩,⟨(R u49 Z2523 49),(R Z7617 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z307,Z3866,Z307,Z307⟩,⟨(R u87 Z1193 87),(R Z5358 u84 84),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1987,Z6456,Z1987,Z1987⟩,(R (R Z2759 u22 22) u62 62)⟩,⟨⟨(R u65 Z440 65),Z4495,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,(R (R Z5643 u56 56) u120 120),Z1349,Z1349⟩,⟨Z2201,Z6834,Z2201,Z2201⟩,(R u45 Z3117 45)⟩,⟨⟨Z617,(R Z4792 u84 84),Z617,Z617⟩,⟨(R (R Z1514 u94 94) u95 95),Z5802,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u109 Z2322 109),(R Z7314 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3434⟩⟩,⟨⟨⟨Z160,Z3708,Z160,Z160⟩,⟨Z1000,Z5235,Z1000,Z1000⟩,⟨Z1858,(R Z6236 u16 16),Z1858,Z1858⟩,⟨(R u113 Z2555 113),(R Z7842 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4036 u56 56) u120 120),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1235 87),(R Z5381 u84 84),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2032,Z6560,Z2032,Z2032⟩,(R u87 Z2828 87)⟩,⟨⟨Z495,(R (R Z4539 u56 56) u120 120),Z495,Z495⟩,⟨Z1386,(R (R Z5676 u56 56) u120 120),Z1386,Z1386⟩,⟨(R u107 Z2227 107),(R Z6920 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u126 Z3205 126)⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R Z4864 u56 56) u120 120),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1585,(R (R Z5853 u56 56) u120 120),Z1585,Z1585⟩,⟨(R u109 Z2360 109),(R (R Z7361 u16 16) u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3489⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31348 ok31348)
