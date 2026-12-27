import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s27641 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 123705863954585) (lf 7379472335485979164702) (lf 123705863954585) (lf 123705863954585)) (node (lf 110514274869385) (lf 936849886690279432) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 1153051258119880742) (lf 7047274535) (lf 7047274535))) (node (node (lf 92919001325703) (lf 1134999476013858856) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160329) (lf 9298059838636526469184) (lf 128105521160329) (lf 128105521160329)) (node (lf 8781650092016033906830) (lf 7674647252368028483596) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 1044942878038360132) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671480967) (lf 1143993478645252112) (lf 10671480967) (lf 10671480967)) (node (lf 1450033) (lf 140751649472524) (lf 1450033) (lf 1450033)) (node (lf 2023647) (lf 1153019371074240532) (lf 2023647) (lf 2023647)) (lf 9445881521099733975230)) (node (node (lf 2080579607) (lf 109961363914776) (lf 2080579607) (lf 2080579607)) (node (lf 17114325151) (lf 116010826203184) (lf 17114325151) (lf 17114325151)) (node (lf 1135030266232471756) (lf 1062963872007028816) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3178801))) (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 8265060166213724373022) (lf 1368227) (lf 1368227)) (node (lf 13893214411) (lf 7674512144379207122956) (lf 13893214411) (lf 13893214411)) (node (lf 128108541542600) (lf 1098979475557613610) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9597722763) (lf 13087801408) (lf 9597722763) (lf 9597722763)) (node (lf 1925291) (lf 123158187999296) (lf 1925291) (lf 1925291)) (node (lf 123709085573321) (lf 9003074034455920082956) (lf 123709085573321) (lf 123709085573321)) (node (lf 138554908754148) (lf 1153051259730493502) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10035389090457605750796) (lf 7600923328666862616592) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16308920467) (lf 116009618112550) (lf 16308920467) (lf 16308920467)) (node (lf 15101272277) (lf 792723705108496420) (lf 15101272277) (lf 15101272277)) (lf 3252619)) (node (node (lf 88520954929301) (lf 864777994168942620) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953460897) (lf 134155385372788) (lf 12953460897) (lf 12953460897)) (node (lf 141302345441441) (lf 7010528450110397169700) (lf 141302345441441) (lf 141302345441441)) (lf 3195205))) (node (node (node (lf 13221568645) (lf 1144021517400522768) (lf 13221568645) (lf 13221568645)) (node (lf 15503532199) (lf 7822338313941447966760) (lf 15503532199) (lf 15503532199)) (node (lf 114912724082829) (lf 6272631652368769122316) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023324234301610) (lf 1153019372953288752) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000833945388945089052676) (lf 14228414548) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 116561923440716) (lf 95119232770189) (lf 95119232770189)) (node (lf 1990867) (lf 140749837549582) (lf 1990867) (lf 1990867)) (lf 8389615723)) (node (node (lf 97317584773257) (lf 138548129792016) (lf 97317584773257) (lf 97317584773257)) (node (lf 105565532782744) (lf 134154579869812) (lf 105565532782744) (lf 105565532782744)) (node (lf 1007643) (lf 140748629737510) (lf 1007643) (lf 1007643)) (lf 3457297)) (node (node (lf 7969822186296669536392) (lf 918839882200645660) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 97926681115941660810297348) (lf 720654014831771656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 855785095276511268) (lf 1990887) (lf 1990887)) (lf 3539285))) (node (node (node (lf 11208417415) (lf 123156241842204) (lf 11208417415) (lf 11208417415)) (node (lf 92919941079177) (lf 9298077842039919706156) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854109071898083468) (lf 828755799320117260) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1067481769849749676) (lf 1153051258790969392) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 918828891447050372) (lf 6198790635077291409424) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040468651) (lf 138553498501216) (lf 16040468651) (lf 16040468651)) (node (lf 9003002017000365523092) (lf 1153011674492731412) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980599021)) (node (node (lf 7748434236364146507923) (lf 9297870665461944008728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16913006764) (lf 1098994318561935396) (lf 16913006764) (lf 16913006764)) (node (lf 6510321749) (lf 1098975076840013872) (lf 6510321749) (lf 6510321749)) (lf 3473695)) (node (node (lf 1302559) (lf 954876376337989660) (lf 1302559) (lf 1302559)) (node (lf 13893181639) (lf 8560027915313891016712) (lf 13893181639) (lf 13893181639)) (node (lf 7315693605) (lf 828755801064947750) (lf 7315693605) (lf 7315693605)) (lf 3309923)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 106113677861009) (lf 94568603549726) (lf 106113677861009) (lf 106113677861009)) (node (lf 114912455598217) (lf 140749837500424) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 7010555475006696325162) (lf 15638257863) (lf 15638257863))) (node (node (lf 92919001325701) (lf 954870334929666092) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560118005452542083208) (lf 8265060184905422045248) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535523155985) (lf 936849886958714892) (lf 44535523155985) (lf 44535523155985)) (node (lf 9224480056519836713138) (lf 1044949475108126800) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 8264852992934283558928) (lf 1187857) (lf 1187857)) (node (lf 35737416572945) (lf 950349691261059092) (lf 35737416572945) (lf 35737416572945)) (node (lf 2023575) (lf 140749837598740) (lf 2023575) (lf 2023575)) (lf 141304359002337)) (node (node (lf 10671562903) (lf 113259898847256) (lf 10671562903) (lf 10671562903)) (node (lf 175926223028272) (lf 140752455073840) (lf 175926223028272) (lf 175926223028272)) (node (lf 778271) (lf 140753058922600) (lf 778271) (lf 778271)) (lf 3424567))) (node (node (node (lf 872488965) (lf 89619861569552) (lf 872488965) (lf 872488965)) (node (lf 3020234789) (lf 116558836432926) (lf 3020234789) (lf 3020234789)) (node (lf 13893197963) (lf 747685508469276684) (lf 13893197963) (lf 13893197963)) (node (lf 128108541313192) (lf 1153029268155433002) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10403045515) (lf 918844288233209928) (lf 10403045515) (lf 10403045515)) (node (lf 59926672416811) (lf 139650862661696) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912724066449) (lf 738678309348737038) (lf 114912724066449) (lf 114912724066449)) (node (lf 138554908639444) (lf 1153049061915164752) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 114908697059469) (lf 9371810759746200797200) (lf 114908697059469) (lf 114908697059469)) (node (lf 7852154901) (lf 122607358967856) (lf 7852154901) (lf 7852154901)) (node (lf 15101272217) (lf 882795697656070180) (lf 15101272217) (lf 15101272217)) (lf 3211529)) (node (node (lf 101715631349911) (lf 1008893184392282140) (lf 101715631349911) (lf 101715631349911)) (node (lf 141300197695665) (lf 1098994320709419076) (lf 141300197695665) (lf 141300197695665)) (node (lf 9445746397716005191840) (lf 1153014974101405732) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3457353))) (node (node (node (lf 11074183301) (lf 900827138058944536) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663461) (lf 9298167911833444024360) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724033677) (lf 7010501415318493364236) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429788191944845590572) (lf 1062950678941237296) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 81000834017453136398098436) (lf 15033983072) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11879686309) (lf 139651667968076) (lf 11879686309) (lf 11879686309)) (node (lf 102762974726248130400632900) (lf 765699907515662356) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114816755)) (node (node (lf 6493974569610265067656) (lf 864774695634042904) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1564827) (lf 17181696160) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 882798996190953514) (lf 1810635) (lf 1810635)) (lf 3424537)) (node (node (lf 2080612379) (lf 12885426204) (lf 2080612379) (lf 2080612379)) (node (lf 125908377215173) (lf 738678308946083848) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 1071957877390688292) (lf 1925315) (lf 1925315)) (lf 3490135))) (node (node (node (lf 22541666230281) (lf 548892) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716168335497) (lf 9298113870836938735660) (lf 101716168335497) (lf 101716168335497)) (node (lf 100948774286038799349235726) (lf 8707628891700623392780) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 1062950679075455026) (lf 1957999) (lf 1957999))) (node (node (lf 9961376916589078724614) (lf 8264825971336519286800) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040468623) (lf 116009215262728) (lf 16040468623) (lf 16040468623)) (node (lf 729111) (lf 828755799856988180) (lf 729111) (lf 729111)) (lf 17249050845)) (node (node (lf 46731190542357) (lf 8264916047727113371672) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823350956063) (lf 950352991003951142) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820749) (lf 1062947379332612146) (lf 6241820749) (lf 6241820749)) (lf 3227941)) (node (node (lf 10551960982613777367054) (lf 1135023662652096540) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15503777927) (lf 8560036922513145774088) (lf 15503777927) (lf 15503777927)) (node (lf 15906709733) (lf 8560081975002093977638) (lf 15906709733) (lf 15906709733)) (lf 3178861)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 864779649745617040) (lf 7527136360068471586846) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8560262142083443769540) (lf 1153055654153191432) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781927) (lf 9002803834970951778346) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261243017) (lf 900827140743299136) (lf 110512261243017) (lf 110512261243017)) (node (lf 1342096881098178570) (lf 7822347334334842257472) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 53331750395977) (lf 1098979473544347660) (lf 53331750395977) (lf 53331750395977)) (node (lf 8389566549) (lf 1062977067757174888) (lf 8389566549) (lf 8389566549))) (node (node (lf 26939175854089) (lf 7822176171160722800656) (lf 26939175854089) (lf 26939175854089)) (node (lf 11879686289) (lf 116010825973780) (lf 11879686289) (lf 11879686289)) (node (lf 729173) (lf 1153035863748902932) (lf 729173) (lf 729173)) (lf 141304291885280)) (node (node (lf 711652314142883974) (lf 9298113859841822457880) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953575601) (lf 1062965522482430002) (lf 12953575601) (lf 12953575601)) (node (lf 1826975) (lf 6272640672762163413028) (lf 1826975) (lf 1826975)) (lf 3375425))) (node (node (node (lf 2483134469) (lf 864780748316999696) (lf 2483134469) (lf 2483134469)) (node (lf 774711505958748292) (lf 9371954882630858309662) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535388872717) (lf 101165808320524) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 9003074050948594499626) (lf 7449960491) (lf 7449960491))) (node (node (lf 7453250302387237781643) (lf 1135017070347386952) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 113263120072776) (lf 26941055082509) (lf 26941055082509)) (node (lf 8265082710607389065360) (lf 1098966279539032078) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 206715971502168) (lf 1153051262549065832) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 97317584773263) (lf 8265060158517142978576) (lf 97317584773263) (lf 97317584773263)) (node (lf 4228276263) (lf 12349341779) (lf 4228276263) (lf 4228276263)) (node (lf 761931) (lf 1071946882005975076) (lf 761931) (lf 761931)) (lf 3195149)) (node (node (lf 101715094446217) (lf 864783491727163420) (lf 101715094446217) (lf 101715094446217)) (node (lf 565315) (lf 140753864646772) (lf 565315) (lf 565315)) (node (lf 876647) (lf 7231916400593078714404) (lf 876647) (lf 876647)) (lf 3408207))) (node (node (node (lf 1006706695) (lf 1144021517937393688) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128487) (lf 7822284272944942678060) (lf 57727649128487) (lf 57727649128487)) (node (lf 121509793800333) (lf 1153011673955860492) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639725) (lf 8707746005082144538672) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95117487743109) (lf 1144037463741677664) (lf 95117487743109) (lf 95117487743109)) (node (lf 15906250925) (lf 138552290541646) (lf 15906250925) (lf 15906250925)) (node (lf 119311307415701) (lf 936836693356052500) (lf 119311307415701) (lf 119311307415701)) (lf 2056427)) (node (node (lf 7674638256168252850312) (lf 10200776728) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 2056371) (lf 1004399484933111844) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 1071950180540858410) (lf 1728715) (lf 1728715)) (lf 3391773)) (node (node (lf 1269907) (lf 13422362652) (lf 1269907) (lf 1269907)) (node (lf 8412670172896167502018) (lf 101165808287752) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 8707745998485074772004) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375457))) (node (node (node (lf 79791760533807327459983364) (lf 139648916504604) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318121808009) (lf 138550008840236) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912858300559) (lf 828759097855049740) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718443) (lf 8707746006181656166450) (lf 17114718443) (lf 17114718443))) (node (node (lf 113809185431691) (lf 711647907975233552) (lf 113809185431691) (lf 113809185431691)) (node (lf 16040583335) (lf 140751649439752) (lf 16040583335) (lf 16040583335)) (node (lf 1827033) (lf 828759098391920660) (lf 1827033) (lf 1827033)) (lf 9445872513900345131228)) (node (node (lf 117108257235077) (lf 7527136356769936703512) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953575583) (lf 950367284923760682) (lf 12953575583) (lf 12953575583)) (node (lf 6241755165) (lf 107764488863812) (lf 6241755165) (lf 6241755165)) (lf 3309863)) (node (node (lf 105014032031887) (lf 1144037459110920220) (lf 105014032031887) (lf 105014032031887)) (node (lf 40136939708425) (lf 8707628889501600137224) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 828760199111524390) (lf 16443613413) (lf 16443613413)) (lf 3162479)))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 9298023791147809767454) (lf 303139) (lf 303139)) (node (lf 8560262142083443769480) (lf 6051198665889813790732) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047028777) (lf 1153019372550635562) (lf 7047028777) (lf 7047028777))) (node (node (lf 7379454317793297612932) (lf 954870336271843392) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1342130965958639626) (lf 8265096213702441074752) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 12396576851988690042896) (lf 1153029266142167052) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389566549) (lf 140753327554668) (lf 8389566549) (lf 8389566549))) (node (node (lf 44531361882121) (lf 9297933711458680799248) (lf 44531361882121) (lf 44531361882121)) (node (lf 97318390276241) (lf 140751649538068) (lf 97318390276241) (lf 97318390276241)) (node (lf 6510288921) (lf 1153051256911921172) (lf 6510288921) (lf 6510288921)) (lf 141304291655872)) (node (node (lf 1261056275853262868) (lf 138548666662936) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 141300197744825) (lf 127557510299752) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457348688) (lf 1153012775078117412) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3506497))) (node (node (node (lf 4630814725) (lf 1008913528579162128) (lf 4630814725) (lf 4630814725)) (node (lf 1026915284114751620) (lf 94569274638376) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344237589254090412032012) (lf 1062937482385784844) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 7231925414389403238448) (lf 15906726059) (lf 15906726059))) (node (node (lf 42333143965709) (lf 13691805772) (lf 42333143965709) (lf 42333143965709)) (node (lf 11068532859376786243596) (lf 9371954905720602493000) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1008921229187940496) (lf 828755799454334990) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 25233784920)) (node (node (lf 114908697043081) (lf 9298086833846011674640) (lf 114908697043081) (lf 114908697043081)) (node (lf 105565532782744) (lf 127557510103144) (lf 105565532782744) (lf 105565532782744)) (node (lf 1007699) (lf 792724804620124198) (lf 1007699) (lf 1007699)) (lf 3244303)) (node (node (lf 119309428072601) (lf 1134999473395925020) (lf 119309428072601) (lf 119309428072601)) (node (lf 1613893) (lf 6493884492663606050824) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 1153018272636338212) (lf 1990885) (lf 1990885)) (lf 3375445))) (node (node (node (lf 10134560903) (lf 109964249595932) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 7822320301741961707564) (lf 57727112224777) (lf 57727112224777)) (node (lf 8117504253868195217548) (lf 8707610877302113878028) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307497500845) (lf 8707908134668730171440) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 774698310208405636) (lf 1144052854756982908) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15906218125) (lf 9371954912317672259668) (lf 15906218125) (lf 15906218125)) (node (lf 9003002018649834406084) (lf 6272631656766815633428) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1711436586065690716)) (node (node (lf 10134659219) (lf 7084261376612771282968) (lf 10134659219) (lf 10134659219)) (node (lf 1581229) (lf 122607895871524) (lf 1581229) (lf 1581229)) (node (lf 1663131) (lf 101166882226224) (lf 1663131) (lf 1663131)) (lf 3522845)) (node (node (lf 1279072873654468628) (lf 1008918473160097820) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8412670172895966150788) (lf 140748226887688) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 9003074047650059616292) (lf 7047258181) (lf 7047258181)) (lf 3514795))) (node (node (node (lf 79791760605869320014209028) (lf 13087522846) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128104447385737) (lf 7600959383852160712768) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125297862) (lf 8707655913298387664908) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718415) (lf 1153051258925187122) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671497359) (lf 918813493921284112) (lf 10671497359) (lf 10671497359)) (node (lf 1071961176731369638) (lf 950352989259120652) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1728711) (lf 9002803822876323872788) (lf 1728711) (lf 1728711)) (lf 1720444884026638398)) (node (node (lf 954846693886673028) (lf 9298023787849274884120) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 140200686117023) (lf 1098994318964588586) (lf 140200686117023) (lf 140200686117023)) (node (lf 16980386013) (lf 134152767930484) (lf 16980386013) (lf 16980386013)) (lf 3244331)) (node (node (lf 8191210140627843072142) (lf 7084306415907579953182) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259970569) (lf 8707655911099364409352) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 1062950678270148646) (lf 16443547813) (lf 16443547813)) (lf 3252619))))) (node (node (node (node (node (lf 90117) (lf 3473785) (lf 90117) (lf 90117)) (node (lf 106113677910161) (lf 7527046288075924013086) (lf 106113677910161) (lf 106113677910161)) (node (lf 128107132035271) (lf 1044936277747367944) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927719) (lf 1153055656166457382) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187370119) (lf 864785697394393132) (lf 110511187370119) (lf 110511187370119)) (node (lf 6789194545579406164104) (lf 9371846814931498893376) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1712209) (lf 8707664920497642422284) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 1062957276547874884) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706439) (lf 6198817656675055681552) (lf 13892706439) (lf 13892706439)) (node (lf 35737416605737) (lf 140752454778892) (lf 35737416605737) (lf 35737416605737)) (node (lf 1826967) (lf 882806691967041556) (lf 1826967) (lf 1826967)) (lf 9445881521099197104318)) (node (node (lf 204823) (lf 7822338305145354944536) (lf 204823) (lf 204823)) (node (lf 1581121) (lf 950367285326413872) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 1098992669026058320) (lf 794719) (lf 794719)) (lf 3211569))) (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 112160789856286) (lf 1400995) (lf 1400995)) (node (lf 15772262603) (lf 8707529812508821061644) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542568) (lf 140749837778986) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10403029131) (lf 1135012670153392192) (lf 10403029131) (lf 10403029131)) (node (lf 1417261) (lf 9298167925027583557696) (lf 1417261) (lf 1417261)) (node (lf 114912858284177) (lf 1153051256375050252) (lf 114912858284177) (lf 114912858284177)) (node (lf 138554908754132) (lf 1153035866970128452) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 79724190736521) (lf 8265006115321614434320) (lf 79724190736521) (lf 79724190736521)) (node (lf 133052920774802) (lf 116009886548010) (lf 133052920774802) (lf 133052920774802)) (node (lf 14564368585) (lf 801730904363253796) (lf 14564368585) (lf 14564368585)) (lf 3350935)) (node (node (lf 84122774184073) (lf 900806791724777500) (lf 84122774184073) (lf 84122774184073)) (node (lf 17248559281) (lf 17181696184) (lf 17248559281) (lf 17248559281)) (node (lf 141302345375905) (lf 7231889378995314442276) (lf 141302345375905) (lf 141302345375905)) (lf 3227973))) (node (node (node (lf 10000375941) (lf 878294296514854936) (lf 10000375941) (lf 10000375941)) (node (lf 15503515783) (lf 112161460944936) (lf 15503515783) (lf 15503515783)) (node (lf 112713566560397) (lf 6493992581253686394892) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 855785096081817648) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017446539126980612) (lf 14228676692) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 123158993305676) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728659) (lf 1153051256509267982) (lf 1728659) (lf 1728659)) (lf 8523833451)) (node (node (lf 114909770817673) (lf 139647641436176) (lf 114909770817673) (lf 114909770817673)) (node (lf 105565532782744) (lf 134155385176180) (lf 105565532782744) (lf 105565532782744)) (node (lf 104576584825608356753915930) (lf 792727003643379754) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522833)) (node (node (lf 7969822190145161576584) (lf 927847081589604380) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 97926681115943859833552900) (lf 6493920521460625080328) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 936849888569327652) (lf 1892547) (lf 1892547)) (lf 3359063))) (node (node (node (lf 13356032135) (lf 123158389325852) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402149) (lf 9371864818334892130348) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695823) (lf 7010528436916257636364) (lf 1695823) (lf 1695823)) (node (lf 1135037413930401964) (lf 1153055656837546032) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 918828891648401540) (lf 7084234350616960499728) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879637135) (lf 139653010145376) (lf 11879637135) (lf 11879637135)) (node (lf 729171) (lf 6494001592850987663380) (lf 729171) (lf 729171)) (lf 141304224719085)) (node (node (lf 1220629) (lf 7822176175558769311768) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 1099000915631702052) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 140749300826160) (lf 6510321741) (lf 6510321741)) (lf 3490079)) (node (node (lf 10551960965571011592206) (lf 13825064988) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503794375) (lf 1153011673687425032) (lf 15503794375) (lf 15503794375)) (node (lf 7852564549) (lf 8707628905994274553894) (lf 7852564549) (lf 7852564549)) (lf 3211625)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 123705863905425) (lf 9297933719155262193694) (lf 123705863905425) (lf 123705863905425)) (node (lf 128107668906181) (lf 1153025967338799112) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 7231916403891613597738) (lf 15638257831) (lf 15638257831))) (node (node (lf 92919001391241) (lf 1008913530458210348) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560118009301034123400) (lf 112163071557696) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 53331750412361) (lf 1044936278015803404) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007157) (lf 1062963873617641552) (lf 2007157) (lf 2007157))) (node (node (lf 9346855575561) (lf 86871082516496) (lf 9346855575561) (lf 9346855575561)) (node (lf 1369121227708629008) (lf 1004392886789505044) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 9076798002143725928598) (lf 1153025968144105492) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 141304359002305)) (node (node (lf 10268893319) (lf 9371873814539030609944) (lf 10268893319) (lf 10268893319)) (node (lf 175926223028272) (lf 116010826219570) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843423) (lf 1099008062188847212) (lf 1843423) (lf 1843423)) (lf 3506487))) (node (node (node (lf 1409359877) (lf 107212047613968) (lf 1409359877) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 9298113863140357341214) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8634004080183119200394) (lf 765699906978791436) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108407095464) (lf 1153035865225297962) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 11476787339) (lf 927851487487967304) (lf 11476787339) (lf 11476787339)) (node (lf 24741897609229) (lf 9372081002112122585152) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556881) (lf 765699907113009166) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114783987) (lf 1153051260938453072) (lf 17114783987) (lf 17114783987))) (node (node (lf 88520417992841) (lf 7822320286348798918672) (lf 88520417992841) (lf 88520417992841)) (node (lf 7852040213) (lf 97867272970290) (lf 7852040213) (lf 7852040213)) (node (lf 14564270233) (lf 936838893184614436) (lf 14564270233) (lf 14564270233)) (lf 3293449)) (node (node (lf 88520954912905) (lf 10603446300) (lf 88520954912905) (lf 88520954912905)) (node (lf 141300197630113) (lf 140751649931332) (lf 141300197630113) (lf 141300197630113)) (node (lf 9445746397716005126304) (lf 6567833613938326896676) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3391821))) (node (node (node (lf 13221666949) (lf 1008913529116033048) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 138549740404776) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306960662733) (lf 7674584201973245181964) (lf 130306960662733) (lf 130306960662733)) (node (lf 13429720636300764741676) (lf 1098979475960266800) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 95117487743115) (lf 1135030262339436640) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390243469) (lf 116562057658446) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762089264516544363790356) (lf 792721505279934484) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114816747)) (node (node (lf 7674566190327676371080) (lf 918817891967795224) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 2056383) (lf 950352990869733412) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 936842191719497770) (lf 2056413) (lf 2056413)) (lf 3490073)) (node (node (lf 10671579283) (lf 1135012667535654940) (lf 10671579283) (lf 10671579283)) (node (lf 117111478853765) (lf 747685508200841224) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 1098979475154960420) (lf 1925283) (lf 1925283)) (lf 3539287))) (node (node (node (lf 40133852274697) (lf 1597468) (lf 40133852274697) (lf 40133852274697)) (node (lf 128105521160359) (lf 9371900847131911159852) (lf 128105521160359) (lf 128105521160359)) (node (lf 100949364644900102929465358) (lf 9002776796880513089548) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1648386740300103782) (lf 1098979476094484530) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 9961593089371192508422) (lf 83572547584016) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11476983951) (lf 950352988990685192) (lf 11476983951) (lf 11476983951)) (node (lf 581655) (lf 8707628896098669903892) (lf 581655) (lf 581655)) (lf 16980549869)) (node (node (lf 5704458261) (lf 94568200896536) (lf 5704458261) (lf 5704458261)) (node (lf 8523341855) (lf 950356289807319082) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 1098976176351641650) (lf 8389369941) (lf 8389369941)) (lf 3326245)) (node (node (lf 88521357615247) (lf 1144030862041055260) (lf 88521357615247) (lf 88521357615247)) (node (lf 8486430125394151096454) (lf 1153012773199069192) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443580645) (lf 8707655927592038826022) (lf 16443580645) (lf 16443580645)) (lf 3244397)))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 1138823) (lf 1138823)) (node (lf 1008911880453079192) (lf 7822284265248361283614) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7969930299079227113608) (lf 720654015100207116) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503777959) (lf 1153018273038991402) (lf 15503777959) (lf 15503777959))) (node (node (lf 6198790635083801870468) (lf 918839888039215168) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1342130966025822242) (lf 8265069192104676802624) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 44535388905489) (lf 140749837533196) (lf 44535388905489) (lf 44535388905489)) (node (lf 1024117) (lf 140753059119208) (lf 1024117) (lf 1024117))) (node (node (lf 44531361898505) (lf 8264898028930557345808) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953460905) (lf 950367283447365652) (lf 12953460905) (lf 12953460905)) (node (lf 5973385241) (lf 8707908119275567382548) (lf 5973385241) (lf 5973385241)) (lf 141304291885248)) (node (node (lf 1253401) (lf 123155503644696) (lf 1253401) (lf 1253401)) (node (lf 12953575585) (lf 140751649783858) (lf 12953575585) (lf 12953575585)) (node (lf 1843297) (lf 6494001601647080685604) (lf 1843297) (lf 1843297)) (lf 3408193))) (node (node (node (lf 4630618117) (lf 878307490117713936) (lf 4630618117) (lf 4630618117)) (node (lf 1026915284316102818) (lf 138549069316126) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 59928820162573) (lf 855771899526365196) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 1153051258388316202) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 1144024269602144328) (lf 1155085) (lf 1155085)) (node (lf 59926672416805) (lf 8265096218100487585864) (lf 59926672416805) (lf 59926672416805)) (node (lf 941365585509941392) (lf 140748226936846) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 25233883240) (lf 1153055660595642472) (lf 25233883240) (lf 25233883240))) (node (node (lf 114909770817679) (lf 112159850332176) (lf 114909770817679) (lf 114909770817679)) (node (lf 170428463464470) (lf 14161477792) (lf 170428463464470) (lf 170428463464470)) (node (lf 1007709) (lf 1098968479770247204) (lf 1007709) (lf 1007709)) (lf 3244301)) (node (node (lf 119309428007061) (lf 918826688060915740) (lf 119309428007061) (lf 119309428007061)) (node (lf 1614019) (lf 140753864745076) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 8560081973902582349860) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440975))) (node (node (node (lf 2617319431) (lf 89620801110044) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241161) (lf 8265006130714777223212) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886822541) (lf 6272640659568023879692) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 9002893910262034235440) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112709673787525) (lf 16912449571) (lf 112709673787525) (lf 112709673787525)) (node (lf 11611185293) (lf 139651802185806) (lf 11611185293) (lf 11611185293)) (node (lf 134704738771093) (lf 1062937482922655764) (lf 134704738771093) (lf 134704738771093)) (lf 2072701)) (node (node (lf 7674638256168252833928) (lf 1134990677302804504) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1400987) (lf 950357388916310052) (lf 1400987) (lf 1400987)) (node (lf 2056403) (lf 1098971778305130538) (lf 2056403) (lf 2056403)) (lf 3440925)) (node (node (lf 1269899) (lf 1135017065582231580) (lf 1269899) (lf 1269899)) (node (lf 7822338331541218279556) (lf 936836692550746120) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 1153029267752779812) (lf 1876069) (lf 1876069)) (lf 3408225))) (node (node (node (lf 79791760605864921497911300) (lf 139651063988252) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104984289445) (lf 139649520484396) (lf 128104984289445) (lf 128104984289445)) (node (lf 131405666967751) (lf 7010555458514021908492) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773452495) (lf 1153035865762168882) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 87420906365063) (lf 756683904920027152) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040386703) (lf 950340894631034892) (lf 16040386703) (lf 16040386703)) (node (lf 1777863) (lf 7231916391796985692180) (lf 1777863) (lf 1777863)) (lf 2089087)) (node (node (lf 83572884127876) (lf 7822284261949826400280) (lf 83572884127876) (lf 83572884127876)) (node (lf 17114341567) (lf 950373881993625642) (lf 17114341567) (lf 17114341567)) (node (lf 8389369885) (lf 114361558630480) (lf 8389369885) (lf 8389369885)) (lf 3326247)) (node (node (lf 8191075032088930599054) (lf 16912449564) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729259986953) (lf 6567833598545164107784) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 8707664934791293583398) (lf 15906676933) (lf 15906676933)) (lf 3244399)))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 9371810767442782191646) (lf 319523) (lf 319523)) (node (lf 8560262142083443753096) (lf 6272559594774731063308) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282128667113555558440) (lf 882806693443436586) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1006739467) (lf 1008911880586788928) (lf 1006739467) (lf 1006739467)) (node (lf 1417387) (lf 116561118134336) (lf 1417387) (lf 1417387)) (node (lf 114912858317001) (lf 1153035863212032012) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104664576213) (lf 140753461772398) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 44533509398541) (lf 9371720687753653223440) (lf 44533509398541) (lf 44533509398541)) (node (lf 106114751733905) (lf 140752454844436) (lf 106114751733905) (lf 106114751733905)) (node (lf 729161) (lf 1153055654958497812) (lf 729161) (lf 729161)) (lf 141304157438144)) (node (node (lf 10330573011789929414664) (lf 139648178307096) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953526449) (lf 129756533555308) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457315920) (lf 6494019616045590200356) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522881))) (node (node (node (lf 9463472261) (lf 13087408144) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 8265006128515753967656) (lf 1368103) (lf 1368103)) (node (lf 100344827939107644646129676) (lf 1098966279404814348) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16846282987) (lf 8560090987698906873904) (lf 16846282987) (lf 16846282987))) (node (node (lf 42334217707533) (lf 1144026468625399884) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390292645) (lf 138551887888456) (lf 97318390292645) (lf 97318390292645)) (node (lf 696403) (lf 1153014972625010702) (lf 696403) (lf 696403)) (lf 2056315)) (node (node (lf 97317584773261) (lf 116557896908816) (lf 97317584773261) (lf 97317584773261)) (node (lf 12886417576) (lf 129753110380627) (lf 12886417576) (lf 12886417576)) (node (lf 679963) (lf 801732003874881574) (lf 679963) (lf 679963)) (lf 3293455)) (node (node (lf 6789122479188201341064) (lf 954857684640038940) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 46734412161093) (lf 828739306377019400) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 828760198977306660) (lf 1876163) (lf 1876163)) (lf 3391829))) (node (node (node (lf 11208302727) (lf 112163272884252) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128457) (lf 109962706092076) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707800064226900869260) (lf 1153012773467504652) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127393965) (lf 9003056039848619868208) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918813498284261508) (lf 1144052856904466556) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707655931444491223180) (lf 138552693194836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117540287063797563540) (lf 6493992585651732906004) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1711436585663037532)) (node (node (lf 10403094675) (lf 7526983234382605828120) (lf 10403094675) (lf 10403094675)) (node (lf 2072769) (lf 950367284521107492) (lf 2072769) (lf 2072769)) (node (lf 2056347) (lf 882802294725836848) (lf 2056347) (lf 2056347)) (lf 3359007)) (node (node (lf 1279072873654468620) (lf 13690830876) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1630279) (lf 6125057697579801018376) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 1153051257985663012) (lf 7047258149) (lf 7047258149)) (lf 3539297))) (node (node (node (lf 84122371432583) (lf 900827139132686376) (lf 84122371432583) (lf 84122371432583)) (node (lf 101716705222793) (lf 7822320312737077985344) (lf 101716705222793) (lf 101716705222793)) (node (lf 8191291231262545068174) (lf 9002803818478277361676) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144045712696983758) (lf 1153055656971763762) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 13892722831) (lf 1008885487810871312) (lf 13892722831) (lf 13892722831)) (node (lf 1071953479747289230) (lf 950357387305697292) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 2023635) (lf 1153018271562596372) (lf 2023635) (lf 2023635)) (lf 141304358953151)) (node (node (lf 116558232961156) (lf 9371810764144247308312) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564831) (lf 140751649718314) (lf 1564831) (lf 1564831)) (node (lf 14832804045) (lf 17181376672) (lf 14832804045) (lf 14832804045)) (lf 3309867)) (node (node (lf 8191210140077751713934) (lf 8264898036627138740254) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729796874249) (lf 9002803816279254106120) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 1098979475289178150) (lf 15369543845) (lf 15369543845)) (lf 3375481))))) (node (node (node (node (node (lf 90119) (lf 3506553) (lf 90119) (lf 90119)) (node (lf 123705863954577) (lf 7822194193255813709854) (lf 123705863954577) (lf 123705863954577)) (node (lf 128106595147913) (lf 1062950676256882696) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 6567833617236861780010) (lf 16040927463) (lf 16040927463))) (node (node (lf 110512261111943) (lf 878307491996762156) (lf 110512261111943) (lf 110512261111943)) (node (lf 8560118009301034123428) (lf 7600977398250670227520) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535523156041) (lf 1153019370537369612) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880243) (lf 1098986073566904388) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892837519) (lf 6346391609265000529936) (lf 13892837519) (lf 13892837519)) (node (lf 26941055115281) (lf 116009215361044) (lf 26941055115281) (lf 26941055115281)) (node (lf 2023623) (lf 1062950677062189076) (lf 2023623) (lf 2023623)) (lf 9445881518900173848766)) (node (node (lf 253975) (lf 112160387203096) (lf 253975) (lf 253975)) (node (lf 175926223028272) (lf 1098994319367241776) (lf 175926223028272) (lf 175926223028272)) (node (lf 778319) (lf 140751448309840) (lf 778319) (lf 778319)) (lf 3424565))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 9298077834343338311710) (lf 1466531) (lf 1466531)) (node (lf 13758980235) (lf 1153002877862707212) (lf 13758980235) (lf 13758980235)) (node (lf 1049465172316979368) (lf 1153025969620500522) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11476770955) (lf 1135014321366990912) (lf 11476770955) (lf 11476770955)) (node (lf 26941055131685) (lf 9371954901322555981888) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085573265) (lf 1153055654421626892) (lf 123709085573265) (lf 123709085573265)) (node (lf 134706416615636) (lf 9003074065242245660740) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 88520417992845) (lf 105562780467216) (lf 88520417992845) (lf 88520417992845)) (node (lf 3422855189) (lf 122606956314666) (lf 3422855189) (lf 3422855189)) (node (lf 14564368537) (lf 101166076919844) (lf 14564368537) (lf 14564368537)) (lf 3547567)) (node (node (lf 101715094462613) (lf 918821190502694940) (lf 101715094462613) (lf 101715094462613)) (node (lf 17248559265) (lf 140752455188542) (lf 17248559265) (lf 17248559265)) (node (lf 9445746397716005191888) (lf 8707628904894762926116) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3293509))) (node (node (node (lf 11074117765) (lf 864780748853870616) (lf 11074117765) (lf 11074117765)) (node (lf 1035920284480454790) (lf 116559507521576) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886871693) (lf 6567779557548658819084) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792233005) (lf 936849889374634032) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81000834017453136398098442) (lf 1135023667417153620) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11611234445) (lf 9298167931624653324364) (lf 11611234445) (lf 11611234445)) (node (lf 1744981) (lf 1153055654555844622) (lf 1744981) (lf 1744981)) (lf 17114833147)) (node (node (lf 114910844559497) (lf 9372080975723843518480) (lf 114910844559497) (lf 114910844559497)) (node (lf 1564851) (lf 17181179987) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 801734202898137130) (lf 1827037) (lf 1827037)) (lf 3375385)) (node (node (lf 7969822190145161560200) (lf 954868679756480540) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 117111747322053) (lf 8707529810309797806088) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 1044936279626416164) (lf 1892515) (lf 1892515)) (lf 3408215))) (node (node (node (lf 7305658333200028598407) (lf 286748) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716705222823) (lf 113261241024556) (lf 101716705222823) (lf 101716705222823)) (node (lf 61028331806735) (lf 7231889365801174908940) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298226494919463764140) (lf 882806693980307506) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171471) (lf 7526956208386795044880) (lf 1171471) (lf 1171471)) (node (lf 16040468647) (lf 9372081019704308629600) (lf 16040468647) (lf 16040468647)) (node (lf 778329) (lf 8707610881700160389140) (lf 778329) (lf 778329)) (lf 17249050869)) (node (node (lf 5704425491) (lf 92369177608216) (lf 5704425491) (lf 5704425491)) (node (lf 4362592287) (lf 140751649669156) (lf 4362592287) (lf 4362592287)) (node (lf 8389402717) (lf 101167016443954) (lf 8389402717) (lf 8389402717)) (lf 3522847)) (node (node (lf 10551960982613777399830) (lf 1008922871206674460) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13490512007) (lf 6494001586253917896712) (lf 13490512007) (lf 13490512007)) (node (lf 7852564517) (lf 6567833615037838524454) (lf 7852564517) (lf 7852564517)) (lf 3309929)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 123708011454617) (lf 9371720695450234617886) (lf 123708011454617) (lf 123708011454617)) (node (lf 128106595131529) (lf 9003074032256896827400) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 8560081977201117233194) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187435657) (lf 1135014320024813612) (lf 110511187435657) (lf 110511187435657)) (node (lf 8560118009301034107016) (lf 9298077853035035983936) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 44535523123217) (lf 1062950676525318156) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852679253) (lf 1098992670636671056) (lf 7852679253) (lf 7852679253))) (node (node (lf 26939175854093) (lf 9297870661063897497616) (lf 26939175854093) (lf 26939175854093)) (node (lf 1369129474381414416) (lf 950352989795991572) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1777753) (lf 8707745989688981749780) (lf 1777753) (lf 1777753)) (lf 141304358772929)) (node (node (lf 10671546515) (lf 8265096191712208519192) (lf 10671546515) (lf 10671546515)) (node (lf 21475369008) (lf 122607895986226) (lf 21475369008) (lf 21475369008)) (node (lf 1827023) (lf 140753327358060) (lf 1827023) (lf 1827023)) (lf 3211583))) (node (node (node (lf 2483101701) (lf 878294295977984016) (lf 2483101701) (lf 2483101701)) (node (lf 125905692598437) (lf 123155906297886) (lf 125905692598437) (lf 125905692598437)) (node (lf 1679437) (lf 792721504743063564) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 8707908131370195288106) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624270987) (lf 954873085252239432) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964965) (lf 7822338331533634011208) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085524113) (lf 792721504877281294) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114783975) (lf 1153055658985029712) (lf 17114783975) (lf 17114783975))) (node (node (lf 97316511015049) (lf 109960827043856) (lf 97316511015049) (lf 97316511015049)) (node (lf 169332575715348) (lf 116010423418930) (lf 169332575715348) (lf 169332575715348)) (node (lf 778333) (lf 1044925284241702948) (lf 778333) (lf 778333)) (lf 3326217)) (node (node (lf 101715631349909) (lf 1134993975837704220) (lf 101715631349909) (lf 101715631349909)) (node (lf 9445602264933327044768) (lf 1099008065611399276) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9445746397715736690848) (lf 828759099465662500) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3457357))) (node (node (node (lf 13221798021) (lf 13087473688) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241189) (lf 139649252048936) (lf 57727112241189) (lf 57727112241189)) (node (lf 121510062301325) (lf 8707601870102859120652) (lf 121510062301325) (lf 121510062301325)) (node (lf 110016824868412175078228012) (lf 140749837828144) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 112709673787531) (lf 1135030264486920288) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304007577765) (lf 123159127523406) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974726248130400632852) (lf 801728704534691860) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2089211)) (node (node (lf 7674638247921714299016) (lf 954846689523630104) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1466539) (lf 1004396186398179364) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 1044928582776586282) (lf 1810587) (lf 1810587)) (lf 3522841)) (node (node (lf 10671579275) (lf 1144019866924613660) (lf 10671579275) (lf 10671579275)) (node (lf 125908377247941) (lf 765699906710355976) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 140749837729828) (lf 1990851) (lf 1990851)) (lf 3490139))) (node (node (node (lf 40134926016521) (lf 138549404860444) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447402121) (lf 123156845821996) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644900102929432590) (lf 1153014972490792972) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648378493627318350) (lf 140749837844530) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 87420906365067) (lf 9297843639466133225488) (lf 87420906365067) (lf 87420906365067)) (node (lf 16040419495) (lf 116010825875464) (lf 16040419495) (lf 16040419495)) (node (lf 12617996333166321254422) (lf 1153014973027663892) (lf 12617996333166321254422) (lf 12617996333166321254422)) (lf 16980549853)) (node (node (lf 5704491029) (lf 9371720692151699734552) (lf 5704491029) (lf 5704491029)) (node (lf 1432213955031851038) (lf 950357389318963242) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 6241820701) (lf 140749435043890) (lf 6241820701) (lf 6241820701)) (lf 3162407)) (node (node (lf 105014166282395) (lf 15033171996) (lf 105014166282395) (lf 105014166282395)) (node (lf 1646665) (lf 6494019600652427411464) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 9002803832771928522790) (lf 15638241477) (lf 15638241477)) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 1204359) (lf 1204359)) (node (lf 1008911880453079184) (lf 8265006123018195828766) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8560226109437932765320) (lf 828740406157099020) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 828760199379959850) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379382255801213173892) (lf 918841539252813888) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736873683535806474) (lf 113262583201856) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53331750395921) (lf 1153025967607234572) (lf 53331750395921) (lf 53331750395921)) (node (lf 958565) (lf 1071986466035187820) (lf 958565) (lf 958565))) (node (node (lf 44533509398543) (lf 7084324422609508073488) (lf 44533509398543) (lf 44533509398543)) (node (lf 11879653521) (lf 1062965520469164052) (lf 11879653521) (lf 11879653521)) (node (lf 6510288969) (lf 9003056024455457079316) (lf 6510288969) (lf 6510288969)) (lf 1157564759124213952)) (node (node (lf 1261021641035644936) (lf 9298167903037351002136) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 17248559295) (lf 140752455090226) (lf 17248559295) (lf 17248559295)) (node (lf 12986944728738600517712) (lf 828753601907441700) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440961))) (node (node (node (lf 2483200005) (lf 900827137522073616) (lf 2483200005) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 139648580960286) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928551661581) (lf 882793497290637324) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 1153055656434892842) (lf 16846266603) (lf 16846266603))) (node (node (lf 42332338626571) (lf 927853686511222860) (lf 42332338626571) (lf 42332338626571)) (node (lf 59926672416781) (lf 116561655005256) (lf 59926672416781) (lf 59926672416781)) (node (lf 1008921229322190992) (lf 828752500919402510) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 25233883224) (lf 1153052362329145452) (lf 25233883224) (lf 25233883224))) (node (node (lf 88520417976457) (lf 9298077826646756917264) (lf 88520417976457) (lf 88520417976457)) (node (lf 170428463366166) (lf 14966784160) (lf 170428463366166) (lf 170428463366166)) (node (lf 761883) (lf 140748495519780) (lf 761883) (lf 761883)) (lf 3293453)) (node (node (lf 101715631349897) (lf 1008898681950502940) (lf 101715631349897) (lf 101715631349897)) (node (lf 1630403) (lf 720652915320127496) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 8707655926492527198244) (lf 1892581) (lf 1892581)) (lf 3457359))) (node (node (node (lf 2617368583) (lf 105564055535644) (lf 2617368583) (lf 2617368583)) (node (lf 26940786647049) (lf 105564659515436) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306960629901) (lf 6494001588452941152268) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590605) (lf 1153029268558086192) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112711552868493) (lf 16912449603) (lf 112711552868493) (lf 112711552868493)) (node (lf 15906218149) (lf 123159530176596) (lf 15906218149) (lf 15906218149)) (node (lf 134705007206549) (lf 1098966279941685268) (lf 134705007206549) (lf 134705007206549)) (lf 1711436586065756268)) (node (node (lf 1204243) (lf 1143997876691763224) (lf 1204243) (lf 1204243)) (node (lf 2056363) (lf 1004400584444756004) (lf 2056363) (lf 2056363)) (node (lf 1728667) (lf 140748898172970) (lf 1728667) (lf 1728667)) (lf 3473693)) (node (node (lf 1279038238836817932) (lf 1144024264971190300) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412634141899923931268) (lf 1044923083607834632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 1153035864822644772) (lf 7315726437) (lf 7315726437)) (lf 3440993))) (node (node (node (lf 79791760605869319544422404) (lf 864780749256523806) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101716168319113) (lf 9372080991117006307372) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405666967695) (lf 7231916387398939181068) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718439) (lf 8707908135768241799218) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956871) (lf 774698303697944592) (lf 9731956871) (lf 9731956871)) (node (lf 16040583311) (lf 116009215295500) (lf 16040583311) (lf 16040583311)) (node (lf 2023641) (lf 8560081965106489327636) (lf 2023641) (lf 2023641)) (lf 1720444884832075870)) (node (node (lf 954846693886673028) (lf 8265006119719660945432) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953575583) (lf 1044951123436044330) (lf 12953575583) (lf 12953575583)) (node (lf 15101305045) (lf 127555698163816) (lf 15101305045) (lf 15101305045)) (lf 3162411)) (node (node (lf 8191210140627843104918) (lf 17046683676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729796874309) (lf 828759097586614280) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 936849888703545382) (lf 15906676901) (lf 15906676901)) (lf 3342703)))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 352291) (lf 8265042151815214858270) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 6493920523659648335884) (lf 1663051) (lf 1663051)) (node (lf 128108608430249) (lf 1044936280029069354) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 2885787659) (lf 1008913531800387648) (lf 2885787659) (lf 2885787659)) (node (lf 11611234443) (lf 9298113881832055013440) (lf 11611234443) (lf 11611234443)) (node (lf 123709085573325) (lf 8707908114877520871436) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104664461525) (lf 140753864425588) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 44533509398537) (lf 7379562399781945344016) (lf 44533509398537) (lf 44533509398537)) (node (lf 864788446778294416) (lf 116009483894820) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5973286937) (lf 747687708834709540) (lf 5973286937) (lf 5973286937)) (lf 3162371)) (node (node (lf 1261056275853262856) (lf 9372080980121890029592) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12953526433) (lf 129757338861676) (lf 12953526433) (lf 12953526433)) (node (lf 141302345474209) (lf 6567806592340562624548) (lf 141302345474209) (lf 141302345474209)) (lf 3547567))) (node (node (node (lf 10000343173) (lf 1135014318145765392) (lf 10000343173) (lf 10000343173)) (node (lf 10847144904496058220550) (lf 105564391079976) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724082885) (lf 140748226920460) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 8707664940288851722288) (lf 16040943819) (lf 16040943819))) (node (node (lf 42334217805837) (lf 13826023502) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686315) (lf 139651399532616) (lf 11879686315) (lf 11879686315)) (node (lf 1745107) (lf 1153019370671587342) (lf 1745107) (lf 1745107)) (lf 8523849851)) (node (node (lf 114909770817677) (lf 123154966773776) (lf 114909770817677) (lf 114909770817677)) (node (lf 12886417560) (lf 129756533358700) (lf 12886417560) (lf 12886417560)) (node (lf 1007691) (lf 101166211137574) (lf 1007691) (lf 1007691)) (lf 3326223)) (node (node (lf 7969714099905612644488) (lf 11543085084) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 97926681115943860034904130) (lf 8707493781512778776584) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876131) (lf 8707664933691781955620) (lf 1876131) (lf 1876131)) (lf 3424597))) (node (node (node (lf 13355786375) (lf 116559171977244) (lf 13355786375) (lf 13355786375)) (node (lf 97318121824421) (lf 7822338316140471222316) (lf 97318121824421) (lf 97318121824421)) (node (lf 8707854109071898132620) (lf 6494019602851450667020) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413930598604) (lf 1153049059767681072) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7527046280383705464964) (lf 684626310076760080) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879669927) (lf 139652204838996) (lf 11879669927) (lf 11879669927)) (node (lf 9003002018649834406036) (lf 828752501322055700) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17249050875)) (node (node (lf 12013707411) (lf 8264852997332330070040) (lf 12013707411) (lf 12013707411)) (node (lf 2072749) (lf 1062965521542905892) (lf 2072749) (lf 2072749)) (node (lf 9224371956932425629850) (lf 1044931881311469616) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408159)) (node (node (lf 10478164980977407000588) (lf 1135019264605519900) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5302198343) (lf 6493992579054663139336) (lf 5302198343) (lf 5302198343)) (node (lf 7852630117) (lf 1153055656032239652) (lf 7852630117) (lf 7852630117)) (lf 3162467))) (node (node (node (lf 92918464454791) (lf 1008898686447255592) (lf 92918464454791) (lf 92918464454791)) (node (lf 128105521225897) (lf 8265042170506912530496) (lf 128105521225897) (lf 128105521225897)) (node (lf 8781650092566125297806) (lf 1153018271025725452) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1990771) (lf 936853188446388286) (lf 1990771) (lf 1990771))) (node (node (lf 10671480971) (lf 9663905808) (lf 10671480971) (lf 10671480971)) (node (lf 1071961176731369614) (lf 116010825908236) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1728663) (lf 828760197903564820) (lf 1728663) (lf 1728663)) (lf 141304358887615)) (node (node (lf 116558434312324) (lf 7527172385566955733016) (lf 116558434312324) (lf 116558434312324)) (node (lf 2089151) (lf 140752455024682) (lf 2089151) (lf 2089151)) (node (lf 16980353237) (lf 1062957274937262148) (lf 16980353237) (lf 16980353237)) (lf 3326251)) (node (node (lf 88521357598865) (lf 92369580261406) (lf 88521357598865) (lf 88521357598865)) (node (lf 99135754527523827993837576) (lf 1153018270757289992) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9003074085041038983332) (lf 140749837746214) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408249))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454623) (lf 8264916051025648255006) (lf 123708011454623) (lf 123708011454623)) (node (lf 128107132035269) (lf 1098979473275912200) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 828759099868315690) (lf 16577798375) (lf 16577798375))) (node (node (lf 84122371432581) (lf 918841537910636588) (lf 84122371432581) (lf 84122371432581)) (node (lf 8560081976655523119240) (lf 7822338327135587500096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 53331750412365) (lf 882806691430170636) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846315699) (lf 140750643200068) (lf 16846315699) (lf 16846315699))) (node (node (lf 7600770206283894702214) (lf 7084261372214724771856) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737416605713) (lf 122606285127700) (lf 35737416605713) (lf 35737416605713)) (node (lf 1630359) (lf 1098979474081218580) (lf 1630359) (lf 1630359)) (lf 9408965512754617893054)) (node (node (lf 10268893331) (lf 9298077831044803428376) (lf 10268893331) (lf 10268893331)) (node (lf 21475369022) (lf 140751649767472) (lf 21475369022) (lf 21475369022)) (node (lf 1040479) (lf 1062977066146562152) (lf 1040479) (lf 1040479)) (lf 3359031))) (node (node (node (lf 1089541) (lf 139651063988259) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 113260301500446) (lf 1351717) (lf 1351717)) (node (lf 15772278987) (lf 738678309214519308) (lf 15772278987) (lf 15772278987)) (node (lf 1049465172316979368) (lf 8707746001783609655338) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624254603) (lf 1144021520621748288) (lf 13624254603) (lf 13624254603)) (node (lf 26941055131661) (lf 138551351017536) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556937) (lf 1153002877996924942) (lf 123709085556937) (lf 123709085556937)) (node (lf 1135041812513980628) (lf 1153051260133146692) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 97316511015053) (lf 9298023783451228373008) (lf 97316511015053) (lf 97316511015053)) (node (lf 7852154917) (lf 116010289201200) (lf 7852154917) (lf 7852154917)) (node (lf 15101272265) (lf 855774099891798052) (lf 15101272265) (lf 15101272265)) (lf 3178761)) (node (node (lf 88520954929289) (lf 954849988058529820) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115288670369) (lf 1062965523690389572) (lf 106115288670369) (lf 106115288670369)) (node (lf 8302034753247350751392) (lf 9002776810074652622884) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3342661))) (node (node (node (lf 13221601413) (lf 878307490654584856) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 123156577386536) (lf 1384489) (lf 1384489)) (node (lf 130306155323589) (lf 828752500785184780) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429788191944845590604) (lf 1044936280431722544) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 81000834017453136196747268) (lf 1144030866671910996) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 15906218155) (lf 138552156323916) (lf 15906218155) (lf 15906218155)) (node (lf 64327135043605) (lf 738678309751390228) (lf 64327135043605) (lf 64327135043605)) (lf 2072827)) (node (node (lf 114910844690577) (lf 711652306021744664) (lf 114910844690577) (lf 114910844690577)) (node (lf 1564843) (lf 17181597856) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 101166479573034) (lf 1810643) (lf 1810643)) (lf 3408153)) (node (node (lf 1269787) (lf 1008911876090232860) (lf 1269787) (lf 1269787)) (node (lf 112713432342661) (lf 1153002877594271752) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 1062950678135930916) (lf 1990891) (lf 1990891)) (lf 3424599))) (node (node (node (lf 1122313) (lf 1335324) (lf 1122313) (lf 1122313)) (node (lf 97318121824393) (lf 116559775957036) (lf 97318121824393) (lf 97318121824393)) (node (lf 100949364644900102929465414) (lf 8560054939110678544396) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135037413527748780) (lf 936849889508851762) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 43432789811215) (lf 7822104113566684741648) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819243151) (lf 139654889193596) (lf 12819243151) (lf 12819243151)) (node (lf 729159) (lf 6494019607249497178132) (lf 729159) (lf 729159)) (lf 17249050861)) (node (node (lf 1946361877) (lf 7084324427007554584600) (lf 1946361877) (lf 1946361877)) (node (lf 8523358271) (lf 140752454975524) (lf 8523358271) (lf 8523358271)) (node (lf 6510321693) (lf 1044932980823097394) (lf 6510321693) (lf 6510321693)) (lf 3178789)) (node (node (lf 10551960982613777399822) (lf 14227767324) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13893165191) (lf 828753600028393480) (lf 13893165191) (lf 13893165191)) (node (lf 6778560549) (lf 828759099599880230) (lf 6778560549) (lf 6778560549)) (lf 3342697)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 123708011454609) (lf 7379562407478526738462) (lf 123708011454609) (lf 123708011454609)) (node (lf 128107668971721) (lf 1153051256106614792) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 8707655929791062081578) (lf 16040911015) (lf 16040911015))) (node (node (lf 110512261177481) (lf 1144008874291871788) (lf 110512261177481) (lf 110512261177481)) (node (lf 1400875) (lf 9371864829330008408128) (lf 1400875) (lf 1400875)) (node (lf 53331750412305) (lf 1071957875780075532) (lf 53331750412305) (lf 53331750412305)) (node (lf 958579) (lf 140751448506448) (lf 958579) (lf 958579))) (node (node (lf 44531361898509) (lf 7084306408210998558736) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879686313) (lf 950356288330924052) (lf 11879686313) (lf 11879686313)) (node (lf 6510288981) (lf 9002893894868871446548) (lf 6510288981) (lf 6510288981)) (lf 141304224555201)) (node (node (lf 10671546503) (lf 116558433779736) (lf 10671546503) (lf 10671546503)) (node (lf 12953575609) (lf 950367285460631602) (lf 12953575609) (lf 12953575609)) (node (lf 2089183) (lf 140753864228980) (lf 2089183) (lf 2089183)) (lf 3350935))) (node (node (node (lf 4630585349) (lf 878296495001272336) (lf 4630585349) (lf 4630585349)) (node (lf 125905424130181) (lf 9298167906335885885470) (lf 125905424130181) (lf 125905424130181)) (node (lf 59928820162629) (lf 801728703997820940) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 1153049059365027882) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624500363) (lf 13423370312) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964941) (lf 112163608428616) (lf 59926403964941) (lf 59926403964941)) (node (lf 1008921229322191048) (lf 101165808336910) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 139654554599654) (lf 9003074085033454960744) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 114908697059465) (lf 9298059812248247402512) (lf 114908697059465) (lf 114908697059465)) (node (lf 169332575600660) (lf 122607493185586) (lf 169332575600660) (lf 169332575600660)) (node (lf 761939) (lf 1062939682751217700) (lf 761939) (lf 761939)) (lf 3178765)) (node (node (lf 119307817394325) (lf 1144001175226662940) (lf 119307817394325) (lf 119307817394325)) (node (lf 1597507) (lf 140753327874156) (lf 1597507) (lf 1597507)) (node (lf 843877) (lf 7010555471708161441828) (lf 843877) (lf 843877)) (lf 3359055))) (node (node (node (lf 7231862348606289805445) (lf 1135014318682636312) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786663433) (lf 7600923344060025405484) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323533) (lf 9002749775282748817420) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639757) (lf 1153025970023153712) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112711552835723) (lf 1144037461594194016) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879686285) (lf 9371954909019137376334) (lf 11879686285) (lf 11879686285)) (node (lf 102762974708232082422267924) (lf 101165808386068) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2056435)) (node (node (lf 7674638256168252850316) (lf 1008889885857382424) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1466523) (lf 950356289404665892) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 1062942981286101034) (lf 1827019) (lf 1827019)) (lf 3375389)) (node (node (lf 1302683) (lf 954873077803057180) (lf 1302683) (lf 1302683)) (node (lf 117111747289221) (lf 792721504474628104) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 1153025969217847332) (lf 1990819) (lf 1990819)) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 138551552344092) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222821) (lf 9371954890327439704108) (lf 101716705222821) (lf 101716705222821)) (node (lf 131405666967755) (lf 6567833600744187363340) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773485263) (lf 1153025970157371442) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9731956875) (lf 9371630615761105649680) (lf 9731956875) (lf 9731956875)) (node (lf 16040419471) (lf 1098994316682887176) (lf 16040419471) (lf 16040419471)) (node (lf 1777875) (lf 6567833605142233874452) (lf 1777875) (lf 1777875)) (lf 16980484317)) (node (node (lf 117108257235091) (lf 7379562404179991855128) (lf 117108257235091) (lf 117108257235091)) (node (lf 1581247) (lf 116010826154026) (lf 1581247) (lf 1581247)) (node (lf 8389369933) (lf 104465953980478) (lf 8389369933) (lf 8389369933)) (lf 3211559)) (node (node (lf 105014166282383) (lf 1135030259721961500) (lf 105014166282383) (lf 105014166282383)) (node (lf 57729259987013) (lf 828755799051681800) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 1153018272770555942) (lf 15638241445) (lf 15638241445)) (lf 3342701)))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 1335431) (lf 1335431)) (node (lf 1008911880453030032) (lf 105563719991326) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8560262138234951729288) (lf 720657313635139596) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 8707664936990316838954) (lf 1908841) (lf 1908841))) (node (node (lf 7379454313395251101828) (lf 954868685058244672) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10994736873683535806474) (lf 9298086860234290741312) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53331750363153) (lf 8707745985290935238668) (lf 53331750363153) (lf 53331750363153)) (node (lf 958549) (lf 1099008063799459948) (lf 958549) (lf 958549))) (node (node (lf 26939175837705) (lf 94567664025616) (lf 26939175837705) (lf 26939175837705)) (node (lf 12953460881) (lf 1098959680724262932) (lf 12953460881) (lf 12953460881)) (node (lf 794713) (lf 9003074038853966594068) (lf 794713) (lf 794713)) (lf 1157564759124213952)) (node (node (lf 10330573011789929414664) (lf 9371954879332323426328) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691389105) (lf 116011631575108) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457348696) (lf 8560036937906308562980) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473729))) (node (node (node (lf 4630683653) (lf 918841536031588368) (lf 4630683653) (lf 4630683653)) (node (lf 1026913085091496068) (lf 9372080983420424912926) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100344827939109294114947140) (lf 1044923083876270092) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 828760199782613040) (lf 15906726091) (lf 15906726091))) (node (node (lf 24740957921293) (lf 1008918479804039244) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403915789) (lf 123158724870216) (lf 59926403915789) (lf 59926403915789)) (node (lf 1008921229322158224) (lf 1153011674090078222) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 206715971502168) (lf 1153055660864077932) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 97316510998665) (lf 113259361976336) (lf 97316510998665) (lf 97316510998665)) (node (lf 106115288604825) (lf 116011631378500) (lf 106115288604825) (lf 106115288604825)) (node (lf 680011) (lf 765703206855852070) (lf 680011) (lf 680011)) (lf 3326221)) (node (node (lf 119307817394313) (lf 11274616860) (lf 119307817394313) (lf 119307817394313)) (node (lf 1663171) (lf 6272523563778688778248) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 9002803831672416895012) (lf 1925349) (lf 1925349)) (lf 3244369))) (node (node (node (lf 9597689991) (lf 107215269134364) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128485) (lf 7527172396562072010796) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707854109071898132676) (lf 828753600296828940) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590573) (lf 1153035865627951152) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552835717) (lf 16913031292) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 9298167936022699835476) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704470204565) (lf 140748226986004) (lf 134704470204565) (lf 134704470204565)) (lf 1711436586065756252)) (node (node (lf 3422724115) (lf 6346391613663047041048) (lf 3422724115) (lf 3422724115)) (node (lf 1126004372394033306) (lf 116010826104868) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 2056395) (lf 801737501433020464) (lf 2056395) (lf 2056395)) (lf 3490077)) (node (node (lf 10478164980977407000588) (lf 954875276826345500) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670170696942895236) (lf 1062937482117349384) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 1153049058962374692) (lf 7852597349) (lf 7852597349)) (lf 3490145))) (node (node (node (lf 79791760605869320014209030) (lf 10940039198) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128105521160357) (lf 7527172407557188288576) (lf 128105521160357) (lf 128105521160357)) (node (lf 131405532717199) (lf 8560081960708442816524) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911055) (lf 9003074055346641010738) (lf 16040911055) (lf 16040911055))) (node (node (lf 113809185431687) (lf 864770297587531792) (lf 113809185431687) (lf 113809185431687)) (node (lf 855780697633505422) (lf 950349690724188172) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1777815) (lf 8707655917696434176020) (lf 1777815) (lf 1777815)) (lf 1720444884831944766)) (node (node (lf 116558434312338) (lf 105563317338136) (lf 116558434312338) (lf 116558434312338)) (node (lf 17114341567) (lf 1062965521945559082) (lf 17114341567) (lf 17114341567)) (node (lf 15101305037) (lf 129754721419372) (lf 15101305037) (lf 15101305037)) (lf 3195179)) (node (node (lf 8191210140627843104910) (lf 1144052852273938460) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 44535120437257) (lf 8560081958509419560968) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 1044936279760633894) (lf 16443547845) (lf 16443547845)) (lf 3482023)))) (node (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 1351843) (lf 109961766567966) (lf 1351843) (lf 1351843)) (node (lf 5302231115) (lf 828743704692031500) (lf 5302231115) (lf 5302231115)) (node (lf 128108474212521) (lf 1062950678538584106) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2885804043) (lf 12886237248) (lf 2885804043) (lf 2885804043)) (node (lf 1400971) (lf 9371900858127027437632) (lf 1400971) (lf 1400971)) (node (lf 114912858316945) (lf 1153049057351761932) (lf 114912858316945) (lf 114912858316945)) (node (lf 1135041812513980628) (lf 1153035866567475262) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10035389073414974177288) (lf 7527136352371890192400) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1466419) (lf 122606553661476) (lf 1466419) (lf 1466419)) (node (lf 729113) (lf 765702107344224292) (lf 729113) (lf 729113)) (lf 3195139)) (node (node (lf 1261056275853246472) (lf 756691601501437980) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 17248559289) (lf 134154580066420) (lf 17248559289) (lf 17248559289)) (node (lf 123709622460577) (lf 828755800930730020) (lf 123709622460577) (lf 123709622460577)) (lf 3178821))) (node (node (node (lf 11074084997) (lf 1144003925214478352) (lf 11074084997) (lf 11074084997)) (node (lf 11342766215) (lf 7822320299542938452008) (lf 11342766215) (lf 11342766215)) (node (lf 130306155323595) (lf 6125057699778824273932) (lf 130306155323595) (lf 130306155323595)) (node (lf 15772246187) (lf 9002812845468741419056) (lf 15772246187) (lf 15772246187))) (node (node (lf 80999653353768227677749252) (lf 1008922877850550356) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611234469) (lf 113263388508236) (lf 11611234469) (lf 11611234469)) (node (lf 1728707) (lf 1062950676659535886) (lf 1728707) (lf 1728707)) (lf 8389615731)) (node (node (lf 114910844559501) (lf 9298167898639304491024) (lf 114910844559501) (lf 114910844559501)) (node (lf 12416516248) (lf 129757338665068) (lf 12416516248) (lf 12416516248)) (node (lf 614427) (lf 1062940782262845478) (lf 614427) (lf 614427)) (lf 3375377)) (node (node (lf 7969822190145161576596) (lf 900825483422728220) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 97926681079912863791333380) (lf 1152998479547695112) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 1153019372147982372) (lf 1925351) (lf 1925351)) (lf 3490133))) (node (node (node (lf 11208351879) (lf 116561319460892) (lf 11208351879) (lf 11208351879)) (node (lf 101716168335525) (lf 112161729380396) (lf 101716168335525) (lf 101716168335525)) (node (lf 8707854107422429315212) (lf 6567806579146423091212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930598572) (lf 9003074054247129382960) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 918828891648401546) (lf 5829855753602429288464) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879669903) (lf 9372081013107238862932) (lf 11879669903) (lf 11879669903)) (node (lf 9002984002601856041108) (lf 8707601874500905631764) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16980599029)) (node (node (lf 12013723795) (lf 86871619387416) (lf 12013723795) (lf 12013723795)) (node (lf 16980123821) (lf 1062972118612672548) (lf 16980123821) (lf 16980123821)) (node (lf 1810525) (lf 1062946279820984368) (lf 1810525) (lf 1810525)) (lf 3440927)) (node (node (lf 1279072873654419468) (lf 1144026463994478620) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 6912860231) (lf 828752500516749320) (lf 6912860231) (lf 6912860231)) (node (lf 7315693637) (lf 6494019617145101828134) (lf 7315693637) (lf 7315693637)) (lf 3228003))) (node (node (node (lf 110510650499207) (lf 13087604776) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104984289417) (lf 109964048269376) (lf 128104984289417) (lf 128104984289417)) (node (lf 8781650092566125265038) (lf 828760197366693900) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577896691) (lf 140750240546878) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706443) (lf 1134986279256293392) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176328683662) (lf 1098994316951322636) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1827015) (lf 8707664924895688933396) (lf 1827015) (lf 1827015)) (lf 9445881521099734106334)) (node (node (lf 1237015) (lf 7822320290746845429784) (lf 1237015) (lf 1237015)) (node (lf 17114325151) (lf 950357389721616432) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 140750643003460) (lf 16980353229) (lf 16980353229)) (lf 3457325)) (node (node (lf 106113677910169) (lf 7084324430306089467934) (lf 106113677910169) (lf 106113677910169)) (node (lf 128106595147973) (lf 8707664918298619166728) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944167) (lf 9003074048749571244070) (lf 7449944167) (lf 7449944167)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p27641 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40e634884cc9f833f040f2503782c6076281ac08d1de940ce77887fca063021c03d8024a05f1a5c35a502d8b06145c2b28ee88f0f20743c3502b8ce2409a814cfb30ff51f0e40e87c309d9409e35586ad0ba140962a08fa6a047149426e50218d161ad23cdc79d0f35208e41187b58fee1ed2760cec10a7e076a80fc06b033940760b481988ec716241b58762a03702e461c50198d261ad280bc5170ace165a7e7c3670b0e145c2b38fcea02b1c3c80750138b220dfc76650118e12403e2bc85a8a01b13042ae500b81460092804c6bd1f4d401e0b381d8a00b17bc1194fa98b223ea23b1c6bd0ec63b0a801c515092e16527d4c3711d99206e40e881b1f513e962b38fa4a00303e410b4f5f897a3d7a7ffcfa503021f6c0f287658f3a1d927fec5770956169a3c4c8010f113fee2b385191f4a06647fcc7d51fef20043a44fb9903a3ee23b1c7631f4d3fd63c88799103a1f643ad87d703ca14d42cb4f819f0207927f9c3671f473e8c7d44ff18b220dec7664fef8b223fb61bd8f789fd7163c1bc81f50ab61c027f4c6cb0d9217427f3c04302e6006c070468989821b243444fe5903a1d6c7644fe38b1e1b341bf87069fc312f42bd84dc9fbf12f426e4fdd878a13627edc49f084211627ecc5e90cbd3f5e05981489fab12f426c4fd38fb21f5a7e8c6331ed53f3e7db85969f9b060c0cc4fcb83b23f267c487469efb07240c08f7d03c93f1e76b81989f8b0d8c1c44fc38b1e0e043804fc18eb620747dfc7910711189630285e90c493ef633886750ba13e3e25d8f8e9f73161c7dc4fbb8b2e1f4440e8fb990361bda0e6c1cd01da07ca7cac51309763e527dbc3871f6b1f5c3ec87989f67207440d4fb19df235f27d7c81d10363e9a7d6c10b03ad3eae35e8fa98b0e0d9c37b4f9b82da3e6a7d3c58706d61bda7d2c5190b2d3e8e40d881d1f431e441c34f9f86ce3e4a7cec811101d1ef640984cd10021ef27cdc56d1f3312ec28784cd1de63b127cbc80f1022207a7cac4cd03321eee3dd88110e8d3e4e2c386bd1efe203c408881f0ded3e461be87009f1f13343de88010ea60762774c6d70b2e3ba44074f8d8a821b5a7c5c68b0dad3e2640887509f0f1ad47c2c7d70fb220127c1c3651d923e061c3875b103a1e427bfc6bd0dad3df60ec8f7b8eb620743a74f7983123b32333c58b0ccd08ae01c822a9eef15ec1e284da8edb147c0ce461380e61db440487268c23184c308850a80c7088430980629eeb11540704f73808603827b8c8050fb21d2a7b7c29b06c13db62fb84d70d513dae2f486609ed30e8c3894f6787460d8275fc12701b10e5e1cb833a81c70b6475f40df81be002c0714f658bee1a827b1c63105293d863418ebc852b027c14a4f5f8aea13727aec3b1086a0f0a75fc04301c23afc1b04f5b8aba028c22180e09eb311843b34f57844a1a0c19147a58f9e1e927aac5b90b8e19827a9c44508aa15727a8c6eb06c13d3e0d683429e9b05747a5c04302e53d26221855c9e8f0f940124f45813a031a7a1c3b1098e0f0275ec2251d793d06291850a9e7f091c79ec5e90c453cee02584d702f53ce62f5862280c7018c1224ef980963be238ec1d303a20092003c71d000d1c7e38f80069e6f17d432f47f98ff21faa75fc6ef0dc2028a1ecc3b308a60f623f4c3b10bc6131c1e1474d843e3afa392c7250e991f7631685ff0c9216cc3f488090fb93cce1d983d88fdf018c2854231843e011416982308eeb18bc10e8f328e631dd4404879e861b0c34398880b0f051c8e39187ee9e6b20243b64f33813a10d478982969e63087c02685fb046d3cbe30286229e5b18bc1494f2b8c6a18dc2ae47818eda20243c04f298d061a82793c6e50d413c9604e82a705213c8e10f86830bf208e400683228eef202c3bb472f88c21cba790c3b3009a17ec1ea46fd8dfa1c6278fc3b3009a17ec1eb446190121dd222dc4610a92116a39ac7ed0f9e1cd278ec7331e371fe43d14f19843e08c278bc21f009a17ec11a4f158fd61da63fc87688fbf1cbc3cf80c702da0f0a390c7210fbe16ca789c64b1e231dd440487e88ccf15d429085a68cc7198c2db86669e1f087402a823c9e1b20743ad4f0b8bda1882784c5f30de13c1e029860104793c1635c8f038716200e3ff88010f2918ae3158a1e8f53200c3fb87a89e03162c29384ad0b4d18ae30c89fc8c5318ac2da86289dff162c25e85210a152f86128824917c1102e2c5849d084211ea1ffc40b07fe142a77ec6d10d9e174277dced303f6106e0e68024882b106c27984149df30ecc26b85f707b118ee31e863b0ab9109e213855d0c76120277bc52b03813bd629581c29de71f4c778c8110f753bbe0eb8eed8f7a20043a94eeb8ea23ba640887d29dcf107c21c4ee588521202771cd2904de356a770cc2704de30b276fc58d07c2108424d847a9dbb162c25083e108fd3b6e36687029db3162c25385770b493b5e3ad881d0e89209637b87638ec61f6441241c58c7e15720ddc1c509ee06ea76ac5ff0c6219b2769c18d039607ea768c5eb0c413b3e32786550ba13b262c481c91d913b360e781f49d97147c35a4ec986ca3b0a763c1bd037e14b6045833a89cb12ec272852d09993b162c1850f0ac2165a761c18503c93b062b184950871028e05180a70ab93afe02482389d7b05741914ebb843208aa75cc04301b5) (q (ReplayFast.packedGroup 6 0x3aea84ec31502a1426e2ca8ef3099942660c68160a12f176c3b48ebaa12b1b143814f8f8ae205a480e83bb1f1d424e28f816920721eee3dd8196a11b0134820c5fb0471405e3628700a0073c841434ffb8d8a1bfa7fac41f08cd3e6602583d49f1f1eec2654f7d807a010426d4f7580ba142a7aec68b02c6137a796c5750b491f7e1d887de9e4b16148464f078a4a410277dc56d1f1d160e2c18ffa97c3160c7fa48118b123df2405c5911df520262b08f988eeb0abc3ba44278b1a109a400c583200508ae2f3822a8fff160c80b429584360a523fbc5df1eb91fd616c8f748fe3093c5f047e784a63c1a3f0c21d1e491f6610e8f2c83cf16240f3459b8b06166a11ec21b04790a4610e8290852f087414b4293843a0a4a14cc21d05310efe1d883be87830ec41e043bd87620ef21e1c3b10785133e25d84ce88d3161423444cd89761332264c4bb099116662c185988def161c37b41e38b12078a0f4c58903d11bd62c386f488db161423644678b0a119a235c58508d5150e3ec85428f931f643e447578fb21d5a38fc80b0e3d1e8640587a08f5b1fdc3d6477f8fee1dfa3a0c7f70e811f1e40087c68f9f20043ff478590021e123d5c8110f551e3e3c787f48f9b1e3c3f347a78f1e1e9a39dc7cf0e751cae3e7872a800f202400347cb90121fc22d9c7e10b65150e3e6854289db1f2c27647c78f8e13b23e4c7c909d91f163e284ec9e4f17ac79341e58b1207922cac5830b294246341815f0645293e291857b149d1be62c386f8a0c315f48304ffd8b163ff2833c52b20cd3de62c88f78a023163c80850158b1640523f4c0370fd13d8e10e8f629db7163c76d4ee58b1a3b9211cc21f047108de10f823687a30ecc1e843d787660f5a0b0c4c302c108ce10f8232846b087c11a4245844209122d5c58b0b5516a62c585a88b4f162c2d345a58b161692270c4bd09c1136e25e84da89bf12f426f442b876e10aa1e9c3b307a50f561d983d488f7163423d45ad8b1616b21f5c3b507d511f62c6847c88f3163423c447f8b1a11fa240c58d09011c1e2c787068dff163c37f47038b1e1c0a191c225064507e62c881f883e716440f94ecd8b223b320fac59103e907de2c881f68e03163c38047058b1e1c123fcc5270ff11a2635586889db3149c76c4ed38b223b4a847c187037907ee2c881faa11b078c29f846889470f842518418a117108422e5089a0521ad2843c03b01254216371845aa10717043115061897a1a74830505782d6415a820c1bf038605bc81841cd8b22073240ec4c717091ef634c87bc8eb71d6c40e90408ff3162c2bb84a70b4d1e8e3fc87a2a0f31a6483c508183921d8a3dec4bb0ae61ef23d7c7af102d41fe0e481d8a0fb1af42b986d69dd3160c77447bd8dae05b43de4f918b1e1b347c84fa58b063e92076c0ed01e6009281cc51f0ae640e283dc415082617ac3048622a0f315cc7c750778312404a2cbc5830b2d1d2e28f806f0c321d2c0ce50758ab21902839c58b04023de2837c6bd0ae61a4c83750718a221a44837c6b50ffa203e408880f0dad41b63fe86b0a0d716240c081e4a00b087c802505b8b06416a834c1631fbd3c162748f048f3b127c22b47598f3a1d62833c18903fa02340de506583922212807c58b201d417e0698024899712ec265505d8b2215e429482010b51415e34b8f94a09315b4811c1691f293f062c48fc09fff3e243c9474ba0be1d2a7f6c56d20ad3f961058f009f1f05b47c7434186823e0c52a4fdd8d1628027a7c5891ffd3b0e0c08198940312f42be902293ff162480b8fe50fa122162c4836b1d851d463e988110ea2076a441c6190d711f5e19d81ba8f7f14ac046815302a2028407080470086104c26cc50703790d0626c834114111ebe3ec87be8e871e743a14749903a1eba1a0ca5509ba0dec3a4820514720d0448b83090fae1c2418e8e4306ce29ca3ebc91706820c7451c83091c991d260e7858b147207dc1a080f9063a22146ac419f807603620cac19f09d2065226ec58b04023fb226cc883140e28e44ff85830a2e405c3eb87d50fb220043cc88050e920e341848905208e1ad435c8a050d16186412d8257097a15f450084d90a4613744ab8163033d136625e852509b2137478b808d17be3d3c5e44f778a8214cc0ec4a5386520762528c4bb0a2205b434b856d0999293e25e8fdc922b12f47bb488391062454536496786ce0e1a48ac37b0b0641740bf896b02ce3fea441c88314da28e41bd85911ef207f42c190170fae1f643cc838d110b0c2448b488394a6160c1bd8967039e16440c48f7903f607f448a810501fa0404527848f0b06220c4428517208e166c52887d7097a15f429287d9100a1ad4345904892cf259c0b381831ff5418e2bf86f0a0c30f2426c505f8fb2201435c505d839e40062c88ecd200207ea80ec5132039416e80b87d70fb21e641c6505986120e3282bc16903b13e062c48f80a0ab3dfc35a903da07a203a803c57302ce401c7e48198904b161c412505382ce1a4c821c51f2085414628f8573097605a434884cd209f40cc35a504d8d7a413281cc4bb02d240e2826c6932059412e210855ca09313740b8816f0049411e28b8ec5208b1a5c7c34fbb8b06159435e8fbaa08706647b886b4a0831d3c0ed503f82da15b434b8f8ea07b20443fe503b8d261b5a412c82503c9) (ReplayFast.packedGroup 6 0x478e1e48416a2e7061428b836b22e6455e8ab8596a3b31f3c7fb91d8922b148c52789150d16058c8b6429388c20a4a8f0c7610f6a1d7c2c480e707ba1f1c8efc53708d1477633c8edaa3b7147c0cc51d98a3e3b2c8348198a3af14842ba91cf0d063af48e851d58d06474e2f886a0a39b3f548e68fdea2df0e748b751d18d4217dc26d51cf9fbe3f540ae91cd809605ca8e5c4b7096a47262918914a38f18dc21551c58086011c26d40eda36203b220dc5e9050d063e11f82f681db03b48d881f903ee063c20d51c3a04e1c128e0c0ef01ea00928c1c04523053fa67f4902b8e0240ac38151bf896a36128dec5190b2d3fae1018feaa1670eec2b08ee70f5642ca8ddc1cf03ed46e627b8507082d46de2548414a3233b2c7c28fa481ef0f9c07b847a962f2c5c8239190a36b171c35251b385de07ea8c8d19113cd46c60e5818d03e946be34c8808a35b1f542cb51aba27a0efa84cc1cb213143560c68fa8a07b1ad481e86da962f464458b8337129e464458b90d513c9466e0c0915ea3230e7c19b9191073a45fc8cd51a98e561f928d3c18322bd466e8cd898e88eb11d425a446b883e11aa58bc39d162d46963459042a07f144481f51a38aae1c0a858c18f2161468607c81f6a32f15dc8cb519d82d2144c0e483f0a2ff05b4874c56d0a2245fa58bcb17066e263c874816d0ada144419b8b17233a428a8cfc5110a3625fa8cec35b22d10de63868378a1d30cdc4a88b17a1d2279c8749191162e05ac66b4b178e1e1a8c4f3869702d62c5c28f90a3214a15a44ee81830ff2066c4e950e9873e46727f5c37501f207e21bcc3790b5213d427b8fea86f315342a5837921d20de4380519da322466e0b38cd6a333149c25685aca04715b40c19022a32f12ac2d55195817215c40ed50f38a3e43ca827d04f0991429e0b590a6a32710ac2ae5191866e05da8c7cead1ce60c9c6ea518d8ed21cca8c5c6450db13f1e15282b118d51ade02484e58bf208e2207c08f08290fbe28b840e833712ec1f787b90f823bc43e187250ffa066c1f986b687e306047e3906a87df12ec27284cf07e2066c3a287250f86201c1f743f187e20fe43e187fb0d6d46262998596881f144428f898c8807103c201850a8c131824303850aa30f17e43525185843a0a9411551838bea0b5c11c51818ad245fe34b90a289970eec26547af8f5e3dfa8bed03d1efd45ee35e8693205145e634990898d7a422437b51778d6a3e142ca51758d0a3af28b9c53522e314cc412516f873e16a2852c511214945b60c19042a2d7149c2d451698d2e1a4c4c847838eee1e0a8b3c6910a221ad2609cc131782045c656507f8ace41fa5f0c365030a2f841c3475b8eb641928b2c7230c953c467888296a2c7059c0cc4ef386b629c20becef314a105de0be800d02ed45860828edea2b715b48ad8ec49f5b1a4436b47bb8302072428981690ada1eec26687b90f823c343ac8fad03c542fe0e481690ada3f2c8774ed7a1de3b5c83250398302072477790392126042c85f515f82ce160a8aec04501b13cde31c8f36a2b71f4c7c4907ea2b315242d25157a04a1f42843c05b210d45561db855ca2a71a4481643ef87de1ada8a8c5610b29453e1bb86790e09453628481fa910b2084442514b808a08e28a4c61d0c3e17428a3c23f050516ce2d987a5077d451678e83bea1f3039c87c846aa287039c0f1514184aa393289fc6931d9543560c190d4a27b1e9c3b546739caa131c67d466f8ce619bc2e843d58be60f5289dc1c903c944e61f5850aa0db1324778906ca26f1f1c41051358e9e3c343a490fda1fa078a899c5eb1da244c62e086a0a25f17dc1e8512d830a078a895c42508bd44963459124a25341fc893ceeb0b2d449635a880522473f4c2cb51218d021a8288fc0a101b14476366870688f30f8423c511b839a3c1a88cc081031606f288bc7cf0d6944563e990ad9f123e74856511389ea14240de43d3808e0f4a888c509037d443e2ac845ca21b0f747fa410183f603f607e81010049442e11f8064a213022c0dd51078116070a882c4f30a0e0702881c5fb1e65440628481c2a1ff06240e150fd89d611a287dc4871fe943e629f81e2a1ef18cc33050f580d6060c84950f380d60672878c505090143be0c1901c9047011c1ea46f588ce208c37a50ed9efa0a32875cff71e492cc659887c2a1d314240fa47bb8f761332873c55708bd43963d687549f871b147e150e3812a438600a8172a1bf0e0486ec6cd0e013e560b58f948083010401d845aa1b7010c06c50d988461742767cecf0846115a86bc5410ded037605180dca04b3c347d98885a04a221286ac69702d6410a796c5211e59434e28f906ea1a31af437a50299f4e40a476547c58976106420a83db07721f1477884c8a19f073c0fd50cd803605ca865c67908f93c963af87b31e493dc60ce8f711d9541a6345906888ef18ec23b842aa193109422c419d83060672863c3dd08d143162f8865ea187108c2ae50c18142038285fd0b70f71421652783c521093bbe2b981691dde40e285ec1810392078a85dcef3099142e6370855ca16f3c340f150b59ef6078a859c7d30b2942c60c68024a15f156424050ad9eee1b5a855c7c707e2132a854c5f707a91aa621084788d471aa42dc86a2a14f144c852c6910ad6428e82784cca143107c234509f8bb6))) (q (q (ReplayFast.packedGroup 6 0x4b1e0c29042a58b17e411b48858ebe22121f0c58d07c211da961c6190ad20eec83652c18206009295fc5fb22954af61b98edaa177145c2b1869721754aee1528d34a5730dcc86e52b7890e2a5295ac4f521b942ee24883bb21761652951c5f90d4146f632286d4a36b16dc8da492d892224b27fccec31ff246f203ec07d25454ace7be81bca5630e1c7c087930a823e7481d4f0586d23c141c550d7a1ae35627d0c3691f424abe7868fb3255d415e183838c9f5f060c0cc83f10e8a15047d74e8b9d1635da7dcc56920ad0e2e1b4838b1f821e442a08fb8a55f0da4956c6f70a8241aa86bce450b463932745ce990b463a2a0f3cf0d1f66435c0f350178e12405a955c6930d2e2a72954c3b5097e142a953c58f097a15f436280a2a54b032c0688024a11f14940b7908ea0db144483652a381ea0c5411f815100ca0f9c25752a184ee101c027529f9d0e3a6421a8c929d8f13d42848ec69b4f369c94f82b3054a38c294fce5f055a3842705ce0b056a0a9c7134e0b9ca20abc7054161830e0582888c4f522214a760c58064a21703d41f2910aa05f47f411985f90de1136627984d89e67106420985ed1e65217e38d8f9090bb14ac0de81bf01220cea03cc511205d01de42e885f0049000603b800100f14a6e2b78f938d263e4a772c0ff1dc94a660c580830379413e28d856907761a5c827529786f646ea7e1d00f09ea3f0a94ac6c50e0240ac27a8f08a5271aac19152918a4e12842d3528f8c8a28228c0c51f02d64602946c5871f661f0c945c5390ded132e2b484ca8f0309443c052398ace455a8b1c18322c53dc628f8f7084870884121509b8ac2426a90dc2552471067628f819c87af17dc1eb508784ce421a903c577243542ce05290b2a33f00fc903422b8a3e467a10cc21904551fde01987f683ff06240ff526b8a4249aa90cc52924310de61038378a0c3148c83052898a224a228adc16d22b53d0610681de83ff07fc7d44477897a3d02200c55d015a11da02ec05d08020faa944d0790a821ef2943c1cf0b221b1c2bf855ca50b07f40c481c3039a40c2941c41f24594a0638781dea4ff054c0a480fb095d49f62e185bb0c4549ee34b8693118949e629085751fa949de1db83b5094a03ec23d4de987660ed42e185bb0a4e12b42088413011e188a6cbc37707592fde2548de897d30ecc2e685bb0a4a1a847ea4bdb84e208d23f8cbdb17ee1fc46cb825517d149d68dc8ef4a4e749c470f82b31c0d49c615282ad1c9122d6363855c915722d42438491115522d645a848b115137a61d983b5011a14ac2094db398e232341548c6097ef2f6c5fb8db3049637a23a8c5610ea24542934c27324d149be05e81d4999b33341938cc6a4db22ec45983bb118d10a6078842908f549ae2ba84da8db702dc05c8a0287af135c1eb46d58daa14cc36d51478a5240427a7c5330a823d3a1ecc0470be60f623f3c07d228d190632085d08437086c3f35087826e421a594cb1f16520a9459252698bde011411a526797122c0c1538b7c97bb146c5ee525d8bde09e401f823484db09b492e52658116084a185c2a70615295e21a8a56a4a3494417b52638c1e0912930c1ad0425090e2e182430049497e30582448eeb177c3ba525d8c16016c122525b88ca3b5292cc05100e5495e8c680bea4ab027c14b52538b1e162c38c52518c1e19ea927c5ff0c354936317829385261d9a925c6530ba1075e0e4856703ad49260e08212a48f16642cd853109ce11a28a8c50f22a149162c585910429490e30d92418f9a1dca91fcf59052d48f629485a8a477095c12c8bf4818300cc1df8f1d018148e61529237805a3aea78acf150c950c2e04e830aa46b00c475d478388123c82185c63106161e0c14b478180aa18041858781047916be2d785b10c9548ce03992318f4e1cb28d0c375234148be294820b1ff948b61ee848b08d1468610191a0a45348a4557848b157d48ae6e383251cd148a624384911561489e319865ca44b145424585948153056c0548024a44714542cd47dd8baa1f72910c525010e05c40de52098c7217d41618660a1670b0402280e097cb15f42bf8f3297bb12448594bdb97ba095c128825b17b52f765ee8259049a2f925eed20917b9359e00680da813300f404c4d3b9a4634ec1268d66a047213443590231185487e00f801101c1426e287909aa43b1d0c3ed521b893a169290cc20d2029485e2fc8232a42b011478c433f962e0cfa8fcc6330bea47e411c52138146436a784c57d0d3a3c247ea52118e8e3e240ea4da79b4e37641548db6a41f0c9c68d520d9b72314415a8ddaa41736341578d549c4b389472782a505520a9c6e78ea123063252044c08901020092904c2531b25481e1388f18a40b39046df82b31cf136766ce92051c7a0a946de520585520ab46d55203803605ea6cece171c0a0acc6ce4e6b8146471406c4cfd9cd633f41958dbaa403480462282a518dd480615582a71b5547fe62f8e05056236728fec5f5046547ee021817aa3f3003c008902683bb15c405e81dc83bf15d429085a883ab075429a81dea3ef181c35751f591d612544c251f388220a0420951f18aca145c2cb51ef8ac616528f6c0470142036a760c7d30f563e242b38ec0a3d7146424b806b0b363fe40ce51e9809213828f3c049009a136a8f2c5bd001e173c0b986a11fbd) (ReplayFast.packedGroup 6 0x13fc1f993231042022c28d83ed0b1227b44fa8579245e14a41b485a7094a06144f183dd251a1db43c887fb066a1ad435c823b0d16185c03c89e7070a49e418090029043451c4f6407d862a022c84785250afa451c93f91c52696062c03e47c9a54a05221ebc04b07ad0fce4a887c926de27d40c0851b0b120da495793130ff61d1429d854107e61ae21f4c3e900c91f2627f92f525fa4c8c4a7478b856e357a3b6c78b0f121f24410928a8def1fec8c4880487e71db437b83f3226d43ee33490fa936f3e0c9bb89b6a1f70f7491187d10e9243ea891d1230f314de60248f18a6ef4dbc30c83ed0c520cec6ba53138302146c2c492af06d220943fd874520d614e435c876d26261d7a9bad36b070d4dbe7c1936f09fe15e478089d0a6e72f6469a824b1a814dbe7c1936ea6e302342be908f009e4d2e9a58024a2170234885536fa64627b29b5c51726d507a60c2836503d14d2e953934a809f14ac0b8804ea6db40dc7ef536b8f221e648c4cfb31fa646229b4c5331f454d761148d2ca6b707240ed4f498afa12f436386e5069e3d247ea510b8316442a9a6c7931f123dda97ac70926153e060e48f80a02f404427a9016a55b1a2c7af509d811e42728dbc16b13d541b6072815089ff133c553906d26b648bc38d84ff0d2213149b444ff899e4d6c54d906d245e133c27f8a7f1542146c95644ff895213fa358c7cf0a361ac227fd1c902e2293c8db84ff0bd64bd299bc0f70e3913fe292857b097a47241e2808d266e05bc20984ff1e8e028c212934ca6431f4c7c4907ea0db133c545935d099e4d6c9b593210d2215bc836534589b24d14209506d811a12b428884bb0a5216240c287c50d6a185c836536ba6d6133c54d536781de05429add35b26cd4dae2678a8b26ba199c25684cf26d6146c53f536b899e4d7433384ad094a1a4c2b78a7f0b122a541ee86b5030a1fec3fe87c31f3a14e436b506da0da1fec1dc87c307b6104a9b4c6a31b1d4d9e2678976a25b0394896536586fa3b6a9b1c2fd00bf017c1225361a11e00929afc5f30be23f529aec4cf15424cce28b92ada6661f543e79018a157058c83f4197a55a41ac3a287b90ebe42ac0cb535b899e2a9c803935a9f933f24761535b899e27229acc2291a494d5e34584dea6ab18a46c493538c3228f29a8d1c102914d3e3218db3055e0ad4703534d895240261e28458901f4024407881e9ff315947fc48838a36220a7ffc3891ffe076a8c4d1890ded4d2e077814887a711241e953498956199a9a3c571017a076a98dd31b070d0f361e684e0a62b4c543e95345877241b29a1c30707114d0634886b4a67f02dc0ed43cba38a036a027c3cb1efa47148f3804ea21b121488650e5883e439421c51b7878a02348db4a43955e1864521533d893a169a99dc4ad0ccd4ce613a8230a3cb00848f25335879a49e2267d3232562133c7c189eea2431a8c2ab854b22420f3499a53378aae152c52783c522424cd62f884568a6314f4298903aa66715942cb53318aca45da983c5050d563c9c20851778a2e45da6c1c6970d651e1e13e8628899f4ac43c384cf0a522b1c3fc922f0aee169c241849d1576250456880e70a360d940c291e103d1133e958878726621fe498386670d4608ac56d8999157605ac76187470e4a3bc440392ef1b06133c1fa86b2a60f120c255849d1282266455d8ad103024c1a998d2fd130d4ac61b292b0a65f26044c4848d11d54b6625592d8a65b0a7c1ab52b18d260e1c3ca87cf26564ac429a8f80a65713a435a531ba6363e027b2c4db1eca3f7a993cd6317b2095469a47878f0e4c9a89ac0e7083e44d40ed532985360b6a803c1c90302147c80353279f0627ca992c50910bd3bee288869703923bea850c48721414c8e28b8be08ad30eec2b4438b86d20e2a990d04f14fd4c1620f93048ad314442b484c8a63f201c3cd83869e07062c1f2438b871613a4781531d8612291a06ec2a301b90f462f983d08f0f0d940c28786a63713a488b4e6f8ade462a685ce6f1a160c946e74ad78d261a5c56b5117a22e1e52781cf030d694c6631f842aa62f12247735305891211a221dd30508753d7e2908f5e9e8f0ed47a353159f3a1b52989c3f30f8d4c4632186d48e7f1cfc090530f8a424714854530d8176328a985c33d1af54c2613e8342a60f01ac07383dd21d61db2972c51f06d24b92982c3b90d1649e2981c3b9086d4c062528666a5ff17a431046138436014c30952fd86ca060497dc199070d1e1e2b792b08333147c3c887950f0e1f3c7fb83331d960ca40cc52f9811e106297bc5bd25eb173c35051318b6a44c2979cc47064a31fa978c5bb0b9a1a82977c6930d2e2b6a976c611048916fe2da85bea5d7170c2e686af25513a062dd85c30c41258e304862091cf3a4464584351d0117162de85c50c4501b64b1806d11cd4ba67d986f8a207013488152e7809208da972c6b50ff64ab67868fb325594b8e02492c8a5c3163433d52df8c5235d2854c5211ebe42a493543e587ca11da305c28d0506182c76852b58e1a0dcc95a85a88b7f16fc32e52dd8c8a29ca96dc3e5010a105a96cc4a508554b5e2db85c70d414b560738468a5a74b2c8e952d180ae024a915d22b1a094b3e278855ca59b17c42f984e0a59716e42e3865c9567144428d8ab2a3df121c8f752c98bea08e27d7c36b1f5d)) (q (ReplayFast.packedGroup 6 0x158e2b184950b3141b60ad8172a0d712f426086a68ee3062410081f88e3f1b3437f40b587621dbc3b887a10e3e1cac1df80b500e51f7e2ef84350fbd412e01485d5086a40ce1fc83bea0370b0c96450179af60e8c6ac4fc186ca06140e48fc0a01b060c97d500b81be406a0f3c36903cd10a63a48f0d08510cfe19f833c9f871c247e14ab38a2e2aca801c52b2531066e28e819a9cd712f473547df80661f7a7fcc48d23c13f5e8788704904b06144124f8f892e488a7a7c30307193cce1be911c9dcf1af47f94ecf804600440bc4911922201ac51f4bf78bde1d321e6c4e5079a08e25a2c3b70766117a595c4c309820c8a54fc29f0161052e76f82e902952a3e8018a7e8fcf0c543f345358a3206041b591571e9e14d44124a878a323fe2541c64326051bde28b86f694f714ac8dc81c094f3145c7614a7781ca48b24dbc4250161224e25f9154910b06ac1454821923a123c53c47c588be116c21084b68f6b36a46ed82af18a11ea624b848b12411ac62b28f7e8c3b13043524595847e4a72184c307061228e227fc58d209513ae3a48f0d0a8214f487e44cb879e136a07fc0ff2581128e3d087e28853039c87c84eb08d9052e210849b08f103de1be902a81e3174477e900c80fb13fc19a819700fa48bc25183ed01e2019c04580f7147618640a581b101164b7a0a5d22f147618644e3814b15320ff634b8a5120661aca0a5d22f1476186444d889d0afe14947f084db0d161a6c34e83b902960f6c1ee8a93093e1aa43378ece81ef03dc251833509960cd40cb807d0946146c078808b0a4a3f84345935313921ac42b391ac8297146c35987a907f903c60cb807d245e0cd455080f101ef0cd43da89c881e30cd44e4833500fa128c28d8197211e13fc30e842902c605c4078856726421652078c48320062724450889f0842075c07b80b3004a03c40a54429a11e14942bf84d91fc21a2c21491770ace2722214c52509b60ecc2419003113e10a441047b582fa2a6a30ec4a3032e0cd419d81bb0997058c26589c88ac30c549a844cb8a362a120ebc567224e075a251c19700fa48bc19a84a309960234254861d15321a5c28886b50ffa3bc452885608c3b01f426584a9032e0234251922f066a145c2b0861d0392159c2cb87d10fa63c347c490ab0a56023442e910909b205fc20c906d03c51876295808d06761f5c81a8507030e104c1e3817a8ac314ac2c489c5138e1a5c0c285110ac2428c3e281630c2e4d12251c19700fa0cd427f8525099602345fb84a9149e0f1483d889f0c3901f619a8a8b094601f419a904f1535128e19a84ff094615e43da449189fa062c805407d866a2a2c53b84ff066a065c03e91470cce12944db84910f9e22145544491a28e2aa40e4851b152a061435a836b07ba1a2c9468f5f0e9e058c248407d80fa224a53bc4ff066a15f425187b59e0229fa248c35d03ba295203ec33500fa2a1c03e859309460cd485d8a9a82fb05f4762407d866a2a2c2c984a30a2e0cd424885630b2a1f4c3ea8f890f9e01f43da84ff032e149428b8a768f6b145c8ab89cc80fb145c2b18593094612442ca8197066a13fc2be87b507da228444f807c8f6b1f543e787d31f12149428b86b50d163f7c0b1907f0f69128e19a8aa109460cd428b8a8314f62a3c28b83350ac626dc2cb87d50f9e48e403c8a9e9523141c799804b08252a3e28b833514f60cd40cb852b0a2e13fc2b189c90b2e1f4c3ea8f890f9e29de810857d14ed2a0e28b8335150648e44df4a77a1563f7a251c4a311270cd455044a3832e0cd4251808d14fd128e0cb833509fe128c53b8a8f11262a1e8238a869127224c44a910b062a4dc2547c335032e145c3eb816313822a162b391288947145c19a8563150a2a3c53f89b70392165c3e887d31e1a3e2425181631655128e2b185170b2e1f543e787d30f561f4478681970a560cd442e817f03c6039435c86172372128c1dc92b700f22a4418a8fd71dcd2a3e19a8a850ac6145c5478163136e07242cb87d10fa63c347c48b2b83ae02cc05e8a55063244b40a44a8f832e13fc2be85250ac6145c8928fde950b065c19d81bb02c6158c28b83352252272253dca8f24722702529c4f522011ed644189b08ecb145c91c44cb866a29fa0cbc197066a25da0cbd189099612ac33384ff232e1c242bf8f01136e072419a8765153615b40b48aa906d612ec28f81810b12065a3b0c00f004205ca265c33512ee4abc4db833509961d843da8a8f1dae2a1a3dac335136e13fc95785791e02132c3b087650a3e06047c78a9a8ecb2a0c76b8a7a8ec30cd45458761255e0cd433384a5152a13fc29089b70af215c41ee851f030207242c481671d86410c3a287470d161f0c7c491cf14a62caa3b0d2af0a4226dc265818109fe15e478083351506476444244cb8a3e060427f85791e02072419a85890d8a1c24808901703be16ac5a284f506c6129437f906b0cd21d743af87610eca3bc47fb87b5099629dc54283dd09d9132e28f9137221a2a440b484caa55f0cd48c48976a517028c0705189936e0cd48cd8aa0a26f43bc53d4ecf87da1c649aa461d8afe12a40478a4f078a1a6c20a861d1d9e452288ccfdf09c2148c790506d84fa41b2801c48b152926de19a89c89043149488c84db079e00923b6cfa3269a0e1a1f9c04902f50cd67c189b726de) (ReplayFast.packedGroup 6 0x17e48a593b7275209bc9d940758f4e1cb403a53b7a74e09bc61853ab9aa60ab46c5520b96460ab459e51199afa0ab46a449d79a9a0ab46c34935926a0a8c4eb82ad0546037c61c920b18793d9e13d81b10685275e06f8c2a926b0a8c49a911905563d9a49ac9d7126a0a8c9d5919f17ae0abc5e653ab93ae24d415185f517b6482c5ec4bdb807e2f6a88ccd1f05460abc9d549d78546275c88c82af05564eae697920b1a6944664eb82a31a3e3d9e15b8d4f241635524ebc935223217d47b39103276e275c9608d7093af0a8c49a91190bea3d9c3a682a313ae335c905c6e70cc5275e2fa89d7258235e2393c72712973cd410d48e591ca02ec05e88dc91cb239405b894a930710d42638982a23324d403393ab276609bc1cd87d706853d9e49a82a322324edc90586e51ecd4ede2fc82a32761446649a911927570a8c9d580490e9a17d478c826f1aed4eae02482a3055e3c641378d46a23324d415191190afa4eac7b3920aa76735dc1578d46a75744642be8662926b0a8c9d593ad275e4ed42fa93b30e9a013401f93b7054e33246a48bcd022e4ee46a984c7127647a437793bb017a1a4c49a53bb8d2623fa9dcc5f527614ede9d693af276a4eac2fa82a3276e4ec461d53b7a75a4ebc9da93b3009a30d415193ab0bea1d3460b84c723fa4edc49d830715362c5c61853b78d1617d400691e90a96153437783610cca171c9db8323185d4ede18f836f06ad4ed69da8c2b054a309a9dac2b1054e347a9d9c2a325924eaa9d7d3ad27560a8c6a193af0dde198a9d7cc2d055634842fa82a3275e4ec637586a10b8e19929d7c2a30bea1d3466592c91ac247a40268d5b13af131c49d80b70176275a9d6c2a301bd4eae15193a901be4e9a9d4d3a9056a0abc6a153a99a9e0a9c6af53a7985a30e41548c2aa74b02dc64953a3841601f29d0c3870f2a3fdc7e64199830606629cfc0fd10154e7678b84dea2b3146c35a44a18306476223cc5270942456423c539b8bce0f0489ed13d043147a602691e8a733085c10a8189219d46761b2919ca68f0c6c0458148a3170f74246846ca1131a448444f8b8ae6462a3d6c567016e0c1c7c541978426065a3b8c20327091d5607c80ed238a3df40a446d9a0260dfc36685090ee207da21dc7550eb21eb440c86d90daa14f421d4e6fa68e150473751a382ce065690881949faf19e48d18fd6a72f004c06d5395840e40529c9c48d218d4c5e2b880b9262d4e462be855ca71f073c0c481fd03e91fce3f9866ca71b06241bd90cea7170c5c1d65389807e06ea7c5cf8b0b313f16072810d1f8a07ea89ac1c90172122489a53878cf21c0a31ec63d08554e1607c929680af062402b53838a1610140e150338bb240ca14acf3508c23c3c2d882948ab717a432e44818702041438385570ab6120428381faa7031c2494a537f9f4a1f548b1cff722c54df60b18f5ea47f18bc974809d247d4dee1708356a6ef08941118356a5ab18a413e827f037514de2c281850d6a1fec3a487c30a6e4b529b8c4cf14114dbe26789fca6ab28f41828924a6a71a4c34b8a2aa6a330b40858bce9e3b3c7406340c187f203027bac18b1ee94d369a68d209b370abc6cd534d9a860aac61646078d2e24ea248c187092111be31d846f085513b63ac84ec87ff181c1ff8628a697037c2bf80a2a68b09cc802533d83fa41da92fc26b24bd4cc60dc81a90a154b0613792c0a6430b248cf52e98bc20adc91a514d8c8a299a861c6931d393efe2bb933c9c87390c7df8391071e39327dfce431cfe0e6c7274e43873e0e541d18e429f77145c7dd497f867a324a495d0c30ba11dc6200870680af080429480570ee124460b3882386ce1db202bc05703e919068a687068b670da49748fbe81af033c06b80248aa70ec42d9406fa59a13847ef84530a46208a036c4bf098215442a9864080d301b4488806f00d224aa036c06d12fd49563179254a62710bc1fb83bea60711843ec45ad8a5216b2330c2a30cc11266232849880c313dc03052fd827e037a699c325065234ca960c2c90465018e04e862f052d0186031824500c2142a206c40d25814bee009800b012d024e009800b012508f62638ddc800b1dcc3be823d000a0a5a97ac20523314b062f68626a56f12b429385a4a567082c91e501f8a3a407a957c52b1e8e00940418412a50b06240e19285025e1cfe0e581f28853039c214873ea55b083491e50e58ae23d7c93c8163077243940ea40f3831607f407981f2a1930234295857b078a4724254804f082605bc7a380cd21914a761c7833ca53334241928e6ca463092c12a8deea43b335c1928d6ca3c317ac3505003801200540bd9002a3a3087c1108337050546e62b88573158946ce7c487d30b3146b63499330a31308147805177892a02ec2b18f8ba43a04820dfcf8b1ebd02a61bf81cf21ba3b6c28491b2800317641fc800124620efa02bc1c3037e015c01e80a8a2af00fc8aac5ef046d44e6884808b0e9a0a0a89bc4c3097a05ea85cc6ef21712f7605d8bdca25b14940b892b2a253176410d83bf0f421dba3e0ca5102da1f043ac81d4a24f10048a651258eb220647bf510b96562e4a2cdc5170b3544060b192aca1fb14942bd91d11fc143e638681dea1e30afc78c50bb84ae48d2851c09b018541ee6d68dc504a2365266eccdd0652372a308c6112271)))) (q (q (q (ReplayFast.packedGroup 6 0x41fc7bd81e48e573bac8ca41c5838a0d5a33ecdfb1b2a0c9c6f8466d86de0eb2335cbf517ce09245ef4647807a438a301c0a11d71177601790328b8b082488341918032008c0c892a88b5b37dc12b8de6893312a422e44659f124652228c03d02f10ffe0e4907887af170431343bd841616b21d8c9bd122e297c53281578ae244d20aac16b02ce26ea09fc96b233a26f2015c34906963d4a003c00700564ee204bc0471eb5001e01580071a8635c2015c00700560abc15483d70546025c09f8c351dc23c5a09fd14b046217ec7714097812e34846138d29027e0554695844901bd055609f815508a22f220aac5d507f60554654815705c634741d882e91a610ec62ff85dc82af094c3f1415580ce039404f80510226055209fc5d5021204dc093813f179232a4695809f00a205560aa8d3108ca3b540ab80ea82ab2f2465483fb02aa0b9468e41558c02094c30d92411e1d025e04b8c271a5a055469442998c061194075866d02af1e3c39e41559a422c7c58e815504fa0e6c2f6804707660d843638be50b8a188c24883fe82ab09f41cd8342812f0a646ad92bf1859001e01582af05520f5c1518007012e05540ab8299185a30ac6ae429984de4d141188c3682af00bc2ef862f1a42309c696839b04fa055c69593130f3e118418e81271952099e04f829882af04fc18e4155a772001c6ba802b055e190c1518155268a4e9a0aac2a31855025e003802b055e0aa4151809702aa2f3c5da926917a90556151925d2642357204bc3d717920f5c0038d2d054600ac1548d21055e309c13f813702aa0c72003c02b055e0aa41eb82a3000e0fb41fc83f502ae025c13382311e3200fc5da426784de09d45e740979a42309c5e4809704f600ec24c41a38a4a3f520abd3b9000e0fe401582a91ab24c845e84097826e04fc5e9400780560abc15483d704ce001c69082311859001e1338007046200ac13380070bbe0abc32182a327663c649908233187600240248bb50b6a305c6a5879f1e6a086c1228c2880b7094c69e400780560abc1eb82a3184e001c68e805b012e0b946988157085e4bf469541578bbe055c1df4097805e2f2409b80de80b70f5c133802b055e309c0038d1d163e2c742ef842d05ca34c40ab83bf004e00bc01b8bc9198e04dc02d9087012e068c29592ec82af17fc317879f0f4a1f2c3f6866b0c8e34d437986d31ed105561d18d34800f0f5c0038bc90127094c5924007877a18041eb802b055e309c13386170bbe18bc1518137007634945e68ca901be03642168093000e06c4663400780aa027c11d83b1043a154c1df867d0f3e3cd40038f0f02aa055c1918d3a877b0f5c01582af184e099c1518027005e00dc5e48cc7026e036404981b12771099e2ef802b055e0f5c15182470e56009c0178037126a099c3008bc1184e2f24663813701be036488f842d003632a4787876f0f420ef4262817a978324d4137827117a124d61548d21179e09d46ac472b80560aa41eb872b0c023324395860117960f5c39586010bfe32b2395c02b05520f5c395893519921cac49a8bcb07ae1cac49a8ca90fc70b8c68e472b848e2f042ef802b055e0f5c1518f0f1a3e1f8c3f287a10e560efc2168d3704ce014403981091a8a097406f8c269a8b037c6144d37848e00ac15483d71a4234e49d78261021249645e74d1f848e177c30d4cc99a4234e412f8d58995b34741728d30979709bc12e8d3c84cf099c5e5825d1791099e13382711a392f062ef9242926b091c592802b055e0aa41eb82a3178224d41388c2719522f3601d8137223d24d61518d21185a32b401f893497830a8c5e48bcf176a2f040228ebe964b18041fc85df0bbb490c10d402b9a8e35146a485df07ae347c32182a32766332413a826f04ee2f349d48d4d00564e9c2ee8b249993354c78c8233001a01242dc8d37199117763f18cc9008a17726a5c0371e8535161eb8d1f1a87013415190408bbb1e842ee4d3786520c8c6a24cab8af647a22eec02f07f20f0481984c5085a05ec00d8f7280570a8c1eb8d1f0c864ea49d3804509ca354c2ee802b0f4a1f945928d46985717bc8a54b25848e097c13b8d371a9a18044ebc3f90c3500ae01582a307ae347c32193a9274e01142728d530bba3d0c1fc8d4d0bde08e249ac123223d1ede15185b1807e3c6224cd2fb01b10f5e15182b3055a0adc6a18c2b07ae2f3409b93b708a30e6c13d831c87af089c9dc82b3055a350c321839b044e0f5c88c82b718560a8c228827d063a126409f83f71a95126601685e1063a0424093813f164a32ac6a5824b262610bc69b8f1b05ca1edc24c8d5088a3190c11383d7223200b415682b718560acc6a185e113ae09641fc845127562c942d8842d126916c61fc8259005a17841df87a50fda1f9430d85b10d26191a592c109024e04fc6558d4b00a248cc989445185660ab46a1839b05464ef41b043d7855a0adc61580670566350c32193bf1992011c592920b05460f5c9d583271a8e35141cd815d06c205ec2be86c709a21bc40518f4901c10f5e0238ef909ae0f5c228844302f605dc0c3815b1dea15741cd86df06c14efe15682b718560acc6a18b250c86482c151832506564edc6a28d53073617dc1a8804706c22f941a78f5a9d7f028475f53bd8dca355288cd1191a514ee669293b7855a351a9d9c2a3242e) (ReplayFast.packedGroup 6 0x1f4c3ea87490f561f3c7fb86b521de1ae434688510a5649b44598439086e443405e87dc80ef04ac28b8591117a1d4403b88c7117647bc3ea8ff710e64bac0c490ef10a101de3a8812b117a145c0088023003e0064417885b00ee41148f7482f9f9e145c2c8889510ae22648f787d51fee4bac0c490ef108d00de2e685bb0d3e164c38a88a7104e231c46d8d1f10e6165c0c48d8f006e07f44204751876e12fc943812b0b224bac0c486d5909a230c46b905110d5165e46388db10e64144428446d99fa22b2095c12b0d9a224c2af85170b2e1f543e7846d203221ba236c7510d9a224c2af85170b2e1f6c3cd812b0b26223436a846d105e225444c8be9108d20be69d84ad267a20bc82b893b17d220da417c88917d2221a36ac12b06fe073c45e88a5109e062499e81fb01ca34ec36a446d8d9a224c2af85170b2e1f443a48593025610b42c0846d0d9a224c2c9842d0b02157c28b85970faa1f3c3e98f9d1f120ecc35a8e6f0d16137c0b183b11a7612b499e882e911b04ac2c98193095920f67658f5d1f9911b636688930af60dfc0e784f509ee148c7f181fb0cd2039423647518d9a224c2af85170b2e1f547fb90ef0d9a224c2af85170b2e1f543e7812b0ea2459c45247518d9a224c2af85170b2e1f543e7812b0ea24d0442747518d9a224c095855f0a2e165c3ea87cf06fe073c45e8189267a07ec0728d3b22ce1b56446883d08d7123c3d6412b876e12fc94388b90d9a224c2be837f0a2e22f48f787d51fee04ac8678189109a230c877886a825722f428b91ef0fa21d2424383b7097e4a1c2c980e5250611ac3348fe309ea142480988af07660ed436a81330256104a36ac4b51a52085a236c8bd115611ac23683dd1151171619b85c48d83083c8cc46bf8b160edc25f85791169154e2b58bcc8a27060c2c284bb0a2640743a28fb30f863eac1ee88b10af22a42264c08d1ded0f7e9cc9296806f143c24785990fb61e6c3e98f9d1de21f443a484c921361b5c36a80370a8214f436086bf0bbe1d447e2922d08d20f7c2a94d3785360df436685cd004634da69dc6cd06fe073c2e68023053634de19183569a63058c1d84d298a560ecc1da84110826024493e487f915e186443f4d1f918e1a4446d4cfd8d2222c266ec48f107533260fe81892069331e88b838c998b0ecc008802302e649aa656c18925d532a66ed8ca3055638ca639c0e71989318e1538c3c97d315ec5f44c498a524baa619c205269130ae93586b724f1298e5318cfd064e3372530ca611b5e36841538c4897cb091417b4bd3862e365a5e6c6991f3d2f2e0e48bc19f963b0a548c6c7112529d629284da912716440e7889294d315d45f44a6399fa341c1928dca84f309e48ab4a6194c20ac41558e0894c331cc1528c6294bf250c51a80e715a529766238c61055a323252dcfc903a928361649216941715f47ea4a058aee16923c7c35b06b2198a3bec5790b4918b63c7877c853318b414c45d78bae0fe46a54a039f4a059c88a491b8892036a48cc10d1769245e6388c47054a31823dfc7bf02aa1b6e102938482ab1efc53889bd02aa1b6c3f1d39509ee3ea236dc1551fde29540aa8917027e146c7e181cf0d8e15e42c5837b1d9a07dc27b84fd0b4e15744b58a7308e21f8c48c4155840225ac36d820702aa060c36386db040e29542bc858b097a148478491d90f2a246c4b38a729237073c449837f21be1c0c9bb863b204d1b6e1038a5504021c2453983670db625aa48cc3670306407c94687448f7f29c41ad87bf14111f2e1be938082ab064c19e81548f7f29547c189bc878f106420a83c71e8d05560aa81771a111cae0b390e88db7059c3b644ad86fe073c992900087e31cac2b143b18172158c77581d487531a5c4044335831207f47f8413f827e296c19a89bd0ff20ea406f92190cc60ec448b83f114c6298487c928914b90fc605c8c3d18721c3496e8a7487630ea448b87f924320ec40ff86da876348643df433594b61fe409f83f1095a26f419a87bf0af24a441d847bf83921d8c5384335866a12b21f8c13f07e212b67f78a0887e329545399147099d0ea699d87f90a5212b48cc87bf011a0ea40e18a91037507ce0c480f903e504fe09f8a5a866b0cd452a413f937a1fe429387cb14aa297c4b5813f14ce4cec06f891701720d8428f901114e6246450492e503920da4345937d07e104fe3e58a5512d61fe452f852720a229c42bc90111e0229cc06f8917017204fc504891986ce0dec61947cb94b626f44b587cb06f229cc293901521a629c23e5c9bd12d6149c80a87f912321f2c50686db0e1a280a3e5c527202a1fe40e48a050f96280c386866314c64b7448d84ad2676360453581691dde1a4466984311f62362a3e5ca050a4e40543fc8a0b0e1a198c53192dd0f95282e3fc810901be28140ef8c3d017240e452e4a058a4e40545384a03a332245a48cca030a4e405448c890514164cec8288a04923307243b18527202a2464812933b0e8a43bc5344a038a4e40543fc810901be1b6c8408a6101720dac1b78c328db7042406f8a0b0db6280c331928f187114ee7fc87c70a76450a532c7c30f7215a24ddc0e7091a0f740c090eb203d24d62bb92ac877b12941de47efa3ce13920f4c1e9030a3fe2308c7ef0c211f8e1ee8a648f970424805473d801e1d8485441e58392)) (q (ReplayFast.packedGroup 6 0x2aba41ace031d66094c6084833868a298a217c42f19323a8c2198ea6885f10bc7558431194510be2178435193520be0958214905b29fc2498924853317ac352405580aa026c14c4827922e209c6d682a71b3d209e15882ab1c0d1f8e9da934c87830fe41e040618a12018207bc6cd01ed08660179128800300bc0004039807208623dec0810b291eee01c939a8f7308249a345e7856242ea1e1c5e707851e5e154925485870b0c79b4763840e1f8a3a8c6331fb1178e2f18d4a8e8319fc8f046d58ace46e2267c6d3099d1afe93b80188d7702bc98c46af89ea4c1a346c28125410f362bd83cc8ce715d4987466b809205ca1e1c039078518ee14281b5050d06fe05c856f1f123e748ca81d50a82058c0df462783924cfa2e6c189244203b22e1c18503c916b601d911e8b43485c9ce42198bce46ac10c459f8bc23aea2cbc34f0c75160e1148bdf1b8a094c6ca455f85660ad46134527849e19aa289c32506523772265c57b0995143e3398e62897f371c15a8c46896312c45f38de704b637da258c4b1049e094460144b197ea094c72344878962121c83d44b18b5a3652243c249049a391a125cc0904963732240c3311b7511b69078ce0886f121c49b43b78bc248da1d5ce5719360ad47554303864a35920c8c5b9210505d680985091fc5048633c81890702041424081fb0a0a42ba083c50f0f7901de0bd802503163c1a01bc30320b5006601b886b00323e0c450401980ee21ac00c87ff0faa1f3c3e98f890ace145c01b81c902420ecc97886b524f6149481b84de803300644644077806e048443580190392041c03b919b119a1d8c468407780ee212a083c3730d9a22f401b812110d6006436a83b3109a147c0c088c90ffe46443ea868b0b061f3c7fb8163107a138427a85230af61c1c45788ab21f622e200cc5cd024216ec350812111ae22f401b8175075600640f0801f1bd2041c34881910e1a31cc41d4191917a00dc0ba83ab0d2200640f0801f1bd2041c293858b0b9a170c3578191041a32c4073883a82eb0ecc93c803710d6072409080110b9a008c0ba820d076e23143b188c70d9a1c341b992b525721534258817b0646444466a8d6b06ae0cdc8788d32876f21ac45e80370242161425d8511076e0f740c287c30f7229421dbc511039241e44584175876649e4008802302ea0edc424846d115a05a43dd8cd5041e20d21dbc3b324f249ec1d588d700220ecc93c802302ea3a04426818102d2424c68783f91a290eae1d9927911850dc628884bb0b0a0f74532412b8af216ac3be85290421048643580371f060d6c4504077a2e6214201bc037024201dc43c812b10c6212c1da88bf02d20edc25f9287116e147c7e687471f120d74937888a825700dc09080771096060c466905310c501de43c8121025605fc27b81cf0d7e01dc93d886b11864124426412b90f2073c35f812b06f234dc1b0412b90f2073c35f81210b224bac28685270a4204ac1b88fa91d9a229444c88a706c642221b8c205040e20cc42388a51132224487a8856825721e42c892eb0a42149c0e786bf024222f409582050b42167c1b8884f118a236c289886e86e3048443c81cf0d7e22f42cb837b07560dc4456885920a221221d5c3671d3d0dc6246883a82573fc443c412190f216440c4812b189221e47f780370256234443c81ff113a062445e83b7097e07f4431883906e2233494388b7091202e41bd835d219e222c072830702421d043cb896686e300dc43c81ff113a04ac77388d0825721e401b837f20e6232201bc879006e07fc095423583061f0a095c12b0962408c095c437040604ac11a83ab0b2622f42e185bb0626189c43f84b719ba3aa211ac3b506e20d6411a90cf09ee01da11ac3b50256004400c8437040602541b881cf0b76157c1758235073a08e4141455f876600442e6802325e20c8c0b983570a96138211ac011003202542e185bb0c4e08d43f8887b108647ac41644379f5213dc21b83b500ed10de1ad85cd0b761a7c008802306460cfc76783590472298a095c437025612c61ad927a886f408c095c3b50a4601de1d98011004605cc97884de806f21e42c8812b006e01dc4538437108e0ed445281cf0a2e164c1d988571f4a3eec3ea83630f9e3fdc80084f7107901de2c9812b006e073c03b88730ffe1f6c3cd84b1070e0d8c2af84f72001157e43987ff10a21f547fb87cf0a2e0ecc41e4077806e0ed4095859100ee148c656855f0fa247c43ff886e8abf3ecc2c892eb02fe3eac437915f109d12c62c8843680ef00dc095859100ee10de0c4852525d501de01b83b500ee3b9c45843b58afa2a4203bc8bd0916488c3e883dd0a2e164c0e7837b200205fc1b3928c806f01dc01b88930d762a447f9889922a6229203bc03711261aec548812b11b6347c81640378abe04ac0e78593117a01dc2c0842d006e0ed421b8ee710dd10de0be8ee711890ed645e81cf0256157c03b85930b0210b401b8899114a0ebe35e915280ef01dc27b81cf0b2622f41db84bf250e0ebc44a889906f60d74800833514aa14ac4198bdd11210ebe1db84bf250e01dc2af812b117a0ebc1da8fcf10b50ed645e8487076e12fc94384f709ea073c2c98591076a0d9c1bd8ff120024cc40fe852b096239f21d7c3b7097e4a1c3698517075e209c46388bb10e6107c24391ef0fa2) (ReplayFast.packedGroup 6 0x31541298c769b77006c00680e09a93352466d4db5897a4e426d9c2311e3200fc0a44daf9c260acc7194d4b9b5235346dc4bcd9a962f326d2c015001205ea6d0c0491081366e71b8dbb056639a26cbc0071aed36060038a590f162cf49a5915c979b2f346d64d71808601145314d4f8a4a35ba043cf1926f2021a3c5c00715d61e2c6af4c2d80760382575c0071a9d1e2e1528d2e8abf1e2c2af8d2f056230e23c5cd210f1630b2420c84115d535be2be908d0fde282a6b3c57d09c131ae7088c6b056a38c260ecc1d054e0abc67b4c1d983a0aa46114847a592210e42388429aa31fbc7ea4d4d854a0aa46ed4d1d854a0ac46364c5d9a3a36e2575caeb1887310c15b8d9a9887310c1568c5c9a9749cc6cf82a91b8d35265d382a919bd3516159922a9a7b4a646e64d3b8566346269bc2b3191934a66d68cf1064a38da693c01b001a036268fc39d074a393268ece13055631f268ace611a1f0adc63e4cfd8016480a66ec0a51ee531466288db9054e36a266cc1ab196300f40b94b81856a2e02656c13501b112fe25f8dac98e70ad46e34c49865633c41528ce898833a74684832b1b99300e2fc914a97eb393471182a505520a9c6e68e992306324a5f3c26320092f761568cf6979b49c47034ba799d6339c1598cd896f702dc3e04a5b82ce147c52d405980b23bfa5bcc301241a0acc1588ca296ef2254836919296eb2dd41d283a31abd2dd66c683a11cc12dce1b986231e5e1ab488e46758cea1ab4799459b9f0a166a364c6c90cfe1c1a5b8c01b1acd2dbe28b86b496db17ac20b40878412021c0dd4b6b9c8e09546e24b698af644aa5a5c20901160c6c89c82830bde0a2a3cec4210f39022619b808903752c8e3e98562961b083c9a44af98d9a0d5a575c8411b6a383c1558c78955b479c78c4a658ad61af483847a38bbe231c3d1864c94b34ea49d34a579a3a349c1988d229483056c0bd4a3f94ba0abc15b8d9e9307028c7b9493789f6449a48bce4b1b5a0c9c71b48db8e363b6a46bc5732159234693c8f991ebd23361cf839d1ac5231e2ef8033077d09ce2fa82cd17b6111c1668f1f1e2e09cc20c48c58bb6096475d461384a600a430948bf800e30e46a782ab1a5d22f62bd84fe917715ec84548b980323fa433d48b78bea0b543a648b58ace46cc0ea48b3a39a05da458c33f07591b2e36486cb1f7a470a457ce7f074a35ba456c3f90f7522ae29091cc90b7216c31448a99ff2450a452c00921c122660b6816712e5225600590cc91271b1438d419580d6065223cc67908f122460b589c4911b05ac34b8d06911717b42f58fd49113458c3a948018ace2002443c201247921fe2908f6490c714947b2484d87da1eea424d2b70421106e2fa841a8fdb022c18a828c8fcb07bc3d2c13304291a7e3488ac08b5f2c545d684c7174d101e2a884bd0a8e440c78f840708b9128e37590c488a31b9c38943d38ece11841484069898212f42f586e50d3d00064248b4b00021304261802716f22dbc2288b0d0652218a013c4c1097a461a000c06916d621245a58551098212f42a38aeb004e064c2d78b750946096c1e982d515f22ddc08b800116e2440c78f845d0952461c49d869716f1000621a80008b5f21245a58b6f15d601a45b58551097a151c2f7885704ee21cc5bc8231200a3cc4973800915f20b545b8845f161a2ddc21a84c71482093c92f8b68804f21245a58b6f15d601a45b58551097a151c2d785ef10ae09dc4398b790462401479892e7004e2be415182d516e2117c586811716ee10d44c187e90f4e059c39b80c88b5f21245a58aeb00d22dac5ba825b07a62be408b84a305460b545bb85d5109a2dc41fc904b086a1e943f687e50b5e186a426c8491696154425e84c30a8e440c78f804d08ba05e42548b0d11d605ac49d44a396ea0f4c4248b4b15d613e4277908d16e2105c1fc884d10724b8c5bc84a3161921365b88af900d22dac2a8854716ee117c15a8a5689472bac4248b4b16de42345b883f900d22dac12d84bd098e175c51f879f04be21321e9c06916d62bac12d884916962dbc02282d307a608c4425823909ca423412f8b0d0ba62de45b88b690bae1804251861a90f717bc02282d3047121ce13b915490df12f427c84ef082e10642249102874f12f426183f280d321245a582c910922d2c0349217109221bc5a5406990922d2c5bc8069074e21be1378b6e874f21249bc8b4a80d321245a58b6f00d22dd42f792c080d32c344248b4b16de09bc78b8b71098e21bc57584f909fa13bc30b83f9082e01a40de83a710e6485457c4873897a29642a88547016621cc5568459028e0c72439c0bd139d01a627c84ef10de185c20b8aeb16e20fe42a884bd0a8e01a4591813b028e2be45b9845908622ab2437c8491696467c42482c91695218e1918b6c828b051409c82da90b717b420943d3897a0f4a228c4bd098606c4228421987f2086242cc37b06ad215e26084bd0531214609d8216909b252c5b44849897a21244268b7890930c9c42443d387da0fe41fd8b7107a62dca427c051022201ca426c6a30dca2dea425c043226d20e6375883890932cac5b6410f89de4b3a02ac10f00a9211e9a78db3054e387a421d34f1c91210642082b1056a0a9c6d24841907a31341528c68907b0aa41598c4090770ac415a8b5c907317c48354837892e))) (q (q (ReplayFast.packedGroup 6 0xfc60e7837b1c110ec62b183b107e238dc3e981630a820ee47ce93570dad38de05c8ec10ac5384634489909c1f3edc2b14e09a6ee0402495cefd125503f60b7817101f9381e1ae8340838f15340e3936c83e707f40f94b3b809a1052598c3c909bd2c36110822305ed055608487bf060e0552498c0192381206e05e893087130d9c7ff881b0711262e7b7835691df13dc558446b91de262c235896c95bb110406f4adb8afe3f6a354c49d0d5105561b381550712235440dc7910a82206a565c72502a92ad6082938c8e7703f49c640e98e7603a23d7c221043e0a0a266c7af09992ac60e7837b20012abe32c924a955b1d2c3c94a9f840241da548c5f3082929ae7698322948b0c540c848938dce1c6a382c70511261c1a328cffb0ca2409a515c37f1db528a686f837f0a12433a502c37f039e0d5a226c441089a15724c8c67900323ef24c7c16d235d24de76488de918712ac50248c18b0a147c879848d07ba1d143a491df046917e61b3900c8333066449b85f909ba28a22fcc22b1f062a6a29cc37f07bd066653588d3131e2644515853915ba0d9c36986db06ba066449d93430f7d14e653588c31182264451585790da608ac362870921be0dfc29c85090e060d748158a450caa433c3df80a90bf20ba453cc33d179929ae4698f8314512126424916a949b14cc99f4a45839e1b1c1bd93770af22a44384853901ee19543784a2b931e469c56a440b820a102a4c8c98f15b626360c1905291a708ac54d47c787863a8a2c3c1e10422133a115c9e706b61f1c2c381ff04562b042b888d3127602e42b187d31f124d6c51448d38456161c10486a315820d643c788b125de362a3e3c7c70b0e486456a48838a3641ba3e3c7c715b6161c0ff88d28f8f2b543868adb04561e3c1ac86a3158245349778eb686ef0ddc9c345878b0e279a3b1c009272d161e2c3822b15821f1c1038763110624ec05c8adb06b22b0433180df229a30e2441c7710f8f0d6c4418a2915b624ec1158ac1017229342c3822b0e1a0d643e348d3945628a2441ca29149a161c38688829163453456d48838b0e083c18b837311611f1e560866301be4534651458793ce0d6c2c387c71319161e2c381cf04562b048d0893b15aa059c1d845878b0e263a3a5cf9d1f1239ba2c3c88315a90ae618282b8845729ac4698a6b126e26443fc8577256a28a47d484f702fe3ff42d3893b093a2b741158ab50b0e263c565874b07ba43cc5228745162e2cc2535c35b13ce24dc4c88577256a2932533c5730c4e1a4c892499186b6279c49b8207041a2642526cadb1457420456e4a0390b610624c8c98f1452401c56d493787de2b5246ac0b7060e3ffa3d6c1171ab10fbe1f789e681df033421281d301de2a7a1f7c3ef126e26442c98a291fde0cd41bd9399127603940828a9b14061eb4533835d11a9280e2478aca8a7f14fc99f49ff855a39823efc4610fbd264649b89ff153524de1ad88d5a6662b6a469c1ff1451220e7d285671106059c3ea8ff714f1220e51593531405201e066905e8fbb4ccc4f447c7a66626423d9c35d14d51afe1b38519070e1afc7f943ef8b260fbc4c7937f13cd1c9605b81d48d7f14cc8914619a026142486f45c58d9a14e229dc53b1e4914e60e7859106fe437c49b8eda89c70244146439986d21af47d141dd9496191452140cb8aea083c87c8b0d25024cec70381dd0a720e6455e8ac909c6032c52686191d220d6496e40cb8196083c87c839903ba1a4c4cd8b0d159244fc3fe8f9d06b246f453944e3841e0e7c0ef40cb862e083c99d9281161a15d429c85cd0d7e14842e283370116061c3f684e30ac21ecc79080cb1855138e8f390ec87330774107933b0cce12941cc8ab10a3641bc4f1439983ba083c99d8521161a077c33386bf25021734271856f083e1c9428d83988e4b083c99d8b0d03ba138c35dc56f0a871a4c82a44e3955e146c83789da8733274434986bd0b0e41bc8698f7f09c6260440b85430732072450f45398aea1484899888b11a111a61aa83530d7615720eec20f0aea4cec2909281161a43e43338483094a173470386bf15ce2aec5638ad111a623542c3851b07ba107c3ee8a3313e61c944cc85390cd20c5c1b781dd08d2039417e829b053e1efc3d9862914962ab430c935c8f67171419b8c77030e1bd60b8807683bb083c94085750cce129456890f915ce120c99d8abb161a2b1c70388d311aa161c28d83dd0fba28cc4f98725133207243d887b31f121f3c4418a4b18ee0d640b181dd0f7d14e620f83dd0a36161c88686f50f6614e43e787c7110605fc2e28a4a8fbb083c9c2472582ce06040e48ec30e8a1d1c39292c70e921f0c7c488070d1e3fd459d81dd0fba1ae22e6c5bd25ee23421ccc5cd07324a12703c52125a64d7c46848998aee13fa1e1d13d0785224644c88911291380e1578c049bf733c472583291c6d29763638858947f28fc70f8a5d0556371a6fbcdbb23f537167318ddd04aa304262ac4bd238a4a2a5b1cc551cd92d561958e3e96a72c245a9832916c12c2e5aa8b0b06522d8a1ebc5b907ad31de1048337221131d66c7832b19ad31566e683271d392ee690091fe964b2ee462a8c7518ee37145924df199420ca46414de99b1a30f46aa87751afd379e004801301c1184e1fc86129b9737348a08c08985b02946164dc59772) (ReplayFast.packedGroup 6 0x5d6213859101020e0c10b83e3252e0394082846b095a1b3430c81750dce0ba41778d8112d511ae23583e3884e1ffc3ed879b12ce0f8a201c4030c410f8e7c1835d07c5109e040899287c702041c183e3095a2674999899687c725741e8d33312c107b61838fc0832b44bc1e886f082ab144434884cc8207081430c4081810245fc0cc40819f060f8c2ba81951fca05540f6890b144602040818ff2810302040f68879084d0f8e0f685210aea12841f184e906ce19bc834882289433e0c04081ed10ee21e43e54427884e28d20aac081032a48bc0f686d309421b8c0aa84e912151b8e1ae80808cdf287c1c3851b222d1286040852103da0f8c384920700323e0c213c8770f950f8e7c18a3483db13740cac081070615d40ca81ed10921c241f188cd02ce109a0f6c4a10aea06548c4808107c607b448881670a3e2b244a180b911120752250c575032a46241f188eb01021b4c2ba81ed0942266a0f6c7090b8906560ca81ed02ce0f8c33784279222109a337c08107c61cf466287ca884f147c51a8ac903922f020cac6db03da0f8c39e842712220652213c081198a3b820cac167159206544a141ed919a1b6c1f1873d010233142908575097a1b8c38486c52022169478484b311a21a6c33786ff0e06141481381ed03de109a371c99b01021b4c47584a186ba05521f1c4a107c624441c1852101023acc3b68a34894323341f1c3830102128419e870907c630cc4758cc502ce34243b08ea289430f8c61988eb18660f8c488894287c7020466285210aea12f42c58383021212843fc8ed9094e41848e48a4f078a084484288950ec21a6c3718457238a108c85885d107c6182420844a1821202042908383118e08447598fbf094223367c1895e918f0e0c19e88c71231128648884a1119a1e541c6810d15a6230455e49198a4215d42d280810da612f4943835d08824e943df48cd89421d4c0b381d4894314842ba84a0918f02042ba84bd039e1b1c27f88c706ba020408486d30f7e0c1c56548c781021b1c1c1833d02121b4c29085750b164cbc1ae87bf016e39ac7608c3090070e1c4018eca808f011c48d44678aa2119a462c39b1199218e156923e907b310c15a883c8d5f049488f43c18bb20f022d0d3790b41018627e80608ce71b3450242c5858a3372313c02d1189179e21a88c68b5b048c2d645cd8bb6179a2cac22b138915262928e3e816b00a405a443b8ade10ea248c52b270511be281849088cf152423740e39096038a11ac51f046911962f893b0853b15cc31340818706119414e84670102133e9d18a328103020477e446588ca0a7423386af2676133c50f8e7d144e02042ca8a2307063c04787808b0ff61ff434987490e96235c20f937102c6039418c8673029111963578081053a11922cac4cf245e242a233c6af053a0e0c0ef8b0d0e251196267890a853b1abc1c181df1dc61c4a040c3830d5e077c3898ee31f06020451941bf98264d440888918820711944b340819dea0e0c35781df0e260424267846709ba0204777816f0aea4a44027837d14d2199c241852110ee289c51181bf01721a4c55687930ffa43949b890590d663d5c26b829d26de185c96d408183be1c4c26e8a690cce15d429084b30b9a3c0433c8f330a121414355912d1dca3d940b780250102040c2ca44678d5e0e0c0ef871306fa137429086af1f7e1fe41c181df0e26133c33384830aea287c5138f0f07ba1a4c3fd87fd11ae1d247ce81630a623d7c43184670cd21b2277ac3830d5e077c3898ee30d5e133c77a4f0f943e146c80c4f01867618ac96f4eff8d06218a77cc0a307952b2e1c687930f2a3e243e78acb22023b2a3b6c5750a4212843af8ec882ab0d9c9b4815488cb1e4c2a0846481e3074c21280f08d5f3be410086af1dfd13a61b4876d070e3e040b1879509d23d7c3e790208d5f1abc77c82011f063b9c51a46af9df208043578eff9f0628ca357cf831df2080477f851b143e082c48583830d5e3bbc3498f8302c606ac0d688d70f261ff41c6905920ae1acc180811b023a27f45048617051a0b4c5dd46af9f063be41008eff0a36287c349887714d214841c1837d1dde1abc0d581ad1f221b2c74e85050e82478a357c5a30aea013c534858b06fa3bbc0b781ad1d1a135c7b083610d5e3c0c14e4eff9f063be410086930416242c2b9857507061ad481e87fd0c863e247ce88d72076058c2a08f5f10c646540ed86ab0d063e4451180b31d9e168c8874efd9f062432777c575009e29a42c58f5f10c64bdc35586831e063bba77ccef91dfa26642fc8ae69dfb2634773899a985742346154ef987063be477182109df30814586cef90aea0e0c58681d111561a2c4cc818302ce410a77ccf831deb26344af4eef8e3a3b3a1c0c3810d953bae85883f09dc713740e78b0c9dc31c2475146d9839e1b62586d1d71d9d1d5607c8b0d0ea93b5678480f69d9f0df47b78af89d9b222c3104ec18b46322275dc311029922662fd932887cf22641f3871c9d67404438488c30421391e8e291e705b52ab65569056883f107c7234ea387024a52365c6cb20553a06558818d0a1213dc2568f910afa1b948e647c986321f225e0c571178139f610593009cdf355c6b083271a41391e24290c69c7f05c4265429d8e3a009414e8af89c133e247ce8f8d2329065655e80b90329)) (q (ReplayFast.packedGroup 6 0x10ec564829d0eb220643a785730cce120c0658fbf03c22b4c52f869309d61b5a406c0cb016e250a21dc64508751ec61c6899b03fe28d2298c181039245c440841c78f6214c40e3880d14de0dac0408ef2901b0d643d847ed8a4a3bfc7ef47c183921db4812874f1eed1ec6298879b80462a82199c329066514c61e485308edb0dac4124757897a3be23a3d3a312491bfe01189248dc7008c4bb4531838e1b8c37f85312102071a37fc1c70dfe1b8a39ed03f04551bfe1ac8a728df30f7429b46f58a3622a2371c38d0046420455344e788de070a0e3c1c706b6139a2abc6d306be1efa273c4e7038d12b699a90d8838f071c2ab84ac8d732634570462b82ee1a8c19f888c8aaf2634298c35914e112b625681c68a1305a468344ad895a008c8698aa6895b008c4c68aaa838f071c1e484ad0a1207fc1af8a068a13071c273c02306ba2952256c1c707920d744b444498046285a1e4c6d306ba1efa1c6c0231551071e01181c714aa0e344b481ff140d0e360e38a71071a1374504438d804629544b68957040e220c09f41c7838e0d640118aa3113628544ba889d154a0cd455a938d0d2645fc83789231526039483e8a9909ce146c40680fd14fa1d248e493051511071e0e383590683008c26e8a16838f0d640e341d5a2fe08aa0e3c02312b21b6c1bd81cf11c6008c4bc857312f641bc8bf86930a3625cc7bf896f0aea475c40b898b0eae155c367887f02c607542ba8023016602e44b884a7201102062b98f9280473e0c01191a7038e0204516802302ce064c0408383156205fc8ed87471de229447408198838f008c0b381c701020e0c39581990afa0c244888a308613064c55884f702fe06348d291cc838f071c39e41ed831a072c80041c786ba071c011818322be3e0c011819301020e0c256898d145d071e1ae81c7234e008a0e3c0810046071c4888ae4838f26340114175862a085201bd1d51a79008e29887ff0fa23c3476485310ffe1f6c3cd89670a6207b428b87ff0faa1f3c35c86170d6a1a2c01186c70fb61e6c1c38363006e1f4c7788f890ace05d452881990a4a282c0e383b326ee0d746b78a351412415c48584490fd9008e29887ff0fb61e6c0f6838706c61f543e787d31f12159c28b808107060e34366885f09ea1aac35a868b26a6071c767937706463af401184df1fc21c6c76d86cb0cf20f242fd9229095e34441958dd4806f00dc7e78530806f14c43ff87d11e1a3b240f6853107060c2439e8341006e27f2184c35d03da14c43ff830907060cec3ea87cf0fa63e242b3851702ea02041c6885f0a121aac35c86b50c561a2c0468ef71d7a3b3c27a81c726a50e369998a36861314c41c1833b03da020410a8d7b0ffe1f6c3cd838d0dc60c24482803712051b8e1c1835d0e351586045908f0dea4422224c6c506fa4a54372858f06ba15f429284bd01160c545058fdf009606b40b791c10ac2054422489828c7739041928db88a6302040f68f83145907b62988fcf0a6205d419a836703da02047d185410a66235449e41ed866a0d9c040837b0de60e0c1c38fa30f221e4c2a085330d7a3ecc7c486f903b619a431d81ed06ba0a6c18786e30e2a24fc17c8e7f022e09a460546e386f60d7418787151c9d18ee379808107060cec73f8e070e2914c60ba85310dc618ec3b6933d0ffe1f4c77882a30e7a29443d8893a8c771db431d87ff0faa1f3c28b8335107e411c35a893b0d161bfa3b6c7ff0fb61e6c82b46e382ea1b8c3b6933d010224f23b6c1750a621b8c15180b70e7a1ec43e081988e7b0e0c1b0453182ea14c439e876d0f621f2e0be81988f630dec0e786cd26ee2ad400c8ea30dca1bfa3b6c3830102217c35584f5271a0cd40e787ff0fb61e6c3ea87cf0a2e3b3c75e876d0d6a1a2c30384df21fa47b43d887b3a66629c23d8c383039e0dec3669377156a00641c683010e361b2c2f988988edb0e0c040885f0d56073c7678ebd0eda1ffc3ea87cf0a2e4bbc35a476d8706020442f86ab21fa13d43ff87d50f9e145c35a868b09be0ee471b9333158d1cf63ff87d50f9e145c31d835d111e1ad434586ff22fe1eca37fcab500324e34292857d01fa3f7a31dc3350ffe1f543e785170dfe1cf431d901912891cf699988d88dff1ffc3ea87cf0a2e1ad4349807915bd18ee9c68ab500321ffc3ea87cf0a2e149407e90211fc2137c56483b91c6d14c60ba8335010224f40e78081070614c4536835d0c76217c7678ae10ffa45fc35585730d2638240cc8ebd21fa2b0a298c081271a039455a801914de233c567835d22fe2b9456c85730d2603f437f86b50ff61ff43a48f9d1c1214c4564939323922ae237fc5730102139c28d8ab923922b2470487b1260918ee1bd81cf0d9a4ddc55a8019271a06247f8838306ba217c767871b09ea1aac3658a2b1d7a0ba417986ff045a18ec30b861f226617b435c84df15651bfe1c1833b263a3932371c08115c519be910936089d302dc40d44a181be15ec735446b835a2212213c60907c7222c31141ed810229b20bac175070602040f6821300fa257a0f6c1ed1f9e109a1c4c619026228a20f6c0810706264c3ff87d50f9e266c7408079033105d60ba8fcf01020f8c4b488e9016e0c1c7f98533071105d60ba81ed0ffe1f443ed8f0d0f3624dc1f18ec920ae255a0f6c3e3010225a447481ed12b9) (ReplayFast.packedGroup 6 0x6240fd41b79542008c4f640c191622b0204dc09b021603020d3c1b7034e142a39acf2111763c7a397c49b0c411cae85881fa8bc73c6c2f146a9937626aa064c6a909e6481a062c0c50006032236ac02900e519ae2f08f15076d19161fc86448227192c39a809d055e031a075c051022603aa018c031231a48d2018c0311e89001631791650009197617888b88c4f06d410b402d805a495c3134645805e176442791a9249d169e2d3863f892a20da21bc4371265186e300861b0f9a0012305c5f5059a2f6a218c033023610c48a280c8877f00cc78e83be8b4f24b449940c18baa10d4060455b8cba156c54840bf8e5e02fa2d0c8fd13a201ac4a8431d85460c722c1c56f1efd158647b80e7138514c64de89db0c8a27ca0eacae103aa29b2275c2b5199513a62dc85c70cbd138e6a98d61054e30ea232c0230ae215cc546443b80fa2862212cd49174e0a945ee4309800e334a0eac645158502060ea835b01010ae615a8c30838f093c6cc4081838e02040ea82b902ce0c24212898d0a3e3ebc51744259462401c57243098102071c0ea82b9039e10948d081c705460754040816703260c2421d80b708ca0e7486a8cd71e9630f2232cd091926225486d443ba1a624fa212c1c703aa02040b38193074a0e7c86a9017199e19ac0b98d2500860ac46184309931a2b9215cc2b904560d6c0c9862a85730d6c15185750a4245bc61584bd05720e9433384830b160a8c80b8d25054a0acc1588d471d1630c41aa83531ea6198a15cc5750a4245bc1518c2b0196162c2d48f2d1b9a0e8424190d717ea0ac41aa84a1192507560e3808100460754552802302ce0a8c1b0872b153215f4011843b061228520eac1d505460d842bc86c702ce064c19e838d084a4adc68481770a4230ac0ef8f2d1e12230c6e68205028e050c46882290c160ae2212c38d084a075221dc36b0a61109615183610dce1b940c9833d0af2162c363816700461cac0cc84bd0a4230ac7ef91cf1faa22ac44a815902b636d404b8a3f0c7e4b6436d8667084a245c2138a5b142d109e1588c72884b12f418a82dd02820ae421385828573008c3e089f883ab064c19e82b903aa0d2e395819883ab162c15183610d8e148461584a103aa324c6e682b11c9907561518c2b06c21b1c290858b0942209c1a984bd0af20d341a381c503aa064c37286e71fbe3f54455804b02b20d2c108855e869712f40fd810505d62ddc1418a4f0c8d0ae60c9833d05460d842c586c700461cac0cc852109420ae464980b712490ae615183610a421b1c2c584a1185615e40c986e50dce3f7c7ea88ab147e05640ad82df068e36d48678211104610f42d341d583260ce40b3802303aa08a448780b7030648448ed41d585464d5418e8cf126f236b20aac5b11e3201240dd408183aa0d6c21d815503aa0ae404081ff08ca10948bf822b0a4a08240e382a306de0d2c3f785a10a96153463b874d0b7216ec75e932d09d50d2e0e381d5057210ec0aa808103fe11948bf822b06960dbc27184e9073e0e6c2b0836b1c4a0b141a68d0a89d3075415c843b02aa02041b784e8869710ec0aa81d5057202040ff846522fe08ac27184bd038e0a8c2bd87ef069613a41cf839b0ac20dac6e78e4f174a3894159835506a63d4c750456186d63252274c20909d1109684088ca86972fa42a4857b097a08241c78395068a0d241a58d3d16c605bc97b80770ac21094581855c89c710ec0aa81d5057202040ff8465038e02f427190811589138e21d815503aa0ae404081ff08ca071c151857b0fde138c1cf838f06d6373c1588e4289c7082427184e98e224e2a271c0b3072a0d1c1c88e4d05623142232c155145902064ca808106d61dc44ae42b983aa0d6c0aa843b038e138c36a8155101a075415c81ff145d0ae621d86bd02aa071c27184e90546037c40681d50eb624241518a210d2619147c588150efe119419b89fb04520ae2232cc9108ca3232271c15508761db449f808106d620340aa876d09c624fa3b6c80d03aa055421d81c7102607fc3b68a2e9027071c406843b14ce138e0ea81550876071c151875b22fe08ac2bd87ef09c51d6e0ff81d489c71a4c837907d0a36204c50e87850f9e472435981630c2e0cbc11489fb066e0c4c27146d589d21b540e4875a8fdf149484687ef0345205e0b98d3c901b05544c9473d893e108499b84fe83ab1e6c0aac43b038e20341ad815503aa1cf477d822a8e7b1cf410682a301963d0461580df0cc6212239ed22f21021db44a041d583921cf4065899914ce23aa0aac15503aa4864290939512bd05560aa81d50546205c33188790546032c06f8f4103fe288c05e8645073e323240bc20d0ff2205c43cc1ff1465205e0ff8883143d055640b8154907f266432289848adb05b48b48d1a82ab08ac2b6816d02aa266240bc817107d21261d1855e907f0a8c33180cb11ca037c290857513322614322916f1919205e4af8999040e1fe44418980901b10ec0e3880d102e4e8c3714825989a0c9c64148238a42403c3d882a301be30ac37286e71037309c61d88bf064e0d346174817804624943b6c1c9204a1db43a78a4c902305748fd480d86821b8a3d8c023016e02f448f443b838e1ec421d8ae28ac3033478381870316201a275c3370ac110ee1c6899b03aa032c10692190a5220344a18ae7053a))))) (q (q (q (ReplayFast.packedGroup 6 0x23f44e882358d52278a0cec95111fa015c0ce83e11db23cb44e8851d0a4212f4369835d250e1efc21e830714161a2c663419d92a223f421d806b13c6279c2c283dd097608d43a2819c8877015c26543e180ae0f8429b83e10aee015c21d82110b52154e27a8f9088770f8402b843b1db228a451580e505de19cc4e491d711a625dc8288927152e2304540443b87c2015c21d85378cf20322265ced913a110ee1f080231162161c47e88b1004626ac02b80231db228a451580e50cd20bbc339843b23ae279a21dc02322ce1fec3a489e3231627421f0c3e107cf164c04089c887c3008c4fa80231dce27ca1c5c56b111d069e92882fc8233211c41340f19112254a02ec0230aa6253202bc38b00ae01742c98aa713921c24040405d80ae272402b811900ae1b4c3898a9f00ae2724369805701e2164c04086cd142e072480389770e8e4a2454d805d1516055c8ca8a950e9e1d4c78687cf0d264cac80c81e30a36039433c8edd14fd017629488a1034e15d42948f7d0b1601720d3c1850ff23efc53f86f5152901760d5805d097a43f427f85cf0d563dd438e405d8356162c25e90fd24d61704355805d034d0f3e5098023134d0256483802311e1016650780231345015e387870d0b2602044f989f500ae032c532822a80af1c342c980810e1e27cc34989f5073e0e941ca80f100ae254489f80590ffa276c7ce858280af27cc34986bd10d6219c02b89ab012a276c2b7880e812b219c435805713561fe445589d080b31fe4323805904561a8c3f940598ff215dc29084cb1ebe49ac43f8fbf012a44c402e867f00b10cbe403845a865b164c04042bd9a6635ac1958d2285132f3c6ae82591a41070e5e88c31021632ba0d4cbd10f5a30c20c3c2e3051103c61c585a1139216841c5859301021c241b080f1030e070c4bc851f02ce06a415e85a3040a28647618a5b0bf21d1215ec575097a162c9a486d9087506a60d4897883870e2c2d080f1030e04620d4c167067a05fa0c3c59301022a7c34740f18b4203c419e85a10b260204384838b154e16841c589250b42164c0408709153e14a407886cd0716162c0c385a30b3a06a40d686932512066425e8a691ebe49ac3f6887f25ee1aac9988a1703861d5c54592d30172055c54a83e10e6a20b46258c21064a32020e1c3db097a15248e483e714fe2a5428d848d0a6d061e1c585a10b26020454f8693251206642ba86670906285c0e481871516055c8ca8a950ea64a443e7915914fd061e29487f91f7e29fc54a851b0df103c62d0859301021c241c580f102322a9a0bfd2ab0d4605dc6834119931a25da078c5a10b260204384838b154e0e2c2d0859301021c241b0817f0b4616740e1892506c20af416782c90b26020454f85290d9a162c08c8a69113e285c19681631ebe49ac3f681c125ae44c42fb818b030e03c454580b925e50cb60e486930ae6235c0ec875d0ffa1d4c99587852276078c8a1832d06c6039454a831f06ae15648654119a5561a8c6038e8d023232420e1c925153e14a4366858b038629a444f8a1703920cbc0b18f5f24d6070496b91310bee062c0c380f10eae2a2c05c8c7117760474644432f8d2615cc46b81d90ffa1d4c35987850c2e0cbc113923b051a28f2078c3cf01e1070e95586a31c96301c08e8e8c82ff15cc2c98081153e14a40dd81c302c605fc36b82cf124a285c0e48bd103b230c408590b48daf14a40e1817f0376058c2b98925142e07245e881d91ab21d3c08890b681e303c401245a18b260e941cf870d0e1e02042d080cb04561a8c36b81770fe71c84532869312aa46dc6834721911a254a36bc0cb045606ec0b190a513e516862c9870d01021c3c1cf83a5072a27cc4fa86bd14ca22bc349822b0a421c844a8913f0ffa3e7436b856f13b61fe42d08bd08e4343fc1b589aa8db74e8c4d0468fa746285a2fccf0d016642f40728eba87171b6c347838b0706008c4d593a312a2147c01183650bf11b6e36d868f87161a541c586d307061c4c3478a9f0046254434990a71ee2279c48a85a08d1f1a3c1c546c382ee254444689e68d1f1a3c34ac023256226aa347c3830da60d843898a9f004617fc8eb829b0ce517fe4ed89512302279a2fcd3a11006058c34586911ebe279a2d9c02313e90e2e2fc84dd004626ac2fc8383274622c4384802313ea22c41ae87bf03cf0da4011838310d2219437f830720ae0e2c7828fa30b661e4434786950d8617fc0f3872101ce1fca465c37d15f117e63b688b10e12008c2fc89f4918f1db445dc02313ea3e844d548b1804627ca44dc0811292226c4e048ab8a3622a61b59178899b22a435e8691099a05a481489a09153272c76b8a18913b008c53289a691371a4c44cd13f0ade45f2447c56f1581133628886910ad61332445c023073223c2444c02313ee3e844d648839f2e220a442c8851775016e5e8805b1ae922167018bee910715ac7d64861886e24f21e0c02f0781197630782210cf21972427c84f10c112169148ab71586121456648798332279a427c02311351cfe0c6873e909313f40e046518cae194241bc67f254518b6316925a9047002400980d8878b0f147854815808a349c0b983cc85830294160915c8dff1bfc47e48138cfe47da406c2a301b11f060b090308dab014c36a477f8a96439a3b6c02312a11d6e0118a8a8e9b) (q (ReplayFast.packedGroup 6 0x401c4bb419b804625644c6816882ff04ac02e806b00ae05fc26e875b0892066c796815782ae0814259419b80464aac0cc8157033505fe19e817f0332077c2ba85c5042105fe01184c501e205fa0cdc1c900461bfc0cd8a7e82af008c37f815708f22a521b4c023217e25c21b2c06b0eb604aa1afc51106be42fc1ff898686bf256c0c984c50c550cb619e8a3e8303329c65e8325196d04ae0c0835b0256060402e806b00ae032c11586c106f20cb41de89db13a226ac97789e3069706141b8432d81961a8c1158177067e22344a8418180ae04ac0c0857900ba040c959833d135601ac0c289db046a25447dc89e6846b0d741e4857900ba1b3403580570b1612f479681df0a4235bc62a84a5028e11a4413412b825608d42ab8235025601ac02b83590f7e1a4c33185311d6e3a64351839d03bd08d609583c90303015c02e806b030207a611a89c88303186410085c5067a15d435186c2825704ac0c0806b0546037c47e805700d60a8c1ad81e882570a8c02e86cd00d6015c1b085790b8a04ac415882911e223dc1828365070a1e543e780791276148476a412b9392060402b82a306c201ac02e85790b8a04ac2418305065a02ec1be82051db619a421489e2865b015c02e82a300d60d842bc85c513550c1618388fc8417141427a8a02840b0df48ee41e79afe10d46c6419b8ad23bb48ca40f1898a008c44840e7804625bc85f805880bb164c040805d06b60174073806b00ae03c40658f4111f224049dd88ff11322372078c05d13ea0e644f9405d81ce01ac02b8205033601742bc92b3118e272202ec05700d6039c102819b01e201740ef820b13ea01ac2c98ee711350176351838b03ce017434989af27460d7a0f3c6db0659017602e919900fa0d2a02ec20b060a0172078c1e701e1066e47c88f1120223dc1b4888b11fe15e4095848303363e8c1c3893b0d8e1504299853d0f264c6c3d5868b24f22a0c378420581ce01ac02b86ff13ea4bd410281df07c20f7410281df14ca279a1f0c205201e13dc0e685790b56077c0e786c7021e4b648da86370de10f764e989dd209e27a21ccc38314ca1652196c949139a13342ca41e7899e23fa078c0f11395039e19680e706b201ac073805703ce077c1ad839d0a62198c74c41e781ce079c106822b24321a8c34b819c83cf0cb40f3435f82ee25548db8d1a83cf01ac2ff419d80ae363a0c0c06b13b5039e1f385b301ce06740c086d300ae077c10081e68303039c0c0819c8697008c4d1851b0a85060602b81df0402008c0c0419d804627d40738057033a417436981e782120d743df802303ce26aa0cec023033a3b9c4f441e98a620d2a0ceca650339039e0f4806b0b26039c44d80811399039e0f4810900d6015c2c980811382272c1ae8a5501be039a1a5c663261907a6011806b03d21db428f89f500461aec4ed41e9833a0d74011810900d6015c06f87bf13b6039e05d897e80d707a41af80230aee015c03585290b4a120c903893525663b6437f8a7f152a039c1a5435f83d2008c02b806b0aee221c49a8a1683d315dc02b806b0a5216942419207110e24d49598ed903d223dc4d089bf138615841a5c3dd0a3616240c2853a83d315dc02b806b0a52481c443893525663b6437f89ab13a2278c28d80e703d108d634a89f2830326ac4fa839913e501ae0c0805700d6465c102820f09563cb411a802303323bec4ac42358302015c0359197040a083c2558f2d128e25244a6819b046a25520cdc369263e01e20c0c05700d612ac796834b00ae01ac2558f2d118613d48cb8205041e3b641af88d3134226fc0b586970b1206040cd435f9f2222ea182c30511a606641e7839913d50c16828856b0d220c140c08f94860b268444e89ae846b015c0358553118506764588aa682d3286401189ac8193325474f811b1c9d01ae02b806b02d2481c27a914f02d201ac2bb8057093a16ac796822b06b603243348593046a02044a9819d12a908d61ad8234833b1af444190d082d306740b488ea833b05a40ce806b0aee015c76c830503be14841ce83a106b60e4c19686cd0e021c0c35686ab1d9a21fc452864706b230ac14692630fe22592182c169033a01ac02b822b02ee0c1436986910d4605b468d430586be081e19f86a322d205b4683416980d6081c1bc819d003215dc02b8ed90b1605a425e81df0a420e741d0835b07260c141f086cd23ca1c0438186ad0d563b3443f88a50c8e102c024883720da12b42ae440b851a498c3f8900712050f8602b835b0a3e0de476c8939125e24342c283dd0302059c8ed8bcb0e8a14bc3e14305860a26340ce430580d6015c0b481df07260d6c1d0839d0a42081c0ce85771db21b3438086ad0d563b3443f864706b214842c587bf1856128405b828d18e20c14525416980d60d6c035819d040e05a4115837900ae3b6482884bb0a3e24e4497890d0b0a0f740e4818109da3fb20b4c22b02d21b4c1afc35f16f61efa0b4c22b02d208d40bb86a30d2e335211ac22b073a05dc351888c840f0cb40cec95100d60d6c035843b033a23f44f183790d510676035843b13e623f402b8235040e077c1158a6513e901ae2bb805707c201ac24e92070b5620bc279840a80d7067401189770dfe015c76c83e1033a10f4035802306ba295405b91a2887b008c53f419d9392254402b819d1db2) (ReplayFast.packedGroup 6 0x16ec233921f01b215ec32f879c88cf0d6423c85c90b76124c2bd846689270d6400885c90b76199411c819d86b20f1c0ce83a307420eea23cc057087a21ac06d88c886230c441e34477886a2b02234c4251b3a0ca46d3419d86b20f1c2af83a50339119e32f8b44889336ac6db832919b510f643580231141108e2118f2b08ad10ee3728439a43a34d21e3c05714da26f40118a5506b61eca020c041078d10a614f8eea883f1e443cc87491fa6491a205ca89004627621ffc04f10a90fc64fc8023133d0f9e28b8cc687c7318c6aa43e1864e34921eec4eb182d0326064822b02ee1a8c39043db91ea4d6447943d1902a037a1e7c2af1c250f268468d50877b15ec9af43bb9a6a363415b8c3c8773041c4b043b58312446a1d8c57b034503ee07d8930875f26544ce876512c1041e8cd8106871b0e342d3893c87330584957438d8c7e2adc2498ac2870b37d4744825318010a665d88bab098e2c62144c04f010109560c8829884930a2412a8bc904b634b20e3c249070a48c40e3438b922623848cd890284930e145f1824917d50e165fe92311b710dde81390dc86eb2d6c58484c716c10dce2dc832286db27dc4d6853512a5080e101822a84ab0a2412b825517a9080e10180db266626e219acdc50bde20d2101d17f136904fe4c986b913d904860958517024214d499989f6825727c44a7917b13dd04864aa88a912a5047e99989f2820f013c8d383d081fb3d1c1f1841681e7145409540db82fa08aa064c22b009e05b48ad93531011013e10187cb01e60dcc011804f06ba295428b87ff0fa61f547c487cf06ea1c92027c06704060484033859306e61c6c86f86ab14561f2c0798203267a14e41bf81cf009e078401182ef15f20c8c75e801b001a43f48e582e901b603241b6878d0eee03f424a8a8a81fb38ac72b87e1193503ce033820306e64cf437f4067809e0dcc1c6404f8f96080c079852b039e164403380fd0d8e36d420e804f0afa159c2b1849501721f4c3d58439077234c426d404f840603cc3e580fd0afa013c1da86c703120dcc01183f102de472454540678f96080c07986f306e6008c08f80670afa013c1da810702de419c4924107823e1cea079c203156a03cc1b9810900460ddc07e85670b321f4c7c487d10e92080c1ae938d14aa039454a8a7f0a7e48b207ec6f306e6008c44f806681e7080c55a8203031200641c286c7020e0e143638019039e0dcc10185910ace008c07e8db501e6107448e8921244a1f443a48a772719047e19a8830820f003c01083f081fb03f449d86071f3503f619a820280cf0dcc011806726662aaa033c13f06e6080c0c485910046041c29281cf271a2ad4072801901fa413454b87ff091e1f443e987db0e921eac3a1838b1502472454680b921424c5c08f83db0772019c23b84170e82137a1c5c4bd083e48b4546841d0af643f4367855c820f0dcc0118aa7020e0fba09fc3730406008c09f8385114e03cc494438584060dcc0118335209a249a079c1cf031207f40e68f0701e614b4337413f86e6080c0118385027d041e35e8106870b0dcc1018023066a249c1d7893a86f3159c1d843778f5220821bac1631fba1ad21b9c1ff04050dc61719372802b002400a807686bf12e46c24203a34e008c4bb91a70405081e3178f13052d080e101835b040e0d7a1b4c4bd11790d9628b87ff0d163e1a1afd1ad13310d2e28b906e8407469c3b886e28207080c1ba8feb02064682182c02306090d0612d8644867f015c449420d86020832139c54f08cd08ee11583ce80c3140c030407780ee05ca0e2c6d1038908d61399102842310d43d1420f866e2d2a106c23b0a4d081e47591f5092e123c4c091611311063e18a818e840b26bc0118a1a83bf0e8c3f1419da41a2de46878b7483372de468a920c832f317468e8c50832b31b415b8da882ff285401189a882af48e450b413f866a24a2095c5651dd1040e2a684f70ea903c63a58b2281cf07840cb40cb800e363205ec0fb1fad01ae2918b3080bb324c72682b51d31015e073835b00ae01ac02e812b01ce02f407880cb04561b041bc813f077a040c9778a3315760d2c5684103817a039c06586a3020504fe09580e7017a032c351822b02ee0cfc44682068207039c065822b041e1a440ce40f1819608ac360837906be03c452183fc81e3083c19b8bd2817b039c1ad80bd06b2039a05ec15701ce04ac02b80f11e8208ac106805d00d6037c1b98103075a2c5c05e813f0f7e1a4c9618a38817b02f435192ef1875055e02e80e700ae03c4106812b1e8208ac1bc806b0d46055c77d8a2482af1a7c6c7410380ba015c07392b90d564af41b9820d255a15342a5839b22223af49bd40f180ba039c03580570b1603c479681df0a4215d41c986cd0e021c0c28286ab10fe0ddc44a84bd096618f42ae815b239a336479d8b6d0d4103c602e80e706f204ac02b822b01e20cfc0bb86a326a614244af40f182ee1a8c85f856c81cf05fc03580e700ae04ac02e8579256614a43be80f102ae0d92078c0e7068204aa073c17f0256017403580570336039c19e823481cf15e495b86cd033205dc078810301ce08141dd833d032a340a102c02306d228420cdc17f0af204ac02e806b00ae0f241ae85c5067a1ec406f8211186105fe095805d00ae05fc08180230d1e040c0cd8023154e))) (q (q (ReplayFast.packedGroup 6 0xd6402b8455088a460c147863906a60d547ec865f021e4d7c2118711223a113e1768203890e0a1402b8202884713ec2808f52851f460c01583a504960d6414790c5084635641ac83c71a4a0a946248e20884700ac02b84230d9a1c42211c01106b2212c02191830012115401583a50496007424e844e851f00ac1478422889f484c7a980130e39108e1d2901686eb2e0c40e8b0e851f460c004845300560e941258359078e0a3c24e8423097a0004425822b054a0dd2211c0110c6a002422a8453089e0d6400e842301460d3c0e884b1008601dc90944b1a306298a24ec35916520f1a147c35909d2474a015c35909d2474c004849d00560a3c5b18c41069e0d441a6884b16fa3d4a23dc55d09fe163c33d428f893a092c1ac83c7032e069e1a68b628057002424e8359078e092c147819708a6111422784550962010c42584b307623f54836817309e213cc27a815d0056071495c83ad0d5e11ec0d344b386b247ec0bb8d27041219b2258c359078e0a3c0cb806f0456143c1528ddd1ba6131c670449d84960d642748009078e42341619183116e077421ec22b0a1e10f41538ca51932131c612443d9c6a33b42638e2887c70f8c6b142b980022e1c1538b0084970e8c21e420f993e375c1558e2e83bb15ec8e984e083534d145f382f882ab38841938e1481bf0b2c78b406b849637f2004c1a9097e12cc1ac82b1211a015c1e3800900d62fdc0aa835b107e0cdc0ee80df000e083c15c809124e90ae61c684b91c8a0ad464441dd866e0d641e383ad03270d1c003415580d60ac40c983591fce2fdc00481a9097e12cc84683c701120e7c13a825f1b122f646bf80931a81022615c8d5880d706a404484bf09660d6415883c7000e42cc1a6806b093a3594060c3291af1002625f84b3056208c4004806b873e13b2004c359056212fc25983c702aa00241ad883e80130d6425982b102aa3c6400482330b6a08c42d89379200a06a404484bf211a1e3c02b83c706b60754060824500d6060c25881dd22be239c4d941a987360e8c2598d7a8113004425982b106b21adc272800b242e00740068089007e300c25f878f00ae0f1c1ad81d5107e060c8af84ed07460e7c1ca88430352142495186c905de052447e4509896612fc158835918060d6c02b871109db0d641e38d7b0736358c15a8c3c89bb2efc15a8bfc899f341473483291d2d132e71e8c83054e385a25fc4b30f1e36341cf8d76841f0d643dc82eb041d0386175814881bf0ac4024835917ee4de41ad8395073e0e8c259908d00ae037c85990c101c23f9c045927526ce12bc17e86790e2112ce3c7839d074a3a641ac83a507420e7415883c7096642cc5fa44a586b212941e344b39926129615a8e4c81830d641e380c1093b307c15a8cf085631e3c1ac83c709660ac424e84cb179a373425f83a50949132e1ad8359078e0e3c1cf83370336373c6a58de7069a0b149028ce10a260cc489882451b3112762678359078e0ab415984cb073e066c24e8e12899f0d641e384cf09ba0e7c26544dd833639841528e33093b0d34162849d2409133e6e3839f1bb512961628c2d03750ac625282b0899b0e941ac878b078d12963c78359078e0e741cf80cb06b20f1c3c784b3073e066c7f3839d069a1292158c4b30f1e0d641e38bcd056237341d28d24899749cc158c34d056112ee1928d6889670c5c3c7835901be0672256c32b1a0903061ac83c7107e05ac06044ab969a2d7c1548b50894b481469a849d864a34ec67d42b1893a0b141588e49056e31c2158c2b11a6d12766a28d28892b2d3c41d8af689270ac415b8e5f064e38f2244c489104a0c9c1598c6e891332841598c7a89030e6c1d18b62884f245c6cd842719220c9c6234479916e4e249644437886e2184244848f158510de5668437092a2afa236cddf056a314a1ffce0b18c90c3e6f58e5104323962112ce231d320abc64940218556373200ec01d044a0084187884510aa013c8cd8874861f0074112802107fe089400e8875061e228c010851710aa05f43ff88970fa61f547c487cf204242ac500430fa6660082112c02100460c3c28b822517c2214a112d04d00460784111822510e219cc42944679aaa34d41558c3c861f0c3c011886c876734d46b683271b1d0c3e1d9830f00460084438917310a50ece1118225039e2972187c0210046088c11286732646214a110c35d078d008602b802082330c3c1e340d98a2611b2010c84f003b00741d283a306b20f1c111821f0f16172c2de835906b6197a00ec35b06b20f1c2e78223043e08842de822508ce008400e8a611772120419883270d423f1c6f6401d8766119c2e7800f003a16f406c8337162e1a8423c87f50ec201ba06cc0210766119c1ac800f003a0eb465687ae80430ecc2338359043e0084007801d044208941c7811901b2083c40b411986b20f1c111800f02310ece1b783b300ae21f499988808903088c10f8221044a29845dc83311b2636441538c3e876708841ac83c70452089410f83b3073a295a23cc359078e088c10f8021001e08946ce8da7065205cc2124467873610f61d08d7a8767087c1108225045237042408d94802f393471182a91d31005600b807b0376004e00880130029007e1458bf705050046008835b0879006610a88be802310f41ac847900320ecc00885c9003e) (ReplayFast.packedGroup 6 0x36c292887706d228cc35e80f114461524079816302de22d424b848f143e289c07f8ede81e715ec7ef91c90d1603cc50f436986b20f1c06d857d0ffe1f4c3ea8f890f9e1c948348b6e86bb013c0ff81b6860b08044e481ff13550806011820113ea26ac1c18305153e1c6a182c0230e120c1499e88fc860b008c4f686c50b1e0e0c084904713ce073c29c8db501ca0d7420e83c7060a45dc82b83e713b61e4434583690e92293c4f1939313a1108e04687d6840308040118fef135508063798023070626ac1008718833f04dc0cf44218782252c3cf41c79e2e47f490a81c687b7001c69743d381a603b20aac1551b3d0c5e489804f11e5040e249848880f70c5c03d40ef81de040a008c01108510e660088398878b004477543b580220ed207fc01101fd035e00880d686ef00441bb43bd80221cf21d7c0110e550e2e008892a870300441c0436f80221f221b6c011273d0d260088aae866b0044328432f8022201a080c01102010c6e00886ca80ef004403b430b802242c2181c01108dd03de00880f685630044952428f80221c72076c01101d9096600891488497004481842098022409a095c0111015048600885d0804b0044012410380ae0054040812b0ee226a2077c77101de015c00a8103041204844a34209a09a0eba0cac39b0495041e65487b5055a0652081c0ef002a4134083836c81df03bc02b8ae513ee013c51b801523362672077c05726662b8a03dc0110205005603d833704120d6c00a808b063631dc1ac801f14a647441e38057001200ac1b780ef075a09641aa82ed0e0e1c4212cc25902b6057457c871084b3004401288071b4101ee1ad807b04b24ccc525425980ae291c03dc31700f509267498dcd04b23022043c011026e034c273407b86b60d64043824700f647f41cf800909d2474c147845307620d6412483c6851f021c004807b06b213a48e9839f078e091c8fe81970c72197c2f983b1049308a41488ddc80f7021c1cf8359078e01ec0cd8209010e01ec124835900120e7c1238f17242e36cc2d88233076216d402f92ef066909261cf8009048e0d642bf80cd1e2e071e3bf902e819b0d642af83c680f7004412381c700f6002406680d304620d64043839f003a0f1c38e8229051e0d346a541c78412021c004824704620d641cf8249003a091c8028629011a4324801925f038d0a6e008832e810f0dbc1238359010e0a6c243835b04120eb400a80570e2219d4122429b86b608241d6824706b2021c15880570e2218a45b9852b206a12a4046850710b50a4634b822a851f00440d887c0850b05cc0bb804b14150a0e14d83c68407284401189a483ab07544f683590f35046e5478aa08073046c01c802b06c20b5419f803683ef333c6bc832b1a49074666783031a49046e01c802b06c20b5419f8c408073046c015836105aa015c01c81d10e2e1a8c8ba8b6283a300ac355833f03a100e608d802b06c20b5402b80390e3607da0d4c057004606a451d41f7a1ba1a8c1a28b628073015c015836105aa1c5c16880391c9a0b1c16c82a303ed074635181d0823700ac1b082d5067e046c96592d303a107de7498dcd1c46324c2e6809d07a5046e015833f06c20b5408d91d303a33af45b1411b802200ac1b08659067e007407b802b06c20b6416a833f0cb2194c36781d10b8200e416382d10cf607dc7268e931b9a388c6498e9b1d1e095c08d830a83ef170401583610ca60b6416a833f0cb21b3c0e8867b0af600e416382d1087e111c36785c1097a2e8c2ae8e4d06c20a8c02b834903ee0a120e8c0110af6007402b842106d20d241a781d1039e0ddc0ef8f3b08b2127c04cc2151af500e6015836105b217a401c86050c66489c04c867b0842080c2bd83c508b2126c97f4203802200e43028633013219ec02b802b0e2e00742f485d1244e0d8416a82d10d462d8c0ae817b007a064497f828305e63b7a04cc0110072181400e85e90c66174401580570d56217a01cc02b00ae080c3a080390e361c7a01cc02b06c20b5404c92cb0406015c38b828f085a17041518ed11eda0fb401c428f8b823cfa142c7171b9a388c6498e87013a0a447ac918484070264965842d0b8200ac1b082d50546015c142824704061c5c0ef815d25fe0fb4527817b009600e66e680391d0d080e36786ab04061a22142c5c11e79080e1a287068353008c1f7915b13f1026675e802b06c20b5402b81a911b602620efc71716c506a675e802b06c20b541be81a883bb2d5c5cf8327171506a6015805701331c5c8e98b6280570d6401583a5051e02647ec8639072a0f1c0ef87510351032602b8ad681330264147802b072a0e94125835909d200241e380570c86474c38886cd0406423496485f5116e11e40ee800d0cbe18dc19183570a9a116424180c915ae138a064c22b019245443489314840700ac1ac8099051e0e940ef83c683ef091c9b18486837f32441938c7e81330d6431c90c505860d34531800906b218e432f802b072a015c3888099223a13d41de81630456015c0df917f13d906fe1d4822a81330d54015805706b218e432f85f3218a0d4c161828f072a0e9412584e900120bbc0fb842305da121c1428203089e15ec52783b1021e229421f8099029e06fc1c583da84070774101442386b218e432f82c3049600241de844e851f00ac1ca824b0012)) (q (ReplayFast.packedGroup 6 0x6f409984b6820b112c223810480bf006c1c0844b088e0c1416a835900be041669e80d90d46136c292833c80bf006c1c0843f08960b1c16a82d106b209042e084c10d0e1a0c620834505f20bf402f833d04d204141a7855c820b015c1ac85910f4a0412120c01b06d20c1416382d505a200741ac83490d4231041a2824105f10e0600d8369060a023c16a8dd51a220cac1928ead1e5239ca1bdc05724c10906120833a86bf18ec67d40ad815a471a082c4f10a0606f200dc35905aa023c00d8221020a4b4c19f918e85eb11448c74273835a0eca082c1050442015c1ac8156820b088400d82c705aa0b4402b8359244e17c408282f305ea11d4097837b00ae1c6c2ab41058442489c2f8801b020a0b5416c82d100ae0d640ef8679095e12d419f8b6301b20cec19e8091035a05220efc2d500ae0d6422881df01b249841d940d981b236fc1c08e7a81e3096c5b5401b820a0b1c16c82d100ae0d64110834f068a0d44965803906be085410981b5037206b4595832300364b4c19d837b02ae16fc319922705e617cc07884df04e616041ea855c86f70be420d922686bf088401c92cb011e0b64168805706b23af4191815f06f61c6c42e833b06be022c93f43d58b1e4b821bdc33d00710d86228833598ea34d2082c05706b20d841ea810525960dec7f78334820b0414163835906f6073c57c84508af3399c6e183271d1904162bc83d5011e041407c8057237d15e694b83d586c20d641ea858700710f561ea8361011e0b1c16a805706b203e408281ef03d612d401c821715f206b4228855b9baa34441928e7287ab16141b0805706b20dec9658ebd0646006c0f681fd156a06d425a85790b020f542ad863302ad161e9c6833c8b0b0d8401c45839baa3ab41958d1087030cac680436186c20074373838100cd15e60e7859109864264795835123250f56292800d07aa4b4c26f433583da0c8a047c08f00ae0d6419a815689070824799415782ae0df446d4335811e0074373833500cd023e0338359067e023a21bd15b07dd023e33c86330906015c1ac848b06d20d842bc8485086e023c04683430071122e00e80f68237015c08d82a301fe287c2458a268af30da41b0855b090915de02b8a2105462a222bacb1d160a0c9459645638626158a2b7c0570e2e10e22b5c0570ad61c142b6d113067915ae02b856a8ac70c54167819f80ae0d74363800705820b840528347069a158c0cf833d22261c1c2b5c719087115a68bf89a08acf26ac2b2c2a31391158e1678007069a07422b0ce1d1d220abc6454559862a0cea2abc33b16c5132e7628fb51e9d0de611089ee86cb05bc01242a3a6460792125c73f04950a766358e5f055e31ea100ce0509960abc637414f8046013c551414d990a30941948ca481e733ec72083291cc503c60a792650299036e02b80db13324ccc07f40db8eda0d6c4bb406780ce27d40ab81e5209a0d6c4f9406782ae079403380f1040228d406d91a712bd036e06d80150a4a242c079835b146503ce35e80f306f2288a100c0f102ae079406d8359233608041518ae7133600542928943053a0de47c48ac90fa647247c78abc8547466c0e4856706b24094840874f13324cfc00a894084030794078917302ae079406d919b13360d9450040f181e20d6c0ab40f183ca058c03380f1146a0d2c51940f182ae07941ac919b0b8603c41b580151335055e15189c904020794033851702ad0a8e100836703ca4dd4100413f854604fa0cfc2a3033d071e15181c687930a8c90a401f8546007a1e3c2a30791035e06b83c686b30d641e343d185460f422a9c2a3104515261518adc8a870a8c7e8454185461fba29fc2a31a9d14f615190da8a77391c1e3436f86de0f1a1a4c349078d0cd619a83c68a6f0a8c6fb4533854636ea298c2a31bcd14be1518db28a530a8c9a545278546260a290c2a32425147e1518bf68a3b0a8c601451b8546457228ac2a30b59144e1518d6e8a230a8c69344a38546128a287c2a30d5d05160a283c68a130a8c9bc450185464012279c2a3242d13a61518f6a89cf0a8c7a844e585463afa271c2a321ed025e1518096897f0a8c9a244b38546452a1e6c2a3079912c615184e489430a8c964449f85464b8a24ec2a31ea90ac615883c689370a8c817449785464972249c2a323f1123e151911e89130a8c8cf4487854647f223cc2a30d6d11be1518fe6889f0a8c7b9442985463c5a20ec2a31e450f9e32983c685ab0b541e342d785ae0f1a166c2cd078d08e6151823885a30b441e342c985920f1a16cc2d9078d0b4e16983c685970b2c1e342cf859e0f1a163c2c7078d0afe15f83c685770aec1e340cf819e0f1a119c2a304650e0e1518f1885b70b6c1e343698cb20f1a1b0c657078d08b611683c686bb0a8c1b0431986320f1a068c0d1078d0c1632d83c681ab03541e342018b662aa20f2c05701fd04fe86d884b19fa15ec05140ff93da06dc0048359078e03fc57080810b1e1b3409f869322fe00541ae8ad5127a28b4292857b053a0f242508759033a206498841e3824e46ea07fc35b036d03c60c281c903ca41fc1b5874f1f122b9c4a18f0d0fa603c48a181e310022b2456980e51dbe2af205bc201060a015c1ae8a2d142e02dc3859333146502de182805706ba28d4182820100ae0d7450b8359078e005448580b7145a) (ReplayFast.packedGroup 6 0x214203828a810b154426185470812021406b845c8223009c0888d4306b104460138261009a044489b83e0822312f4013910309f213bc13182610832129c0488217166502c60138d430442009c25e91031a860b4c2a8854700361174204849905920d6402b80b081d312f4881855109f2151c277823505961172058c71b170e2bc458081171281024627c84ef09524be2041c79702220144074877a80ff18540364039897a21e2013c13902f2024401f802709420d841f34027843e04e4048803f09f213bc13c8411057e01fc000801b004e015c1ac83a70aaa154426184fd03aa020c01280b100721f941b682148073015c00d803880ff15542a884c300fe04bc058802483ab0d6410b8038812313bc27c841708260e9c0bc813901220fb425e805708b2006c15f800110ae0884595822b05860b5c2ef84350c5e075404e8ac10422263c1df44598bde08e4280868d07ce0024904833f05710b5e5798aff06522bea161cb15175a0ca45c8422b97522c4c1948b8e82f313e42779321082e12fc164403995ea2cf459b8435007104e627c84ef027221ec20b4139812213e42778279082204e49d682d28123087c25e84c309f213bc16b84a9094e11641618045230614741e484b30bde105c96d8489012200940bc80a50002125c1158217095d125e2d782a906e90b0e22c82d7094e087c2a884c109f2151c277845f0942127c243803f082e12fc34682590c9e00ac161871b057100e625e8af5166e2d04582809d007111662a8854705a6006c22f42d78aa213e42a384ef08ae11642098411092e0b5a26dc4bd0c391336026804515ea2ba459b8b3304de097c13b8b2716422ce425bc1170c2512d61bf8066895f12d48c184ae896b2c74425835d0aea2c141a6832b000e2d043758b3c895f0b040038b3c837f06fc62344a396ca2d9c2ae448d84720d621b9c35b06e6122e1cf802a86e70e8c266407587f21774017807480cb13f427c84c300c900361c18233001a0dca078c0f117bd00c615580308027007400940118446004223dc8c5202d11ce00a8ec681e30c04078418f81ea063a1dac1fd076911b6273801a88a30494301444990820b6a128c4a300350016154800480ef094430d4041803a01da007d08111bd002e005800f001a0102223c9e1091a273a032c0650049106e051851a87ff3cc41e4848708b50da602789b084cf18c4133405d87fe01741ae430f84361dcc3e686010bb2275a05dcbf91ca237ac72c830f0176184a02ec6e506d21474258803f09e6017412f8277088e3984224851d096200fc279836900ba097c13b86e5088e350c72e841b1ca9112e6798ce3012633d2224c51d096200fc279836900ba097c13b86e517fa111e22384dd181d111e6a184471946045c7008eb10c263a9a223c2b5193e326415a843f8126316a218c7a10781106e0498dee880731b41548ca287ff01741ce851d073e0da41facc3d1b1a0ad46b1405d87ea01741d2851d06d20fba1fac05d0dca0d721f7c0891aed017628e836900b90f9e57e8b8117350f86277884886833a541a08cbe87ab0aa423683ff18ce024c5db43c3842a29621d5c20504760d9c2b44381871a0eaa1b4c6eb25ae128a1b0c2750f6d0d2638a8ce085fb0bf42934333827e4eb218dc923009e23da178c05705e1000e32582070fd6000c3b4859e860b1bc483182fd8afa14da0eccba1064e2d620c2c18520ca1d743af8f890f9e1e240ec833316de02020ecc1c90046015c1ac81d920fe15cc1108aa285f3050409a82da85eb036c0b3856685e706d419a42f18356085a16cc76724690b5626986a285a30fd42ec8430820b041448142c788920b1c677832719f10b1e1928b54857b1bac37380d8850f36a4676832b1c6907d6848834f068a07d20fccdb919f60cac73141a98352055a0d9c2bd199a33520abc99f054626c2063c0c722150416151890e818f2d941938bb0811f35e41f08d6480bf046c6b9403980660d643f484c70f4e1cdc063802307de2a6200dc03900be055c0d8803d020a006c0478447085a0b1c16a82d100ae0d640bb817320da13140ac815d11962ac4228837b1b12358c69a8d7f04ae0f0a0abc01b060a015c1ac8157036600e40efc359067506ce082808f0072017c00d83e706d20c1416a82d1003a015c1ac828705e2183c179834909820b640d981ad034a1c6c0fc865d11721634239850b0d0a19fc0ef42d9807209061ac833c83230a240d4410580360c141ac836907ce017c01c833f0916023c16382d1032209040828345067609ac17c4241867e20e43a09131067a06b40d28b49080504161ac8039020a0cf20decb9516ce0c9c5d941918c0a1cbc33d410580720d6416a833f04e6017a047c01b07ce0da4182808f058e0b5416c82d1003a015c1ac8105037a017c00d8369060a10b404782d5003a0d6419f80f705ea375435086a303223db426282470f8d06f600d8369003a0d641a2833f02670c6c0334105820a082442f410588a2375464d8e2b1cae3aa42e68f590fc100e600d83050071017e1ac833f00360f9c18282d506b20e04225843f00be041409985c109821a1c1a7847a8267006c1c0844b088e0c141b4835905a20b54163805f020a3ca4620843f003a0d241a289910c1e181433b860d05ee0c8c19e834f06a2057c0878057026606d41b04133882e)))) (q (q (q (ReplayFast.packedGroup 6 0xe941ce8c92857732441948c7e854342641e2429f853e0ca42258bc2853f38e46f28bf3012638ea131c24f099e091c13b825f053e098c6068eaf1bfe0c3c752429f9a2634345e284b719c9098e1948e711cea37cc1878bfe849f397c67b83291c7901fe6a1805d00fe098c60e82a91be2325c4218361177a099c62c824f061e327414cc2770a01099e12f800c84c7017403f8d4318d231ac60d832918be210c1b0800d04ee097c1ea407f854e0ad403f425d86ba09461ce802a84871574251832b163108f608d855a81bf037c05a422b9df606620bec057142a26840be823a80ff38c411e8ceb0a12147c716807f1a86389c1b0822b17e108f66a18e270652387c70b836117e20034115c24704ee097c716830f1bc50696088835d0d8e015c9d6871920c504461ae86c700ae163c088831d04de08f40d28511066608fc10a85630456362a11fc37d00ae14e433982e925261c120d2c111063a09bc1ae80570032078429c833d016e069211ec111063a09bc1ae80570dca08f400c81a50a7108f61ae8111063a09bc2c786c700ae14441998f570ce608542b1830909760f6a088c58f06ba1b1c02b811100ba112428883331eae10946ce8673064a08541ed41118b1e0d743638057022208f410a878b095e14a428d423d86ba1b1c08893ad20c6078405b833c82230d74363805708920f0c6a1853906fe0cf483b823d03723b6c86e906308ea141408891f3070108f602b83c3046b078405b422b800e0f6c45f832b0666334a0d2c31d04f61b1c17482e700ae041c27293ad0a22010c8318f5706ae073c10a856a815702ac050844882330c54406811883230bec37e82f681fb01f402b817f075208ea07acf1b0fed03a61ad80fc804b009467e8235035a3fbc11580fd044211e437286eb01ea212c02185370a7a290406586e50dd60d6c11086df068e069417082dd062a425412a80e90322055a0d2c16f089a0544177909500cd05be5d78b8905662d9a07ac6e50dd60eec1104025846a06b407e822108f21b9437583bb01fa1b94375835b0676007434e823502e205bc34d81ad034a08ac11080cb014a0a84012853d024208fc07a83e8846b03f41ad833c845703f41ad81b1067908a60f6817281fb03f40b1868b22da036a111d2bd00cd03f635184d522623db496b82d500ae00740d881ad02de05c412880fd04460d7438d82cf05a6087e35184c51afe087c69a9327109a44ca111c359071e0e6c11140fd898a015c1148009002a0cdc5b480fd0f8908a602b835d0e360a0c6aa8d8d1afe30f43ec87310fed088e00a83370a7a154c247829f17c9087e69a8d7f264e2f644568d88843b0d741088e98843728ec01189b484231b1c5ce8b9b1b8e1b943748e97095a0c9c734834d02ba0d3c51f809705fa47ec1d88f4a84073b6c38086330411075601f8b3a81d308a4074418384460a8424141799bae374c6cc8be30126376a0b2c349047a374a09cc369147504460e7800d06ba1b1c1ab40e99bae36641298be281bf05341578eb701af39e41948d18816b386467683291c6902c66f88c2280ab02cc51f8dc91b86371c16e80551b29026e02b93ad06ba08542a49286801f003c4948023120101c61d0835c80a328fc2b0884300a24c84442405180fe02c44218a3f005e0fe405a80d7055e179c6f087a704ba1cb42848ce905c632e408580510136059c03840d798ae318412e84f30a12324460f85d705c61e7c1728c1508c2099c64740b580fe024c058c843147e02c415780d71c3502c64218a3f01ae321a03fc843147e387c646821d2642035c4428e8307f2176403f8e97141a11e4123825d1a0a37e4029821b0ede02d43d08165078101fe06b8e830d1601fc284800d099d01fe12e8df90d2e108201cc58f0d9a1d5a007c0b1007201fc1ad80df11ba23b4027800e81bf01fc0c1835b0072457c82688fe80ff037c01c804f00fe23da06fc0df016200e448386bf11bd037e0588039054614d447140b1807202c406f804f01d20d6c8b9890c81d300e4058804f22e6025206fc0b1069600e2058c07f007223dc1ad81ff11fe23c435e8fa7103e3e749dd86b080ff00e41b393748073015c379808111f5009e0138038809b0c5410b402780fe182c058804d0bea0b3411c84cd074220e425e80271e3e0cfc14c40b1916e01fa048c51d059501fe03f8b9b097a130c1f993210aa2151c25e80271e3e024422f82c900fe0f8425e80271e3e12fc5cb8afd15da2c445cc843507f205ac4be409190960b2c02284bd004e3c7c04884b10b5d024603f805704624c842b183e10742214203fc07f04de08c203fc26f097a009c78f85550aa213f42a3804d08be0b24506839b0a12019403682af00020d341a382df045607ec21a8ac1040615dc151915b138101b626084c306460b5a032c4c109860c8c161404d890e0b32013c06d004e09bc032402780fe009c02685fb00da123405886d3097a440c2608f310d4e21cc13a809110de021443c869915fe2bbc08b86fe810b13042618b0f170a0ca41918b7e80ff009c026913680db009c0428f3080cb009c214804d097a440c2fd821f0aaa130c27c84ef046a037c07482bb080e102403282e505c601b44db824280cb155403f82e9136e019203fc4f909f601fa042c027010a035e6a182c8810b044425e80272206087c6a182d30036) (ReplayFast.packedGroup 6 0x266009803106ba1bac5d186df0dda17ac00e8057069e0d3434181070d4a12f404b803d0426365a01ec4bd14ea14940b88303007901ae317866a807b182479c40318442048400d8013032206745b1815d069a02ac408817b05b600f402583110036004c5b1834d05b60d141ac805701320a241ef82e300d63a746e68e2319264a7c2f280308157004c02b8359033a2d8c1a2834f069a2e8c090801b098a3af42e0818b01320f7c6e68e991c4602ac16782e31926018c3bc88631e36091c03587f7081a3a1a055c01316c6057400d801d05b602ac021810083171a142dc84bd02ba00740fb82db1e9a0ac4292818b07ca258a0fbc5c10b720c6431141e382e20d920cec01302421a8c26291311eda44cc79c83ed048e37343dd8e8683230484009801d0d9a05645b185eb01ed063e1098d7a82b305741a292930e0104860098c41024217ac1108f288243004c69e40199b6237441548da28027004c02b871b00320882043c16b10f1006600980570e361ba438c86cd24a60cfc0ce801902b2021c00e834d069e0d140888b2b03c61814797859704fa09ac0908191031e1124190832f0801078e00e911d04ba1aac356929308920e2c299415f80ae08d42ca4019833a00643418f268033004c02b871b033a2cac00c815f1d7a0d3411085c10dba1b9c0ac8013010e494c310829b148a11244088f4905f9057e00c86e7033a0564009805704420d341a28bcd0e32057c10681e3027628fa0f1d2d52212108a0afd33d065a04ec0f140198026056412c86dd0dd21b9c0ce808700ae08841a68bcd063a1c6413f86750c420b9c0af8321047e0b3410a8019066606ea0afc3231d7a057c0e081f684b3164412c42cd859a07da173c29b0a5607da166c29b1165067616686e5033a1b743738013010e007402b87190d1219d470888cb20ea04820cec2cd0dca021c00e819d030738440c14011a71e07b400842cd80260aee02b871a853714ac291817683ef015c10b81f6853300746b8830284b3015c10a8b34831b06340c488b2812b0254151892482b3004c02b871b02b2088211ad047138d07667428d03065239920cec01300ae1c620acc013010e0a6425f835d0a3e12cc02e86e701df210c1a68069899e091415a8dfa8027021c1ac839f074608d4009834d008212cc4214041869a0dca009c23506b60e541d1839f074a0d6400e81d91e4e017403487410b821a04351819d06e60d4c05281d1166a13542698043058a14f422683bd0082004c0ac850b07d610140a882ef0d9203ba0cec35900ba06720ecc235073e0e941ac808703b2147c25984cf048a0ad423d42458576307a0ecc39f03b108d61ad848a824f008c093822b845605f2106c057042607da043c5ed0bd6015c30b8087073e0cf438d86e9034621e40f28ec50faa1f3c6c1420b8aca02da0eec1630343015c07f83a910f1021e2f585ef0b72068475e808703b30e9404740f583b22e32043c0870bde17ac2dc81a11d7a17b42f4820b0c3e0772062c0c50d2e03d439941dd80ae1c6c38c86cd24a60774110842705fa0ccc374879d0d9a07741108427122e007402b8bcd04220d4c1a382b30fce11346e1829b02364cf40f6420b80ae1c6c04385ef0bd616e40d08ebd122e16d4314906102ee369443c82450cfa08d402b808d1992083410d83f122b6055a0d0c5ef0bd6298c1a680870bd2015c1b9871b179a0882093c05709c2359c2bd80090e35021e2f685eb0bd217bc2dc80570746049c12c87190e360974043861f04fe068496a8a630646057c0e084f50e0a0c5410a82e914d5068637481a31d7a0c5467e805703421f1429e82ce8343015c25c838d0af1021e12e85eb024e17b41d180570e361ba40d187190d9a09642f485ef0b7218a429582e71d7a021c166820b0342023a166c3a3046b015c11a82cc8417023481a814704161c141708a3f06210b9e53183230442057c264831c859b0854047425d874609f419d408799fa00741678537010e14f212cc3a300ae0df438c40878276021a093c3a300ae0964093837f0e31049e1668259074617b42f585e90bde16e402b825d06ba049c531817711de282a093c34d14d628fc093851106450b361d1930884bb0e8c02b825c84b30e8c2f585ef0b72015c10982590f0e07dc75e808e84bb088438d425980ae0e8c10985eb0bde16e42db801d04b21c6c1a1906102ee07da11cc30116f20b542018ca300ba350c166825d193208e42f78c9f19260d8412f843f177d0b5618082b5054e38cc02e8eb705aa01241a680d685ab0ad46a18ea704720e0c2f78eb11d320d8412f8c0f096e380212ec04904b90b36284825d869a0532080c30b020105e61ae82d505960974038839d074a34f45e6825d0596069c166839d074a0674052853d002a04d40bb84d700ce4ae495e874105da05e41598e9885ab0b2c12e807106ba0e741a68bcc859b01c468f835c834f0b2c1ae839d074a069c1ae839d059609740388bcc859701c412e835d059a0b2c16a83a5073a017417342f7983a339a173c291094a3ada16ac2cd1a8609741ae80090efe0e941c982d709ea1c0403342cd86ba0e9400482d505990b5e2bd83c685ab019c97792b90af613d41e342cd89660d741e483a500e201742f7839d04ba088c16a82cd1d6d0b5616082ed026a0a2a166c05d1cc60aa471a42cb86ba)) (q (ReplayFast.packedGroup 6 0xd1c02686e70dba1ba4372801300a2004402d853f03b900461a98347069a015c02d81ab035a109c07a8d71051a245c2908097056603c400881a30351016e02b821303da022c558405186b6001c00f804d0dce1ba4372801300ae014406e837b035a016c5584051868e350c284804900d206b40288e8280d3015c114821280a33a4472481ab08d6301417582ed0681007e028834d044e013437386e90dca01e4034801f058501a602886e50dce01341a6807900d20d4c6a1800706b61b74374801d00ae02042c7855d015e060c19d822f05420152040c0510dca1b9c026834d00f201a46a18d67000e0d6c0098353068e0d346a1836100da0a240af833d03fa1d3400782eb060e093c14f8e5b1ca62fec0498dec80db015c036407986a60d1c0288d43000e0d6c00e8057014a011428783af00ab0154109406d80da057c151817f040a08ec1d586f700f10156372835b024e082a028c04d0dce1b7437486e5003a004c1a68353058e041415982b516a62c2c0ad80970bfa060c033404d80261b94373835b000e013402a80810dd21b740448050811713dc14240898b22015c09d831d0666022441983df0a2a061a044c027083502061ad8055039e1b7402b834705be0b84320871880b713dc0c6405586b6013400386e70dca004c02b8215028e04ec098808100b6015402b8215027601441a681310282051c1098d4305ba14241ff8415220a076412284cf05c206a421a81b708fe0e1456084cb151d016e00986e50dd21b9c1ad804d00ae001c10a8147027604c4109854100ab014410e834d037e0adc65a82e100a90136026805b0103001c1ad805702e90136003835b0dce015c02681fd271a1c6416f8110809b016c003835b00ae0132036c023010210dc0be405b86b60cea017c26f0a11007e2a884bd092a350c22f83a700da0ad41ba84771705001e07d816b005e0d6c373805b000e022c2af8509011e007c1b08088803f038419e801e811f022c373835b02d603ec02d808f0abe058c29f80fc81171b9401780fb00b6001c1a6815501160b1c15a815a8117023c02d80fb005e0d6c3728d431ace022c1ee889100460262045c02f01f6016c094800702d6022c0a4911305de4474033408b81161eda094c193005d046603f829d04020ca417b408fa70a05aa02dc16b270a05ec1a6816b06b61b94009808f036604646a1932105ba0c54093834300b6055a047c17b069a05ac1ad86e5062a142419d808e823305ec0b5835b068e015c170871908e6447202cc059054626fa07dc6e90dba00bc0aa8171000e05ac1ad86e70dca00741a3835301f62c7458f81b3011e149c04b844d0f3a0f4c695833b06b6004c207811a81f700bc0038353068e029437486dd02e205ac1ad86e70dca00740098d430792011485980ed0f3a046407d8163109604a4017800702d605840338f33034213d4289416186b60bbc0a8909d04ea017a094c44d0b1e019a07dc0450792029408c90b31a860d4c07d8161025205442268b41165a0ca45824161965e2c1c1948b42825309d4060cd650182333a07dc01d068e03b41a98515025203ec20a816105ea046c668416b805e1b940b5818f000e029429e851b0365063e0178171869a001a0b5c02f06b605ac0b8831d04de4c84003818b80ae0b7c1a383df038602520b8c35b02d60c740aa802f0dca001c1a6808f04ca0d1c52b416b8dce157c0b880130dca00bc0b58d430a12091c61b8c3501120d8412f8bb5061e30a20bdc007005d05c600986e5005e05ac0b88509048e350c15a8d5d1ab602241b0825f179e0c3c69c41718dce157a0b5c16b056a001c1a684eb1ac20ca46ab416b800e0d3461d8c2f0652305a0adcc4f107a3064194834d1889055637286e706b600bc15b816b02aa089c40d4155855a056c159822702aa029429e819f058d05561568227034a05520b5c35b005e0acc15682270dce1b940ad8e6f0ab2023a0adc34d15d5038616e80e0820b04140ad8e77064a345a0adc32b064e33fa082cdd919be0ca46de40dd8dce0842039d06d03462902017c02f0dce1b7437486e51b162cfc59e8d2f06560c9c6698d69069a22fc051881100c2113c2688f4880c320440d18f4c805f1b9c36e86e90dca004c6a18061048e361c6c58b3f167a35f46bb826f04ea097c5eb8d3f020a0114017810901ba10b410c402f80a60fe4017872700e504165eb8c39020a0fe436a869708621ca2090c8950a7e33f2030c35b0dce004c09080611b0d04861e487b702120c74082cd5f1872045c5eb4061801a08cc2da83c90f6e14246a1835b0dce1b94058812102b6184c69f80611fe205ac127807f04b60bac297810482d71b9c69f82dd0dce1b940b585090dce0c220b5cd8b065235a20adcea51a1a0ca47384121981a2f141948bfe81330a8c4a3816b047502364a4804f12e900f6018835d0dbe1bb437585eb09b6004c5d1808d007a0264090815b02bb04ec065415b8dd62f32090cba3003a0d341a3835302030714055c37700cd026618a819a811b074c051855d015e041a01ec057002602640c78d3d00620d743758ba30dbe1bb4046803d1e76056c04b408d8bd6004c00e8107068e0d4c0e28377102609543148f0303c500f602b80130132063c69e803106ba2e8c36f86ed0bd600740218303007a1a9433f83d70922023409d8dcb0351) (ReplayFast.packedGroup 6 0x9402d8053090100961a3834d007a000402782dd05be017c03280251a7a156402b83df042a10ea012c025010a00046fe83311cd90196000803d00e201940128d7a80cb00f4038804f00020d1c1708edb00be0d342b7405f807a2834137831504e202441a382df009e015c1ef82150315013e0ca803d80be013c273805f00ba00f4044405f809e016a01ec04f00b602941aa804f003a000402e806500fe0d74021844f109614f40bb8da50dd61bb41478347077a4e3c012805f027a04d40458097007a1054047c11b1d1d022e000816e80bf013c1ae86eb00ba00040b780a500fe113c4258043009e00740328da5051e0d54226817706ba1bb4181853d004a40d41a3938f077a017a03fc05d069a023c03283470002017435186eb236a05bc3768353069a02941aa80970aba01fc27f8441011610e40278353069a029400e800100ae085410980d3073208f2045c0010152019a03fc001275a10ac05e806680cb019403f834d02f20174045407f80ca017402780010dd61bb40b784bd06aa0d340008353012e29d419e8d3c80cb12f402e804f003a00041ae834d09aa1bac34e834706a605bc080404f86b6013c015804f00ca127c1ce8001069a00941d9406580ca2c5c03f804f00120174655901a81270074000837680cb0d34027848700c901fe1a68065873a022a027c04f00ba0d340008065073a03a421c406586b60d1c00081790759013e1ad8179009e014e02d806505de014a032c0010445014e02d8065073a0e6c1ac80530a5e01fa029c09300b601941ce839b06b20d846a1834d00022c5c270857b216613b4029409380b601941ce839b06b20d841aa83530a120e9c58b807f01260bbc0a48151058a113427882d6812700049b2806680ff0d6400082c107e9019602d835906b60d1c000806505960eb2032c05b069a0e84060805b06b20c4c284405b86aa000403f82bf0126016c45b906306b9016e032805b069a0cf406040658126016c03f82bf1a860d541a3801d00020ec47bc806520c617d4101806c812701fc904805b069a024c060809300fe0afc1ae800106aa1bc42be90b30131024e049807f057e016c051802f00020b546b140a380fe0afc1a6800105aa03cc137833a813700042b690dc812701fc8598001187a016e03f82bf01260d741a3805b035a00041aa88b70de215f418290630133058c6a18001253e2b0402b83a90815024e04d8099012601fc15f8d4306a60d341a38001034e48246b382d501e60b7c170874d1db601b204dc07f057e350c0008057034e359c109833d01520a24361409980fe0afc1ae807f06aa0d1c00e800120c617d4099409380fe0d541a6800100ca024c831918302990196032807e812701fc1a680012166053203fc28300020d3406c834706ba01fc02d83b280ff00041a6807f01b1013e1a6804e811f00045c98b65064a2c62020c39707220c44000835d068a01045b1408b800210e2044c0010335021e04e87df052d02160008e7e810300046bd407f84e62d8a03dc00100ae085419a40798002015c10a8de880eb000406b404f80020eca026c00106690106118800104420d141a384870a12037a00ac6ef1e55004e4dc804f149100060208163009a004c03a8373073e00041d283a306b2015c03c80a50a7a005406d80ff0a322a1408f40798056033203ac041009a0e8c1ac839f000200ac1d283ef02c601341d1835900ba350c0008009002601a429e801502ee0b5c28680b300ae01d44f981d714b6265203ac0db150e03fa034c895076233f2025c05d01dd004e026839f072a0e940008013008201a48d881ff1f5205cc6588f4b02ee13dc283804b082e015c004802b0af601ec3e24069800202dc02b806901b626344d54069945e0ee44d64041809a0e7c000802b009a0e7c1d283a306b201a402081d080d30174060834d1b2d01961ae82be80071784317800280ab0f2428e826f0ac6133a029c2630161014602b8538809b000415d404980460d74555836b03090116011822a8033062407c81fd039a092c0a440118046383c1c3879926d63f4c4ef8f8f149e2752000c0010441002e0b68198800f06d413a833880030044026800706b61b9c372804508922f34000846900860dec0d6850f02e64a7476940018dca1ba436e86e706b601340088013000e00040228bcd1b4e11241a7834500a21094195805314020124195844900ae0064263800b04760a8c2ca84371531002e0dc80570e9a07f4072848f0222026c9d6800f00160a2427f859513ca111c4f0841f20ad014e008804d0dce01141ad8a7880a306b47a640498956025a022c35b0022013400386e7008a012402881ad1085014619e88428093011437286e91a860d6c024812100e6142400986e7000e013400880010dba015c29e844f00c2143c09e813509fe115c1ab8053082a153c1bd821305160a640d786110df6019a022cd4300261b9437486e7000e013400880010dba359c00f80450a1e0144029c045003a16440e780a3096a0eba028c35b00ae0154003401f9a86046403f884306c2099c00f8b25055e382c6ef8e0d19ce2fb421a825300a6021c03a401f817631e2000c001003e0e9c02882a900c901461d38084803f00042248da7109610941958b5d05522d3a008c04d0dce1b9400f834d0022212c1d38103092900461ad8007003e))) (q (q (ReplayFast.packedGroup 6 0x854009852516e21d8c0088037059e00940078039014207ac0f783cb0a963d5c1ab40398072149400d8189004a0074095874d0a9a14ea01cc28900ae0d8c01c89d913e24a6c1bc40398a2e1a2c0008f5706be00fc35a81150b35004e5b88763002200dc1678033006a015c10a8189000a00740008043035e06b422891fb0062372c09584d5051a0c5c10d813906c600e470793751591004601b82cf006600d402b82150312001400e800100761d8c5b8806923f6010c0d684511d7200c46e5801302564a9c1468317043604e41b1801080d301ac0348033000231040dc80d900762dc401b803500ae08540c4834f064608841a285b90b8e07ec04991ed0512137c0b287dd019101ae034805f000200dc16781f9004a0a1c00d832b0bca3464926921a80d3017c0008037059e0094143801b000a377475b8dc50c5e0a4c1db403b806e006c1678033006a015c10a9245004a0004216803b039e004c0d681b901b20a1c0fc8fe106a20cec12380c7089a160c02f811d0c0e37740358eb680bf00140008be3178e0cac6084013800a000402b80311b960a3486180128077088401bc035248a015c10a800106ba4eb40e786c70afe04fc01b80d90de20c7c222910b217100de01a835d0d8e015c10a81cf0a2200947ab8858806b0d6401a835b02f100ce019803500660d642888f4b07420e741ad80370a3a460c1e8829100fd00de000805b006e310201ac359004a000406591831af60e6c038403380ae085c000930a802f00140008bd900360edc6c640058076001400b805f0066020200bc001002e00cc6e68d09006a01a400d803300023a6400282cf1c9a005c6e680251c4600c43ec8e930ef2095c84b4069802e001401d8033004a00045d18e231b9a0ab41528e991c9a04dc020846d188101061ae86e10665005e0028033004a000416993212306005a002c033000a0004649403b806600140008c9306b200ec020851d2642460c6a1807f010a146c9d68069079a0a42042c04106b2460c0008025026a032a03fc025000238d475b82a91cc50106020802500020d6403cc05b00ef0e8406540418066002422a845300820004620806116c5010601986eb005500ce019933900820d641cd839d00e1016e01280011a96016c6d74041808214b403b4071804a00046aa80711a6901de0198041026a04dc0918109267200940008d551a6a32cc6b18343054a09a41408d410f023622038c2a51ac5010619d803300e24ce402080250002091c13d82811aaa358c6c48cd71a6a00d4152909f00361d9c9818d8c80e3015c3134033800a00040388033068606d461e4007804a00040034071804a00041ac839b06c2065a020c1b100820cf202fc13505e10106012800106b20e741b08d55257611ea019c025000209ec13a8007832e017a002c025016600cc00d800505b6001c13d81de807f00040c0400780660d6400380050002010401f8d3c808300cc110803306b2001c04080410d060bc435085f7003600940008e991c463a1c684862f010d010601280b30066006c00282db06b20004020827b1ece0bcc1a1404180660d6400380050002310401fc2f11af500ce0008005004a02cc0838197000e00fc13d804108da00cc62082ab05e234d2020c001016600140128197000e041c01f827b06b600aa01fc1950639001e01f801b0002001c002802505f2363201fc03f000a02cc012801d0002065c083812d032a09fc2f4846d008209b417f86330a861814312814b117100fe01f8005016600940008071032e0aac0a08d3480e300fc003800501660094000801b05b605146ed8eb1025a3aac2ed8cc300e23ad41728e01049a0a5416c40718c5a3d8a02fc01b05b500fe0038005016600940008e330036065c0a084668067009400082871ece388a003c005004a02cc32184490002041c188400581664c8401f806506b200cc0038004806701c40009321016600fc032801b00be3cc411b85d300ee36346bf862f006610d4089407780e2027401f805f046e174c79892c501664c84032801b06b201dc03f807900e2000499080b3007e019400d805f1e6208dc2e98077010a3634317835900fe02743698f110c99021603b80b3264200fc032835900ae189c002407980360d64012800100ae081c03c8eb70d26053a03fc0230002015c05c831b042a079a03bc00101664c8401f806506b2006c02f8f31004601fc0a18d6300ee35fa03fc45b085e2a2a03bc109004601c401f805f1e6202cc9908065003600040198077086a10bc0a18d8c80ef027418680c280e300fc02f8f31258a02cc990806500360d6413c8025000238cc70980711c6a38a4019807700fe03140118085025e32ec18690a2810b00940008057063608546aa407f804a000401f805f2642384c0598109021a355465d92d1036a001203bc001004a384c717801b1c520d640598e2b08b61d6c1684071804a00040599321007e019400d8e33085a10cc21a8e2b0f0638a2032c4a100a5017e99080b304ea001601280011c9a388c153801b05b63a6413c8e93000a3cc43ba8e86800b3a642ea862f048e09846fe860100ee00141f6842d1e424a7a02dc0250002352c6a689fe80a7009400082391cc20f3c63e404f816a053415380f2804b0094141403d80022ecc251832b16350096012804f09ce016a012c03d069a) (ReplayFast.packedGroup 6 0xd640e7801b000600040138029002e008474c4029801a00241ac81cf0006001400080211811009e006800906b2073c0018025000200847114017801a00241ac81cf03c2000c00a8017004307cc19e40178002005c660401f813a00a405f8062802f003407c8002802b027c041401383e6072c0f887bd06dd003e006802500020a2436680111a12003c1b187010d563af43394011801a00241ac8003267a0cf2007c00d00020a241bf8e7e801b0024110800906b207a40f2800906b24ccc006822102d100363ff87d31de229440118009266600341ac800300ae039c1108a9d0a4a012401187ff0fa63bc45288a9d0a2e2a140b187d50f9e00740008b6f0d1603dc2fd84de801b003430b83fd001200c40018199001e0c44003400f80120d64001805701660354007807d01ce0724008837b14021a2c35987fd100a3e247e981db0ffe15c4205400d8046002400d8359000600940068319089202cc06a8221142e0046004835908ca008c02b81c903b63e243e987ff1541003e011800906b2285a006c00d0012077a006c00900360d640018005004a000402b8e991812388c6e68249001a18bc2f083b704361dac99987230c91003618c828c80130034009800f001a004c01280010022002402b800d002a498400980250002127c2334015801a004c0048003002a07f419e800e802b4e140014011820e00bc029400f804a00041128c931c46127c010400d801a007c001800906ba0044009800f069e003400a86eb0dde1b1c0138017062a121a013c0110c6e00ac0068013004a00042334015800a009400082b924ce054c0a490b908e202b2006c009001e0d3c009801106ba0094000800d004e0ae49338197002a00ae2fa8660804f00241ae800d0dd600140018011001e009c02f81470002160c01280130d8e1bbc1a780170c6e13a410783fb02620d14330849d0be64b345358415008a0162013c13106ba1bbc1a2834f0d8e015c24385f5004e09bc330849d0c6e3cac535810f0a064922006c00f002600940008107001a00040128107006a014a007c013002200241ae86c700060094000802b001e041c0298033141a00d613782248067009400080de801f000402b86ef0dd60af424d800f094217d413784bf0262051c271866103aa18dc23e84851d1d00ae009800906ba1b1c000801f0dde1bac15e849b001e09bc060401f8002009406540138006007c01580130a3a00cc01a80370276015201bc00101e601fc1548074806b004c00884b30b7214cc19140338056004c28e8011096616e40008533004a0c8c05a4013803e000c0128001002500ae00f80110a6200241ae86c7004a0074000884b00860bf429b846f051e15142a78b7d175e150415684a2803f0044004800100ae007c0718591174649845a4401f80120d7437586ef230600443638003004a000415e805f050e01bc1a783d9002e029c8e38463003e00ac092813d0276160c0fc82a5196e374c670809f01d60fdc2f18738805700241ae91830dd6013200fc00906ba460c375802500020a1c0018ddd054a07e409d8334802f000401e802b0ab90046004835d0d8e00042bf8011002e460c22286eb003e0af41a7803d1ea600ae1218bb0803f004400b845300120d7437591830006034c2bf86c70002212c0308073037a3d4a00bc003002200241ae86c7004a0004831851d0027057402d4011804a000400880131926008471140138022001c001831500120cea008c00906ba000c01280011a862b6c00880130dd6116c0a380ca802700040018009003e0d742bf81c704de12fc6a186c70de21954327849f002e0d14009401f8712019a00bc003000a000402b80c10426051c53d808e8027000400e80aa802300241ae8001003a014c02e86550c9e127c00783450155003e0128001009d00261ad8009001e00440ca918304a201c2008c025000201e40078025000214740d380ca801f0094000800f00ee014a007c025000206540cb806500ba350c24f8cab0879000e001800f00220d641d0839d06b600ac029401180ce003c02b8217042a06240018005004a007400086cd0022004c33990df1456056427a81c1067619c4116820880270004366802506ba28a433990df145614fc20e8159001a124c174801f04ee012a008c003000e003c02b8215000201441748a2a801f000c0028025000230f46aa8bd90022003c08581171966358c00984671a6a006c6c680630ef21da41b892e8802700040018c3d000a2f64008800f022e358c00982c8801f000400786190129004e0018011004a00041f1831d04de35ea008c02500020d640ca83e28007004c01a8011000600cc0028001168e2d2400b91130376136421c81f521220d14285809b0a4a01b200bc001000a005c16782211eda087a00bc0011692009402080ca802700d40088003000a00940008013059e006c6aa8d35264e36349268016802700d40088003006600041ae8511275a12bc3639063088a114c94383b123f601ea008c00105a614748c1835d275a1b1c8314003802610b401b801b059e00cc0028025000200440d68dcb1c4637340018e98802300d401b8013019e00440198057042a491401c84bd0af629d402384430442073c890855c8027004401b801300730884351401396e2004401a8057042a00940098f570ce5004e019803500ae)) (q (ReplayFast.packedGroup 3 0x302400a8e22801700241204007800e00241ac800b001e0cf400b400f800e00240018311001e058c001800d03fa00041af81f503f1002e007800d00120d64001801d00ae008c1448167001600441da808c800f003400180090602001c00e80d1001e058c1ac8005003e0cf419d81fd09b2004c076401f801a000c00081e1004a388c004801b1d3200146048015802a03e466040178012000c0848005004a00046048e231c9a0b3c1648c930062373404e802d1d25003e007800906b20094000801700420cf400f8e22804300340e781f30005007e004801b0006042400280011d323024726801f059e324a00bc00d0012) (ReplayFast.packedGroup 1 0x4800700060034000801d05920b4c00c40018012001c164800d03c2006c0018005004a00040058e4d1d32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27641 : (runProg 6 (evenMask 217) (s27641,get4 s27641 0) p27641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h27 h30 h56 h60 h64 h78 h87 h90 h91 h93 h94 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u60 (R u27 (R u26 Z1417 26) 27) 60)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s27641 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z810,Z5213,Z810,Z810⟩,⟨Z1867,(R Z6842 u28 28),Z1867,Z1867⟩,⟨(R u49 Z2579 49),(R Z7563 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z175,Z4306,Z175,Z175⟩,⟨Z1035,Z5759,Z1035,Z1035⟩,⟨Z2048,Z6986,Z2048,Z2048⟩,⟨(R u113 Z2924 113),(R Z7749 u28 28),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4767 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1201,(R Z6098 u64 64),Z1201,Z1201⟩,⟨(R u107 Z2236 107),(R Z7247 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3260⟩,⟨⟨(R u43 Z519 43),(R (R Z5025 u56 56) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u87 Z1618 87),(R Z6454 u28 28),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2381 u78 78),(R Z7384 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5287,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1918 109),Z6911,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7595 u28 28),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4576 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R (R Z5779 u56 56) u120 120),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2080,Z7032,Z2080,Z2080⟩,⟨(R (R Z2994 u90 90) u124 124),(R Z7814 u64 64),(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩,⟨⟨(R Z377 u16 16),Z4861,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1299 93),(R Z6238 u16 16),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2269 107),(R Z7295 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3322⟩,⟨⟨Z592,(R Z5063 u78 78),Z592,Z592⟩,⟨(R u94 Z1665 94),(R Z6564 u28 28),(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨Z2480,Z7415,Z2480,Z2480⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4048,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z969 87),Z5391,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1973,Z6933,Z1973,Z1973⟩,⟨Z2731,(R Z7642 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z269,(R (R Z4678 u56 56) u120 120),Z269,Z269⟩,⟨Z1127,(R (R Z5824 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7136 u28 28) u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u45 Z3113 45)⟩,⟨⟨Z396,(R (R Z4899 u56 56) u120 120),Z396,Z396⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z6286 u16 16),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u45 Z2311 45),(R (R Z7319 u16 16) u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3395⟩,⟨⟨Z615,(R Z5149 u78 78),Z615,Z615⟩,⟨Z1755,(R Z6732 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2512 113),(R Z7445 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4170 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1018,Z5486,Z1018,Z1018⟩,⟨Z1995,(R Z6961 u28 28),Z1995,Z1995⟩,⟨(R Z2783 u120 120),(R Z7684 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z298 u78 78),Z4735,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1178 87),(R (R Z5864 u56 56) u120 120),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2206,(R Z7201 u64 64),Z2206,Z2206⟩,(R u94 Z3193 94)⟩,⟨⟨Z455,Z4935,Z455,Z455⟩,⟨(R u94 (R (R Z1571 u78 78) u90 90) 94),Z6342,(R u94 (R (R Z1571 u78 78) u90 90) 94),(R u94 (R (R Z1571 u78 78) u90 90) 94)⟩,⟨(R u45 Z2330 45),(R Z7341 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3464⟩,⟨⟨Z724,(R Z5172 u78 78),Z724,Z724⟩,⟨(R u107 Z1815 107),Z6788,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2529 49),(R Z7491 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z820,(R (R Z5218 u56 56) u120 120),Z820,Z820⟩,⟨Z1876,(R (R Z6847 u28 28) u64 64),Z1876,Z1876⟩,⟨(R u113 Z2604 113),Z7570,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z181,Z4348,Z181,Z181⟩,⟨Z1039,Z5763,Z1039,Z1039⟩,⟨Z2053,(R Z6995 u28 28),Z2053,Z2053⟩,⟨Z2942,(R Z7754 u28 28),Z2942,Z2942⟩⟩,⟨⟨Z353,Z4779,Z353,Z353⟩,⟨Z1218,Z6174,Z1218,Z1218⟩,⟨(R u107 Z2240 107),(R (R Z7256 u28 28) u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3293⟩,⟨⟨(R u107 Z545 107),(R (R Z5038 u56 56) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6492 u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7391 u16 16) u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3978 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z894 26),(R (R Z5299 u56 56) u120 120),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u109 Z1931 109),(R Z6918 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7617 u64 64),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z231 65),Z4592,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1099,(R (R Z5785 u56 56) u120 120),Z1099,Z1099⟩,⟨Z2088,(R Z7053 u16 16),Z2088,Z2088⟩,⟨(R (R Z2998 u90 90) u124 124),(R Z7836 u64 64),(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨Z383,Z4867,Z383,Z383⟩,⟨(R u26 Z1317 26),(R Z6248 u16 16),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2275 107),(R Z7300 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3352⟩,⟨⟨Z597,(R Z5068 u78 78),Z597,Z597⟩,⟨Z1669,Z6646,Z1669,Z1669⟩,⟨Z2484,(R Z7422 u64 64),Z2484,Z2484⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4088,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z990,Z5410,Z990,Z990⟩,⟨Z1982,Z6938,Z1982,Z1982⟩,⟨(R Z2756 u56 56),(R Z7648 u28 28),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z273,(R (R Z4696 u56 56) u120 120),Z273,Z273⟩,⟨(R u94 Z1132 94),(R (R Z5834 u56 56) u120 120),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2176,(R Z7175 u16 16),Z2176,Z2176⟩,(R u109 Z3143 109)⟩,⟨⟨Z400,(R Z4911 u78 78),Z400,Z400⟩,⟨(R u94 (R u93 Z1495 93) 94),(R (R Z6292 u16 16) u64 64),(R u94 (R u93 Z1495 93) 94),(R u94 (R u93 Z1495 93) 94)⟩,⟨(R u109 Z2315 109),(R Z7325 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3434⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5153 u56 56) u78 78) u120 120),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1771,(R Z6764 u16 16),Z1771,Z1771⟩,⟨(R u113 Z2516 113),(R Z7450 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3722⟩⟩,⟨⟨⟨Z158,(R (R (R Z4175 u56 56) u78 78) u120 120),Z158,Z158⟩,⟨Z1023,Z5497,Z1023,Z1023⟩,⟨Z2018,Z6967,Z2018,Z2018⟩,⟨Z2787,(R Z7693 u28 28),Z2787,Z2787⟩⟩,⟨⟨(R Z321 u23 23),Z4746,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1184 87),(R Z5966 u16 16),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u43 Z2214 43),(R Z7217 u28 28),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u94 Z3200 94)⟩,⟨⟨Z472,Z4961,Z472,Z472⟩,⟨Z1582,Z6350,Z1582,Z1582⟩,⟨(R u45 Z2334 45),(R Z7349 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3491⟩,⟨⟨(R Z749 u16 16),(R Z5181 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1830 107),Z6801,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2549 113),Z7507,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z824 u78 78),Z5269,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1884,(R Z6883 u64 64),Z1884,Z1884⟩,⟨(R u113 Z2616 113),Z7576,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z187,Z4556,Z187,Z187⟩,⟨(R (R Z1063 u23 23) u29 29),Z5768,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z2060,(R Z6999 u28 28),Z2060,Z2060⟩,⟨(R u60 Z2958 60),(R Z7759 u28 28),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z359,Z4793,Z359,Z359⟩,⟨(R u87 Z1230 87),(R Z6194 u28 28),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7282 u64 64),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨(R Z559 u91 91),Z5045,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u94 Z1653 94),Z6518,(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7398,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4010,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z930 u90 90),Z5306,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1956,(R (R Z6922 u16 16) u28 28),Z1956,Z1956⟩,⟨(R u49 Z2694 49),Z7628,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z244,Z4616,Z244,Z244⟩,⟨Z1107,(R (R Z5798 u56 56) u120 120),Z1107,Z1107⟩,⟨Z2097,(R Z7066 u16 16),Z2097,Z2097⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z7845 u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨Z387,Z4878,Z387,Z387⟩,⟨(R u27 Z1371 27),(R (R Z6253 u16 16) u28 28),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2299 45),(R Z7304 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3373⟩,⟨⟨Z605,(R Z5078 u78 78),Z605,Z605⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6710 u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2495 49),Z7427,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4120,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z996,Z5467,Z996,Z996⟩,⟨Z1987,(R Z6945 u64 64),Z1987,Z1987⟩,⟨Z2769,Z7669,Z2769,Z2769⟩⟩,⟨⟨Z285,Z4708,Z285,Z285⟩,⟨(R u94 Z1136 94),(R (R Z5848 u56 56) u120 120),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2196,(R Z7182 u16 16),Z2196,Z2196⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z404,(R (R (R Z4917 u56 56) u78 78) u120 120),Z404,Z404⟩,⟨(R u94 (R u93 Z1499 93) 94),Z6304,(R u94 (R u93 Z1499 93) 94),(R u94 (R u93 Z1499 93) 94)⟩,⟨(R u109 Z2322 109),(R Z7329 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3452⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1778,(R (R Z6769 u16 16) u28 28),Z1778,Z1778⟩,⟨(R u113 Z2521 113),Z7470,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3758⟩⟩,⟨⟨⟨Z163,(R Z4186 u78 78),Z163,Z163⟩,⟨Z1027,(R (R Z5504 u56 56) u120 120),Z1027,Z1027⟩,⟨Z2026,(R Z6972 u28 28),Z2026,Z2026⟩,⟨(R u87 Z2828 87),Z7714,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z330,(R Z4751 u78 78),Z330,Z330⟩,⟨(R u87 Z1192 87),(R Z6026 u64 64),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2227 107),(R Z7228 u28 28),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3205⟩,⟨⟨Z500,Z5013,Z500,Z500⟩,⟨(R u93 Z1601 93),Z6422,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 Z2338 45),(R (R Z7355 u16 16) u28 28),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3505⟩,⟨⟨Z764,(R Z5186 u78 78),Z764,Z764⟩,⟨Z1841,Z6814,Z1841,Z1841⟩,⟨(R u113 Z2553 113),(R Z7512 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5275,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1888,Z6902,Z1888,Z1888⟩,⟨(R u60 Z2648 60),(R Z7587 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z191,Z4568,Z191,Z191⟩,⟨(R (R Z1068 u23 23) u29 29),Z5774,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R Z2072 u56 56),(R Z7021 u64 64),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u26 Z2965 26),(R (R Z7765 u28 28) u64 64),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z366,Z4811,Z366,Z366⟩,⟨Z1239,(R Z6230 u64 64),Z1239,Z1239⟩,⟨(R u43 Z2249 43),(R Z7289 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5052 u56 56) u120 120),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1658,(R Z6550 u28 28),Z1658,Z1658⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7410 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4032,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z934 u90 90),(R (R Z5323 u56 56) u120 120),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1965,(R Z6928 u16 16),Z1965,Z1965⟩,⟨(R u113 Z2714 113),Z7636,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z262,(R (R Z4636 u56 56) u120 120),Z262,Z262⟩,⟨(R Z1121 u30 30),Z5810,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R Z2101 u120 120),(R Z7097 u28 28),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z392,Z4887,Z392,Z392⟩,⟨(R (R Z1460 u90 90) u91 91),(R Z6274 u16 16),(R (R Z1460 u90 90) u91 91),(R (R Z1460 u90 90) u91 91)⟩,⟨(R u45 Z2307 45),(R Z7308 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3385⟩,⟨⟨Z610,(R Z5086 u78 78),Z610,Z610⟩,⟨Z1731,Z6719,Z1731,Z1731⟩,⟨(R u113 Z2508 113),(R Z7433 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4156 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1005,Z5475,Z1005,Z1005⟩,⟨Z1991,Z6955,Z1991,Z1991⟩,⟨Z2779,Z7678,Z2779,Z2779⟩⟩,⟨⟨(R Z294 u78 78),Z4730,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u94 Z1141 94),Z5856,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2202,Z7189,Z2202,Z2202⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4927,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u93 Z1547 93) 94),(R Z6312 u28 28),(R u94 (R u93 Z1547 93) 94),(R u94 (R u93 Z1547 93) 94)⟩,⟨(R u109 Z2326 109),(R (R Z7333 u16 16) u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3458⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5167 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1782,(R (R Z6778 u16 16) u64 64),Z1782,Z1782⟩,⟨(R u49 Z2525 49),Z7484,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3763⟩⟩,⟨⟨⟨Z167,(R (R Z4240 u56 56) u120 120),Z167,Z167⟩,⟨Z1031,Z5754,Z1031,Z1031⟩,⟨Z2043,Z6978,Z2043,Z2043⟩,⟨(R u87 Z2833 87),(R Z7729 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4760 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1196 87),Z6050,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2232 107),Z7236,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z509 u90 90),Z5019,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1608,Z6442,Z1608,Z1608⟩,⟨(R u109 Z2358 109),(R (R Z7360 u16 16) u28 28),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3521⟩,⟨⟨Z775,Z5198,Z775,Z775⟩,⟨Z1853,Z6825,Z1853,Z1853⟩,⟨(R u113 Z2557 113),(R Z7527 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,Z5214,Z811,Z811⟩,⟨Z1869,(R Z6843 u28 28),Z1869,Z1869⟩,⟨(R u49 Z2588 49),(R Z7566 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z176,Z4330,Z176,Z176⟩,⟨Z1036,Z5760,Z1036,Z1036⟩,⟨Z2049,Z6988,Z2049,Z2049⟩,⟨(R u113 Z2928 113),(R Z7750 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u87 Z345 87),Z4768,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1212,(R Z6100 u64 64),Z1212,Z1212⟩,⟨(R u107 Z2237 107),(R Z7250 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3261⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z5030,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1625,Z6466,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7386 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5288 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1924 109),Z6913,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7596 u28 28) u64 64),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z225 65),Z4582,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1095,Z5781,Z1095,Z1095⟩,⟨Z2082,(R Z7033 u64 64),Z2082,Z2082⟩,⟨(R (R Z2995 u90 90) u124 124),(R Z7822 u64 64),(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩,⟨⟨Z380,Z4863,Z380,Z380⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z6242 u16 16),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u107 Z2270 107),(R Z7296 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3328⟩,⟨⟨Z593,(R Z5064 u78 78),Z593,Z593⟩,⟨(R u94 Z1666 94),(R (R Z6568 u28 28) u64 64),(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨Z2481,Z7416,Z2481,Z2481⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4060,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z981 87),(R (R Z5393 u56 56) u120 120),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1976,Z6934,Z1976,Z1976⟩,⟨Z2734,(R Z7644 u28 28),Z2734,Z2734⟩⟩,⟨⟨Z270,(R (R Z4680 u56 56) u120 120),Z270,Z270⟩,⟨Z1128,(R (R Z5828 u56 56) u120 120),Z1128,Z1128⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7169 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u45 Z3119 45)⟩,⟨⟨Z397,(R (R Z4900 u56 56) u120 120),Z397,Z397⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z6288 u16 16),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 Z2312 45),(R Z7320 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3399⟩,⟨⟨Z616,(R Z5150 u78 78),Z616,Z616⟩,⟨Z1756,Z6752,Z1756,Z1756⟩,⟨(R u113 Z2513 113),(R Z7447 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4172 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1019,Z5487,Z1019,Z1019⟩,⟨Z1996,Z6963,Z1996,Z1996⟩,⟨(R Z2784 u120 120),(R Z7687 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z299 u78 78),Z4741,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1180 87),(R (R Z5865 u56 56) u120 120),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u43 Z2210 43),Z7203,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3195⟩,⟨⟨Z459,Z4946,Z459,Z459⟩,⟨Z1572,Z6344,Z1572,Z1572⟩,⟨(R u45 Z2331 45),(R (R Z7342 u16 16) u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3465⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5174 u56 56) u78 78) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1818 107),(R Z6792 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2530 49),Z7497,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z821,Z5220,Z821,Z821⟩,⟨Z1877,(R Z6862 u64 64),Z1877,Z1877⟩,⟨(R u113 Z2605 113),Z7571,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z184,Z4352,Z184,Z184⟩,⟨Z1040,(R (R Z5764 u56 56) u120 120),Z1040,Z1040⟩,⟨Z2054,(R Z6996 u28 28),Z2054,Z2054⟩,⟨Z2946,(R Z7755 u28 28),Z2946,Z2946⟩⟩,⟨⟨Z354,(R (R Z4780 u56 56) u120 120),Z354,Z354⟩,⟨(R (R Z1224 u23 23) u56 56),Z6176,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u107 Z2241 107),(R Z7271 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3294⟩,⟨⟨(R u107 Z547 107),Z5041,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z6494 u28 28),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7393 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3980 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z906,Z5301,Z906,Z906⟩,⟨Z1939,(R Z6919 u16 16),Z1939,Z1939⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7622 u64 64),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4596,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1101,Z5788,Z1101,Z1101⟩,⟨Z2090,(R Z7055 u16 16),Z2090,Z2090⟩,⟨(R u107 Z3037 107),(R Z7839 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z384,Z4870,Z384,Z384⟩,⟨(R u26 Z1327 26),(R Z6249 u16 16),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2277 107),(R Z7301 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3357⟩,⟨⟨Z602,(R (R (R Z5069 u56 56) u78 78) u120 120),Z602,Z602⟩,⟨Z1671,(R Z6650 u64 64),Z1671,Z1671⟩,⟨Z2485,Z7423,Z2485,Z2485⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4104,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z992,(R (R Z5413 u56 56) u120 120),Z992,Z992⟩,⟨Z1983,Z6940,Z1983,Z1983⟩,⟨(R Z2757 u56 56),(R Z7650 u28 28),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z276,Z4702,Z276,Z276⟩,⟨Z1133,(R (R Z5839 u56 56) u120 120),Z1133,Z1133⟩,⟨Z2177,(R Z7176 u16 16),Z2177,Z2177⟩,(R u109 Z3145 109)⟩,⟨⟨Z401,(R Z4913 u78 78),Z401,Z401⟩,⟨(R u94 (R u93 Z1496 93) 94),Z6298,(R u94 (R u93 Z1496 93) 94),(R u94 (R u93 Z1496 93) 94)⟩,⟨(R u109 Z2316 109),(R Z7326 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3437⟩,⟨⟨(R u109 Z657 109),(R Z5155 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1772,(R Z6765 u16 16),Z1772,Z1772⟩,⟨(R u113 Z2517 113),(R Z7451 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3724⟩⟩,⟨⟨⟨Z159,(R (R (R Z4176 u56 56) u78 78) u120 120),Z159,Z159⟩,⟨Z1024,Z5498,Z1024,Z1024⟩,⟨Z2020,Z6969,Z2020,Z2020⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z7695 u28 28),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4747 u56 56) u120 120),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1186 87),Z5978,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2223 43),Z7223,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u94 Z3202 94)⟩,⟨⟨(R u26 Z475 26),(R (R Z4962 u56 56) u120 120),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u27 Z1591 27),Z6402,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u45 Z2335 45),(R Z7351 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3496⟩,⟨⟨Z752,(R Z5182 u78 78),Z752,Z752⟩,⟨Z1833,(R Z6805 u64 64),Z1833,Z1833⟩,⟨(R u113 Z2550 113),Z7508,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z826 u78 78),Z5271,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1885,(R Z6885 u16 16),Z1885,Z1885⟩,⟨(R u113 Z2617 113),(R Z7577 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z188,Z4558,Z188,Z188⟩,⟨(R (R Z1064 u23 23) u29 29),Z5769,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z2062,(R (R Z7000 u28 28) u64 64),Z2062,Z2062⟩,⟨(R u60 (R u26 Z2959 26) 60),(R (R Z7762 u28 28) u64 64),(R u60 (R u26 Z2959 26) 60),(R u60 (R u26 Z2959 26) 60)⟩⟩,⟨⟨Z360,Z4794,Z360,Z360⟩,⟨(R u87 Z1232 87),Z6206,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u43 Z2246 43),Z7283,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨Z565,(R (R Z5047 u56 56) u120 120),Z565,Z565⟩,⟨(R u94 Z1654 94),(R Z6530 u64 64),(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨Z2435,Z7399,Z2435,Z2435⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4012,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z931 u90 90),(R (R Z5308 u56 56) u120 120),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1959,(R Z6924 u16 16),Z1959,Z1959⟩,⟨(R u113 Z2708 113),(R Z7629 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z247,Z4620,Z247,Z247⟩,⟨Z1108,Z5802,Z1108,Z1108⟩,⟨(R Z2098 u120 120),(R (R Z7067 u16 16) u64 64),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R Z7848 u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨Z388,(R (R Z4879 u56 56) u120 120),Z388,Z388⟩,⟨(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R Z6254 u16 16) u28 28),(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R (R u27 Z1383 27) u28 28) u59 59)⟩,⟨(R u45 Z2300 45),(R Z7305 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3375⟩,⟨⟨Z607,(R Z5080 u78 78),Z607,Z607⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6712 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2505 49),Z7429,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4122 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z999,Z5468,Z999,Z999⟩,⟨Z1988,Z6946,Z1988,Z1988⟩,⟨Z2770,Z7671,Z2770,Z2770⟩⟩,⟨⟨Z286,(R (R Z4713 u56 56) u120 120),Z286,Z286⟩,⟨(R u94 Z1138 94),(R (R Z5849 u56 56) u120 120),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2197,(R Z7184 u16 16),Z2197,Z2197⟩,Z3158⟩,⟨⟨Z405,(R Z4919 u78 78),Z405,Z405⟩,⟨(R u94 (R u93 Z1500 93) 94),Z6306,(R u94 (R u93 Z1500 93) 94),(R u94 (R u93 Z1500 93) 94)⟩,⟨(R u109 Z2323 109),(R Z7330 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3454⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5163 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1779,(R Z6773 u16 16),Z1779,Z1779⟩,⟨Z2522,(R Z7473 u64 64),Z2522,Z2522⟩,Z3759⟩⟩,⟨⟨⟨Z164,(R Z4188 u78 78),Z164,Z164⟩,⟨Z1028,(R (R Z5505 u56 56) u120 120),Z1028,Z1028⟩,⟨Z2028,Z6974,Z2028,Z2028⟩,⟨Z2830,(R Z7722 u64 64),Z2830,Z2830⟩⟩,⟨⟨Z331,(R Z4752 u78 78),Z331,Z331⟩,⟨(R u87 Z1193 87),Z6034,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2228 107),Z7231,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3211⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z5015,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u93 Z1602 93),Z6426,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 Z2339 45),(R (R Z7356 u16 16) u28 28),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3506⟩,⟨⟨Z772,(R (R (R Z5188 u56 56) u78 78) u120 120),Z772,Z772⟩,⟨Z1847,Z6818,Z1847,Z1847⟩,⟨(R u113 Z2554 113),Z7518,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5276,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1889,Z6904,Z1889,Z1889⟩,⟨(R Z2651 u56 56),(R Z7590 u28 28),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u1 Z195 1),Z4570,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R (R Z5775 u56 56) u120 120),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z2076,(R Z7026 u64 64),Z2076,Z2076⟩,⟨Z2978,(R (R Z7767 u28 28) u64 64),Z2978,Z2978⟩⟩,⟨⟨Z369,Z4812,Z369,Z369⟩,⟨Z1244,(R Z6232 u64 64),Z1244,Z1244⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7292 u64 64),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R Z589 u28 28),(R (R Z5053 u56 56) u120 120),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u94 Z1662 94),(R Z6554 u28 28),(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7411,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4036 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,Z5377,Z936,Z936⟩,⟨Z1968,(R Z6930 u16 16),Z1968,Z1968⟩,⟨(R u113 Z2718 113),Z7638,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z263,Z4648,Z263,Z263⟩,⟨Z1122,(R (R Z5812 u56 56) u120 120),Z1122,Z1122⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7106 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3105⟩,⟨⟨Z393,(R (R Z4890 u56 56) u120 120),Z393,Z393⟩,⟨(R (R (R Z1461 u90 90) u91 91) u124 124),(R Z6277 u16 16),(R (R (R Z1461 u90 90) u91 91) u124 124),(R (R (R Z1461 u90 90) u91 91) u124 124)⟩,⟨(R u45 Z2308 45),(R Z7309 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3388⟩,⟨⟨Z612,(R Z5096 u78 78),Z612,Z612⟩,⟨Z1742,(R Z6721 u28 28),Z1742,Z1742⟩,⟨(R u113 Z2509 113),(R Z7434 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4160 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1008,(R (R Z5477 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1992,(R Z6958 u64 64),Z1992,Z1992⟩,⟨Z2780,Z7680,Z2780,Z2780⟩⟩,⟨⟨(R Z295 u78 78),Z4732,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1144,(R (R Z5858 u56 56) u120 120),Z1144,Z1144⟩,⟨Z2203,Z7190,Z2203,Z2203⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4929,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 (R u93 Z1549 93) 94),Z6322,(R u94 (R u93 Z1549 93) 94),(R u94 (R u93 Z1549 93) 94)⟩,⟨(R u109 Z2327 109),(R Z7336 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3460⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R (R Z5168 u56 56) u78 78) u120 120),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1784,Z6779,Z1784,Z1784⟩,⟨(R u49 Z2526 49),(R Z7485 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3764⟩⟩,⟨⟨⟨Z172,Z4280,Z172,Z172⟩,⟨Z1032,Z5755,Z1032,Z1032⟩,⟨Z2044,Z6980,Z2044,Z2044⟩,⟨(R Z2834 u120 120),(R Z7732 u64 64),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4763 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1197 87),Z6058,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u107 Z2233 107),(R Z7237 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3244⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z5020,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u93 (R u87 Z1612 87) 93),(R Z6446 u64 64),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u109 Z2360 109),(R (R (R Z7361 u16 16) u28 28) u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3524⟩,⟨⟨Z776,Z5203,Z776,Z776⟩,⟨Z1856,Z6827,Z1856,Z1856⟩,⟨(R u113 Z2558 113),(R Z7529 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3863,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z812,Z5216,Z812,Z812⟩,⟨Z1873,(R Z6844 u28 28),Z1873,Z1873⟩,⟨(R u113 Z2602 113),Z7567,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z177,Z4332,Z177,Z177⟩,⟨Z1037,Z5761,Z1037,Z1037⟩,⟨Z2050,(R Z6991 u64 64),Z2050,Z2050⟩,⟨(R u113 Z2934 113),(R Z7752 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u87 Z346 87),Z4769,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1213,(R Z6170 u16 16),Z1213,Z1213⟩,⟨(R u107 Z2238 107),(R Z7253 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3262⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z5032 u56 56) u120 120),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z6486,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7387 u16 16) u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5290,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1925 109),(R Z6916 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2677 u120 120),(R Z7611 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4584,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1096,Z5782,Z1096,Z1096⟩,⟨Z2084,(R Z7036 u64 64),Z2084,Z2084⟩,⟨(R (R Z2996 u90 90) u124 124),Z7828,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z381,(R (R Z4864 u56 56) u120 120),Z381,Z381⟩,⟨(R u26 Z1315 26),(R Z6244 u16 16),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2272 107),(R (R Z7297 u16 16) u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3339⟩,⟨⟨Z594,(R Z5065 u78 78),Z594,Z594⟩,⟨(R u94 Z1667 94),(R Z6628 u64 64),(R u94 Z1667 94),(R u94 Z1667 94)⟩,⟨Z2482,Z7419,Z2482,Z2482⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4082,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z986 u91 91),(R (R Z5404 u56 56) u120 120),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1979,Z6935,Z1979,Z1979⟩,⟨Z2754,(R Z7646 u28 28),Z2754,Z2754⟩⟩,⟨⟨Z271,Z4688,Z271,Z271⟩,⟨(R u94 Z1129 94),Z5830,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2155,(R Z7172 u64 64),Z2155,Z2155⟩,(R u109 Z3134 109)⟩,⟨⟨Z398,Z4903,Z398,Z398⟩,⟨(R u94 (R u93 Z1493 93) 94),(R (R Z6289 u16 16) u64 64),(R u94 (R u93 Z1493 93) 94),(R u94 (R u93 Z1493 93) 94)⟩,⟨(R u109 Z2313 109),(R Z7321 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3432⟩,⟨⟨Z617,(R Z5151 u78 78),Z617,Z617⟩,⟨Z1768,Z6760,Z1768,Z1768⟩,⟨(R u113 Z2514 113),(R Z7448 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3718⟩⟩,⟨⟨⟨Z139,(R (R (R Z4173 u56 56) u78 78) u120 120),Z139,Z139⟩,⟨Z1020,(R (R Z5490 u56 56) u120 120),Z1020,Z1020⟩,⟨Z2006,Z6964,Z2006,Z2006⟩,⟨Z2785,(R Z7690 u28 28),Z2785,Z2785⟩⟩,⟨⟨Z300,Z4743,Z300,Z300⟩,⟨(R u87 Z1181 87),Z5868,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u43 Z2211 43),Z7211,(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u94 Z3197 94)⟩,⟨⟨(R u26 Z469 26),(R (R Z4948 u56 56) u120 120),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u27 Z1578 27),(R Z6346 u64 64),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 Z2332 45),(R (R Z7343 u16 16) u28 28),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3467⟩,⟨⟨(R Z747 u16 16),(R Z5178 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1819 107),Z6794,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2531 49),Z7501,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z822,Z5221,Z822,Z822⟩,⟨Z1879,Z6879,Z1879,Z1879⟩,⟨(R u113 Z2613 113),Z7573,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z185,Z4364,Z185,Z185⟩,⟨Z1041,Z5766,Z1041,Z1041⟩,⟨Z2056,(R Z6997 u28 28),Z2056,Z2056⟩,⟨(R u60 Z2949 60),(R Z7757 u28 28),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z356,Z4782,Z356,Z356⟩,⟨(R (R Z1225 u23 23) u56 56),Z6182,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2242,Z7274,Z2242,Z2242⟩,Z3300⟩,⟨⟨(R u107 Z551 107),Z5042,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z6496 u28 28),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7394 u16 16) u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3608⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3988,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z922,(R (R Z5303 u56 56) u120 120),Z922,Z922⟩,⟨Z1943,(R Z6920 u16 16),Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z7623,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4600,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1102,Z5790,Z1102,Z1102⟩,⟨Z2093,(R Z7056 u16 16),Z2093,Z2093⟩,⟨(R u107 Z3042 107),(R Z7842 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z385,(R (R Z4872 u56 56) u120 120),Z385,Z385⟩,⟨(R (R (R u26 Z1330 26) u28 28) u30 30),(R Z6250 u16 16),(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R (R u26 Z1330 26) u28 28) u30 30)⟩,⟨(R u45 Z2297 45),(R Z7302 u16 16),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3359⟩,⟨⟨Z603,(R Z5071 u78 78),Z603,Z603⟩,⟨Z1676,Z6694,Z1676,Z1676⟩,⟨Z2486,(R Z7424 u28 28),Z2486,Z2486⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4108 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z993,(R (R Z5414 u56 56) u120 120),Z993,Z993⟩,⟨Z1984,Z6942,Z1984,Z1984⟩,⟨Z2759,(R (R Z7651 u28 28) u64 64),Z2759,Z2759⟩⟩,⟨⟨Z277,Z4704,Z277,Z277⟩,⟨Z1134,(R (R Z5843 u56 56) u120 120),Z1134,Z1134⟩,⟨Z2178,(R Z7177 u16 16),Z2178,Z2178⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z402,(R Z4915 u78 78),Z402,Z402⟩,⟨(R u94 (R u93 Z1497 93) 94),Z6300,(R u94 (R u93 Z1497 93) 94),(R u94 (R u93 Z1497 93) 94)⟩,⟨(R u109 Z2317 109),(R Z7327 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3439⟩,⟨⟨(R u109 Z659 109),(R Z5156 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1774,(R Z6766 u16 16),Z1774,Z1774⟩,⟨(R u113 Z2518 113),(R (R Z7452 u28 28) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3739⟩⟩,⟨⟨⟨Z160,(R Z4182 u78 78),Z160,Z160⟩,⟨Z1025,(R (R Z5499 u56 56) u120 120),Z1025,Z1025⟩,⟨Z2021,(R Z6970 u64 64),Z2021,Z2021⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z7696 u28 28) u64 64),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z328,Z4749,Z328,Z328⟩,⟨(R u87 Z1187 87),(R Z5990 u28 28),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R (R u43 Z2225 43) u59 59),(R Z7226 u64 64),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,(R u94 Z3203 94)⟩,⟨⟨(R u26 Z478 26),Z4965,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R Z1596 u23 23) u29 29),Z6406,(R (R Z1596 u23 23) u29 29),(R (R Z1596 u23 23) u29 29)⟩,⟨(R u45 Z2336 45),(R (R Z7352 u16 16) u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3498⟩,⟨⟨Z753,(R (R (R Z5183 u56 56) u78 78) u120 120),Z753,Z753⟩,⟨Z1837,Z6806,Z1837,Z1837⟩,⟨(R u113 Z2551 113),Z7510,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z827 u78 78),Z5272,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1886,(R Z6891 u28 28),Z1886,Z1886⟩,⟨Z2626,(R Z7578 u28 28),Z2626,Z2626⟩⟩,⟨⟨Z189,Z4560,Z189,Z189⟩,⟨(R Z1065 u23 23),(R (R Z5770 u56 56) u120 120),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2064,(R Z7015 u64 64),Z2064,Z2064⟩,⟨(R u60 (R u26 Z2961 26) 60),(R Z7763 u28 28),(R u60 (R u26 Z2961 26) 60),(R u60 (R u26 Z2961 26) 60)⟩⟩,⟨⟨Z363,Z4803,Z363,Z363⟩,⟨(R u87 Z1233 87),Z6218,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u43 Z2247 43),Z7285,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3313 u124 124)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5049,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u94 Z1655 94),(R Z6532 u64 64),(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R Z2457 u16 16),(R Z7401 u28 28),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4016,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z932,(R (R Z5309 u56 56) u120 120),Z932,Z932⟩,⟨Z1962,(R Z6925 u16 16),Z1962,Z1962⟩,⟨(R u113 Z2712 113),(R Z7632 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z251,Z4624,Z251,Z251⟩,⟨Z1111,(R (R Z5803 u56 56) u120 120),Z1111,Z1111⟩,⟨(R Z2099 u120 120),(R Z7072 u28 28),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R Z7850 u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨Z390,Z4881,Z390,Z390⟩,⟨(R (R (R u27 Z1385 27) u28 28) u59 59),(R (R Z6256 u16 16) u28 28),(R (R (R u27 Z1385 27) u28 28) u59 59),(R (R (R u27 Z1385 27) u28 28) u59 59)⟩,⟨(R u45 Z2301 45),(R (R Z7306 u16 16) u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3378⟩,⟨⟨Z608,(R Z5083 u78 78),Z608,Z608⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6715 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2506 113),Z7430,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4150 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1001,(R (R Z5469 u56 56) u120 120),Z1001,Z1001⟩,⟨Z1989,Z6947,Z1989,Z1989⟩,⟨Z2777,(R Z7672 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z289,(R (R Z4715 u56 56) u120 120),Z289,Z289⟩,⟨(R u94 Z1139 94),(R (R Z5853 u56 56) u120 120),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2200,(R Z7186 u16 16),Z2200,Z2200⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z406,(R Z4920 u78 78),Z406,Z406⟩,⟨(R u94 (R u93 Z1501 93) 94),Z6308,(R u94 (R u93 Z1501 93) 94),(R u94 (R u93 Z1501 93) 94)⟩,⟨(R u109 Z2324 109),(R (R Z7331 u16 16) u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3455⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5164 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1780,(R Z6774 u16 16),Z1780,Z1780⟩,⟨(R u49 Z2523 49),(R Z7478 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3760⟩⟩,⟨⟨⟨Z165,Z4214,Z165,Z165⟩,⟨Z1029,Z5508,Z1029,Z1029⟩,⟨Z2032,Z6975,Z2032,Z2032⟩,⟨(R u87 Z2831 87),Z7723,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4753 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1194 87),(R Z6038 u16 16),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2229 107),Z7233,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z507 u78 78),Z5016,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u87 Z1606 87),Z6430,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2356 109),(R (R Z7357 u16 16) u28 28),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3517⟩,⟨⟨Z773,(R (R (R Z5189 u56 56) u78 78) u120 120),Z773,Z773⟩,⟨Z1849,(R Z6819 u28 28),Z1849,Z1849⟩,⟨(R u113 Z2555 113),(R Z7525 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5280,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1890,Z6905,Z1890,Z1890⟩,⟨Z2664,(R Z7592 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z200 1),Z4572,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1076 93),Z5777,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2077,Z7027,Z2077,Z2077⟩,⟨Z2989,(R (R Z7768 u28 28) u64 64),Z2989,Z2989⟩⟩,⟨⟨Z372,Z4859,Z372,Z372⟩,⟨(R Z1253 u120 120),(R Z6234 u16 16),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u43 Z2251 43),(R Z7293 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3317⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5056,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u94 Z1663 94),(R Z6556 u28 28),(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨Z2477,Z7412,Z2477,Z2477⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4044,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z959 u23 23),(R (R Z5378 u56 56) u120 120),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1970,(R (R Z6931 u16 16) u64 64),Z1970,Z1970⟩,⟨(R u113 Z2719 113),Z7639,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z267,(R (R Z4660 u56 56) u120 120),Z267,Z267⟩,⟨(R u94 Z1123 94),(R (R Z5813 u56 56) u120 120),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7127 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z394,(R (R Z4894 u56 56) u120 120),Z394,Z394⟩,⟨(R (R (R Z1462 u90 90) u91 91) u124 124),(R Z6278 u16 16),(R (R (R Z1462 u90 90) u91 91) u124 124),(R (R (R Z1462 u90 90) u91 91) u124 124)⟩,⟨(R u45 Z2309 45),(R (R Z7310 u16 16) u28 28),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3390⟩,⟨⟨Z613,(R (R (R Z5098 u56 56) u78 78) u120 120),Z613,Z613⟩,⟨Z1752,Z6727,Z1752,Z1752⟩,⟨(R u113 Z2510 113),Z7440,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4166 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1016,Z5482,Z1016,Z1016⟩,⟨Z1993,Z6959,Z1993,Z1993⟩,⟨(R Z2781 u120 120),(R Z7681 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z296,(R Z4733 u78 78),Z296,Z296⟩,⟨(R u87 Z1175 87),(R (R Z5859 u56 56) u120 120),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2204,(R Z7192 u28 28),Z2204,Z2204⟩,(R u94 Z3188 94)⟩,⟨⟨(R u65 Z440 65),Z4932,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R u93 Z1554 93) 94),Z6334,(R u94 (R u93 Z1554 93) 94),(R u94 (R u93 Z1554 93) 94)⟩,⟨(R u109 Z2328 109),(R Z7338 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3462⟩,⟨⟨(R Z696 u30 30),(R Z5170 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u43 Z1789 43),Z6781,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2527 49),(R Z7488 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3765⟩⟩,⟨⟨⟨Z173,Z4294,Z173,Z173⟩,⟨Z1033,Z5756,Z1033,Z1033⟩,⟨Z2046,(R Z6981 u64 64),Z2046,Z2046⟩,⟨Z2893,(R Z7742 u28 28),Z2893,Z2893⟩⟩,⟨⟨(R u87 Z340 87),(R (R (R Z4764 u56 56) u78 78) u120 120),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1198 87),(R Z6062 u28 28),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u107 Z2234 107),(R Z7238 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3246⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z5021,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u93 (R u87 Z1613 87) 93),(R Z6448 u64 64),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u109 Z2361 109),(R Z7379 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3525⟩,⟨⟨Z808,(R (R Z5204 u56 56) u120 120),Z808,Z808⟩,⟨Z1861,(R Z6828 u64 64),Z1861,Z1861⟩,⟨Z2574,(R (R Z7530 u28 28) u64 64),Z2574,Z2574⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z813,Z5217,Z813,Z813⟩,⟨Z1875,(R Z6846 u28 28),Z1875,Z1875⟩,⟨(R u113 Z2603 113),(R Z7568 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z178,Z4340,Z178,Z178⟩,⟨Z1038,Z5762,Z1038,Z1038⟩,⟨Z2051,(R Z6994 u28 28),Z2051,Z2051⟩,⟨(R u113 Z2937 113),(R (R Z7753 u28 28) u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z348,Z4774,Z348,Z348⟩,⟨Z1215,(R Z6172 u16 16),Z1215,Z1215⟩,⟨(R u107 Z2239 107),(R Z7255 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3263⟩,⟨⟨(R u107 Z542 107),Z5034,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z6490 u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7388 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3572⟩⟩,⟨⟨⟨Z35,Z3970,Z35,Z35⟩,⟨Z883,(R (R Z5294 u56 56) u120 120),Z883,Z883⟩,⟨(R u109 Z1930 109),(R Z6917 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2678 u124 124),Z7614,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4588,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1098,(R (R Z5784 u56 56) u120 120),Z1098,Z1098⟩,⟨Z2086,(R Z7052 u64 64),Z2086,Z2086⟩,⟨(R Z2997 u90 90),(R Z7829 u64 64),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z382,Z4866,Z382,Z382⟩,⟨(R u26 Z1316 26),(R Z6246 u16 16),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2273 107),(R Z7299 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3351⟩,⟨⟨Z596,(R Z5067 u78 78),Z596,Z596⟩,⟨Z1668,Z6638,Z1668,Z1668⟩,⟨Z2483,Z7421,Z2483,Z2483⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4084,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z989,(R (R Z5408 u56 56) u120 120),Z989,Z989⟩,⟨Z1981,(R Z6936 u28 28),Z1981,Z1981⟩,⟨(R Z2755 u56 56),(R Z7647 u28 28),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z272,Z4692,Z272,Z272⟩,⟨(R u94 Z1130 94),(R (R Z5833 u56 56) u120 120),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2175,(R Z7173 u16 16),Z2175,Z2175⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z399,(R Z4904 u78 78),Z399,Z399⟩,⟨(R u94 (R u93 Z1494 93) 94),(R (R Z6290 u16 16) u64 64),(R u94 (R u93 Z1494 93) 94),(R u94 (R u93 Z1494 93) 94)⟩,⟨(R u109 Z2314 109),(R (R Z7322 u16 16) u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3433⟩,⟨⟨Z618,(R Z5152 u78 78),Z618,Z618⟩,⟨Z1770,(R Z6763 u64 64),Z1770,Z1770⟩,⟨(R u113 Z2515 113),(R Z7449 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3719⟩⟩,⟨⟨⟨Z141,(R (R (R Z4174 u56 56) u78 78) u120 120),Z141,Z141⟩,⟨Z1021,(R (R Z5495 u56 56) u120 120),Z1021,Z1021⟩,⟨Z2017,Z6966,Z2017,Z2017⟩,⟨(R Z2786 u120 120),(R Z7691 u28 28),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z309,Z4745,Z309,Z309⟩,⟨(R u87 Z1182 87),(R (R Z5871 u56 56) u120 120),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u43 Z2212 43),Z7215,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u94 Z3199 94)⟩,⟨⟨(R u26 Z471 26),Z4956,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u27 Z1579 27),(R Z6348 u64 64),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 Z2333 45),(R Z7348 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3488⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5179 u56 56) u78 78) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1828 107),(R Z6796 u28 28),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2532 49),(R Z7502 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z823,Z5268,Z823,Z823⟩,⟨Z1880,(R Z6880 u64 64),Z1880,Z1880⟩,⟨(R u113 Z2614 113),Z7574,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z186,Z4366,Z186,Z186⟩,⟨Z1042,Z5767,Z1042,Z1042⟩,⟨Z2058,(R Z6998 u28 28),Z2058,Z2058⟩,⟨(R u60 (R u26 Z2950 26) 60),(R (R Z7758 u28 28) u64 64),(R u60 (R u26 Z2950 26) 60),(R u60 (R u26 Z2950 26) 60)⟩⟩,⟨⟨Z357,Z4789,Z357,Z357⟩,⟨(R u87 Z1228 87),Z6186,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u43 Z2243 43),Z7276,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3306⟩,⟨⟨(R u107 Z556 107),(R (R Z5043 u56 56) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u94 Z1652 94),Z6506,(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7397 u16 16) u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3992,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z925,Z5305,Z925,Z925⟩,⟨Z1955,(R Z6921 u16 16),Z1955,Z1955⟩,⟨(R u49 Z2688 49),(R Z7626 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4608 u56 56) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1105,(R (R Z5792 u56 56) u120 120),Z1105,Z1105⟩,⟨(R Z2096 u120 120),(R (R Z7058 u16 16) u28 28),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R (R Z3047 u91 91) u124 124),Z7844,(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z386,Z4874,Z386,Z386⟩,⟨(R (R (R u26 Z1333 26) u28 28) u30 30),(R Z6252 u16 16),(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R (R u26 Z1333 26) u28 28) u30 30)⟩,⟨(R u45 Z2298 45),(R Z7303 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3372⟩,⟨⟨Z604,(R Z5072 u78 78),Z604,Z604⟩,⟨Z1678,(R Z6700 u64 64),Z1678,Z1678⟩,⟨(R u49 Z2490 49),Z7426,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3680⟩⟩,⟨⟨⟨Z87,Z4116,Z87,Z87⟩,⟨Z995,Z5466,Z995,Z995⟩,⟨Z1985,Z6944,Z1985,Z1985⟩,⟨Z2768,(R Z7666 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z283,Z4706,Z283,Z283⟩,⟨(R u94 Z1135 94),Z5846,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2179,(R (R Z7178 u16 16) u28 28),Z2179,Z2179⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z403,(R Z4916 u78 78),Z403,Z403⟩,⟨(R u94 (R u93 Z1498 93) 94),Z6302,(R u94 (R u93 Z1498 93) 94),(R u94 (R u93 Z1498 93) 94)⟩,⟨(R u109 Z2319 109),(R Z7328 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3451⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5159 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1775,(R Z6767 u16 16),Z1775,Z1775⟩,⟨(R u113 Z2519 113),(R Z7467 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3756⟩⟩,⟨⟨⟨Z161,(R Z4184 u78 78),Z161,Z161⟩,⟨Z1026,Z5502,Z1026,Z1026⟩,⟨Z2025,Z6971,Z2025,Z2025⟩,⟨Z2827,(R Z7711 u64 64),Z2827,Z2827⟩⟩,⟨⟨(R u87 Z329 87),Z4750,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1190 87),Z6022,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2226 107),Z7227,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u94 Z3204 94)⟩,⟨⟨Z489,Z5012,Z489,Z489⟩,⟨(R u93 (R u87 Z1600 87) 93),(R Z6410 u28 28),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u45 Z2337 45),(R (R Z7354 u16 16) u28 28),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3500⟩,⟨⟨Z758,(R Z5185 u78 78),Z758,Z758⟩,⟨Z1840,(R Z6808 u28 28),Z1840,Z1840⟩,⟨(R u113 Z2552 113),(R Z7511 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z829 u78 78),(R (R Z5273 u56 56) u120 120),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1887,(R Z6901 u16 16),Z1887,Z1887⟩,⟨Z2628,Z7584,Z2628,Z2628⟩⟩,⟨⟨Z190,Z4566,Z190,Z190⟩,⟨(R Z1067 u29 29),Z5772,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2067,Z7018,Z2067,Z2067⟩,⟨(R u60 (R u26 Z2962 26) 60),(R Z7764 u28 28),(R u60 (R u26 Z2962 26) 60),(R u60 (R u26 Z2962 26) 60)⟩⟩,⟨⟨Z365,(R (R Z4809 u56 56) u120 120),Z365,Z365⟩,⟨(R u87 Z1235 87),Z6227,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z7288,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R Z3314 u120 120)⟩,⟨⟨(R Z587 u16 16),Z5050,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1656,(R Z6542 u28 28),Z1656,Z1656⟩,⟨(R (R Z2458 u16 16) u64 64),Z7406,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4020,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z933 u90 90),Z5312,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1964,(R Z6927 u16 16),Z1964,Z1964⟩,⟨(R u113 Z2713 113),(R Z7633 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z261,Z4632,Z261,Z261⟩,⟨Z1114,(R (R Z5807 u56 56) u120 120),Z1114,Z1114⟩,⟨(R Z2100 u120 120),(R Z7081 u64 64),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u60 (R (R Z3076 u28 28) u59 59) 60),(R Z7851 u64 64),(R u60 (R (R Z3076 u28 28) u59 59) 60),(R u60 (R (R Z3076 u28 28) u59 59) 60)⟩⟩,⟨⟨Z391,(R (R Z4885 u56 56) u120 120),Z391,Z391⟩,⟨Z1456,(R Z6266 u16 16),Z1456,Z1456⟩,⟨(R u45 Z2306 45),(R Z7307 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3380⟩,⟨⟨Z609,(R (R (R Z5084 u56 56) u78 78) u120 120),Z609,Z609⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6718,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2507 113),Z7432,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4152 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1002,Z5473,Z1002,Z1002⟩,⟨Z1990,(R Z6949 u28 28),Z1990,Z1990⟩,⟨Z2778,(R Z7677 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z292,(R (R Z4716 u56 56) u120 120),Z292,Z292⟩,⟨Z1140,Z5855,Z1140,Z1140⟩,⟨Z2201,(R (R Z7187 u16 16) u64 64),Z2201,Z2201⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4922,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1518 93),(R Z6310 u28 28),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2325 109),(R Z7332 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3456⟩,⟨⟨(R Z693 u16 16),(R Z5166 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1781,(R Z6775 u16 16),Z1781,Z1781⟩,⟨(R u49 Z2524 49),(R Z7482 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3762⟩⟩,⟨⟨⟨Z166,(R (R Z4238 u56 56) u120 120),Z166,Z166⟩,⟨Z1030,Z5753,Z1030,Z1030⟩,⟨Z2038,Z6977,Z2038,Z2038⟩,⟨(R u87 Z2832 87),Z7728,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z333,(R Z4758 u78 78),Z333,Z333⟩,⟨(R u87 Z1195 87),Z6042,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u107 Z2230 107),Z7234,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z5017 u56 56) u120 120),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u87 Z1607 87),Z6434,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2357 109),(R (R Z7358 u16 16) u28 28),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3519⟩,⟨⟨Z774,(R Z5192 u78 78),Z774,Z774⟩,⟨Z1850,Z6824,Z1850,Z1850⟩,⟨(R u113 Z2556 113),(R Z7526 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5281 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1892 45),(R Z6907 u28 28),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2670,(R Z7593 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4574 u56 56) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z5778,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2079,(R Z7030 u64 64),Z2079,Z2079⟩,⟨(R Z2993 u124 124),(R Z7807 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z375 u16 16),Z4860,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1254,(R Z6236 u16 16),Z1254,Z1254⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7294 u16 16),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3319⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5057 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u94 Z1664 94),(R Z6562 u28 28),(R u94 Z1664 94),(R u94 Z1664 94)⟩,⟨Z2479,(R Z7413 u28 28),Z2479,Z2479⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4046,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z968 87),Z5384,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1972,Z6932,Z1972,Z1972⟩,⟨(R u113 Z2726 113),Z7641,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z268,Z4676,Z268,Z268⟩,⟨(R u94 Z1126 94),(R (R Z5819 u56 56) u120 120),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7133 u28 28),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u45 Z3111 45)⟩,⟨⟨Z395,Z4896,Z395,Z395⟩,⟨(R (R (R Z1463 u90 90) u91 91) u124 124),(R Z6280 u16 16),(R (R (R Z1463 u90 90) u91 91) u124 124),(R (R (R Z1463 u90 90) u91 91) u124 124)⟩,⟨(R u45 Z2310 45),(R Z7316 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3392⟩,⟨⟨Z614,(R Z5148 u78 78),Z614,Z614⟩,⟨Z1754,(R Z6730 u64 64),Z1754,Z1754⟩,⟨(R u113 Z2511 113),(R Z7443 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4168 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1017,(R (R Z5484 u56 56) u120 120),Z1017,Z1017⟩,⟨Z1994,Z6960,Z1994,Z1994⟩,⟨(R Z2782 u120 120),Z7683,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z297 u78 78),Z4734,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1177 87),Z5862,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2205,Z7198,Z2205,Z2205⟩,(R u94 Z3191 94)⟩,⟨⟨(R u65 Z446 65),(R (R Z4933 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1560 94),Z6336,(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨Z2329,(R Z7339 u16 16),Z2329,Z2329⟩,Z3463⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5171 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u43 Z1801 43),(R Z6783 u28 28),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2528 49),Z7489,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3769⟩⟩,⟨⟨⟨Z174,(R (R Z4300 u56 56) u120 120),Z174,Z174⟩,⟨Z1034,(R (R Z5757 u56 56) u120 120),Z1034,Z1034⟩,⟨Z2047,(R Z6982 u28 28),Z2047,Z2047⟩,⟨(R u113 Z2921 113),(R (R Z7747 u28 28) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4766 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1200 87),Z6094,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u107 Z2235 107),Z7244,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3258⟩,⟨⟨Z512,Z5023,Z512,Z512⟩,⟨(R u93 Z1614 93),Z6450,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 Z2363 109),(R (R Z7382 u16 16) u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3531⟩,⟨⟨Z809,Z5212,Z809,Z809⟩,⟨Z1866,Z6835,Z1866,Z1866⟩,⟨(R u49 Z2576 49),Z7562,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27641 ok27641)
