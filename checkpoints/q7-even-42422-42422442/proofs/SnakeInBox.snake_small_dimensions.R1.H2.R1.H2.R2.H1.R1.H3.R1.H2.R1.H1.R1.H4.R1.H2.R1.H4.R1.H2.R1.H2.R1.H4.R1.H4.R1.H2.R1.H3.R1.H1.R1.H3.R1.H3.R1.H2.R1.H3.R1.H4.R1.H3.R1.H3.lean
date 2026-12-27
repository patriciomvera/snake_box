import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s28204 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 900827138461597726) (lf 155655) (lf 155655)) (node (lf 1400995) (lf 927843784262795322) (lf 1400995) (lf 1400995)) (node (lf 15772262603) (lf 1062946278613024782) (lf 15772262603) (lf 15772262603)) (lf 140203773452495)) (node (node (lf 900803497552822404) (lf 7822104113566684741648) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16308986035) (lf 950352989795991572) (lf 16308986035) (lf 16308986035)) (node (lf 6510223437) (lf 107763951992900) (lf 6510223437) (lf 6510223437)) (lf 140754267504860)) (node (node (lf 97317584773263) (lf 810731502253277208) (lf 97317584773263) (lf 97317584773263)) (node (lf 138001528610995) (lf 950373883738456132) (lf 138001528610995) (lf 138001528610995)) (node (lf 6510288921) (lf 1153055656032239652) (lf 6510288921) (lf 6510288921)) (lf 3375425)) (node (node (lf 31337759285257) (lf 116554675683356) (lf 31337759285257) (lf 31337759285257)) (node (lf 614467) (lf 1044916486805815308) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 1062977069367787600) (lf 1990891) (lf 1990891)) (lf 3506559))) (node (node (node (lf 1089541) (lf 1144013272338382900) (lf 1089541) (lf 1089541)) (node (lf 2617548809) (lf 9371873836529263165504) (lf 2617548809) (lf 2617548809)) (node (lf 114912724082885) (lf 6789140490831622602772) (lf 114912724082885) (lf 114912724082885)) (lf 7852679221)) (node (node (lf 42333143965709) (lf 9371657637358869921808) (lf 42333143965709) (lf 42333143965709)) (node (lf 7852171301) (lf 116011631378500) (lf 7852171301) (lf 7852171301)) (node (lf 696403) (lf 1098979474886524984) (lf 696403) (lf 696403)) (lf 9408965512754617893054)) (node (node (lf 7674638256168252850312) (lf 7822338305145354944536) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 483357) (lf 140753864745076) (lf 483357) (lf 483357)) (node (lf 1810643) (lf 140749300908074) (lf 1810643) (lf 1810643)) (lf 3359055)) (node (node (lf 6789122479188201341064) (lf 9371783745845017919518) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 125908377182341) (lf 6567779557548658819084) (lf 125908377182341) (lf 125908377182341)) (lf 15906676933) (lf 1144021517400522768))) (node (node (node (lf 13221798021) (lf 900827140743299136) (lf 13221798021) (lf 13221798021)) (node (lf 11879669927) (lf 1144030862041153620) (lf 11879669927) (lf 11879669927)) (node (lf 8707854107422429315212) (lf 1153035863748902932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023667)) (node (node (lf 43432789794823) (lf 7600923328666862616592) (lf 43432789794823) (lf 43432789794823)) (node (lf 1098979476296204436) (lf 140752454975524) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9003002017000365523092) (lf 1099009161700474990) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3490065)) (node (node (lf 46731190509573) (lf 864790088797028380) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953575583) (lf 792723703497785352) (lf 12953575583) (lf 12953575583)) (node (lf 6510321749) (lf 882806693846089784) (lf 6510321749) (lf 6510321749)) (lf 3473761)) (node (node (lf 12550627467) (lf 7822257255745224917044) (lf 12550627467) (lf 12550627467)) (node (lf 15503777927) (lf 828759097855115276) (lf 15503777927) (lf 15503777927)) (lf 15638249700) (lf 954870333587488792))) (node (node (node (lf 1140924421) (lf 954875282128011340) (lf 1140924421) (lf 1140924421)) (node (lf 855780697633505422) (lf 950357387305697292) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8781650092566125265038) (lf 936839992696242214) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2056379)) (node (node (lf 13892837519) (lf 900803493189877784) (lf 13892837519) (lf 13892837519)) (node (lf 4362543129) (lf 1098994318964588586) (lf 4362543129) (lf 4362543129)) (node (lf 1728711) (lf 1062946280089419812) (lf 1728711) (lf 1728711)) (lf 3490079)) (node (node (lf 954862087250813060) (lf 927847081589604380) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 106115691389105) (lf 8707691939896383438856) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600517712) (lf 140753327489132) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3252619)) (node (node (lf 8191210140627843104910) (lf 9371873829932193398836) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128106595131529) (lf 1153035863212032012) (lf 128106595131529) (lf 128106595131529)) (lf 1941613) (lf 116553869975580)))) (node (node (node (node (lf 1204357) (lf 837768490630152227) (lf 1204357) (lf 1204357)) (node (lf 125906229436549) (lf 1144016568389992506) (lf 125906229436549) (lf 125906229436549)) (node (lf 8634004080183119200394) (lf 738678309751390228) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1144045712696983758)) (node (node (lf 11476770955) (lf 837748699420655632) (lf 11476770955) (lf 11476770955)) (node (lf 3825639475) (lf 140752454844436) (lf 3825639475) (lf 3825639475)) (node (lf 53331750363153) (lf 130853696176238) (lf 53331750363153) (lf 53331750363153)) (lf 14093884496544902529118)) (node (node (lf 97316510998665) (lf 7527109335172172431384) (lf 97316510998665) (lf 97316510998665)) (node (lf 138001260109995) (lf 1062965524495695952) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368585) (lf 8707691956389057855526) (lf 14564368585) (lf 14564368585)) (lf 3547567)) (node (node (lf 10330573028832560988168) (lf 7379508364282998194206) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1613893) (lf 747685508469276684) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 1099008067020685420) (lf 1990819) (lf 1990819)) (lf 810737552788455440))) (node (node (node (lf 4630618117) (lf 878307492936286266) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 7600977402648716738632) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 6567806583544469602324) (lf 130305886871693) (lf 130305886871693)) (lf 13724904574675183108148)) (node (node (lf 112709673787525) (lf 7822230214356251344912) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702591025331) (lf 15571083424) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728659) (lf 936856485370658884) (lf 1728659) (lf 1728659)) (lf 3187075)) (node (node (lf 12013707411) (lf 9371900836136794882072) (lf 12013707411) (lf 12013707411)) (node (lf 434205) (lf 1044912088490803208) (lf 434205) (lf 434205)) (node (lf 1827027) (lf 9002839863767970807850) (lf 1827027) (lf 1827027)) (lf 3539279)) (node (node (lf 7969822190145161576584) (lf 7822284265248361283614) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8412670170696942895236) (lf 8707601870102859120652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15369543845) (lf 810731500307120152))) (node (node (node (lf 2617368583) (lf 954868679756480547) (lf 2617368583) (lf 2617368583)) (node (lf 12819243175) (lf 122607358771208) (lf 12819243175) (lf 12819243175)) (node (lf 100948774286038799349235726) (lf 96768030408740) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7986913337)) (node (node (lf 113809185431691) (lf 7527172381168909221904) (lf 113809185431691) (lf 113809185431691)) (node (lf 16577405107) (lf 140752454991910) (lf 16577405107) (lf 16577405107)) (node (lf 680007) (lf 792727003911766052) (lf 680007) (lf 680007)) (lf 3293461)) (node (node (lf 83418980840616371656237060) (lf 954862082686615580) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12819325087) (lf 8707610875103090622472) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 127556100948030) (lf 6241820701) (lf 6241820701)) (lf 3309923)) (node (node (lf 1302559) (lf 7527136372163099492404) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 1062946278478807052) (lf 40136939708425) (lf 40136939708425)) (lf 15638233288) (lf 98966985670684))) (node (node (node (lf 4899086345) (lf 954876383787122766) (lf 4899086345) (lf 4899086345)) (node (lf 12953460881) (lf 1062965519932293132) (lf 12953460881) (lf 12953460881)) (node (lf 53331750412365) (lf 140748629737510) (lf 53331750412365) (lf 53331750412365)) (lf 16846315707)) (node (node (lf 44531361898509) (lf 83569326391320) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953526453) (lf 116012436815952) (lf 12953526453) (lf 12953526453)) (node (lf 2023647) (lf 9002812838871671652388) (lf 2023647) (lf 2023647)) (lf 3260711)) (node (node (lf 2080563207) (lf 918844280247222300) (lf 2080563207) (lf 2080563207)) (node (lf 141300197744817) (lf 1044949471886704648) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401457315920) (lf 9003074055346641010738) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3449251)) (node (node (lf 106113677910169) (lf 7379562422871689527354) (lf 106113677910169) (lf 106113677910169)) (node (lf 7969930299079227113608) (lf 140753058758668) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906726093) (lf 10939531292)))) (node (node (node (node (lf 1204359) (lf 864790095440904244) (lf 1204359) (lf 1204359)) (node (lf 1026919682161262724) (lf 900825485033406528) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535388872717) (lf 828750302298963988) (lf 44535388872717) (lf 44535388872717)) (lf 202317522370640)) (node (node (lf 13624270987) (lf 927820693310242832) (lf 13624270987) (lf 13624270987)) (node (lf 3557187605) (lf 122606687879206) (lf 3557187605) (lf 3557187605)) (node (lf 114912858316945) (lf 127555295510578) (lf 114912858316945) (lf 114912858316945)) (lf 115457101795695841518534718)) (node (node (lf 114910844559501) (lf 7379562404179991855128) (lf 114910844559501) (lf 114910844559501)) (node (lf 1126004372998013082) (lf 129757943062636) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 761931) (lf 1071984265803972646) (lf 761931) (lf 761931)) (lf 3293509)) (node (node (lf 101715631349911) (lf 810734800788160542) (lf 101715631349911) (lf 101715631349911)) (node (lf 97926681115943859833552900) (lf 882793497290637324) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7315693637) (lf 837748700024881168))) (node (node (node (lf 10000343173) (lf 927848738104918074) (lf 10000343173) (lf 10000343173)) (node (lf 1053944578863022218) (lf 9371900862525073948744) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306155323533) (lf 828759098391986196) (lf 130306155323533) (lf 130306155323533)) (lf 16443547829)) (node (node (lf 112159850864778) (lf 7379535378184181071888) (lf 112159850864778) (lf 112159850864778)) (node (lf 101716973625493) (lf 134154579869812) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632900) (lf 1062963872007028816) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3293443)) (node (node (lf 29138736029715) (lf 864777994168942620) (lf 29138736029715) (lf 29138736029715)) (node (lf 69823350956091) (lf 7674512142180183867400) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728715) (lf 1044949474168406058) (lf 1728715) (lf 1728715)) (lf 3359063)) (node (node (lf 1946378259) (lf 7822338308443889827870) (lf 1946378259) (lf 1946378259)) (node (lf 6912811079) (lf 1153012773467504652) (lf 6912811079) (lf 6912811079)) (lf 16577798375) (lf 878304192119652376))) (node (node (node (lf 13355786375) (lf 107215269396544) (lf 13355786375) (lf 13355786375)) (node (lf 16040583345) (lf 140752454746120) (lf 16040583345) (lf 16040583345)) (node (lf 114912858300615) (lf 936838893184614436) (lf 114912858300615) (lf 114912858300615)) (lf 206716105588792)) (node (node (lf 10671497359) (lf 927820694518611984) (lf 10671497359) (lf 10671497359)) (node (lf 1107989974287270038) (lf 950360687853895722) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 581655) (lf 1044928583044513828) (lf 581655) (lf 581655)) (lf 3473689)) (node (node (lf 99516071190661) (lf 900822184887795740) (lf 99516071190661) (lf 99516071190661)) (node (lf 140200551866527) (lf 1153014972222357512) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810637) (lf 140750643134532) (lf 1810637) (lf 1810637)) (lf 3441009)) (node (node (lf 10551960982613777399822) (lf 9371810779537410097204) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12101460473106039095304) (lf 1044936278015410188) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 15906726091) (lf 105564055535644))) (node (node (node (lf 110510650499207) (lf 116561319559252) (lf 110510650499207) (lf 110510650499207)) (node (lf 11289920812058490978322) (lf 122606285078542) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 5436465225) (lf 936842191719497770) (lf 5436465225) (lf 5436465225)) (lf 16846332141)) (node (node (lf 1225023080250851340) (lf 7084261376612771282968) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 105565532881048) (lf 129757338796140) (lf 105565532881048) (lf 105565532881048)) (node (lf 2023575) (lf 1153025969217847332) (lf 2023575) (lf 2023575)) (lf 3195187)) (node (node (lf 1253527) (lf 1144024264971190300) (lf 1253527) (lf 1253527)) (node (lf 141300197695649) (lf 1153035862943596552) (lf 141300197695649) (lf 141300197695649)) (node (lf 1925349) (lf 1071984267011932216) (lf 1925349) (lf 1925349)) (lf 3187075)) (node (node (lf 105563922088088) (lf 864793389479493690) (lf 105563922088088) (lf 105563922088088)) (node (lf 8560262142083443753096) (lf 738678309348737038) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8523735147) (lf 139646432993308)))) (node (node (node (node (lf 1597579) (lf 927848737702264884) (lf 1597579) (lf 1597579)) (node (lf 1892519) (lf 918839883542921280) (lf 1892519) (lf 1892519)) (node (lf 100344237589254090412032012) (lf 1098966279941685268) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16443662515)) (node (node (lf 1155085) (lf 6641539514444890226704) (lf 1155085) (lf 1155085)) (node (lf 3825639445) (lf 14966718624) (lf 3825639445) (lf 3825639445)) (node (lf 941365585509941392) (lf 936849888300892216) (lf 941365585509941392) (lf 941365585509941392)) (lf 9445881521099734106334)) (node (node (lf 114910844690577) (lf 864774697781821464) (lf 114910844690577) (lf 114910844690577)) (node (lf 532539) (lf 17181769951) (lf 532539) (lf 532539)) (node (lf 614427) (lf 936845490925469738) (lf 614427) (lf 614427)) (lf 3539273)) (node (node (lf 101715094446217) (lf 7527109338470707314718) (lf 101715094446217) (lf 101715094446217)) (node (lf 125908377215173) (lf 1098966279404814348) (lf 125908377215173) (lf 125908377215173)) (lf 16443580645) (lf 918841536031588368))) (node (node (node (lf 11074117765) (lf 1144016568389681187) (lf 11074117765) (lf 11074117765)) (node (lf 303117) (lf 954875277631717452) (lf 303117) (lf 303117)) (node (lf 8707854109071898132676) (lf 1153019371074240532) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974963)) (node (node (lf 17043571204107) (lf 837748701971038224) (lf 17043571204107) (lf 17043571204107)) (node (lf 828761849185206420) (lf 122607359000612) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9003002018649834406084) (lf 134155989155956) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3514795)) (node (node (lf 29139004497941) (lf 954849988058529820) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953575611) (lf 936836692550746120) (lf 12953575611) (lf 12953575611)) (node (lf 1663131) (lf 140753059004458) (lf 1663131) (lf 1663131)) (lf 3318163)) (node (node (lf 10671579283) (lf 7084387492795500675124) (lf 10671579283) (lf 10671579283)) (node (lf 15503794375) (lf 7674611223571009454092) (lf 15503794375) (lf 15503794375)) (lf 16577781927) (lf 878307490654584856))) (node (node (node (lf 7305658333200028598407) (lf 954873085252239432) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040419495) (lf 122606285062156) (lf 16040419495) (lf 16040419495)) (node (lf 131405532684431) (lf 1098968479770247204) (lf 131405532684431) (lf 131405532684431)) (lf 8523833403)) (node (node (lf 113810124955787) (lf 711652306021744664) (lf 113810124955787) (lf 113810124955787)) (node (lf 1515577) (lf 1004417077522071594) (lf 1515577) (lf 1515577)) (node (lf 1827033) (lf 855780697230000164) (lf 1827033) (lf 1827033)) (lf 3440925)) (node (node (lf 810731505810817156) (lf 102261024309276) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 17114325151) (lf 1062946278210371592) (lf 17114325151) (lf 17114325151)) (node (lf 778271) (lf 129757942775916) (lf 778271) (lf 778271)) (lf 3178869)) (node (node (lf 88521357582479) (lf 918833286473154612) (lf 88521357582479) (lf 88521357582479)) (node (lf 110514274869385) (lf 1153029266142167052) (lf 110514274869385) (lf 110514274869385)) (lf 16040943787) (lf 112161125400604))) (node (node (node (lf 110511187370117) (lf 6641512492847125954576) (lf 110511187370117) (lf 110511187370117)) (node (lf 16308936883) (lf 1062972117136277518) (lf 16308936883) (lf 16308936883)) (node (lf 5436465169) (lf 140748898172970) (lf 5436465169) (lf 5436465169)) (lf 16443613405)) (node (node (lf 88520417992845) (lf 7379508360984463310872) (lf 88520417992845) (lf 88520417992845)) (node (lf 8254906427) (lf 127557510299704) (lf 8254906427) (lf 8254906427)) (node (lf 729173) (lf 1062977066414997540) (lf 729173) (lf 729173)) (lf 3244351)) (node (node (lf 1302679) (lf 1144026463994478620) (lf 1302679) (lf 1302679)) (node (lf 1153027620231119008) (lf 792711609138135052) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925351) (lf 1044949475913236548) (lf 1925351) (lf 1925351)) (lf 3383707)) (node (node (lf 352291) (lf 900822186498523194) (lf 352291) (lf 352291)) (node (lf 5167996939) (lf 140748226936846) (lf 5167996939) (lf 5167996939)) (lf 8523735119) (lf 837759151492251678))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954870333990141982) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 9371873833230728282170) (lf 1466531) (lf 1466531)) (node (lf 13758980235) (lf 1071953477867782158) (lf 13758980235) (lf 13758980235)) (lf 17114718439)) (node (node (lf 1006739467) (lf 684626314640162832) (lf 1006739467) (lf 1006739467)) (node (lf 16308920467) (lf 127557510004756) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395921) (lf 114361021759568) (lf 53331750395921) (lf 53331750395921)) (lf 137455329968348)) (node (node (lf 114909770817679) (lf 9371756720948718764056) (lf 114909770817679) (lf 114909770817679)) (node (lf 105015911211163) (lf 127557510398020) (lf 105015911211163) (lf 105015911211163)) (node (lf 729161) (lf 936845490657034278) (lf 729161) (lf 729161)) (lf 3440961)) (node (node (lf 10330428896601853558792) (lf 1144030862041055260) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1614019) (lf 9002677717688710758412) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 140753059315792) (lf 1925315) (lf 1925315)) (lf 3539327))) (node (node (node (lf 872488965) (lf 1144013269854871604) (lf 872488965) (lf 872488965)) (node (lf 3825524745) (lf 954868680561950784) (lf 3825524745) (lf 3825524745)) (node (lf 130306155323595) (lf 9002749779680795328532) (lf 130306155323595) (lf 130306155323595)) (lf 7852564565)) (node (node (lf 5167521805) (lf 6862999522521609830416) (lf 5167521805) (lf 5167521805)) (node (lf 7852171285) (lf 116012436684880) (lf 7852171285) (lf 7852171285)) (node (lf 1745107) (lf 140749837697080) (lf 1745107) (lf 1745107)) (lf 17249067201)) (node (node (lf 7674638256168252833928) (lf 7822347312344609701912) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 532533) (lf 720652915320127496) (lf 532533) (lf 532533)) (node (lf 1810635) (lf 6789203553321033809962) (lf 1810635) (lf 1810635)) (lf 3440975)) (node (node (lf 7969714099905612644488) (lf 7379562407478526738462) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8412670172896167502018) (lf 6789140486433576091660) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15906676901) (lf 107212584484888))) (node (node (node (lf 7231862348606289805445) (lf 918839888039215168) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819243179) (lf 116009215262728) (lf 12819243179) (lf 12819243179)) (node (lf 8707854109071898083468) (lf 9003074038853966594068) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17114783975)) (node (node (lf 9961593097067773902854) (lf 7822284257551779889168) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12819308723) (lf 950352991003951142) (lf 12819308723) (lf 12819308723)) (node (lf 729159) (lf 140753461575790) (lf 729159) (lf 729159)) (lf 3522833)) (node (node (lf 46732801187861) (lf 900818886352863260) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114341567) (lf 7674584199774221926408) (lf 17114341567) (lf 17114341567)) (node (lf 6510321741) (lf 936849889374634040) (lf 6510321741) (lf 6510321741)) (lf 3490145)) (node (node (lf 837756402512576650) (lf 837768493180338228) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8486430125394151096454) (lf 882802293383659532) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 128108541542600) (lf 107212585041944))) (node (node (node (lf 4899020805) (lf 954875284275494988) (lf 4899020805) (lf 4899020805)) (node (lf 1071961176731369614) (lf 950367282910494732) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8781650092016033906830) (lf 127554490204198) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17114816755)) (node (node (lf 7600770206283894702214) (lf 918817891967795224) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 532537) (lf 140751649718314) (lf 532537) (lf 532537)) (node (lf 2023635) (lf 1098975077108449316) (lf 2023635) (lf 2023635)) (lf 3522847)) (node (node (lf 1237015) (lf 954868679756480540) (lf 1237015) (lf 1237015)) (node (lf 106115691389089) (lf 1153022668803866632) (lf 106115691389089) (lf 106115691389089)) (node (lf 12986944728738600517712) (lf 140753461706862) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375481)) (node (node (lf 8191210140627843072142) (lf 954862083492184116) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128107132035209) (lf 1062977064804384780) (lf 128107132035209) (lf 128107132035209)) (lf 893035) (lf 116559171977244)))) (node (node (node (node (lf 1335429) (lf 837768497676632116) (lf 1335429) (lf 1335429)) (node (lf 98967120789636) (lf 7527172407557188288576) (lf 98967120789636) (lf 98967120789636)) (node (lf 1679437) (lf 765699907515662356) (lf 1679437) (lf 1679437)) (lf 7449976913)) (node (node (lf 13624254603) (lf 864770297587531792) (lf 13624254603) (lf 13624254603)) (node (lf 31339638579221) (lf 116009483894820) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436416017) (lf 134152231059572) (lf 5436416017) (lf 5436416017)) (lf 14093884496544902398014)) (node (node (lf 114908697043081) (lf 7600896311467144855576) (lf 114908697043081) (lf 114908697043081)) (node (lf 855786745484361882) (lf 1062972121565462608) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564368537) (lf 1153022670817132582) (lf 14564368537) (lf 14564368537)) (lf 3178821)) (node (node (lf 10330573028832560971784) (lf 7527082316872943042590) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 46734412161093) (lf 765699906978791436) (lf 46734412161093) (lf 46734412161093)) (lf 1597603) (lf 878300893047848976))) (node (node (node (lf 4630683653) (lf 900822190994817082) (lf 4630683653) (lf 4630683653)) (node (lf 10994736881380117200906) (lf 918844281589432392) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306155323589) (lf 6789167512429386874900) (lf 130306155323589) (lf 130306155323589)) (lf 16443662549)) (node (node (lf 79174300680324) (lf 810727104206766096) (lf 79174300680324) (lf 79174300680324)) (node (lf 99517816152213) (lf 129756533358700) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 127556503470148) (lf 1744981) (lf 1744981)) (lf 3195139)) (node (node (lf 12013756563) (lf 1143997876692320280) (lf 12013756563) (lf 12013756563)) (node (lf 1423172670513905692) (lf 1152998479547695112) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 1827019) (lf 1153022671085568042) (lf 1827019) (lf 1827019)) (lf 3391829)) (node (node (lf 7969822190145161560200) (lf 864777996316704798) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8412670172895966150788) (lf 1153011673955860492) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1892455) (lf 878300893584719896))) (node (node (node (lf 9597689991) (lf 954868685058244672) (lf 9597689991) (lf 9597689991)) (node (lf 11879637135) (lf 127557509906440) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644900102929465358) (lf 801730904363253796) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 206716105818200)) (node (node (lf 87420906365063) (lf 9371846788543219826704) (lf 87420906365063) (lf 87420906365063)) (node (lf 16577355943) (lf 116010289283114) (lf 16577355943) (lf 16577355943)) (node (lf 679959) (lf 6567806592340562624548) (lf 679959) (lf 679959)) (lf 3375385)) (node (node (lf 99516071190675) (lf 98962489376796) (lf 99516071190675) (lf 99516071190675)) (node (lf 17114325179) (lf 1153012773199069192) (lf 17114325179) (lf 17114325179)) (node (lf 6241755165) (lf 1062953977476120638) (lf 6241755165) (lf 6241755165)) (lf 3342691)) (node (node (lf 34636696838159) (lf 7600923348458071916596) (lf 34636696838159) (lf 34636696838159)) (node (lf 44535120437257) (lf 1098975075497836556) (lf 44535120437257) (lf 44535120437257)) (lf 7449960523) (lf 107214463729692))) (node (node (node (lf 4899151881) (lf 113262784675918) (lf 4899151881) (lf 4899151881)) (node (lf 12886352016) (lf 1098994316951322636) (lf 12886352016) (lf 12886352016)) (node (lf 5436465229) (lf 96768433061930) (lf 5436465229) (lf 5436465229)) (lf 16846250171)) (node (node (lf 44531361898505) (lf 1143997876691763224) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416622745) (lf 122609506582608) (lf 12416622745) (lf 12416622745)) (node (lf 1826967) (lf 1153019372147982372) (lf 1826967) (lf 1826967)) (lf 3457321)) (node (node (lf 10268893331) (lf 927851479636181020) (lf 10268893331) (lf 10268893331)) (node (lf 141300197744801) (lf 8707800026287440527368) (lf 141300197744801) (lf 141300197744801)) (node (lf 942183) (lf 1153055656971763762) (lf 942183) (lf 942183)) (lf 3473785)) (node (node (lf 106113677910161) (lf 7527136375461634375738) (lf 106113677910161) (lf 106113677910161)) (node (lf 8560226109437932765320) (lf 1153051256375050252) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906676941) (lf 13087014940)))) (node (node (node (node (lf 1597575) (lf 878307492533633076) (lf 1597575) (lf 1597575)) (node (lf 1026919682161262724) (lf 9371846814931498893376) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928820162573) (lf 127554087452692) (lf 59928820162573) (lf 59928820162573)) (lf 24696963152)) (node (node (lf 11476885643) (lf 954842291477118992) (lf 11476885643) (lf 11476885643)) (node (lf 7852171315) (lf 116009886548010) (lf 7852171315) (lf 7852171315)) (node (lf 114912858284177) (lf 1062947379332612146) (lf 114912858284177) (lf 114912858284177)) (lf 141304358985975)) (node (node (lf 97317584773257) (lf 7527136356769936703512) (lf 97317584773257) (lf 97317584773257)) (node (lf 1126002723126591642) (lf 130857453862995) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007709) (lf 140753058971686) (lf 1007709) (lf 1007709)) (lf 3342661)) (node (node (lf 88520954912905) (lf 9371756724247253647390) (lf 88520954912905) (lf 88520954912905)) (node (lf 117111747322053) (lf 936836692819181580) (lf 117111747322053) (lf 117111747322053)) (lf 7852564549) (lf 878304191582781456))) (node (node (node (lf 11074084997) (lf 954865386523361338) (lf 11074084997) (lf 11074084997)) (node (lf 352293) (lf 1144024264971386952) (lf 352293) (lf 352293)) (node (lf 130306960629957) (lf 1062946279015677972) (lf 130306960629957) (lf 130306960629957)) (lf 16443416757)) (node (node (lf 112159649513604) (lf 7527109330774125920272) (lf 112159649513604) (lf 112159649513604)) (node (lf 134702591025317) (lf 17181696160) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762089264516544363790356) (lf 1071971071261786192) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3318163)) (node (node (lf 29139004465171) (lf 900806791724777500) (lf 29139004465171) (lf 29139004465171)) (node (lf 69823350956063) (lf 738678308946083848) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056403) (lf 8707800044979138199594) (lf 2056403) (lf 2056403)) (lf 3424599)) (node (node (lf 1946378251) (lf 927828391100006430) (lf 1946378251) (lf 1946378251)) (node (lf 4899528711) (lf 792727002301153292) (lf 4899528711) (lf 4899528711)) (lf 15638257863) (lf 864774695634100248))) (node (node (node (lf 11208351879) (lf 1144021520621748288) (lf 11208351879) (lf 11208351879)) (node (lf 16040468623) (lf 1004380791624548364) (lf 16040468623) (lf 16040468623)) (node (lf 131405666967751) (lf 127554355986468) (lf 131405666967751) (lf 131405666967751)) (lf 206715971371064)) (node (node (lf 113810124972175) (lf 954842292282884112) (lf 113810124972175) (lf 113810124972175)) (node (lf 1107986675349635222) (lf 950363986388828202) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 974871) (lf 8707628904894762926116) (lf 974871) (lf 974871)) (lf 3490073)) (node (node (lf 117108257235077) (lf 918836583665713180) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564831) (lf 828759097586679816) (lf 1564831) (lf 1564831)) (node (lf 794719) (lf 127557308907600) (lf 794719) (lf 794719)) (lf 3457393)) (node (node (lf 10551960982613777367054) (lf 900818887963639860) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12101460473106039078920) (lf 1153022669072302092) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 15906726059) (lf 107215269134364))) (node (node (node (lf 110511187370119) (lf 1144030866671910996) (lf 110511187370119) (lf 110511187370119)) (node (lf 92487031319405306755432466) (lf 1004392886386851854) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535523123217) (lf 127554758639658) (lf 44535523123217) (lf 44535523123217)) (lf 17248985325)) (node (node (lf 1225023080250851336) (lf 7526983234382605828120) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1531963) (lf 17181597872) (lf 1531963) (lf 1531963)) (node (lf 9076798002143725928598) (lf 1044949473765752868) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3277107)) (node (node (lf 10671546515) (lf 927853678659469340) (lf 10671546515) (lf 10671546515)) (node (lf 141300197630113) (lf 1062977064535949320) (lf 141300197630113) (lf 141300197630113)) (node (lf 1990885) (lf 140753059119160) (lf 1990885) (lf 1990885)) (lf 3219847)) (node (node (lf 105563922088080) (lf 9371810782835944980538) (lf 105563922088080) (lf 105563922088080)) (node (lf 1663051) (lf 765699907113009166) (lf 1663051) (lf 1663051)) (lf 7449960527) (lf 139651063988252)))) (node (node (node (node (lf 1335443) (lf 954870335466537012) (lf 1335443) (lf 1335443)) (node (lf 15503515783) (lf 9371864829330008408128) (lf 15503515783) (lf 15503515783)) (node (lf 100344827885064449117683724) (lf 140748226986004) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 9224480056519836713138)) (node (node (lf 15944059559947) (lf 6862900443329807499280) (lf 15944059559947) (lf 15944059559947)) (node (lf 7852204085) (lf 116010826072120) (lf 7852204085) (lf 7852204085)) (node (lf 114912791199888) (lf 127555698163768) (lf 114912791199888) (lf 114912791199888)) (lf 9445881521099733975230)) (node (node (lf 6493974569610265067656) (lf 9371810764144247308312) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4362559517) (lf 140753327775852) (lf 4362559517) (lf 4362559517)) (node (lf 1007643) (lf 127555161374762) (lf 1007643) (lf 1007643)) (lf 3162443)) (node (node (lf 119307280490633) (lf 7600896314765679738910) (lf 119307280490633) (lf 119307280490633)) (node (lf 117111478853765) (lf 140748226920460) (lf 117111478853765) (lf 117111478853765)) (lf 15638241477) (lf 954852740864573456))) (node (node (node (lf 13221601413) (lf 1144016568389754938) (lf 13221601413) (lf 13221601413)) (node (lf 892965) (lf 9371900864724097204300) (lf 892965) (lf 892965)) (node (lf 8117504253868195217548) (lf 1044936278552281108) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1040503)) (node (node (lf 17043571204103) (lf 9371783738148436525072) (lf 17043571204103) (lf 17043571204103)) (node (lf 1098979476296319140) (lf 1004417077119418404) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8117540287063797563540) (lf 17181769888) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3547567)) (node (node (lf 46731190542357) (lf 86867861291036) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953575611) (lf 127554087354376) (lf 12953575611) (lf 12953575611)) (node (lf 2056347) (lf 1153051258388316202) (lf 2056347) (lf 2056347)) (lf 3375457)) (node (node (lf 10671579275) (lf 7379535397975390371892) (lf 10671579275) (lf 10671579275)) (node (lf 13490512007) (lf 1044928581433901068) (lf 13490512007) (lf 13490512007)) (lf 15503777959) (lf 918841536568459288))) (node (node (node (lf 1122313) (lf 109964249792584) (lf 1122313) (lf 1122313)) (node (lf 12819193999) (lf 950352989259120652) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092566125297862) (lf 140748495519780) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2089211)) (node (node (lf 13892706443) (lf 810731499300290584) (lf 13892706443) (lf 13892706443)) (node (lf 4362543157) (lf 127557510185002) (lf 4362543157) (lf 4362543157)) (node (lf 1777863) (lf 882802294994272292) (lf 1777863) (lf 1777863)) (lf 3359007)) (node (node (lf 954846693886673028) (lf 1144016568389681180) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1581121) (lf 140749300629512) (lf 1581121) (lf 1581121)) (node (lf 1827023) (lf 130857454403694) (lf 1827023) (lf 1827023)) (lf 3277173)) (node (node (lf 105014166282383) (lf 9371864822732938641460) (lf 105014166282383) (lf 105014166282383)) (node (lf 128106595147913) (lf 1044949472155140108) (lf 128106595147913) (lf 128106595147913)) (lf 16846250155) (lf 112163272884252))) (node (node (node (lf 110511187435657) (lf 6862873421732043227152) (lf 110511187435657) (lf 110511187435657)) (node (lf 102816485367955) (lf 140752454795278) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750395977) (lf 97868347342898) (lf 53331750395977) (lf 53331750395977)) (lf 1153058959936815324)) (node (node (lf 97316511015053) (lf 7527082313574408159256) (lf 97316511015053) (lf 97316511015053)) (node (lf 3959840811) (lf 140751649833016) (lf 3959840811) (lf 3959840811)) (node (lf 5973385241) (lf 1071984265669754916) (lf 5973385241) (lf 5973385241)) (lf 3277119)) (node (node (lf 1237127) (lf 954876376337989660) (lf 1237127) (lf 1237127)) (node (lf 1153027620231053472) (lf 720657313635139596) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1990887) (lf 8707800059272789360708) (lf 1990887) (lf 1990887)) (lf 3408255)) (node (node (lf 417827) (lf 9371846811632964010042) (lf 417827) (lf 417827)) (node (lf 5302214667) (lf 1153011674090078222) (lf 5302214667) (lf 5302214667)) (lf 140203773485263) (lf 878304192522305566))))) (node (node (node (node (node (lf 1106053) (lf 107212987695134) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 954865382027067450) (lf 1351717) (lf 1351717)) (node (lf 15772278987) (lf 1098975075632054286) (lf 15772278987) (lf 15772278987)) (lf 16040911055)) (node (node (lf 9597722763) (lf 711647907975233552) (lf 9597722763) (lf 9597722763)) (node (lf 8929061900174174208146) (lf 1098994317488193556) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5436448785) (lf 15570698400) (lf 5436448785) (lf 5436448785)) (lf 140753864851676)) (node (node (lf 114910844559503) (lf 7084387477402337886232) (lf 114910844559503) (lf 114910844559503)) (node (lf 138001528610987) (lf 1062965523690389572) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973286937) (lf 127555161341990) (lf 5973286937) (lf 5973286937)) (lf 3506497)) (node (node (lf 10330573011789929414664) (lf 139646433230876) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1630403) (lf 1153002877862707212) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1153051260938453072) (lf 1925283) (lf 1925283)) (lf 89619861569552))) (node (node (node (lf 1409359877) (lf 1144021519816441908) (lf 1409359877) (lf 1409359877)) (node (lf 3825508361) (lf 9371900858127027437632) (lf 3825508361) (lf 3825508361)) (node (lf 130305886871749) (lf 1153011674492731412) (lf 130305886871749) (lf 130305886871749)) (lf 7852564533)) (node (node (lf 5167620109) (lf 7084360451406527102992) (lf 5167620109) (lf 5167620109)) (node (lf 101716973740197) (lf 122609506451536) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728707) (lf 127556100816958) (lf 1728707) (lf 1728707)) (lf 17249059008)) (node (node (lf 3422724115) (lf 927825092565123096) (lf 3422724115) (lf 3422724115)) (node (lf 4362510365) (lf 792710509358055432) (lf 4362510365) (lf 4362510365)) (node (lf 2056413) (lf 9002812842170206535722) (lf 2056413) (lf 2056413)) (lf 3457359)) (node (node (lf 7969822190145161576596) (lf 7527136360068471586846) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7822338331541218279556) (lf 7674584201973245181964) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16443547845) (lf 878288798956634136))) (node (node (node (lf 1105927) (lf 918841539252813888) (lf 1105927) (lf 1105927)) (node (lf 11879669903) (lf 122606285029384) (lf 11879669903) (lf 11879669903)) (node (lf 61028331806735) (lf 747687708834709540) (lf 61028331806735) (lf 61028331806735)) (lf 2089207)) (node (node (lf 87420906365067) (lf 864770299735310352) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416606375) (lf 122607359016998) (lf 12416606375) (lf 12416606375)) (node (lf 974937) (lf 792724804888477732) (lf 974937) (lf 974937)) (lf 3178773)) (node (node (lf 83417800140907063963435012) (lf 918833285130780700) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953575583) (lf 1153011673687425032) (lf 12953575583) (lf 12953575583)) (node (lf 6510321693) (lf 127555698294840) (lf 6510321693) (lf 6510321693)) (lf 3514795)) (node (node (lf 1946329101) (lf 9371783757939645825076) (lf 1946329101) (lf 1946329101)) (node (lf 1646665) (lf 936845488912203788) (lf 1646665) (lf 1646665)) (lf 128108541542600) (lf 1144021517937393688))) (node (node (node (lf 1677860873) (lf 112163273048140) (lf 1677860873) (lf 1677860873)) (node (lf 1071961176731336846) (lf 950373879980359692) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1712209) (lf 1062940782262845478) (lf 1712209) (lf 1712209)) (lf 17114816747)) (node (node (lf 1187857) (lf 927825091356753944) (lf 1187857) (lf 1187857)) (node (lf 4362543129) (lf 140752455024682) (lf 4362543129) (lf 4362543129)) (node (lf 1728663) (lf 140749300858916) (lf 1728663) (lf 1728663)) (lf 3162407)) (node (node (lf 2080579607) (lf 105559559241756) (lf 2080579607) (lf 2080579607)) (node (lf 141300197744825) (lf 7674701293364533772296) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457348696) (lf 8707691962986127622194) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408249)) (node (node (lf 8191210140077751713934) (lf 9371900851529957670964) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107668906121) (lf 1071984264059142156) (lf 128107668906121) (lf 128107668906121)) (lf 893029) (lf 116553870237724)))) (node (node (node (node (lf 1597573) (lf 837768491234181172) (lf 1597573) (lf 1597573)) (node (lf 125356406513826) (lf 7600959383852160712768) (lf 125356406513826) (lf 125356406513826)) (node (lf 42336231399437) (lf 96767761874964) (lf 42336231399437) (lf 42336231399437)) (lf 202317522370640)) (node (node (lf 10403045515) (lf 900799095143366672) (lf 10403045515) (lf 10403045515)) (node (lf 64325255864371) (lf 122606553661476) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510223377) (lf 17181311136) (lf 6510223377) (lf 6510223377)) (lf 14093884496544365527102)) (node (node (lf 97317584773261) (lf 7822257240352062128152) (lf 97317584773261) (lf 97317584773261)) (node (lf 1126004372998078634) (lf 1071979320820219984) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14564270233) (lf 1044949473899970598) (lf 14564270233) (lf 14564270233)) (lf 3195205)) (node (node (lf 88520954929301) (lf 7600869293167915466782) (lf 88520954929301) (lf 88520954929301)) (node (lf 97926681079912863791333380) (lf 96767761809420) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8929278100447367282850) (lf 837748699420712976))) (node (node (node (lf 4630814725) (lf 900827140340645946) (lf 4630814725) (lf 4630814725)) (node (lf 12550758539) (lf 927851480844189768) (lf 12550758539) (lf 12550758539)) (node (lf 114912724033677) (lf 9002776801278559600660) (lf 114912724033677) (lf 114912724033677)) (lf 16443662517)) (node (node (lf 918813498284261508) (lf 9371756716550672252944) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702322573477) (lf 129757338665068) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327403610181) (lf 1062957274937262148) (lf 64327403610181) (lf 64327403610181)) (lf 3227907)) (node (node (lf 7748434236364146507923) (lf 810734797835190300) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 792711608869699592) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 1153025969620500522) (lf 2056415) (lf 2056415)) (lf 3424597)) (node (node (lf 1269787) (lf 9371810767442782191646) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 792724803277864972) (lf 1630279) (lf 1630279)) (lf 7449927719) (lf 837753097467224088))) (node (node (node (lf 10134560903) (lf 954870336271843392) (lf 10134560903) (lf 10134560903)) (node (lf 16040468647) (lf 127558315212808) (lf 16040468647) (lf 16040468647)) (node (lf 100949364644900102929432590) (lf 828752502127525924) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 206716105818168)) (node (node (lf 9731956871) (lf 7600977371862391160848) (lf 9731956871) (lf 9731956871)) (node (lf 855785096216887446) (lf 122607359049770) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 778263) (lf 6789167521225479897124) (lf 778263) (lf 778263)) (lf 3408153)) (node (node (lf 117108257235091) (lf 1144013269854748700) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819325087) (lf 792727002032717832) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 127556503601220) (lf 14832804045) (lf 14832804045)) (lf 3285391)) (node (node (lf 10551960965571011592206) (lf 7822284277342989189172) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12101460473106039095364) (lf 140749300662284) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 16040960235) (lf 102265520603164))) (node (node (node (lf 79791760533807327459983364) (lf 1144027568137027662) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11289668610479358230546) (lf 140751649472524) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 44535523155985) (lf 828755800662409258) (lf 44535523155985) (lf 44535523155985)) (lf 17249034485)) (node (node (lf 44531361882121) (lf 6641539518842936737816) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953526425) (lf 15571083440) (lf 12953526425) (lf 12953526425)) (node (lf 2023623) (lf 9002839860469435924516) (lf 2023623) (lf 2023623)) (lf 3260715)) (node (node (lf 10671562903) (lf 954873077803057180) (lf 10671562903) (lf 10671562903)) (node (lf 106115288670369) (lf 8781587002582412951560) (lf 106115288670369) (lf 106115288670369)) (node (lf 106994141370981130044981282) (lf 1044942878038065208) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506553)) (node (node (lf 106113677861009) (lf 7600923351756606799930) (lf 106113677861009) (lf 106113677861009)) (node (lf 8560262138234951729288) (lf 1153055654421626892) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 130307833233612) (lf 139646432731164)))) (node (node (node (node (lf 1204363) (lf 900827139937992756) (lf 1204363) (lf 1204363)) (node (lf 1324114368157466630) (lf 7600977398250670227520) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 59928551661581) (lf 1062937482922655764) (lf 59928551661581) (lf 59928551661581)) (lf 24696946768)) (node (node (lf 13624500363) (lf 79171279880208) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412501) (lf 122606956314666) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912724066449) (lf 1098976176351641650) (lf 114912724066449) (lf 114912724066449)) (lf 141304358985967)) (node (node (lf 114909770817673) (lf 7600923333064909127704) (lf 114909770817673) (lf 114909770817673)) (node (lf 9224227823600260169882) (lf 134155989573748) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761883) (lf 828759099868381226) (lf 761883) (lf 761883)) (lf 3424585)) (node (node (lf 101715631349909) (lf 7084387480700872769566) (lf 101715631349909) (lf 101715631349909)) (node (lf 125907840344261) (lf 127554087387148) (lf 125907840344261) (lf 125907840344261)) (lf 6778560549) (lf 864780748316999696))) (node (node (node (lf 13221568645) (lf 954870335869190202) (lf 13221568645) (lf 13221568645)) (node (lf 352269) (lf 7822347340931912024140) (lf 352269) (lf 352269)) (node (lf 130305886822541) (lf 6789203541226405904404) (lf 130305886822541) (lf 130305886822541)) (lf 1103514964915290292)) (node (node (lf 112159850864772) (lf 7600896307069098344464) (lf 112159850864772) (lf 112159850864772)) (node (lf 134702591025301) (lf 950352990869733412) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632852) (lf 140751448309840) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3326211)) (node (node (lf 46731190509587) (lf 918821190502694940) (lf 46731190509587) (lf 46731190509587)) (node (lf 69823216705567) (lf 96767761776648) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728667) (lf 1153035865225297962) (lf 1728667) (lf 1728667)) (lf 3359067)) (node (node (lf 3959660571) (lf 954849988864278558) (lf 3959660571) (lf 3959660571)) (node (lf 6912860231) (lf 6567806579146423091212) (lf 6912860231) (lf 6912860231)) (lf 15638257831) (lf 864780748853870616))) (node (node (node (lf 13355835527) (lf 918844288233209928) (lf 13355835527) (lf 13355835527)) (node (lf 12819194023) (lf 950340894631034892) (lf 12819194023) (lf 12819194023)) (node (lf 131405532717255) (lf 1062939682751217700) (lf 131405532717255) (lf 131405532717255)) (lf 2056315)) (node (node (lf 13892722831) (lf 9371900831738748370960) (lf 13892722831) (lf 13892722831)) (node (lf 1107989974287171734) (lf 950367284923760682) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 103367511432038938879508502) (lf 1153014974101405732) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3522841)) (node (node (lf 117110136316053) (lf 927843783054671900) (lf 117110136316053) (lf 117110136316053)) (node (lf 2089151) (lf 936845488643768328) (lf 2089151) (lf 2089151)) (node (lf 778319) (lf 1062963873080770640) (lf 778319) (lf 778319)) (lf 3482023)) (node (node (lf 88521357615247) (lf 9371846808334429126708) (lf 88521357615247) (lf 88521357615247)) (node (lf 114912455614661) (lf 7674728317161321299980) (lf 114912455614661) (lf 114912455614661)) (lf 16846282987) (lf 109962102112284))) (node (node (node (lf 84122371432581) (lf 139651063988320) (lf 84122371432581) (lf 84122371432581)) (node (lf 12550840499) (lf 950352989393338382) (lf 12550840499) (lf 12550840499)) (node (lf 6510223439) (lf 1062942981286101034) (lf 6510223439) (lf 6510223439)) (lf 17248985309)) (node (node (lf 1225023080250834952) (lf 6862999526919656341528) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 4228341811) (lf 17181696176) (lf 4228341811) (lf 4228341811)) (node (lf 6510288981) (lf 8707800041680603316260) (lf 6510288981) (lf 6510288981)) (lf 3326259)) (node (node (lf 1237139) (lf 954875276826345500) (lf 1237139) (lf 1237139)) (node (lf 869299194036617376) (lf 1071984263790706696) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1876163) (lf 9003074058645175894072) (lf 1876163) (lf 1876163)) (lf 3416479)) (node (node (lf 105563922038928) (lf 7600959380553625829434) (lf 105563922038928) (lf 105563922038928)) (node (lf 5302231115) (lf 96767761825806) (lf 5302231115) (lf 5302231115)) (lf 8523735143) (lf 878300893987373086)))) (node (node (node (node (lf 1597587) (lf 107214464090164) (lf 1597587) (lf 1597587)) (node (lf 15503515783) (lf 7822347334334842257472) (lf 15503515783) (lf 15503515783)) (node (lf 100344827939109294114947084) (lf 792723704303091732) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2007157)) (node (node (lf 15944059559941) (lf 7084261372214724771856) (lf 15944059559941) (lf 15944059559941)) (node (lf 64325255864341) (lf 122607895838776) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912791167120) (lf 1062950677867495480) (lf 114912791167120) (lf 114912791167120)) (lf 9445881521099197104318)) (node (node (lf 7674566190327676371080) (lf 7822320290746845429784) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 483381) (lf 140753327874156) (lf 483381) (lf 483381)) (node (lf 104576584825608356753915930) (lf 1062946280492073002) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3391821)) (node (node (lf 119307817394313) (lf 7822257243650597011486) (lf 119307817394313) (lf 119307817394313)) (node (lf 125908377247941) (lf 6272631652368769122316) (lf 125908377247941) (lf 125908377247941)) (lf 15638241445) (lf 954870333050617872))) (node (node (node (lf 11074183301) (lf 1144021520219095098) (lf 11074183301) (lf 11074183301)) (node (lf 7315169293) (lf 954876377143345230) (lf 7315169293) (lf 7315169293)) (node (lf 8707800064226900869260) (lf 8707691946493453205524) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 974951)) (node (node (lf 43432789811215) (lf 7379562399781945344016) (lf 43432789811215) (lf 43432789811215)) (node (lf 1098979476296319124) (lf 127558315442212) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002018649834406036) (lf 1099008062188847212) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3178761)) (node (node (lf 29138736029701) (lf 1144001175226662940) (lf 29138736029701) (lf 29138736029701)) (node (lf 106115691405471) (lf 1062937482117349384) (lf 106115691405471) (lf 106115691405471)) (node (lf 9224371956932425629850) (lf 1153055656434892842) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408225)) (node (node (lf 12550660251) (lf 7527109350565335220276) (lf 12550660251) (lf 12550660251)) (node (lf 15503843527) (lf 8707628891700623392780) (lf 15503843527) (lf 15503843527)) (lf 9076870068535266164902) (lf 927848735823216664))) (node (node (node (lf 1140924423) (lf 1144024269602144328) (lf 1140924423) (lf 1140924423)) (node (lf 16040583339) (lf 116010289037324) (lf 16040583339) (lf 16040583339)) (node (lf 8191291231262545068174) (lf 96768164626470) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2056435)) (node (node (lf 10671480967) (lf 837753097467166744) (lf 10671480967) (lf 10671480967)) (node (lf 466997) (lf 1071972721200316458) (lf 466997) (lf 466997)) (node (lf 2023641) (lf 936845490522816548) (lf 2023641) (lf 2023641)) (lf 3440927)) (node (node (lf 954862087250813074) (lf 900825483422728220) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362592313) (lf 7674647250169005228040) (lf 4362592313) (lf 4362592313)) (node (lf 2089183) (lf 17181769904) (lf 2089183) (lf 2089183)) (lf 3309941)) (node (node (lf 8191075032088930599054) (lf 7822347327737772490804) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128107132035269) (lf 8707800028486463782924) (lf 128107132035269) (lf 128107132035269)) (lf 15772246187) (lf 113260637044764))) (node (node (node (lf 684626317392527492) (lf 7084234350616960499728) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 133603213615283) (lf 116009215361044) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436448841) (lf 101166882226232) (lf 5436448841) (lf 5436448841)) (lf 140754267570412)) (node (node (lf 114908697059469) (lf 7600869289869380583448) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015911276715) (lf 140752455139384) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288969) (lf 140753058955300) (lf 6510288969) (lf 6510288969)) (lf 3326271)) (node (node (lf 1253401) (lf 113256140750876) (lf 1253401) (lf 1253401)) (node (lf 1153027619828400288) (lf 792714907673067532) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1892547) (lf 1153035866970128452) (lf 1892547) (lf 1892547)) (lf 3441023)) (node (node (lf 1351843) (lf 7822338323837052616762) (lf 1351843) (lf 1351843)) (node (lf 99740291179273090748661770) (lf 882802293517877262) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 17114718443) (lf 878307491057238046))))) (node (node (node (node (node (lf 1138821) (lf 1144021518340046878) (lf 1138821) (lf 1138821)) (node (lf 434213) (lf 9371900854828492554298) (lf 434213) (lf 434213)) (node (lf 13893197963) (lf 140749300678670) (lf 13893197963) (lf 13893197963)) (lf 17114718415)) (node (node (lf 10403029131) (lf 810727101253779472) (lf 10403029131) (lf 10403029131)) (node (lf 1482805) (lf 140751649538068) (lf 1482805) (lf 1482805)) (node (lf 6510223433) (lf 129754184548460) (lf 6510223433) (lf 6510223433)) (lf 2089087)) (node (node (lf 88520417976457) (lf 7379535382582227583000) (lf 88520417976457) (lf 88520417976457)) (node (lf 102816351084699) (lf 140751649931332) (lf 102816351084699) (lf 102816351084699)) (node (lf 729113) (lf 140749300875302) (lf 729113) (lf 729113)) (lf 3522881)) (node (node (lf 10330573028832560988180) (lf 6862999530218191224862) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1663171) (lf 738678309214519308) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 1153052360450097232) (lf 1990851) (lf 1990851)) (lf 107212047613968))) (node (node (node (lf 4630585349) (lf 864793393975787578) (lf 4630585349) (lf 4630585349)) (node (lf 162731479318536) (lf 1144019866924875840) (lf 162731479318536) (lf 162731479318536)) (node (lf 112713566560397) (lf 792727002838024212) (lf 112713566560397) (lf 112713566560397)) (lf 7852433461)) (node (node (lf 112709673787531) (lf 7527082309176361648144) (lf 112709673787531) (lf 112709673787531)) (node (lf 101716973740181) (lf 15570985120) (lf 101716973740181) (lf 101716973740181)) (node (lf 1990867) (lf 140750240350270) (lf 1990867) (lf 1990867)) (lf 3162371)) (node (node (lf 10403094675) (lf 954846690329395224) (lf 10403094675) (lf 10403094675)) (node (lf 532509) (lf 7674476113383164837896) (lf 532509) (lf 532509)) (node (lf 1810587) (lf 1153019372550635562) (lf 1810587) (lf 1810587)) (lf 3490127)) (node (node (lf 7969822186296669536392) (lf 7600923336363444011038) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8412634141899923931268) (lf 1044925282898968588) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16443547813) (lf 810731499300347928))) (node (node (node (lf 1006706695) (lf 927848738507571264) (lf 1006706695) (lf 1006706695)) (node (lf 16040468651) (lf 950352988990685192) (lf 16040468651) (lf 16040468651)) (node (lf 100949364644900102929465414) (lf 765702107344224292) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2023655)) (node (node (lf 9731956875) (lf 9371810759746200797200) (lf 9731956875) (lf 9731956875)) (node (lf 12416606359) (lf 127558315458598) (lf 12416606359) (lf 12416606359)) (node (lf 729111) (lf 1153012775078117412) (lf 729111) (lf 729111)) (lf 3277077)) (node (node (lf 83418980840616371454885892) (lf 927840484519739420) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564859) (lf 7674593206973476683784) (lf 1564859) (lf 1564859)) (node (lf 6241820749) (lf 1062950678941237304) (lf 6241820749) (lf 6241820749)) (lf 3539297)) (node (node (lf 10478164980977407000588) (lf 7379562419573154644020) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 44535120453701) (lf 127555161128972) (lf 44535120453701) (lf 44535120453701)) (lf 15638249672) (lf 107212987154460))) (node (node (node (lf 40133852274697) (lf 1144026468625399884) (lf 40133852274697) (lf 40133852274697)) (node (lf 1071961176328683662) (lf 1004417075508805644) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 44535523156041) (lf 1071947981517602854) (lf 44535523156041) (lf 44535523156041)) (lf 17114816699)) (node (node (lf 9346855575561) (lf 954846689523630104) (lf 9346855575561) (lf 9346855575561)) (node (lf 466969) (lf 122607895969848) (lf 466969) (lf 466969)) (node (lf 1827015) (lf 6789203550022498926628) (lf 1827015) (lf 1827015)) (lf 3211559)) (node (node (lf 2080563219) (lf 1144019866924613660) (lf 2080563219) (lf 2080563219)) (node (lf 106115691323553) (lf 7674728314962298044424) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457348688) (lf 9002839868166017318962) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424633)) (node (node (lf 88521357598865) (lf 1144013269855109172) (lf 88521357598865) (lf 88521357598865)) (node (lf 8560262142083443769540) (lf 1099005861823414284) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 893005) (lf 116561319460892)))) (node (node (node (node (lf 1138823) (lf 878304193998700596) (lf 1138823) (lf 1138823)) (node (lf 125355399856260) (lf 7822320312737077985344) (lf 125355399856260) (lf 125355399856260)) (node (lf 59928820162629) (lf 801728704534691860) (lf 59928820162629) (lf 59928820162629)) (lf 24696963180)) (node (node (lf 11476787339) (lf 918813493921284112) (lf 11476787339) (lf 11476787339)) (node (lf 3557187621) (lf 116009618112550) (lf 3557187621) (lf 3557187621)) (node (lf 114912858317001) (lf 828760198708920370) (lf 114912858317001) (lf 114912858317001)) (lf 14093884494345342271550)) (node (node (lf 114909770817677) (lf 9371783742546483036184) (lf 114909770817677) (lf 114909770817677)) (node (lf 1126004372998078618) (lf 140752455336016) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 119311240331416) (lf 1062977066549215270) (lf 119311240331416) (lf 119311240331416)) (lf 3260741)) (node (node (lf 88520954929289) (lf 7822230222052832739358) (lf 88520954929289) (lf 88520954929289)) (node (lf 97926681115941660810297348) (lf 828750301762093068) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1876069) (lf 837759150552727568))) (node (node (node (lf 9463472261) (lf 918841538850160698) (lf 9463472261) (lf 9463472261)) (node (lf 15772115115) (lf 954873078608461896) (lf 15772115115) (lf 15772115115)) (node (lf 130306960662733) (lf 1153014973027663892) (lf 130306960662733) (lf 130306960662733)) (lf 16443547861)) (node (node (lf 918813498284261508) (lf 7084387473004291375120) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702322573461) (lf 130856850292846) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 127557308776528) (lf 64327135043605) (lf 64327135043605)) (lf 3285391)) (node (node (lf 1220629) (lf 837756396002066460) (lf 1220629) (lf 1220629)) (node (lf 35738356244511) (lf 7674485120582419595272) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826971) (lf 1153029268155433002) (lf 1826971) (lf 1826971)) (lf 3473749)) (node (node (lf 2080612379) (lf 7822320294045380313118) (lf 2080612379) (lf 2080612379)) (node (lf 5302198343) (lf 1044926382410612748) (lf 5302198343) (lf 5302198343)) (lf 16040927463) (lf 837753098071392280))) (node (node (node (lf 11208302727) (lf 105564055797824) (lf 11208302727) (lf 11208302727)) (node (lf 12819243151) (lf 140751649439752) (lf 12819243151) (lf 12819243151)) (node (lf 100949364644899552838074382) (lf 882795697656070180) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1693418338862694456)) (node (node (lf 113809185431687) (lf 918813495263854608) (lf 113809185431687) (lf 113809185431687)) (node (lf 1107989974287270054) (lf 950357389318963242) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 974919) (lf 7674611236765148987428) (lf 974919) (lf 974919)) (lf 3424537)) (node (node (lf 117110136283283) (lf 864793387331960860) (lf 117110136283283) (lf 117110136283283)) (node (lf 17114325179) (lf 7674611221371986198536) (lf 17114325179) (lf 17114325179)) (node (lf 1810645) (lf 1062957276011003972) (lf 1810645) (lf 1810645)) (lf 3375473)) (node (node (lf 10551960982613777399830) (lf 864790090944610356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12101460469257547055112) (lf 1044932979480477708) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 16846266603) (lf 107214866432028))) (node (node (node (lf 84122371432583) (lf 116559172075604) (lf 84122371432583) (lf 84122371432583)) (node (lf 11289920815357093109794) (lf 140752454778892) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 53331750412361) (lf 882798996190953514) (lf 53331750412361) (lf 53331750412361)) (lf 17249034477)) (node (node (lf 10035389073414974177288) (lf 6862900447727854010392) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 106115288703129) (lf 129756533489772) (lf 106115288703129) (lf 106115288703129)) (node (lf 1630359) (lf 1153022670682914852) (lf 1630359) (lf 1630359)) (lf 3162419)) (node (node (lf 10268893319) (lf 109957605818396) (lf 10268893319) (lf 10268893319)) (node (lf 141300197695665) (lf 9002947931467330224136) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892581) (lf 1062977067757174840) (lf 1892581) (lf 1892581)) (lf 3539321)) (node (node (lf 88521290481808) (lf 7822284280641524072506) (lf 88521290481808) (lf 88521290481808)) (node (lf 8560262142083443769480) (lf 792714907807285262) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1957999) (lf 139648916504604)))) (node (node (node (node (lf 1335435) (lf 918841538447507508) (lf 1335435) (lf 1335435)) (node (lf 1368199) (lf 7822338327135587500096) (lf 1368199) (lf 1368199)) (node (lf 100344827939109294114947140) (lf 1071944682177413140) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7852679219)) (node (node (lf 7453250302387237781643) (lf 1143993478645252112) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825639461) (lf 14161412256) (lf 3825639461) (lf 3825639461)) (node (lf 114912791199944) (lf 855785095008075832) (lf 114912791199944) (lf 114912791199944)) (lf 141304358887615)) (node (node (lf 114910844559497) (lf 7822284261949826400280) (lf 114910844559497) (lf 114910844559497)) (node (lf 4362559541) (lf 17181769939) (lf 4362559541) (lf 4362559541)) (node (lf 1007691) (lf 882802295396925482) (lf 1007691) (lf 1007691)) (lf 3457353)) (node (node (lf 119307817394325) (lf 7379535385880762466334) (lf 119307817394325) (lf 119307817394325)) (node (lf 112713432342661) (lf 1062937482385784844) (lf 112713432342661) (lf 112713432342661)) (lf 15906709733) (lf 878307490117713936))) (node (node (node (lf 10000375941) (lf 107214866743354) (lf 10000375941) (lf 10000375941)) (node (lf 892971) (lf 927853679867445324) (lf 892971) (lf 892971)) (node (lf 130306960629901) (lf 8707664924895688933396) (lf 130306960629901) (lf 130306960629901)) (lf 2023543)) (node (node (lf 1171471) (lf 7822257235954015617040) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 116010289233956) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 129757942644844) (lf 134704470204565) (lf 134704470204565)) (lf 3350935)) (node (node (lf 15944596496389) (lf 927828389891653660) (lf 15944596496389) (lf 15944596496389)) (node (lf 1432213955031851066) (lf 828750301493657608) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 2056395) (lf 1062977066817650730) (lf 2056395) (lf 2056395)) (lf 3391835)) (node (node (lf 3959676955) (lf 9371900839435329765406) (lf 3959676955) (lf 3959676955)) (node (lf 13893181639) (lf 6789167508031340363788) (lf 13893181639) (lf 13893181639)) (lf 16040911047) (lf 864774695835664408))) (node (node (node (lf 13356032135) (lf 927851487487967304) (lf 13356032135) (lf 13356032135)) (node (lf 11476983951) (lf 116009215295500) (lf 11476983951) (lf 11476983951)) (node (lf 131405532717199) (lf 1071946882005975076) (lf 131405532717199) (lf 131405532717199)) (lf 8523833451)) (node (node (lf 10671480971) (lf 1143993478645809168) (lf 10671480971) (lf 10671480971)) (node (lf 1107989973884518550) (lf 950373881993625642) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1777875) (lf 828759099465728036) (lf 1777875) (lf 1777875)) (lf 3391773)) (node (node (lf 117110136283269) (lf 954865381221548060) (lf 117110136283269) (lf 117110136283269)) (node (lf 17114325151) (lf 127555161096200) (lf 17114325151) (lf 17114325151)) (node (lf 1040479) (lf 140751448440912) (lf 1040479) (lf 1040479)) (lf 3506545)) (node (node (lf 105014166282395) (lf 7822338320538517733428) (lf 105014166282395) (lf 105014166282395)) (node (lf 128106595147973) (lf 1044942875085275148) (lf 128106595147973) (lf 128106595147973)) (lf 16040943819) (lf 109964249595932))) (node (node (node (lf 110510650499205) (lf 684626310076760080) (lf 110510650499205) (lf 110510650499205)) (node (lf 12148170899) (lf 1004396184921784334) (lf 12148170899) (lf 12148170899)) (node (lf 53331750412305) (lf 1098971778305130538) (lf 53331750412305) (lf 53331750412305)) (lf 17248919773)) (node (node (lf 79724190736521) (lf 7084360455804573614104) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228341803) (lf 140752455090226) (lf 4228341803) (lf 4228341803)) (node (lf 5973385289) (lf 1153035864822644772) (lf 5973385289) (lf 5973385289)) (lf 3178813)) (node (node (lf 10671546503) (lf 112156629106716) (lf 10671546503) (lf 10671546503)) (node (lf 1153027620231119024) (lf 140753058725896) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876131) (lf 1153052359242137662) (lf 1876131) (lf 1876131)) (lf 3359103)) (node (node (lf 319523) (lf 7822320309438543102010) (lf 319523) (lf 319523)) (node (lf 7181279307) (lf 127554087403534) (lf 7181279307) (lf 7181279307)) (lf 7449927759) (lf 837756396002107422)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144013269854748707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825524773) (lf 927847082797678656) (lf 3825524773) (lf 3825524773)) (node (lf 100344827939109294114897932) (lf 6567779561946705330196) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7852679253)) (node (node (lf 1946296333) (lf 7822131135164449013776) (lf 1946296333) (lf 1946296333)) (node (lf 3557072917) (lf 122608298491966) (lf 3557072917) (lf 3557072917)) (node (lf 114912656949392) (lf 1071957877122252856) (lf 114912656949392) (lf 114912656949392)) (lf 9445881518900173848766)) (node (node (lf 7674638247921714299016) (lf 900803494800850968) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3959857181) (lf 140753462091886) (lf 3959857181) (lf 3959857181)) (node (lf 1827037) (lf 1098975077511102506) (lf 1827037) (lf 1827037)) (lf 3490125)) (node (node (lf 119309428072601) (lf 837756398552432670) (lf 119309428072601) (lf 119309428072601)) (node (lf 117111747289221) (lf 792723703766220812) (lf 117111747289221) (lf 117111747289221)) (lf 16443613413) (lf 107212048171024))) (node (node (node (lf 13221666949) (lf 900825489529700416) (lf 13221666949) (lf 13221666949)) (node (lf 892941) (lf 1144027563506270286) (lf 892941) (lf 892941)) (node (lf 8707854109071898132620) (lf 9002839851673342902292) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17114783987)) (node (node (lf 43432789794827) (lf 7527136352371890192400) (lf 43432789794827) (lf 43432789794827)) (node (lf 1098977826827436180) (lf 140751649669156) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9002984002601856041108) (lf 140753327358060) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3211535)) (node (node (lf 46732801155093) (lf 837768490630152220) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581247) (lf 140748226887688) (lf 1581247) (lf 1581247)) (node (lf 1810525) (lf 1062947380406353970) (lf 1810525) (lf 1810525)) (lf 3440993)) (node (node (lf 12550627475) (lf 7600896326860307644468) (lf 12550627475) (lf 12550627475)) (node (lf 13893165191) (lf 1153014972490792972) (lf 13893165191) (lf 13893165191)) (lf 128108541542600) (lf 954852741401444376))) (node (node (node (lf 4899020807) (lf 927853686511222860) (lf 4899020807) (lf 4899020807)) (node (lf 16040419471) (lf 122607358803980) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125297806) (lf 828753601639153702) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2056427)) (node (node (lf 113810124955783) (lf 864774695634042904) (lf 113810124955783) (lf 113810124955783)) (node (lf 3825639449) (lf 1071979318270083114) (lf 3825639449) (lf 3825639449)) (node (lf 1777815) (lf 127555161325604) (lf 1777815) (lf 1777815)) (lf 3473695)) (node (node (lf 954862087049461892) (lf 918839882200645660) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 175926223028280) (lf 7674674271766769500168) (lf 175926223028280) (lf 175926223028280)) (node (lf 1826975) (lf 1099008063262589036) (lf 1826975) (lf 1826975)) (lf 3342709)) (node (node (lf 8191210140627843104918) (lf 927840485727911988) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107668906181) (lf 9002947933666353479692) (lf 128107668906181) (lf 128107668906181)) (lf 9224444023324234301610) (lf 113262784528412))) (node (node (node (lf 900799099506311300) (lf 7600743184681767469072) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550824083) (lf 122606285127700) (lf 12550824083) (lf 12550824083)) (node (lf 44535388905489) (lf 104465417109566) (lf 44535388905489) (lf 44535388905489)) (lf 140754267570396)) (node (node (lf 97316511015049) (lf 7822230218754297856024) (lf 97316511015049) (lf 97316511015049)) (node (lf 105015911276699) (lf 140752455188542) (lf 105015911276699) (lf 105015911276699)) (node (lf 794713) (lf 1153051257985663012) (lf 794713) (lf 794713)) (lf 3350935)) (node (node (lf 31337759301641) (lf 1144027563506122780) (lf 31337759301641) (lf 31337759301641)) (node (lf 565315) (lf 7674512144379207122956) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 140753059217476) (lf 1892515) (lf 1892515)) (lf 3473791)) (node (node (lf 1368227) (lf 7822347331036307374138) (lf 1368227) (lf 1368227)) (node (lf 13893214411) (lf 936845489046421518) (lf 13893214411) (lf 13893214411)) (lf 16040943823) (lf 900809546275553310))))))
set_option maxRecDepth 524288 in
private def p28204 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c1a73fc77f0e4b1d543924e7d8cb61a6a73dc6330a9e19fa73cc13b030d39de17781a09c8313fc2a285649b4336847204e758abe0d446c94e7382aa12f2738c5030ca139a66dd8e689cdf09d415e456189fa121c2b04e6d81a636a2735c4a70a7939a61a3830f06220a047034e67899e0f42732c26906ed39862ce820c9c2b157c7304ddd8abe0d046ee804b03c537762af83411c2a37740dc801e9cc713f424485629cc30cf46c94e5f81aa36a272ec5451bfd396e06881f49c431c0438287790e8a1b6c3a18e21039d3966293853b0d05395e6ff81650e8e073c371c7090dc539561a382d09ca70a846754e518a8a14046ff81871c9f1cfc726c7690d9d392e330867e9c931c0438287790e8a1b6c3a181cf0a2a1592723c55f069a364a70bce170db5391601b8159002a02ca721c4a70cc6186a720c55d0cce0d443504e3f81a6117271dc4a31c7538f61d684f29c77153425e4e39894612f271bc393097138d624883ff087538ce1f984409c63128c25c4e2f8e8a1d0a716c5cd167138ae6cf81869c5305946fd4e278b5e38962cb85c29c4717bc3094e21898e159270fc5fd0c06163270ec2590615386e13a830a9c3309d41874df58aae37d270bc7790e7538562af83411c2705e40ef4df58aca1cec3bc86db0eee37d20ddc1bb018a0772395c4fb09421caa708c7430e8a1c12707c73b1c1b1de43bb4e0b84ea0b42701c55f1c0537e60a18df89c130864703c22f0b1938161a48e0382f2364a700c21905ad37fe28085649bfb36cc25a4dfb8ab20cbc0db81ce9bf315246fbc4a109ea12d46d98d908e5712d40c3872b0eea1b326fac1cf09a61a2a6f9c34f0d3537c62d786989bdf05c40d24ded817a03ca370c7450dc11b5e3ba86d69bd7193c6f4c7430e8a1db26f3c6db0ef21c026f2c1710c8a0b426eec1bb03bd37462a68393097516ee1728507031116e62dd85b909e52d5633386450d351bee37d8b54968700dc05947138eda1bfe3a286d28dfb0cdc38986ff0df92ce62cb85ec964f16642e046fb84262d0c11c8b271ba22ce413540b5812614f2058c0b1000e02d2376c6fb0e9a1bb259ccb3906e62dc2157c20302520abc2c747118e721c426edc5971bb5375e0598dd3885210dc29e4b6f87720fba5b6c12916d700dc0ac4b658112174c1184b5f8b6216325aec3bb003d2d3e2bd85730b811bde2cb86f6968f1424279475f8b2e170235bc6b70ebd2cc60e081bf003d2cbe19d830a8d4f1a9c001475d837e0c3a355c6ab00050eae1c1843507551bbe1bf8593095e0e4236ac509097910ce21984250a79084e1098b548d771dc437746b383121a1635d86d4828f18a40a386b30eb919f633e85250d091d6e1c183aa8eb3154421f474b86fe0e44314870f0e9a1d6a37bc5b50b811b963b886e48de707f402085a904211aa62d785c08b9f15b435b874a88b30e1402a84590b6e0f0a1c7c5cf0ba214f2139c58d003e08742c6801f0c8e05ec16a421384e62d7c6e98b31053207f410980390eb1084e1098b2704823772195c12504d9084e5b58b65071e2dbc2d381fd06560bcc17a8b5d055a084a195cb4716d62d946eb8b4f04e62d7c1ae81f71ba62cc46f28b27038a091c1228b6d165e16b402482150dca1aa437b832a8d5f1abc3794de5871e2dbc6f0c5a71bbf07f46ef4dd7871e2dbc2d381fd046a37825b5cdd716d6090c11b8b4e9bc707f41074de1964e377e01c820e9baf0e3c5b7867316e12d9e1c180410b520e9a34bc6970d491b261c180410b520ea21c7cb47071e2da2359c6b30d910e3e0fe859d041e00e41c78b67164d0e3e2ce838f16ba07f4106820f00722c9c0038dd71bbb08d45a74ddb8bda37662bc85c09baf174c13a82309bab174c2f64b67847e2daa1c7c1f71ba62cc4092861704e21bbc354870b1b9e2d9c1bf8593005612bc1c783c50b8e2da2378c6e70ee61bc26e9c03d03fa1d663ac820e841707f41054dd1821a2ce2221c4df05a910f622185230879163e30c828484e707f46e78b670b1e008401c803d164e2cc43ac820d050e0a941598b5d16de07ec0928617095e07140a382730d891d662ce8b688b1f373c5b381fd0416083c14382b1054a0acc2c78b3116ba2dbc09284af03f6185c314875904e71aa4377827305f60bd45a7824316c9373e0fe80410b52083a6e6c5dd012a08c2109c619050a00241094dcb8ef21b6a6e4c5af1b31371e2d0867a9b8b186415686349b87025429e4dc18c7619441af87670ed21c0a6dfc76b0b931d5438b45c78b9215bc2e34da78ab6369a6decce1081e33721efc08901550f5e1ef83d709e536ee33586690b1936e66cd81e507e306ec00f43eb87e2136c1f545d58bae175429e4db78a1a069a6dac50d035136ce39e8db18eea1caa396c1c70e5a1da436c4daf8a8a071c2b18dad8dae1dd439e4dab87ea1062393c40708c51ae635c8726899b134c266868a9b53156c1db83ff091e11726d3c3b708c1369633086829b47157432286670d42368612f83109b3f1b6c3bc86ca9b3b15640db865903a20c3634586e10e8a1e020d5c5dd0a7906860d584df03410c2e186853b0615366e0b981b903c936662cc85be9b2f17a42f5858c9b2b0c9c18c89589b2706f40ef4d918aa613d42a085649b1f154c24685010ad1363628085608117021c045853c9b1716142b8803d0425) (q (ReplayFast.packedGroup 6 0x1dd6018803509751dce0bd805109e51dc60ba801e8ed3155471947678a1637fa1ccc4a307311d860bc8ddc8eab154c728474d8aa639223a5c5531c411d262c9874a8e8b157c6dc47378aa636ba39ac1b71e191cce2a08df68ad30cd46ce432b8aa6398a138c5531c8107ee0fd832a83a315640e8426f8aa615a2136c1fb04e108ae0fd826e842b07ec13641f783ee08520fcc1f904550e361bf838c87230dfc1c844498aaa112225ac4a1096912c625084b08acf154c2b3468b8aae1a2a0e6c5590399074e2ac81d28d1b155c34646898aae1a22348c5570d21113e2aa844e889b155422644478aaa111a225c55508951b063a286c08d5b1d8435646ab8ee61aaa386c7730e191bae3aa86ea89ab1da426a471d8ed21d9a35ac7750d691c6e3ba871c8a3b1de428e46c78e9a1b1a1fec77107f91a9e3b886a68adb1d242b6451d8e6a147235ac7370a39135639984d487fb1c6c1fe40038d6a000a356c6ad00053cde31d8ebd8cb206dc75e45618aa615820e7c559039d158e2a985629c6f14242a68e369e2b05b40ef468f8aae1a3a767c54f1d9d37c62ae8df09d5f143478a46ef80561bba6e2c5a71b89163e101858e8e4f156c393421183fa08421d1c38307450ea61c183a88c37129c30d412d895204b2106c1fd0419130625184c08977128c25d44bf894612fa204c38708110e961c183a4874f0e0c1d3445d8ab611721e1c385078508c6100823088bf156c22f445b8ab6116a230c55b08c1118e2ad84628d43157435046998aba1a6234ec55d0d390a16101828483c7157c0f141dd8abe07720efc55f03bd07862af81e08d37157434d469f8aba1a7a721c3491d5d18fe31f8e4296cb08045b24dcd840237326cdc55f1b353cd60b581a283cb157c0f24f33877213ca727c3b709260fba6c6c5010aa606247278d8c9e631acc3a34f2b805e01f277cc49507d13b3e251862f1d9d37c63218df09cbb156c1db84f29bff06940d4814d1d1d06ee2af81ba8e2b3be438a471f8e8a1c7a6f9c59d0b851d0e2ae86671be51c5e2a98dff0d9f1d0c39f87450ed21db43678f168da7154c72e44b9894601ac28382e71e56134c26781890da21b4c3aa87450e2e1db41e786530712187425c40c5818a032c00f4f2f84ea3a5278bc50705ce01ac78b4f2d87d60fa42cc85b30b8139d60b68e748acb154c2b24f2b8946141c1738f290ca213443b5876d0eaa1d1438b86d3079e060c1c4812f09753ca628382e700d63c9e0c48f258e261942791c2eb02aa3a5a790c55902ca073a78fc4870c2539860fe8e608db7131c36d4f1d8cbe19742c64f1b892210e278cc7690e293c5e78181889e2b05b40f3807b03453c4e32887630eef1de42ab87770d1537d62a28659036a0cd46fa84c7098a0c32788c10f08713c3e322855d0bde0d543504e338c1a111c2f08e329e1b13fc32c83351be93c160b681e71e0938fe2af83b7092638fa782c55f06ae3c12785c5e10d013c261c583d29ce7142c7394f078152007a259c4a109653c1606881e2873312e471b83990bd91cae2a4813b0e55379e03480f48e0715646f346db8ab20d7c38087030ef21da436d8767039e3c0e26986509d3f0d1c6524dc18ab20ccc6e084c7098a3a7c3bc87011dfd3c063a786129dff0b8c1af4dc186660b8c6e04efd80d63bee1d783d09d4f152c7534ef98ed21d4277bc1fd05753bd61c583cc9d8f00f40ad420f8576083c15e4739866618ec171855902ca141c7638e9e8d63000c39c86b09bcb0d2c6f24ef38a8a06bc72bc5591cad3a8613a83471dae06fc0e08ea09ce718cc7394ef182ca061a25ec4a30a9e12f2777c347192d3bb603281889dd70d2c76b4b558aba2d5275aceb50c953ba61a38ed69dcf18743414ee5894204bc25a420f807a083a771c17109e53b860b881a29dbf13bc0d14edd87a217243684edb8ca217e476cced10ed51c262e38cba8d871c2436147218ef21c8276bc6611c31062e01780aa8307062c26381829dab128427c81430c4e152425a4e37894638da6e8c4a31ba13b4e2818069075e11cc1e84ed18c261d4e3aa87529bcb09d46f24e838aa63a0a767c39909711b56251854f0c661b526c9c34902f206f42af8d931cb6079273cc4fb1cf139ce251854f1ce53b3612b82d49d9700cc1604ec98aa21a02763c7790ec61942762c4c71b813a0e7418e409d871d0c3a2876d0ca13b0616e86509d7f15443414de585d637926d1c34b037a368c7574ebd866a0c362ab830c9d3b141c74e4ebb9d22193a75cc58d003e3ade318815105793ad630e867e9d6709d4185825905993ac60ab814f003d3abe2af8179037a0792756c06707a13aae27784ed05a13aa62a786829d4f02840e34ea587fe14f2751c14d003d37ae27f8d910c4e37aa750c17105d60b3416884dd1d1e085c0d38151003d3a7e36d8777039e146c3454e9d830e1c4c3274e9b86160b3e12082cd859a13c41674e999cce192a186c30d039d39f632283431cf93a5e0b8850b034939f62ae86a31cf93a562928527061d38162af8e0496ab0d2c5aa4de7839e379c1af4e138a4e147c7094e9380f636d2748cdb10ec93a3e03a806f003d3a3616d8e8b8c4e193a744c5fd1d0937f625085411b22189c6fe4e879c1a1d8a398c7790e621352742c63f0c861632741ce1106bd12f628584bc9d030a3c62647078e12) (ReplayFast.packedGroup 6 0x434e218849aa1a3064c03e4cd999b208ec6a550cf8b46378a866d0cd090e120442a50cd90b611c443550cb8d861d1a864c1e903bd431e05080f4a18b151485c50c38b4e083285fd0bf014a027c4594e539ca61702860cb8b04662e1a85fc8890146254a85ec039041542ee0458f889b8f153c3178dc71c61411e8238650a17313fc7618564a16f081c62450b5802a057a859c08b210e02aa858c7cb013e1e2a857c5a3041942b601b815ea157027c45c50a989fe1592853c44b0a22158a852c12f1ba1428e2a18562a143150c2408562a13f187471b509d807a130284dc03d008212ea84ccd57021e2f3284bc0bf0d4d388627f84871c42194284ac7530c214096812873c830f141c0c345178a2e111a01fce31007e38e2849c1bd03dd424671c8e31025200fe01f8158a11f149429383109d0f193c7438688a11b196c29e4d9b893a374424d41779b3605dc0f287450a720efc22e417789de05dc22e8407003d422e29c81e49ba314246e850898a120fba843c037007612ea062d077018a0fc683b81e303c205dc1f850859d0a1a7a841c0c71d13033400f469d8072414234dc69b1d121a72840c5010ac941ae0f5906aa0ff14dc21c507d867a06f4187507b837a078283cc4df09de0fb2067c3bf019e1172830d0790522418283ccc0f053e312a83bc1b902e6077a7a8c5411ea13c360dc8f0ca0eb0fd422550738c3a3a72838c661061d41be29b869c9e9705dc7a5506d81a20782835c34520d303440f150678272306a832c34503c5418e27c8ebaa0c30a3c604505fa0be08cc11c8bb2a0bf2e7c11a8cc89a3f2f2c11a8d1ea0bb00f482dc5a70421415627f90549c5705947158f20a0b3144c2b250578d1e383c2b1505589f2141c49350538b6616c427950438b4e18d2812c71b0839394e2cc90249ad708cc6904d019a020a4c7294d019ad63402820d0412085413e313904ea0830a4c82050518b460842827c5411d75410e8218c94a09b189c2a38ebaa0970e2c25950498c9e411e6f48562a08b141c38e8e4d0ca2134c0c35043851e3162820c2a1189535ae1478d6aa07f12342b34f2f82721d526d9c3391e5d05866d98ed482bb0584004815ca07b3e042c6503b8906028439b503982761d5281bc0e11b5140d619682d906ed1c4619c82e90e2140ce09c82df0ea940c619c902f85d240b613a8ec7059a0c2c3168e098c623822815c039015540a61738d911c921cfa813c2d90ca140962cb867ca0470d041748e43204309d416682570615407e385838ca03b0b9c3aa501b85be37aa80cc6190c693bb61738eeca02f0e1c29e50159bd23642809c7470d8603ca808c33b06ed403e2a08562a01b13c40f24e0b89be137419c8e0aa01706f476b4ec784ea3b5c15e82bb024e3b1a804c03904213a6e31d864e9b1b01941738d8c8e2309d474d83768adb15b4388838ca00f0b9c32950058c0e1a827dcc0bd1f72112a801c0bd039917ee30085fb0b190e9e2d083a6a00306bc0e74fff878613ca7fec4b11d22192a7f6c2d91fd93fee32a8f0a9f7f3efc0e64ff9895e0f4a6d6cdad0ac93fde0b7807e9feb02140554ff38e3a193a7f8c6670d413fbe27683ee9fdb016c0d44d998b6636627f5c17103513fa632d86829fcf124c7f2c3b708b53f8e6cb8f1d0cf53f8616e86529fbf00ec1d24fdd89e206927edc3af1bb93f662a084f508f60e2c7a64f519ea212d21fcc3a90b4210fa06ec1e501af035c06e801e87ef0fe41fb86b09faf0d2c3504fd580d23a627e9c4411fa3178430a4fcf9c2e158a7e6c2810c353f2e26d84ef034d3f2605b8e2308c53f1e1ff84629f8b16a43ad4fc389e206a27e0c7250e813efe26884489f7b11a46ee4fbb8bf2113422584d11f7314640e64fb7876e126a7dac32d0bde1a827d9c5cd0bd93ec61c4861d1c613ebe27684629f5b0cb40e74fab8a6e1a0a75dcebb09693ea62f786889f4f181c3524fa580760e9a7d1c4471cfe1a227d0cdb109693e7e282861d09820e241e94f9d8a6e11027cdc64506ae1a827ccc63b1f193e5e39286de9f2b3c7429e4ee58c3a3b927c9c501027e3ce27c8c2df030e3e3e269864e9f1b17e43444ecb80623b2a7c5c54b0dae1c6c0e3851908313e2601b80aa9f0f10042c64f859f023e0e6cb86829f03190413c861a9eff145c3444f7d8a361a2a7bdc22d06213de632283550d353dde31d86889eeb0c2429e4f73837a07927b8c01502b13d160ba8f449edf19647b6c63b0d15115e2ea845708113dae1db845c9ed3196c3524f67880610ea7b2c3af08913d8e26f81e49ec30d640f24f5f880214f27aec08501651dc60bd87709eb7035422f4f5981aa04827abc165035e07327aacdb309613d4e70785649ea336c439e85649e7315043138f389e9f02dc2254f4d896636c439e85628d73111c30686b90ead3d2e0b9801e9e9314e42314f47812e007a7a2c27702593d0e2d283a69e83026405b811c9e7f0ffc22d4f3d8bde02dc1d7844c9e7714642244f398ac636cc25a4f0d82e604b276ecedd0311398e3198e309ca313045b382c08d631ac42b64e499c9a1c742838f031cf1390604480b29bff37fc3254df78e3a37dc32983891c6718742604e219bd209ba6ffc4cf079937de78c871d079a133c32846998cb61a626eec3f5088d36e613a82cc9b5f03447214d9d87fe11723bcc4230a79))) (q (q (ReplayFast.packedGroup 6 0x15f42ba85c0953b17041f34a73892a29ca54ac53b0d012a465ba8d11044233ea546c383070a14341f64a89a1c2334a345c3350d1629fe26981ce840b081411d8ba886070c0c29e4a798cc21a0242fc55d094a0e1442bc6451dc5215642a846908f6215a42ac85f08de215253bc54308d20fd4812900e94e70e0c1c2807b14e314341f44a6f82f20b52533c8450716213242ec86710ba0e2c4394a59811208c2524c63b20350326064840708b90ea625b83a8948b0ba41ba499f8a26146c72b46c1957208cc566426386762d92042c2f704da44c428f82e914922bb419f8085225238645b282628a3f2ae411d8af0875700ec2d083aa85ef09b417b9131157208cc11d8acd15e22d941a38e1885ef0bdc1368a891bc600f4019911f15310bde159913c84db0a1c2ae82f70492093c12886c1133e09a428f82a505620acc352826c8a3f267c13486c105ee090c57e851e933f0bdc899826a8a3f2a5411a851e8d830bdc360836106ce092457346c185ee090c8958ac88a5708cc57242f78a560bdc586452b85ee2a7a28fca95046e08cc52c42f794a214bc296855d065a267c53782f7048a29da17bca510aba267c2ad8a6f1442157c4d682f70a3e231c88b86c08a3f29e42958a510aba267c2ad8a6f1442289c23a851f14e114ae52882f7133e29bc539855d0ab628845138aaf08ea147c5488aa5022e44d4522822312ce2a741908ac713e5147e295851f021a0464533823f04722c2c8a48aba94f329444cf8a6f0aba0cb4297852d14ef0c444f9832112cd29ce2ae855b14420934125824114ee2b7c5578445152a046456c4a6f933e0bdc1968a510a5e14b4537824d049609041888a7715be29e45394a6f94de267c1968a5109d213ac2af851f09b20b5416b82eb054e0aa471c81f114fd29be4cf832d14a213a4275851f09b20cd470c82d505ae27c416c82a7055238e431d89ef14a7150485c499f85ee267c1208a9506e62b924cfc32d22451b0689b824515290bde196855b0a5e14b41148311224a09a417b86c114de22e450080bd133e294a537c52f0a5a0cb41148311224a09a417b8a8d06e608d411b855b155a22d423a8a6e955b12345374a8d846608dc11a8a59951a29643788aac933f092c89146c18ab61574275855f09b226844cd899f113608dc11a84750bf218443ab8e2f0d82363c47782ef14de0dcc0d4805b01e929be2ad8b0f163a434c5375125865a13a4275914505aa0b5c152855d046644928a2ca510a5e14b41968229062209341258a5305ee29ca557c55b0aba157c4d68a21017a231a53cc55b0abe0cd42fc89a694e7156c2ae855f13e626544f889ed017a2abc4574a53846608dc11a8a7314f21bc4529514185560c3a590caad04762a32563c52f0a5a0a9455ed14d061d293655e8a4d04422b1a58fc2010462160c00f4af7801602ca564cae504662b02544c5a30b4e450253dc5a71bc51bc601c90ce8b5b16746ef426d95122bdc5908ac914f62c7c0928617009216b413686f103ed44c652f912d84722ae2528ca51228e0d6c8984a51a28e45145284afda22e044c88f82ab225929461ad8af5222e044c88f8a5103fa0adc155820f0b3a2c62528ca5115f9454e0db8f20a2a316748a7511f89d6157c26c911ea29f00cc6f1514d84860c4a896c4e909d644b28a5c5790bd9452687f8dcf0875451e559914586b644aa573ca8d1522087c54e4a4995ce2ae41128a48a28718b42c651418a5a147c341513f832a07c2898c2eb2261086e2be821b003d44f6296855d0a3e44ee352867e94ff157c49889a911e204ec53f513993520e2c4d15137817a29c2562cae71572087c5624f2782ca3c9a89aca91151a0884522513386ce0da4559512389d213ac8914aff958a29241108ab8953f2bfc1b98a9ea263157c0f84e198a5e14b470c512f806201fa528ca51044a2b02586d12b15fd2abe2fc8475155e0464586512d84920b4a895c55d0d4902162ad855f010a03dc88a51298b5e156c2ae85cd0c11449e17581a880a7014c16a51258d4a2b02891c2e905a944860d78545038d447e0d381f0a23b18ec2b4511b89fe09ba807c4f5201d44661568682a22f157c0f951158096038a61ad115186a0a7c673511585220a3c610506d868a41b2889c3af08de1122888c86310c2007a836c1eb20d9443e0708e42a21b09a40f6837494531204514510b88d611c45154a2988ea121c5144f958aa23e52884c3ad0bde118a883c4fd08de158a046c127011a007a882c4fd04dd440e4888e371225385e26184d10ac6385c0e7468988ea17e48818689098a133c2b18fc1088d440e3bf87810e4a38bc22384c30ac54406285807502a6068a87fc5d30b4617b287ec03901653a1e31d8e86a12b13fc84a826ea1f71d4c3a05095a12a1d0287cc54f0aa21d6a87bc00b002e02aa87acd0519be08845ab50f38b42169433e50f199ca08e45e650ef99c608e45e550ed99be08cc68d50eb978e43a611c8cdea1cf15442f5868099972cec631822118a52ed6018808097432e84119823917692e866658235174143968718cd504722efa871c23504662eaa870c23504662e92669cbb90472333a5decb9b0472316a5d4cba9046a08e46694ba9977a08cc5d450df8b4619f286ec15b057d436e07d811108b94366003801502b5435e69c823319f9435600c800d0165) (ReplayFast.packedGroup 6 0x171c89ec247190920ae330896d0fae1f544b886330a9e3694564882b1b2e17ac321834b227920ae2a7863312d2452439f8e4d1de204bc2608b6724110e761728165073a364481c873b1b9637ec4a8439d86320c34172816513ee2544416882b13f618cc2a787550cb604bc2608f81238a181c70f89f5073a166c24b8caea41b0c6c4b7517582ca45d2905c4ff0a0e247a904c275057d481e6df8e70a3ff016c09781a09fe701ec286900723fe273a1e3c4f90942192c7f987630eda1cc471783c70ac548160678b30a407100c8f752018c8a0d2c7f882d704b20c528ffced51d22475a8fec22d04cd47ee2d0859f1c6147e67de8960a3ef00dc0ad47298e521b8c0e651f58a9a14f26cec4911b3947ce1038c4ca3e31c5c46f49f5890e11d44fa517785d605c40d08fdd22ed47be24a8393087547b682c8f6ca1c306fc87043f987f210ea7bdcf7b003d45d60e68189016e45d28f3c12f208937be1758dee8b770b9403585ba9c3b0d2c13a8ff11c3a0b5a021c39b0eea421c84d80429fb7119c7ed51359c3e47124cfc2751dd60c2c1008b3083f71aec0fd430d89fe0ccc31d8165226a267c39d91e7061947ae71b839300f6125479651e985e232622efc401045e177a8f3c5150ac9412627f90489f1f131c7c744538aba19140b88ff108a613ca8f2c6072389478e281871d0ca6133c73851e18666477e1a38ca68e5f11f43974cb98b8e32e28eec2e32171476e31d90b8a3b30cb41af51d785ba19328c4c34b2311475616e89c68e5f151c1c5872e896313e42a384b0a3a705bc1dd4dc39b8614f2603cbcd16b6039c6034f338c8e3cca8e8c55b076e129c32084f2a39f1dd40d351cd8c8a472e1a58ff0a3930b8c36d43a38b420e8a397c5030e5d450e3189142a38f192c30a861d0bc236927fec4051d093fce27c8ffc9deb18ec19a8659233a3db43be871d0536192a6ffc47d1de91d9631d8adf1d7a1df42638ff28e5f12c43978db10b921d946ff4dc38cce370c1888fb18bba10226d5c46d1b552d761c28b5c8ca71c7478c86531f620f328e2c64506aa1a822ddc6530e2616ea8e1c485014647062f3841c8993132435a46998c8a1a628dfc9b91e6e27428dec61d1a2146ee318862d1c3d46e60bd83baa36f18bc71c51b58926369a8d9cf37144d46c61fa87210a3a13246ee4a09a36227c41998a08a3630cbc19a8a26a35f0a7c67651ad8aea15f42df51aba0a616fa8d4c5770afe17028d3c32d1edd46960b882d4a3470b541668641050946862e38caa9f8b01047e2519f871624328cec63b0cb20cd47894df19be2394a6ecc5711bb1466e2f386149e4f0194793519987c6171a8cbc03d20a146560948284a32733bc1198d2a8b0b15dc2c285eca323171c64d518f8bce028c5e443bb8776115a20fc5d30461106e20d8511083d46367068f6c9ca318cc728518b82520c3a8c4c6071fe1461e26e84df05a13a760b28e9c889302f42245185993a30540c08b3ca3070b9c16e8900a3030b3416a8175050945fe10b82d4a2fb136429e517b8b3e1684260517989f2140c5175177a1923a3a8bac05b024145ce23490a2815f02240575171877e118a3bbc63b0eed45be2ad83b708ad45b631d8f28a2d7023c132516989fe150c3138f54a2cf0a7c62d444389ba110a8b2c3351edd458e19f8374a2c334d411b8d84a2bf13fc2b2873f0e3a39347c84fb787da3edc1f540c9876e03227aac47b07163d542b1515d96ea43d28adc45f08c60edc24f51598a7a17548ac4dc38aba199c6e18310a2b3181c2044e519c721424728515783fa0ae28aac6270969453634183998a120e628a4c5432101451e2d386829dcf178477351458eea068a762c2db05ca23e23bbc1651d791c0e1998ec50eed1b6e0db832f0db61c0a89ece1f0d4144d66e58e0d22691c0e0db832f0e051dde31d833306be1c0c380851b0eed44d61998f6d0a363c826cfc32f02ca454c6cf85baa2670d1c6dc512b8a0e0b943284f278a0e3c9a38fc71f0ead44a667082331a39449e1188571042144961c284a509e5448e2f38610a23f1574251854f0cb6022a79ac50b029a3cd288bc46708f625f2885c24d04921a8282ec0cd042e417287ec24304820b52870c27b0259434e5e584af16f904b60b5812c99b7336c11d8d4e9fbb13747ee50d182de016233dd0af041a169c33d50c9840607fc1694edf89b63b7a82ec3bb00b1412e03d8a8d953e2a32745c4f91d154096242848108d6234280dc4a10a8e1ad2805c7e30fce007a76dc63b1db5401e0b891268c9b193426286529db3189c27c8ed91fc13dae06d87269e9b0d3483d4f3981aa3bb62498f6a9dc718ec32c85f91f453b3e0bc835303c5395e06a860708c138562a3904a9c17141c7764d118a0e401a67dc4ff1e71334e27e8652843707fc10d4c7f88ea442a2d2c5990d510ff601890d087030e041fe43a98b4a0ea25bac5af0ebd2d1e0b690c8963b022487e4b0d8066082a585c2e91c152bf61a4900a95e313d42a08f4c957305b455c4ae7856e4172572c5091d9d2b7e32c83311ed92b663308e7a959309f431f4ac78ac2121c55dc7410ea6185255cc1e91c29115e2518b4687b311bc1d78446812314f4048845680a301441ec83c2955f06f42af86610aa214f2556cc7f06ba31f254ec383070a15f42ba850915392a961348374953f)) (q (ReplayFast.packedGroup 6 0xe7402b845506bd1d96286815300851156286807b200e0d2c3228ff107760c9c19184548bab049c094920088ab17bc4a48d910c0e1d044a387531d510eee0b8834b0c8a0ea47f8850d10be157433084a315ca153c22b83bb22020ee459885d524020a042c6405786be0e7402b896f08aa28cc199832513a60bac1718eee88ab379419289d288a718ec8ee405780ae0e74229876508aa0e7402b82eb05c6203a708cb311dd1203e3528ca28ecb25b44b88d910666384477f44539ce6114c22ac2e31d060ccc19289d488a713fc4b883331dfe1c043828e0d1c5e47b202bc39d00ae01bc03a835f1bca114c0b8864506960ea47f8855d0cc2128c2a7850b10be13cc59885b70786115429e405780ae1c2635287088baf137472a405786be0e746f2805708a70c9c4b6901508a5116620a860c88a725b44a1862723ad015e0b8834b0c8a0ea42858f352202114c42f805703450ea610181ff05ad015e1a586451fe2128c2ae84f30b6e11642a786610eca047424883c300ae0b5c1408d970d0618bc1d4858d0bae11023b2c34b0c8a3fc4251855d09e616dc2a78661223e007c02b82d70502365c341862f1c3d114e1a586451fe2128c0b8855d0a1613cc22c910108a6047488f80b288a7142c251834b08a6125a1afc39d06be1d94789850d00f6401c4074f138a1a01ec4ac9007064a270a3b2c39d06be480c789850d00f605c48038e9305b20c6c90785410a860c5c4a68949128a427c3b2520f8e6a0c5c4a64f1389fe483c16d832512b618ec19991db0a263c4a901d203073a05c474982d90db5480e1ce84ff0a1a01ec0b881a3025e483c19292031bfa255a901c7cd0a1a217c32281710cb6157403d84a30a9e3cd48808457077639741d6801f223e48549018952a42b25542a185650e761c847878fbca41f01ec2869007064e24fa906c2532389482e16c81711d25477e27f920b08ea471413785ef10550d7e1af91df06360c5c4a151df93760c944a8482ba1f6184a1afc2e3073a0d7c35282eb19450d7e1718e731056477c90681b7063625b42a0874b06bd48367418950a3bf48344fc482b8cb60cbc4fc89f71b22471432287410bde20ac76845a596ea16946d247dd8c563f321cec7dd073a3e4e1938c978646252a1cec7dd192e0e747c9905d868e1a946534f9386660c9c4c2439d873a1f7464b834f0cc209d432291c50616387412f824702f63e4c4cf8dfb864e1faa64bc7dd1b29203e18b831b12951f7682e8dfb101e0e743ee91df068e325a8efc33311d60c944814c9785e20b8c64b47dd8cc21f7417191de8fbb13fc1388d910aca09bc47385430fb9477e3a08753069e19841788aad238a17bc1238c6d046e183a82ecdfb101e0e7482e86a523be0ccc19388eaa0bb41743a08753069e198413a8645238a0c2c70e85ef0c0e091c12f817b1f26267c75487bc9f2701dc08d8037007200ec90485a520f137ee407839d1bf63e4c18d831711b53e4e47a832511b937ee82e873b0e7e1c747c98dfb09a60b8c27f86509f2741741718f92a0bb13fc1388d910aca239c2a186331c6e238a7c9c7470e0e3e4c197835e9f271d043a9865b238a17bc3038ea91215247e32d891f238937ee7068dcb1bf6243c1998f6d0a36073a518c3b71cad2706038817b20b9203e1ce880f138228c417286a5241d28c627f8661146245241388d9104de1f7423a8f92a3d3181c4bd47dd88ca2a7423a91c515ca181c2fe860312e61f742c6862b1c6d28c617284ff0cc2059439f87410e3a39343a98ef1025e48545188f2f207247142f786071d522772518c4ff05ca1cfc38e8e4d1de204bc90a8661242e04fc8e285ef0c0e251c23a8a31128a12548f44a318a821cec3908a30a42f0c8c4a45215869e1984572854f0a1238e425d861d0c560e0c32786370d42387c792c20304020c2a4e0c39d101e0c3417284ff13823c94352830d24221cfc38e866104ea0d1c74a9213a37a19fa908c2711b22260a792c1650c661b5471b812f1de21d5472689790e7e45224e0c4ff0cc227048a482711b2209bc23284751e4a3e4e8f2897a9e4b19843198ae5153a38dc56487d912e617ec8e249c185ca13fc0b2873f1c9a062402d8ef1025e1cec6e5834f0cc209d43228ed7238a0c2c0d681c11c3a091c12f84df09de45d408d849501662c7401d92090b4a0fb2407c3191e4a0c341728165101e2714797895a901f3c9432d82e502ca13fc4078f2f0f9a1f3c8e2860712aa11d41378f930e7e255c7268ae50a9e14247788e1f025e4842407c65b02ca24fc405880f0eaa40e409789c1238a2b942a785091c3e48463158e38a41f0bc4651520ba3ca27fa81ec62b22693c9618c830d05ca059427f903d0e7e3934778812f0daa3c944ad9039140d40f68a482711b22254c4ab86331c6d3c963a087530cb60c9c8e285ef0c0e2554754c4750c2539463198ea894633ef426790b8945f153c728491f8bfa180c3198ae520790e76905839d123e28bc4e9832512dd28be1728165241a27e4330896f14621a945198ad90c7628bc762cf251cf128c651889f8873b0e7476282f1232120ae196832f0d42181c4fa439da4160e7419388e0873b0594172830d073a1984415903912e228c613a864506960c2c90786a090570e7418682e510563bcc19692110d4a2b6451852118cc209d48e2830b241f) (ReplayFast.packedGroup 6 0x1b7409d8c1095e3059470e46dd944640cc4e64639827615240b281af0e761cf46e586d7039a3d040e34137850e01140d68edd0dba0cb40ab8eef092a196c0b286450d4218e430e862d026e0b9c3954639808a06b476e86dd065a196c32286a1050e055c777849502ca3e0409b86391462387450f463982760cb432d86450d42141c0d7863908ea1cdc5788caf01320e245ba843c8c730cb432d86450d421544428884f1d8904de0b2840b1446213442585450da60b9c39f875521721c7470f8607026e18e43268395143a1d2423a8ca89ddf196c28381650aa22844420883f141e15143698ef3206604ec39e832d138e36c425a86450c3a3bae76286a09dbb06b40b28157008a3b746e88e37025e18cc17387551dd30ca44e74edd82ca284481989c70c6620fc420865b0aa24714762c6031f0939e631d8e578a0e0b9c76246af8a0e0b7c09c86af1de138ae3528ad882af06b40228157123213fc489854b0aca1d043a9899e99471054563435f865a0d7c3504a098d4a1a02206c08b0165055e0ab84550819247e8b68a268db346cc4f8440d82ae06b4022840d0cc21a9436c8ad904ea1b741968e95061619fc34086311ba91b661788bb519451036283816505ce3ba465c91bf081a04bc09d86d519e110360b281af0eaa2824715415782ca06b402281570d9a141c48f4157881a06b40d7804502ae395c50c8a2305ce152c09d8e490db202940e34e5782ca0b9c36987410ea640e450b899f8902466a0abc65b0a0e05940d78e5714220b9c572815705e2273c64d81390b8238ac32185af065a1a820abc2e710a2157428381af0daa055c0978ef11c561a14196876f0ca218dc8dc899e9caf1b4c39f871d1d3a40cc2a7865b1cae210441f89c70b8e18cc7458ac91b4a1bac8bd85fa881b06b4022840d0a0e0594366891f94323ca4173806b08fa133c76e46cd8a8a1c5a206c045035a3ba432d850702ca06bc2ac891f0dba3bac50c89f114460b9c2a5813b1c9239e436c86cd038e36c417c84b3081a406a775c2e70da61cec390854502ca40e450b90b9099e47142f786071f7a2872774c16505be3cbc74fc31f13e1247e74f8851109e284448f89ce9d3f191432d81650da63bcc39f832d0e3a1a841af8e571d3b04bc80e4e578a12153c8de8e3886bf171c1af4e1d85ce40e236ec165035e3c8477986dd144639341738e788dfb1bf41c84d9fa08a1cfa678ca251e6e27ba65cca131e6e27a2407c541027e189c8af475b8c6e3ed239cc4870902282a1cec5a10eb506b602281ad05e22ed44078045035a2ed4178839d12be15444b28c9b0b8e125464c847512c20edc79f83ff0c022dd421c83950b810e7632d88df19e225920d6c04511be141c39c8965035a1a944b3863b233a42e44a7854115b2258a0d6c04512ca237c28387390cb633c44af839d12c615046c891f10e761cfc3a0895d1b9639343a984950cb6191465c894f06961bac7758275035a0c2c1239174997305940db9153039a0cb405b86a11b5217bc7548960873b257c14384ab0c6638dc4ae839d197133c62a1914921721cec2678ca58e4247142f7860723f1325e30e8e9c976b0b9c16e88f68e730b9c46f4713825200f40af47038716219237ac5511b491bae3228fd68dd30f0402c46db879a04bc25789570a9e37da35bc48704dd1abe3898e708c7b1a0c314c5e1158d16ee25d8f431c710d7e3038e8a808b0c9c02240578e761cfc6e5871d1e06073a022c5bb00ae0d7c02283c50b8e0b8c64d82eb0c520ccc74f4629864625322ddc35f05c61c0c17186db12b50d7e193835e897300f4105435f808a196c02b84b91bca0d2c32286a10bde0d7c64b44b98cb6015c1e285c70c8a32941718959090e0d7c88285ef0e8e1a8438391d886bf121c4159104844f0cb48024045864e0b8c022835f0e0623aa022c2e502ca015c1e285c706be140c39c806b1e5216ec64d8d9f0312133c31e863905e21b4437585c9079e0c9c2c9828716760f144ad8275192208ac37a86af0d6e1ba431484af1826089c5da804503ed11561e2870886bf0c9c1af82e305e2387402b435f86be015c1e285c70cb60d2c32282750d4244f4185435f85c6015c1af865b08aa33c42a884b8994b0cbc2eac355194912e62ea84b91cad3aee8cf89089d17125c5148cae9caf1c5c03585411b3e477a1afc05706be0bc41718e1d878a46421afc4df09ba387402b83c50a1e0b8c31982870956136c2e38cb908aa0d7c67884911cad33c617185d50e2e01ac2a18d9f12a5175636d88dc86bf0d7c205839c88ab23a44ac806b1b3d0e762818487220a1cfc38e8f190ca2133c31c83cd07a2009c3a4435f878a125c6579117145225da02bc39d06be015c22a85d519e13956192881c99e328cc6788ee9064a279a678c07b0a1a28cc770812f241626144a5863b066633c44c084f90c4e3a2c75d87630a264632678cae50a9e1d94108894b068e1a941038cf0994f052c87045d5864e11541ce835f00ae143403d866102e2401c1a586450776068c4a58ff1130217542f7815f1db200dc2328123241a047222ac05706be0e7422a83271466143403d8171034604bc6538e551dd30ccc82e4e5589fe48444a689830e7a15043138fa0994f05c45198ae5220208441a386a5194e316c1998207129928ce286807b200d217e31d8a5288ab)))) (q (q (q (ReplayFast.packedGroup 6 0x73c0d646eb88ea28320e7c0450106073c4ae46dd822e32121ddc3ff07f203dc22e41cf8e12379419089e880df401c6f7807500de052c00f8403014e0fe20d6c9c702c2257202bc0830a16055c8f58709010639cc0ab80450cb619140d68465092a28448ea84ff12ba06bc2a285630e82015c3a9832d1c461a820d6c0830a16055c0d6807b1c6e0e4c79641ad8106191432d8e73008a28448ea85c709fe25740d785450aca32bc02b8475065a40145064157808a073c50c81ad0776073c0228157139e288c36cc6270e5d1abe2e382dd19350eee0418045039e1abc1dd46b9863e27ca357c32912c90f1e1de84f2877739cc4e741cf877606b40ab8083008a0f1c0e78a1712be05860b08d90839f01140418157035a0eec1e384ff08f6150c8b485630e7e1c744b181cf144a194e31d8ec0839f06bc27f854308f6158c39f871d0e761c846e591690cb6191476084d3039e0cb435085ef1fb6181c50e43c789fe27244e6847b0a863f641c58563025e1cfc38e8f19079a0f1c1e943bb808a020c0d684550a9e142c0b884a309fe157432284f3075a0eec4af85450aca1cfc2438226877713fc23d85430ac61cfc113cf190a16194c7f683d0835b055c0418045035a089c50c8a11144e273c4b2807b0a1a18ec1dd8a2309f2050c82682d91fd50eee0418045044e28442a78ae5094606b4513863b0a1a01ec50c81710d5e130c35283bb143e11ac2fc83f50d723fec7d146af810601141138a1102e23a4c16c8ae5094606b4513863b0a1a01ec50c86510ed61d4c1dd8a1f08d6466a1ddc55b1c9e0e9682985c0844f06b40ab82270776020c286807b09fe055c02281711d26068c16c812f074a286c4e48a170c76413a1d2c08302e23a4c16c83bb00f613fc0ab80450a861abc2b283a50e7a36c476a91db14490eee041804502e23a4c16c83bb1436257c31d90c48777020c0b88e9305b22b940ab854f0eca084427f80450a861a942b28c5b0e7e1c741d282a10c990e968ed89d0844f0114509863b008a282c2a191d5217106b602281ad1422020c022896502ae273c1138a230c4e3fca113c04501060eec74f41ad808a020c113807b1416150c0ab91d50cb606b2113c157008a089c5058045010614344e48ee1025e175c1d28a168baf13fc6fe43a58776257c18f89ea844f055c2a184ff0106011411385d70a1a3b8409783a50d5f055c24080830a1a3b8409780450d5e33ec4a046af808a258a2ebc4ff138e283c39c86270ac617566f491d6844f020c0b8850b1dc204bc2ae8645094613cc1d6854309fe196c0228227074b159439e86d7014a4482113c54309fe12042b18ca50e7506b627f895d0e7206bc2b181ad00ad055e113845502ad089e0ab8083008a089c1d2455989ba3f0a1d2ca191ce6288c1c583c505d615640d080750749156650c8e7314460e2c1e28151074b0e948d043c780b6133c81381a0844f17542a281570a06159439f8f19035e196c2ae83c5010639cc022855902e219142eb805b0b8e089c50b873907a20f4c55383ad09a2133c27983c7033612bc6094227878a171c281847b07a23a2c1138e168baf020c1758de5078a01140d085d713d6171c64d8b3b044a088c6298c63190a0aac1208c9105f631ca2ebc5450a06159439e86d70106068409791211ce60f140a883a5078a171c6518caa8bab055c041804505d639cc2ea81a100b6140c1e2873912be428c39f8f1907a60e2c4b145d5825e257c7ec896282af020c519815686bf0b6485c415786be055c04180451422284c420883f1bea27a42ea807500de38422eac2eb1bea27a413a81710bae401a1afc13706bd16465988f7a86bf011432d81ad0b8e17520d6c64506be28420c4c5f912c1055e022895d026f28cc041c137008a06244828661010623dc0ab840b035a06bc48c84ff0a8a159439d873d0e7e1d046e58db10e3a3c643a98ed5122e1abc2438ec109a6133c0e783cd07a2009c31d890512361bac2f7860d0b221bf2357c40b22061a9e30e91d68b4b0d1c7004083808a04dc2d2891b0c7606b404189170a9213e40ab8551123215946fa873f120a1c7433086a51d6916960d68045026e020c48b854909f2055c48c85650e821d4c0c489050b4a244424386398cb6388c37545a5892a196c2a886eb0b4a32bc23a8a311229062619081ac810704dc0ab81ad008a2464041891b1c5637d44824083881618cc88187b30f6e154448c84870312140c2a285650e7e3c6438e873d0dae1cec6e584ab035e073c0e88e1709a605a40b383d1079a192c1c480270b2613041c8812f0e16448404186a68313196c31986450f6a1ee42a8832d1dd504de09b8165008a18e448f81890c731abc09b81ad02ca011431c8a231cf2289a31cc1ad0da618e433081ad0da61cfc38e813702ae154435292128da304ec25a46398e7e39343578137035a141c0b28157008a33c465c813b092a061402d86388d5f04dc0d68157008a1b4436c86cd139e289c31d86ae8db3059436c8a11139e289c71b82df027218ec64b46d9a066271c74e8dd08da304dc0b28157008a18cc71b8e2b19721b640c4c6cd035904de02281ad031204da365c32113e1062632d850702ca06bc32286cd05ce3ca403584cf03121b2c3688dcb0b923c841e8832d08e21a843038a1e826f01140d68edd02ca04dc0ae82e705e2) (ReplayFast.packedGroup 6 0x5c41768db500f21d82686c5450ac9288609781811f3d280e5018335065e2882501c9ed0666280a67dc5f913e533c63908dcb079d015e36f80570e4a130c22647298ace09bc28887288e1311dc224c7090e761122096c1bf025932e63208fcc995313fc8bc4ca589ee3852651c4790c25325e0758fc89923128c8594c138a063f525fbc5071f211a7e7d7869e8e9b03cc1e880b7075b0eb42678fa908c51a2e0db8e0d1b9619643454515866617e43824449817a11dc3a6826f0a2a144426181d11f2e1122394c4c70e512da628a85668e5302f4394844a955311dc3844a7f891244123a6c4770ace1c2439d47059b963834346868f0a3629fa266c3330e021c143a68e0d1c5e41642664aa7954e0db41b88ce4954f33bc1b98cd694f70e1c1c184409467181c3974097845a025a129cda904a60eea518c3ff22e11bae24386ea8dc338bc37090810a2a3c82384c7211b9602f40e981d109a23cea258c4ff0e110ea63228355075244d220bc4b11dce105a064c49301910d0e27f8342944f05bc0d34a1b816e444a507c2e50ab1282e7c2862d0b1a18c47c2491f894a405a48dc48d04dd245645e847714192126243848d11791ede220843d07fe12723dac48908de23023d9c4a70c6904b613f812c8ed7085c89947698406455a3a8c0731b6d1cbe06a870f89221c361ff845e8e1315048aa46dd887a10fc25b8faa8d8f1b1c387413d827a1ac2357c55b1d490e7e1cf84ba8bab02f47dd45c99ba238dc09790728ab313fc35b84870e7e479c6fb438d8e1a0e3222dc4310852116a1e7c0bd079d12d617390b888ab019c74c43cf9f72134422643bb87fe123c7f2434385be3bc2113c4770a86158c39d8dcb0e4201ba0abc58d1b7639aa099c64506861a7a037c3f500bf02f47df40578dbe372c392873b214d014e1ca8438808b0114041815700ae0f14029805f00b601bc4e782dd026606648c8413385ba25940998a230c4e3b54748864c8267213c42885510a1638ec25d861d0c5618bc1c48133075a0ebc50f84911e7e17ec22a406f8776089c02f805b00a6015c28183c502ae01142e38487079e17542a281610ac201bc39d873f0e8212443908f190ea61cba1e7c9cd1b2201bc39f84911e323bec4e543bb80be042c1dd42278106017c029805702ae154402283cf0332089c02b83c50d5d089e1e285c702e2128c2818941090e15142b1845515521cfc3228226879f020c0ab805700be142c02d85030aa23a5c71d84bb05b218741c4864d0ed6172424383d28267140c3268dbf079d017e029804500be3ba44b240638bde1bf202fc04500ae0f142e380530a06055c2a88083081605c41dd8465092212d42a2856308aa2aa459d8aa70e761cfc3a086450e421c7478c8753044e017c03186dd17ee04cc097863d01321cbc0b085588267140c0d08c1305b2193432884cf079a0dfc25786ef1092273450e870b0266425a36ec1051909089e281850b1c7a089a25ac15707761244232805300ae15440418045096a25042eac9630c4e17548074559939627342a0900f0e7a1d046d887530966184c1c485ef0bf23f4c4e88537238912d60b8850b03520b644b091e30e461cfc2b085110e120f621ddc057078a171c037419b96d233cc066c2211a1901be2438cae80a7020c0ab8e7300ae140c1e28551008a014c02d80cd109e171c037819b08ca124450f8efb1e321d4422a81378cb6388c8e2406f909e21441e280a70216042407b8e8f00de052c7a284db1aa614e4238845d143d0336041805300ea0bac0b88e7300ae140c1e281570aa2011406685c708aa19146f290c9026e1b740cdc07507f20e1c29c8403033504de09b83211051066e0378e8f03363d1209bc2eb0132029c31e812f22ee09dc15c8a7b05790336041805300ea016c0ab8e7300ae140c1e28551008a258c2a084870ac21cfc78c8efb07a225841d684910775014e04182eb02e2015c0ab8045200e15640d084db2192052c0a88053019a04dc02b808302ae011442881710ab24324841811b21fa06b400f8403012e14ec22a81cf86aa442c16a413790a2073a066c85105d606840a8814b02e215648648e73078a1544066811d07f2100c74440cd90a20bac0d08151029605c42ac90c9200e136c0664053826e06bc04182eb034205440a5812f200e136426b855902e2055c73980570a060f142a880450392151431e856501321cec39e873f0e82372c3908db11e321d4c029846509221cbc25a861d0aa2115432d8de50d0617ac2118de30a7a08d411c81c30126311a397c5030aa228741d783cd07121da42f785f90dfa2892029d0c9023a0fe405b83870806074400f832d00a50336053801f019a06b231ec5451b5a448209bc08305d606840a8814b025e05c42ac90c9200e136c0ab8e7300ae140c2a8804512ca258c2a084870ac21cec39e87410e4236c43a984b3096a0e2430e8137092225841d7863d0ed21c262f785f912ce1bf632d91c48c7b1f4c0e7c0a701fa007c0d6c21721a104de4b28487078a171c6c186a50cb618f202bc137035a015c0418045039e273c51186271fe625920e7c083035a01ec2868171034604bc74982d9026e055c24a8057008a13fc0e781af0a8a159439d873d1b961b5c8908099023a02dc0e685d789a642e20e7c9410bae258a09bc137035b011402b8a0f1422)) (q (ReplayFast.packedGroup 6 0x3d4443548d39062003400c857d0aea0bbc19c82751b720c2c46981ed04823fb62e08de3015643aa418c83106421f7a63acc751fd941ce0f58f80a0df157c0bc9124a0d714cc29684f29cff39fc2b14a958a4e2a52831c66120c5419635686f8a0c73a54340505d8a9e38c2376c10f016107e619b86ed03f11d562a290b909a61d5282cc3f3209f17bc8ad4f6d8f062e52707c6591eda383c8544b9f975a2f0410f8b9ea09b17e46615047856640d686f8de2841f3bdc10750278aa21aba3a5c4750bf21d2a80ad0151c3938fe0ee85391c7d145e1d784710bf2145c7bb4f53827215247a9501d9bb62fa280dc21f1a893dfe3168f7ea02f092c16a413d8a7210e2098c13102794036320828105a1401e19c910c9dc70bb48864e4785da3faa0e7c645039d13260b681e71c8d11362fc8f771dc613243bd41d18bf2113405e81d09e8b0ba47a25005867e0ba413a830b11260dd26a1d09b20b506ae0d583149a07350c66e821f1a053a067408c8e9ff715ec323828505a107360e6873b098e158a7fbc495087d3fce00c801d0386247a09fc13f09613fc685790c30cf9311e8618fbf04152e2e2858e308ddf00bc0848ff4828f08dc5c58c470bc231cc2d6874880571bbc01584af028d2e2e2f08c748e931d245c58237172d3fb6623823718a93f5e2578cac98eb08ec1198c749fab06641784fd3846a08e46234fc99f9225d27e6c2b3215d3f26051879a9f8708d463c4783846a31ca3a4c23f046a31d2363c0b1029331ac11a8b8c828f1b1c0a44125895e00ac0928617052a051a392cc7b0dc712bc0158617052a1d22288c2170a211b7e06b8744889b1b8c3c186df0e4a02f42fc844c9f7f010484e4f8181a23b3a7b9c1f503e605b47b9474b8e96403a7bfc65d1f010f667bf83d89f7704ec259408383e2020a7d0c1eb1f4129de0528a769f7307ac1ba4f75860e3dd2368c5490da11a7e837869e8087153c0214f9f8a9204ec0e34dab8a9602846d541839f3e04bc0c1817f03093ed62a7853c9f5f05b41a68f729f57016c6db4fa9865a44327d1ce7f0acd3e860688f4c9f2f09a41bd4f9189da0fa2790c5390a4e12541cb80a908753bc60d78f21206a3bc21d2c59d074907fe10181ff0599170e0de866706a20c421edc4e709b613bc270905307b6170a7bec2e30c763a421c9c54d072610e27bdc35901c21a8429b853b08c613bc0f24f5f81ae096c83b4f538c4e0b7c8314f4584ea0ce46dc88d306153d0e6e685d3016a08c27a0c0e703093b6e23c8eda9e7f080c10083149e6b129c1424f27809e44ba75bcb8d01ce2cd242bc55d10ad1a562ae869522b139d61738f2687af0f5c2e34df1821a03ec0ee4ce78cb637c2610cc21054646ba5a3c2a119cd23561498ce8918704a419c8284916f079c73a4191833e064427948a98c7637a2449c36f059d1e6e449879b065222a2440c2df0da604e46cf479d89fe15142b2873f0e3a3b023cdcf3f1186220419c879d0f360ba413a8db9061622dc0b882d10c8e190476b822f042e163475b8b3091a709041ba48b791023cfc461833905d23b1c4408f3f11860ce41748db90432220413a8f3f11860ce4185879d0f3618b43188e06913f3bec189488191a63cfc46188811cfa2352440cf3f11863cd417488b70f3a1e6c44088931bea012c44f4881912618ec44085450969012e0bc833f03d22d1c1ba81e30096092c26e82d49e6b3cd445b4f3f864e224a79dcf5f0b193cd6449831f11511d2e715873a8e0313fc7a98ade899b1c04266874b1c1a13147be4f2f82de01cc6da4f2da01a1a82789c7750b753c0e0bc8e5b83be396c0f2456d86fe15b277dc33b046131b663e8efb189a08cc11c8c6d171e09041348c5f07be00bc1108b369df73c0c60881c5171e00e477d4f03807a3bee6f185a3193a08dc11f8c6d171e09a41ef4eefa2f6130471c84350a123e9260cceef18220a6c60c4eef85320a8c6504ba9886a376a03fc00f000e01fa03ec00f000e01f25cecba9047e08dc5ce4eeb805e0f7a76ec50d16ba007c03983e8837306e40ee406f8e42372c0d7806e9d8b01ec286854d0726374424a876507d205345ae80a71ecd3ad60d28ff70341051609281449a0f08846834c399f6e127a612cc39184a0a446754c39853e0a3c61c4ea5824e070a74fc73b1d3b17e4715444f82e2113a74cc5410a8615144ba4e938ce6186a227c1ed089d3a4627f90469d17151489086d70e7a159a73bc1ed00f639da744c4c31cff432c0784de989fe15846f4864a809706a40d2804b0062023273cc16d03d24192735c50b02a64512700c16d20d537f67008dfc9c9f0d440de8dc38cce15746e14da1a2d608c26b3c1bd0cce36820bfc50509a205fc1e840438a12010a676c5db046133a66768ce9052e359a676c289051e33b271ed11b1c77383c56f4e2b8e4238342264e1d8a0e0b943274e1585d20de2708c04f0101380611d8239179137f6670823f173d2da662c8c09095e313a288c5b91ffd017e3908dcb00bd130e2a184830acd111e3a787570e4238bc2b3826f0a22130c2234729824e0562348c6450d411136226844b099e3dfa227c2ed1d25074e23b8cf10e762da439441d183a6074426884d30a32146c2278e7f0d2130fe072884909162842610cc3f054230826fbc165206536fe16e8dea9b5b36cc6d2476183d2) (ReplayFast.packedGroup 6 0x158a22bc2cb157213fc2eb87bd1c021e4c3e785450aca1cfc225cf191da50b2e22585d7059620b43d886cd0f9d0b2e225845703d6193c22b87a5059600340f5837306e200740ad80190aea02ac6f18dfd093319cc16042cb88ae0dcc1b8844b0f4a143c00681eb067a06f41c384a50aea2abc330885509320c3c1088d03059641ba327c7bd0afa15d42e2849d08ea360a31bce31056e12ea25fc2ab055a1302234c1590981115e19e8e028897112c0de906d08ae112c3de8387094a12fc3d28aaf1d3211a472180b70c6e1e6c313878a8c6f3e8c051809f0fb511a623b84690f3112fe811844a88af112c3d2844b08ae12fc3f385452046206c09c915e897f13fc267880f20461f2a22bc44b070e129455787a30f8213fc3de87bb22e61cf46d88ed520461eaa225c4ff0bae1ec422584bf08ae20d2267c13b1ea112fe27f85090f9e1b4c39f871d20de18dc173864e88af305c7a8444b90da175c41a8d910f7a11d43a087530e76383439085d71cfa20f430e87bd0896115c29d86830bc217e430644578bae39f441e855f0f7a0e1c252853d0caa3e62225c34102f2175c73e883d0f7a149c2a881e5105e02dc1fa85f908950b6e36884ff0bae1ef41c182db1052133c3d882e50d9e20042b2873f08ae187439588350a12479c25f472b85b6175c41487b109fe0b9440085650e7e39243e7445789fe175c17288010aca1cfc38e855f070a38747c7863702f2115c41a872b0f9d20062a287ce8d9f1ec4416846f0d9e4412267c4cf0da11f7e0b69068899f0b6c2eb882905c60b6c2eb87bd0f9e09c439f8f190e3a05b427f855f0ca218dc26791250a16143441a882d08de0f341c5882f1cc63fca16dc2db0f4b153c40c42db8f4a13fc3de87df05b621cc43391730e7a36c43f98ed515fa209216dc7df0f7a18ec006801d0032004c400880720162bf43e582db1bd5201e193880189fe21143e9884d22e61cf46d88ed515fa204a3efc387094a2aba3d2c6670fbe0e1c2528aaf0a9e1e943ed886304e21cf46d88ed515fa205a3d2ce430f7a13fc8b9873b0e4211a433380b720ea17bc7cd46d18f8e201c3d287bd100a11d427f85450ac61cfc39e8db10bae1fec368886d0e2e2002368c01d001a1e94401815b1daa1b447248a510fe9201e3de880508ea13fc2a285630e821d4c40385d70ff639f43fe8de51af1201e40385f90c2539be0a38c869c5311a42a184c5099e158c7e08ddc9b1b04ec7784cc39ee63d3260bc13b0f9d0f662fc83d8839b07342fc85151986305c6c687c10f72050c80287aa9b1b04ec09c884d200a206a0e6c7c510e63bcc0b2832d039a40e442982d9154935e619287f494a30b6430e8e6e839b0d7481c40578a8a06bc23b80bd00ae33c40e645d78bae1ef4528832108ea35e439d911a9af338346548e7d0fe51d561738754953f14341c18385153e0f9a654c6591f31294619087ea889b155432c844c90db1424381c54f0706003400e87030975216e1768831867e4432314c6a52099175e31485d70f7a12941c28831063611d442d87a30a1a215c71e87f290b71ef42eb8831063611d427f826f1c7a1cec3a087f31b961d4c71487c70cb6211e7118f9a906320c42eb47039f9e38c2314c5d70c52153c1c187030a1639cc718861d108e13fc42d864d0c960b6c31d8a671049216e3b68e2f04e2216618b87ca908f18a43818e730bae0c5c40e47038bae18a4418886d0a9e0b942ac8f168c5318a4423865b1e1e433424b8ca9235a1ef41c1800d003a006400988591af21c0c42d885d2221216e8508fc11fb51c0e381887090b3433442d885910bb20ac8074847a19a125c3de83830b0615f430486a51b0e35f42fc885c8c53175c42385d71e2e36343f5854114a23fcc2a88383070e18a42208439021e3e027f9c551070600341c38019093a3fca528c5d70f7a1fac2378ca90ac61cec7068adf0aa20bcc1c384a5003a006418b87cb0fe6070c528908ca0d3079c8344fcf8c6605627c6c0bd0f413c5e18d87d69b1b0c6c2eb4a67894a0e1428588568baf299c3cb908110a21ef4533879708ee3f3c78b87b905ce175c6c64f1794ce1e5c3de885109fe11dc7e785630e7e3c647698841094a0e14286885694cf21443de8a6708ea3f3c429863b0cb213fc2b1873b1c1a3e32533c4ff0f7a0e142ae847514ce3f3c2b1873f02f219147c087d303ce3c5c3dc884105ce392422b884c9e2f1ef423a84ff04de1cfc38e8e4d1e2e1ee4731c1e71f01299e23a855d09fe0bcc25283850ffa01140f8826f20961cfc4208f19075e0f3442b850b14ce196c73150818f7a11e442986590bf23ddc3c08e2f223621427f9c0ab08753f3e2a287d29eab111c3094e638aa23fca674c4f51ea92e763de85830afa17e4304849b1b0d08161028b9c968f33a45a3829b19d138ce3d0844910e9234e7e7900090db0c6c3d1486b866221a632c85f90d19211e18d87e690630c6c3f548198cc21f7e2af81bd123d1ef63ef87bd064e211a3dec83110321ef42a7886b0fbe058443447bd9062206473e886d0c760e0c46987bd10d613fc3ef81611a1a21a439f850b0e3a38c430e82dd0c9d234e73e886d106205f443588190c760e0c006801d0fbe056409c85451ea6457c7198868906320c41c18db31616398c41887df05d20ce446987bd0a0e21a4763813b0c3a))) (q (q (ReplayFast.packedGroup 6 0x29d42708531049a118c56e84e3221620b422289a70bf226b2222ca03066a2a4c22280bd15ae0464463482d99f627b240dc37315c5205626b917c900f201c11f82371765201e5e482351a39200620a8b008827104c58247dd985e2d440c08d2a8fb723545a347c58b3218d2182cc2105320a5c14d8c2286070c1418147c38c822d7a3dec12902b51eee8698bc2899b0ccc26647ab86d2224a3d0c3511acd1b4623e86d0899f13d426741258b26049227dc4fb1f751a7e2a18ce88cd319a434f4547812a3ec220bc547082d1e662a88a0a8e5715447c244558a061152139c1ff04e51c8e2a7914c8dbb153c36e46d189f23c222eac4790ba915562aa91b08d9f121489146cd890a466a35bc4fd0d6d1a7e32087dc8b4b191c2d2469385c62ed2327c54d23dd19362a288d28c73120c744462984320b52062c16d220203122f9c02f1fe9175e481813b129917163348cb88a2b00f4158820a89ab00ec1d5843521120e9a1cfc54d073d115e6828d4504462d5a224cd052036337a16dcb63044233ba0efc55f0a7a13940ef42cb8402001c00c808f07e10736106820b0ae2001c118419182f2468a0bec33d01a641ea099c6071ef5038e1ac860701c21a7c7bd86931e5902b6303816d06b203847bd81e5013b13b47a4406f8a9202740a081c680af015c0718e7d015a01bc02287bd026611e48e685ef19e23c02099c0570f7a1e7c3c384ff08ea0b2c68640e380de02b40e487bd0b0600642be80130c1204cc1ad86a5008a038c5fc904d1f1904ce2c1857d0c1201bc3de81330c52214a099c5830afa182403780ad0f7a05f4099854f0aa2064443a887310ce179c53b41918aa2153c29380ad0f7a015c03785830afa18240be85f9209a19d4660819109fe11d46868cb30e76125c24d8705065a003400e8ed72096057c0e6419190e20ce476b8627103904ce3de80ad00ae01bc2c1857d0c1205f40c8904d026640140fcc329103906463de80ad00ae01bc2c1857d0c1205f4330819104d20cec1ba832905b5064643a84ff0f7a02b402b85830afa18240be8d0d0e7611d40d781c90bae0e1c25280190026038c71987a1065a02f40e9913700be2fe42f9853d07f607e45f98191060e224a0bec7eb0fe617e40e9878704d23222037c057015a01bc0be844908ae07243f581f11bca395222bc5830afa1824224817d00de015c05687bd08ae17e443a445790ea0ccc35283471aed11260be806f10a10b2e3a087530c7105f6037817d09fe1ef4352847504de1d043a9863900ad05f603787bd08ea02b40e481f30afa15d40be81190b82360a0bec57d0aea17046ae406f8f7a160c2be8e7d0c1201bc0be82cb089211d402b86610f7a17e45ce90950aa23c2a224c4750bf2361c08c8d62859702b40be806f00ae39f43f982cb03da1f140b2833b04d240cc1bb82db85d22092165c17d09fe02b473e87f31a1a1d1c36187bd08ea1e8405e80f1813e03c20bec06f00ae1fac1948711103901be1b983710b0615f473e86090f7a01bc43a85f902fa07b43e1857d0aea17041738d7082fb1ef42fc80ad0392006400980e30f3e02f4601406f86e6160c2be80571cfa182405687bd00de05f40f68191801a00642be85751fd905f63e281338bf211d47aa406f89fe39f40be816500de1c0c43681331a1a40cc39d87211c1a064458588248323145c5858814826746b42aa87f30fae17e431d83af05b62c4c26a406f801a007400c801300de1fcc805863b0a8212d2037c1650a8a0b9c81c91db10e5015e2eb8057107a18ec05687bd106e13fc23a85f904de074c39d87930e4238347cc83d90a2620b482584b50f61015e02b86a300ae02b42eb806f008a20a40e4883703e21a943e782710e7e1c741c184a5070a15f42ba855d0c8a215c53381910a1a065c41a85c505c635b461d84af0c9901be2eb8829015a1ef43c9883708ee11240e983330bde1bf441e40578bae20dc2eb8057105202b40e487bd094a0e14037804503e21f3c2a282710e7611d428a883d10ae143425283850afa15d42e282e31efa20f46b9819f10ad01be02b80ad039207cc22b40578bae01bc41687bd08e2140c8d68057025e02b441b8d83093a1f3c68682cb0e761cfc0f681191b96393477887b080df175c3e780ad035e015c09785d70f7a20dc27f8d0d0e761cfc6e58e4d00de1ec40b28ef1200609a43c9406f80ae01bc227845680df064c54640578bae02b40e487bd106e13fc23a87cf1a1a1cec6e587210c9e01bc36686cf14e61e4c02b85d50bde04cc41e46cf9ba220d43e787b103de04ec24a8c408d9b193c2eb88370f9e15143de8475105a46b46c1849d03da1c5c3d8406f89fe1f3c686873f1c9a1cec70687211b9611d4417806f0f2607b41348e7d0d9a20f4416863b07b11b363d887cf10da363441a464f8bae160c3de857d1cfa20f4304904c88af02b40e485d70f7a006400980e30f2602f45fc42cba35a32ea056c5d7015a0b2c41b40ad8596143c16584570f861b44006801d0f4a056c3f5887102761e944388387094a2abc43287eb001a161c00c85751c0a2bf40f5881d0c6a1e7c056862701422e0a22bc2cb0da2115c55c850f9bf6214222bc2cb0bae20da16dc7230efa145a165c6d10bae1ef427f82db05962ae40b681e908ae20b43e785451cfa20f41a0904b03c61e4c05b84771d3e) (ReplayFast.packedGroup 6 0x7fc0b88e7d0cc244343cd818704ea36e476b8e1b1d56169429c822f04b2095c3cc862588c6015a0c3c18704e21d043a987470d861cfc38e873b0e42372c27f8653091a175404f80f113ba18f407a812f07fe016c310cfcb192d061e19489e482630c6c3df89570262364c473896303e224e4186804513061e6c8e685ef03a647a2098c8e70a0239f44c1863b0262381457e81eb12921e6c16f8ec31b1d04c673e89830c76239c3f187e70fca1f8449c89b112920b7c710896d026225ec72f848f04a61e6c0f7848d190504c616f81650aa214042fc8475145609bc30e86250c421cec39f85c51b4a38347158e4d1b2e3ddc06080bf030e16ac32b81308f7f275c3df832713dd1efe4eb8d9313ae1efc0f88327146b1b4c39f8e4d135205940228e0b0f35285e70584d309691d6e244875a93fb11d471549d78f7e0c6c73e89d713fa25d450349fd868205e42a88661103206f47028e4315fa3c941878311050227f41b9837104ae0b543238d971cd21a0c2d38599089127f633085511c96439c31a49d79cfa15144eb87c1140d275e73e89b112ea26de4db8df713c926c619c8f250cc209d47a282e91c360b340f7822f043209643cc872f00ad25d62a287c18c7612d23dfc7bf064e245a3dfc90d06721f043df902f065223fa494c0a71e0d05f60f5817c924339f4494486381c22186845915a864b0bb4025431b863627f41908974863725d418d8975064a3d1419489d6864b25d44308325142d218619c8a391d3225d44318861188228d43cd81eb03da26c44908165206640b44eb4a3594723a6451a8a3b0c7628e427f848d0ace1d043a9873f0e3a42e4325861505ba18742f08dad13ad310651a8a3b14720b648ed44cd8e8e1b0c3ad431b942e0c6c4fe8325899a0c944d844cd92ea28e451a8a3b0a8a1334199c3331dfd28d651c865b12ea09c43a086450ea60d5435085ef0c0e3aa451a432595fa0c944eb4c3b88e20b9c9038c2a985b30b411d823f174d30b65f1823919f121a619a88689857141477e4b2f8402080c5974c29819e0ffc5f9491f80ae156c48f4c238cc2392c2938312984330741518ce2982f142c0cc8f129823128c607d0870819302668c823319b9300e828905b0cf92fce002800f01652d361198b4c853f08cc14f8c269783136c26e85bc976b19841894acd959a34825d9cc49173b08cc6354b839ad633925afcb5f19c208dc6644b5f847644a25a3cbc1047e351a13dc27b0eb92c4e0448b65161333b43404ad381122b4a582c23918392c060448efa95ef34541198cd6874f214400a80070a9e00fc5678509074d1da67228eee82b7002c00d815b0ed1005e00b8af695c716d41324acd846a2f3252fca5f046a2b32570c015001202ca56ec4a31f690a0e2c48641003e0a0c30d43f181ae0fc256dc50b15a12b5e8d182d502523f7256ac47d0716106a569c02f01652b462a78a0a959f153c2604acb82e2069c26e82d095872b0c6158d29052a348a561cac3185a0a2c6924ac3853a0a34614412b8256070a55ac0090256375a551c015001202aa549c00721692a3e0f58ea4951b139427182d095030acc86146438c06190c8e54a7798c6326c10f8c5294eb12348098d8e8ea3123430a42af837a0c4214dc29105360a841578a7285371d44148c291051229d414b829b18962b9c64a4291991e3a04148829318222b9c6504a75991e0a646074a7394e6313414f8c1094e70a5c14c8c08854329cc150829b189929ce650829718b11d463a88c190b1e00242084751807a46542b9821080eb07b403a81a082df05bc3a84a5b84ea085c1664a518cc21642523cd45044a337a3adc09f1bcd1afe13887410ea6151417191dd0c261d6c74146ab87fe3c6a061c0c30d561afa515c63b09fe41242898e869443069c0d0816d03e51b468ff86d09417426c10547bd82ba1ef415d4a0381162d0a491c5eb088123562a791b691a73ac46e84411855a416a082c10509e6373c125810101fe290c0808a8f0202088454541058202041427984111545224e2b7914a882313cc44980fb020a14c4290843b01fe0fa40808a4315420f2c2088a2b01aa28a2449c0fb0202295a439c54d0d5d219e2ce85c08ccb154421d46638cc6199470f908490ab121c510855890a3001c7b8482f82e2144416b459b8b361664718480185be061a2b5c17901a20792209c4a91e690fbe14d82990e65085610a88011611076e0ed810303e50e8e33982be873b080425384a50ba6168c2c640358946138426b839d074600d41f742158822104a000c215045600042b581f69037076c0f842499596206c5238249156a14d429984e509ae20bc5738a811bc2430c52d82ad05660714567831315a2069c0c088dd06320bd446f833f15a520be570882f04922ad401e8de30b3a2b6a417c249156a2a044178ad11b9e2b5456d85ad1cc2296c1528acf107b0714092482f90362a0427284d705b2069c40d8a470302092455a85330a62128c27084e31b9e2b5425782231586092c126910b15ba118c49485f91245206e1248ab522a22b6a222c5330a421a0a124cadb15c6092456585350a6614c425284a909c6171c8d486a504d6442c5618221148e01c407f810900ee3d1a124cacb04922b441b68a9284932b2c124881b1525092610f8ac304922b4c1ae85350a660c44272824b03ca)) (q (ReplayFast.packedGroup 6 0x15447f140c38a32146c0d981b10d12030a168c16d06a60b4416a8277042e1b7a21fc5511c690e5621e843f072a3e1a3a6cee505711c7e0708fae8e33035c7d745d78286175a387c3531e051b3e0de834d1cb51afe3168ac88d6716841f544f1848e0c421acc64506ae29ba1a8c3590266038427881e2862b196c350416b86a206f418a4011802205ac7ff468d8c0e015c70f45ff822e10f22b4c9f513f227d42388a008aab034c387444d81a63672065c0cb00b1012e193804a80a70ffc1dd85ff0c0a47442c68d9700a5012e0988a230096155451284ff21421d1c361873b1c1a120435285690d1a05b4359879b089a27bc0de834d01e20792226ca2309fe428439d8e0d081612042a281b51ede113432c832d143a3ddc07085ef10c11ace26487df234e27ba346c1311446012c51284ff21421cfc38e840b0c761d344f7868d0f3607cc05080b117351a36426884b1d423b044e6468586a2330a2aac1311446012c27f90a10e821d4c240865b108e04c4511804b0ad2288c32d855513de13fc850873f0e3a47146f285ef0c0e273450e8e291d8115564d481af09fe428439d8721090215148e285ef0c0e28747de855505f2385a2b4c3270ad1194e0bc856b01a2270479087448c831b3c38f91c28ad315a40988917144619040fa8e05146919062b48daf0262020c4d4456982620c844f7406b985601ac3598718826304c44c0868d0636150c240854b89fe158c3a087532335130e36791c3016e41620e8c64105a104c6346854b098604c43df81d089870c6c3cd84c30e821d4c241919a8aaf0bbc803454b8262074443788710f020ce40b882ed1c323b5c5858e1b1b7214d42dc8f7f194e296c1178a510b1a450c0a882092411132e0a8807483a304c435f868d06361dbc3cd80a1026212140e8899d140a3a2c261812f0e8e1b0c176817101ea016c0348db713ed0746346831b0ede1e6c24280a10ca604c40e889b509861cf43a382ed02e21b5c3618ea7025e03d402d80691b6e26ba0e8c76f0d0a194c346831b0f3637d419a8659090a155c2a581d10d1628f43a7863b22ca3cdc2b4877b099602dc35a83f3209e184a3b7c85b02611a1673e8321140d11361fa844c8ca706bc0da899c826304c473e89830c76239c41a89808c73028431c41318d0a249c346831b090204c4490854b0ace1cfc38e876f11fe41543294685921a1b4c3a386c302621a140de868d063641b43cd848312f5263e8ad849a92f704c40de906d0f36390c078c0b701e12436346831b02621a147d0879b090a028457e815d13c604e4887849b01622dfa400c119021a2f82342c68502621a3418d8e7d0ede26dc2a587c08edf2cbc19d827505d2386c6dc8eab10d23b1c117821904ae0964231805722851a1648689e3027226d40b28e7d14824154400863b0d0a1dbc760490d826221c4437903090d314dc29c830e90c7148c263c5370cfd04c609884c7121a39f4503863b106b1a3418d8543096920ce05291c08263131c82a868d06360c84850873b1c1a39f40988983127219647b78f991eee0cb44bd85ef02f241cc431480381c23b3a263c4c7140903ce24580f28e5f18ec73a468d8816012c34689e30816012c19489808d1b1cbc205804b0d1a2814438886f0fcf05c42d2472f8d1a102c0258a050fce381439747e78e5e1f9c1b883730d1a102c0258a05067a06f449389810cc20c3c13a815d13c604e416f8c308fcf1a34205804b140a1cbc19e81bd204615443308e4b21ce4064187472f8816012c4c0872f0f030ca44f1472f8816012c34689b114091b861a08a448d1b102c02584c7864226021d6c33f154904c68b2898280970c6c0988187098e39f437083ad11ce012c4c1896306a61f7c3cd8517891a38f2025c6e1075a239c17687e70fc6012a1d6c6e11306140428b879b091a363c39d873f1c1a3c6432c8ca912f60ffc0708da9075a3ab44b645178a02260c32c880312c60cc4397868d0f0238bc35b851704dd1cbe2f785f90e5e25ea401d0730dc3260c49c86e1098a1e6c42d84c78632258a262c68b0e76246c26384c51d791b8649c833511ce1b8434587810e7621a46c786b712f61e6c72f896c8fcb41dc06b81e28fc318746f4479d8a8a40fa3b0c5250a6e10ea3a6c9a91bea289235fc1e902da0bb41a081e303fe038402b804a838301a43a64187864204c618d8131030e255c0e0896302e21f8c3f385a5242d145e23a896d1cbe25ea0e0c131030e0c6c4ab87bf0f3613fc246891b0e7e1d0438e8753038218ec2a891c6838339f44c1418782620c6c0c381c113de145c50387610f36123435f4761946627fc23a86bf8cb61afa28bc9ef0a8a114a0e0c1c11cfa281a0e0c8351066151442d879b091a159c39d87211c1a07044ce8e790ec203844fb851713fd07062a2885b0f3612342b387410ea61d1c361873f1e321c7439d8e0d0e42372c2ea89ff09fe154431d83ff0c26192c30a85ef0c3a17841dd89f70d06031e03486550e99025e05384030382031c04b4187830e04c418d832704e21d043a9884d109605c42d289cd0f3a47342f786071d5228722d2c661068e09d42d2830b045e1e623ceca250c761e720c3c13106362ae40b8833905da07fc0c388030fc209d46538e1b14b60b442d2822d045e190475c47e195720ca44c747bf85da401a0c3c2ed0672) (ReplayFast.packedGroup 6 0x22041c044d197062c4c878438189a215141c082de89a30b7c09c81850a8a1f0445643f780ca29d216fce7d05bd0c7e251887285bf061416f832912050b7e16f8e43063e0ece13887470d861234078431f85be390c09c827110fe1cea16fc3291cfa0614481813910f223d42a2834121521cec39f87411c1a1c743a9863b09fe05e42468ca911fa04fe0708cb8827336bc1fb865b1f3617bc32281790d3e41cc19383b302721b4c18f873b0e7a1cfc3908db10e3a393416f9033027e2fdc26889ef0c3a128c2a783c90ab227a471b85091cba27ac6ee89ec87671a7c83983b28d3f36bc0c29073064e106619089b887670c9c1d943f7a0e606146d783f7064e10621fbc97507ed106635c89d087ef41cc1938185065223da1d9c31f12090ec62438e9084f315147ec838b08f61a7c1d883b3026a106430f862307ed061657e8327030a15140bc8f7f0e1e14ec13c832110521f043aa871713e604ec4f483a915ca27ba13cc185064e0c8448241d184f2074225fcdcf097d13ee24190c6830b39f40c243818da61cfc7268a1681371b4c39e8db10dae1cec2a28553094204ec26784fb00de3e7c0bf851d1d4e188c04d8381203d06160c28a391241030e2a280c294731b4c39f8e4d1453151450b4185830a2482500c087145124e62018a0089ef13dc6ff41778ede05da465cc2918950e8631783a090c304c449c45059ce62b6a10bc4351471014e247805282ab055410b439594f60e52168c2eb05a101ae282806a802b005455a401189520042329c3530ca5161e2af88608507161c141429b850e0a6a0c2c97520e6232a0bfc6d30e7e393478c871d0e7a36c439d85010aa6121c738817f0309035e070805701ad33a682f841f1bf921fe05b80e1121a21fa490c92119dd32e60f2864b19d21852490cafd124241cc57e879d0e821d4c2468545064232e4309919b0bf2242481b890a99df41cc57e832110f5232e369873f0a8a0b9c3aa87171c9204bc67788ca99e30dbc6424cef8daa04c2674c61d0bc23962671c48d090e22c2670c545013e123473f45cd8a1a1732664c7410ea63c7a1d0c3a1159d330e27a85451985330623a84f5075e3302661d0011c2e134c660c3cd095e37a21e4ccc1090e27a20c2c4a1027613ec39883c90309330623a848113da39b44f549ad927a0c9c4d64cb990f6241c3ad90cb06551d6e43d875b120d32ce23b8a14935726ac193893a994b238c4708e5f11c92c6e26488c68ca30b9c32846999866353c2578d5e82d7080c100816b104d198e331869900ad26a61c48dab13d5020e0e4808290ab37a4458418381a6113427781e280cf122c033871d1e3239340c1445590aa06047338de88307060c22a46998c0e1a622e6c2eb02e2054403c81a6804b00942e64415960e2c6c20a8a6c8cc70d54331464187ea17e4320484388f237b23ecc843064e1f6249cc9a9064e24e2650c8af064e22224d1c9a3064e24ca64ac8bd064e2232478c04511e12cd60c08b3499231e6c31388a487e341dc1f84c8fa39a390c2f78f4e96f311e474e40ed81da2de2591c04b117108f659e8b33047a2c8a644c481117d28b62188a448fd311b42418a1e837306e43f44a299546070a427ca29145906e6193884e82e705cc0dc476f870a0e1c3b74c8386060992263c551098e199263fc4e5034d318e87b8d970161312e002800f01553106044902a827b149c09e4c318a4a3e72615c5370eb12fd60b681e4973307d40f04a31893a28c424f4b918b6a219a312c587070e1a343124b7b89ba3e42564c4af02611aa62ce86a8954b3d2c0f24a6f807201042204625870a189252dc2011b7633b22e6c18102890f6e2e685970b5e09ac1ed8e7d08ba1822522c1110161232624688c894830b1474a4a3b8b46453a464c481090e232251cc5a11f4928d650c8a23071628420c4c18912cd28b663f8a2d08fa28da479c8f322ca2422515cb7b172212bc5cc42cb8596107a4cac0451329287689c89a4940f36943418ced16bd28160ac8729231528062008dcd1df621a24ffcb0d041600f40d049fd86823ee24fcc6730ed127de28586f31a862e2a314c6470c5127d624883ff240a1aba4f2c9631bf9278e09490ac93bb27241c589c693af0c9c04f80a5117d26de6fe905f23f63752368c6d1194926d6317903c936318ec895484b87fe1244067884a935f047c0f9499d9d4a14f22efc6bf0c8615446cb8da52376177c8a14983821a04240d1497b829609dc786451b813e146a4b1c0b10a9a32422cdc59b0b81248e32d91e492430c84487490d8bf227f247fcfcb07d103160f380c48cd7411c10545df8cd6177a2f9c551124505ae333816a89970bbc26540f781ee17ca2b5c3530ad513ee2a484fa917304c44b1439f8a160e7a0c1c50303051646792859088ab122c22a487184023d7a437ceb717e921860de86671c8602448e6484b9252047a423c64502651f960a6812c842f054c0b883530fca05b40a9814d032a1b7c10b91a2878f156c32383c688cf0fd42334835870a0e1c312469b8cb6153c46a903d1c71198e331869a835736ec0d5858c88cf119c7b2439f82a60e7a3efc68d239503760de834d01b91ede31f868c81bb3cfc06e47819b763cea3bdc04107d51dbe22e80568e9f015c841474d8e9a0aea344c8ab063e22e228dc0a5119d06ce6cb87b68363))))) (q (q (q (ReplayFast.packedGroup 6 0x682060c2ef018209d419c8b0b1b7238646d98e1b02e22a343a6825704b216e441a87e7045e43fc8a18da481b702b406cc1ef1e89033e05f833905d236e40ff8e1b04b2155c7638219045e095c41a9142818b09a480840c1840607f43a640bf9cfa04c419080bf02c2228c19f90291dc623d205fc321026202fc45d80c12052113c48740c18262364439f89fb0182037448740c1899e05fc3248e48817f04c419080c50c7613d46c8873f0e3a02fc060864b0262364439d81af1b9613d417780cf067e05c40e886290f1e1e4c39e8db10a8a187406c863d096602641c490bf1b2e30c439540d98c3a17346c8873b0f1a1e443c787930e821d4c0978141026a05bc15e800304ee22d400f83b7080e3dac06d845d0bde119430940cf80f607b46da81631f5a4432060c2ef0262364431d84f50e7e3c6439e8db10a8a03743c9878f11622154671833f02e218a40e880c10c7a12cc7ec8099071222cc2a881b28183187445882ef025e12bc16083d30d92016c0d085c71a9a0dcc6bf40bf82620c840628545019e02fc3e0887a817f15143e0863b1b221d043a9873f0e3a1cf46d8873b1c1a13d4056854501b2192c05f863d0966030448583b70926035472f846111e617bc22c40c18bf208fc30640bf9b221cf46d8871b0e7602b40a0813501b21eb43d78e0d095e000c4858f391cbe148c1f98537082e23ca001c6230c3e18ec70684f50942154c2fc874b1f3202fc38281cb0182195c0018731076a173a06cc4750902242c72f8908819f04c4190863b019e21ec0bf88b0819f04c419080c50c76364439d82690e7a36c4706872109ea151417480cf02fe22a424383d90f5e1eb43d8890b01aa036431e84b301320e2421f8eba81b318740ad8d910e7e3c6439e871b0e76383427a80ad025e050425782bd079a0f4c13b805b1096036447940cf8a8a1f0448340c5864204c405685451342226c31d80c5130e189c7a988a911de113c4cb40c5815a18ec3fd87f9026213d42a2813905de07b426580cf1cee3cbc0a5801f018a032439d899b1c1a17e47d4868e819f132c0f682ef0c761fec3fc89970ac2121c39d873d0e7e1c847068db11e320f64368899b1332154424883ff019e0fe4494814b0342171c0848d52827318ec0568545096a23ba078c55100a503760f682ef075903660e2827881a719bc7a140c58ac6158423a89970192266a056c13901a6057c06280ad116e0ecc34240d7891a3e8a069c0c5027205b4056866702be22dc0de8321064e05ac2af879704e21cec39081ad0946142c06980d915ca2b7406b88c11ffa397206bc667037a157c56e83f3191d034e09c81ad0946031405688b702be0c9c138873b0e421a1405b8667037a157c45e80d311820c7c2a7858681a7128c889846707e647d445f40ad818a04e4056813901ae142c190815f064e031406988af0f3a1cfc39e871b02d627b422589e901ba38dc4d4905c81bb196c41489b481af031409c80ad0642057c19380c501a622bc3ce873d1b6227bc76a89b9105205ac09c80d70642057c19389ed018a034c457879d0e7e3c6476989e881a73c1409c40c5818a04e40af832701a62894739832913a1034e0af8327018a034c19089f30f3a1cf46d88ed515fa2742069c15f018a0c9c19089f3163604e2062c139037603c42a78765018a1e9433080d301ca05b40af83270e3e03740a68dd11b360fc416840d381e204e40dd80c502be0c9c2a787650f4a1f94069871881e306b409c80c501e2061c7d780b70c7103c60d68d91018a1d1c3618139091a03c20ddc0c502721c7c0dd42d18272142c062866101ca1a1c0af855f12c6027c3528be0837706ec0af80e5064e10642a285670e8e1b0c062813901e303c47d741bb818a04e438f80c50cc206f40af81390abe151419381ad15ba13241f988bd1182441c39d872114363eba069c4c90f29031609c815f06420c9c16889ef1ce626e42a280c521521cfc38e873d09fe123419680d313d602840dd861d1fc10cb624690a90e821d4c343882d0c25034e81b80d285a30c840af83270a8a42a439e8db11daa26e40698139104e20a406b41bb8a1612f482e812f07123e2a069c0c50642057c19389e90a8a42a43a08753091218ec34386a51bd218747e8867c818b0c840af83270c7613fc4138687105204e40b68545115e06b40f380c5065a06ec06989ed19f60f2482b41bb905205b40f3882703761d9c16c863b076227a20d6c2d1035a0d4c0af83270f3622946488df886a7132409c42d195fa06b6190815f0272398c65040d78b9a25ec0b6835305a2035c36f84ed00e606b220cc7b51229036624683f11ba20e7c0a680d881bf09e427b40d98f2a11d41f880d91182037c6d440d988ca123423a83f1153e230400f80d91b510fc62468c8883071a5c0c143a580d23fe21c0c2031ded0d1600f8b5d01950cae664856081a7034c71f42df8a8a1224266832a83230d141f841858b8e14341d2415f827207a40b6834103c6384c83b82ed03fe057c73580d682bf04e40c2834105da07a483b81ff0322057c0068324832307a40b6834103c62ae4176907703223fec0d2850d230e0a142b985bf049632120c2c13902da07a4176834103c641dc0ff80d703d205b41a081e30dc205441768fdd202d04e6194818505be0c9c09c81f51c0a106216fce7d05be) (q (ReplayFast.packedGroup 6 0x331a0d4c2c102520aea0c3c18709de0efc3a241878e4e118c29c8aa481b7151427f80da81e303c444b417f843e2d120b7cb5306e62d8a0b5c93f22ca24b20b4ccfd1ae608945bb4163853624fa0adc4db09de06a2032c50100ca3cc46c7414191b2050446d414f85b2253449e88eb101e04c42a7855912e214240a7876d23ae1874848905d0de641041b88d00829f13fc71786ff21420d0c8528978828313fc77a413588ea3292096c63b01eb13fc761891a81e321dc3bb888481df2374444895b0e5e24ba06fc8dd1112256c31d85071cea3b6c497880312a9036e246815a81af2d3c3e240cf96b6341c67240318062281203bc07700e21dc400f827f05ad030e23a848d11210306060837106da3572060ccf1197500fe848875d007d02ee8b38c1a81733edc464849f1b0502867928667014209ec2c840a180ae035406d409b8b8e352203cc7c11389019e033873e80df37444e0814f11a624a4201864e804f121c2ac84ff08a9000e05082f30172000c09884f50a8a159439e86d7013606bc0378db11daa1cec73e8027064e01e440f88230282276c06089e080f3000c09884f50a8a159439d8dcb0e42026c2ea863b01420cec33080b9017e1cf46d88ed50e7e1c7401380cf05da05c406b809f0c7a04bc061812d00f202ea06bc0570182205a05dc00301ca02e4058848d093e027c05d40cf91fa030447d40a18172000c09884f50a8a159439e86d7013606bc03780bf1b623b5439f8f190e3639f401384a1019e37d4481881f1046276c17680a1044e40ec06f89e1025e058c4ea40cf800604c427a85450aca1cf436b806f1b623b543a386c30e7e3c6438d880d101223d44de82ed02e2028481d80df025e26ec0b58db68173000c09884f50a8a159439e809b035e02fc6d88ed51cfa009c05c890305da027c06b863c817b123c54f80ce817302f42a2813109ea000c330863b0aa2123405c856481af208441284f50aca1d1c361873f1e321c7439d8dcb01ae2784067816f13a9035e09781712006134c66089d51b6e016c42140cf82e203c205ec003091a04c427a85450aca026c05f873d1b623b543a087530e8e1b0c013809f0642338431e88f501ea02f409782ed00b6035c4df409b826213d42a280030aca1cf46d88ed51cfa009c0568993013602b44c58545018219044c6409b8aa2026c3308027026213d42a280030aca1cf46d88ed5015a39f44c9863b091a02e63a087530e7e1c7405c409b804e04c427a85450006159439e8db11daa02b473e89930c7612343a386c30e7e3c6439d8e0d0942154c4c381b50cb232a428e8f77131a0fcc2e585ef013623b40b882ed026a0edc1dd8463131602dc050903b019e03ba09ac1c1131103062a285650e821d4c39e871b01ca130c6704027804e1514056813109ea000c07285650e7a36c406040d787fe188205dcbc506e62f8205cc64b1dce1852013c003026213d401380b9013e18f205cce7d064205fc41c883b000612340988135025e13d42a285650e7a1b5c01381af00de1d1c361873f1e321cec6e5816905de0c9c0b8809f01ae03d405d80b900b61ab46db86f913f60cdc661417f82d205c4177833f0c52000c09884f50a8a15943a087530e7e1c7431d812f05de13d43a8864b0bc21874257867d0582373c4338cab06e635320b7c4f5091205ba0b1c3b7035e12342a285650e821d4c3a386c30e7a154c27d863900b6325c6db83f302c61ad417c864c82df0e94609416b80b613ea078c50d01e1009e73e8003026213d42a285650e7a1b5c24687470d8636c4056816b09660dfc19087f71342027c06b80f5038e011c013416b826204bc00184f50a8a15943a386c302d20bbc2468321013e03d402d80ad02e236dc16f899682d3000c0b480ad01ca07bc19f8e1482d3000c09884f50a8a159439f8e4d14520ba409884f500061a8c2a285650e761c846e581690642243c2ea890b067e000c246813109ea15142b283210e821d4c3a386c30e76383405680e503de0dd43ad919b04a623ca0b4c0ad064223ba0adc82b0ac9050623b814080f336dc0b780790b2104e624681388283372c554805f20060fec19b816902ce419209cc069065644241e840cf825e3eaa05fc73f1c9a1cf436b873b1b9606bc09d81651eae3d047cf40038262058409880bf019e000c09c814102e20bb419c8d910e7e1c7439e871b0f161e2433084f50c52056c399863d0c3a17140a580a5114d056e19c817105da18a473e88ad09ea056c31d864a82b71e2c3c486610c3a12bc2e2814b114e120405285e70835052e2a88f82818704bc09881a50a1a030a0a0c003019e04c48148878827302b40b088988187171c32581c50c3a12bc5ca8cab1fbe10d437a40038262058405f87bf017e04c409c80cf000604e457881308007000c39984f50c7a15146c8873d1b6212cc73e87410ea6240c3d3861f0052164c2a280c3014a08fc2fa85f1158e15b2001ce7d1b221cfc38e84f50bae18ec3258545027639f42eb863b06be364439d87a70f5204d40a087410ea6000c47e81c504d20ce41ba814b1cbe267c47d414b91f2171c2438d53021e2f1a09cc0bf0f7e04c406781611cfa02b42a289930f8223b2061c23f0c1d009e01380c281b715d431240c19e8a03040f740cf817e033c2a2813109ea364439e8db10182036a06ec1511d96) (ReplayFast.packedGroup 6 0x151403cc32100f223d205dc831067e000c739803f065202ec1bc850b0a9e27dc06783211146123404f82df01b605a46c18be9137617bc0c986ed0776366a05dc33f0006153c0b880b91ce627dc01f80bb06e60ca420383f10b0218ac190839911460b7c4dd40cf969e166c32385b5230103068988f428177000c739854f13ee00fc74b837506a604bc120829b0642261c451848d1fa63a2a03ac2c11b9e350201fce7d06723c9401f80bb00ea0ba42ab8b0b1c3636e46d98f7f07b2096412b8ec7106a382203ac0bb007e3fc4730826900ea0dc46424075807e02ec85782690972082c10683a10262000c01c8075168e0b9c1f788da817702ec174827505720aec097861d0c661ccc09840bb818202ec16c803f0672033c7cb836d21e2043c08380f90ede0364001813110be2532067c0c101760bb401f83391f2e0db4878810f020e03e43b780d902ba309416280ce81b30ce4330854f0cd229e433f859f04e6033a060c0bb018204c42a082ed02ba000c1b78371052219cc19b8a9920c20b1c1648207065a2a2c1eb8b68818302ec1b782ed0672030406c432d840e314a148c36f06e20316624823b190d03062a78661018a19cc06085d30e4503161b78371153237f406085091822421c5028dd08183171c06040bb807e031405d8291000604c40ae8541065a0cde1e888da865b364439f871d0d4e0c12148c0bb007e0eb413486690a9e128c19c8f250cc20364116822f0522281c39185c7066e13648c390eb060e374c3b442918a9e19cc3178dfd021e03e43b7858d0c52137c843877081b3153c185905f16be09fc3398b6b1ddd02ee19c910d007d01ce11f8d60807f39f419c803f05d2408c70d8db904ae096441a80d90672198413d8f7f05d209d45468f251c3236e470d8b0b1ce605c409885b909ea15046c8873d1b621d343b5822f14a208242c6403f807e0cb403981ef1c8602dc14886610672424c188824504ae02ec7f88b0d1cc20dc422b4291910e0fdc46d40bb8cc20ce4196807321260c440f78e4304ae02ec1b890f118963cac06740bb840e0b7466b4073807e0cb4702835f079201cc7f890c309720dbc60c4073879200fc1968e0506be01cc1b78c5b017608e44288f89173501ce01f832d1c0a0d7c330833906f229cc150829110a200c433982191f1208f40398207044631121e4c03f065a38141af90b70de6430c105820d215e12e401c83a1026228ac1cdc23f190d0d7e4a68887125a1cbc46d432d86723c94330803f05da05c4806839b079214147f8820b041a42bc0988373007215bc196835f07de2d1a0ddc63b03750f261cd833905da05c48068f250cc200fc1e483730c520f341af817105da0ce43148e5307f3081c67e43cd912e221c1bfc20706fd0f261cd833905da05c48068f250cc200fc2038131065a0f24314835e879304c46c8873d1b6212c4097830505ba035c6a2432d912e0cb4443439b82e20bb419c862913fe40347928661007e0e6c148835f929a1f2c24684ff0c76446c39f87410e3a1d4c325835f0c3a052a148c33906f23c943308a7305220a84097861d0ce619d43998c7502620c1c317891f1cd10e6e44382dd23e505be0b7837106da2d6a1bfc2dd0c7637ac5538adb026109ce79282c50432381c1854073989a29cc1508031166e088464d8c5f0b6a2c9a01fc0ad00e607bc00184a3067219842a78273188e00fc1b78ab314f2316c11c8233173631e405889631ba6090426e84df060e0b5a01fc003015a07bc1bd803f0a1202b40f783c8807f153c3308ad1007e2a6433989e484e701cc05681ef06720dd400186690a9e09cc26e84df230e110c31490fd04fe092c126883506fe1bcc1e6437f8a12171c63a8fd318c62e52139c0ad03de0ce41ba8379000619a42a786611e4a15145688703007e18bc3398c75164208b412382410f560c1c117896304fe39a413986470c521dd427785bd0b8e0e6c1f484650ace1d043a98615047608fc5c340b98a160dfa039c3f90006153c330833905da05c480681ff0fca142c203837314f219fc31483290172069c25d8775070616446cb80731e2502e6593850b02a6064c25b80b91b2e006485880ab17d1101e2a7850505da07fc285817106ee101c0d3815307e219cc5c583830c52153c6318d97136d101e2a785050a16064c3ba84bd0ce60fc21fcc0030a9e14143308171000639ac28582ed1fd60ce474b87e50c52166c09780ad06520fe479785910f161fd4858848d1d150fe67938a7687e70f6425f918687e337f41ef8b5e879b430c1e643d99b9e18da1e9c33f1cc90f463e0894c879b3efc23443c98b8e32121dacfd321810ece123824510690ec667e823917d10e9628084fd11c10e2679382d286ff054c8e7435f933e25121a9c17115ae0b321a1c67305750cde2a786610cfe0dac01f432d8c7636fa195c54d17150c7e46e88d90e6a23aa17cc0d50e9d0b462498a9c853330d414b82990512307a15ec7f3000621d20e8c1d10006221a0b5c88f015a233a09fc48d12361cec39f87411c1a1c743a98ca9027e239207ac63b09fe246c39d8e0d01ea05aa13cc88511121cd444b41438a923b540a1872c84ef363c113c73f0e3a072a0d9c1b311ad07b6495815f11d503d616e80f483a31a2444a41cb8a0e19420ddc2dd217106ce450815f112d06b66858b4b044a))) (q (q (ReplayFast.packedGroup 6 0x15f41e384e70b6e0f042198b311e86031c08980ff01823a5a063cfcb1dbe0404060c26705862a245d08d3905f615a203cc68120d601e461540b9821a042477040979ce6153c4fb81710c8e15ec28584a30172025c340852d0cc216e406040978a9e02e40a68e7313ee05c42bf857d0c8e15ec03088930432420c0608661068e025c2c88e8f0dd103062e38171232a0b4c7ea8d1319fa08845bb40bb86520c74191894e817315f42bd856f02e202e433780ba817315f42bd856f02e2153c05c866d01770ea435240b99ed21a0a04dc0a708061d6203cc11702323b7a03ac1710a16128c2828075043201e4829844880f30864562407584321414285854f00ea01e457f8aed03320f8425d40798b8e2bb203ac50500ea37f4251850b02e2414c03c809b0cda357204dc07500c2128c28581710c8e13cc1e085050afe15f42bc854f0116007c3f2823116bd01d603084a30a1605c479990530c8e13cc1e080790afe15f42a7867100ea085c0458ea3097501d603084a30a1605c479990530c8e13cc1e080790ce214142a78075182e43d203ac5050afe15f4285854f094601d425d843316623d0c82f40798a0a12f403ac19921e901be6a98d590c16356a032c119093d01860a9854f02e202e425e82ed001a002c030866d136a1a92030c00b001a0e7c0a983a1097a01d42a78765094605c428580b900ca46ac176909b210e002473980610b1e01ba03ac65b136901be612806f00e9018673981530a9e05c405c82ed16aa198434083a10eca128c28580652356426c8438e6b073e002c8788fb300de01d461282c3058a01840de830703e604041334075929625344a289411286150c23d8f7c80df0c9c19489c9014a2fa2032c54f02e202e41768153097a153c3b2839f0ab601a4339806480d314b42ae854f1411019624b884f161d01862a78765073e001c002850b09760e0c46a86690cc205c42518add00c216340d5840505923ffa030c579078e102202fc05f047608e45cb405f970e08fc62a405d846a309c2578d16807f017401f805305d20bb473e807905b241cc02f894d025a221a02fc03f00a60ba41768e7d00f2017483982d9063a256c46e80df06da017a02ec03f00a60ba41768e7d00f2017446e831d11b5017601f805305d20bb473e807900ba03bc18e835e80bb00fc02982e905da39f403c826900c2053c02f805d127d017e10381bb149214fc0988c4700be3122030c92f063a24b202fc36d06e2134202ec7770e6a1a2c2a1873b22361adc09a405380ba39f402981c900be07ac0f481b303da363c39f871d1c9a382c26981ca80bf01740bc834103c602dc02e815f1cfa014c3f9834103fe072483981b307ee0c9447540538c7613fc02e834103fe05e40af803f20e6017c03080530186089c1374053a0e613fc0bc834102be03840f2852700ca36448508d8f0d6e04c40b58787111a142402940658c76089a030c63b09fe057c46e813f10ed017e1a081ff1cf2038402b832480bb00fc05d805d1062017c73e833f04d2018446e831f0cb214fc2a1854100ca04c2030c05d04d20cfc02f803f0c760b9c3e08a530a7e144c030813080cb07fc03088dd11b21e8c0a088e3066a01bc04d40618c760b9c0e58d450ec61db42e38e0d1c5e2b942848f7722361704067860b0af218cc1cc8d4680bf02ec73e805d106223ac030813100be0eb2030c8eb05ce3644407873f129a09a438e90451a2204bc257861d00e9017e173854f0ab225c4284805f1c6e38e44bc812f1b3e452202fc633218625341038aa680bb02ec73e803f018201940b884ff018e036449e81b7067e18a448d87410ea61d4436685e112f2154402e81311ce6141428580b90b3625341f8829b06e60fe202ec4ff12361d043a986cd12f21d442f185e5091a184c3a386c30e7e1c7439d8dcb0fda1fc42a0806912fe210c2fb805f2006018402e83fb09a6059c358861f0c9501a648d87470d861cfc78c87ef017a0ffc4b8806901e602dc09c40d9818e13fc32c80f51ce604c42a08d910e6a1cec39f87470e8212347068f190d861d4c309919b195217bc49a893707760ffc0e08932818f13fc13c8897110a15040988ef51ce6221a032c0c1017639f407880c7127a23ac0b282e700c9031e05d863b098a09dc46c40c1817639f401f80ef017600fc73e895b018224fc1bf8162818300fc73e895b0c7613fc0b88889125e1f343e78f7f1ce604c46c8873b0e7e1d1c3a08dcb0e42383438e8f190d861d4c19f8629091a1754366864b12aa254c30e80bd02960ffc0638950817703641e9833f01b202ec001854f1cfa00fc06d837302d201e431983f3035206d40e380c11bf901e62a2832900f103062a784a30cde2d9406041b58a9e128c82f8b5f0d82029c339866f0852267477741698a9e09c439e87410dae1d4c0b48c47036a2b840e389f916bd071e6e6808916ca070c676851f15b906d66fe905f0ce60e9c20f41698a9e128c1f98a2f010a04bc0b4809901a737f4069905e82d3151489081c7036a267c4cc40db875a036619f803f1cfa000c05d80d90a9e0fcc31981ef06ea3dfc636832103de036c26e84df088643f4314824d049631d47e9883502d1036e2a7870320ba036c53b8241043231d47e9816998c6430206dc5c70b360f8471b85b5016242fc6ed823d04462e2206cc1ef0536) (ReplayFast.packedGroup 6 0x61e0068186829700340a54191801a064214ec00d068901de0068076853700346314297801a296a14ac00d13e90a360068aa4851700342ef4289801a1e02141c00d0ca509e60068ea084ef00344944273801a1692130c00d14a1093600687c2836300340d8424b801a450a11ec00d1e95089e0068870843300342c841ff801a3b720fcc00d075107b60068798839f00348dd4157801a055a0e5c00d0ee107260068f94838f003459841c1801a17ea0dbc00d1e3906ce0068e8e835f003474241ad801a365a0d5c00d0b19007e006801e833308ec0cc8b61043e2d220ccc225044234220cac19519f208cc69b4195847608dc668417f847e2f6a0bec84f1511036e06d823b047e2e920b5c441022210e20b4c1090bfd059e618867a82c73a546d2416199be08ec6ac415f9ab208dc68d41599ab208fc5e34155846e34620a9c4ef09be3be20a7c205048e37f20a6c9a5064e24d20a1c6eb142211c450f4141909230fc462413f89c613a46e9413997da2f642578b84826b34f461784af1a5d03d60d682db044605fa06fc0df175608fc67f40df8476037a078cc5b046631e206fc23917d5036e67a823917b9036611f8b92818f127c5c94095812a031c6b282951ae9031e04a829d051635a205fc257023502566218c37051a30f203cd02500f211d423c88ce80f34094466848d146d01d60a38cb080af015c04a8079064e01d43e6407980ae0c5c03c40bd837a2ed204ac7d106522042033c20103fa417a02bc09500ae08040fe820300ce0da41b09193052e0a246754067840207f45af8b8303fa080c1b28066812b0804101830b00ae025419487cc812b0c7402b40678ce61f6a02bcb2f10160c843e4401d8a4a41fa00cd0af041600e4403401384723342006c00d01ea003401f8013001a0c8441b81f91ce62c2c381400d801a006419387fd015a143a00cc0190fa6004c2a7801c8033004c2a7800d0f8e20643e787d31ce62162006c00d00ae019c00c808280cf0c9c00980d914ce004c2a7886d01b62104033850e80af0034009854f0fa6006400ec86d01b61f5c507850e8033299c009400d812a00346e087d2801b025431d81c90026003400e8327035e006406c81f30a1e1a946fa882900ae2b640ac80db20ce204a02bc54509fe0c9c009854f00ae0e0c2c5850b171612ec30e812f207637a442280bd1081006619380950c760724009854f07060064022884103e2143c5c585450fc1025642983270fe5006600982d100ad004e0098327012a03c400685750032143c3fe8853109a15141388df509fe058439e80bf1052204c6d8827505d6378c3a6401980260254078800d003a162c09882bd0006006406f80570b0615f42ba8491092621942f690d50b7e179c0528be2803320140d78057070e0e143cf809f0286207400c846305d20cfc75980c680330ba440280b7223a0cfc810883680270254078800d003a006400987f320161f1c3f58d910e8e00fc38383330fa504b6030811d96be03ce1b98c74812b00341c384a50032025407980ab01ea02b43cf811d155e031a08ec0ad018e21942c185750cc20cf40de83110bda0ecc8c740f5807e1faa079c057001a160c00e8385003215d4009844d02fa43542f68269163e201a04ac50f01e2003400e8019002602b43f9900b0a8202b427f87d31b221c0439f87cf0e3a025457e87ca81e3196c8f28056817f0c9c28780ad0ffa13e406d8083017e0362077c33d055d037e17c876e81b71ee419387a281b31e1c1938796819f08ec67240c7864220da060cd21046e358204bc3471c35019e0338a7e812b18ec7464091868e18a4734408d8bce0152030c06119fe08dc66a4061846608ec69d401194ce05c432d809706aa004202aca19064e25da028c32712e50046008817115ca299c32d80510cd20ea2028c65b0d2219142ae801123a605c48b78ae50a16299c0348e7d00c2153c25188570d3626d43468155171638dc30d828300a20f5488f808d15ba024404a8054811b0184322855d0022474c32d8a6700d205c48b789b515ca1a443468283223e128c28588570a9e2e2c1ea80510c361a6c0aa8e7d011a024c02ac055039e26bc7f54055858a0654130811d04d5004649180691ce6128c28588570c8a15740b880110786144402a80c11c860d5c1ac81e3105e06542c784bc8183128c285885700d20f0c322855d001e05c400880c114ce153c32d869b136a47145c580c703862b7434a8427084210cc36e40c78cb6153c33483a923f61a0a060c65b0a16371c33140978b1215dc1d4407990220c9c3e44075868e3c92034c06100ea01e403480970fca15fc2be8219068e03042d7826b1382420c8fe801e81830ee41a382190946142c0b88f330a5e14b432384f10b79025e034817105da0ce4314406980ea05c4739806905da025c0a6833f1ff5025e17681711d2e0d9c314406980d201e403a857f11263b1413540698946142c0b8807900d23cca03cc09700f209ac03a40b98c1633e4687822116e5025e03c80750c8e15ec03081710a1639cc17680b906ce025c72383891d6902e617681710c51025e1b388c31d6901e603a82690afe15f4285809700f21a6c35240798a16191c0b884a30b8e01e458c84f280f301842a7850b012e12ec0b8864700ea16ec73980b900f20864251842b097a19c42e389f70afe)) (q (ReplayFast.packedGroup 6 0x33721afcb8d047231221acc4d718fd02462d7809086a713fc55d90a0817702ec16c8321063225021a4c8c5015a222a1a2cb930472314219fc19303e90ce618d879b090611b451e433781d22c92164c0eb059103b60768bfe866710bc3bc42d78c8a0b5a196c481090a231216fc1af23950146240847500a20b7a192c325143e11e44624325891a11d4460431f82860c9c16842df890211d450a42d9927e0c9c4dc42c997fe039c5e242c58bb208c20b3c9f1064e2562065c23d0196007a06ccd95059102f616c855102ce0b6406c831f0b4617842a882df017a0c94193831912b60cb433f82c512a22b1c2a089571f7e378a162c495058a378a196c3270c3a0adc31989570c7615046f489511d5e405446e431f8aa207f4340867d152a030418f8df1014e02a411e4325817a03642a882d9064a0b7c6ca43259f2602f683980bd12ca3ba405e907305b2154406c82c905bf19840de8bb5055a19fa0c4c1bd06920c4205ec0bd0aa20b640b340bda0e602b44b380d90aa20b640c486550cb219fc4a782ad0179062683980ad0aa2373c0c482db887e1bc4355418992ce06244b08f7708ea3b443bf40d981a2154416c82db05be198432f8a5901b2001c81a831f8a6e1544338863308823fdc36442df85b2154406882db0d02439c33f82ad05be0bd620f80071bc50b7e0de834d20e10b6e60180071c86036216cd0730d490b46168897d08e225ba168c48708ea25aa137c61521f609ba167c3a504dd0b263658964839315e420081c8803b15446e78de3003a451a163cde10d050b0e0fe801f04ee0b0a162c5370a4a00e4161c04108750abe7a1826684330ce470d420b86ce2e0a0fdc5350a5e14ec04390bb031606820ecce4b05520dda0e6c34704320d1c8bf41458a1a01ec7704135849208cc55b4095940e02245af40778212062a02ec6371415014e57a8dd2804b008411c80991bfa014c5ba905f0ba6165c033824d067e01743af86f70b8e376c6628265077608b40128077092a2d040918223154d01760108dfd16ea417c2e9833f0dee3682029c02121d1009611c8021225a312455b8aa704462d041f2911503b2414a010c05d00a62b9c2d390c30c6637148a78ddf050e00843398095168e04d411f8c871a7e2d64619836b038a352c0fd8024826b017402980210ce6169c6ef8095229e2d1c592822302b22e445d6409580a6008433985a71bbe430c3198dc500ba0dcc1b482cf0e91008609a809500a6169c6f1802121860a1c6ef914f0c663714573805d039a082c11a8c79185e1f746938367038a34b40a281fb85ea07ec362420b977e2f4c11b8beb17d2088c37b8bb0839b2d4411a8b2a826b014c8618711012a014c2d382471bc6001c20f8dcd0462091467682691bb21a042a8915b131e01e46c140d9883e2c2204ac09500a6169c6f180071bbe036420f8acc81b3025402e837700a6169c6f180071bbe453c403823104aa376422b409580ba4042029c0d900ba02542d18de3000e373c01e86f1159e04c41578053083d036606c805d012a168c09a81fd036e373c3788de3007a001c20f8acf02620b241b383731126131c08c862902e205e40f74135812a168c06c8dcf0de2378c01e8007083e2b3c09882c906e619fc2a881350de2407209ac373159e04c411a813481b302542d1805d00a7014c13a820e812b07f433e8e59012a377c2d6856f0ae215cc06c837306d20734330814b163a0c420e6ca59028e32da06cc0951bbe15c42b7857301b229640bfc5ad02bd036633e81fd0cc236940a58b1d1cde0dac84740959cb219f40298dcf01b202541b5817f0cc239448a082c282ff03646e7817f007a07320bfc0d91b9e05fc0e6cacf058505fe06c88071bc615c4118867d012a0dac029805d02fe216c86c854f07e505fe06c88071bc615c4118800f012a0ff46f180d900ba201c6e68dcf0be605fc2ce825908ad05fe4038de30ae208c4047859d1b9a456c4c7807902fe360204ac0d91b9e025401e8de30b3a321206cc67d1cb2014c6e7837306d2025401e82ab1bc641c43a48dcf048e09146e682690be6456c4c7807901b232c204acacf026228ac11f8cbd1fae3052029cff1215e42f402981cd0e920dcc4034053841612e410683a10ae615bc8578ff1217a01746e781fd0cc2052c0988053057a0dcc13480951456146c4a541638cc2227c838405d9b9e1454540805d215e42f4163405d95020a94162805d1bc619ac2d1836502c5017628a8dcf15020b141528039058e017419d8e951c960dbc1b890ff0816322c64087251819017616282a51502017461142c58a2a373c5408acf058a001c01c82c7083e04c4157836d059328ac11a8c6f181612bc63b42af855e347a02ec5151b9e2a04567836f06e2347c098805d14550b1e567867d06de0b0a162c5151b9e2a045678de30cd615c42d1836f06e239bc52c82c382620af634c823f0f750abe02e87ba81df1984077409583fa0a1c8578e61041a082c25c90c30ade15cc00483a1026202541428661007e052c19489770c4e179c6c44095850e082c003820d0ae2430c25c90bd215e3fc404a81cd1df6058a04ac80706de025411b8ac282cf373c85790bd02cd08965af8dfd01122b4c059803b018a043c1128cdb1b7a00fc4ec4225818a08ec5ac82251a8e0dc46b040918bb206aa006c00d0121) (ReplayFast.packedGroup 6 0x7de001835e8323000c01090e482df092411a8a56828f1bc40588147020e005c0178ad302de0644079416f828e02c456981090de22e0a0a3c6f1016209a40fb814706ee0df4131820a828f07dc05889fd112603cc72083ad006e1d7c24c8147148e05ba0fbc3f3016207dc0878ddb190907de449875f07e61bc4058826703ee0a0c1bd83cd170603e422f825921e90a0e1b88f5883ef07dc133c3f30de20d8c1318bb283ef0fcc37880b103ee0dc40908f5d00760fac4278c0904ae43d20fbce7d11261bc4058837b01f22e0c2e98b650bda1824330859f04ca290433f41a5849208cc55f411d9402374a079c11d0ce6000c09a905f0d8204740d280f303ee0f94001905f016210c421a802f006e3f2c1338a710b8d099e00190ec83ef000c079811d20be19dc0d281350d82099c0fb866f2175099e0d281ee840f19dc1c783f10bd907de16082d881e70dc408e800320be19dc0d281350d8202c4551843501e60bbc33790bb1dde06d682f813123ee07da079c00301e50696001905f023a06940da82c106e219dc7778131075607de5ce8b68836b06940fb83650576000c82f8037026a1b0408e8207036a0c0417f8dd2836b216c001905f006e07dc1b287bd023a1b0409a81b483ef000c82f8037034a04d4360811d03ee0dd4153830b040e029c75283f083ef216c001905f006e0dc43de81350d8204740fb81b5836a081e33b866f081907de08e800320be19dc42d803706e21ef40d281a905760e0407c8107026a1b0413e866f140610d413b814b1c6201642da90ec834b000c16c837115ee051e42d803f230503ce1b882d881870a1c3ed8b6d060902ae1e58bd6809303cc061847912f900a65508a7d095e2ac2001c36f06e600840018c75076a02ac23283d506d229dc2e3875f16ea2ea42d982670dde110c1f4400386e602ac010814707aa0dbc12281a514ee19cc2e3875f1bb616ac20582a10006081c1e28a77189a31141fd8bf118b201241f08b8703ee313c01486e70b260e32103c3d506e60dbc11c820700062e3c10f8b8880070dbc1b983d5015600840a382690d460b2c1ed81a50ce629dc6ed85c71c6e094c1b48283040211940448ba9000623444ef8a3f136612640d4872f006e07fc4924003891a000c07943db88f211d42fc88d68597091c1b9802107aa0dbc64f8c67043e315a0a3c60b028e091c11d8c5684db28ec1f541a5993a319465b83fd043e454462a40f381862252055c0ab01e60dcc1b781a505960f6c2cb85c707ba0fbc2e980211baa10bc21186730cde1c8c09883df02ba436413682bb083e0c1c29e8a8b0472295a1efcb69047228aa1edc1a506e6008420d42cb834a0dcc01083448507091483d82ca834b0dbc1b983d501e61bc45168c6118a2087c64c415b98e208cc62840ab81e60f54134836906e60dbc0ad828307be02ac7fa80b1145a099c20184350ce60cac1f18a93034201fc1ed850d07ce13bc0d243e384da0f9427284e305a9056e20c824501e6091c1b78373082e09a41a2841b02b614341f18fea8837314c11c8b9482b71274518849f1f8e136c277815b225e069220cc37306de03cc1da841794760f640d043fd993a31941118b3c81e700841b9805f01e60f541b9836f011201dc1fe819907f51026628823b1961101e676853c8733139427084a90731016626d84df00b10ff6626823b19390fee622822316650fe61fc82370476333a1fccd33046633d21eac3d504820dcc0108c7487ef2f7411a8d3287e709a405843f18cde374a1eac24106e61bdc1ea43ef86e600841da43e5816202ac21b866f01150f662d183d7807a378a1eac78318e62e5411986f118a50f461e88bbb047e34da1e8c237046a2f8a009c013046a0f421e9cccd04722eda1e8c233174d0f362e888630b3e17b21e4c02109a10f1e5db823317450f0e8718bbe8777074c4a043b382622732009c01317750cbe2e98efa85b339bc635823504662e3434e8c4884170dac105401980322d7a141c02f006e0682039c0731799074e193894b064e0eec44383b3050624b416c865b0c8a47148c485ef03a6251a16cc3270776221c1d9865b050624b41ad82d9065e1c248f2894687770c9c4a5828306b60c9c4968083076600444a48d910e821d4c1dd85ef078e0f0c4a243c78902448a1e1c3b3064e0f0c23a8a33128d0f0e19383bb0bde0a0c1ad892d01060ecc008885d12910eee37e83b3864e25341418dc112590a0e1938283110e0ecc72180b7077625341e188db1296123488d873b16f21c7c4a343c3864e0eec4a683b30506221c1728507221e3b6c4a343b387860c9c1d98847128d0ece1938283110e252c24683c30cb60ecc7cd43c386b60b641938283110e253428b894a85073e0419383bb129a0d6c6d782d903ce252c46d85011c76015c35b90a105050eee193894b0cb63e6c303894708ea0ece2f78f54850725141418942839315c40e440a1869e0282048c20101210e061c080568753080c30c81aa80d711c40354015895200521d3ca0d064e25aa1d2cb4d16810e86124823715dd097612e81e4873f08b400f439980b2007a1c4c2ab232d0e1e045902a870b1bcc85e90af08790cde55b823b15dd084e05880de81db03b419b82128707011446c436181da1bec19bc33716590b261b08d5481db0b24076437f96b208ec5a043618476)))) (q (q (q (ReplayFast.packedGroup 6 0xfc4a5890102762c145be413f8522051c5b28089061204fc0d181ef0152080c13f81cb0399068e0a3829116ca0c2409f8429086e157c29e84e51d9a0792061c3710262027c00180f320be07ac0618aa323ee0b0401f894b120204ec60e8233184d027e04a8677012a19bc04a814703d2068c001905f226205bc101833308663d0c357822506560d7c1b8809f194e0b040a881ff0b8e43aa04fc85b0262000c877803f0006069c313894b13be027c23c8bc4834f189c45541a3812a07a40a3842903f62d940448309102a069c6e984eb0345069e27281a390b6062c7c481a306e2069a0fdc14703d2000c360813507e107a642d80030a4e0a44079905f03d20bb40fd42918a7614bc29a8527060e3d0a112c0891ecd0256148800316be37f404480950aa22d0c0588305058208921b7c57120110b7605688b8817f090405f428d807e256213ac8df015a2462116c7b7045d089e4d58481029908264ae88b90db2257a065c4db0195073e42d815c833f0124193832482fb216c5b540a187da127204bc25b04be0c5200dc22702e5002e101800b0036437203fc1fd04022d7a007c34f1e4a003c35f87de801f472c8c4834f1e4a0a2c0e7817d012e003c26f807f23120d3c792866704f614340cb819f033a125c160820901420be45f9811e812f07cc0fa87a11f5d003e1a78f252396073c333827b0aba025c10485a301420be46d28e59001e0a342908e95228207c43b982a5144d025e1a7918923963c9414581cf02fa1d0c3338097045a09d47288dfd021e2d0c05982c900760dbc02882dd14450dbe193805113020b76046869884eb19dc71685a104ea05bc7278dc3060e0aec89f82be84eb043c5a18ad3057e0fac183884f15d2370a0bec26b048e044c08c810d211e369471685a30b420fac0be420b84162f1203fc6cf03e1009e03f879b118a231c445834903e6151444e8735115e009c85484ff0e7e1c7479188a50a9e198489d861d05ba3a6a03fc07f114a23146c8873d1b623b54445407f804e23142a088c700fe22bc39a8349113901fe44588c505d6329c3ca80ad03e601fc0a8876b073e025a03fc27505d637bc1a39186804f01fc462888b069222746fb88a506de1cfc78c85450eaa04ec3cd854f025e009c36a8c9486df222c13888c486b319cc6fe431380661dea169c9d705a50bee3308cec81d32fe40748b9a85c31fa402a42d39116028c4af42cb99ee08e45f0424f82da07741278f14845f080411782de858f07cc078428787824342124d07104862ed210ac1f300bd06060fa805e803b00e400e416f94ba08e455b407f90ee0c9c43e803f110501b61bc800306e900ae170806c801b128c0068131060205bc015810900fe40aa015c16f007207f40158237049209040448245073100ae0b785ad00562c420b7c02b001a128c298852106021b24220831b09c205bc24b84d709c61394294849f020a118c7d3830109461b2420a416f842a298c534840f14c900ae0b7802b215d05be16383010b8e2be2015c28714760c0401585c7149500ae1638a3b07b20d640b785e1001a128c18086c903022c0c339802a83030b1c51d8359001a128c18086c90a6214842d68df304d6224c17f843b0302046453e402b89462a0c58a804b030200ac493848106a505be1ec82c714760d642f0800d09460c043649055150e293c58382cb124e24741e5826e801b0034378816e85972bec0c08a4e82df0b1c0068a3b05a60d6425183010d9214c4290816f00420b2c21d831305f643fc12443138ce614d429484e109c6139426b81f503e204140f2824306f90b2e010816f023209aa0b7c2c70596000c1bc824302dd0b2e165800d09ae138427184e50a52041451d853503ba0b4c163835914ae29f45218a9b038a06041c142fb846a298c17d8a5485a70f64006c2d30a66148488c82d308260b1c0fe853509ca11142d3800c85f712bc53542d385f60b4c12083ad04910b4e16384e309ca0b4a17dc31305f609242d6823716210bee01c81fd0482022452c82450ae2453c1cc42c785f61bc42998521058d0c4e29a853315790bee17d8313094e128c821431385f642bc22242fb89460c0436485350a660ac415282b3088a0dcc124831305f60dbc19384a3046a0c845318a55095e04c44f743738b46378c00385350a66107c121830e85f714d425183010d9214cc1148313094608d45318a5514d6298425782fb12ad0c066e78300841f1674107436394ba08fc577430186e6169c6ef8301071a29741b1823f049243fc577438d86e60e7426b84e107d2169c180802104d6046452b823f071a2aaa1d6c237046a29a21cec3730b4e453a1b9c4d709c20dcc1f683011bb611121c6cdd5046a09221b9ca3b08890dbe54281c514d50c0618084950a6214841b7844106e60084135437d849208d453643738b460d8c124839d0042378c003841f0c861a94579436f8b5a0c04218849506de31041d0436f84d6000c58b436984920d8e11a8a5c8603138426b83e922a20f9a17fc131122e0c9c47342ef89461eca165c26b152d099e1e3823507a5064611a8d1a828f0b2c0a3826703210b66240848d111d0b2e012802104ce051c165814704ce417a165c00307850a8600190ea85072afc560853c84cf174c0a390ff0bda165c87585d30bda165c87f814700060ec2105c23919b9) (ReplayFast.packedGroup 6 0x4ac04380cb21ca10c421a8109021a0fac0dc825d008a121c3ff80ad0fa9032e8d48087829604ac2f48057010a154406586610cfe092c87281a5086210a421a8087015204246e9825d038e0f0486b86f704fe0fa418f40cb829604ac2f58057010a036487281a50152029c08480fb021a01140ba90d70dee032c4988319125d032e11e8173053a032c8d54175864e02b419089948297052c0ba812b0cde015c2a8826b03fe12645d982eb03e905d61358b82829709ac82f41458d1a0bca095cb5f040a31d408681f681e72a2408c83b480af051402b40878152436c270829480af03cc043805700c243945c1811101f610a412e832306522594243847512ba3bb44b040f381e605d404380570256052c0c482c682eb03cc04386610cba018487286711a022a8c142414b86460c7401389f1091a0974030843121c903ce0438551029619cc33780f302ea0a7c610417583fe417a0a5c0f316bd051602b8144810f015c043814582561a92079c05704d5021e02b82b7058e43945c1810d01e1015e0968057010e43945c1843104ba00fc13488ab08f2122c4ef825313a503ae190803f1385025601f894a810f015c096835b0aa219cc1478003000200c4079866f0d82417c04381351f1241f46e98431086a062c77781d11646075460483a501d6025202bc05701df0ca418e828c80af0ca42a88661025a03bc07990e508520514218825d1c9617ac2f4805705de14f404581bf02ea052c0bd817d1f1105ee21a8dd109760b4426d820282eb18d40e6861918490516297852b050504ae73e8175028a08dc02b814520be2d7c32d80870152072c0ba85eb026a15746e9812b069647341858281035a16bc876412b96be196c0958b830ce618fc0fc41758b8602ea0a2c65b238a180c7bc8057028a081433981ad0b8a02ea0a2c3550c8a196c885826b02ea05c416b855d00ae043400889e31306051413f85c704ee00540ca417580ae0bc434982d504ce05ec0ba827685e706bc18a42b78776074c05689ce80530a4401442b59a02014c61242a79a7208d45f441ed864e25a20a0cb1d0189031e193814105a6031a024ce7d111622548e685ef0cce190c8f285fd11220124223878522460c8c44781ed03a5014e57380530ce643c214bc1f306bd014e573859f006e19c433c8053112617b414b85d30d821032029c67115ce014c0438f8883ff1b0409a90ba810f022404386c1026a374a029c5e90ce219cc01b8ae717062964029885b16020a9c13d8a0480a72e0c10080a7086210d40ff84a9024e014a0ffc03701320a9c00f82f903fe06cc4658121063e4262153cb6b1cf647da14bc4a7026a08042e981aa851f03cc0f5800084ff03ec084805884fb303459a8c7c84bb33dc1198d34846f07cc5d942038c0a116a0fdc599052e0ea418741f784d62d7a0f4c1f30189077e1b8800082d710040b541cf82da09720e6c1cf1f1106d66e686f314de11040449126834f07c405e81f4834713747f740af885a00ec057419987ee08fc11b8bb883230c0c203414b8c5618bc0d5413f90d2373209dc23f164904a60c88bc681ef157c21b843509463bbc71890bb09b61132016c03907c9000600180f7025208040448199006e04ec1ba80b31f12216c09f8031086a2d9421886f118f63204624802d0b2a0a3c33082f3081600dc50282b504f647dc17c84ab1c6e04841c88e110e16317437286bb000104fe001813b06ea066409480f7027e031209dc003025203dc044832f018a066409d82b71df6176c2c085790402052c58e419981ee04a404480030332068c1978efb06de03120d1c199000604a407b90bd018a174c0cc800301ee42f40128129018a296474a8673028e10d46408c0d19163bbc56441998042000c01283a3018904fe044902b10b600e415887291b16449c5b6816282770cbc77d8d8b018904a60018e6f01ee1bc45d940f7800600841af40c3990e08fc5c6409f85561c4a04acc0517fa12bc5f7403180420096001802506b20094339800300620312040c93b051a0cd44c240318062000c0a38b5f016203e41b580250c32027c2cc809115c61702018c37106d6009430c8203000602045af851f066e025418381c9013e166404883a90b6a099407b803106fd027e0018160812b000c0408b5f14b215c42bc80030b820582040c673004900c60cc8aa704463312014cb650612374a012c095028e000c01284a30a9a00a41b580310abe07ac040905f086a3bbc01b90bb1c623fd429d8f62810300a4018837106d602540a380250a9a0a440408e3109be030c0f24031804a0254079803101030a440a3854d0946000c21a8425226219bc29e4031812a19bc0128095028e153471884d9098203cc148809f005207bc1b8836b1c6e128c00183331ba63d0c061811f00623b2c040804f04ca389c87540c384ae110a014c095028e009404f8003018600a48b140c3886a0d7a014c54d098204a41538b6b06bd009604a8003004a030c014837504c60d040794029812a051c0618435085210dc0128131013e000c09d80f316ca0c241488a99002a14f48fb802882770d9404a8147018610d42148437004a027c0019077036a0a445b2830903bd030e0fb8025813e02540a3820300060dac1b880c3027e04ec16090d9083e0c2413e90eb029616d40128b9e8277000c098815d060a)) (q (ReplayFast.packedGroup 6 0x268a008c001018e01b419389710cb6074c04e89a3010647948e28011005217bc76c896c813b01b4063832712e2034404a813301c6181c04e40c781b201b600080ef0196257403689a30a8a20fc0788a131bea27a406381bb138d031e000817104f209cc0f980b1018d03c600080cb12ba09c43a087530c8a0d5432d831523ca17bc014861281df000403681f1122200044ae80cb00da268c00086d30e7e39340b280451c1622f206cc0f1064e032c3ea80f512a203bc19180d881eb0c9c1988e0f062e15040e98e7312d903be0008c9501e2032c27f86870d4a246c39d80ef134607cc8f040ef8e3e03bc7d740f181ea03c2077c0b701dd03c600080f1064e032c4a888e103ea0c3470289a281eb0004078832712a2020c6c989a281e30c9c4708adf0efa1c744d840ef921a021a06cc27903a5032e0008a11064e25ba04ac327010e25bc065873b012a25c43a08753005204da065c32712de00a488d4095864e3834486886b016e390c4a8408780020e9a042c00103e901ee2188b650dda3d32036c00102e901a629381bd1e8501666fe8a5916bd015e00082e1090632ca029c00112be02b402a403f80021ce4240848703d900c600080d88053000418f4025804a2b343398806804b000401285a71bc6001c10682ad05ee2a04014807315e6107c2a8803106060b345c88d5c80630d1c4344029800200946e785a7041a019c2a8867308821a941458dcc804b0d648784021800207cc0a4400b800207f4100800a80030084000400384b201ba000c00304d2025402c803f0052009401890f100b200fc0148025028e00dc2a8803103b241c404980031e4a17ac043866104f6000408380f90152086c8ae8264804b016401f80290cc209ec001885b1bfa39448fb802506ee418c154867c804b077c01282b8807f000c19e81eb000100a602c833b1cfa016401f80290002000c42d81df004a3a5443480cb0fb60a646fe815d096e3c4472240299706033c5798af521e20ad40148146800300041bd403f8006216c02c803f13ce26444a5890102ca198431d91831cae3ca409889d30946153c28485c9028e26dc28f8c0e8007008402981df0002015c01280591e4a0c2c83890930006051c2e985eb00d20a842e0824d0b6a4692034c05303be000402c8021004a015c83890930616024c034400380a6000402c8021004a015c83890930616024c0ef80031bfa01a67c4818b1595014e029806d06da0084878805300da0db401080cf028e10a421b80690ba6022402c805300f606f42f58aaf1c96058c15482ee80f701b40f782ed00a501b6034805906760dec120802118b631a411c8b9b1dd6088459f40698042014c03d8b8280a7016402980210cc203ba029c05900a60cec036405380b203c40a380210cc217ac01b85511c9601a483e893903de014c177808506ee44c4181408580b2198401b8367061e14bc12080f5031e067404290530761021672983b080a7051c01b82010bd21984042824b0572014c0c9818d032e05441b38245061e14d40e385b9050d01a602c81470aa2392c0108037060e0bf41bb8ed700b2051c2f585e90752008401b82450c3218d4721806903dd03c60a38021006e022413183770482062c01080f481df3b2410940eb9b9e145454082bc812b0cec02c4079893601e2040c13b16b101e603c807d9aaa08fc5e24061847e352a02cc02100b2009403e800303be015c66c806116be37f4044800101de39f404081eb1f120ae404a4081807e0202030c059000601f45af8dfd14b2176c0448dcd004a147c19b800103be03bc07582bb057219d47c48a8f0a79016603e806100fe01cc0608a590ae215e42c08059163a033e0678d6080c3008403e806101be022467682691d9202c203ec0ef00f9032e14c80530fb502d669a823517c101f60a3855100fa000c3378021006e2d9420f8dcd02de44c405a407d828e15441e4814700fa0db4010803716ca2ef203ec0210196051c2f585e1006e090c13482410402107c03680f1010e03d403e818f0c5103c619088871296123427f826e81970a340a38021006e09a41208b65007e42ac5e98bab043e2ec2043c551036e0164316867e80b306dc0d68ec880af0dac0004037801600dc00080f0806f002c01b905f0006439201bc0870016015c0188219006d00c60ef8031068500de01b810d170500de005808700ae0ba47bf8059006e02140d2811c80b30d040f581790c520a6a01bc0571efe002c1748087086a17ac04285510a6614ec33881a907020b040d88037019647dc718805909be3fd40f7834103c9016613b80f9020e087402c40cb8c8e06340cb85b917060d9c16a4087825a002a03dc36d01e10056086815a801704ac2f580570296021c339866f019605cc21884350152029c00a80f71c6e0fac03d80710016007a07bc057025617ac04386730cde05cc00a814b0862154407b814302b605ec13b88cb063d005604284a9002a081a0bdc1b9008a121c4d141438d4a10c42e1815b0286060c2aa41779a6208cc67940f78d4a029c0548431010a043407c81351812081c00a817b03ce170c0eb80f7028715a418c814281ef10c407b800b02ed05ee0e1831f052a1c3434b8f2482eb2844056895c82e7032c0094127864e02b450f40cb8256021c3528b750df900560428127002a0afa043cb830296) (ReplayFast.packedGroup 6 0x10404a80b100960274056810d026101d60868074813b19dc2a880b10a9e043c5228e6f148a3f7c58e805919b605c419481ca812b154402080b1013a025433b80ad021e02de0a08e6e815b0b2458e8138812b01042a88095016102762a880b10a9e0444084809d0cee0eac1f585ad0b2e375412e409d81620424088810d011a0fac2d68408811b02c40888fc5007639041fc4041816e0574025854f0aa214fc29180411172049c095900f0bce1cf43a0871b0ea6107456a861107ea003c2f78fe70285010604e854f0aa202342f3831b0a9e154429f84f5012a02b433b8675025e01045158fc500bd02de025854f0aa202dc5e68dfd0cea3f145e58bc3179202342f38053029a049c18d84af1d1502b6056900f0c7a1cdc39e814d0a321c6c41940b78aa219dc56690ff21e1012e2a8804b016205540138bcd0cee05e45e488070a7e149c2918079011a3e8c5c680b702c6073c8ad415580960572057c49b048a091c8ad404b8aa2012c057810d02220584098c409163a01d2057c04b02c20c9c0578551163a04c409c40af80b202ba09cc1551aa904c60878e6e80971544025808d013b072404e8677179204645ee404b8a9e154409c804b063604c42f381c9972e058633b8094809713d402583270a9e154404a86770cea0c8c02f81a91f8a28ac15582b1041e2e52025c3270aa2012c0ad8323063206a44a98551031209e209cc5270ad504c6293856b0a9e010409781311172056c19183190352255c2a787e304f104c61938131015a3a2c430404b8bce09ba020c54f0aa2010418d853f0096152c4c0404b8a9e012a020c1610272046404a8bdf16fe19dc25780db00822f5209cc54f0aa204e433b8dfd1f8a0af209cd0f11f8a04e20b0c675013902be19181a8814301140e640599bfa2d7c02c837f011207640c5400396be000c87a406f837a074a02ccb5f00b2058405086310c5a01ba050cb5f1bfa022417d8ebf014101be048822f00dd02865a1920880b72d7c6fe808905f63b242a8833700fe04f41f581c9051216bc16f80f480b3016c02c806f81ea033a02cc0591bfa2d7c04482fb1bb237f45af8dcd01120b1487a825704aa1a8426e84ed08c60314037810f015e02820ecc107018905165a780f51bb20512020c67d008216a487c818c8267046402f405180a201542358133064e25f20ebc3991905060e82f8a5f06d2047c09181530306219c82f41838ec216bc2d88185034e060c35041c18b46174c1188f43000e059410841978b2e12542f641958aa20bec341418d9fd203d20bcc085018505c60bc83b282970704231411b8236052a05fc0bf04ae052e43780268157165c6ea404982ba373c0248111021204341f5800f015604741e58caa823b05740248111021a32ba055c15d009204240868b3a809305740248b2902262e52024c049177605740558be3048e2f94305811c815701245dd8241175e373c5eb90af07b22e0487f840b04462f4415982a517ce1b8c5e740499b9e08a41e88a3b165202ac5ed83eb009102ae055815c823b2f6c055c11917290126055800e804f01240138063009203d408e86611cf61e6c0248027064e22542a08453112d0476024814b004d012608e83270092052e18c818c823b04740a582710e821d4c32d91e5238a065471141518f4205c20a3c19702a212340a34137826e0c9c49b412d91c60c9c096400180021a5a0e9c00103d1069e00081a683a3000414b41cd8002089a0e5c0010411070e0008a208377000489d41b980020b4a013c001004d067e000819e830300040c041b1800208520d4c00107750696000833e833b00041c140bb800202ea0a6c0010299065e000832c80a30004028419580020c9202ac00100a90236000808c832700044d640838002020a0c7c00111e106360008ca0831300043ec41838002206a0bec001132905ee0008a1c82f300044ee41758002275a0b9c0010d9d05c6000868482cf00040ed416580020bda0b1c00103e50576000826a82b700040f84151800228620a5c0011189051e00088be828700044b0413b8002272a09bc001134d04ce0008a1e82630004511412d8002244a095c00112c9049e000895e823b000444540f78002273a07ac0010d4903c6000893081df3f0c5cd40e397822dba043c00100a6021c00740d980020bc2065c00112aa0c9c4f640c78a4614dc3404095812a02764009098812b323465a8111173501b600086a519690116000804480d700045fa8b988023004400786fd0bde211c0148001108e01b403583490c261c54769406b8002211c0368f0504ea0b9c61d84d300d5004618c8010810f28d41c582dc8023368c00840638646074a008c00100220c9c00780871942211c4aa847302ce44143a0875300c6328a043c011064e021c4238954810f00040088327010e079c46e82e5001e059c281846f075e0b3c39f871d1e32334c36d9044810f3c140088327010e0d444aa4087800200440b38327001e11bc167873b0e4205e41ab86fd1e7a078a008cda3002101b6000812712c10046000894f015a059a007c001018e01b41938971001e00444d1400f8002003c64a80cb091a01b4063832712e2446c39d8dcb0e42196c8e291e50bde0f3c0434011908e0252007c011000201b404e89a3008a031c193897101b22544322800e81b30004036809d2392))) (q (q (ReplayFast.packedGroup 6 0x61c01585310a6e04fc206804b0d06104406d8051092606c2028c001003e1034341841101b6019402f404b848a091c0258461005200ac05590ff003e156c29b8531081a0804121818700a2124c0b1841a80a300a41238245005614c429b90ff0156012c230801f0ab61034032841a809700a401580ab21fe007c2ad85370a6210342288001006333cc11c8bda805709141218241048e0804014855b003e00ac2318a4509c20efc01890ff1baa165c025866f0761012e025853c806300a40158a45048a091c01881330052456a018c247048a118c1db83bd09b600a400f8b671be60174007801f1bc6169c0248da5047e00c474c8ac68097071c1574029805212440ae4047851603d2014c3ff003e00ac01b815d1b9e0b6a000c001001e00a424580268057091c122845e805300a4000802a80530004023805100a6091c0258c2d08ca03ec386802880971194023809b00a60654000801f0096169c21e816b027a402452c82ad0491014e0288465008e00dc00e83d080a300042e34047808e1984000800f090e00c2025c6c90c661bca023c047000211940208029204e0ffc26b84e509c61384082845c808f14e40008465008e00dc1238f5b0051011e2f58ddf0a7211946e786648083156c0b28046800300040ae8465003e010401b8051048e09042538b4f0cba012c52683eb03462a4405c8435084a3d0c1d88f751d2501066e78041147605a2020c465070a05946e7800d04a60fac5bd81530d5206140208083239605cc09b819301ea069c826405182ba00040058465003e00dc123824100a206b404d8395032a042459380b915210146000803704860574129800b08ca007c2b785790772014402a82250462014c0848113028a2ef2029c00b08ca0fa40a9850d02e60514029815b01522ef202ac00102ba00dc121825300160e5c029c041008e198413d89c104c10146120824701c6012e08481130835011e0318047065204ec23a80f6808f050c23a812a808300c423a80cb06420c640a1403f876e007c6d3845d1f66181c29b859f0375008e12282471b4d00060ae8465003e0144011810102263bb46d385370a721014123803f000203d41888601017600c4240818904961a0c7d98e2d0d6500fe1e680c68047014423280231dda369c29c825103c20282011c0d500a1007e29185510046007c0288f39005500f601e83cb010100f65e1823f1a9d007e01e854f0aa2007c7e2802308ca009c058803f001e057403981790cea143402091510b3a0fa41db833907ae0af2020c027007e003c05884651f8a05740bc850d07ce0edc02b833901d60b8c5a3403f891211fc02a403d8aa2007c29180230b4611947d980511fca00aa00fc0230aa2149c291803f003e19dc01e804701f20102023d0e521e20914020c0511dda00aa01ec0b102c643948788245048601aa00fc0230aa2007c0138147090a0c9c16c8054803f00fc01185510a4600f46fe807f16be2b845f980f9020e022400f837f0076336c1e5800f1dda014201fc03f018a00fc01184650aa219dc8788b8301622b4c7ac8050807f008c23285510a4600fc33b804100a200ac7f28eed1f6638b407f90f307d5010601380b121ca0914074403f804615442938523007a02c40d8824f030100f6232805100563f9477680fb029d00ae007803f08fa0152011c5510a46010404c804b00a6008c6fe8205026602ba011c04b004600ac08c815c8057010411f8053005619d465f402b8082012c011802b047e014c2a7855100c216747308de3007a18543ab8e2f008e03748c282ff025a403c05288e8808f153c2a88fc5054a011a030c04100a608fc65b4047997a32b460a883d192500ae08b815c8047153c2a88fc50082014c025809900e6008c33a807b022a0e6a011c0410132014c03986750a9e15447e2802b0046030a015c23f1abe353c04c8807057a30cc0e282a3024a06a445c8d3f06320a944ab8b4705fa0d7403040238aa2153c020823f0046029402a831b09ea09ba011c0410132014c0398675047e357c2a7809f1a7e0a4c02585250a4e154404381031802020402380e51f8a353c29f81a905622d1c015898111722b1c011402b81ca010411f8551095a02341c5802306a604aa011c6170526008c18c802b0d7a1aec115408d84de0152043c099010208fc7e2802702ea06e47e480a301ce0c8c18c82bd128a254c6438c0102ce450203dc09902ea3f2415e81a50185014e025804101321544291867700a628ec87890e5022e02ba029c041047219dc025809900a643c48728b45048a2fec073802702322ef2029c0410cee02642a8805321fe2b32029c5a3008219dc02580990aa237540ae811901dd012e02080990aa2012c33b82cb21fe02d2025c041047e3604020823f1b0a026406d807d033208042ce8243028901062a785510a4e012c02080b1012a014c03d809d015a04246f8808d09be13bc2f383e9010e35ea04ec04b0082025403d854f0aa219dc1d58d7d019a021c12e85ad04d901ee2a880b10a9e149c0878a45021603f40ee809d0cee01ec1d58d511706021c2d69078813b154405b40958aa20104058804b012a0274093810f148a15442a78fdf01623544022817a824f033412e85ad1b0503360938ad3163a174c5b88d5719ee090459c80cc824f36148b0823b163a33da04ec6770aa2) (ReplayFast.packedGroup 6 0x196c009c0f5000900260018c40800b000c0048c410012000c0138001003e004c87f8681000a0bea009c009001b000c0138001003e0094603867f011e0bea004c001159a1bc400080c0800f000c0584005811e301a001c001002e001482f8dcf0026454400185c71bb2376c0cb8182800b005c0018001003e00140b79131000e3d0c33790f0800f001c00180010026165c2e085b50b5e0d1c1324007802e0004002800304b6004c2cb8067028a43c2002c0030026165c2e985ed0002005c033800d003e45446f18e61000a001c00480190206096c161813f055a05144314019823e12542e34017801a041c07c810f0006004c000801f002e15fc2da85af0de2376c01b8029014e10a405481d716c9005e001875f0027000c0068013021e041c00c8217086a00ec2d084d5006a139c1dc8017003e06dc2064019801a004c083810f000200561f5800f1aa635341e58b5680270004875801300023572009c0010252004c001800100ce168c17a8047215d004e001800121fe04a2001c0010006056400a8001000637f48618001000637f48a88015003e0064039866d15ce004c4038363001a059415986331f8a007408f80d50a8e14f40ea815b0a1a23fa00ec0010006201c6fe80150b4e18b40488165003e0064039866d00260d8c24980f50a8e14f411780931bb208c200cc001000637f400a85a70026201c006800f16ce05648a8803d00fa040c00e80190175007600f86610d0203d46e4822e803300040078dfd16ce454401e807d0b4e201c03f801f0c5a024400c868101ea125c6cc814b003708bc6e64019800219b403940158002000c403801f0d060bec0038dfd002a16746f140158002000c0ac40138002000c4038dfd001a007c00986831b4a14dc32d8c31036a3fdc05e86c91ce6056a009c0010049000e0068001021e004c001801d16bd000e0098003001a043c00e4003801a041c0878001000600340008013014e06540878015084e171c02c839301ad005600980a7032a166400681070002016405d837f021e0b2428f8cdb0796003c5a7805a80270034083810f0002007c056801301120bec58e80b316861a0c02c837f0076336c1e5800f00860034087810701ae0faa009c00102fe2d7a006c001002639bc009800d002a00040a040158026003400080a700320164011801b092a00c4015819505662b9c0d0827d0029006e01180010242004c03f800d01520be40098001003201640068023024202a4053802b05f60654159801b04b609ec556804502fa0c84078402b8026000473740238026000400c8059001a042c00e4019801a00040548013014e006401181948033004c00080188047416c0624013801a0004015802f014e004c20f82fb0de200e401184a9037e2a646e94023814e008c13b81b300e2013c06c80010b8e112201cc01f001a008c015802f0026029c17d841f085200e413b804d04e500e60b284a9037e064413d40338de200da017c00d005600bc0598e410de2000400f86c1026a022c3378b828057004c01585d3000217b42cb8c8480570034011801301120bec20f8001086202a409082f9095206fc6e9802980822baa011c00b002d00560ce8327031d004e00686f100022eca006c001018600040a485d3001a00040098a3b024602fc00a803308ad00562d180010236097c1178661003e2a040dd4013801a168c17a400d86be00060ae800d0046000400980750331004e0068023022204643a4400d8046000400980370bd6003451d801502ca00a40ae8495007216b46e78de302a63c8401f8185005500fe0688f61017900e6014801302ba125401180370bd60c4c6f14031802202f2014c5c70052008c00980370de23db2014c02302ba046408685c70002015a00ac023002642bc01b40138026168c006801f0b0a224c0db8015004600c42c28893036e007c33f8fb3005100c63398b27054d00ae0ad8c71046a2e4a00ac0390d3a059420640138046004c000802b006228b400a40318002004c01180f3005702c424d8a8880470574011824304820804000802b006200fc024819b19ce165c0a2404980620004024810d00d90126000802b006203d4165403f800200ac018810902260d12019c1970b8d00c60118119022e00ac2e9824100622ce46654031892a0464088802b0b8e106a015c0230482091c00f85a3215e0bd4330822f22663f340dd40238046090c120824700523fc433e82ad05660b32014c6fd01e9008e1218201003e008c61680df028a03d42cc8fe88047007c04482fb0d021a0c0ae808900ee090c1208201000204440cd85990289004e009815d005600040848111007200a412080230b8e066a014c02b00720574088802900020fe4449803f1c4a0152009c15d005200c40198893007e38940ae80310002004c0248057046a0464639403f81aa124c01f40338002066424980508063057406a802b000e00a4000801f048e090417d91b50b8e00c408e90ff00661a0c540823f1a1e35bc1118b728063057406a8247236a171c12080010062045c08c8cca805700a4015804b00a6057202bcbdb046a34c2029c00100a6224c7128055219e004a02aca2d0de205da029c00100a2026408883f90b8e0122028c5c707a1012e01580290002057406a8493019200fc0598198805700a42ad8001003e08041238243048a)) (q (ReplayFast.packedGroup 4 0x3e004800500022d7c044800d003e3694001800f16be074c87a81bd069a095c035400f96be03d4321834f00de07ea006c009000a000c000800d16ca00dc058400d80b202ea004c0050006000400f8dfd02de44c482f85d3001217b42cb85a1002a30e424d90f109ba03d433791891e85002600080051bfa417c898816f003e00247a1866f09a1002600080051bfa0024211816f00062abc0e84009800200146fe85eb20be000c0138361011e097c674822f01ea0032002c013000a00240fe80030002007c32d80250d06168c2f481af001e00840b180970235003e0fe85a3035e0044180800f02a20702007c011060207f42d181af0aba170c05d800f02da143427983b90356186c1c482a50385003e0428148800b003c00285a30bda17447d98003002e126c070898e802f0014004800121fe000c010400f800a002400090ff14be0da400f85a30bda0e3c001802701da1b1c0ea8020800b00240008005000601e407080c30006058a002c005003e003c2d3818c801f00240018001004e03b403c800f0a72263c3038012801f0024001800100f2156c1b18807003e004c32d8607003614f2004c003016200140018027000242f40b28009086200b41808ae90916003a004d0bd02ca002400280030002007c1d080170cda0e1a00bc01f0d06) (ReplayFast.packedGroup 3 0x70002000c0028dfd22a20562001c00901120014001818a80130014003800116be45440af4007800e168c8a78004800f001c00090eb001246640024009801219840038001000a454482f85d30b2e17b4105913102de000c0e88069204e067a004c007000200148a8913102de007c06990f0800f00140018eeb0066001a002c009000a000c000801f00162e0c58980cf15e602c42148aaf02c63232005c009000a000c00f800d001e19cc00880b1001600dc2f5842901ea1574321822d0522055a008c009000617a4058400f801a198400280030002007c19b8b5f0a3e003c2ee806f0a79))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28204 : (runProg 6 (evenMask 217) (s28204,get4 s28204 0) p28204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h20 h22 h30 h56 h60 h64 h78 h84 h87 h91 h112 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u56 (R u22 (R u20 Z1214 20) 22) 56)
  have u27 := (R u91 Z1360 91)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u60 (R u56 (R u20 Z2646 20) 56) 60)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s28204 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4220,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5733 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1924 109),(R Z7114 u24 24),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2830⟩,⟨⟨(R Z191 u84 84),Z4745,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u91 Z1293 91),Z6182,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u56 Z2063 56),(R (R Z7336 u16 16) u24 24),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u126 (R Z3208 u94 94) 126)⟩,⟨⟨Z387,(R Z4986 u112 112),Z387,Z387⟩,⟨Z1505,Z6630,Z1505,Z1505⟩,⟨(R u43 Z2249 43),(R Z7488 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3614⟩,⟨⟨Z579,(R (R Z5178 u78 78) u112 112),Z579,Z579⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6912 u52 52),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2515 113),(R Z7833 u52 52),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3885⟩⟩,⟨⟨⟨Z35,Z4466,Z35,Z35⟩,⟨(R u20 Z992 20),Z5773,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1970,Z7192,Z1970,Z1970⟩,(R u60 Z2950 60)⟩,⟨⟨Z262,Z4783,Z262,Z262⟩,⟨(R u30 Z1325 30),(R Z6266 u16 16),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7360 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3263⟩,⟨⟨Z404,Z5030,Z404,Z404⟩,⟨(R u30 (R u22 Z1527 22) 30),(R Z6712 u64 64),(R u30 (R u22 Z1527 22) 30),(R u30 (R u22 Z1527 22) 30)⟩,⟨(R u109 Z2314 109),(R (R Z7577 u24 24) u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3680⟩,⟨⟨Z612,Z5267,Z612,Z612⟩,⟨Z1777,Z6935,Z1777,Z1777⟩,(R u113 Z2554 113),Z4048⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4556,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1175 87),(R Z5856 u112 112),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1994,(R Z7282 u64 64),Z1994,Z1994⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨Z318,Z4861,Z318,Z318⟩,⟨(R Z1359 u94 94),(R Z6348 u64 64),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2206,(R Z7395 u16 16),Z2206,Z2206⟩,Z3397⟩,⟨⟨Z477,(R Z5117 u78 78),Z477,Z477⟩,⟨(R u91 Z1604 91),(R Z6781 u24 24),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u45 Z2330 45),(R Z7645 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3761⟩,⟨⟨(R u109 Z664 109),Z5602,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u107 Z1830 107),(R Z6972 u24 24),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),Z4100⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4626,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u87 Z1195 87),Z6058,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2047,(R Z7314 u16 16),Z2047,Z2047⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u87 Z346 87),(R Z4912 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u20 Z1430 20),Z6442,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u107 Z2232 107),(R Z7430 u24 24),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3465⟩,⟨⟨(R Z511 u78 78),(R Z5150 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1656,Z6844,Z1656,Z1656⟩,⟨(R Z2456 u64 64),(R (R Z7684 u24 24) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3854⟩,⟨⟨Z774,Z5637,Z774,Z774⟩,⟨Z1879,(R Z7026 u64 64),Z1879,Z1879⟩,Z2734,(R Z4165 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4425,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z929,(R Z5746 u112 112),Z929,Z929⟩,⟨Z1939,(R Z7173 u16 16),Z1939,Z1939⟩,(R Z2834 u120 120)⟩,⟨⟨(R u65 Z226 65),(R Z4757 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1308 30),(R Z6232 u64 64),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2067,(R (R Z7340 u16 16) u24 24),Z2067,Z2067⟩,(R Z3232 u64 64)⟩,⟨⟨Z391,Z5004,Z391,Z391⟩,⟨Z1510,Z6658,Z1510,Z1510⟩,⟨(R u107 Z2270 107),Z7527,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3620⟩,⟨⟨(R Z590 u16 16),Z5238,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1731,(R Z6918 u16 16),Z1731,Z1731⟩,⟨(R u113 Z2519 113),(R Z7844 u52 52),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4516,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1042,Z5789,Z1042,Z1042⟩,⟨Z1979,Z7216,Z1979,Z1979⟩,(R Z2971 u62 62)⟩,⟨⟨Z286,Z4832,Z286,Z286⟩,⟨Z1337,(R (R Z6276 u16 16) u52 52),Z1337,Z1337⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7377 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3318⟩,⟨⟨(R u65 Z440 65),Z5046,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 (R u22 Z1536 22) 30),(R Z6726 u52 52),(R u30 (R u22 Z1536 22) 30),(R u30 (R u22 Z1536 22) 30)⟩,⟨(R u109 Z2318 109),Z7595,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3688⟩,⟨⟨Z616,Z5271,Z616,Z616⟩,⟨Z1781,Z6942,Z1781,Z1781⟩,(R u113 Z2558 113),Z4071⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4565,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1179 87),(R Z5984 u24 24),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2018,(R (R Z7295 u16 16) u24 24),Z2018,Z2018⟩,(R u60 Z3056 60)⟩,⟨⟨Z330,Z4868,Z330,Z330⟩,⟨(R u91 Z1390 91),(R Z6400 u64 64),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u43 Z2216 43),(R Z7411 u24 24),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3418⟩,⟨⟨Z485,(R Z5121 u78 78),Z485,Z485⟩,⟨(R u91 Z1610 91),Z6802,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u45 Z2336 45),(R (R Z7662 u24 24) u52 52),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3773⟩,⟨⟨Z724,Z5609,Z724,Z724⟩,⟨Z1841,(R Z6978 u24 24),Z1841,Z1841⟩,(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4652,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u87 Z1235 87),Z6086,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2051,(R (R Z7319 u16 16) u64 64),Z2051,Z2051⟩,(R u109 Z3150 109)⟩,⟨⟨Z357,(R (R Z4916 u78 78) u112 112),Z357,Z357⟩,⟨(R u91 Z1440 91),(R Z6470 u24 24),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u107 Z2236 107),Z7442,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3503⟩,⟨⟨(R u43 Z530 43),(R Z5157 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1660,(R Z6869 u52 52),Z1660,Z1660⟩,⟨(R (R Z2460 u16 16) u64 64),Z7728,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3861⟩,⟨⟨Z809,Z5708,Z809,Z809⟩,⟨Z1885,(R (R Z7030 u52 52) u64 64),Z1885,Z1885⟩,(R u126 Z2768 126),(R (R Z4170 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4430,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z933 u84 84),(R Z5756 u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1956,(R Z7178 u16 16),Z1956,Z1956⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨(R u65 Z233 65),(R Z4761 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1313 30),(R Z6240 u16 16),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2079,(R (R Z7348 u16 16) u52 52),Z2079,Z2079⟩,Z3237⟩,⟨⟨Z395,Z5012,Z395,Z395⟩,⟨(R Z1516 u94 94),(R Z6674 u52 52),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2299 45),(R Z7558 u52 52),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3639⟩,⟨⟨Z597,(R Z5242 u112 112),Z597,Z597⟩,⟨Z1756,(R Z6925 u16 16),Z1756,Z1756⟩,(R u49 Z2528 49),Z4007⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4528,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1093 u86 86),Z5806,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1985,(R Z7228 u24 24),Z1985,Z1985⟩,(R u126 Z2990 126)⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4850,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1347,(R Z6286 u16 16),Z1347,Z1347⟩,⟨Z2176,(R Z7384 u16 16),Z2176,Z2176⟩,Z3325⟩,⟨⟨Z462,(R Z5063 u78 78),Z462,Z462⟩,⟨Z1576,Z6758,Z1576,Z1576⟩,⟨(R u109 Z2322 109),(R Z7618 u52 52),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3716⟩,⟨⟨(R u45 Z625 45),Z5286,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u43 Z1792 43),(R Z6958 u64 64),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2603 113),Z4080⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4572 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1183 87),(R Z6028 u64 64),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2023,(R Z7301 u16 16),Z2023,Z2023⟩,(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩,⟨⟨(R u87 Z334 87),(R Z4884 u112 112),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u91 Z1409 91),Z6410,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u43 Z2223 43),(R Z7418 u52 52),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3436⟩,⟨⟨Z499,(R Z5139 u78 78),Z499,Z499⟩,⟨Z1614,(R Z6817 u64 64),Z1614,Z1614⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7672 u24 24) u64 64),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3828⟩,⟨⟨(R Z748 u16 16),Z5616,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1862 u52 52),(R Z6996 u52 52),(R Z1862 u52 52),(R Z1862 u52 52)⟩,(R u113 Z2713 113),(R Z4150 u78 78)⟩⟩,⟨⟨⟨Z174,(R Z4676 u112 112),Z174,Z174⟩,⟨(R Z1278 u27 27),(R Z6108 u16 16),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u56 Z2055 56),(R Z7326 u16 16),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u126 Z3189 126)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4927,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z6480 u24 24),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u107 Z2240 107),(R Z7467 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3555⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z5164 u78 78),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1670,(R Z6873 u64 64),Z1670,Z1670⟩,⟨(R u113 Z2507 113),(R Z7760 u52 52),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3866⟩,⟨⟨(R (R Z826 u78 78) u112 112),(R Z5712 u112 112),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1889,(R Z7053 u16 16),Z1889,Z1889⟩,(R u56 Z2789 56),(R Z4187 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4444,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 (R u87 Z980 87) 91),(R Z5763 u112 112),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1965,(R Z7186 u16 16),Z1965,Z1965⟩,(R u113 Z2928 113)⟩,⟨⟨Z247,Z4771,Z247,Z247⟩,⟨(R u30 Z1319 30),(R (R Z6248 u16 16) u24 24),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R Z2097 u112 112),(R Z7356 u16 16),(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z3258⟩,⟨⟨Z399,(R Z5016 u112 112),Z399,Z399⟩,⟨(R u30 (R u22 Z1521 22) 30),(R (R Z6688 u52 52) u64 64),(R u30 (R u22 Z1521 22) 30),(R u30 (R u22 Z1521 22) 30)⟩,⟨(R u45 Z2310 45),(R Z7572 u24 24),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3660⟩,⟨⟨Z605,Z5260,Z605,Z605⟩,⟨Z1771,(R Z6930 u16 16),Z1771,Z1771⟩,(R u113 Z2550 113),Z4020⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4549,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 (R u22 Z1112 22) 30),(R Z5823 u112 112),(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨Z1990,(R Z7247 u64 64),Z1990,Z1990⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨Z302,(R Z4854 u112 112),Z302,Z302⟩,⟨(R Z1354 u94 94),(R Z6304 u24 24),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2202,(R (R Z7390 u16 16) u52 52),Z2202,Z2202⟩,Z3337⟩,⟨⟨Z471,(R Z5067 u78 78),Z471,Z471⟩,⟨(R u91 Z1599 91),(R Z6773 u16 16),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u109 Z2326 109),(R (R Z7626 u52 52) u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3756⟩,⟨⟨(R u109 Z657 109),Z5598,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1818 107),Z6965,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2616 113),Z4084⟩⟩,⟨⟨⟨Z139,Z4600,Z139,Z139⟩,⟨(R u87 Z1187 87),(R Z6040 u16 16),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2041,(R Z7305 u16 16),Z2041,Z2041⟩,(R u45 Z3121 45)⟩,⟨⟨Z341,(R Z4904 u78 78),Z341,Z341⟩,⟨Z1413,Z6428,Z1413,Z1413⟩,⟨(R u107 Z2227 107),(R Z7426 u24 24),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3454⟩,⟨⟨(R Z506 u78 78),(R (R Z5143 u78 78) u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u87 Z1618 87),(R Z6825 u24 24),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7678 u24 24) u52 52),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3842⟩,⟨⟨Z755,(R Z5627 u112 112),Z755,Z755⟩,⟨Z1867,(R Z7021 u64 64),Z1867,Z1867⟩,(R u113 Z2720 113),(R Z4158 u78 78)⟩⟩,⟨⟨⟨Z182,Z4738,Z182,Z182⟩,⟨(R u91 Z1284 91),Z6156,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u56 Z2059 56),(R (R Z7331 u16 16) u64 64),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u126 Z3201 126)⟩,⟨⟨Z381,Z4982,Z381,Z381⟩,⟨(R u30 Z1470 30),(R Z6550 u52 52),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7479 u52 52),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3609⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z5171 u78 78),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R Z1674 u94 94),(R Z6889 u24 24),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2511 113),(R Z7818 u52 52),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3881⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5720 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z1899 45),(R (R Z7067 u16 16) u64 64),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u56 Z2795 56),Z4210⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4232,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5737,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1925 109),(R Z7115 u24 24),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u87 Z2831 87)⟩,⟨⟨(R u1 Z195 1),(R Z4746 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u91 Z1296 91),(R Z6214 u52 52),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2064,(R (R Z7337 u16 16) u24 24),Z2064,Z2064⟩,(R u126 (R Z3209 u94 94) 126)⟩,⟨⟨Z388,Z4990,Z388,Z388⟩,⟨Z1506,(R Z6634 u52 52),Z1506,Z1506⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7506 u24 24),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3616⟩,⟨⟨(R Z586 u16 16),(R Z5182 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6915,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z7836 u52 52) u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4467,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z997 20),(R Z5774 u112 112),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1972,Z7200,Z1972,Z1972⟩,(R u60 Z2960 60)⟩,⟨⟨(R u22 Z263 22),Z4827,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u30 Z1326 30),(R Z6270 u16 16),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7361 u16 16) u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u126 Z3294 126)⟩,⟨⟨Z405,Z5036,Z405,Z405⟩,⟨(R u30 (R u22 Z1530 22) 30),(R Z6715 u16 16),(R u30 (R u22 Z1530 22) 30),(R u30 (R u22 Z1530 22) 30)⟩,⟨(R u109 Z2315 109),Z7578,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3683⟩,⟨⟨Z613,Z5268,Z613,Z613⟩,⟨Z1778,Z6936,Z1778,Z1778⟩,(R u113 Z2555 113),(R Z4052 u78 78)⟩⟩,⟨⟨⟨Z87,Z4558,Z87,Z87⟩,⟨(R u87 Z1176 87),(R Z5966 u16 16),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1995,Z7288,Z1995,Z1995⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z326 u23 23),Z4862,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u91 Z1387 91),Z6350,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u43 Z2212 43),(R (R Z7396 u16 16) u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3399⟩,⟨⟨Z478,(R Z5118 u78 78),Z478,Z478⟩,⟨(R u91 Z1605 91),Z6787,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u45 Z2331 45),(R Z7646 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3762⟩,⟨⟨(R Z665 u78 78),(R Z5603 u112 112),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1833,(R Z6975 u24 24),Z1833,Z1833⟩,(R (R Z2677 u84 84) u120 120),(R Z4104 u112 112)⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4628,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u87 Z1198 87),Z6074,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2048,(R (R Z7315 u16 16) u52 52),Z2048,Z2048⟩,(R u109 Z3143 109)⟩,⟨⟨Z348,(R Z4913 u78 78),Z348,Z348⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z6446 u64 64),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u107 Z2233 107),(R Z7432 u24 24),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3467⟩,⟨⟨Z512,(R Z5151 u78 78),Z512,Z512⟩,⟨Z1657,(R Z6847 u64 64),Z1657,Z1657⟩,⟨(R Z2457 u16 16),(R (R Z7686 u24 24) u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3858⟩,⟨⟨Z775,(R Z5638 u112 112),Z775,Z775⟩,⟨Z1882,(R Z7027 u52 52),Z1882,Z1882⟩,(R u56 (R u22 Z2738 22) 56),(R Z4166 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4426,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z930 u84 84) u86 86),Z5753,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1943,(R Z7175 u16 16),Z1943,Z1943⟩,(R u56 Z2843 56)⟩,⟨⟨(R u65 Z227 65),(R Z4758 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1310,(R Z6234 u16 16),Z1310,Z1310⟩,⟨(R u56 Z2068 56),(R (R Z7341 u16 16) u24 24),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R Z3234 u64 64)⟩,⟨⟨Z392,Z5005,Z392,Z392⟩,⟨(R Z1513 u94 94),Z6660,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2272 107),(R Z7530 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3632⟩,⟨⟨(R Z591 u16 16),Z5239,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1742,(R Z6919 u16 16),Z1742,Z1742⟩,(R u113 Z2520 113),Z4000⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4518,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1068 u23 23),(R Z5791 u112 112),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1981,Z7217,Z1981,Z1981⟩,(R u126 Z2978 126)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4833 u112 112),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1341,(R Z6278 u16 16),Z1341,Z1341⟩,⟨Z2155,(R (R Z7378 u16 16) u52 52),Z2155,Z2155⟩,Z3319⟩,⟨⟨(R u65 Z449 65),(R Z5050 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u30 Z1542 30) u62 62),(R Z6730 u64 64),(R (R u30 Z1542 30) u62 62),(R (R u30 Z1542 30) u62 62)⟩,⟨(R u109 Z2319 109),(R Z7596 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3708⟩,⟨⟨Z617,(R Z5272 u112 112),Z617,Z617⟩,⟨Z1782,(R Z6945 u64 64),Z1782,Z1782⟩,Z2575,Z4072⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4566,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1180 87),(R Z6010 u52 52),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2020,(R Z7296 u16 16),Z2020,Z2020⟩,(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩,⟨⟨Z331,Z4875,Z331,Z331⟩,⟨(R u91 Z1401 91),(R Z6402 u24 24),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u43 Z2218 43),Z7412,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3432⟩,⟨⟨Z488,(R (R Z5122 u78 78) u112 112),Z488,Z488⟩,⟨(R u91 Z1611 91),(R Z6805 u64 64),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u45 Z2338 45),(R Z7663 u24 24),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3774⟩,⟨⟨Z741,Z5610,Z741,Z741⟩,⟨Z1850,(R Z6980 u24 24),Z1850,Z1850⟩,(R u49 Z2693 49),(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4656 u112 112),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R (R Z1253 u84 84) u86 86) u120 120),Z6094,(R (R (R Z1253 u84 84) u86 86) u120 120),(R (R (R Z1253 u84 84) u86 86) u120 120)⟩,⟨(R u56 Z2052 56),(R (R Z7320 u16 16) u24 24),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u109 Z3151 109)⟩,⟨⟨Z360,(R Z4920 u78 78),Z360,Z360⟩,⟨(R u91 Z1442 91),(R Z6472 u24 24),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u107 Z2237 107),(R Z7443 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3512⟩,⟨⟨(R u107 Z542 107),(R Z5158 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1661,Z6870,Z1661,Z1661⟩,⟨(R u49 Z2496 49),(R Z7732 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3862⟩,⟨⟨Z811,Z5709,Z811,Z811⟩,⟨Z1886,(R Z7033 u64 64),Z1886,Z1886⟩,(R u126 Z2777 126),(R (R Z4172 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4432,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z934 u86 86),Z5760,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1959,(R (R Z7183 u16 16) u52 52),Z1959,Z1959⟩,(R (R u56 (R (R Z2865 u24 24) u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z237 65),(R Z4762 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1314 30),(R Z6242 u16 16),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2082,(R Z7349 u16 16),Z2082,Z2082⟩,Z3238⟩,⟨⟨Z396,Z5013,Z396,Z396⟩,⟨(R Z1517 u94 94),(R Z6677 u52 52),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2300 45),(R (R Z7560 u52 52) u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3641⟩,⟨⟨Z602,Z5246,Z602,Z602⟩,⟨Z1768,(R Z6926 u16 16),Z1768,Z1768⟩,(R u49 Z2530 49),Z4008⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4530,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u30 (R u22 Z1100 22) 30),(R Z5810 u112 112),(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z1986,(R Z7234 u24 24),Z1986,Z1986⟩,(R u126 Z2991 126)⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4851,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1348,(R (R Z6292 u16 16) u64 64),Z1348,Z1348⟩,⟨Z2177,(R Z7385 u16 16),Z2177,Z2177⟩,Z3326⟩,⟨⟨Z465,(R Z5064 u78 78),Z465,Z465⟩,⟨Z1582,(R Z6764 u16 16),Z1582,Z1582⟩,⟨(R u109 Z2323 109),Z7619,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3719⟩,⟨⟨(R u45 Z627 45),(R Z5293 u112 112),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u43 Z1793 43),(R Z6959 u24 24),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u113 Z2604 113),Z4081⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4588,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1184 87),Z6032,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2028,(R (R Z7302 u16 16) u52 52),Z2028,Z2028⟩,(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩,⟨⟨Z335,(R Z4889 u112 112),Z335,Z335⟩,⟨(R u91 Z1410 91),Z6418,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u43 Z2224 43),Z7419,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3437⟩,⟨⟨Z500,(R Z5140 u78 78),Z500,Z500⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z6819 u24 24),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7673 u24 24) u52 52),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3829⟩,⟨⟨(R Z749 u16 16),(R Z5620 u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1863 u52 52),(R Z7000 u64 64),(R Z1863 u52 52),(R Z1863 u52 52)⟩,(R u113 Z2714 113),(R Z4152 u78 78)⟩⟩,⟨⟨⟨Z176,Z4692,Z176,Z176⟩,⟨Z1279,Z6112,Z1279,Z1279⟩,⟨Z2056,(R (R Z7327 u16 16) u52 52),Z2056,Z2056⟩,(R u126 Z3195 126)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4929,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1466,(R (R Z6490 u24 24) u64 64),Z1466,Z1466⟩,⟨(R u107 Z2241 107),(R Z7474 u52 52),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3559⟩,⟨⟨(R u107 Z551 107),(R Z5165 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1671,(R Z6874 u52 52),Z1671,Z1671⟩,⟨(R u113 Z2508 113),(R (R Z7762 u52 52) u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3868⟩,⟨⟨(R (R Z827 u78 78) u112 112),Z5716,(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨Z1890,(R Z7055 u16 16),Z1890,Z1890⟩,(R u56 Z2790 56),(R Z4188 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4448,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z981 87),Z5767,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1966,(R (R Z7187 u16 16) u64 64),Z1966,Z1966⟩,Z2942⟩,⟨⟨Z249,Z4773,Z249,Z249⟩,⟨(R u30 Z1320 30),(R Z6254 u16 16),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R (R Z2099 u112 112) u120 120),(R (R Z7357 u16 16) u52 52),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,Z3260⟩,⟨⟨Z400,Z5020,Z400,Z400⟩,⟨(R u30 Z1522 30),(R Z6698 u64 64),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u45 Z2311 45),(R (R Z7573 u24 24) u52 52),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3661⟩,⟨⟨Z606,Z5261,Z606,Z606⟩,⟨Z1772,(R (R Z6931 u16 16) u64 64),Z1772,Z1772⟩,(R u113 Z2551 113),Z4026⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4551,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 (R u22 Z1113 22) 30),Z5827,(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨Z1991,(R Z7252 u52 52),Z1991,Z1991⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z305,Z4858,Z305,Z305⟩,⟨(R Z1355 u94 94),Z6328,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2203,(R (R (R Z7391 u16 16) u52 52) u64 64),Z2203,Z2203⟩,Z3339⟩,⟨⟨Z472,(R (R Z5068 u78 78) u112 112),Z472,Z472⟩,⟨(R u87 Z1600 87),(R (R Z6774 u16 16) u52 52),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2327 109),(R Z7629 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3758⟩,⟨⟨(R u109 Z659 109),Z5599,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1819 107),(R Z6966 u52 52),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2617 113),Z4092⟩⟩,⟨⟨⟨Z141,(R Z4604 u112 112),Z141,Z141⟩,⟨(R u87 Z1188 87),Z6050,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2043,(R (R Z7306 u16 16) u64 64),Z2043,Z2043⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R u87 Z342 87),(R Z4908 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u60 Z1426 60),(R Z6430 u52 52),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u107 Z2228 107),(R Z7427 u24 24),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3460⟩,⟨⟨(R Z507 u78 78),(R Z5147 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1625,(R (R Z6828 u24 24) u64 64),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7679 u24 24) u52 52),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3847⟩,⟨⟨Z758,Z5631,Z758,Z758⟩,⟨Z1873,(R Z7022 u52 52),Z1873,Z1873⟩,(R u113 Z2725 113),(R Z4160 u78 78)⟩⟩,⟨⟨⟨Z185,Z4740,Z185,Z185⟩,⟨Z1286,(R Z6168 u64 64),Z1286,Z1286⟩,⟨Z2060,(R (R Z7332 u16 16) u24 24),Z2060,Z2060⟩,(R u126 Z3205 126)⟩,⟨⟨Z382,Z4983,Z382,Z382⟩,⟨(R u30 Z1471 30),(R Z6566 u64 64),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2246 43),(R Z7480 u52 52),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3610⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z5172 u78 78),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R Z1675 u94 94),(R Z6901 u16 16),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2512 113),Z7819,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3882⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5724,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u45 Z1905 45),(R Z7081 u64 64),(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2827,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4236 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,(R Z5738 u112 112),Z883,Z883⟩,⟨(R u109 Z1930 109),(R Z7116 u24 24),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u87 Z2832 87)⟩,⟨⟨(R u65 Z221 65),(R Z4751 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1305,Z6226,Z1305,Z1305⟩,⟨(R u56 Z2065 56),(R (R (R Z7338 u16 16) u24 24) u52 52),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z389,Z5002,Z389,Z389⟩,⟨Z1507,Z6638,Z1507,Z1507⟩,⟨(R u43 Z2251 43),(R (R Z7507 u24 24) u52 52),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3618⟩,⟨⟨(R Z587 u16 16),(R (R Z5186 u78 78) u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6916 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),(R Z7839 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4468,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z1003 20),Z5778,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1975,(R Z7201 u64 64),Z1975,Z1975⟩,(R u60 Z2961 60)⟩,⟨⟨(R u22 Z267 22),Z4828,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1335,(R Z6272 u16 16),Z1335,Z1335⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7372 u16 16) u52 52),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R (R Z3315 u112 112) u120 120) u124 124)⟩,⟨⟨(R u1 Z414 1),(R Z5037 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1531 30),(R Z6719 u24 24),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u109 Z2316 109),Z7586,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3684⟩,⟨⟨Z614,Z5269,Z614,Z614⟩,⟨Z1779,Z6940,Z1779,Z1779⟩,(R u113 Z2556 113),Z4056⟩⟩,⟨⟨⟨Z88,Z4560,Z88,Z88⟩,⟨(R u87 Z1177 87),(R Z5968 u16 16),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2006,(R Z7293 u16 16),Z2006,Z2006⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨Z328,(R Z4863 u112 112),Z328,Z328⟩,⟨(R u91 Z1388 91),(R Z6356 u24 24),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u43 Z2213 43),(R Z7399 u24 24),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3412⟩,⟨⟨Z480,(R Z5119 u78 78),Z480,Z480⟩,⟨(R u87 Z1606 87),(R Z6792 u64 64),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2333 45),(R (R Z7647 u24 24) u52 52),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3763⟩,⟨⟨(R u30 Z688 30),Z5607,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1837,(R Z6976 u24 24),Z1837,Z1837⟩,(R (R Z2678 u84 84) u124 124),Z4120⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4632 u112 112),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u87 Z1199 87),Z6078,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2049,(R Z7316 u16 16),Z2049,Z2049⟩,(R u109 Z3145 109)⟩,⟨⟨Z353,(R Z4914 u78 78),Z353,Z353⟩,⟨(R u60 Z1432 60),(R Z6448 u64 64),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2234 107),(R (R Z7433 u24 24) u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3498⟩,⟨⟨(R u43 Z519 43),(R (R Z5152 u78 78) u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1658,Z6857,Z1658,Z1658⟩,⟨(R (R Z2458 u16 16) u64 64),Z7693,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3859⟩,⟨⟨Z776,Z5642,Z776,Z776⟩,⟨Z1883,(R Z7028 u52 52),Z1883,Z1883⟩,(R u56 (R u22 Z2747 22) 56),(R Z4167 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4427,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z931 u84 84) u86 86),Z5754,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1950,(R (R Z7176 u16 16) u24 24),Z1950,Z1950⟩,(R (R u56 (R Z2861 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z231 65),(R Z4759 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1311,(R Z6236 u16 16),Z1311,Z1311⟩,⟨(R u56 Z2069 56),(R (R (R Z7342 u16 16) u24 24) u64 64),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R Z3235 u64 64)⟩,⟨⟨Z393,Z5006,Z393,Z393⟩,⟨(R Z1514 u94 94),Z6664,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2277 107),(R Z7552 u52 52),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3633⟩,⟨⟨Z592,Z5240,Z592,Z592⟩,⟨Z1754,(R (R Z6920 u16 16) u24 24),Z1754,Z1754⟩,(R u113 Z2521 113),Z4005⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4520,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1082 87),(R Z5797 u112 112),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1982,Z7225,Z1982,Z1982⟩,(R u126 Z2979 126)⟩,⟨⟨(R Z295 u78 78),Z4837,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1342,(R Z6280 u16 16),Z1342,Z1342⟩,⟨Z2169,(R Z7379 u16 16),Z2169,Z2169⟩,Z3321⟩,⟨⟨Z455,(R Z5060 u78 78),Z455,Z455⟩,⟨Z1572,(R Z6736 u24 24),Z1572,Z1572⟩,⟨(R u109 Z2320 109),(R Z7611 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3710⟩,⟨⟨Z618,Z5276,Z618,Z618⟩,⟨Z1784,(R Z6947 u24 24),Z1784,Z1784⟩,(R u49 Z2588 49),Z4077⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4568,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1181 87),(R Z6012 u52 52),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2021,(R Z7297 u16 16),Z2021,Z2021⟩,(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩,⟨⟨(R u87 Z332 87),Z4876,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u91 Z1407 91),(R Z6404 u24 24),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u43 Z2221 43),Z7413,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3433⟩,⟨⟨Z489,(R Z5126 u78 78),Z489,Z489⟩,⟨(R u87 Z1612 87),(R Z6806 u24 24),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2360 109),(R (R Z7668 u24 24) u52 52),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3823⟩,⟨⟨(R Z746 u16 16),Z5611,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1858 u52 52),(R (R Z6981 u24 24) u64 64),(R Z1858 u52 52),(R Z1858 u52 52)⟩,(R u113 Z2708 113),(R Z4146 u78 78)⟩⟩,⟨⟨⟨Z163,Z4672,Z163,Z163⟩,⟨(R Z1275 u27 27),(R Z6098 u64 64),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2053,(R Z7322 u16 16),Z2053,Z2053⟩,(R u126 Z3185 126)⟩,⟨⟨Z366,Z4924,Z366,Z366⟩,⟨(R u91 Z1445 91),(R (R Z6476 u24 24) u52 52),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u107 Z2238 107),Z7451,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3522⟩,⟨⟨(R u107 Z545 107),(R Z5159 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1668,Z6871,Z1668,Z1668⟩,⟨(R u49 Z2505 49),(R Z7749 u52 52),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3863⟩,⟨⟨Z820,Z5710,Z820,Z820⟩,⟨Z1887,(R Z7036 u64 64),Z1887,Z1887⟩,(R (R Z2783 u86 86) u120 120),(R Z4185 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4436,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z962 u23 23) u27 27),Z5761,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1962,(R Z7184 u16 16),Z1962,Z1962⟩,(R (R u56 (R (R Z2866 u24 24) u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z239 65),(R (R Z4763 u78 78) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1317,(R Z6244 u16 16),Z1317,Z1317⟩,⟨Z2088,(R Z7351 u16 16),Z2088,Z2088⟩,Z3239⟩,⟨⟨Z397,Z5014,Z397,Z397⟩,⟨Z1518,(R Z6682 u52 52),Z1518,Z1518⟩,⟨(R u45 Z2301 45),(R Z7568 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3654⟩,⟨⟨Z603,Z5258,Z603,Z603⟩,⟨Z1769,(R (R Z6927 u16 16) u52 52),Z1769,Z1769⟩,(R u49 Z2532 49),Z4010⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4532,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u30 (R u22 Z1103 22) 30),Z5817,(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨Z1988,Z7238,Z1988,Z1988⟩,(R Z2996 u124 124)⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4852,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1349,Z6298,Z1349,Z1349⟩,⟨Z2178,(R (R Z7387 u16 16) u64 64),Z2178,Z2178⟩,Z3327⟩,⟨⟨Z466,(R Z5065 u78 78),Z466,Z466⟩,⟨Z1588,(R (R Z6767 u16 16) u24 24),Z1588,Z1588⟩,⟨(R u109 Z2324 109),(R Z7622 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3733⟩,⟨⟨(R u45 Z628 45),(R Z5298 u112 112),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u43 Z1801 43),Z6960,(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u113 Z2605 113),Z4082⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4592,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1185 87),Z6034,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2034,(R Z7303 u16 16),Z2034,Z2034⟩,Z3105⟩,⟨⟨(R u87 Z336 87),Z4893,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u91 Z1411 91),Z6422,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u43 Z2225 43),(R Z7422 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3439⟩,⟨⟨Z501,(R Z5141 u78 78),Z501,Z501⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z6823 u24 24),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7674 u24 24),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3830⟩,⟨⟨Z752,Z5624,Z752,Z752⟩,⟨Z1864,Z7016,Z1864,Z1864⟩,(R u113 Z2718 113),(R Z4154 u78 78)⟩⟩,⟨⟨⟨Z178,(R Z4708 u112 112),Z178,Z178⟩,⟨(R u91 Z1281 91),Z6118,(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u56 Z2057 56),(R Z7328 u16 16),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u126 Z3196 126)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4980,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u30 Z1467 30),(R (R Z6492 u24 24) u64 64),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2243 43),Z7475,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3561⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z5166 u78 78),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R Z1672 u94 94),(R Z6875 u52 52),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2509 113),Z7764,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3875⟩,⟨⟨(R (R Z829 u78 78) u112 112),Z5718,(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨(R u45 Z1892 45),(R (R Z7056 u16 16) u24 24),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u56 Z2792 56),Z4204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4452 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z982 91),Z5768,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1967,(R Z7190 u24 24),Z1967,Z1967⟩,Z2946⟩,⟨⟨Z258,Z4774,Z258,Z258⟩,⟨Z1323,(R Z6256 u16 16),Z1323,Z1323⟩,⟨(R (R Z2100 u112 112) u120 120),(R Z7358 u16 16),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,Z3261⟩,⟨⟨Z401,Z5023,Z401,Z401⟩,⟨(R u30 (R u22 Z1524 22) 30),(R Z6700 u64 64),(R u30 (R u22 Z1524 22) 30),(R u30 (R u22 Z1524 22) 30)⟩,⟨(R u45 Z2312 45),(R Z7574 u24 24),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3672⟩,⟨⟨Z609,Z5262,Z609,Z609⟩,⟨Z1774,Z6933,Z1774,Z1774⟩,(R u113 Z2552 113),Z4028⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4552,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1114 22),(R Z5838 u112 112),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1992,Z7253,Z1992,Z1992⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z309,Z4859,Z309,Z309⟩,⟨(R Z1356 u94 94),(R Z6332 u52 52),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2204,(R Z7393 u16 16),Z2204,Z2204⟩,Z3351⟩,⟨⟨Z473,(R Z5072 u78 78),Z473,Z473⟩,⟨Z1601,(R Z6775 u16 16),Z1601,Z1601⟩,⟨(R u109 Z2328 109),(R Z7632 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3759⟩,⟨⟨(R u109 Z660 109),Z5600,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u107 Z1827 107),Z6967,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2626,Z4096⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4620,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u87 Z1189 87),(R Z6054 u24 24),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2044,(R (R Z7308 u16 16) u24 24),Z2044,Z2044⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u87 Z343 87),(R Z4910 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6438,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u107 Z2229 107),(R Z7428 u24 24),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3463⟩,⟨⟨(R Z508 u78 78),(R Z5148 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 Z1626 30),Z6833,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7681 u24 24) u52 52) u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3848⟩,⟨⟨Z772,Z5632,Z772,Z772⟩,⟨Z1875,Z7023,Z1875,Z1875⟩,(R u113 Z2726 113),(R Z4162 u78 78)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4741,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1287,(R Z6170 u16 16),Z1287,Z1287⟩,⟨(R u56 Z2061 56),(R (R Z7333 u16 16) u24 24),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u126 (R Z3206 u94 94) 126)⟩,⟨⟨Z383,Z4984,Z383,Z383⟩,⟨Z1503,(R Z6568 u64 64),Z1503,Z1503⟩,⟨(R u43 Z2247 43),(R (R Z7482 u52 52) u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3612⟩,⟨⟨Z565,(R (R Z5173 u78 78) u112 112),Z565,Z565⟩,⟨(R Z1677 u94 94),(R Z6905 u24 24),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2513 113),(R Z7822 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3883⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5726,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1913,(R Z7111 u24 24),Z1913,Z1913⟩,(R u87 Z2828 87),Z4216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4252,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 (R u20 Z894 20) 22),Z5742,(R u22 (R u20 Z894 20) 22),(R u22 (R u20 Z894 20) 22)⟩,⟨(R u109 Z1931 109),(R (R Z7117 u24 24) u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u87 Z2833 87)⟩,⟨⟨(R u65 Z225 65),(R Z4755 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1307,(R Z6230 u64 64),Z1307,Z1307⟩,⟨(R u56 Z2066 56),(R (R Z7339 u16 16) u24 24),(R u56 Z2066 56),(R u56 Z2066 56)⟩,Z3211⟩,⟨⟨Z390,Z5003,Z390,Z390⟩,⟨Z1509,(R Z6650 u64 64),Z1509,Z1509⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z7511 u24 24) u64 64),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3619⟩,⟨⟨(R Z588 u16 16),Z5236,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6917 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),(R Z7841 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4514,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u20 Z1014 20) u24 24) u52 52),(R Z5782 u112 112),(R (R (R u20 Z1014 20) u24 24) u52 52),(R (R (R u20 Z1014 20) u24 24) u52 52)⟩,⟨Z1976,(R Z7215 u24 24),Z1976,Z1976⟩,(R u60 Z2962 60)⟩,⟨⟨Z277,Z4830,Z277,Z277⟩,⟨Z1336,(R (R Z6274 u16 16) u52 52),Z1336,Z1336⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7376 u16 16) u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3317⟩,⟨⟨(R u65 Z437 65),(R Z5042 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 (R u22 Z1533 22) 30),Z6725,(R u30 (R u22 Z1533 22) 30),(R u30 (R u22 Z1533 22) 30)⟩,⟨(R u109 Z2317 109),(R Z7587 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3686⟩,⟨⟨Z615,Z5270,Z615,Z615⟩,⟨Z1780,(R Z6941 u52 52),Z1780,Z1780⟩,(R u113 Z2557 113),Z4069⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4564,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1178 87),Z5978,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2017,(R Z7294 u16 16),Z2017,Z2017⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨(R u87 Z329 87),Z4867,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u91 Z1389 91),(R Z6384 u52 52),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u43 Z2214 43),(R Z7410 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3417⟩,⟨⟨Z484,(R Z5120 u78 78),Z484,Z484⟩,⟨(R u91 (R u87 Z1609 87) 91),Z6800,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u45 Z2334 45),(R Z7648 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3764⟩,⟨⟨(R Z693 u16 16),Z5608,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1838,(R (R Z6977 u24 24) u52 52),Z1838,Z1838⟩,(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z4124 u78 78)⟩⟩,⟨⟨⟨Z159,Z4648,Z159,Z159⟩,⟨(R u87 Z1200 87),Z6080,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2050,(R Z7317 u16 16),Z2050,Z2050⟩,(R u109 Z3147 109)⟩,⟨⟨Z354,(R Z4915 u78 78),Z354,Z354⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z6456 u24 24),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u107 Z2235 107),Z7434,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3500⟩,⟨⟨(R u43 Z525 43),(R Z5156 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1659,Z6863,Z1659,Z1659⟩,⟨(R (R Z2459 u16 16) u64 64),Z7695,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3860⟩,⟨⟨Z808,(R Z5646 u112 112),Z808,Z808⟩,⟨Z1884,(R Z7029 u52 52),Z1884,Z1884⟩,(R u56 (R u22 Z2750 22) 56),(R Z4168 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4428,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z932 u84 84) u86 86),Z5755,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1955,(R Z7177 u16 16),Z1955,Z1955⟩,(R (R u56 (R (R Z2862 u24 24) u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z232 65),(R Z4760 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1312 30),(R Z6238 u16 16),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2076,(R Z7343 u16 16),Z2076,Z2076⟩,(R Z3236 u64 64)⟩,⟨⟨Z394,Z5011,Z394,Z394⟩,⟨(R Z1515 u94 94),(R Z6672 u64 64),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7557 u52 52),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3637⟩,⟨⟨Z596,Z5241,Z596,Z596⟩,⟨Z1755,(R Z6922 u16 16),Z1755,Z1755⟩,Z2522,Z4006⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4524,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1083 87),(R Z5802 u112 112),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1983,(R Z7226 u64 64),Z1983,Z1983⟩,(R u126 Z2989 126)⟩,⟨⟨(R Z296 u86 86),Z4849,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1343,(R Z6284 u16 16),Z1343,Z1343⟩,⟨Z2175,(R (R Z7383 u16 16) u52 52),Z2175,Z2175⟩,Z3324⟩,⟨⟨Z459,(R Z5062 u78 78),Z459,Z459⟩,⟨Z1575,Z6742,Z1575,Z1575⟩,⟨(R u109 Z2321 109),(R Z7617 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3712⟩,⟨⟨(R u45 Z622 45),Z5279,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u43 Z1789 43),(R Z6954 u52 52),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2602 113),Z4079⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4570 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1182 87),(R Z6026 u64 64),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2022,(R Z7300 u16 16),Z2022,Z2022⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z333,(R Z4878 u112 112),Z333,Z333⟩,⟨(R u91 Z1408 91),Z6406,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u43 Z2222 43),Z7417,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3434⟩,⟨⟨Z495,(R Z5138 u78 78),Z495,Z495⟩,⟨(R u87 Z1613 87),Z6812,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7669 u24 24),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3826⟩,⟨⟨(R Z747 u16 16),(R Z5612 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1861 u52 52),(R Z6987 u52 52),(R Z1861 u52 52),(R Z1861 u52 52)⟩,(R u113 Z2712 113),(R Z4148 u78 78)⟩⟩,⟨⟨⟨Z172,(R Z4674 u112 112),Z172,Z172⟩,⟨(R Z1276 u27 27),(R Z6100 u64 64),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2054,(R Z7325 u16 16),Z2054,Z2054⟩,(R u126 Z3186 126)⟩,⟨⟨(R Z375 u16 16),Z4926,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1451,(R Z6478 u24 24),Z1451,Z1451⟩,⟨(R u107 Z2239 107),(R Z7452 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3553⟩,⟨⟨(R u107 Z547 107),(R (R Z5160 u78 78) u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1669,Z6872,Z1669,Z1669⟩,⟨(R u113 Z2506 113),(R Z7759 u52 52),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3864⟩,⟨⟨(R (R Z825 u78 78) u112 112),Z5711,(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1888,(R Z7041 u24 24),Z1888,Z1888⟩,Z2787,(R Z4186 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4440,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 (R u87 Z979 87) 91),Z5762,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1964,(R Z7185 u16 16),Z1964,Z1964⟩,(R u49 Z2902 49)⟩,⟨⟨Z244,(R Z4767 u78 78),Z244,Z244⟩,⟨(R u30 Z1318 30),(R (R Z6246 u16 16) u24 24),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R (R Z2096 u112 112) u120 120),(R Z7354 u16 16),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,Z3246⟩,⟨⟨Z398,Z5015,Z398,Z398⟩,⟨(R u30 Z1520 30),(R (R Z6686 u52 52) u64 64),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u45 Z2309 45),(R Z7571 u24 24),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3656⟩,⟨⟨Z604,Z5259,Z604,Z604⟩,⟨Z1770,(R Z6928 u16 16),Z1770,Z1770⟩,(R u113 Z2549 113),Z4012⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4536 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 (R u22 Z1104 22) 30),(R Z5818 u112 112),(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨Z1989,Z7244,Z1989,Z1989⟩,Z2999⟩,⟨⟨Z300,Z4853,Z300,Z300⟩,⟨Z1353,(R Z6302 u24 24),Z1353,Z1353⟩,⟨Z2201,(R (R Z7388 u16 16) u52 52),Z2201,Z2201⟩,Z3328⟩,⟨⟨Z470,(R Z5066 u78 78),Z470,Z470⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z6769 u16 16),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u109 Z2325 109),(R Z7623 u52 52),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3735⟩,⟨⟨(R u45 Z634 45),Z5302,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u107 Z1815 107),Z6961,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2613 113),Z4083⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4596,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1186 87),(R Z6038 u16 16),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2038,(R Z7304 u16 16),Z2038,Z2038⟩,(R u45 Z3119 45)⟩,⟨⟨(R u87 Z340 87),(R Z4897 u112 112),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u91 Z1412 91),Z6426,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u107 Z2226 107),(R Z7424 u24 24),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3452⟩,⟨⟨Z505,(R Z5142 u78 78),Z505,Z505⟩,⟨(R u91 Z1617 91),(R (R Z6824 u24 24) u52 52),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7677 u24 24) u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3831⟩,⟨⟨Z753,Z5626,Z753,Z753⟩,⟨Z1866,(R Z7017 u52 52),Z1866,Z1866⟩,(R u113 Z2719 113),(R Z4156 u78 78)⟩⟩,⟨⟨⟨Z180,(R Z4733 u78 78),Z180,Z180⟩,⟨(R u91 Z1283 91),Z6120,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2058,(R Z7330 u16 16),Z2058,Z2058⟩,(R u126 Z3198 126)⟩,⟨⟨Z380,Z4981,Z380,Z380⟩,⟨(R u30 Z1468 30),(R Z6532 u64 64),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2244 43),(R Z7478 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3598⟩,⟨⟨(R u107 Z556 107),(R (R Z5167 u78 78) u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1673 u94 94),(R (R Z6877 u52 52) u64 64),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2510 113),(R Z7816 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3880⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5719,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 Z1898 45),(R (R Z7063 u16 16) u52 52),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u56 Z2793 56),Z4209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4465,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z991 20),(R Z5769 u112 112),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1969,Z7191,Z1969,Z1969⟩,(R u60 Z2949 60)⟩,⟨⟨(R u22 Z261 22),Z4778,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u30 Z1324 30),(R Z6264 u16 16),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R (R Z2101 u112 112) u120 120),(R Z7359 u16 16),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,Z3262⟩,⟨⟨Z402,(R Z5024 u112 112),Z402,Z402⟩,⟨(R u30 Z1525 30),(R Z6708 u64 64),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u109 Z2313 109),(R Z7576 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3677⟩,⟨⟨Z610,(R Z5263 u112 112),Z610,Z610⟩,⟨Z1775,(R Z6934 u24 24),Z1775,Z1775⟩,(R u113 Z2553 113),(R Z4032 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4554,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 (R u22 Z1115 22) 30),(R Z5846 u112 112),(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨Z1993,Z7255,Z1993,Z1993⟩,(R u107 Z3037 107)⟩,⟨⟨Z315,Z4860,Z315,Z315⟩,⟨(R Z1358 u94 94),(R Z6346 u64 64),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2205,(R (R Z7394 u16 16) u64 64),Z2205,Z2205⟩,Z3384⟩,⟨⟨Z475,(R Z5116 u78 78),Z475,Z475⟩,⟨(R u91 (R u87 Z1603 87) 91),(R (R Z6778 u16 16) u64 64),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨Z2329,(R Z7639 u24 24),Z2329,Z2329⟩,Z3760⟩,⟨⟨(R u109 Z663 109),Z5601,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u107 Z1828 107),(R Z6970 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R (R Z2675 u120 120) u124 124),Z4098⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4624,(R u20 Z151 20),(R u20 Z151 20)⟩,⟨(R u87 Z1190 87),(R Z6056 u24 24),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2046,(R Z7310 u16 16),Z2046,Z2046⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z344,(R Z4911 u78 78),Z344,Z344⟩,⟨(R u60 Z1429 60),Z6440,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u107 Z2230 107),(R (R Z7429 u24 24) u52 52),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3464⟩,⟨⟨(R Z510 u78 78),(R Z5149 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z6842,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7683 u24 24),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3849⟩,⟨⟨Z773,(R Z5633 u112 112),Z773,Z773⟩,⟨Z1877,Z7025,Z1877,Z1877⟩,Z2731,(R Z4164 u78 78)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4744,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u91 Z1292 91),(R Z6172 u16 16),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2062,(R (R Z7335 u16 16) u24 24),Z2062,Z2062⟩,(R u126 (R Z3207 u94 94) 126)⟩,⟨⟨Z385,Z4985,Z385,Z385⟩,⟨Z1504,(R Z6628 u64 64),Z1504,Z1504⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7485 u64 64),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3613⟩,⟨⟨Z573,(R Z5177 u78 78),Z573,Z573⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6911,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z7826 u52 52) u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3884⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5732,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1918 109),(R Z7112 u24 24),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u87 Z2829 87),Z4218⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28204 ok28204)
