import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s23486 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 8264825971336519286800) (lf 90119) (lf 90119)) (node (lf 57727112224777) (lf 1004392885984198664) (lf 57727112224777) (lf 57727112224777)) (lf 729111) (lf 3473689)) (node (node (lf 110512261177481) (lf 711652312329994264) (lf 110512261177481) (lf 110512261177481)) (node (lf 16443187349) (lf 1099008066416705644) (lf 16443187349) (lf 16443187349)) (lf 15101305037) (lf 3457359)) (node (node (lf 88520417992841) (lf 954876376337989660) (lf 88520417992841) (lf 88520417992841)) (node (lf 125908377247941) (lf 9002947933666353479692) (lf 125908377247941) (lf 125908377247941)) (lf 15638257831) (lf 139651063988259)) (node (node (lf 10671579283) (lf 112155286831148) (lf 10671579283) (lf 10671579283)) (node (lf 8707854109071898083468) (lf 1062942977795948586) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7852564565) (lf 86869740642334))) (node (node (node (lf 1409359877) (lf 7822131135164449013776) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 936825693877698572) (lf 1400875) (lf 1400875)) (lf 9076798002143725928598) (lf 3195173)) (node (node (lf 13624270987) (lf 1008889885857677336) (lf 13624270987) (lf 13624270987)) (node (lf 532537) (lf 140748226887688) (lf 532537) (lf 532537)) (lf 1585320401457315920) (lf 3318163)) (node (node (lf 15944596496389) (lf 9371702681051725103134) (lf 15944596496389) (lf 15944596496389)) (node (lf 13490512007) (lf 855774099891798052) (lf 13490512007) (lf 13490512007)) (lf 7315742763) (lf 1144003925214478352)) (node (node (lf 10551960982613777367054) (lf 1144027563506122796) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 53331750412365) (lf 8523849851) (lf 13087244332))) (node (node (node (lf 13221666949) (lf 900799095143661584) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 122608298491966) (lf 59926403915789) (lf 59926403915789)) (lf 15101272217) (lf 3195187)) (node (node (lf 918813498284261508) (lf 900806791724777500) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1126004372394033306) (lf 8781587002582412951560) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 106994141370981130044981282) (lf 3244397)) (node (node (lf 204823) (lf 8265042151815214858270) (lf 204823) (lf 204823)) (node (lf 8560262142083443769540) (lf 107762877497392) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1957999) (lf 107212987154460)) (node (node (lf 123156108083344) (lf 1144026463994478656) (lf 123156108083344) (lf 123156108083344)) (lf 15101206735) (lf 2089087) (lf 13087244352))) (node (node (node (lf 22541666230281) (lf 9371954874934276915216) (lf 22541666230281) (lf 22541666230281)) (node (lf 35737416605713) (lf 122606955397162) (lf 35737416605713) (lf 35737416605713)) (lf 2056395) (lf 3293509)) (node (node (lf 10671480967) (lf 139646432804892) (lf 10671480967) (lf 10671480967)) (node (lf 581699) (lf 6272631652368769122316) (lf 581699) (lf 581699)) (lf 7852564517) (lf 3187075)) (node (node (lf 10330573028832560971784) (lf 927833887449907240) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 59928551710789) (lf 140750643003460) (lf 59928551710789) (lf 59928551710789)) (lf 17248919761) (lf 139646432731164)) (node (node (lf 1026913085091496068) (lf 9371900862525073948744) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1745107) (lf 3285391) (lf 1008919579315667022)))) (node (node (node (node (lf 1335429) (lf 756683904920027152) (lf 1335429) (lf 1335429)) (node (lf 101716168335525) (lf 1004407179635572744) (lf 101716168335525) (lf 101716168335525)) (lf 1827033) (lf 3391773)) (node (node (lf 7379454313395251101828) (lf 7379454317788934766616) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16443023509) (lf 7674476113383164837896) (lf 16443023509) (lf 16443023509)) (lf 778319) (lf 3473749)) (node (node (lf 720655664502898824) (lf 1008922871206674460) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7822338331541218279556) (lf 1098966279539032078) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7047274537) (lf 79169132453904)) (node (node (lf 1269899) (lf 8322023468) (lf 1269899) (lf 1269899)) (node (lf 100949364644900102929465414) (lf 1153025970560024632) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 134706416615636) (lf 4295327779))) (node (node (node (lf 2483134469) (lf 756683905188560912) (lf 2483134469) (lf 2483134469)) (node (lf 10994736873683535806474) (lf 122605076348942) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 729173) (lf 3162407)) (node (node (lf 15944059559947) (lf 9371846792941266337816) (lf 15944059559947) (lf 15944059559947)) (node (lf 4362543145) (lf 747672308155727880) (lf 4362543145) (lf 4362543145)) (lf 123709622460577) (lf 3490145)) (node (node (lf 10182981044251920580612) (lf 927828389891768350) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 44535120453701) (lf 765703206855852070) (lf 44535120453701) (lf 44535120453701)) (lf 16040943819) (lf 83567178965016)) (node (node (lf 8191075032088930599054) (lf 123153624596524) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 53331750412305) (lf 8523833451) (lf 112161125400640))) (node (node (node (lf 2617319431) (lf 1008885487811166224) (lf 2617319431) (lf 2617319431)) (node (lf 12819193999) (lf 17181179987) (lf 12819193999) (lf 12819193999)) (lf 761883) (lf 3359031)) (node (node (lf 1171471) (lf 1008893184392282140) (lf 1171471) (lf 1171471)) (node (lf 69823350956063) (lf 738678309214519308) (lf 69823350956063) (lf 69823350956063)) (lf 1892547) (lf 3482023)) (node (node (lf 10268893331) (lf 918821193724297246) (lf 10268893331) (lf 10268893331)) (node (lf 8560262142083443769480) (lf 134151156957232) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1958123) (lf 4496818204)) (node (node (lf 417827) (lf 1144027563506122816) (lf 417827) (lf 417827)) (lf 14027432137) (lf 141304358985975) (lf 918844288233209928))) (node (node (node (lf 79790579942186610048679940) (lf 83567178907672) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1369129474381381648) (lf 122608297689136) (lf 1369129474381381648) (lf 1369129474381381648)) (lf 1810525) (lf 3408201)) (node (node (lf 7600770206283894702214) (lf 116553870213148) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1663171) (lf 765688905688498188) (lf 1663171) (lf 1663171)) (lf 15638241445) (lf 3416479)) (node (node (lf 6789122479188201341064) (lf 1144006672784916520) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 100344237589254090412032012) (lf 140753058922600) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 130857723298000) (lf 878294296917508126)) (node (node (lf 1035920284480454790) (lf 8265096220299510841420) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1744981) (lf 3350935) (lf 116561319788628)))) (node (node (node (node (lf 1335431) (lf 918813493921284112) (lf 1335431) (lf 1335431)) (node (lf 101716168319113) (lf 140752454746120) (lf 101716168319113) (lf 101716168319113)) (lf 2023635) (lf 3522845)) (node (node (lf 2885787659) (lf 954846689523761176) (lf 2885787659) (lf 2885787659)) (node (lf 4228325399) (lf 765699906710355976) (lf 4228325399) (lf 4228325399)) (lf 1827023) (lf 3408215)) (node (node (lf 936836693155233928) (lf 1144037459110920220) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1630279) (lf 765699907515662356) (lf 1630279) (lf 1630279)) (lf 13282128667113555558440) (lf 900827137522073616)) (node (node (lf 1279072873654468628) (lf 109959484866604) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 131405532717199) (lf 1153051260938453072) (lf 131405532717199) (lf 131405532717199)) (lf 7852597305) (lf 112163272884268))) (node (node (node (lf 9463472261) (lf 8264898028930557345808) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 122606553661476) (lf 26941055131661) (lf 26941055131661)) (lf 6510288921) (lf 3195179)) (node (node (lf 24740957921293) (lf 8265096191712208519192) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416516248) (lf 7674647250169005228040) (lf 12416516248) (lf 12416516248)) (lf 8302034753247350751392) (lf 3195235)) (node (node (lf 14295408787) (lf 1144001175226777630) (lf 14295408787) (lf 14295408787)) (node (lf 57729796874309) (lf 801734202898137130) (lf 57729796874309) (lf 57729796874309)) (lf 68726792478797) (lf 900827138058944536)) (node (node (lf 8191210140077751713934) (lf 954873077803057216) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 53331750363153) (lf 2056427) (lf 116559171977280))) (node (node (node (lf 9597689991) (lf 900799098633388048) (lf 9597689991) (lf 9597689991)) (node (lf 16040386703) (lf 1004396186398179364) (lf 16040386703) (lf 16040386703)) (lf 679963) (lf 3375425)) (node (node (lf 87420906365063) (lf 92363272028188) (lf 87420906365063) (lf 87420906365063)) (node (lf 17114325151) (lf 855771899526365196) (lf 17114325151) (lf 17114325151)) (lf 8929278100447367282850) (lf 3252619)) (node (node (lf 10671546503) (lf 954849990743326750) (lf 10671546503) (lf 10671546503)) (node (lf 5167996939) (lf 855785095008075832) (lf 5167996939) (lf 5167996939)) (lf 2089199) (lf 113262784528412)) (node (node (lf 1466531) (lf 123153624596544) (lf 1466531) (lf 1466531)) (lf 14027432081) (lf 9445881518900173848766) (lf 1144024269602144328))) (node (node (node (lf 92919001325703) (lf 1008889885857382424) (lf 92919001325703) (lf 92919001325703)) (node (lf 1990835) (lf 936849883133509688) (lf 1990835) (lf 1990835)) (lf 6510321693) (lf 3539273)) (node (node (lf 44533509398541) (lf 918844280247222300) (lf 44533509398541) (lf 44533509398541)) (node (lf 97926681079912863791333380) (lf 1062926485121531916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443547845) (lf 3539325)) (node (node (lf 7969822190145161576584) (lf 1008898681950699560) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 130305886871693) (lf 8707628904894762926116) (lf 130305886871693) (lf 130305886871693)) (lf 7852679219) (lf 900827138461597726)) (node (node (lf 57727112241189) (lf 1144026463994871884) (lf 57727112241189) (lf 57727112241189)) (lf 102762974726248130400632852) (lf 3457297) (lf 1144037461594194016)))) (node (node (node (node (lf 1597587) (lf 1143993478645252112) (lf 1597587) (lf 1597587)) (node (lf 1044936279962468516) (lf 1004396184787566604) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1826967) (lf 3473695)) (node (node (lf 11476770955) (lf 900803493190172696) (lf 11476770955) (lf 11476770955)) (node (lf 1396149973103722518) (lf 1044923083607834632) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 12986944728738600517712) (lf 3539287)) (node (node (lf 7748434236364146507923) (lf 7527028273677414498334) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5302181895) (lf 140748226986004) (lf 5302181895) (lf 5302181895)) (lf 128108474212521) (lf 954842291477438480)) (node (node (lf 1302559) (lf 112158508154924) (lf 1302559) (lf 1302559)) (lf 8781650092566125265038) (lf 1693417238545760312) (lf 123158389325868))) (node (node (node (lf 10000375941) (lf 900799095143497744) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964941) (lf 122607493185586) (lf 59926403964941) (lf 59926403964941)) (lf 15101272277) (lf 3211569)) (node (node (lf 42334217805837) (lf 1143997876692549656) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466523) (lf 7674728314962298044424) (lf 1466523) (lf 1466523)) (lf 843877) (lf 3178857)) (node (node (lf 14295408773) (lf 954849988058808350) (lf 14295408773) (lf 14295408773)) (node (lf 99135164195684672269221896) (lf 1062942981286101034) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 13429720636300764741676) (lf 107212585271320)) (node (node (lf 123705863905425) (lf 927853678659469376) (lf 123705863905425) (lf 123705863905425)) (lf 114912858316945) (lf 1711436586065756252) (lf 123156241842240))) (node (node (node (lf 1122313) (lf 8265096187314162008080) (lf 1122313) (lf 1122313)) (node (lf 130854635782286) (lf 140752454975524) (lf 130854635782286) (lf 130854635782286)) (lf 104576584825608356753915930) (lf 3506497)) (node (node (lf 113810124972175) (lf 113254932512796) (lf 113810124972175) (lf 113810124972175)) (node (lf 175926223028272) (lf 1062937482385784844) (lf 175926223028272) (lf 175926223028272)) (lf 7047258181) (lf 3449251)) (node (node (lf 10330428896601853558792) (lf 1144001175227432990) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 13758980235) (lf 1071957877122252856) (lf 13758980235) (lf 13758980235)) (lf 16040960233) (lf 116561319460892)) (node (node (lf 10773348921001831055364) (lf 9371864833728054919240) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 15101206673) (lf 3162371) (lf 1144026466477916236))) (node (node (node (lf 92919001325701) (lf 711652308303462424) (lf 92919001325701) (lf 92919001325701)) (node (lf 2007219) (lf 140752455188542) (lf 2007219) (lf 2007219)) (lf 8389369933) (lf 3490125)) (node (node (lf 10035389090457605750796) (lf 954875276826345500) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 125907840344261) (lf 1153022669072302092) (lf 125907840344261) (lf 125907840344261)) (lf 7047274567) (lf 3441023)) (node (node (lf 1946378259) (lf 9371900844932887904296) (lf 1946378259) (lf 1946378259)) (node (lf 8707854109071898132676) (lf 140748494602276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8389566579) (lf 954870333990141982)) (node (node (lf 31339370061861) (lf 1144027563506499662) (lf 31339370061861) (lf 31339370061861)) (lf 9003002018649834406036) (lf 3293461) (lf 684626310076760080))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 684626316519211024) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061833) (lf 122604673695752) (lf 31339370061833) (lf 31339370061833)) (lf 679959) (lf 3490073)) (node (node (lf 110512261243017) (lf 9371657641756916432920) (lf 110512261243017) (lf 110512261243017)) (node (lf 1351829) (lf 140753864745076) (lf 1351829) (lf 1351829)) (lf 14832804045) (lf 3375445)) (node (node (lf 114908697059465) (lf 1008919572671741980) (lf 114908697059465) (lf 114908697059465)) (node (lf 117111747289221) (lf 1153035863212032012) (lf 117111747289221) (lf 117111747289221)) (lf 16577847527) (lf 878288798419763216)) (node (node (lf 10671579275) (lf 113254932676652) (lf 10671579275) (lf 10671579275)) (node (lf 1695823) (lf 140748897255466) (lf 1695823) (lf 1695823)) (lf 13724936101522781798484) (lf 107212987924510))) (node (node (node (lf 2483101701) (lf 8264852992934283558928) (lf 2483101701) (lf 2483101701)) (node (lf 1342096881098178570) (lf 140752454778892) (lf 1342096881098178570) (lf 1342096881098178570)) (lf 1777753) (lf 3227941)) (node (node (lf 13624500363) (lf 83571205734424) (lf 13624500363) (lf 13624500363)) (node (lf 466985) (lf 6125057697579801018376) (lf 466985) (lf 466985)) (lf 141302345474257) (lf 3375457)) (node (node (lf 46731190542357) (lf 86865713922078) (lf 46731190542357) (lf 46731190542357)) (node (lf 15503843527) (lf 936838893184614436) (lf 15503843527) (lf 15503843527)) (lf 7449960491) (lf 1144021517400522768)) (node (node (lf 86441664369572064459407374) (lf 1008922871206674476) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 44535523155985) (lf 8389615731) (lf 139648916504620))) (node (node (node (lf 13221798021) (lf 918813493921579024) (lf 13221798021) (lf 13221798021)) (node (lf 11068532859376786292748) (lf 114359947386960) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 14564270233) (lf 3227955)) (node (node (lf 112159850864778) (lf 918821190502694940) (lf 112159850864778) (lf 112159850864778)) (node (lf 1564735) (lf 9002947931467330224136) (lf 1564735) (lf 1564735)) (lf 1925349) (lf 3162479)) (node (node (lf 2080563219) (lf 9371846796239801221150) (lf 2080563219) (lf 2080563219)) (node (lf 7969930299079227113608) (lf 114359947362352) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 69826438324303) (lf 13086588956)) (node (node (lf 303139) (lf 954876376337989696) (lf 303139) (lf 303139)) (lf 123709085573265) (lf 1720444884832075870) (lf 139646432968739))) (node (node (node (lf 40133852274697) (lf 1143993478646038544) (lf 40133852274697) (lf 40133852274697)) (node (lf 35737416572945) (lf 1004407181917274154) (lf 35737416572945) (lf 35737416572945)) (lf 1663131) (lf 3342661)) (node (node (lf 113810124955783) (lf 109955995140124) (lf 113810124955783) (lf 113810124955783)) (node (lf 614467) (lf 738667307924226060) (lf 614467) (lf 614467)) (lf 6778560549) (lf 3219847)) (node (node (lf 101715631349909) (lf 954855485616783400) (lf 101715631349909) (lf 101715631349909)) (node (lf 59928551710733) (lf 1044949473497514064) (lf 59928551710733) (lf 59928551710733)) (lf 17248886993) (lf 139648916504604)) (node (node (lf 1368103) (lf 9371954905720602493000) (lf 1368103) (lf 1368103)) (lf 1728707) (lf 3293443) (lf 113262784905294)))) (node (node (node (node (lf 1597573) (lf 79167790219280) (lf 1597573) (lf 1597573)) (node (lf 128104447402149) (lf 936823494854443016) (lf 128104447402149) (lf 128104447402149)) (lf 1777863) (lf 3440925)) (node (node (lf 7379454317793767399558) (lf 7822176175558769311768) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1098979476094877844) (lf 1152998479547695112) (lf 1098979476094877844) (lf 1098979476094877844)) (lf 1040479) (lf 3490133)) (node (node (lf 7674566190327676371080) (lf 116556554731548) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8412634141899923931268) (lf 140748226936846) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7047258185) (lf 89619861864464)) (node (node (lf 15944730714125) (lf 139646432968748) (lf 15944730714125) (lf 15944730714125)) (node (lf 100948774286038799349235726) (lf 1153051259327840312) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17114783987) (lf 10939269164))) (node (node (node (lf 2483200005) (lf 756683906530738192) (lf 2483200005) (lf 2483200005)) (node (lf 1400971) (lf 140752454795278) (lf 1400971) (lf 1400971)) (lf 5973385241) (lf 3211559)) (node (node (lf 24740957888523) (lf 7822338305145354944536) (lf 24740957888523) (lf 24740957888523)) (node (lf 4362543129) (lf 7674593206973476683784) (lf 4362543129) (lf 4362543129)) (lf 141302345441441) (lf 3514795)) (node (node (lf 10182981046450943836164) (lf 954849988058644510) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 57729259987013) (lf 91270202916902) (lf 57729259987013) (lf 57729259987013)) (lf 15772246187) (lf 89620398735384)) (node (node (lf 8191210140627843104918) (lf 1144037459110920236) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 53331750395977) (lf 17114816755) (lf 112163272884288))) (node (node (node (lf 4764803079) (lf 79173159223312) (lf 4764803079) (lf 4764803079)) (node (lf 16040419471) (lf 17181597856) (lf 16040419471) (lf 16040419471)) (lf 778267) (lf 3424567)) (node (node (lf 43432789811215) (lf 86869740339228) (lf 43432789811215) (lf 43432789811215)) (node (lf 8523341855) (lf 765699906978791436) (lf 8523341855) (lf 8523341855)) (lf 1990891) (lf 3359091)) (node (node (lf 10671562903) (lf 9371864810638310735902) (lf 10671562903) (lf 10671562903)) (node (lf 8560262142083443753096) (lf 17181179952) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040911055) (lf 13086752796)) (node (node (lf 1351843) (lf 1008922871206674496) (lf 1351843) (lf 1351843)) (lf 114912724066449) (lf 9445881521099734106334) (lf 927851487487967304))) (node (node (node (lf 84122371432583) (lf 918817891967795224) (lf 84122371432583) (lf 84122371432583)) (node (lf 1466419) (lf 17181696048) (lf 1466419) (lf 1466419)) (lf 6510321749) (lf 3424585)) (node (node (lf 1187857) (lf 123151745286172) (lf 1187857) (lf 1187857)) (node (lf 1613893) (lf 8707628891700623392780) (lf 1613893) (lf 1613893)) (lf 16443613413) (lf 3441021)) (node (node (lf 7969714099905612644488) (lf 900812289283194920) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 100344827939109294114947084) (lf 140753864228980) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 140753462198480) (lf 107212987269150)) (node (node (lf 1384489) (lf 954875279510765644) (lf 1384489) (lf 1384489)) (lf 64327135043605) (lf 3547567) (lf 1144030864524427348)))) (node (node (node (node (lf 1597575) (lf 954842291477118992) (lf 1597575) (lf 1597575)) (node (lf 128104447385737) (lf 1004380791624548364) (lf 128104447385737) (lf 128104447385737)) (lf 1728663) (lf 3359007)) (node (node (lf 2885804043) (lf 1008889885857513496) (lf 2885804043) (lf 2885804043)) (node (lf 4228276263) (lf 87970057420808) (lf 4228276263) (lf 4228276263)) (lf 2089183) (lf 3424599)) (node (node (lf 936836693155217544) (lf 139646433460252) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 5302198343) (lf 87970862727188) (lf 5302198343) (lf 5302198343)) (lf 15638257865) (lf 918841536031588368)) (node (node (lf 1279072873654468620) (lf 1144024264971190316) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8781650092566125297862) (lf 1153055658985029712) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 206715971502168) (lf 113262784528428))) (node (node (node (lf 10000343173) (lf 756683910557270032) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416811) (lf 122606687879206) (lf 59926672416811) (lf 59926672416811)) (lf 729161) (lf 3244331)) (node (node (lf 42333143965709) (lf 954846692208443416) (lf 42333143965709) (lf 42333143965709)) (node (lf 1564851) (lf 7674674271766769500168) (lf 1564851) (lf 1564851)) (lf 9445746397716005191840) (lf 3228003)) (node (node (lf 10268876933) (lf 900806791725056030) (lf 10268876933) (lf 10268876933)) (node (lf 57729259970569) (lf 828755800662409258) (lf 57729259970569) (lf 57729259970569)) (lf 68726792429645) (lf 918817891967852568)) (node (node (lf 88521357598865) (lf 1008916274136809536) (lf 88521357598865) (lf 88521357598865)) (lf 114912858317001) (lf 68727732084845) (lf 116553870237760))) (node (node (node (lf 10134560903) (lf 8265060158517142978576) (lf 10134560903) (lf 10134560903)) (node (lf 16040583311) (lf 122606552743972) (lf 16040583311) (lf 16040583311)) (lf 1007691) (lf 3408193)) (node (node (lf 9731956871) (lf 1144006672784883740) (lf 9731956871) (lf 9731956871)) (node (lf 17114325151) (lf 882793497290637324) (lf 17114325151) (lf 17114325151)) (lf 1876069) (lf 3375481)) (node (node (lf 1253401) (lf 9371900839435329765406) (lf 1253401) (lf 1253401)) (node (lf 7181295691) (lf 882806692772347960) (lf 7181295691) (lf 7181295691)) (lf 1958095) (lf 116553869975580)) (node (node (lf 10773096719422698307588) (lf 1144037459110920256) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 15101206729) (lf 9408965512754617893054) (lf 927853686511222860))) (node (node (node (lf 110511187370119) (lf 83571205439512) (lf 110511187370119) (lf 110511187370119)) (node (lf 1515699) (lf 140749837066296) (lf 1515699) (lf 1515699)) (lf 6241820749) (lf 3391821)) (node (node (lf 44533509398537) (lf 109959484866588) (lf 44533509398537) (lf 44533509398537)) (node (lf 97926681115941660810297348) (lf 140746883989516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443547813) (lf 3359103)) (node (node (lf 7969822190145161560200) (lf 92367298756648) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 121509793800333) (lf 1153014974101405732) (lf 121509793800333) (lf 121509793800333)) (lf 13651140117478999998514) (lf 918841536971112478)) (node (node (lf 31339370061863) (lf 954876379022393422) (lf 31339370061863) (lf 31339370061863)) (lf 134704470204565) (lf 3522833) (lf 1144037463741677664)))) (node (node (node (node (lf 7158066364012550996100) (lf 6198817656675055681552) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044928033423917192) (lf 122604942131212) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 2023623) (lf 3490079)) (node (node (lf 13624254603) (lf 918817891968090136) (lf 13624254603) (lf 13624254603)) (node (lf 1515577) (lf 1062937482117349384) (lf 1515577) (lf 1515577)) (lf 12986944728738600517712) (lf 3359067)) (node (node (lf 1220629) (lf 7822176178857304195102) (lf 1220629) (lf 1220629)) (node (lf 98531217785703672605851654) (lf 7674584206371291693076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15638012073) (lf 954870333050617872)) (node (node (lf 10551960965571011592206) (lf 1144026463994478636) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 8781650092016033906830) (lf 206715166064696) (lf 8321859619))) (node (node (node (lf 11074117765) (lf 1008885487811002384) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 101165807853624) (lf 26941055082509) (lf 26941055082509)) (lf 14564368585) (lf 3244337)) (node (node (lf 112709673787531) (lf 756691601501437980) (lf 112709673787531) (lf 112709673787531)) (node (lf 2056371) (lf 9002893888271801679880) (lf 2056371) (lf 2056371)) (lf 876645) (lf 3211625)) (node (node (lf 954846693886673028) (lf 1008893184392560670) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 99135754527523827993837576) (lf 1098971778305130538) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 15906726093) (lf 1144003925751349272)) (node (node (lf 88521290481808) (lf 954875276826345536) (lf 88521290481808) (lf 88521290481808)) (lf 123709085573321) (lf 1711436586065690716) (lf 123151745310784))) (node (node (node (lf 13745036271623) (lf 954842294161932304) (lf 13745036271623) (lf 13745036271623)) (node (lf 130854635749518) (lf 122606686961702) (lf 130854635749518) (lf 130854635749518)) (lf 1810635) (lf 3522881)) (node (node (lf 13892722831) (lf 116553870049308) (lf 13892722831) (lf 13892722831)) (node (lf 1441187619047669808) (lf 1071944681640542220) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7315693637) (lf 3473785)) (node (node (lf 10330573011789929414664) (lf 92363272060968) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13893197963) (lf 140749837697080) (lf 13893197963) (lf 13893197963)) (lf 17248936173) (lf 123156241842204)) (node (node (lf 10773348923200854310916) (lf 7822347338732888768584) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 696403) (lf 3187075) (lf 1144026463994478659))) (node (node (node (lf 110511187370117) (lf 7526983234382605828120) (lf 110511187370117) (lf 110511187370117)) (node (lf 1515685) (lf 1099000917779185732) (lf 1515685) (lf 1515685)) (lf 6241755165) (lf 3359055)) (node (node (lf 10035389090457605734408) (lf 1008918473160097820) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 112713432342661) (lf 7674728317161321299980) (lf 112713432342661) (lf 112713432342661)) (lf 7047274535) (lf 3473791)) (node (node (lf 1946378251) (lf 9371954888128416448552) (lf 1946378251) (lf 1946378251)) (node (lf 8117504253868195217548) (lf 8707691955289546227748) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7852679253) (lf 1008895937332641822)) (node (node (lf 26940786647049) (lf 9371954912317672259668) (lf 26940786647049) (lf 26940786647049)) (lf 9002984002601856041108) (lf 3375385) (lf 5829855753602429288464))))) (node (node (node (node (node (lf 1106053) (lf 9371630615761105649680) (lf 1106053) (lf 1106053)) (node (lf 57728186064937) (lf 1004403881100640264) (lf 57728186064937) (lf 57728186064937)) (lf 581655) (lf 3522841)) (node (node (lf 6198790635083801870468) (lf 756688303235072024) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 2007205) (lf 720652915320127496) (lf 2007205) (lf 2007205)) (lf 123160135106764) (lf 3391829)) (node (node (lf 88520417976457) (lf 113258019799068) (lf 88520417976457) (lf 88520417976457)) (node (lf 125908377182341) (lf 1153051256375050252) (lf 125908377182341) (lf 125908377182341)) (lf 1908841) (lf 756694357259911184)) (node (node (lf 1302683) (lf 116553870213164) (lf 1302683) (lf 1302683)) (node (lf 61028331806791) (lf 1153022671085568042) (lf 61028331806791) (lf 61028331806791)) (lf 16443662549) (lf 1144003926154002462))) (node (node (node (lf 4630585349) (lf 711647914283483152) (lf 4630585349) (lf 4630585349)) (node (lf 1342130966025822242) (lf 122606285078542) (lf 1342130966025822242) (lf 1342130966025822242)) (lf 6510288981) (lf 3260709)) (node (node (lf 7453250302387237781643) (lf 1143997876692058136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 466969) (lf 738665108900970504) (lf 466969) (lf 466969)) (lf 123709890896033) (lf 3408225)) (node (node (lf 46731190509573) (lf 900806791724892190) (lf 46731190509573) (lf 46731190509573)) (node (lf 13893165191) (lf 1062939682751217700) (lf 13893165191) (lf 13893165191)) (lf 15906726059) (lf 107212584484888)) (node (node (lf 88521357582479) (lf 116556554731564) (lf 88521357582479) (lf 88521357582479)) (lf 53331750412361) (lf 8389615723) (lf 109962102112320))) (node (node (node (lf 7231862348606289805445) (lf 927820693310537744) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819194023) (lf 130856850292846) (lf 12819194023) (lf 12819194023)) (lf 761931) (lf 3277107)) (node (node (lf 112159649513604) (lf 927828389891653660) (lf 112159649513604) (lf 112159649513604)) (node (lf 4362592287) (lf 1153035862943596552) (lf 4362592287) (lf 4362592287)) (lf 1876163) (lf 3244399)) (node (node (lf 2080563207) (lf 7822338308443889827870) (lf 2080563207) (lf 2080563207)) (node (lf 8560226109437932765320) (lf 127554087092272) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1648386740300103782) (lf 4295254044)) (node (node (lf 319523) (lf 1008919572671742016) (lf 319523) (lf 319523)) (lf 14027448465) (lf 1720444884831944766) (lf 139648916504640))) (node (node (node (lf 40134926016521) (lf 711652306021744664) (lf 40134926016521) (lf 40134926016521)) (node (lf 11215908654132547092496) (lf 140752455024682) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 2056347) (lf 3342663)) (node (node (lf 13892706439) (lf 112155286831132) (lf 13892706439) (lf 13892706439)) (node (lf 1614019) (lf 8707601870102859120652) (lf 1614019) (lf 1614019)) (lf 16443580645) (lf 3375485)) (node (node (lf 101715094446217) (lf 1008898681950535720) (lf 101715094446217) (lf 101715094446217)) (node (lf 59928551661581) (lf 1098992669026058320) (lf 59928551661581) (lf 59928551661581)) (lf 1153052362330144976) (lf 139646432993308)) (node (node (lf 10847144904496058220550) (lf 1144024264971616328) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1990867) (lf 3318163) (lf 1144027568137027662)))) (node (node (node (node (lf 1138823) (lf 79169132396560) (lf 1138823) (lf 1138823)) (node (lf 101716168335497) (lf 950373879711924232) (lf 101716168335497) (lf 101716168335497)) (lf 2023641) (lf 3473693)) (node (node (lf 7379454317793767399556) (lf 83567179038744) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 4228325427) (lf 7674485120582419595272) (lf 4228325427) (lf 4228325427)) (lf 778271) (lf 3539285)) (node (node (lf 936828446616682632) (lf 1144030862041055260) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8412670170696942895236) (lf 9002947934765865107470) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7047258153) (lf 79169334018064)) (node (node (lf 1279038238836817932) (lf 918844280247222316) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 100949364644900102929465358) (lf 1153035866567475262) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114783975) (lf 4496818220))) (node (node (node (lf 4630683653) (lf 7527028265980833103888) (lf 4630683653) (lf 4630683653)) (node (lf 1925291) (lf 122606285127700) (lf 1925291) (lf 1925291)) (lf 6510288969) (lf 3309863)) (node (node (lf 42333143932939) (lf 9371864807339775852568) (lf 42333143932939) (lf 42333143932939)) (node (lf 3825541145) (lf 7674611221371986198536) (lf 3825541145) (lf 3825541145)) (lf 141302345375905) (lf 3539297)) (node (node (lf 10268876947) (lf 1008893184392396830) (lf 10268876947) (lf 10268876947)) (node (lf 40136939708425) (lf 140748629737510) (lf 40136939708425) (lf 40136939708425)) (lf 9224444023324234301610) (lf 83567380529176)) (node (node (lf 8191210140627843104910) (lf 139646433460268) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 44535388905489) (lf 2089211) (lf 113262784528448))) (node (node (node (lf 2617368583) (lf 1143993478645547024) (lf 2617368583) (lf 2617368583)) (node (lf 12819161231) (lf 17181696160) (lf 12819161231) (lf 12819161231)) (lf 680011) (lf 3506487)) (node (node (lf 87420906365067) (lf 1144001175226662940) (lf 87420906365067) (lf 87420906365067)) (node (lf 1564831) (lf 87970325856268) (lf 1564831) (lf 1564831)) (lf 1990851) (lf 3178869)) (node (node (lf 10268893319) (lf 9371873817837565493278) (lf 10268893319) (lf 10268893319)) (node (lf 1663051) (lf 855781796473192498) (lf 1663051) (lf 1663051)) (lf 1958119) (lf 109964249595932)) (node (node (lf 1368227) (lf 116556554731584) (lf 1368227) (lf 1368227)) (lf 15101206733) (lf 9445881521099733975230) (lf 954873085252239432))) (node (node (node (lf 92918464454791) (lf 927825091356753944) (lf 92918464454791) (lf 92918464454791)) (node (lf 1378164161560985618) (lf 140752455090226) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 6510321741) (lf 3457353)) (node (node (lf 26939175854093) (lf 8322023452) (lf 26939175854093) (lf 26939175854093)) (node (lf 46734412161093) (lf 1153014972490792972) (lf 46734412161093) (lf 46734412161093)) (lf 15906676933) (lf 3473789)) (node (node (lf 7969822190145161576596) (lf 918826688061112360) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 100344827939107644646129676) (lf 747687701318516772) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 140753462165712) (lf 89620801388574)) (node (node (lf 26940786663461) (lf 9371900864724097204300) (lf 26940786663461) (lf 26940786663461)) (lf 102762974726248130400632900) (lf 3227913) (lf 1144030866671910996)))) (node (node (node (node (lf 1597579) (lf 1008885487810871312) (lf 1597579) (lf 1597579)) (node (lf 128105521160329) (lf 122606285062156) (lf 128105521160329) (lf 128105521160329)) (lf 1827015) (lf 3408159)) (node (node (lf 9597722763) (lf 83571205570584) (lf 9597722763) (lf 9597722763)) (node (lf 1396149973103820822) (lf 828750301493657608) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 1826975) (lf 3473751)) (node (node (lf 3422724115) (lf 756691601769955358) (lf 3422724115) (lf 3422724115)) (node (lf 6912811079) (lf 855771900063236116) (lf 6912811079) (lf 6912811079)) (lf 15638257833) (lf 954842291477176336)) (node (node (lf 10478164980977407000588) (lf 954875276826345516) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8191291231262545068174) (lf 1153055660998295662) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 206715971502136) (lf 116561319460908))) (node (node (node (lf 11074084997) (lf 9371702673355143708688) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 122606956314666) (lf 24741897609229) (lf 24741897609229)) (lf 5973286937) (lf 3391789)) (node (node (lf 42334217707533) (lf 9371900836136794882072) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564843) (lf 1153022668803866632) (lf 1564843) (lf 1564843)) (lf 9445746397716005126304) (lf 3309923)) (node (node (lf 117108257235077) (lf 918821190502973470) (lf 117108257235077) (lf 117108257235077)) (node (lf 57729796874249) (lf 882798996190953514) (lf 57729796874249) (lf 57729796874249)) (lf 68726792233005) (lf 927848735823216664)) (node (node (lf 123705863954585) (lf 109959484866624) (lf 123705863954585) (lf 123705863954585)) (lf 123709085573325) (lf 14020088513050675347548) (lf 116561319460928))) (node (node (node (lf 11208302727) (lf 9371864802941729341456) (lf 11208302727) (lf 11208302727)) (node (lf 104465014505614) (lf 1004403882979688484) (lf 104465014505614) (lf 104465014505614)) (lf 614427) (lf 3440961)) (node (node (lf 113809185431687) (lf 4295327772) (lf 113809185431687) (lf 113809185431687)) (node (lf 35738356228145) (lf 936836692819181580) (lf 35738356228145) (lf 35738356228145)) (lf 7315726437) (lf 3408249)) (node (node (lf 13745439023113) (lf 1008893186271871006) (lf 13745439023113) (lf 13745439023113)) (node (lf 13893214411) (lf 936849888300892216) (lf 13893214411) (lf 13893214411)) (lf 17114718439) (lf 116559171977244)) (node (node (lf 10773348923201055662114) (lf 139646433460288) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 123709085524113) (lf 17249067233) (lf 1008918479804039244))) (node (node (node (lf 84122371432581) (lf 1143997876691763224) (lf 84122371432581) (lf 84122371432581)) (node (lf 1466533) (lf 140752455139384) (lf 1466533) (lf 1466533)) (lf 8389369941) (lf 3440973)) (node (node (lf 10035244958226898321416) (lf 1144024264971190300) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 97926681115943859833552900) (lf 1153019370537369612) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15369543845) (lf 3383707)) (node (node (lf 1269787) (lf 1144006672785080360) (lf 1269787) (lf 1269787)) (node (lf 130305886822541) (lf 828752495148138532) (lf 130305886822541) (lf 130305886822541)) (lf 9224480056519836713138) (lf 927848736225869854)) (node (node (lf 57727649128487) (lf 9371900865823608832078) (lf 57727649128487) (lf 57727649128487)) (lf 9003002018649834406084) (lf 3178773) (lf 139646433460259)))) (node (node (node (node (lf 1089541) (lf 711647908914774032) (lf 1089541) (lf 1089541)) (node (lf 1044936279962468488) (lf 950363984375562252) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 1630359) (lf 3522847)) (node (node (lf 10403045515) (lf 927825091357048856) (lf 10403045515) (lf 10403045515)) (node (lf 4362543145) (lf 1071944681372106760) (lf 4362543145) (lf 4362543145)) (lf 1585320401457348696) (lf 3391835)) (node (node (lf 15944596496403) (lf 8264898036627138740254) (lf 15944596496403) (lf 15944596496403)) (node (lf 13893181639) (lf 765702107344224292) (lf 13893181639) (lf 13893181639)) (lf 7449976939) (lf 1008913528579162128)) (node (node (lf 10551960982613777399830) (lf 1008919572671741996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1712209) (lf 1693417238545760312) (lf 10939760684))) (node (node (node (lf 13221601413) (lf 79173159059472) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416805) (lf 122607895838776) (lf 59926672416805) (lf 59926672416805)) (lf 14564368537) (lf 3326257)) (node (node (lf 112709673787525) (lf 86864371630108) (lf 112709673787525) (lf 112709673787525)) (node (lf 1400987) (lf 8560226073697495678984) (lf 1400987) (lf 1400987)) (lf 942181) (lf 3178861)) (node (node (lf 1237015) (lf 86869740617758) (lf 1237015) (lf 1237015)) (node (lf 99135754527527676485877768) (lf 97867272699952) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15906676941) (lf 1144021517937393688)) (node (node (lf 123156108132504) (lf 1008918473160097856) (lf 123156108132504) (lf 123156108132504)) (lf 14027448521) (lf 14020088513050675347548) (lf 123158389325888))) (node (node (node (lf 40133852209159) (lf 9371900831738748370960) (lf 40133852209159) (lf 40133852209159)) (node (lf 35737416605737) (lf 1004403883113906214) (lf 35737416605737) (lf 35737416605737)) (lf 2056413) (lf 3547567)) (node (node (lf 10671480971) (lf 123151745122332) (lf 10671480971) (lf 10671480971)) (node (lf 175926222979120) (lf 1098966279404814348) (lf 175926222979120) (lf 175926222979120)) (lf 7315693605) (lf 3506553)) (node (node (lf 10330573028832560988180) (lf 900812289283031080) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8634004080183119200394) (lf 882809991307231294) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 17248936145) (lf 123158389325852)) (node (node (lf 11342749829) (lf 9371873840927309676616) (lf 11342749829) (lf 11342749829)) (lf 942163) (lf 3252619) (lf 1144026468625399884))) (node (node (node (lf 92919001391241) (lf 7822131139562495524888) (lf 92919001391241) (lf 92919001391241)) (node (lf 1515669) (lf 140751447679056) (lf 1515669) (lf 1515669)) (lf 8389369885) (lf 3408207)) (node (node (lf 79724190736521) (lf 112158508154908) (lf 79724190736521) (lf 79724190736521)) (node (lf 125908377215173) (lf 1153029266142167052) (lf 125908377215173) (lf 125908377215173)) (lf 7449927751) (lf 3506559)) (node (node (lf 2080595987) (lf 1144006672785571880) (lf 2080595987) (lf 2080595987)) (node (lf 8707800064226900869260) (lf 1153022670682914852) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8389566565) (lf 1008913529518686238)) (node (node (lf 57727649128485) (lf 1144030862041382996) (lf 57727649128485) (lf 57727649128485)) (lf 9003002017000365523092) (lf 3408153) (lf 684626312492679184))))) (node (node (node (node (node (lf 1138821) (lf 711647907975233552) (lf 1138821) (lf 1138821)) (node (lf 57727649128457) (lf 855758701561626632) (lf 57727649128457) (lf 57727649128457)) (lf 12617996333166321254422) (lf 3375389)) (node (node (lf 7379382255801213173892) (lf 756688304577249304) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2007189) (lf 6789032397843495747592) (lf 2007189) (lf 2007189)) (lf 794719) (lf 3424597)) (node (node (lf 114909770817677) (lf 1144027563506122780) (lf 114909770817677) (lf 114909770817677)) (node (lf 8412670172896167502018) (lf 1153055654421626892) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7047274569) (lf 107212047745040)) (node (node (lf 1269907) (lf 123151745286188) (lf 1269907) (lf 1269907)) (node (lf 61028331806735) (lf 140751447654448) (lf 61028331806735) (lf 61028331806735)) (lf 16443547861) (lf 1144021518340046878))) (node (node (node (lf 1409392645) (lf 9371657637358869921808) (lf 1409392645) (lf 1409392645)) (node (lf 10994736873683535806474) (lf 1004392886386851854) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 5973385289) (lf 3326245)) (node (node (lf 1155085) (lf 7822320290746845429784) (lf 1155085) (lf 1155085)) (node (lf 35737953443865) (lf 7674584199774221926408) (lf 35737953443865) (lf 35737953443865)) (lf 141302345474209) (lf 3440993)) (node (node (lf 10182728842672787832836) (lf 918821190502809630) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1646665) (lf 140748495519780) (lf 1646665) (lf 1646665)) (lf 16846282987) (lf 878288798956634136)) (node (node (lf 105014166282391) (lf 1144030862041055276) (lf 105014166282391) (lf 105014166282391)) (lf 44535523123217) (lf 8523833459) (lf 109964249595968))) (node (node (node (lf 1006706695) (lf 954842291477413904) (lf 1006706695) (lf 1006706695)) (node (lf 11476983951) (lf 134155385176180) (lf 11476983951) (lf 11476983951)) (lf 1007709) (lf 3309875)) (node (node (lf 112159850864772) (lf 954849988058529820) (lf 112159850864772) (lf 112159850864772)) (node (lf 8523358271) (lf 1153002877862707212) (lf 8523358271) (lf 8523358271)) (lf 1876131) (lf 3285391)) (node (node (lf 253975) (lf 8265060166213724373022) (lf 253975) (lf 253975)) (node (lf 8560262138234951729288) (lf 129753110380592) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040943823) (lf 10939269148)) (node (node (lf 352291) (lf 113258019799104) (lf 352291) (lf 352291)) (lf 123709085556937) (lf 1720444884026638398) (lf 139651063988288))) (node (node (node (lf 40134926082057) (lf 83565836730392) (lf 40134926082057) (lf 40134926082057)) (node (lf 1369121227708629008) (lf 122607894986800) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 9224371956932425629850) (lf 3375433)) (node (node (lf 13892837519) (lf 113254932676636) (lf 13892837519) (lf 13892837519)) (node (lf 1630403) (lf 1153011673955860492) (lf 1630403) (lf 1630403)) (lf 15638241477) (lf 3391869)) (node (node (lf 101715631349897) (lf 92367298592808) (lf 101715631349897) (lf 101715631349897)) (node (lf 100344827939109294114947140) (lf 140751448309840) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 140753462198504) (lf 139651063988252)) (node (node (lf 11342766215) (lf 9371873843126332932172) (lf 11342766215) (lf 11342766215)) (lf 1728659) (lf 3326211) (lf 1008922877850550356)))) (node (node (node (node (lf 1204359) (lf 900799095143366672) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 1004417075240370184) (lf 128104447402121) (lf 128104447402121)) (lf 1777815) (lf 3490077)) (node (node (lf 1006739467) (lf 900803493190008856) (lf 1006739467) (lf 1006739467)) (node (lf 3825623079) (lf 7674512142180183867400) (lf 3825623079) (lf 3825623079)) (lf 1843423) (lf 3359063)) (node (node (lf 936836693155233932) (lf 123153624596508) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 8412670172895966150788) (lf 1153055654555844622) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7047028777) (lf 107212047908880)) (node (node (lf 10478164980977407000588) (lf 954873077803057196) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 100949364644900102929432590) (lf 1153035866970128452) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139654554599654) (lf 13086752812))) (node (node (node (lf 4630814725) (lf 7822176171160722800656) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 140752454844436) (lf 26941055131685) (lf 26941055131685)) (lf 794713) (lf 3162411)) (node (node (lf 15944059559941) (lf 9371873814539030609944) (lf 15944059559941) (lf 15944059559941)) (node (lf 12416524441) (lf 936823494652854280) (lf 12416524441) (lf 12416524441)) (lf 9445746397716005191888) (lf 3162467)) (node (node (lf 117108257235091) (lf 86869740453918) (lf 117108257235091) (lf 117108257235091)) (node (lf 57729259986953) (lf 93469226172458) (lf 57729259986953) (lf 57729259986953)) (lf 1941613) (lf 107212584779800)) (node (node (lf 8191210140627843072142) (lf 918844280247222336) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 53331750395921) (lf 2056435) (lf 116553870213155))) (node (node (node (lf 4764852231) (lf 7822320286348798918672) (lf 4764852231) (lf 4764852231)) (node (lf 16040583335) (lf 1004393987374891044) (lf 16040583335) (lf 16040583335)) (lf 1007699) (lf 3350935)) (node (node (lf 9731956875) (lf 92361929850908) (lf 9731956875) (lf 9731956875)) (node (lf 2089151) (lf 828750301762093068) (lf 2089151) (lf 2089151)) (lf 1990819) (lf 3309941)) (node (node (lf 10671546515) (lf 8265096195010743402526) (lf 10671546515) (lf 10671546515)) (node (lf 5302231115) (lf 140749435043890) (lf 5302231115) (lf 5302231115)) (lf 17114718415) (lf 112163272884252)) (node (node (lf 1400995) (lf 1144030862041055296) (lf 1400995) (lf 1400995)) (lf 123709085556881) (lf 9445881521099197104318) (lf 109964250021960))) (node (node (node (lf 110510650499207) (lf 954846689523630104) (lf 110510650499207) (lf 110510650499207)) (node (lf 1466515) (lf 1004407182856798264) (lf 1466515) (lf 1466515)) (lf 8389402717) (lf 3490121)) (node (node (lf 26939175837705) (lf 139646432968732) (lf 26939175837705) (lf 26939175837705)) (node (lf 55531042054213) (lf 828739301008605196) (lf 55531042054213) (lf 55531042054213)) (lf 15906676901) (lf 3506557)) (node (node (lf 7969822186296669536392) (lf 954855485616947240) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 112713566560397) (lf 765702099828031524) (lf 112713566560397) (lf 112713566560397)) (lf 140753327947984) (lf 107212987432990)) (node (node (lf 31338833174565) (lf 9371954907919625748556) (lf 31338833174565) (lf 31338833174565)) (lf 102762089264516544363790356) (lf 3408145) (lf 123158389555296)))) (node (node (node (node (lf 1335443) (lf 79173158928400) (lf 1335443) (lf 1335443)) (node (lf 828755251310133384) (lf 1004392886252634124) (lf 828755251310133384) (lf 828755251310133384)) (lf 2023647) (lf 3440927)) (node (node (lf 10403029131) (lf 1143997876691894296) (lf 10403029131) (lf 10403029131)) (node (lf 1396146674166186006) (lf 936836692550746120) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 1843297) (lf 3490135)) (node (node (lf 10403094675) (lf 756691603112132638) (lf 10403094675) (lf 10403094675)) (node (lf 6912860231) (lf 936836693356052500) (lf 6912860231) (lf 6912860231)) (lf 15638241481) (lf 954852740864573456)) (node (node (lf 1279072873654419468) (lf 1008918473160097836) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 8781650092566125297806) (lf 206715971371064) (lf 123156241842220))) (node (node (node (lf 13221568645) (lf 79169132527632) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964965) (lf 14966587440) (lf 59926403964965) (lf 59926403964965)) (lf 729113) (lf 3178801)) (node (node (lf 42333143932933) (lf 9371954879332323426328) (lf 42333143932933) (lf 42333143932933)) (node (lf 1466539) (lf 7674701293364533772296) (lf 1466539) (lf 1466539)) (lf 9445746397715736690848) (lf 3342691)) (node (node (lf 14295441557) (lf 927828389891932190) (lf 14295441557) (lf 14295441557)) (node (lf 99135754527527676485877828) (lf 1044928582776586282) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 13429788191944845590572) (lf 1008913529116033048)) (node (node (lf 123705863954577) (lf 1144024264971190336) (lf 123705863954577) (lf 123705863954577)) (lf 14027448525) (lf 1711436586065756268) (lf 123151745286179))) (node (node (node (lf 11208351879) (lf 7822347307946563190800) (lf 11208351879) (lf 11208351879)) (node (lf 130854635782310) (lf 936838888017231908) (lf 130854635782310) (lf 130854635782310)) (lf 1007643) (lf 3473729)) (node (node (lf 10671497359) (lf 109955994976284) (lf 10671497359) (lf 10671497359)) (node (lf 175926223028280) (lf 1044923083876270092) (lf 175926223028280) (lf 175926223028280)) (lf 7852597349) (lf 3424633)) (node (node (lf 31337759285257) (lf 9371954882630858309662) (lf 31337759285257) (lf 31337759285257)) (node (lf 15772262603) (lf 1044936279357980728) (lf 15772262603) (lf 15772262603)) (lf 17114718415) (lf 116553870237724)) (node (node (lf 88255274378863047984037892) (lf 7822338331533634011208) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14027399313) (lf 17249059040) (lf 1144026463994478627))) (node (node (node (lf 92918464454789) (lf 711652306961285144) (lf 92918464454789) (lf 92918464454789)) (node (lf 1466517) (lf 1071979319612260414) (lf 1466517) (lf 1466517)) (lf 6241820701) (lf 3457357)) (node (node (lf 10035389073414974177288) (lf 927853678659469340) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 117111747322053) (lf 7674674273965792755724) (lf 117111747322053) (lf 117111747322053)) (lf 7449944167) (lf 3408255)) (node (node (lf 2080612379) (lf 9371864816135868874792) (lf 2080612379) (lf 2080612379)) (node (lf 130306960629901) (lf 1062939679261065252) (lf 130306960629901) (lf 130306960629901)) (lf 2007157) (lf 954852741804097566)) (node (node (lf 57727112241161) (lf 9371954909019137376334) (lf 57727112241161) (lf 57727112241161)) (lf 8117540287063797563540) (lf 3277077) (lf 139651063988348)))) (node (node (node (node (lf 872488965) (lf 711647910256951312) (lf 872488965) (lf 872488965)) (node (lf 1044936279962452104) (lf 1004407179904008204) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 2023575) (lf 3178789)) (node (node (lf 11476787339) (lf 954846689523925016) (lf 11476787339) (lf 11476787339)) (node (lf 4362543129) (lf 1098966279136378888) (lf 4362543129) (lf 4362543129)) (lf 1585320401457348688) (lf 3440987)) (node (node (lf 46731190509587) (lf 756691607138664478) (lf 46731190509587) (lf 46731190509587)) (node (lf 15503794375) (lf 90170691289124) (lf 15503794375) (lf 15503794375)) (lf 7315742795) (lf 107212048400400)) (node (node (lf 10551960982613777399822) (lf 113258019799084) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 44535523156041) (lf 2056315) (lf 8322048044))) (node (node (node (lf 11074183301) (lf 1143993478645383184) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416781) (lf 116011228725310) (lf 59926672416781) (lf 59926672416781)) (lf 15101272265) (lf 3162419)) (node (node (lf 79174300680324) (lf 86865713807388) (lf 79174300680324) (lf 79174300680324)) (node (lf 2056363) (lf 8707800026287440527368) (lf 2056363) (lf 2056363)) (lf 876647) (lf 3195245)) (node (node (lf 2080579607) (lf 1144001175226941470) (lf 2080579607) (lf 2080579607)) (node (lf 114912455598217) (lf 101165807632432) (lf 114912455598217) (lf 114912455598217)) (lf 130307833233612) (lf 89620801110044)) (node (node (lf 123156108132496) (lf 112158508154944) (lf 123156108132496) (lf 123156108132496)) (lf 114912858284177) (lf 1711436585663037532) (lf 10939760704))) (node (node (node (lf 13745036271621) (lf 1008885489690476560) (lf 13745036271621) (lf 13745036271621)) (node (lf 26941055115281) (lf 140752454991910) (lf 26941055115281) (lf 26941055115281)) (lf 1810587) (lf 3260741)) (node (node (lf 113810124955787) (lf 8321859612) (lf 113810124955787) (lf 113810124955787)) (node (lf 565315) (lf 140748226920460) (lf 565315) (lf 565315)) (lf 7852564549) (lf 3539321)) (node (node (lf 10330573028832560988168) (lf 918826688060948520) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1679437) (lf 140750240350270) (lf 1679437) (lf 1679437)) (lf 17248919785) (lf 13087244316)) (node (node (lf 15369314469) (lf 8265096218100487585864) (lf 15369314469) (lf 15369314469)) (lf 679955) (lf 3260675) (lf 954876383787122766))) (node (node (node (lf 110511187435657) (lf 8264852997332330070040) (lf 110511187435657) (lf 110511187435657)) (node (lf 2007225) (lf 140753059438696) (lf 2007225) (lf 2007225)) (lf 15101305045) (lf 3440975)) (node (node (lf 88520417992845) (lf 1144026463994478620) (lf 88520417992845) (lf 88520417992845)) (node (lf 117111478853765) (lf 8560226075896518934540) (lf 117111478853765) (lf 117111478853765)) (lf 7449927719) (lf 3539327)) (node (node (lf 2080595979) (lf 109955995140140) (lf 2080595979) (lf 2080595979)) (node (lf 8707854109071898132620) (lf 1153051257985663012) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8389566549) (lf 86869740380190)) (node (node (lf 31338833158153) (lf 1144037459111149664) (lf 31338833158153) (lf 31338833158153)) (lf 729159) (lf 3424537) (lf 7822104113566684741648))))))
set_option maxRecDepth 524288 in
private def p23486 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf942d5857498071bd43098ba49803124c2d682d10ba52ffe06c839497fb0f8424183f897f70f841fc4bf985ee0fd25fbc0a703252fd60c980a702112fce1f083f497e31aac3544bef88622fb655b849c97cf05040ae4be183222f7e27985fc97b72eac0ae408d85860b62045c49305a615442e84005811600140464bd18c261bd432882d89773100424e4ac3824618861ed86209583122c55f4abd89162af255fc49d0d461bd455ec6f30b892ae60c180cd035118be21583db0c5d2ade16b8ab38d521aac32c4ab18d462abe37a86f2955b1684555c48b058e1712553c48b05961712547c2c90c512a36218849c95131bcc37a865105ad283e164846f0c51283616386288d7b1ba437346878d161aac37785b88cc302cc0318a848c7f1ba433446318db21a1a317c3f102ba18ae34286e90bf918a624585a105761b9c37486f70b89188e16785cc8c430fc434386d90c16064230dc5b9093a176e5dc86e68bb3115c2dc453f8aee16e2292c6ab0c3513ce374860889df165c25dc6a90d561b7225cc2c5174a0fce16b861306eb1bd432842bb8b4216e215cc14b17450ace2478bda83af00bc0eb426589060bdc1fb40c7855610dc0af4001818e2ac41048aa7038628345078aaf000208bc11e823b155a2afc544852501320af415f837104ca2a3c015811505660ae40ec861f0dc218fc1368571097e2b0a15cca0f141a2abc1048aa7000208f455f822f155a149415e823b15120afc1b884d30a7d0ace5578209154e000411e8abf03fa13cc55e426580720312127c6dd048b1aac301400180022adc0638ab109de031c5588209154e070c13e8a8f0056045413f8ac309c215c40ed826d01272fac30f401d8d8a1512000c209154e0ad455682650002082455381c3003a1b443198aaf03da2aac127824d0975007600e8623000208245538aaf03f22acc1048aa70386076c015827d151d00760008209154e13845618aaf03f209fc559400184122a9c0e1800115560914127824d155e2ab45608a8d045e024c31986d10c460072000c2b5155a08245538265056a2ab41048aa7003a12e430f8a8d0dc2094c0004265845e2aba00ec209154e070c0e981d5003a00bc015802909ba138455c8a8f15122afc561837507e5089613286bd0c41031e5f382b3156e2abc1048aa7045e09cc55982d503f2070c5068a0f05760ae4063861f0c421b84371862f0c722f94112826515122afc0758371018512fe275853e818f09cc5598209154e2abc0fc84be8187030c00380c6897f082455381c304f209dc5618a8f09c200ac0ec44bb95822a34049c523012512e602681c30976079425c84bf03aa176404944bb838618a431586e10dc6187c31881d50976024a113c40b081a2f42049c093044d0dbe23f83f8812f119c04b836f018917665ef861e86ef1a84330437186e20ddc23344ff8642006a179c2df07d60bca111c1c3045e024c11186330da2188c0ed4001958213fc29180008a6f147429b436580820fca104c28515860d942ec82091566082c2ed46418312061c00d4001838e18a431781e50002089a2eccbe1155609ec320455f8bb2000a279c55f15890c3e1728375061d137e16f84df07d60bd2277c28d15650d9655781cb06ca2f7455c82df09de078400e803b007e2a245478231047e2ab455f82b70a4a0a1413d8ab115862acc29f84df07d62fb2277c36517ba2ae416f8aaf09a613bc2798abf158608fc1198a89155a00ec04c828304ea09ec5478ab1156603141f5802d17db0d7c2f082f497d71b8431f45eb8bd618121bfc46106fd1b3e2f286ce97d30b941874365850a2b0c0e5827b15660d9401d81e109d2176e2c88abc86cb09ec559827515620a0c547828515862a240138bdd15720b7c26f83eb0bc20bd41af85db06ca2afc27786378a4a14fa2edca8917ba2ae41428ac309be0a0c547802705be0fac13a8ab104f62acc2f082f5022a2abc5568be90bb617d431b8129025602cc15682ab04c92fa613a8ab103922abc3178be48bc3045432f85e10bee0a9409446bd8dc618e22f4c6bd0a71148626085e90d6d0896290822497cf0adc5564be5812208c41114be38dc618c25f0c275156119162f086448bf30b9402184f5061517962f285f897bf1b843174641851e2aca1c0c62b0dc619021bec38108b60df25eec1cb008613d40f046b38da2188a2eec5dd0d6613025edc47f087212c25ecc6f50c252f5e27883068093012427d81e497ab0b6c5e9c6d70db219525e8c48f095612a42e5846107252f3e364866c979b123c21f83d509610c36009800509e20c3250fc48f076a0d541ca4a1d89222eca2d8ca1d143e10822d7c5b10b5e1342294cba703620d2e0c1801a868b0d2c205834487e70b941f984f1061d149e294852708cd2f2e221816e9793110c0b84bc78d4a2f163748684978711dc1f78bc1831e2efe34386d90c152ef6238818f09362eee3048bb98dd21a925dbc34f06d12ed6157813702dd2ece18e8398976316b42e74baf891e0f1c24084ae975b0d541bc4bab8c261bd42fd4ba98b8a05ce30d86ab0df905a60b9840f02d12e9e0a7818103612e962468177173d2e8e0c281aa974310dc1528596973f0b145cd4b9d890e1094235849c9737051c0ce4b9988da0ebc1b4449988da121c1d7809b8862126204bc0970136119a5cbc1c303ad) (q (ReplayFast.packedGroup 6 0x123c25984af036a06e4333892299a7168423e8cd1885215fc667c597199b1b54665c6e90dce16e2664c6d50b252f5e247878f096612dc23f848107b20f4c4c28981018620dc4bf857f05da02cc57e8bd7160d159624b85d7131610bc4c4848b08fa0dbc24e86a30d4a1aa437a86e90d561bcc33986e70dba0a8c4c485a10916170c2a0847d06de166c2cb85050a1e15dc2bf897f130a0f8409b8bfd07f6260417585bb0a5e15941ce83d7077a20dc4c180b3176d331e246813f0339331635486ab0cb20aa416e4cc382362fea338c50f0b3519ae36c866a8cbb195416b46058c0a0ce432e86708c2319743084cc1829606cc03f816a997f05dc6504cbd81ae0442321c6d10c8531f62878c7c95832b042008ba89937326c41b4cbb81662b5261ec48f036e30f263ecc7d0d512ffe24a831d077e2ffa65cc6a90d561b746494cb7892a117c16981aa976712545d94cb5817a006a5d9c0e717650fbe1ed83ee92c3258436b4cb3836632ca2b6c5050a1e15b42b3897f073a0f2429783d7077a260441b898301660d3c1b54cb3892a0b0c06b81ae98ff31fc2ff4cb187b206ea657c1230c5d32b603280fa990713cc3294c6398fa180a333c667106d19ee22083e107f2046c5fc86a1130220dc23d8c628ccf0e74246896307820f34641897f1306260433380cb06260d3c37a867a9907258c1e0897f1906260a350c1b91799188623b86208bc7000c35085e2995711c40bb8c1f891a307a654c13f02b9329e03f83d70221300e2468c3f18061a8a652c0a70219328e030815e994312341658b9a993f2ecc4c14c9d8546165a64dc981018602cc1d78ad499331a9464bc6e90c12064a64ac50f19270a8c2cd45ab863a16aa648c44300fe044c0888095018a00f401c8c8f8686323620e816a98ff1b6463f468b8d561a2a2f9c65d0be519ee33d838a99171bd433d4161806202fa0acc16108020562602c48f036a3012644c457088e06425fcc3e117f1321e05983a301f132161f082649907143c219806506260e9c19e4c7398e60b72640c2c705ad25a6243896898ff195416e4c7d8d561b742cd4c7b823605d40c84c79853a0b5a612c495174630940d84c478856311a63bc6a90d56196416e4c7584c60b72639c59b040e057a50ec3bd143925a64b48c3e98e3039c4c143f3891a0fca619c3e1186531be15d8c6d8b2e316e62d86e69753122c5d44c5f886e317a635c43708fa0f6c091857f07e231a65cc859698a70f6c0918c5298cf16142c384d098cb04e4098801a98c702cc0c74c6186aa119a55fc48708de168455f4c5f82ba093c2cb4c5d8c0e064a62dc6e90da9316630786ab0ddd2ea65d4819c98af10f40b64c5587b6314e2bf83f098a3034c0884c4f88fa10dc2bf8ac286eb0dd416c4c4d81da0b62625c5510ba5312621e8bfc984701fc5e44b99978a1b525c4c07500d6006a5a8c487085e11bc30d46498dea192255acaaf0da51a3e37a868f080d29c62c5858d09a125a655982da92cf115c55349658aee165a4b0c6d912c1258e24783d3087e12ba4b0c6a70939257e36985968cb7197432d495d8df61a06364868092b7048c2bf862e922b0c1400d48cf816622165cc8455032520a6031815e86df2d444ad82a106de245441488cf12ca12ac21f844112ba001444282b100c62ad2467c8cf12b6108c1508487092e30fc0e086a9087a1aac4b186dd0b2e15fc4b3491596a20dbc467895b18922454211840d054206cc0db8885056225940a0848717da30fc60d89690d461aa435381230dea1aac36c89630d1e1b742ff843b0b36031c4ae832f066a101c5398a710aba30021b7c95b0542233c611895b05422d44467895f12ca06d444282b10282259c4b0836f0db2195416b82c70baa25a21b7c4370dae17fc2cb815d0aee15fc1b783e112c525864ad849505420b345c482c712d216b4625495f892a256c1508b51119e121c24b842f17da30fc4b486a50d521ba435586730cb21b742cb857712ce15fc16b896305860f840c285511802107c0d880d701ce20a40e08961026e2ff41fd895f05d602cc1a78b98988b121c6224c4b8aa2173a622cc3f0d521aac32c82a105ad2d465a88c45122931262118147091a0a845d286130dea17ec3518c3f12ca110421c888512c6311e091815c988b233c620895a9887030c0598ade82e71234165817298830a8425c4c3f885e11c424e4c3d87b212d25a8cb5112d230ee61a841f187315446004b51892a256c163818516a20b340d54b5192b60a840a582b1059a2d425f6c2a1058e122c217847117d930de1ec82b2986b12541688ba2986704dc1fc43e587ca119a618c3c5073130be2d08aa6985b12041e684ae86df046c091836f12c530ae0c0801a82e716840b98b9a98531bd43798aaa984f11c45464c2581ae07025dcc6510cb21bd435586130d522ee40ce4c2389722452610c3e106dd307e546813f0d5a067430ec65d0c39307624083cf0961192e36c864a983711c42188a8d1833057460bc6a7182b1b642ff4abd8ca21bd455e417382e62a9a609c6e90dce16ea608c5a11815303e20385fb0dea1a3a606c6510cb21bd435586130d520674224849c87e70fcc0ce4c0b858e2a265448aaa86eb0dd43794c09892a30225f7c2c717dd30261668ba297df122c2388bee980f1254602c2cd057116ae2a783928aeb) (ReplayFast.packedGroup 6 0x1a52339c6e90ce518d637486348ae71bd42b9464f8dea1a5a18dc64f0635198e32786628bef1b1c2fb44c18dc213022afc6e10abd1a7637086c28ae71b2c2b944c18d5e130234dc6b509811a6635884c088b31a7c22c46978d36116234ac69d08b1101e34a84068d271a6420346918d26101a332c697080d179e34884068637199418d40038bce000a2efc5df00052ae60a3819d891a0672546c4310937121c24d4a878876120c5fc4a57829606aa2e3c48b0b8d25862468b9e919f123c60e46f38886330215cc4950571137e01684de87cf124c5d8430785ca0c1a08cc3e7023107860e581e083d307340f444b5891e12d2259c48f096512c624784b0895f123c25743fd87c20ff21fbc3e107ed0fee1f083fa86bb0ba41ae430985ca0c22185c2e506150e562488394896f123c25b439789220e5a1c9c49107250e662488398873712441cd45d38926174a2e5c4930b95173e24985ce835f12540d741a9892a06a2373c495174506ae24a81aa835b12540d645cd892617322e8c4930ba10f1e21f83c68aeb162c2ba46db887e2eba35bc495174d1aa60a4816a836312540d84685833611541c543bf863a0efc1a4467b8282026e218848702be305c04d4679956a165a2b6c39d07920ef42b689808ce3188c49146678b42262a31fc16d02e204bc5c44623892a2ae230dc05905d60d0a309c1731315182617585ff8a5e0df22d9c6130dea31721e3c48f09020f1c258459988fa0992286c17702e5142637783f98d5619e21fac68b0ddd0cee2478c2c85fb0c4c5db83390c7e19ca132c1770321062e2d0847d0b710346243861a816f124c2d686228113262423e836f00ca223405b80d1130a10e421d898712fe121c54686a90d561b7404440d1861a1a1437486a501a225fc21f89870263121c61340d1855a143c068406780ce0cea05bc0b705fa17541b78065111a0ab44c4847d028204c44b1847f12b62612098c065056202dc17e85d506de22341568493131225fc033850f01a2261423f84af07b20f3441b8005018626040598a8681a310dc2bf830d1732166205bc065130e17fc0e081bd06de01944468989090e309c35486ab0dba02244bf83d70d4a1ba4342830d130a0f8433986a30dea1a6c21b82ad05fa124c3c4878b0f1a1e3c1fa82d1030a142428685970aee15e406883f907f6116c1758bdd17fe260c132848708fa0d3c1d0836906ce02dc2d9853109821adc327862703b6295c58d818b08b10346243811b026204e460d813d0362033606680d10035099613289808bff2624032888d090e309c35286e90d0a0c344c2836f0d521aac36e86a70db217fc044897f086e0ab417e86671836057c08d860900c20f5c41b460987c20dbc446808912fe09944c08437055a165c2bb860907f1199e09e813f186a248a304c36f111a0ab4249845b0b56260c1d082b116a90fd62438c270d521aac36e843719250c3621b847d18a5022621b82ad0ce101964c4847d06de019421184410886261c4bf850f0c1101964c483f506de0bf42ea866708fe26142bf84811302116c24982a300ca06e42528837018602cc04485ab13060e8c580827f15ed02264c089850f1e25fc28782ed075a2bfc57d84e7060d01964c0898506de12dc1ec83d3106e030c4bf806501660bb45428add15a600dc18680888cdb052c61a43f587ea261a304ccb9093b121c24e43f586de0bf415185ad131210bc23e8487093a1aa435586dd0d4a1ba433986090d461bd430983f5130a0f84336867b0aee04dc5fe83fb13020bac64985050a1e25fc36d88cf106d1b6e24981b307ae01fc491834902ee2e6c20d82c3189519ee4c4842f08fa121c277849c8cdb2624217847d090e127435486ab0dba1a94374867307ea26141f085970b3615dc282850f12fe04dc5fe83fb13020bac2b2883719360ebc05983bd0adb2edc4c1456587ae01fc0b5841d06910fd6217848708fa15fc24e86a90d561b7464e42fd93120dbc4c5848b0aca2234156843718d6261417e84390876261c4bf8c7d184d0bf64c585650ada2624446836f055a31ac4c2847f07c210dc23e82fd106e018419d897f07ea165c2bb83f917f2046c4c08159016617f4301c6e90c12065a1fac3e10b4211f436a86dd0dd21aac373860302b2046c66b433b87c210dc156850f12c2166c20286db0dba1b24355866d0c060cec0ac82eb02360fda17ec36f13120ab463589850cf611fc1f084370b42122c23e83d9036e248c0bb813f17520b0c4b0897f17ae15dc1fa83f917f20bf408d815d0bf6180c37a86ab0c261bcc36e819b0b86166c06485410a0a096431b856897af168421b8cce92c310dc15680670a1e318c0af467b97ae0acc1ec83cd07a6158c41b8981018625fc059850f15ad15b62b2888d086e0dbc156898b13121684245847d130e175c61386a30d4a1aa437a86e90d561bcc33986dd0b86166c2a0856c8acb262c4c4848b08fa0dbc2b28423088210f42218987130a25fc2bf850f12c2164a2b2c98b0aca19ec4c34cd78a7e0fe264fc1b502d91a8624083b506f119ee1b782a31312123c2d0847d19a6261423f8cd7080210cc4bf83d30d4212c441b81b5124605dc64f86e90c121b9c29f867a993f122c30a86f70336170c06480cb0a82327a66bc47f07c226242d0847d026e0fe42bb8cce99ab123c0da82b88ccf))) (q (ReplayFast.packedGroup 6 0x149c1c8835c98bb0a942cd4bff85da30aa5dcc35906f52ebe0a082a502bd1a66189838a8413082410f46718d321aea1adc037061108561ab846682ab2ebc4c0815515fe0e741ad888d042a0acc4c28989160225fc1cf898311aa0c343418bd918fa0444087805900ee2f94062813d027e19c2580c0810a36044c0888345007a0254062435b842a06dc49188d502ee223409f8155073a2624580847f06b52ebe10a8155073a22342408baf0566233c25a8985084617544c4898b08ea15fc5dc85a10d062f143188aaf0daa1bac2e185930b6a2f5e2a085050a5e15a25e0c6fd0a4a06825dcc30d11a92ebe10a8481036e248c46a8989160305541ce821502ee223409f8bd7095e10e41adc985061a2f941ad868300b22f64580819a86b711f40918bc1061908560aa839d15fe261c10a898107560e844bf898301020d6c2a3c0db02210d6e0aa8987042a26041d5897f073a2bfc040851b068a0e844c181bd17fe03641ad810d007a031210ac98702aa0e74446821512fe0e944c18c5d11aa2ee402c898908e20d54218878b0f1e2ebc24e811b02461a8c4c28bd918fa0e541cb840b0646151c6338bfc98fb032406c892318c704fc0bb819a977311c4218811101920364491813f177131760aa8987042a25fc1d2898306aa0e740de80d918a7154c1cb421595fe261c0aa839d111a020428d834505d60bdc4c2846b08622e743528bc5042a0fba615c46b0afe2e745e3cbc707d930762388bb9893a05dc3518bd903352ebe2378431175e032406c8923027e05dc0ad8bab03352ebe1cb85410a9e262c2d0849d0d462abc2e14b9987de2d4e5e286a509390cf61f78bc50d4a126a0aac15507b222340a0833d111a261c5d784310d4e3054317c2a502b90cf60aa862f15fe22343c5878f16a6016403680770102040c5cc898708622ebc353866b12fe3054351848702be26241e2898306260cf42c8868f089e2d425a9c88d028223544468121023a2ee40aa83d116a52ee64c38471111a05545d786a7182a1a5c35286730d4610c4243829b02be30744c44b57829e006a5a9c88d0c5e2d4c1528a9496a705543178aff111a055c5ad83d70ac625fc5ab821f066617e45a94bb58b4217125ccc13d027e248c3118c2b03512e5e231839a865b1a4419683ee82ab2234152815496c713c41854b1797320fb2112c35507250556112862f02aa0acc5aa8b17130a26242bf828116c92c8e2158a978afe11d4361cc6907e10896317815505662614446821582462352108c42b07b615fc23a8ba10da61b543478bc5065a0fb20aac987042205544468bb502b108460aa862f15fe03ac0f58b55152e0854108808116c62c8c5a1897f0a1600ac1128b9682ab18bc4c381551772248c02c888d0862235454686a30d4e322c60a815d0226044420280a7019203643618983189711541c54bb9911a10c409f8bb902b9055602c862f02aa32f449141558c5e22340aa8059130e23545468177187f1a8c5ec8111186303240cd4c2789362f1c1f8467b829e0462317c88d054a309c31788d507b219ea613c88d054a309a616c2c30361309e31783d9111a050444688d51312261c54686a7182a1a5c35286730d4611c4243862f086e0574090811d183b322c21b878d0f122e842cd857d0af20f5c4bf805d065e0ccc283868f078a0f44226898313020da41b38389015a147460dc5e30d3530361528c4697f30cbc347462f911a0a943174be5886e048c186862b02b52c6e08080770a5118be4c488d5111a18bc4c28be51636235433dc98908fa223433d898696372234152898911aa2234317898516362f9623f81b7087212bc4918bd782ee184e2ea8612963722340a08aff11aa262423e8059111a18bc4c28987151a1a9c60a81bd086e057408d8bd712fe2c6c0538a8d0d4e1a5c35284f30d46121c23e84370b360cbc347845103252f5e35286730d46322c21d851b077e32141a483451306260418882eb069e0e2c58083688c5f11f4091830d0afe2f1431786a5027e2a3449181b7130d2f0e2bb8ba0977b157c2fa4bb18afe2e8231ecbb102bd1486290863c977322345dac4371763305435384a0975f10dc2504ba7869e0e225d1c505043d2a362388a8c973f2fcc5fd813906150cde282833697370d9c22985ba9637035c0864b01819232920efc1df03ba2fa257fc08911a92bee18e83409587046c30146f586220c4c2e189830a820e62374c033006e0fda371c57702360fea370c47f095d1b6629785ba8d0b1224342463f887a18fa36bc48718351b462438c0c8d9711dc56146c9890e2ee2294c4950a511b1e1ed8bc28d87121c5de45658886159235fc2a1190116ae1de85aa8d6b124461841d789c6075a358c487187d14de26a8536809307dc02441c7838e2f92357c43d17691aae0da88be833f12340cf44a1890e1282136c1c904d907960e281e48453071c11442f185be0bc217ac2df05e907560e181d483b7070c0ed438b89120e2a1f8c3db07e10fb61ed83ec893f121c24f45c5891617120d1c48d0345066e246819a834312340d045c38916170a1c7c489071d0e262448388871b12241c641d9838607620e9c1c303a5199635586648c1f1aac307466f8d5619ba2f6c6d10bd91a6637186988d3f1b8c35f46778d9219da2f8c6c90be11a4636c86908d2f1b6436b46958dd2) (q (ReplayFast.packedGroup 6 0x199436e42818c0e2f6464582810335039619280e5143d0d960aa804111aa06d449181771312184c020836508fe055446a898908fa06d44918177037220dc22083210676258c1ce83c1130225fc4c180b3069e032c189838b0a07325c33e436582aa010446a8989036a248c0bb85030a72184c0aa804111aa02240dc883708820cec4c080c301662bf404183d30a3611044c3834506ca223257ec981130a25fc1768afd09e20c1a4c3c51b07a60d222f4c147033514e60aa804111aa26144c481b5124605dc2bf861302aa010446a81b9106e110419d8981018602cc583450382aa235415780888083140c0aa8041087a261c4c4846f15fe330c4bf842d11aa14e424e86a317b22abc2f4813702d9332e5dd849c99872bfc28181550082020c29c813702d1326e5f8849c8adb139c10f45038082261c0aa898908de15b44bf842d093a1a8c5ec8aaf11aa17a409b85028bd3055409e841f029617a4491898b02ee0674161866b8aa2180e2d685d28a07262457f856d12fe261c216846f093a1a9c29c88d50d5a17cc33586a3155e0554020843d02de016403e807900e220dc0df83b1092a061430180c901ee02cc4c084830a060c041fb46038f161e3c3014503930e10b40aa8041087a0f843c5878f09060fdc175833906220c4c2108983076e0d541c984670a0616ba2f4c155029617a22b6caff02aa010428d80830ada1aba629c31d07252fa6229836a97cb0d3c3274bcf881a107c0b54bad883e05b25d3c313174d2e6603e821e867b11ac21283ab05da0cf25a9cb5307e12c060d8878d81ba038400d4789876e0d54629468586261a122f4cc2f12450bbe1db8bac8083261c020897f130a2e7435386970d4a1af423584250f1a1e244c4857f17fe30ac17785930a0e17a2301c6030a5117a65a885bf0b46169426085e8951b168466546b58d2e164a28fc51f0c9d0cc62a986b484130cc4282833304112a1603e8168911b102c20e816e8c070b0c1688bb5131513d609e819a8083261c4c2846b084a055446a80890a36010427a811b150a2604301839d07ae126c41b80c30d4a02cc56b8bc507e216441578ace8c0723545808c9a89eb05540b1c083055e05a2020c8d50112146c0aa8083130e261423584250ada223408d8163150a2604020883701660ebc24d86030d49010628d83d7068a087c02084f517d12a1628d8155010611ac21283c9068a0bac5cc488d82aa020c29c8bca8adb110c20e814b06920f5c0df4539855e055218fc14b02e10a06202838a82ab26242b6888d02aa20dc46a831f15fe11f429c8985056610e423f839d07a60f341e084b312fe260406189830ac6018c21a80b305fa2a1417586e917e60fdc04382810512086602a82188a7323544468155106e14e44bf86b980c605045f245398ada235418f843f07a612dc2ea8539131515b644689870862055441b88d5179e2a343538c150ada25fc34ec063175d15b64c38989111a23540aa8837179e2a34352867308e20c7c57f81eb064e146c66189811936030c059856d15ae2b7c26c85610aba175c56c8adb0b8214c427b85110d721a742a24ccf88360e6a661c88d11aa261c54686a70d2e330c4c28bc3150d30360a08c0c998723544468123130e11c42188989179e2a343528ca1978a315263ec2eb06d12f3e1ce8155106e0ec41d783a912fe26044c1831d06aa2e3e2a9839292bb0e244ae85c28cff305433f431f863e05544c481c1094a235423e888d106e2e3c4bf8063073a10d41e08983079a260405982fd05d612a4176898517e60a1c1fb4b8f863e05541e981c0958714bc2b34a2186d6259e33b860c8deb0144043468581961a12370c5ad0b991aee34086188d3f00dc018837c8a3314645f4468788a6170a300cbd9155e101e4b38ca0864310e4370431f82aa235463e898903760c7c4c080c30642262c203847f0a722612203c98918fa23540aa81bb063e260406183211316168441b80b3111a101c4bf8063075a14745c78a21130a12ac21b86f50a4e3202203c9810642262c2458aff087e146c29c8985111a10dc0aa8837016611f40a0840700b232045d785770bfa2b0c5fd440786920d14188831d05d6260c1d18a21176e19dc20345398a3a2232190c155106e02cc247888d0baa0c84581845b075a0e8c4bf85ab13050c7e24088d5111a0c7c190898b0a3a261421c888d12fe055441b80630b4214e41d3898306aa10dc5d785fb155e170c2a080e7072d14e6446843702aa20dc4bf806311aa14744c28c810b4222340aa883700c610dc2bb8bf305d62ebc2fd8601155e2f3c2e183390a820c441898225130514762d0847d0afe1a1c18643218baa2c8c257843913090c7e446848106be2bfc0f5878b0f1e0c9c21f851b12c617544c5851d130a321454382f706820c8418f85870b0a319426883590a760de228ec5a1086e11f42bf830d0d062f143188aaf0daa1bac2e185930b6a13dc28e84d50a2214e434f86ba971f26044bf84af158a10e44c282ed06b62e3a660c5a10b852ad61958592954f2a9c55a8ba099730f6c1a4834506220bac2f38bc507d9093e5d7824f18b931c60c281b08deb122c21a814102b617ec557868f062631c437a4b2382460a94591467f8c2e19fc3424c81975e093c5d04bc185962f045534c7d82aa0702633c00d010d149e2bb8cc28723) (ReplayFast.packedGroup 6 0x1384136809303b101a6511801f00d2280a0e3c1ed03f607f452f8a1100aa29fa034c48f092a09ec52c823b06de059c0de401f9406291c5008a55003e0dbc15a8a5c803f288c5358d1501d62954523848f092a0ad40de821314ca054c50881c7003e011c03485ed0c6529765358a230462299252ac48f092a08140de8a0503df07bc02a81f8940b10642048283041e05ba102c20514d5084e2478495140a06fa107c4e9042600d40f04055841e0152523ca0114f228b653582d514e9281603e81bc94072804526402984f609f4139827f146228b451c8a47005213840ed81150ae2187c5f5826c9403124c24785d6840729a45378203141107e650281f914a607fc50141f9840607e45004a0594ce29540fd8a04840b29d41028a7e94b706fc082816e949f348451b4501891e124c2eb8a6a82cf293452c816703f628420f9c93905da24ca0f7c1f314ce294c0f78a5a83e707cc52781f914b907ce0f981ed14a90156280805503d1348651981f31479341e24784950379027e04f8491092a091c10b81011a0d347e15781bc9a3b10b44d84d1b820205ba68cc17708e2063a68bc16f0379199e21286669a2b123c24a81be9a0f014407441d38052074a114c4410965024604882288c7317e41858037043d08a629182670c7208a2554c09104512a9622081b9119d152e18983a5071503f601880fd1a0d0c8e2a5832307252a8e2418355076e14f41808378822f10b41d2849a813b045c04e801a840310b42504075887a01d409a816a83ef00ec06241f183e207f40fa8207154507c60fb820103e22aa20fbc1f71549309e2128c2699af17cc35640fb816603ea5bfcb7915ce08fc5bf4b6d99ae166a0fbc1f716d9065e23f8439096506360c68449032d344e2378d11885e1272687c40d0115325e28d8c969a1b11b424d4d07812a0302442c6a50ce613cc23888848ce310c41d880630942305c5d745118ce2144201fc03f00860fda661c147085e0b2c661897f92fe1272170c021198e0684228817702fe05f4023869102560b845de4cab8d2e30546834c8588762a1c6428577023632aa0e4c1c503920a5a02ec50700b9186630c86810c2e123406583130d22342e226838a9a1310dc0ae4d07886e2e84293815c940f0f5c28d83488d3712240a084370626018c34e8a07181d118e1cc8397083a118c0d845e58876321201cc039007a0fda066cc5b019a0d2e62d81af035a05441a543df8b6a02d45f440ad8862127202ec3ab08de10c4243809b02ba0084197805d06661a3c22683df06d20d9c298869b0bca02b2682c0810221340e0c281ac9a03103c20e834689772e8425d8130864b04fc4c540d5864a03541ca4ce38102338a18dc4f9063533fe12581b098b706040a781aa96a711ac5a9467b830219ea057c59718b616fa001c0af000533f61a7838c99f715dc62f4987887e261a2e7c4610b9d33e619583ec96af05445ab4ced890233b267bc123085633d60bb8bda8d8710a43614cf3885210cc4534cf18a72166a1eac43f07aa0d225e4c437179131a62bf8c6897c712045f14cef887e0f5425b4caf88ee050465746d988fa16842e185410db2159a676c3cf096933ae059847b032533a621f83d3096d1a7621b869c99cf1224189853898d331a41f64ce58a6a16ea671c51b07ae0d1266fc42f19bd2f6e09f8bdb198d3386223849c99bf10a421b88b09833306424c4cdd85da0fba66dc3f5057519e62d086790b8933662cb8cd78976126a665c3c10969330e224844717512a5e2148a969957050462f4be3879a12d231ccbe30c71328e2bf84290b2d02b609580ad0bc5325e18e83bd06912f862178cca84cb11c413246d1858a051c36882d6979330545d74bab81662be257fc2cb19552bf62a7822495a72f840ad498b82461b5a4c4c1410dad198e2bf85b885e30f440864007800e021a054cc0d175632fa001c0b301520bc4331800283bb077410f4985977604c24c1c45b095d26061568ca292ff18043514923876e0e5a46ac2e908cd22362bf8b50906f15fc553478f8aa20f9a333c46b093519962a783928c9f15fc6404627883e06c2203c6f9080d0c6e18d80028a33079c10b44f18d360ddc17843658196066a0aacb9d0d4e1a5c5d840898cc6189a020c155011204dc020406582ee0672020c78f0112010423f815508820fdc5fd84f106ca235403282af02d21ba4041830a83070f34159408980820d940aa8441011212dc1ec804106ca055422084b30902260446a8c43106d02263c7898106ca055428c892302962354327808902aa052c4c2847300821104157866502e2188c0c18059010620dc0d4897f01660eb406f842705da0bf44c1464f91aa02240aa804108820abc0b64519930a1e3c4c4888d11aa022408d804102aa04cc157864f130614644bf8427130211cc17683ef0d062abc4c480410baa30bc4c5451988820eec041831d068614641a4464f91aa05dc4c0834f0852123423983db00822b4c4bf82ed07de1a0c32785d50ccd2b4e1b28155008211040418bc9083a261a50fc0cb0d3122363c783651119184e30983ec911b26044c2815511aa0224157816900fa020c03c8837018625fc18480b305da2b4a3c7c36502aa0104220878b89020f34258466582aa0104220878b0f1e04b409988d50036022403882af02e1184e5e28cc88a73)))) (q (q (ReplayFast.packedGroup 6 0xd5c0484295852a19345f8852515092aa651686d30dba2f645f88a8592c22a0e224849c950311bc24e4a7f885e336253dc0cb08660b140a38619034119fe09f867e94f317545f14a7784560b0253ac4010b2d29be15082dc94db11e45cd4a6b98b2064a534c2eb0c350a06065834f0502064a50fc5d5032d140e0598503143d299e20f85b694cb0f642ea84b694c710a428088f494c302cc5108cea94bf0b242d08a8894bb050416281e094b70aa413182da8da310bc15086d08843108452a4a5985da2956214847307d9291623c8ce48c2710a430946fb828e1a82340cbd50b2d14ae065834f0592293c37d86fd0d021494522840503410d76295835c94a70e8c5db4a518b5e119a527c2c91769291e284836c948b0e8c1c54127824e0db250fc3ad069e287a108c2110c9d1e3e2ea82cf0f1d290621c8c20947b10fc18e83bb068513fe17384fe8a7320bc2bf8832848b0f6c21b82450b2e0c4429c4a398622261a51bc063083128d617581c48c37046c0e24245886e165c36a86dd178a09141f6861b02bd28ce1e089c886cf14d41b34a318caa0b6a33fc06301960c4c33f80c6944b0aac21b82c914490f0e2ea86e0844f17542a783c11996089c25740d587860352517c5d512c5049e1758577042d013e027817d02fe177c2fb8126945b0a842cb4a2b8542051c1f941e185561a5c60a864b07222e840f080c7052a0a642b8811504da0e040244a0384ba0b72344c4790a6a0b5c1f9865308ae304a2c7c5510ba515b6040834888431a0434443098a9e280a183c4c9099a163c210403786120c1c2fc80370ad928a60318aa0944f001455044598d221162512c5970da618ce5ec8aaf0c650cfe21c8c2116c60712185c33f0dd20c2a511c42918a9286e065838a8997130c2658588943304fc1b24a17881a174a4efc4290866277a502ca05185d285602c811094270e846864a11828e1d541528c171a112826152814718bd28161b086f694070f141cb44078c2e101a124c5a1176a14d41244a018a0a2b0a4adc6e5155e30ba10cc219043d1d663ac86e48433086404345738a6a02d41b543bd877a15ca2d5c14118310d8635e8bc508f210a42bf83ed06c216aa3e5c3ab05da2f1c24d4759955e2ed22dac53502010d861b085b487bf1af433984790a6a0f7a3aac46d01591b2e6548c17015919965ec8aaf0cc91aa613082dc8d430b241f98457151119ae2dd8667888e2fa2332c2c90c67171422b8cc68bdb10dc155859a88430b9c1f184208bd310f409786a883bf077c10f454d88521532137c26f029204622dfc40d1759151e1e285468b7b102c64645b7859e19aa2d8c3d3096116ae1ed84730d2916763aa8759003515d609b85488ae7154c629454d962e16722a4c2af150914b61668d028a4715fc314450188f20bb4634439981b6155c1cc44e987ae341226ec48b155e1a3c22785c489a711cc66e449388e225fa235c4371301106621b8c80882f10b45ff424f886e093a20ac147178110262358c2687bb10946154391886e31721c4c437175d07de1ee8572813302640fb430f886e33ca0ebc4930b55070e0e181d6838b10e40e2427184e215d216ac47d12b5094e2d082c9158109461d283130711028623380a10721093620e840f0a3615741a442498dee1af42da422385ca0ba43504217887211fc5f9421385ca10f409b83f6840b0fd408042038192016408441f987ae07e20fec1fd07420eac3e541fd8fa60e943e441f985ca0b9c03f8443068507be1e282e905ce19920f6c46b1932199a0f0c2ab1a11074e27986bd191216f20e3c3bd15f5071623f83f682cf10ac36541018b6e111c2df40ff819617a2049c44708ae307a048c22d0a5901a62a6854909a1007e0b38a010126007c5028d071499007e0b38093140228b400f848f0832125408081c5038e0ad45268a6b14b229940df8d07020a03fc03486af142228ac14380230122088a0e3c093148d07161b78a6b14f2296415a822f14c9059e0498a01145a007c2478495149a29ac53c8205037e341c08282b500d22994141821f14b208bc1b74101812607ba024c1c5009103be1378118813f09cc160409384f6124c24780930bae29ac0e38a5881272804049827b04fa29640158a2e8123134c27184e109ba29ec540803d061d00ee274803b03c101a62478419092a102452d816c805331dc5ce401f803e027c04880690052007c52381ed091e106424a8409050606f468d81be812301a4014801f144a285451e8a3705aa08c45208249146901a6014801f00d202445128a15148203bc1268a4e81df28f41248253049a28d45228a330a462aa431986b303a628c41478275147102460348029003e024404fca0114550246280848f092a024408081be8123123c20c8495081202440de816f0506059a048c415082e123c20c8495081216c468b8a0901de080c1b78283013e085c5318251012229da0b3c1f906de093410b40698052124c24785d7145900a6014827b0926123c24a81bd055e175c52c8a2314d6059c034402984f628545188029047628da0fdc57104d907b60f681fb144e294c118824914a107ee11d82351452092453041ed9426286c50b822f0492286200fc493091e175c00f406984760dba00fc01f1406123c24a8d1f00d229aa049c27b04fa09cc13f8a59145e29b45418571022a) (q (ReplayFast.packedGroup 6 0x185430b84f3182a2fdc210815e84d3080c0bb802704d20f6415983870733313c0b989ce870f0f6415981770baa29942d68ce916ce10342e685cb0586153c6638615178a0c344dd89b1073e270a134c20302ee042401389bd04d20e741b3c041017214d4158838112ce199a158c47d06cd09a60138109040626f409f82a502ee05cc4e9843708fa123415889710f761edc07585b708360e644e2845913660e7c189838714862d0c67885a50b4609a4283850b0a41116620d840d0a3615b21c3c34f073e0c4c52184588563009c08482a5086e04fc0a9848d03d60ac451d8b550b6e154420d8b59073227141c283870d22185c0cd4203804e04240ae820314f20f6415988ef0b4220dc4744203854a04240ae83d90405108602c811286cf14d41c0832598b216ea101c0270212057415988e5086e04fc246847911d215fc280842111c5057601388ea8213009c1018109137e05740bb813f02621a8c5ec819b01921a9c60a83d1142a0e22084c203004e05740bb813f02621a8c5ec819b01921a9c60a86a50ce611c465f8c0d097628441c489d5139a15dc08d80590b6e04242a38111081a029c4e3839d064a0fea101c20302bb009c0ae88ec85c3023c0cd415d854a10dc54086a7182a1a5c3518bd9004e1d140a98367027e12340ae815f02362ec45d08cc311d215dc17088ef09062fec16185ad081a163a101c2a5085e2a0435284f302ee1a9c60a86a317b211bc101436788de009c43480ad0d4e305434b813f00ba10bc246836711c60a945d88389072228ec47480590a0a1a4421d831106930f5c1a44367804e21a44728417054a1d2202ec36700ba10bc54086a509e61a8c5ec817708de0ac4040865d828e30c41dfc3d717ee042a101cbf704050d9e02e802711ca21a41b3815511d10d9e217829b004e21a409f846f015a1a9c60a815f00b21a5c35286730cba046c21d8ba1072215dc28283fb077e0bac47383a1069e0d9c0204325869e31f202ec29b085e009c50f8a5f15021a8c35286a70ce61a5c60a832514c604fc4c589bb0f5e1ecc02e84ba94c7226c20b889e864b226419289b094bf2394527c8e9082e238a50fc3e9053610bc0138a1f05621d245278a810d4e30543518bd902ee0a6c101814709262ae40cd88a5058603242a88109041a096a527c42f15021a94279817708de2fda3a4c46f11ca1d243a28869075604fc05686a30d4a1a9c53f86730d2e305402e420382ee04fc0af82030335287e14d846f085e238c44c8177027e04c435186a50d4e2f642798c150336057c064805917e91b2e36586dc8e67110c237842f152e31a453f811b05d60e7464746cd875626c2365cbf11a251b1e181837a83bf020428d81df19c519fe2378c1e8cbb11bc365405d872215e42be805c8c1309fc0b445b1886632522ccc2d91906064a2afc2af05422d6a2a6c2ed0d8d009e15086fb004d14ae67085c484df061c13740278542009a27dc079026605a2013c4b9004d13061e782b288071304366438188f60e02013c403004e1e3c48944038da20a8425c8027121d0e0605c8192804f3104013430187a20df2027c5b704fe16fa013c04d0602054c0138381026e013c4844381809a0c040a98027009e242415080270602013421e8147058a0fcc16b844908ae194c35e85b90aee2ff447d868911b90a562bb8a74809b10bc54086ad0cb61a9c34b86a30c922f64150804c83cb16fc2db404d858a051c14a8aa912c20a642cd82db034215e40be804d09f607d4136838103c90c0662080270da221c4171c2c50556297432e41c98b0e0c041fe41458c120402013cac1004e054c0a28c41009f15fc23a842907b6123415082c5028e28b46348a970da60b7c0168bd90c921a3c4b081a10392013a108c2eb0a9905160a28c410f1e24320a2c02708820acc23f839d1882287c61b85b111ea20641e08a7b120d009e10880270556297a013c211149e1bfc32d86fd0a4a1bdc27982c91152009c0c183cd028a1ffc171886e86c7098416c42e382ee11f40c98c4d033d0516437817708fa064c0cf8143814e023e064810e804f08444548a4f0dfa149437b85a10592009c047886f05660f0443587f90a5621b2047c2111152293c37b86bd0b4230dc33f40278d7a13cc246817708fa064c2cc819d033e16ec04780270806050c0a2869502520b8c1b185f50e66157a454c4750afe2a3a33fc8ab148a2242187c429048b15fc5164211848a0f341e382b3061e2f8c2ea848d0cfe0aac09f88a905aa084447a48a99882243233fc24517c6175433f45ff89e61af40c98101014e17fa281c0b1032509163c78245115a0aac09f8503056630dc1ce83c107a62a12281c9ed05aa23fa122c78f091a11e4281867f055604fc620890d0afe22a421f83d3048922a6531890c8cff310443a45038f1e0acc61b839d07820f4c2818c411032241c33f88f48a0711e443a8805115e22a40bb8502884310fc12240458102044a01fc2ed08422bea01cc2ff0dd200e401f8044974f10a42bf80ae97370b1416b4b1797a20672113c2270a9e0f0422d845d0726106c2e5466b8c1a184433b86f10cd52bee1cf8ba695870d3c4b38368950710bc164813f0cca024c3518a8317512b061508a5e944711d45114a8590aa276433f89e686130d54184464d8602085a14ac14705290d5e268853b0123) (ReplayFast.packedGroup 6 0x42c1f7406b804e00dc08488a3009e274402ecaa5031d013e0138037028e00fc4e6842907b60424451804f136a015c4b9807d0a92046c19e88ed137e05dc5ce83d1187d015e0a3848d0546143c67883110626271c06d8330809f009c01b803f139a042445188ed028e05dc5ce86a317b209a40cd403f986e009c01b89d10212228c4768471085e127435386970d462f640bb87bf0f82051c2498ab90336275416180c90b6e154412d8ca704b2107c4da822b00ea16c431f8973041a079c0f2403780ae00dc04a8aa5007e10a423a83db004e0f4402e808f009e01ac36986830b6231544b8810b82361522035c147091a2abc3478c2f06220c4c03589d2809f0f440bb857f08ea013c5ce405d806e0f4404a803f085215fc23a848d00fe110c0a38cb90a0a164c02e86d502363282047c057006e02545528027011d015e01b8095154a057401f80270216238c1e8874b0e8e15fc23a848d028e050c282850f11a201f415785490226044410e84fb025a02ec02b801a828710a41ed85930c261b4c36e868f17e20ca424d410b806e0f4404a8aa502ba009c01f807f088610a42bf8475091a077a04ac03f006e0424013848d07a221a40bb8095090229e445285a10216043e37b8c2e821710a42bf847507b613cc5e2869507da0d341758bf706f502560bb83d1085215fc23a88a11502013e1ee86a505d617fa01fc027006e00fc552804f11d205dc4e5846f085e2a0435284f317ee1a9c34b86a317b20f4419689b1028e16c40cd896f019201f4085406b95fa2712027c027006e2a940358095011e10cc241843d0aea04dc5fd810f12e2050c3698aaf185e013c4e9410f8aee10cc0138a810d4e043c2878493009e25d2087c6970866164a047c47d02ee0f444d98147085e2a0435186a517b213cc0cd8bf7011d025601b806b154a009c0ae88e308de10bc08786d30dba2abc5f88361022e239c06d830880d704dc2f2403f806e0424013889f0982009c084886902ee22842378037007e22642198a810d4a13cc5fb86a317b20f440a382e0807f00dc2418109004e17945e6811b114221a42178a810d4a13cc13240378212009c01b803f1136110453289c10a1a239202ec5bd02d20d0c14d8210807f00dc01f844108f2017401383d914ca0cbc2bf842904060d9c176850107da184c14d86830a1e2abc1b0817700d601f40888113012a13ec062406b80d625d21b0cc2f11dd080e214857f088211e4246807f070e05dc1cc86d5178a0d8462a85a102361524101439980fe165c2c9829b0a0a308c20e83d4840710a42bf83db091a25d464e82a3028e1b4c1018c68870f10a42bf848d11de051c6178cb90df2141435a436791c626dc0bb806a865f23a44e78177185e0b2c0a386f90dfa1a5c29281a3019209a44d885b112de01f408842698192329a01fc03700ba0424013889f0afe009c084886902ee0f6403588a50baa299467484b5081a226422e85cb0a82153c01f889c80d712342d08a0480bb30dc01bc06b004e01744e584290afe0f6c0ae847d021222842468147006e0f5c03f8443197214142c986130da6080e175868f06220d0a01bc9cb085215fc1ed89bd13660bb428083ed0c260a6c15186830a0a25c4347854900fa0cbc10f803705122aea02ec42f00d6009c246805d040623944dd814707b615fc1ee8a810d461a9c196868f0d2e2ad44d74203885e080c5408269065b1a9427986a317b205dc237807f0cb909a62178a810d4e1a5c3528bc508de09a42bf87cb18aa046c64e854912d509a60bb82691361080e237842f091a23a4527857f07ae01fc22181df828e32e4399851b0546234202ec42f00d60424013889b00ba227c2bf8417173a226435381df0d2e327444341e58bd2006a0c7c3d71921050e2d88c93136614142b2406f89da13ac5f9406b82860424013806b031e10bc03781e50aea124c151897483cb124c452418f914215d4151897080df01ac14d806f026e0792037c143021210bc54086a509e61a8c5ec8177004e051c55c819b05860324037832d040501ae0a18177004e01ac2eb8b5b06ce063c0b989d2831f04dc2ba843d004e10bc54086a7031e124c34b89b70b6225d21b3c109004e0174450406b8212009c1b388a10f7a1ee42ba813704de16dc2a882cf0b1a2f3c0358b8903d208ac12b43678212050c0bb8027085e2a0435186a50d4e2f642798697028e2ae40cd859b0586032403782030a1e0cb42ba826912d90cb644d826987560d9a037c47d077e01bc2db85510b1a096c27481e8840722643d387a5026e16dc2a8826f179e09641158b88831f1a9427986a317b211f40bb807f077e05ac06484f482870424013815d10d210bc54086a70d2e10bc087c575026e234464985b10a0a15944714109804e043c08489d1028633b42ea810f004e27540878027021227440a188cf087227341ed83c7136a10dc09f848d11da05dc23b8123059618cc66385fb0d06185c196815a8287043c013810913a226fc4768177086e04fc1ec82b3139a048c0a18c4702b60a6c156805912e6077c08989b5014e15320a1c47b02ee17ec2fe8bd909e6066c0a1818e821f009c101817704d20f4408782b314f20e62087c26907a2080c23e8177021210dc09f8027054a05cc16a89d31396120c1c3819b0192043c2db8bf7081a32ac305438788fa))) (q (ReplayFast.packedGroup 6 0x1a8c35286a70d5a13cc35e8697182a196c0a084ff053e057c623811b0242047416e805913da3094207841d0bae12ec1c885770af215f4282899b07f6012c2dd852f047a08443d288548423189c50385f904222dfa0a1c17708e2050a131c9c111fe098c4a5817708e21ebc3648c788f5f270413182c5129513ee5ee83fa84c723fc13184fb1159098e4e0814b05521ac41f386ad04c6196c42a8cb305ad13ee4e088ff0d621ab432d86a7182a1a5c15484fb05b91e963d789ed0f4a19c44ec47af8d4e305460688fe8f4b03ac35386971382125c0a981c117861e9438d894a8f4b10ec3538c15086e1f743ec84ff02360fec604852d05fe03745ab474997a628b2277c74909de06d4620894a89df27bc21784ef0d611d260138c0712951d162bb84f48e6704dc520471b988223fa1ddc1410889070e21f83bb1306314a044c08903851c660e081bf029631c238bc2c5053e33da0d1c1470596068a2b9c34f0ae519e62bf86788d0f11f467242518d46322c557868704a11c5623880b104c203b21f7c12307dd1b760de8036835b15fc5a940a1986a0b442d6841f014206b2284c5090b75049e30686110cee1bc42dd810108a6049a2e7c38108ae29120acc11b05d605621ffc5cf07fd1b4e0bb8cea8d9f00c4043800d01811aee1fd86b582360632342c0e318c918161d3869882b318140ac468388f602cc529465f98b2062a32ec185029606cc0d5465982960b34638464f94d60aea31fc25f195918f603c816e87cf331435840ed87ce127a046c0c901da02340d8428182ee02cc1d182808c6701f40b7462f8d2e328a313c0d70a59118660a8a308067052c019437989060bdc1bc439b85a6039c2e9846108ca0e6c20e81b08a4711d42914619956e04c2309c11b1481180e2ec81928bff07440e782c0882f11cc36141a3882e068a2f4c23916dd023e04782d88b6732fc05885b28bb706cc33645cb836a15ba1a9c5eb0869007600e8846809711f422b844f0b4a064c34780ab09f2012c60d43478b7628041c841f1885e2afa00ec85b003a217403dc5a100870a84605401d8bb6208442d88130b9617a40e082d1029631c406488590d621a9c34b86a3191610bc2e0871b0e2a1c6438b82a10b6e0384073840d0836163442b8a2d0b3615f42bc81090f1a010c4278313074a152c283838f06a6177400e40438266141403d8331068e20bc0f4804303e117a62ed8c3b1041176e2e58199037e009a2e5c2a10b96208425c88128ba30b6430086508b97216c2e58c050ffd17360da814b0baa32dc11445cb842a1e3c42e42158b42165a0d7c21509a1028605085d2806706d422081af006606aa2dec1410c5d165e14f8c0a8b1f0aac54445758c4e174a29ec53d09a104b6374812c867f11fc374833e89e30b7c278456f888212da2b6cb4b161603b456f4129822a04a2015c4e10056076227fc29f17cd10d621a882880e7110c27f801b00e60d0a2b2c0eb00c6289a1e5c47b1482085c08d82eb1586063201cc07f0886120c17b85e5079600e41a1812f09fe02ec5dc454d82d20c2c1594547822a0fac2b881290d9e160a1b0c12906c20bd229fc42f16d914ae2388d1909e61a9424f4525885e3072290c481145d144e27483e799ae03e20b6c53f1481027616881850dc20f9c20f8cfe80a301ec00d403382e205b4028803301390a4e5968293169d14060db8ce889f70e44103838889eb10f461944ed8b420b2455e82d8894310bc250438d99162abc1c644eb886e0aac2cb44e988da0ebc24f438d8d0e0e3206dc55301b5134e3538141058e07820d7c14b036a06ba260c2c706eb0dd455644b5858a051c0bb8b16892711c424e445988de127a1ebc3d708b1124621789de884f109c2694445854a32aa0e9c47d03a5094e237825288430a946424417874e1862203c4290c9d10161d3868485fb0e7c17e43ff999e17420d0c1471751067e06583a903421284224844507fe067c35d8a1a87cb0ec410041a18752127c0d086a287bb0b3c30143d5951a1a921dfc5a10b75029611580a4815b17ec60a8bd90d4e02b42248cc6812710c409f82cb12fe024c2248ba88343322c5ec80cb0342067c2028c4a86630abc19843b9855e020c28d83b88757145c1d543b9888634040b743ab8a2613421ccc2a1058a0b6a1cbc3e311a90c8e2a78322870f2acc354437180f62f2a06dc0db07720d541cb43678bb616ea1b0c5f70cbd0cf6130826306dd0cc60418bca865f01640b7432d876e09bc17382248653146c1a0432386aa248a137c3e109220d541db832304dd0c0e2488c6085df0c0c1fb426989220d541db832305de14f429d826886130ec4031863c85c3046c67d426f95462942134c4d10b5e0f920ebc35503ad0846083856e817b02f43208370841b08fc0c94203824609920f2c2a51956101a0efcbfb07fa10ec2fc418f8632306a02bca8900ae0b5a0aec241168d050e36482d8825b0fdc5b18bfa8223326c32c410b8ca60b72084c12d04dd023e217808e812b051c16281a08073110c09a8038811f194432c8aaf17e214aa035c4471511015e32984f31911013e0278a5d0d4d013e0568449007f258452e8616806f009c01b8147007e273421483db0212228c02789d1154a11041ec8a65137e275423982cb11da05dc03589b500ae0bb44b9807d022203240d18615178a) (q (ReplayFast.packedGroup 6 0xc4c18a85fd049e10644cf8bc50a160cac02e89ad00e31754113405d9556111c2d385a907de100c2c1402980820b6c41e807100ba26a45ce86ad0cb600a44d682c714b60dbc3518aaf1556114c6458073125e052c3d0879d059a31c406480e7133e152c08489910f1a04cc198402985b620f4039892f02961e843ce818505a206c4014833d01ff15441ee840d01f70424157878d026618f2014c2a100e2017401489a880e7237c038805d13520c245ce407180ba26a416d883d00e2266427486a509e601cc67588de80e703ec497817711bd01c607d892f134a01c44c888df02ee01744d484710bca04bc09a811b09060bdc16d883d0f421e74039849f0a561a8c0538bd909620ecc07f899e80e70b6c41e805d13521e843ce839d075201cc4cf818904d103ee1e380fa89632ee403943e5816613a45dd818c81f72694020805d13520b6c41e88df029601c44c881370bca2f2c198899900b20cf41d784e919ae03ea1e3c04100ba26a416d883d134a237c238814b00e2264414d82af026e0cf42f2896913320b0c1d780b318e20324076407185b620f402e89a907ca0f1c1b782af00e105664cf82eb0d062662038c4b1125e0f1c1b78041029610f409b816f00f201c4356865b0542052c3d0879d05ae0b0c0848158896704dc1fd44b191be0c263518bd9174a010216dc4b10081017646f805d036a24bc620804083ab0a842cd419f888206d43c5405d808212c446f804108821e2c4cc805d107a0eb40cf82db0ac615842ae80b301862b6456b8acd15b614dc26a850f067a1b0415786b3159e07542c88ac9050a2b7216dc44105b5019649786dd00c90ae621c847f03cb04fc0f24065808220f444a892f00ca0ae4155813f0f1e10d44d686650bf50196020813f107a0aac21b89a915060c244d682c500c912c625989a9037214a425844fd829606cc60444b3896606cc368892e896700dc258c627125d0f1e35386970b610b6e46f883d09661204621899883af20f44cc80c31755067e41e84b10902266446f80c31975019609f819f17b2019446f419f907a264435182db13521d540cf81d713310b6e0a98199057306ec02ec2b905b6151c28884fd078e0174061844107a60acc258845b08be157c020856f0d7e194c2798651155e2ed42e2899908ae33aa2b7c01d0a4620f22afc2c3077a295c40e8927125202cc1d18ad48a8f0ae416d8ce90a22175460389308a23009c02044fd980e22f220bc52300390fae0a5836181ae06a215cc8d705b611043c5898d0572264c2ea8a6507d50ae602082db0882264401389250f1626341b082c305710d8623c85230c52263c2bb873285b70b6c1b085d5032e263c44780410556235c0918b5b04fa2c621b0c2db13260b6c447836100810fae621883886c308544c842fd855631aa16dc04105b633a41e985d50566219c46f88e1055610dc46d82c70cf10b6e1e3843f008233a41e985d5056612c423482db112a225c448857f14190b6e15582db135a31ac4d342db886e0aac10a879b0f3e269409182c7028230342fd8c150bd6192455784dd0caa1b7c14c85c50b8e13f416d85ed03ea16a4179841713310bce2c0857b0a21068e06581a282af055c46f416782ee059a147c177050332fc140861482b72f7c0ad428189e633aa137c2ed05f908e6218820f82822602105c48304dd075e0eb899e82d306e42b7409f88f60a0204ec5ad030a027404f4157912a24bc38b89a4812f065c658832080770f4c19040258f4a00ec1198025163d00f601e8096804b009401d82331682055c01d823317ba0a1413a8b3f16922cf42c88b4504160a3c5954157807608cc3d2855e804b00ec11987a50abe00ec3d2823902d200ec1198283004a136c1428275167e2c4c5a48b3d02ae0fac08a85470a6a0d820b4c169007608cc1798a93041e2d122afc27b163d0bce3d2803b047308cc58f4169807608cc3d28b1f050a09ec59f8591169100ee3d28b1d04722cd426d803b064e05a4141802d162108e61798b330f4a2c7411c828516750bce3d2827b163908e63d28b1d17ba15f43d28b1d051e1eba0b4c283050a2c4459d82f3050a2cec1f5827504f62cc42f08b3280771b2c54887a5163a14bc11c8b2f0abe1ecc01d8bdd166e2cd4141827b0666081c5888b3302d2055c44447b38f4a2c741428b3b04ea09ec5988b33051e15f6594820b0af91ebe13a8b308d971e9458e82851676083c59b827b0d951e9611e8237165d07ee08a81fa8e3702d400e46cb8b222cca364cb6b16d216445ad457d8b222cda11cc57d047e08e4597457d967208c45a3455f959a2b641198aca8a5306e401b44ef8d621a9c60a843709fd098e16b8655182a13fa0acc78d0a51012e4f888ff04c622b41558c6b13da056402589ee82b3098c4568437055615f4159839d07b20f4c1e0885513b2279c031831309de15dc5208159042d13be13184191159098e2be84ef13de175c131855f12ed13be15086cb09dd15f62be86c9115915f638d894b009627bc0db88550556050416a89ed087211fc22286550af91b2e2bb857f0e6627b2364cc41129606d44f789c111fe1ac4356865b009622b40d98855054215f6354899a8097270447f81530556012c30c421185421b2c651404b938223fc4f8826312ee0b144a58185058611c424b84870fae1f6c45681310862) (ReplayFast.packedGroup 6 0x5406b80be848b125c1ce83d109361a8c645808d01920e3c1c683130fa103de16684cd098a162424b85d708d210bc24480f7035b31c409e814b093a1a8c3538c1506f20c4c1d28a7d0d1d03de16685d708ba061424a824b058209cc18381a50d9100662d6839708d210bc172849d0d461a9c6458697182a03dc00c81ad0e9607f451683150e4900662d6839708d210bc24e80f70d4e1a5c0058019002a004c3a5875f061e167207bc0f70b5a0e5c234842f093a1ab432d849705ee09142b7857b07420f922bdc57b0f561ed4109872e8af70a8403985db0af61aa400e82130e2515ee3ca82130f2115be168818505ee1f0439c814b0bb6136e0d880c909b50f962d6839708d210bc24e86a31916125c1af8485035a1a94122867305ee0f9439785db0e1e15cc02043e58b5a0e5c24b835f090a11a4217849d0d4e1a5c35286bd09e60b9451685cf0aee0fec08d83e500e6176c3834245892e054c03941fd97421b8c2de41ad8b5a0e5c24182d1030a1034207843b180206c42a080c903f903de2d6839708d210bc24e86a7182a30342d6839708d210bc24e86ad0be61a9c34b82d1030a0bdc122872f0f82052c2ed81ad194606c4387811b053603242db83a900821034058816f00b203da122c5ad072e11a4217849d0d4e1a5c2b782450e7115be2d6839708d210bc24e86a70d2e0b440c282f70296176c0d880c9061e136e3d0871f093f0ea438a43fd8afe04021bcc7cd0e9a303439841fd85ee07f467e838f06261f220e9c78305ee127c3be81d306f210bc237849b0d4e1a5c3b782e5054228b4651857709b50de61d483a50e0607e43b841d3893e1df417b87270f061d04237842f03a6126c3538697174215dc5d8877902820a9417286d702360ff41bc84830ee50de6237842f03a6126c3528bc5061a1de435e86a319160b941fd840d08761dc457d854106f20f743c343798b421a1c3b541d385ca0ba41ce83a907420e9438187730ee21d0467181310ed21a941568c6b0ef22a1c2f283790aee046c29781d289b70c243bc449f8f060b9424f81c5050e085a24fc76f05421de43a08cd30f1e1e1a20ac3a3073e1c42204c141053e12241ed842b188e17ec557868f155a0c4c3e7438b853e31fc27f43178cee1bb452241ed8b421052046c7190a5900b621283a9093e1ab432d86a50d7a2f143518c8b07da10242dc8101005a115c22985a50b46136c0f6808d0a960e2c18b84f0865f046c197455f8b420d9a2a3c25f01d914fe3f6857f0fed14de2bf87ce89ab15fc1d9432985ca002c1738013087e0ca41e984d48a5706cc0a58c228a431d2416e451182960c1a285c34f073e11ec1c080b914410dee172800b05d200541bd44d797921952109c4830425015602a825a89ab02141a144b388820c1a258c1b707b20acc3e08c6b0f6912be35787b482d30f640b4446d87b206dc159444d892e06f2201c57708310ece2dc86bd19910dee24083cd017e0dea194c2e505ce10fc1e98328863702c464c42f785ee1dd418d87350f5a0aac20187e5076616b41cb847f0ea21f8c63587de85ef0c6c39a84370f5a0aac1d98751058a0bdc67a44038fc60c6c39a82150f590ece18d87350f5a1f8421884030fca0ecc3f14445824613fa201c31b0e6a1f8421887ad0fc62a0435286bd09e6100c155875118d61f7c2d6839709061f4c2e7879288070c6c3d68775078f06f4013431b8ea20c6c3ba83c70fca1eb465f861d0dfe2ab43f1431b86361f84247844102960c1c1e3c31b0fc217343d6875118821dd21d9c2c7157d0c6e3d687510d621a9c34b842f05ca1f8c1508a2d19460c6a1cbc495030a0e5a1a9c42f03590d4623f821286371f7c18ac577061310f425942f785ca046c09181c50fbd0b6e27986d2849f15fc0b3422784822dd20ebc481095d041e08380c282b30a9433c4157826e315a097cab11a2102760db862681370a84020407182820b1c35f806583c2195202fc0e70f11016e09f86a08053016c4978029112a050402f804111be055c5d2843908fe111430b405f80b600a4032405b91be00a402d805f008206dc4d48071135a01ce168818514ce3092038c029112a018614f8bee80bf189c02d405d82820e445fc838880b700a444a805d135210c4243883d02821e7c3cd82a50ce2264403089a5084210ec4cc846d09320ebc2d586a30d4a14fc04d8a7f023619cc02f805b0aee0fec17588df01661a0c08e8369089a0d4418d868e80c300a444a805d13520a940a0898b11bd017641e80410052225415288df00c21be421b814100ba027403880730d260d4c4c84071891612244d68071133d02760148895054a113c55589ad0baa0b4404e8a7280e7018433a86f90052225421b8141087e0f4c03985fb0d1e0f6c22789a5155611fc51789ac80e700a444a82a5086e05042358c4702be0dbc4d28059192e146c2108159068901860148895054a050460a8435188e26444d2843f08fe111202ec83d00522254152843702820c4402e86f9182a10d4235815f13220dbc02c898680bb0c4441e804111be00a444a80731322017402c8061130e0dba02ec83d0082237c039899107a610fc1888029112a0a9421b81410f3e1e6c063824f083217f428284d709f22f141a082eb00ba26b42ea82d10a4202740eb407380522254152843702821e7c3cd843500c6))))) (q (q (q (ReplayFast.packedGroup 6 0xe4408e8389008e177c2f186450c5a07ec0248296873702c431f438f88e2140c1b1871502ea0e3a1cbc5a50a3e16ea1c7c0c918590e3635284e886fb16b4160437984662ddc5c0823515e10dae23a85a10556334207dc2af0c79026e02082cd083e31c42068185002a002c2d685ff0136344c356865b05ba03ec19e435d977e109a1a8c45508ae14241b5433f8b0e2fea12bc1cd039e095a196c06f0ace0ca627384e517e508a60da8228864b2e240b541ab829606d40d5431588fa167c22e84f30d7a064429385b8860f0b3458042f78c8607ea119c233047608fc1188b70846708cc572822f15d508ce119823d15c10bd602589c085df15fc52c41a588f20692170c19908990b7e21583ee85ab10e419f402f89c600ba051c0a306b907be0f7800a8447088c005400385be000a144c483065902060408a0684a301b4628402f805e0bd2127c3af0a25091623d824508aa114c1928cea848b11ec059836b14c219dc22b86ed0b750806059847909e61af4675818d08ae046c0b641f982ee140a0f4c28509f5074e11e823f159106b624182ee834f12542338413035506961d18572833b2e1c581823f172105664a7857f12a904be49e81178afe24e200ccc35083e300200ac2d30aae039c1ff839b0b9215d2009c55702960b4c073839b0362106c5cb400b8016051c00c80150016004c17b410584ba0f9a009cc41002503a615786328027125c0cc81770d621a8c5ec8365020a06fc0ce82c30a4a032407486a7085e330c3e385b7083e154424484c9002607e43d3825b062607a4348807d07b612ba082c037004e1c3a074c199089a00dc013872f14321c3a00ac00b0032005407481050f821ce421b82ab02ee0b94162871717b6186c3f441058016006400a80e905ca04143978117038a085c08d85771411045e397824f0f6904160058c41003103a60cc83c70f7900560058019002a31043de401585ee002c00c8199099a0054262801306a2162429480e918821f043da870f0afe032c5848b0f095a2c341d1837b0f5503de2bb857f06120072060c5a10561006600c874a80c309842764019801600643ae87430ebe123c17483e300f61d9c2d68147058a0a8434483f30e9e05d424084668033002c3a5804d0ebd002e0e9801900c2002c39b87ef0f7a085403987f2801703dc0e9806100161cbc3a582a50961002e17b81d300c20414207811701ee1e2c194800b0026021c00a80c10e5e1eac3a5870f0cc21e9a07bc1d3025e0bdc0308105022e04f4166862701ed04be0e98105083e0b441e14117883e04f40db81a7025e03dc2d686e1094e0e5a07bc0f70e7201ec39e40f785ca0aac0ac81a5022e03da0d2c2c7155a078437c41598016004c38f87f7058e0ca4043869b0f9d04be172872f0f821d2c15282d50f6a045e0e282e1042d04163c781d300c212541838423087e10e408281170dce1cbc3e087b50f8e0b0c0ac4117836e1c3c39787c10f6a1e9c35c874a820b074c24a8307087210fc03082f7020a06dc25584a9022e1ce43f487f708121d7a08bc06103a60bdc07b82cd025e045c3e6874d05fa1cc2097c2c71719045e20a83a706f61c4a082cc0903a501860e984950296018425980190fde00643de806100f61fca030c1d300320b442d685db19aa0e5c38e87bd0eba1e643f782a10d52194c32a84f30d7a1a5c2e78ca30faa120c3f3405582821a3a016cbf305120fda00cc1d3092a006401680550f8e041439787c1030a10bc24b82e50e9604c40f886a705861a5c60a8c25081e07f202ac497003200b40c280550ece1ac4356865b022e1cf415582d7058601842078c2480c31d9c358873d0d4e305434b842f05ca07f202ac02d0032125402a843b0a2201843518d130d621d7a030caaf155a1d7c0308738822f12540824055805a006424a8055020b052c21e830680ab01543e782150e61015617b83a504021a8c189842f092e06141668c25027a0b1c26e402d80aa00b41cb859f00861ed444687c080ab00b41cb859f00321fdc29f8b50805b01542348019030a125c17b848506be00b4082811700f61d7a08bc40f022e01ec3f441178d621a9435e8185092e045c1668c2509fa136a08bc57f0315041617b8185003211a424b848506be00b43da87c1010b16844464055803210bc24a82f700aa02143f687dd14261a9c60a8767060e052c606873c810b015400c82f7085e125404281050e9e284c183814b09a61c92082cbed010b10bc24a87ab0e961ed450986a7182a0c1c0a58c0d0e5d01562348019030a0bdc1af8055005a04143da87c1010a1e9a082c42f092a122403d875f0fd21f3c35883db06261a8c347813d060d021608b857f07a900b626684c50b12125c2eb87c70e021fb43fb853f0ece03dc0a58b6b005a06cc39140558792006424a82e500160b9c009834106860154183814b0c4e146c04240f78f8e1fb43fb876705fa1cf202ac2e705ca0d0c1a080f70a82006424b82cd020a035c02a4105859a125404681a5060d03de00c846905ca002c173801501ee04bc1e48341068615641be80bf020a189a097c4cd098a162424b85d7172a14fc0978cc10b8e0b1c3e040f7899a13142c484970032175c23482f701ee2e5429f81ad04a2045a0d6c5370f9903de24b80190bae11a421782f709120b94166824501ee15641be81ad0016) (q (ReplayFast.packedGroup 6 0x2562089c1230856044a131c185059a309212cc54f143903a6206841f01d108e611f85ba83a3103407dc13301f5072e03183a7158904ee23b8c470c560b7a00bc2d1030a0b02004c1d10012005c0e5813b051506a622f81a8841f0b140a38b1683af2e943fd41ab879e075a089c29f04c503be114845f0355011e24484370d3a0e9c18985fb1916342c02a403f82261e3c0778047007e310443e403f808e03bc1558239007e2542077c04701de011c089820f00e227f210ec569095a159a107c09d003a085410e847d086e0aac35480b10ca2194c32a84f3182a064c1c4869d041e112c228805913c225e451c805481df22d403d88b2808f044c3c78047113e1e3c4e789cd0082027400e80ef005e033c29a85fd0dee091434e8cc1073a0e8c4d885411766270a077c48b013a007402f89c304b226c41e680b10b4211f4153818d023603bc2fd85fd0bd62abc35e86df04e103be1e6809d003a061416684370f6a1ec4107838912de016428d8987068a107417d81b101de1e32153c5a10c0e182c3088aaf0d2e1bc4138ccc107222f5c2dd425988fa10dc34e83130bf617f402a84f308a2140a023c93902ee011a089c27104b2044c15386b10d5a196c15d86bf11690aee138811304b20a9c35886a5004204444fe80cf04390a9e45889fb05560b340c28c25027a0b1c032c06505ad09c64e584711a221a9401089cd019e010212cc0730227044c12c801d03d6253c4a88021075e091429a892a8227096400e889f139624e40108113093109660de803710fa253c01081310d4a2544067892a84a30b44046403f82ee00fa11cc4b9042a254a0f5c1990376009a0d3c2071925044e16d86a4818305dc06040f18146069a067c6bd09e6173a05ec95b057502b605882610b31008601080ad11d202f400e86d1118e052c16681850362039c48083a909421ab432d82a10d52236a05ec4fd01771b4446340a581760d640c480cf014902b601080ad092e00bc07881090226061460384fd059a1c6400e80c901ce002c11c85ad023a16dc2a885ff081a106c2c581eb0f1a086c38a8091073a0ec41d484d10d3e02f44ed423981ce032411c821d0e2a0ea44fa84c113e508e6130821d805201ec4d341138eee1de44a8842f05421ac435186a70d5a2abc34b865b155a28b42cd89530aee141408e855104e2086c2b483d10225086e29d853c83d7026c01440f188e2125c3d887b5127206140a58c0709fa0b342178109060e1c6400e849d0266032407386a30d4a270c64584f3075207ac07680410a06097c22a896f0d3203c20f5c0b1008105fe1308a6e81e30cc44d840ad8042300c0bb8471005e1ec43da8147015a1ac429286a5019213cc19189c30196007408482cf0aa209641158b8917ee0bc2056ccc3139d011e4e78173139901161538a02804301140178431092e0084023890b11d22a043518aaf155a01cc486404780420504218849702621a9c3568c150cb6011c05680f1053e057c02c8185059a309420f8c39030a0b34612814f02a21fac3f68143003a1aa44d3414381ae0bc4095c0bb196903c624b8073139d02f617c8342815b04c435386970d4a1af43518aaf08e2125c2d085c30a8216842e085d7068d025610e827b0435011e0108497139a044403989fc804305042188497037a02f43a98757121623a44638a81053e0b1405686a31952057c33f8bd9004205f40bf80950256011c5de40bd828210c409886a30d4e1ab45ec8aaf0d2e305432d814303d608e4078893912a60a7c0af80590b5a0a7c00f87790eee15441ee84110722141405e8113803a1aa449540bd87a2044c12880bd0ad103c609886a317b205042188ba5183a273c0648323138600dc078423982621ab432d86a7182a1a5c0a08431047224e448d829f18e508e609886a7182a1a8c5ec8ba512de08e41c941eb81262ab449c414392a22e944e640f181960072022c497116601140788073116903c61e3889e808b21bc44f8471092e06f443e8ba5058a05dc0a184b90c2a2f6414e84f30d46222c0c9849308b2029c216839d01e2229c022801c82230a7c163843105ae165c2238110805f26ec01789e907aa23e2017c02f0baa26ec4f5807b13d9022e61a841f011500be1ca8945005e007401ac1b7187a0f6422f84b7081e0d82017c395128a27ac01781b5137622ac10a878f13d900be47c8ce913ae03ac1e288ab0aca018c0f58aa10d9e0d6c56f8b61016200bc59380350dea15b21e2c395128a08a422f81ab13760f1416989ec872b0e544dd43d5892e27a435882a10d5a196c4f583d5003a1aa44ca43d593d20f541e389ec87ab0e544a285db072a01cc4a243c7858e07c21e2c07b13d50e5662088f8872700dc00e4317862e0692016c5f900590c0e051846685d311040da814b02d502262408302805f022401740d981b20f14166855308c5059621e8165025908de174823685cf0b9c174839300150d2e17382e900160f145c7423785ce002c1e28394845f1e341a541d3804a08bc0e98b46845f009459c41d3845e2c920aec15d03a62c9411d8ad882bb2c7c0ae8acc846708cc11b43c3816211c41e14379845e08ec5764241878e2de211bc379046e09042f4423795c608dc57443c7970608d457943c397c2064a118cae716f208c45b943a1847e2dea08ec5550b1a0f72024c4bb054a) (ReplayFast.packedGroup 6 0xb445c80cf1946012c1ca803e8227000c0398896805b00b45f680031126200405882610542302c22382d8805b044c01686b10d461ab45ec865b03ae0a845d286a910ed00b60018893100200b443f41138226000c0e0852d0192039c03983468227000c035c073116d00b613084b4800731040168229022601ac552894900061afc021865308ae13cc1c0802880d708a4089800300d62092089cc05005b08a4001802d007e044c440877f0f02048c15584770d8610a4163828b181a05040c185fb0bd6137409d86f90c921b7c55585c70532166c2d484f703ea05e2089c09d005a00fc00181130452061c001422980f6000a100c4290afe0a9a0bcc32b05e5000e620817900061e3c138886282f331043c78201000605e41148aa50096027415080a10a6a24c2114cc05104d05e610082fd0006201404e8178843b0a84340400398821e3c001420d85421482001c003041a30144ac420d8006080421484770afe08742bf8429054228b436f865b0419087622081b50f16012c1e381918daa28b2001c201000605e644182fd12b1000e100847708520f6c1f7821d0fea22e44fc8123055632bc0a084ff0912160409d85fb0bfa01542798313063206440c6817900050876214857f05fa0a8451686df0cb60ffa100cc410f1e00b44a9802d040106a60d482288403301401f41fd85ae2f4c27541f983660e4a0f4c28303d1005e2d6801683c311dc16f4135887a04d20c1c14103c1017621b805c82c710dc0fe412788f2049a051c4790cd5028623a8ba680ab10dc02a404788fa07e2016c2a1014602840c18329005a011c23f882509ea04dc25a82c5174a051c2bb86170d2e192c5168595053210cc0fa885102c620ca0c1c0a3014200b4023819705660f642ea882510060fc443140a1980a00b402382b308fe123c1f0818301420f64401807110c5028e0238197056600b405183d90baa0d52051cc05005a011c0c182b307b2123c1f0847f014201ec0518804835f13d413f8156805b06bc023819701d610e43c582b30ac211fc1e9802d0052030c0ae41af80f6011c0cb847f0402301427a81370aee175415081ae8403011c013819705660e7421c878b07a60f042ea82f5040202cc36a85fd043a220c4a6894305560f2c14a8434843b065c2ea84390f1603ac0518400808f011c1948239043a06d4160421d847201ac10e423980f60876023878f036a08746208958843b011c0da83290f1e11fc27a81370aee0a841aa81af988206bc106c6a9126106be62086530caa080434b804b145a1794219894280af17941438a86808f011c0388056808f015c023878f035e256423f84390776185c5d241af808e1e3c0db886300ae0aac23f84390776195416e82610051015e023878f117206bc44082a105921a8402b83eb05ad06be023878f117206dc0c3c80300d70b1c150806b05f1034e1d38000808f1e3c1f98047042a034a034c5af00d20d5a069c3f30376025c25680d3030e0bd206ac53501a9061e23f843918820eec30586eb0b9e24c2069c0db001610dc155847f0872310421083bb0f0a250c32a860b00ce0b741f28931030e29041ca811b01a601b413c418788fa15dc0d780af02ea0832023c78f07e608540db878f07e6011c051c2f508fe10e405183bb0c161bac2e7883e81470b340c2812b0146167c17a8437055611f423f8439016608040c386d50bfa26841dd81fd069e0e8c33a8c7c808f1e3c02f81b706f610e409c83cd030a0fcc21b82ab08fa11fc21083bb0caa182c37582dd008e1c8441f825d106a06bc520811b191208e40c641af865e11fc24783e10aee16140578069035e14bc28a821c808f0b3415586a91342264c0238063074e03240008c7100a6021a1f9c07b07e63104441440185ea20141008653054220141ffc6a9112d0fce03d83f2830f1aa4058818687e706dc40282a108fa225c35480b10ca607bc27984570a050fc621b8177144a0b242bb861317b50fbe166812a8113082c2328185011206ea1f5c11b0caa1004520869712c90d56620807b104d0b06620882484f332940c640a388fe0f84247846701460b0413bc27704f22902197c5870c9902860c280a0865306e461b41ad84fa0ca209cc13903590ca613f8a40830f07bc329412b81ce154c1e0846281ab11f405c8127070102261e7847f07c20d5404480d5030e04ac363864083df11f427986bd0d6a05b2048c551059e095c2c5811d03de16b424183d1043602442b4832914e10c960a581b30c460c9206ec0dd065e1e3214fc29f18ed0396072864101110f9e29a80b905621a1c22a8a46826b04d40d643e5842a24821f1cbfd128d0f56534818c878f13cc35e85d919d50ed60c282cd07690f16059888509d10ed62ff8b00835f16bc0d7439597fa09560528c64846f06cc1f5410b84ba033c08541cd8906035c05282cd046e31c435b8151039a006c3748142839b07340e78254865f31940d640f5865e03d217cc02904c20be21c9c2af00fa0c7a112c55304490d862448be485b7032409e8c1c85b30b1c2cc82db05b10a7614e8c7486bb0d740c6435b881e098a180c0a706010d1e40288af093e225a17dc9ab04ba25ea112c3b504490be6163802905b202b416dc65108ae30a2145c2c705160a7c2304113858e044a15dc0e70cb10a9e66d83f0851710ac2224271813a))) (q (ReplayFast.packedGroup 6 0x247c06789188137000c01682ab0d621ab432d82dd0d4e305434b86a30c9200ac032843702a600a417e814109de12ec2f68389007e046c2bb81a70b6e10345fe8163124e026c17583c50199000e001806512aa00ac2db840d01c203740018065125a10340708261104600b40a982fd007e11f4015843707ae02444a08947019e02e429a86d50bfa07541c4833501460d441c040e1805a054c17e803f00060194496843705560b74290838b0ca615dc08d80cf07c500ae001802d02a601940de82ab0bae2d6c13f827d04e609ec5b58b19169e2c9c09081fb09c22fac30f81db005609745a5407d8a0a0e42032c02d02a6000c131841f027a103c2db806500fa00b40a9800304c6107c2db802d05561ac4356865b05ba098408286a7182a1a5c35284f302a604f44c5803f0d46121c20e840f02220eec241804b019e0e04431897d08a2020402e89e480fb000c2eb8029005a0aac35886ad0cb60b743538c15018e1a5c35186490dae046c0a9898b007e10dc03e84bb0bda069c2bb809b030e03360f18267052e0bdc31d4065800600b40a98263083e16dc03280cd000600b40a98263083e16dc20e840f05560b1c4ff847d05fa00fc07082dd0d520bec430808101b207344f189f700960e7c29a80b906a2142a070c02d02a60bf401f80030ca6195406783bb090627ba066c02d000600a410a89aa813701642828207012a0dba03ec02d0d621a9c34b86a50d7a1a8c55786d90a0a17b203cc14f0302309203bc45f08ca285c5fd406582820aac032403980b201dc036815f019a04f458d402d8072300c150809b0b6e000c016807900fa038415780390d621ab432d86a70d2e10bc16e859b0a0a039c13080f5104a03a41418b9881eb1ac435386970d4a1af427985cf19460082073c029194624aa070c41f055e04dc0ab80e9037d026e150802d00f2026c01c86b10d4e1a5c35286bd09e610bc16380e112b224c42e78ca31296120c4a9407d80721ac43518bd9174a0a8401c842f0d621a9c34b859b0a0a026c16380e70d5a196c35286bd09e601e401682dd067a16dc206841b00fa02b407a8105123e173c65189190122246a07ac36f0b62249203ec03900f201f2073c03900f22484082893081c328b4163857712b213d465189528137311401c407d903a041440d4039988201e401c8003054230444aa40399882026c03c802d0006255c411895508fa00e415085b7083e01f406e403980f2000c04d882312ae01e400182a112aa11f401685b7083e00e448e807d80fa03a435780e08073000c03c895500f2000c150877b005a0b7432986550d2e328c2d8894f128200e44a380cf1259038608d894f02b21b0a06ec91d04ba24b2056c07f0691026e03c800301d606fc013800300f225544ab85b7083e000c03c82a101361aa4496409b854201e400180eb037e00b432986550d2e328c4a7813702ae0abc48e85b1125a250406785e5128d01e603c8bed00f200b427e82a1058e026c0018a891822115c22380ad10bd026e16382a1151216840144079805a026c07c80790226039c009800b05a6176c35886a70d2e1a94082842f0e0a28b432c81090b5a154407085d3106614e420680cf01ba20b2073c6b10d5a196c0bf40798d621a94279810508e2039c07a8079036608dc63d854880f30abc35886a70d2e10bc0a587230e420a840c282cd0212166c580850500f2077207ac4fd1069039e35886ad0be6196c35284f308e2052c1c782610a060d8c1d483b105ba05d4161829b0362032407380f50886277207cc09b005a03ec07c80030bb6004c005814b10be0a8408485ad02260ed4418825d02160b744298655026a1a5c0bccca3003903e6016809b01f203ea089c0130016052c08485ad0b6e07441da40f9854216dc2d680130016052c08483b50266103432c80c905a606142ff82610162000c16e86530caa195c27986350d2e17c407a80f9073a044c0bc827306f905e62a88221045a090c538852f0ad2141428b84910b35044e20682d3030a16b42ff827304fe005c1fd822d060a29c207dc00301f613f443040fb80060a8413087f30fe2052c4ff82dd0ca619540c282cd0212033c34b8113160103de0c28306813700b40bc81d70b5a0aec00584fd0d621a9c34b842f029616dc2068109076a00a407d809b06de0aa464e85b1194603dc41c82ff0039075e27e87a3107e1ac4353869703ae00a418789a683af06140a582bb00160424183865901c2032421e80dd01f6012c059833d049d061e5fe83fb00960bac1e2417982f200b20c1c57700d505e627e8003107605e415d800b029604240c185ad076a0a741b7855101f610341ee4183800626aa0bcc4fd000605e441d41138226012c09a89fa82f3042432b85f10caa1a5c32c80e101920aec005814b000626ac2d68797133a16dc01483b50542103465180fb13460cf406e8c87132d03d605880f50319044e65189fe81af09cc33d406b890613d2016c003005a01ac0de80d7006e2fb443f40d7805a000c03581bd01ae00dc43b88830d621a9c34b86a5054222042db80cf1946103443d8091007d035e001806b037a00b401b887e80d7000c131813d059a00b406b806b05420b1c35f86510c922abc14c85c703c6150412d406b8226000c0358263081e054403986b10d4e1a5c352842f145a15dc150873b0e7a) (q (ReplayFast.packedGroup 6 0xf6c606813b0bf617ac17580550dbe0e44282832b0475006e13385d5003605340bd89d511de24fc4e081770a52213404f8ceb1392182c31881e502da273a0f2c57f14aa29641758a3d136d05ee0a681e50b4205ec12488bf126a11f409b81c505d60f9c020424988fe13d42bb804102fe23941658479049102f623c80bc82f7079415788bf126a04bc49c847d031609c4377811b0d1629540af82eb077205ea10fc5a1052a23a20f2c8ed127a26fc0bb85290502212a0a6c14d13aa23bc49f88a5138205dc59181f502db0354020414d815205340b688790313062449a41a387ce026c1ea4189917e11fc21c85a107761bac343804082db02a40b6804102ff05dc2d082b102fd05b647280410a6a256c0d0414d83ea0a8c10388788153228c49e80a902930ae40fa401b84ce1754247835f0902088c0b68441154a068c3e289d511de24fc426817703ca273c1f0813509ea04dc02b827f136e05bc09e8149029a006c1ac818908ce082c18a89c90c2a19f420241e5891a05dc23e87c307b610a42bf8621024a051c02080470c0e182c308868f0d2e18c4378859307da07cc1cb84f909b20cac2d184f083471754133822302da1104552848103ca04d40d185a109ea04dc02b857704fe0a140b7814d058222fc499847d08660ecc282850f043e245a160c50d0e8e19040f6820b0195068e09a87bf11da24f4425817709ea04dc02b827f136a05bc21981a3029a271c320820a83cb05b41e681e5055e22fc097893908fa062c2148271031e1bbc375811b0d161a5c1f68ca302be0bac14d83b9041224ca157c2af0a1a23a2157c5a1052b07cc30086e483cb2a94476893d139a212c0bb847703ab16cc020416d89020f3414a843703ca1f144ea88ef127e2c8c246813f03ea10e41598057037626dc033897501122724189816d089e1f1405282c103aa2904347857712bd05b623e84390902015c4db806712ea1f1405282c100ca05b20f2c29509020f3415182af03ea10e415981bb00ae079445f876d126611f40338917086e029416082a50129079614a82a303ea10e424081e484470f34111855b05cd0b06141827d0a323192157c2a303ea10e424081e512790a8e05485a10afe09c40918aa7117d02a647680a912790a5643488a5114609ee2868878840f2294165820681eb00dc0c08933127224d42d080f484df11cc137400180020e9c4e34267800617541338295004e09ec0fd88cc84f71754133829504f60abc2518c05054604dc30484f4855f0acc0fd82a3804e000c15388c6853b3014465427b800607ec4658529000609ec489429584ce000c2ea8299053a1d843b2887505460bd423c829507a60f642ae85610ac623d440c806315362a7454c85330a62141c2a286c50bba15e42d18ccd09d50a5614c800310ea0aac01388cd056624342bf8295197a206214ac29504fe2cfc54a80f316a90a8e00180270546233214ec5d504ce0a6414e82af07b20f0403885a100061fe4435886d062e219a157c2b3055301c4001886f054f0b1c291429d8532009c1e682b3053a0a8e3c5840f18110a76001886506d6231a14cc00312260a5e0388872852b2d945a480f3153d03d607a81f2851b1af4522428b88f200ba133c0030baa129c13381b9036a09ec40c800312262334107c8e104c2000c1cc820f0ca6112422b86bd0b72198c2bb84f5121909ee03d826a80c3018446d4271885215fc23a82a684d7000c4658817059200a413085d084cf129c25585d504ce06dc001824f055609ac03d881911c21aa4138865484f30aac354862f0ca909c634b8ca307762432135c00300e2244a133c5d504b7000c127805b00f60b8c46641fd855615fc16281fc84af2914461405b8556000c489805b1195093e001887300f621d2121c8e505de238a11dc345136908e659188a4845b20ac3fe8067108108ae091814e84532034421847d07cd088620b884a840f22944518523113d07ee22082e904fa0c7a0fbc00303d62192073c57f01cd07d601f88e883e711d433141e78006206440b87f906d600720f1c50f03c60ab444c41e3936226dc4da81df88ea15fc2148c6e801b00343ad41dd854a2282006c0030f71001e006800683b711741bf41d790ea018c47a41d5854a22920d4c1b5035107461508535014106a60a581a8836323fc47a839f120d032e40680cb11cd069e2bf88e8834311e41df4195850a0a0c0ef418f8b4213520c3c00308f611f44df40c18006273401780c11271060601b893c82ff05cc4df417b83e624d20afc15f0546245a0afc5a119a224e20acc0030e5a1ca40bd828d052207dc0c7868e829f11dc511868d0c621844375819508ae198a093c441017d046623e864e8227071421c847f0a9902fe0a58c9e806300c463380be8217143449d4105854a2be207dc3d9064103e611d83a081eb0fd417740e78cbe011a070c003016202e442140dd8c221bc42da40cd800602c405c884d154a270204dc535024d02562d08a4102da15dc636407785960682032c3bb0dd500b62bf802b88fa18a2001cc41000600b415586190586026c015855104ae1ac43538697005a00ac2db84eb0aee17b4282841f081a041460a86a30c921a9403282ab02a605042778c0d0712046c01f805907f601dc5fe82e5019a02540f181e7052e09ac08c837d045a08ac48a8a70819b) (ReplayFast.packedGroup 6 0x1bec14e406180060184104406580f60012029c2ab09ae1aa2008cc150caa2e6a002c00100b2001447680111146014c032846d1096019c4df80b308fe10e420c83bb0aee182c35a8a4080cf11fc21c80010dd21efc3e08057000e021c5ab800f01ed019600881f500a6010404e80050022228c476800100b2056c4254053800a00442ea80a913a9004660280050baa2754476893d02ee14a44258011088e01da008c1770baa07544ea40058022014c43485d511de010403381f5087211fc00288e508f214d403283be800b00440028053000221a403381f508da11fc21c86e9030a1d2c3a38057000e021c5ab800f060d019e2ea81e311dd014e00885d511de1684002816500da23a2008c00508fa17540338041001211b400880e100a603544e04053800a17540338041001211b400880e1000201642d0807f03de08ba008c0050baa019c020800908fe10e400086e908da06141118057010e003c0088053060d002623e81f5085215fc11c8271031e00ac0c581230a0a0b0c377872f07f21a2c00483ed11360bac176889907a610fc1a081c7083a227437381a5036e1ff2004c48103ea15fc21483db030a11f424585a103be09c40c7802b03160a6c0918125023e1b943778009155e183c34585c307da13dc17584d904d222742a1809d0ffa02c40ac819280ff0574033c5d5033e059466a82c3008201fc4e78067005d01fe0cf857f005627040668535029e089c050406d83e61bbc375868b0d2e288c08d81270536328a033cbb5019e1bda002c005117e1754477806710d20a8c0a44067800a175447788bf043e11fc27a857700ce02f44724067800a22fc2ea88ef043e14a43a5874703da05cc0658175041500162ea808300fe054c49f82a3007e11f4002818908fe10e402b81fb00ce245c000806d0ede1db421b82a504aa0252041c07f000201640a98177189e00fc21b847d027e08a203fc0050002020c43c893f00fe2a940dc811301e9020e002852901e50016000808302a606ec04d893f054600fc21c847f0dd20acc3c583d30ac6065416a800504fa086204dc43702a611f402c8177027e313c569803f023610e423f82b3038a0cfc3c5830a8107000404d881f10f224fc041847f09ea04dc2bb81c505d6010405885a10eda11f4000805903de19a437b8119198205d41f38541126a0a2402b893703f60e9c18984330671020e2d0848b08fa045c104815f005616e41ed842903be063c04186e50dde0a440d181fa8137039402080e102ee11f40bf81931382184404d85350de20ff44e740e58002088c020848102ee11f40798441047613d41f086e90aee143442687c5008e051c303861117b21bc41b285b91392167c072423b82ee1234286884d139e011c0a383db0852181c27985e717b20c441b28225139108ce10a886482b702c40a0842b0246056c0c6416d8afe05b2117c5fd071108a6569811b08062902113c11b0536049a10bc02f0e36236a0b2c14b036a11fc0d7411383722a9403f847f02ca044a104c9390006231a102c81f0006201a0fdc933000623020f2c8410006203a0f1c2a503bd068e347868b19f1044e220847f026e0cfc089417b806e21e2004c4c7099e1624004416d840a0c32057c577015d04ee471805711c903e609c8c5b045d03ce13d88a481e3015c4604089857e0c0a00dc09d102d000613385d50036000404489d511de270423e80d3114a03c40fa846d109a02cc02080d5813603540c68457023628d41f340f18baa2c8c4ea40898036301404480010036099c2ea80f9027611b423f819502da061402080c301e612b41e0856104660ad415f80f081e711b402080c30b4203840f785fd0daa10e4079822905d6058a0b6c5d504ce000404480f90276006c0aec89b029b11b43fe80b308fa16840d180408277168401f814d04e207cc1e981230dde226c44c868b05dd03e62ea82670002022400d874b0e8e21a4472847901f211b423f8195101a010429a81a10dca1bbc55783f919822ed40d285410586239c1e0846301be1a1421b85a1148202542bb827f055a0ecc5d188d081f316840a681f507a607cc1fa82428113000400d826711da26fc06988a3011207d4236847f032a212c0598041018603e4256856102b903e6236884b01e711fc21c82a50776182c0c6811b148215dc13f841915ee03cc57740d3836a07ea044c00104ce23b44df848b1146010405c812306ba26d41e9813a8003006c13385d5079a067c11180010f8a275447788a5086e2c8c0fa846d0566015c42689b700c602244e48489074e0c4c0a0869d1416303a000c223003617540cf8481079a099c00085a1029a11b421c80d308fa01040b68437054a0eec04a860b0dd6046c141827d0b76063429780f9044d05b60208057087204e41e682b30e5622643fe8089086602c444e81ef074e0c4c36a86690bde0e6c443816d0aee09fc14285930a0a08620b6ca41042e0a0c13e82eb066e0862069c3cd0baa099c00d819f044600040a682b308da1d1c434880d00ae238c031808901a6239a0a6c5a103ea10a42bf847504e207cc0c786ef0dd61414345869707da328c175829b068a078c0a6812311320824443414d8a0a0bac1a288e304122342000c19f029a07d4236884b1146015c4da8063079a0acc3df80890001053624588ed11460f3409dc141054a)))) (q (q (ReplayFast.packedGroup 6 0x407d4011800605b429a8040801f001400480070002003c0088169000203ec01f40118b42061c00183e904e2198c09186ef0d1600440dc806d19de03d2008c00311360bbc44c850104f5003e00280090006000400780fb1399003e00480050002000c0b488a3006a0a8a002c009000600140038001030e2134421884b001e00740008321073a11fc21c85a1000e210c1e083d3108a07941a78313086625742a08011045a20ac27a850f0aee0eca008c00106420f4c0d6847f0872001c1968b9f0aee0a1c1d981c50a0a18e2007c00310961684387870b07b60fa4138866303be15fc11081230dca1bbc14d82c30ffa2abc3458033198229641028541108205dc0e18361108900260078009000a001c00080110642065c23f83d91022201c40c880d037611e43a28a8e8023003c0048005000200440b4880710322034454801c8023002412d886911de0a8c474400f8012001400788170a5201da007c00900ce23b2004c005000e00040088321032e10e423f8165032a06b40db8811101a1fe41558b7d001e041c4058af90a6a08d45c58009170900460078005000200442e580ef0352034c1618103082e2062008c005000200d40f3880c801f001400d400980de18da002c0050012003c00088ef000e270400889cf0642065c0da893f013e28ca008c9d50afe23bc00389c1016623bc4ea80071382004449f8177008203741c0400f800a0004007819706420e7423f83e9001211040038195035a09dc09b84f5038a0cfc2bb830b0002054c07580070082030c01d80e115ce2b1c5458af915ea008c08a81ff025217d42fb8beb0c4a09b425e81d88077239447686ab07be043a008c001000e06a40da80d301fa2b7a007c009000a004400380eb0082038400080c315be06d4060803b051e01040038001127a045c007403b937e039c49a4011800e03ac00080c30082239447680b5034e003e29a8b07160a132c25f400980020014004800f06420f4c00188f5086611fc27a88e10aee0984106400f800a0024007807b0002065c0da800311e601dc21982c908fe13d4014857704c20872007c00100750026004800f000e012c00188f5121a10a4489857f05de2f140c8400f800a3014007800300c2242a007c2a701d609aa004c0090002258c1e9845b077a0004001890d122615fc003804b01d6241c1d18b93099612fc061819d11c1002600180050012242c60280608013001c00280010012258c1e9845b0b9603ac0618011016a2c0c1de83a3001d00460018029115222f2007c00300fe22a446240098006110447e802f002215fc10081df151e046c14d80bf1185001600280eb000e0004007889b114a21a405988a30082030c56f81bb029a0022007c00f000a03ac00380010082030c02989c111de02d456f805b0375014e00380eb01860014020800f0002014c29a80b503422b7c37286ef03762abc1fc868b198206942a0805b11ce0f040e18321048607d202dc535048a00241ce832080a7001c07580c3008200044728b2301c207d40d68104801f10dc00280eb000e000447689bf018602cc56f81bb001e0fbc03f400f800223b400389bf01662b7c1d18b03094a12a44b189b500c609bc54581f5025a0a1c1e54005801e03ac0038001053207ac02d8003000a241c470827907820c84486400580060014029405b800603ac0fb83ef10d900162d080030556163c161800511b204ac45e4005800a1aa2029c8c307de23da007c00f08fe016a007c0070006003c19383830002123c14c805b07c2025c0ca81ad030a022403285a110ea075c02988e080cb03ac06180030542010c5be8af9170a08d4470405b8532000c1548875121a09e4470400f800e0004007896307a611fc02d83a300b6000c07580c31606085c05a886711c20dac014405b800623f443588ff06d600ba007c00311e223d447985a1062e235a003c001000e110419d4007801e000400381ab081a33b40db83cf0642016c0018879016e000c103405b90ca21a443788730afe11d454780b710e9003e02d8001000e003c0d5405b80b600040038ced036e0f3c000832100ca07d401f807b121901962bf806502ce07f415188ee80cb2c8c45f807b1199016e000800719da06dc0d583cf0642019402d840d00e101fe4828003138d01de49e8003119501c600080b680cb00fc485405b80b60a8c4ea400f881a02da003c007000229e419d8d0f0375001e0038001079a0c8436d800f000e00041e6832103ea2f8c0dd86db00820024451884b136a018c0ad400f91c621a4476880d034e28da003c0010676102c112800700020f3400186db001e23d443a88190396241a007c0010db6000c1e68007001e00041e6832100e20dac127400f91e621cc40b81cb1209001e000833b081e2f8c0dd83cd06420dec36d800700b2000c0b08299001e14bc0328875080e2432032c06500e1003e0ed869f010e003c1da4071800601c443740658b4211d41df8c290dc9004623a828a800b0a3432940018002016400280030baa019403b807f119a14a443a82ab027e0044063407f813a01de00280030baa0194489881900ee233401381eb094e000c1074077800a000c2ea8065122600044708077033e059402581d1121901de001881900b2014c43a406780b621ca032c0050006019c032829680cf001400180650542) (q (ReplayFast.packedGroup 6 0x19bc19c40138026002400180071179004e00380090da2000c008c00111b9002602080078026004400380090bb6006400a40138022001c004800100e6000c00080351195004600880070006002400b80270026205c482826107520a8463b84a0804f005c00480070033000c36888ca802f002400380158006000448740118022001c0048003000221cc487804f1195001e0048001000e00542ed8072802b0944425801711da274405880c9030a11c400a800b00fe00ec4b9401793a223b442586b10d4e305445181c1028219c42358389003230d404589b512e601641264007801200044e888ed08e21f043df893d02ee001c0848147002e212c35885250d4a03242798381032626fc05380a517120bc200bc8ed000227440bb83c2800f00044e8893d11460b8400381811095001e476800113a205dc23880b1000d002600b80470cda00240288037008e009c00b82a100921cfc3a081090b5a16dc1678063083e230c29a80a1118e04dc0d78157179e117c1398a771711012640383871a2500de00b804700a2002445f8037101a16dc030841f11ca01244748483035d012668986a70d2e0d4c651811b053616fa023c051002e00240008d130d5a196c02381b304a2019c034800b830a0054005804880d30a8435482dd04ba2022033c017008e00040d9825100a2344c3538697085e0024406806111ca1d2c2d6818505a217fc08480490f1a234409a81a7193901960328934808f014400b8009000206fc02385b680bb006c5a885350aee069c03588e4808f344c356865b008e084405d813701d20a8416e825d0da222ea023c41b081a344c3538697085e017409b80e911a216c4649804711c5017668986a70d2e10bc47481a706a6327408d80e911a1014600b805d0cda014202ec0170012000402881b311d6205408482a10d52194c32a86730d2e328c48481850b5a1d740a58015076a240c09a81a511f5014600b8009000223ac46482a1058a28ac0a382d70892115c344865311f61af40f985b90306242200bc00100e60142008c0010382094400c808b0496156c008801680a301440048001037a009c4648865090e10bc68982ab0d461a9435386ad0d7a1a5c60a865b0d520b74403825d117616dc0a0840d07ae342451681551182046c2bb88c700ba2ff4227825680a301440048001006a01cc45f40619a261a94339846f0a6a02d41d7866700350146028800910d220342db840d1a2619c40aa86a50d4e238c47486730d7a1a5c60a805702c623941758535075e29b2028c001001223aa01dc3a90a8d00be067838c801300ec08485ad000200242ed814b05a2061412885ff0192014468986a5019e00bc0308021087a04e41098b0080c3344c35286bd178a13cc3518c8b08fa000c331845708a600cc0c980a700b60f241db88410a962112017cd130d4a033c35e84f30d46322c2d6818505a217fc2ed810908fa000c070819308aa115c5a881f30aee00bc18480538f56032415d878d13720bfc2a589ae80a316b4004818505a217fc01d80010bb609440a5810900061ef442480b1007e26f402889cb087a04e458040518002176c128847d000610a42bf805109e61af430140518f7a1b5464e8971009316b40c282d10bfe052c07f403f8162000400187bd08fa14d4024845706a20f9c1ce83a3075a0bac4e289b301c6037c221831d00a20d0a004c03b007e0024029806080cb15dc035812e80c704242db80a5081a107c5c4816b04fa05c2030c42f0006344c35286a7019e1a5c49a83d100c204dc21e805717fa07ec2bb827f050a16c42c989170a0a2e62030cd130d4a1af45e284f308fa000c097820916a2016c22b8bf680a7002401f842f007611f40bb84930d4a1a9c2798bc50d7a033c34b82650326046c053842f08fa000c2db840d083603a402983d10122016c010405392da16c464989af008f14140564009807e00ec0018001037e344c35284f3019e00241028935016200cc0c6845702362d442bb8c49025d002668986a70d2e1a9406784f30076000c132804702361c2c38788430b6e04742c585bf00d20a6c0048178807f00ec00180011276051c0bb803f0092014c4de405b885215fc0a283ec80a70f443de87b90b6e154408e840d0b16024406d80690436272c4e284c30ad20f6c214857f0a0a0eac2c98ce71365012623e8003000202e429a83810562183430884530cee1bc41b6810105d615dc2bf8309139500fe0008003127605dc0a388490162011c3038bd903360d940648551138a0c8c50e89bd136614d41d680a28077000401d803f00e6000401a8487000606f40bd86b116461a8c35286a703ea033c34b8c15126a0e441c483d100ae07ec02e8335148500fe01d8001007e01cc007c00310f208145918671001e07d40fd8057126900fe35886a7182a1a5c35284f30d4619245ec847d000605dc023826503261c3438487fd024202ac09f804918c500ee0018001007600fc039893a807f000401a403b800622840e08849007630ec49d403b800605dc02386070c162f6460a8c63143203244e282590d3a26ca01ac1990db900ce23e831b1a25008e07888c280370d9c689401184ea074a007cd13019e1a92004c4830391001e4c2819280031e3c0004005842a00a2000c00f000a0024001800700020bd44ea801b139e00440b488a48037) (ReplayFast.packedGroup 5 0x1040de85d702f629245268a4b08622a0435286bd077e14bc29a8025039e0af415f834b004e0f445b38017006a22fa00bcbc509e6121c00e81f500ae120c1058467069a1a540bb80171265009e01a8934804322fc0498868803b080c03789348027001c009801d0042000c47084fd1032098403088ff085e01341064021803a004c003804111de13f4426802f1a2600cc4e086a508ae1af45a881f30aee01ac4e7401d8026001c00e8021000621d440c88e104c2011a010c001003a07040098007114a213402088ef0162175c56f86710456030c4db8057139d007600980070002007400188750ece23843b1843115021a9435386ad0ce61af434b8c150cb6011446982ab05ae0b0c01c826301b201e4207813d083a05440638081028617b447a804b03620ccc29a8a6c803b06140098487000e000445287c50f8e010447785d70262007435186a5139e033c4e083d10416015c4e489b7074a0c4c53e8054803b048c23781310d4a13cc5e286bd019e32244e080710b75004e03d8012800b000c0028866802716840038001002601042eb801d087a04dc0108027101a2d44030857717fa2392013c0130082001c00085d7003a008409b843d021216842378d1316a207c400d86a30aee0b0c29a8c8b06122ff404687a9108600cc22a8052804310f40a581f90366197431181e9035e01d415a8483018a01b200ec0070002175c020801300420074406886900c219c409d401d80020704020801d00d20ad401b8b5e803b00040e0835b003900860008041002616842378021003614d4472835b0399008600380010bae0104237802702621a8c35286a7155e1af434b83bf0a5e008201bc2c3008201a468182b7048e0a4a013c5a108de344c00d86a30a5e14d4557889b19820f442a0856a804333042a0807d0acd007602087fd0e561cbc017889b059a03e2009c0130082021400e80610041004e2d0846f006e004c32e803b05862ed437b86fd0d7a2fc424d81f3004d00de2d0800103ea337c2bf803680e314bc037c12303c20634175830080db09041bc823080d311bc09880250abd019e001891080230044001804080c723ac10a887080b32754001891280a30444439404d8aee15fc035890c8093000c02688cc808f10c414f8a808077109468e403788de0342013c6cd0041005e1d2893680271bcc13e852a801706cc0a5843d026e055c06b832480132744001890e800f004c00380090006004400380291a261ab432d801705a619740048003000e0004046800b10160cf45374017800201ca00ac137087a000424185e517fa0fdc4d9857704fe0bac21983a7062616e40b786ef00b2))) (q (q (ReplayFast.packedGroup 4 0xaec18389c50c0a0dc44d9400f8006000442481c111422c8c56f89cb0186015c4d980311451002e002800100060034009800f001619744e582c30059003e0028001000611f400885a1114210dc28e89cb04c6103c0ee81cd137a14d4057800e8037010c47540158296000400a805f1389005e26082611029004e3ae80030f79003e23e80b90d0e0f9c37782eb0c1e1aea002c00700260014024800700260014007801708de1f143e38041021223bc0bb842f1a2600cc352884d09e62f1435e80cf04ca064c4e0811b014e0f4402d89cf087a2ff413f801a802f00140098007001e005c001804f10e9005e0038013000a003c00088ef008205dc01a80331099003e4668003127d001600980050082000c00788bc800b005c00780050b4211bc02e850d002d006e1e880a5171205bc16d810c802f004c00b80030b420b1c3ac8abf148a10942168023118d005e00285a1002611bc00d8b510a6a0192007c2c903e10016009800f000a00040de801f0b4211bc00b82c904a6283c1ba875902ea05f41df8a45047a08fc01282b5057e0adc51f8ad116422d3414180990ae209b458a864706ee007426f8b5c803b0dcc01e4017800608ca007c0130042010400b8013003a024c02080170026003a00ec7fd10f205dc01940178b42004c23780070002) (ReplayFast.packedGroup 3 0xc00280508017121c0028001114623b42188471028212ec1528d1115fe262c4c485770d461a94353893d139a046c1318aaf09e619cc34b8c150052103c0b18bfd05d626fc05c83c50702212c228845508ae036434883690b860e1403f4005800e0004002800b00ce002c00280070002274a005c5a1000a000400d800b00020014001810a801700040028011001623ac00b84fd00020014031800b800a0044000800d000e175c2d0800308fa002c42480b1001e042400989cb0cb2005401f89bc802704240a58003000221240588185001a004c2d081f304e2077c2bf86e502360a6c0158c8b05860234064811908aa)) (q (ReplayFast.packedGroup 2 0x240018005000e0162001c005001a00640028029001a000c005881704c20b1c047400b830a08dc005400d800a0034661893c801b002c002814b030a13f408482bb0cb20b3401487c10f7e23b4580884b00fe0324238813301620ea468880ed0d461a9412f8c8b09e625cc0c9833108aa18144da400b8016) (ReplayFast.packedGroup 0 0x1000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23486 : (runProg 6 (evenMask 217) (s23486,get4 s23486 0) p23486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h60 h64 h78 h87 h88 h90 h91 h93 h94 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u96 := (R u94 (R u93 (R u90 Z1546 90) 93) 94)
  have u86 := (R u94 (R u93 (R u90 Z1550 90) 93) 94)
  have u126 := (R u94 (R u93 (R u90 Z1552 90) 93) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s23486 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4746,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1005,Z5972,Z1005,Z1005⟩,(R u43 Z2214 43),Z3436⟩,⟨⟨Z186,(R Z4935 u126 126),Z186,Z186⟩,⟨(R u90 Z1349 90),Z6696,(R u90 Z1349 90),(R u90 Z1349 90)⟩,(R u109 Z2357 109),Z3684⟩,⟨⟨Z384,(R Z5172 u78 78),Z384,Z384⟩,⟨Z1774,Z7025,Z1774,Z1774⟩,(R u113 Z2605 113),Z3970⟩,⟨⟨(R u109 Z657 109),(R (R Z5465 u86 86) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1995,(R Z7574 u88 88),Z1995,Z1995⟩,(R u60 Z2960 60),(R Z4247 u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4778,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1042,Z6077,Z1042,Z1042⟩,(R u107 Z2241 107),Z3489⟩,⟨⟨(R u65 Z233 65),(R Z5016 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u60 (R u27 Z1420 27) 60),(R (R Z6778 u16 16) u64 64),(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,(R (R Z2460 u16 16) u64 64),Z3756⟩,⟨⟨Z470,Z5207,Z470,Z470⟩,⟨(R u107 Z1819 107),(R Z7299 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2688 49),Z4046⟩,⟨⟨(R Z749 u16 16),(R Z5493 u86 86),(R Z749 u16 16),(R Z749 u16 16)⟩,Z2051,(R u45 Z3108 45),(R (R Z4364 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4859 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R Z6264 u16 16),Z1114,Z1114⟩,(R u107 Z2275 107),Z3555⟩,⟨⟨(R Z295 u78 78),(R Z5064 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1518 93),Z6871,(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R u49 Z2505 49),Z3813⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z5280,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1884,(R (R Z7336 u16 16) u88 88),Z1884,Z1884⟩,Z2787,(R Z4124 u78 78)⟩,⟨⟨(R (R Z829 u78 78) u96 96),(R Z5767 u96 96),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,(R u120 Z2083 120),Z3211,(R (R Z4584 u96 96) u126 126)⟩⟩,⟨⟨⟨Z158,Z4897,Z158,Z158⟩,⟨Z1215,(R Z6404 u88 88),Z1215,Z1215⟩,(R u109 Z2325 109),Z3639⟩,⟨⟨(R u87 Z343 87),(R (R Z5101 u78 78) u86 86),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6933,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2531 49),Z3866⟩,⟨⟨(R Z591 u16 16),(R Z5320 u86 86),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1949,(R (R Z7382 u16 16) u64 64),Z1949,Z1949⟩,(R u120 Z2880 120),(R Z4185 u78 78)⟩,⟨⟨(R Z932 u86 86),Z5806,(R Z932 u86 86),(R Z932 u86 86)⟩,(R u109 (R u107 Z2129 107) 109),Z3324,Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4752 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1017,Z6000,Z1017,Z1017⟩,(R u107 Z2227 107),Z3452⟩,⟨⟨Z190,Z4943,Z190,Z190⟩,⟨(R u90 Z1353 90),Z6725,(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u45 (R u43 Z2393 43) 45),Z3712⟩,⟨⟨(R Z400 u88 88),(R Z5178 u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1779,(R Z7066 u16 16),Z1779,Z1779⟩,(R u60 Z2637 60),(R Z4009 u96 96)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5471 u86 86) u96 96) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z2017,(R Z7747 u64 64),Z2017,Z2017⟩,(R (R Z2993 u124 124) u126 126),(R (R Z4329 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4784 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1067 u29 29),(R Z6124 u88 88),(R Z1067 u29 29),(R Z1067 u29 29)⟩,(R u60 (R u43 Z2245 43) 60),Z3498⟩,⟨⟨Z249,Z5028,Z249,Z249⟩,⟨(R u60 Z1431 60),(R Z6794 u88 88),(R u60 Z1431 60),(R u60 Z1431 60)⟩,Z2479,Z3762⟩,⟨⟨(R Z483 u26 26),(R Z5215 u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1838,(R Z7307 u16 16),Z1838,Z1838⟩,(R u113 Z2719 113),(R Z4081 u96 96)⟩,⟨⟨Z772,(R (R Z5501 u86 86) u126 126),Z772,Z772⟩,Z2058,(R u45 Z3119 45),(R Z4558 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4863 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1188 87),(R (R Z6289 u16 16) u64 64),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u45 Z2301 45),Z3572⟩,⟨⟨Z300,(R Z5068 u78 78),Z300,Z300⟩,⟨Z1582,(R Z6917 u16 16),Z1582,Z1582⟩,(R u113 Z2513 113),Z3830⟩,⟨⟨(R u107 Z542 107),(R Z5290 u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1888,(R (R Z7341 u16 16) u88 88),Z1888,Z1888⟩,(R u120 (R u87 Z2817 87) 120),(R (R Z4151 u78 78) u96 96)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5773 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u120 Z2087 120),Z3238,Z4592⟩⟩,⟨⟨⟨Z162,(R (R Z4911 u78 78) u96 96),Z162,Z162⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z6464 u88 88),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,Z2329,Z3653⟩,⟨⟨Z348,(R (R Z5151 u78 78) u96 96),Z348,Z348⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6959 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2552 113),Z3875⟩,⟨⟨Z612,(R Z5326 u86 86),Z612,Z612⟩,⟨Z1965,(R (R Z7391 u16 16) u64 64),Z1965,Z1965⟩,(R u120 (R Z2889 u88 88) 120),Z4192⟩,⟨⟨(R Z986 u91 91),Z5823,(R Z986 u91 91),(R Z986 u91 91)⟩,Z2155,Z3328,(R Z4688 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4760 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1029,(R Z6028 u64 64),Z1029,Z1029⟩,(R u107 Z2233 107),Z3458⟩,⟨⟨(R u1 Z200 1),(R Z4960 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u27 Z1366 27),(R Z6766 u16 16),(R u27 Z1366 27),(R u27 Z1366 27)⟩,(R u109 (R u107 Z2419 107) 109),Z3718⟩,⟨⟨(R Z404 u88 88),(R Z5186 u78 78),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1784,(R Z7175 u16 16),Z1784,Z1784⟩,(R Z2651 u56 56),Z4016⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5479 u86 86) u126 126),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z2038,(R Z7839 u64 64),Z2038,Z2038⟩,(R u60 Z3067 60),(R Z4340 u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4794,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1098,(R Z6236 u16 16),Z1098,Z1098⟩,(R u43 Z2249 43),Z3519⟩,⟨⟨Z261,Z5042,Z261,Z261⟩,⟨(R (R (R Z1464 u91 91) u96 96) u124 124),Z6833,(R (R (R Z1464 u91 91) u96 96) u124 124),(R (R (R Z1464 u91 91) u96 96) u124 124)⟩,Z2483,Z3767⟩,⟨⟨(R u90 Z495 90),(R Z5221 u86 86),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1849,(R Z7321 u16 16),Z1849,Z1849⟩,Z2742,Z4088⟩,⟨⟨Z776,(R Z5755 u96 96),Z776,Z776⟩,Z2067,(R u109 (R u93 Z3151 93) 109),(R Z4566 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4874 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1193 87),Z6300,(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u45 Z2308 45),Z3614⟩,⟨⟨Z331,(R (R Z5078 u78 78) u96 96),Z331,Z331⟩,⟨(R u93 Z1614 93),(R Z6924 u16 16),(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u113 Z2521 113),Z3854⟩,⟨⟨(R u107 Z556 107),(R Z5301 u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u45 Z1899 45),(R Z7354 u16 16),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u120 (R u87 Z2822 87) 120),(R Z4164 u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5781 u96 96) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u120 Z2091 120),Z3262,Z4620⟩⟩,⟨⟨⟨Z175,(R Z4916 u78 78),Z175,Z175⟩,⟨(R u93 (R u90 Z1287 90) 93),Z6545,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,(R u45 Z2333 45),Z3660⟩,⟨⟨Z369,(R Z5157 u78 78),Z369,Z369⟩,⟨Z1754,(R Z6978 u88 88),Z1754,Z1754⟩,(R u113 Z2556 113),Z3879⟩,⟨⟨Z616,(R Z5377 u96 96),Z616,Z616⟩,⟨Z1979,Z7419,Z1979,Z1979⟩,(R u49 Z2902 49),Z4220⟩,⟨⟨Z993,(R Z5837 u126 126),Z993,Z993⟩,Z2178,Z3395,Z4706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4767 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1037 u88 88),Z6052,(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u107 Z2237 107),Z3464⟩,⟨⟨(R u65 Z226 65),(R Z5012 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u27 Z1385 27) u59 59),(R Z6774 u16 16),(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,(R Z2456 u64 64),Z3724⟩,⟨⟨Z455,Z5200,Z455,Z455⟩,⟨(R u43 Z1802 43),(R (R Z7187 u16 16) u64 64),(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z2670,Z4027⟩,⟨⟨Z724,(R (R Z5486 u86 86) u126 126),Z724,Z724⟩,Z2047,(R u60 (R Z3076 u59 59) 60),(R Z4352 u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4804 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,(R Z6252 u16 16),Z1105,Z1105⟩,(R u107 Z2269 107),Z3546⟩,⟨⟨Z267,(R Z5056 u126 126),Z267,Z267⟩,⟨(R u94 (R u93 Z1498 93) 94),Z6863,(R u94 (R u93 Z1498 93) 94),(R u94 (R u93 Z1498 93) 94)⟩,(R u49 Z2490 49),Z3793⟩,⟨⟨(R u90 Z505 90),(R Z5271 u96 96),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1859,(R Z7328 u16 16),Z1859,Z1859⟩,(R Z2757 u56 56),(R Z4116 u126 126)⟩,⟨⟨Z821,(R Z5761 u96 96),Z821,Z821⟩,Z2079,(R (R Z3181 u30 30) u64 64),(R Z4570 u96 96)⟩⟩,⟨⟨⟨Z141,Z4889,Z141,Z141⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z6348 u64 64),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,(R u45 Z2312 45),Z3618⟩,⟨⟨Z335,(R (R Z5095 u78 78) u86 86),Z335,Z335⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6928 u16 16),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2525 49),Z3861⟩,⟨⟨(R Z586 u16 16),(R Z5312 u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u109 Z1925 109),(R Z7359 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u120 Z2867 120),(R Z4168 u78 78)⟩,⟨⟨(R Z907 u26 26),Z5795,(R Z907 u26 26),(R Z907 u26 26)⟩,(R u120 Z2095 120),Z3317,Z4646⟩⟩,⟨⟨⟨Z181,(R Z4927 u96 96),Z181,Z181⟩,⟨(R u94 (R u90 Z1340 90) 94),(R Z6628 u64 64),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,(R u45 Z2337 45),Z3677⟩,⟨⟨(R Z377 u16 16),(R Z5166 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1769,(R Z7000 u64 64),Z1769,Z1769⟩,(R u49 Z2578 49),Z3883⟩,⟨⟨(R u45 Z625 45),Z5407,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1990,(R (R Z7433 u64 64) u88 88),Z1990,Z1990⟩,(R u60 Z2947 60),Z4232⟩,⟨⟨Z1000,(R Z5852 u126 126),Z1000,Z1000⟩,Z2204,Z3418,(R Z4733 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4749 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1006,(R Z5984 u88 88),Z1006,Z1006⟩,(R u43 Z2218 43),Z3437⟩,⟨⟨Z187,Z4936,Z187,Z187⟩,⟨(R u94 (R u90 Z1350 90) 94),(R Z6712 u64 64),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,(R u109 Z2360 109),Z3707⟩,⟨⟨Z386,(R Z5173 u78 78),Z386,Z386⟩,⟨Z1775,(R Z7026 u64 64),Z1775,Z1775⟩,(R u113 Z2612 113),Z3984⟩,⟨⟨(R u109 Z659 109),(R (R Z5466 u86 86) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1996,(R (R Z7577 u64 64) u88 88),Z1996,Z1996⟩,(R Z2971 u26 26),(R Z4248 u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4779,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1063 u23 23) u29 29),(R Z6100 u64 64),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,Z2242,Z3491⟩,⟨⟨(R u65 Z239 65),(R (R Z5019 u96 96) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u60 (R u27 Z1422 27) 60),Z6779,(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,Z2475,Z3758⟩,⟨⟨Z472,(R (R Z5212 u86 86) u96 96),Z472,Z472⟩,⟨(R u107 Z1827 107),(R Z7301 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2694 49),Z4048⟩,⟨⟨Z750,(R Z5494 u86 86),Z750,Z750⟩,Z2053,(R u45 Z3111 45),(R Z4366 u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4860 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1119 u30 30),(R Z6269 u16 16),(R Z1119 u30 30),(R Z1119 u30 30)⟩,(R u107 Z2277 107),Z3557⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z5065 u78 78),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1572,Z6872,Z1572,Z1572⟩,(R u113 Z2507 113),Z3818⟩,⟨⟨(R u43 Z525 43),Z5284,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1885,(R (R Z7337 u16 16) u88 88),Z1885,Z1885⟩,Z2801,(R (R Z4132 u78 78) u86 86)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5768 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2084,(R (R Z3232 u59 59) u64 64),(R Z4585 u96 96)⟩⟩,⟨⟨⟨Z159,(R Z4903 u126 126),Z159,Z159⟩,⟨Z1218,Z6420,Z1218,Z1218⟩,(R u109 Z2326 109),Z3641⟩,⟨⟨Z344,(R (R Z5148 u78 78) u96 96),Z344,Z344⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6934 u88 88),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u49 Z2532 49),Z3868⟩,⟨⟨Z603,(R Z5321 u86 86),Z603,Z603⟩,⟨Z1953,(R Z7383 u16 16),Z1953,Z1953⟩,(R u120 Z2883 120),(R Z4186 u78 78)⟩,⟨⟨Z936,Z5810,Z936,Z936⟩,(R u109 (R u107 Z2139 107) 109),Z3325,(R Z4668 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4753 u78 78) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1019,Z6005,Z1019,Z1019⟩,(R u107 Z2228 107),Z3454⟩,⟨⟨Z192,Z4946,Z192,Z192⟩,⟨(R u90 Z1357 90),(R Z6730 u64 64),(R u90 Z1357 90),(R u90 Z1357 90)⟩,(R u45 (R u43 Z2394 43) 45),Z3713⟩,⟨⟨Z401,(R (R Z5181 u78 78) u126 126),Z401,Z401⟩,⟨Z1780,(R (R Z7067 u16 16) u64 64),Z1780,Z1780⟩,(R u60 Z2642 60),(R Z4010 u96 96)⟩,⟨⟨Z676,(R (R Z5472 u86 86) u96 96),Z676,Z676⟩,⟨Z2018,(R Z7765 u64 64),Z2018,Z2018⟩,(R u107 Z3037 107),(R (R Z4330 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4789 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R Z6168 u64 64),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,(R u43 Z2246 43),Z3500⟩,⟨⟨Z255,Z5030,Z255,Z255⟩,⟨(R u60 Z1432 60),Z6800,(R u60 Z1432 60),(R u60 Z1432 60)⟩,Z2480,Z3763⟩,⟨⟨(R Z484 u26 26),(R Z5216 u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1840,(R (R Z7308 u16 16) u88 88),Z1840,Z1840⟩,(R u113 Z2726 113),(R Z4082 u96 96)⟩,⟨⟨Z773,(R Z5502 u86 86),Z773,Z773⟩,Z2060,(R u109 Z3143 109),(R Z4560 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4866 u96 96) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1190 87),(R (R Z6290 u16 16) u64 64),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u45 Z2305 45),Z3575⟩,⟨⟨Z309,(R (R Z5071 u78 78) u126 126),Z309,Z309⟩,⟨(R u27 Z1591 27),(R Z6919 u16 16),(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u113 Z2515 113),Z3833⟩,⟨⟨(R u107 Z545 107),Z5291,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1889,(R (R (R Z7342 u16 16) u64 64) u88 88),Z1889,Z1889⟩,(R u120 Z2819 120),(R (R Z4152 u78 78) u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5774 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2088,Z3258,Z4596⟩⟩,⟨⟨⟨Z172,(R Z4913 u78 78),Z172,Z172⟩,⟨Z1254,(R (R Z6492 u64 64) u88 88),Z1254,Z1254⟩,(R u45 Z2330 45),Z3654⟩,⟨⟨Z353,(R (R Z5152 u78 78) u96 96),Z353,Z353⟩,⟨Z1731,Z6967,Z1731,Z1731⟩,(R u113 Z2553 113),Z3876⟩,⟨⟨Z613,(R Z5373 u96 96),Z613,Z613⟩,⟨Z1967,(R (R Z7397 u16 16) u64 64),Z1967,Z1967⟩,(R u120 (R Z2890 u88 88) 120),(R Z4196 u86 86)⟩,⟨⟨Z989,(R Z5826 u126 126),Z989,Z989⟩,Z2175,Z3339,Z4690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4762 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1031,Z6032,Z1031,Z1031⟩,(R u107 Z2234 107),Z3460⟩,⟨⟨(R u1 Z206 1),(R Z4961 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u27 Z1371 27),(R (R Z6767 u16 16) u88 88),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u109 (R u107 Z2420 107) 109),Z3719⟩,⟨⟨(R Z405 u88 88),(R (R Z5192 u78 78) u126 126),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u43 Z1789 43),(R (R Z7176 u16 16) u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u120 Z2660 120),Z4020⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5480 u86 86),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z2043,(R Z7842 u64 64),Z2043,Z2043⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z4344 u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4797 u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1099,(R Z6240 u16 16),Z1099,Z1099⟩,(R u60 (R u43 Z2250 43) 60),Z3521⟩,⟨⟨Z262,(R Z5045 u126 126),Z262,Z262⟩,⟨(R u94 (R u93 Z1493 93) 94),Z6842,(R u94 (R u93 Z1493 93) 94),(R u94 (R u93 Z1493 93) 94)⟩,Z2484,Z3769⟩,⟨⟨(R u90 Z499 90),(R Z5268 u96 96),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1853,(R Z7322 u16 16),Z1853,Z1853⟩,Z2751,Z4089⟩,⟨⟨Z808,(R Z5756 u96 96),Z808,Z808⟩,Z2076,Z3163,(R Z4567 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4878,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1194 87),(R Z6304 u88 88),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u45 Z2309 45),Z3615⟩,⟨⟨(R u87 Z332 87),(R Z5087 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1618 87),(R Z6925 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,Z2522,Z3858⟩,⟨⟨Z565,Z5302,Z565,Z565⟩,⟨(R u45 Z1904 45),(R Z7355 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u120 (R u87 Z2823 87) 120),(R Z4165 u78 78)⟩,⟨⟨(R Z904 u26 26),(R Z5782 u96 96),(R Z904 u26 26),(R Z904 u26 26)⟩,(R u120 Z2092 120),Z3263,Z4624⟩⟩,⟨⟨⟨Z176,(R (R Z4919 u78 78) u126 126),Z176,Z176⟩,⟨(R u94 (R u90 Z1334 90) 94),(R Z6565 u64 64),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,(R u45 Z2334 45),Z3672⟩,⟨⟨Z372,(R (R Z5163 u78 78) u126 126),Z372,Z372⟩,⟨Z1755,(R (R Z6981 u64 64) u88 88),Z1755,Z1755⟩,(R u113 Z2557 113),Z3880⟩,⟨⟨Z617,(R (R Z5380 u96 96) u126 126),Z617,Z617⟩,⟨Z1987,(R Z7422 u64 64),Z1987,Z1987⟩,(R Z2916 u59 59),Z4224⟩,⟨⟨Z994,(R Z5841 u126 126),Z994,Z994⟩,Z2201,Z3399,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4768,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1038 u88 88),(R Z6056 u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u107 Z2238 107),Z3465⟩,⟨⟨(R u65 Z227 65),(R Z5013 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1413,(R Z6775 u16 16),Z1413,Z1413⟩,(R Z2457 u16 16),Z3733⟩,⟨⟨Z459,Z5202,Z459,Z459⟩,⟨Z1807,Z7196,Z1807,Z1807⟩,(R u120 Z2673 120),Z4028⟩,⟨⟨(R Z746 u16 16),(R Z5487 u86 86),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2048,(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R Z4361 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4808 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,(R Z6253 u16 16),Z1107,Z1107⟩,(R u107 Z2270 107),Z3547⟩,⟨⟨Z277,(R Z5057 u78 78),Z277,Z277⟩,⟨(R u94 (R u93 Z1499 93) 94),Z6867,(R u94 (R u93 Z1499 93) 94),(R u94 (R u93 Z1499 93) 94)⟩,(R u49 Z2491 49),Z3794⟩,⟨⟨(R Z507 u78 78),(R Z5272 u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1861,(R Z7330 u16 16),Z1861,Z1861⟩,(R u120 Z2763 120),Z4118⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R Z5762 u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,Z2080,(R (R Z3182 u30 30) u64 64),(R Z4571 u96 96)⟩⟩,⟨⟨⟨Z146,(R Z4892 u126 126),Z146,Z146⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z6356 u88 88),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,(R u109 Z2315 109),Z3619⟩,⟨⟨(R u87 Z336 87),(R (R Z5096 u78 78) u86 86),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6929 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2528 49),Z3862⟩,⟨⟨(R Z587 u16 16),(R (R Z5317 u86 86) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u109 Z1931 109),(R (R Z7361 u16 16) u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u120 Z2868 120),(R Z4170 u78 78)⟩,⟨⟨(R Z908 u26 26),Z5796,(R Z908 u26 26),(R Z908 u26 26)⟩,(R u45 (R u43 Z2103 43) 45),Z3318,Z4647⟩⟩,⟨⟨⟨Z182,Z4929,Z182,Z182⟩,⟨(R u94 (R u90 Z1344 90) 94),Z6648,(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,(R u45 Z2338 45),Z3680⟩,⟨⟨(R Z379 u16 16),(R Z5167 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1770,Z7016,Z1770,Z1770⟩,(R u49 Z2579 49),Z3884⟩,⟨⟨(R u45 Z627 45),Z5411,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1991,Z7449,Z1991,Z1991⟩,(R u60 Z2949 60),Z4234⟩,⟨⟨Z1001,Z5856,Z1001,Z1001⟩,Z2205,Z3432,Z4734⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4750,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1007,Z5992,Z1007,Z1007⟩,(R u43 Z2223 43),Z3439⟩,⟨⟨Z188,(R Z4937 u86 86),Z188,Z188⟩,⟨(R u94 (R u90 Z1351 90) 94),(R Z6715 u16 16),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,(R (R Z2381 u78 78) u126 126),Z3708⟩,⟨⟨Z390,(R (R Z5176 u78 78) u126 126),Z390,Z390⟩,⟨Z1777,(R Z7033 u64 64),Z1777,Z1777⟩,Z2628,Z3986⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5467 u86 86) u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z2002,(R Z7596 u64 64),Z2002,Z2002⟩,(R u90 Z2982 90),Z4250⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4782 u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1064 u23 23) u29 29),(R Z6108 u16 16),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,(R u43 Z2243 43),Z3493⟩,⟨⟨Z244,(R Z5020 u96 96),Z244,Z244⟩,⟨(R u60 (R u27 Z1423 27) 60),(R Z6781 u88 88),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,Z2476,Z3759⟩,⟨⟨Z477,(R Z5213 u86 86),Z477,Z477⟩,⟨(R u107 Z1828 107),(R Z7303 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2714 113),(R Z4052 u78 78)⟩,⟨⟨Z755,(R (R Z5497 u86 86) u126 126),Z755,Z755⟩,Z2054,(R u45 Z3113 45),(R Z4554 u96 96)⟩⟩,⟨⟨⟨Z87,(R Z4861 u96 96),Z87,Z87⟩,⟨(R u87 Z1185 87),(R Z6284 u16 16),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u45 Z2299 45),Z3559⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z5066 u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u27 Z1578 27),(R Z6873 u64 64),(R u27 Z1578 27),(R u27 Z1578 27)⟩,(R u113 Z2509 113),Z3821⟩,⟨⟨(R u43 Z530 43),Z5286,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1886,(R (R Z7338 u16 16) u88 88),Z1886,Z1886⟩,(R (R Z2809 u23 23) u56 56),(R (R Z4149 u78 78) u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5769 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u120 Z2085 120),(R (R Z3234 u59 59) u64 64),(R Z4586 u96 96)⟩⟩,⟨⟨⟨Z160,(R Z4904 u78 78),Z160,Z160⟩,⟨(R Z1222 u23 23),(R Z6448 u64 64),(R Z1222 u23 23),(R Z1222 u23 23)⟩,(R u109 Z2327 109),Z3651⟩,⟨⟨(R u87 Z345 87),(R (R Z5149 u78 78) u96 96),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6942,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2550 113),Z3873⟩,⟨⟨Z605,(R Z5322 u86 86),Z605,Z605⟩,⟨Z1962,(R Z7386 u16 16),Z1962,Z1962⟩,(R u120 Z2887 120),(R Z4187 u78 78)⟩,⟨⟨(R Z959 u23 23),(R Z5816 u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,(R u109 (R u107 Z2140 107) 109),Z3326,Z4672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4758 u78 78) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,Z6006,Z1023,Z1023⟩,(R u107 Z2229 107),Z3455⟩,⟨⟨Z193,(R (R Z4956 u86 86) u96 96),Z193,Z193⟩,⟨(R u27 Z1361 27),Z6742,(R u27 Z1361 27),(R u27 Z1361 27)⟩,(R u45 (R u43 Z2395 43) 45),Z3715⟩,⟨⟨(R Z402 u88 88),(R Z5182 u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1781,Z7161,Z1781,Z1781⟩,(R u60 Z2643 60),(R Z4011 u96 96)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5473 u86 86),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z2020,(R Z7807 u64 64),Z2020,Z2020⟩,(R u107 Z3042 107),(R (R Z4331 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4791,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z6172 u16 16),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,(R u43 Z2247 43),Z3505⟩,⟨⟨Z256,Z5035,Z256,Z256⟩,⟨(R u60 Z1433 60),Z6812,(R u60 Z1433 60),(R u60 Z1433 60)⟩,Z2481,Z3764⟩,⟨⟨(R u90 Z488 90),(R Z5217 u86 86),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1841,(R (R Z7319 u16 16) u64 64),Z1841,Z1841⟩,Z2731,(R Z4083 u96 96)⟩,⟨⟨Z774,(R (R Z5508 u86 86) u126 126),Z774,Z774⟩,Z2062,(R u109 (R u93 Z3147 93) 109),(R Z4564 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4867 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1191 87),(R (R Z6292 u16 16) u64 64),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u45 Z2306 45),Z3578⟩,⟨⟨Z328,(R Z5072 u78 78),Z328,Z328⟩,⟨(R u93 (R u87 Z1612 87) 93),(R (R Z6920 u16 16) u88 88),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,(R u113 Z2518 113),Z3842⟩,⟨⟨(R u107 Z547 107),Z5297,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1890,(R Z7345 u16 16),Z1890,Z1890⟩,(R u120 (R u87 Z2820 87) 120),(R Z4156 u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5777 u96 96) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u120 Z2089 120),Z3260,Z4600⟩⟩,⟨⟨⟨Z173,(R Z4914 u78 78),Z173,Z173⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z6532 u64 64),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,(R u45 Z2331 45),Z3656⟩,⟨⟨Z356,(R (R (R Z5155 u78 78) u96 96) u126 126),Z356,Z356⟩,⟨Z1742,(R Z6970 u64 64),Z1742,Z1742⟩,(R u113 Z2554 113),Z3877⟩,⟨⟨Z614,(R Z5374 u96 96),Z614,Z614⟩,⟨Z1968,(R Z7399 u88 88),Z1968,Z1968⟩,(R u120 (R Z2891 u88 88) 120),(R Z4214 u96 96)⟩,⟨⟨Z990,Z5827,Z990,Z990⟩,Z2176,Z3353,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4763 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1035,(R Z6040 u16 16),Z1035,Z1035⟩,(R u107 Z2235 107),Z3462⟩,⟨⟨(R u65 Z221 65),(R (R Z4964 u86 86) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u27 Z1383 27) u59 59),(R Z6769 u16 16),(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,(R u109 (R u107 Z2421 107) 109),Z3721⟩,⟨⟨(R u1 Z414 1),(R Z5193 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u43 Z1792 43),(R Z7180 u16 16),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u120 Z2661 120),Z4025⟩,⟨⟨(R Z696 u30 30),(R Z5482 u86 86),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2044,(R Z7852 u64 64),Z2044,Z2044⟩,(R (R u60 (R Z3074 u59 59) 60) u64 64),(R Z4348 u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4798,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1101,(R Z6244 u16 16),Z1101,Z1101⟩,(R u43 Z2251 43),Z3528⟩,⟨⟨Z263,Z5046,Z263,Z263⟩,⟨(R u94 (R u93 Z1494 93) 94),(R Z6847 u64 64),(R u94 (R u93 Z1494 93) 94),(R u94 (R u93 Z1494 93) 94)⟩,Z2485,Z3773⟩,⟨⟨Z500,(R Z5269 u96 96),Z500,Z500⟩,⟨Z1856,(R Z7325 u16 16),Z1856,Z1856⟩,Z2754,Z4096⟩,⟨⟨Z810,(R (R Z5759 u96 96) u126 126),Z810,Z810⟩,Z2077,(R Z3179 u64 64),(R Z4568 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4882,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u87 Z1195 87) u88 88),Z6312,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,(R u45 Z2310 45),Z3616⟩,⟨⟨Z333,(R (R (R Z5092 u78 78) u86 86) u96 96),Z333,Z333⟩,⟨Z1630,(R Z6926 u16 16),Z1630,Z1630⟩,(R u49 Z2523 49),Z3859⟩,⟨⟨Z567,(R Z5305 u126 126),Z567,Z567⟩,⟨(R u109 Z1918 109),(R Z7356 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u87 Z2831 87),(R Z4166 u78 78)⟩,⟨⟨(R Z905 u26 26),(R (R Z5788 u96 96) u126 126),(R Z905 u26 26),(R Z905 u26 26)⟩,Z2093,(R u120 Z3298 120),Z4632⟩⟩,⟨⟨⟨Z178,(R Z4920 u78 78),Z178,Z178⟩,⟨(R u94 (R u90 Z1338 90) 94),(R Z6568 u64 64),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,(R u45 Z2335 45),Z3674⟩,⟨⟨(R Z374 u16 16),(R Z5164 u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1756,(R Z6991 u64 64),Z1756,Z1756⟩,(R u113 Z2558 113),Z3881⟩,⟨⟨Z618,(R Z5381 u96 96),Z618,Z618⟩,⟨Z1988,(R Z7424 u88 88),Z1988,Z1988⟩,Z2942,Z4228⟩,⟨⟨Z996,Z5842,Z996,Z996⟩,Z2202,Z3412,(R Z4729 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4769 u86 86),Z35,Z35⟩,⟨(R Z1040 u88 88),Z6070,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u107 Z2239 107),Z3467⟩,⟨⟨(R u65 Z231 65),(R Z5014 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u27 Z1418 27),(R Z6776 u16 16),(R u27 Z1418 27),(R u27 Z1418 27)⟩,(R (R Z2458 u16 16) u64 64),Z3735⟩,⟨⟨Z460,Z5203,Z460,Z460⟩,⟨(R u107 Z1815 107),(R Z7294 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2682 49),Z4032⟩,⟨⟨(R Z747 u16 16),(R Z5489 u86 86),(R Z747 u16 16),(R Z747 u16 16)⟩,Z2049,(R (R u60 Z3078 60) u64 64),(R (R Z4362 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4811 u86 86) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R Z6256 u16 16),Z1108,Z1108⟩,(R u107 Z2272 107),Z3551⟩,⟨⟨Z286,(R (R Z5058 u78 78) u86 86),Z286,Z286⟩,⟨(R u94 (R u93 Z1500 93) 94),Z6869,(R u94 (R u93 Z1500 93) 94),(R u94 (R u93 Z1500 93) 94)⟩,(R u49 Z2492 49),Z3810⟩,⟨⟨Z512,(R (R Z5275 u96 96) u126 126),Z512,Z512⟩,⟨Z1862,(R (R Z7332 u16 16) u88 88),Z1862,Z1862⟩,(R u120 Z2772 120),Z4120⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z5763 u96 96),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,(R u120 Z2081 120),(R Z3183 u30 30),(R Z4572 u96 96)⟩⟩,⟨⟨⟨Z150,Z4893,Z150,Z150⟩,⟨Z1212,Z6364,Z1212,Z1212⟩,(R u109 Z2316 109),Z3620⟩,⟨⟨(R u87 Z340 87),(R (R Z5097 u78 78) u86 86),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z6930 u16 16),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u49 Z2529 49),Z3863⟩,⟨⟨(R Z588 u16 16),(R Z5318 u86 86),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1939,(R Z7370 u16 16),Z1939,Z1939⟩,(R u120 Z2874 120),(R Z4172 u78 78)⟩,⟨⟨(R u90 Z923 90),Z5801,(R u90 Z923 90),(R u90 Z923 90)⟩,(R u45 (R u43 Z2114 43) 45),Z3322,Z4648⟩⟩,⟨⟨⟨Z184,Z4931,Z184,Z184⟩,⟨(R u94 (R u90 Z1345 90) 94),(R Z6669 u64 64),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,(R u45 Z2339 45),Z3682⟩,⟨⟨Z380,(R (R Z5170 u78 78) u126 126),Z380,Z380⟩,⟨Z1771,(R Z7021 u64 64),Z1771,Z1771⟩,(R u49 Z2587 49),Z3885⟩,⟨⟨(R u45 Z631 45),(R Z5417 u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1992,(R Z7452 u64 64),Z1992,Z1992⟩,(R u60 Z2957 60),Z4236⟩,⟨⟨Z1002,(R Z5862 u126 126),Z1002,Z1002⟩,Z2206,Z3433,(R Z4741 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4751 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1008,Z5997,Z1008,Z1008⟩,(R (R u43 Z2225 43) u59 59),Z3451⟩,⟨⟨Z189,(R Z4942 u96 96),Z189,Z189⟩,⟨(R u94 (R u90 Z1352 90) 94),Z6721,(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,(R u45 (R u43 Z2383 43) 45),Z3710⟩,⟨⟨Z394,(R Z5177 u78 78),Z394,Z394⟩,⟨Z1778,(R Z7036 u64 64),Z1778,Z1778⟩,(R u60 Z2636 60),(R Z3992 u86 86)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5468 u86 86) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z2006,(R (R Z7677 u64 64) u88 88),Z2006,Z2006⟩,(R u90 Z2992 90),Z4252⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4783,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1065 u23 23),Z6112,(R Z1065 u23 23),(R Z1065 u23 23)⟩,(R u43 Z2244 43),Z3496⟩,⟨⟨Z247,Z5023,Z247,Z247⟩,⟨Z1430,Z6787,Z1430,Z1430⟩,Z2477,Z3760⟩,⟨⟨(R Z480 u26 26),(R Z5214 u86 86),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1837,(R (R Z7306 u16 16) u64 64),Z1837,Z1837⟩,(R u113 Z2718 113),Z4056⟩,⟨⟨Z756,(R Z5498 u86 86),Z756,Z756⟩,Z2056,(R u45 Z3117 45),(R Z4556 u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4862 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1186 87),(R Z6288 u16 16),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u45 Z2300 45),Z3560⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R Z5067 u78 78),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u27 Z1579 27),(R Z6916 u64 64),(R u27 Z1579 27),(R u27 Z1579 27)⟩,(R u113 Z2510 113),Z3823⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z5287,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1887,(R (R Z7339 u16 16) u88 88),Z1887,Z1887⟩,(R u120 Z2816 120),(R (R Z4150 u78 78) u96 96)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5772 u96 96) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2086,(R (R Z3236 u59 59) u64 64),(R Z4588 u96 96)⟩⟩,⟨⟨⟨Z161,(R (R Z4906 u78 78) u86 86),Z161,Z161⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z6456 u88 88),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,(R u109 Z2328 109),Z3652⟩,⟨⟨(R u87 Z346 87),(R (R Z5150 u78 78) u96 96),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6945 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2551 113),Z3874⟩,⟨⟨Z608,(R (R Z5325 u86 86) u126 126),Z608,Z608⟩,⟨Z1964,(R (R Z7387 u16 16) u64 64),Z1964,Z1964⟩,(R u120 (R Z2888 u88 88) 120),(R Z4188 u78 78)⟩,⟨⟨(R u87 Z968 87),Z5822,(R u87 Z968 87),(R u87 Z968 87)⟩,(R u109 (R u107 Z2141 107) 109),Z3327,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4759 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1025,Z6008,Z1025,Z1025⟩,(R u107 Z2230 107),Z3456⟩,⟨⟨(R u1 Z195 1),(R Z4957 u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u27 Z1362 27),Z6758,(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u109 (R u107 Z2409 107) 109),Z3716⟩,⟨⟨(R Z403 u88 88),(R (R Z5185 u78 78) u126 126),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1782,(R Z7172 u64 64),Z1782,Z1782⟩,(R u60 Z2648 60),(R Z4012 u96 96)⟩,⟨⟨(R Z693 u16 16),(R Z5475 u86 86),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z2021,(R Z7822 u64 64),Z2021,Z2021⟩,(R (R Z3047 u91 91) u124 124),(R (R Z4332 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4793,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1096,(R Z6232 u64 64),Z1096,Z1096⟩,(R u60 (R u43 Z2248 43) 60),Z3517⟩,⟨⟨Z258,Z5041,Z258,Z258⟩,⟨(R u90 Z1453 90),(R Z6823 u88 88),(R u90 Z1453 90),(R u90 Z1453 90)⟩,Z2482,Z3765⟩,⟨⟨Z489,(R (R Z5220 u86 86) u126 126),Z489,Z489⟩,⟨Z1847,(R (R Z7320 u16 16) u88 88),Z1847,Z1847⟩,Z2734,(R Z4084 u96 96)⟩,⟨⟨Z775,(R Z5753 u96 96),Z775,Z775⟩,Z2064,(R u109 (R u93 Z3150 93) 109),(R Z4565 u96 96)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4870,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z1192 87),Z6296,(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u45 Z2307 45),Z3613⟩,⟨⟨(R u87 Z329 87),(R (R Z5073 u78 78) u86 86),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u93 (R u87 Z1613 87) 93),(R Z6922 u16 16),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,(R u113 Z2519 113),Z3848⟩,⟨⟨(R u107 Z551 107),Z5298,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u45 Z1892 45),(R (R Z7352 u16 16) u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u120 Z2821 120),(R Z4160 u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5778 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2090,Z3261,(R Z4616 u126 126)⟩⟩,⟨⟨⟨Z174,(R Z4915 u78 78),Z174,Z174⟩,⟨(R u93 (R u90 Z1286 90) 93),Z6540,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,(R u45 Z2332 45),Z3658⟩,⟨⟨Z365,(R (R Z5156 u78 78) u96 96),Z365,Z365⟩,⟨Z1745,(R Z6972 u88 88),Z1745,Z1745⟩,(R u113 Z2555 113),Z3878⟩,⟨⟨Z615,(R Z5376 u96 96),Z615,Z615⟩,⟨Z1976,(R Z7411 u88 88),Z1976,Z1976⟩,(R u120 (R Z2892 u88 88) 120),(R Z4216 u96 96)⟩,⟨⟨Z991,Z5831,Z991,Z991⟩,Z2177,Z3393,(R Z4704 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4766 u78 78) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1036 u88 88),Z6044,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u107 Z2236 107),Z3463⟩,⟨⟨(R u65 Z225 65),(R Z4965 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u27 Z1384 27) u59 59),(R Z6773 u16 16),(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,Z2435,Z3722⟩,⟨⟨(R u65 Z437 65),(R Z5198 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u43 Z1801 43),(R Z7182 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u120 Z2666 120),Z4026⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5483 u86 86),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,Z2046,(R (R u60 (R Z3075 u59 59) 60) u64 64),(R Z4350 u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4803 u86 86) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1102,(R (R Z6248 u16 16) u88 88),Z1102,Z1102⟩,(R u60 (R u43 Z2252 43) 60),Z3545⟩,⟨⟨Z265,Z5050,Z265,Z265⟩,⟨(R u94 (R u93 Z1497 93) 94),Z6857,(R u94 (R u93 Z1497 93) 94),(R u94 (R u93 Z1497 93) 94)⟩,Z2486,Z3774⟩,⟨⟨(R u90 Z501 90),(R Z5270 u96 96),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1858,(R Z7327 u16 16),Z1858,Z1858⟩,(R Z2756 u56 56),Z4104⟩,⟨⟨Z812,(R Z5760 u96 96),Z812,Z812⟩,(R u120 Z2078 120),(R (R Z3180 u30 30) u64 64),(R Z4569 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4883,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u87 Z1196 87) u88 88),Z6325,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,(R u45 Z2311 45),Z3617⟩,⟨⟨(R u87 Z334 87),(R (R Z5093 u78 78) u86 86),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6927 u16 16),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u49 Z2524 49),Z3860⟩,⟨⟨Z579,Z5306,Z579,Z579⟩,⟨(R u109 Z1924 109),(R Z7357 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u87 Z2833 87),(R Z4167 u78 78)⟩,⟨⟨Z906,Z5790,Z906,Z906⟩,(R u120 Z2094 120),(R (R (R Z3313 u96 96) u124 124) u126 126),Z4645⟩⟩,⟨⟨⟨Z179,(R Z4922 u86 86),Z179,Z179⟩,⟨(R u94 (R u90 Z1339 90) 94),Z6620,(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,(R u45 Z2336 45),Z3675⟩,⟨⟨(R Z375 u16 16),(R Z5165 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1768,Z6995,Z1768,Z1768⟩,(R u49 Z2576 49),Z3882⟩,⟨⟨(R u45 Z622 45),Z5396,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1989,(R Z7430 u88 88),Z1989,Z1989⟩,Z2946,Z4230⟩,⟨⟨Z999,Z5846,Z999,Z999⟩,Z2203,Z3417,(R Z4732 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4774 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1041 u88 88),Z6072,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u107 Z2240 107),Z3488⟩,⟨⟨(R u65 Z232 65),(R Z5015 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u27 Z1419 27),(R Z6777 u16 16),(R u27 Z1419 27),(R u27 Z1419 27)⟩,(R (R Z2459 u16 16) u64 64),Z3737⟩,⟨⟨Z466,(R Z5206 u126 126),Z466,Z466⟩,⟨(R u107 Z1818 107),(R (R Z7295 u16 16) u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2687 49),(R Z4044 u126 126)⟩,⟨⟨(R Z748 u16 16),(R (R Z5492 u86 86) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2050,Z3105,(R (R Z4363 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4812 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1111,(R Z6262 u16 16),Z1111,Z1111⟩,(R u107 Z2273 107),Z3553⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z5063 u78 78) u96 96),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u94 (R u93 Z1501 93) 94),Z6870,(R u94 (R u93 Z1501 93) 94),(R u94 (R u93 Z1501 93) 94)⟩,(R u49 Z2495 49),Z3811⟩,⟨⟨(R u43 Z519 43),(R Z5276 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1876,(R (R Z7333 u16 16) u88 88),Z1876,Z1876⟩,(R (R Z2785 u86 86) u126 126),(R Z4122 u78 78)⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R (R Z5766 u96 96) u126 126),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,Z2082,(R (R Z3184 u30 30) u64 64),(R (R Z4582 u96 96) u126 126)⟩⟩,⟨⟨⟨Z152,(R Z4896 u126 126),Z152,Z152⟩,⟨Z1213,(R Z6400 u64 64),Z1213,Z1213⟩,(R u109 Z2317 109),Z3637⟩,⟨⟨Z341,(R (R (R Z5100 u78 78) u86 86) u126 126),Z341,Z341⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6931 u16 16) u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2530 49),Z3864⟩,⟨⟨(R Z590 u16 16),(R Z5319 u86 86),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1943,(R (R Z7376 u16 16) u64 64),Z1943,Z1943⟩,(R u120 Z2877 120),(R (R Z4184 u78 78) u126 126)⟩,⟨⟨(R u90 Z924 90),Z5802,(R u90 Z924 90),(R u90 Z924 90)⟩,(R u45 (R u43 Z2115 43) 45),Z3323,Z4652⟩⟩,⟨⟨⟨Z185,Z4932,Z185,Z185⟩,⟨(R u94 (R u90 Z1346 90) 94),(R Z6688 u64 64),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,(R u109 Z2356 109),Z3683⟩,⟨⟨Z381,(R Z5171 u78 78),Z381,Z381⟩,⟨Z1772,Z7022,Z1772,Z1772⟩,(R u49 Z2588 49),Z3886⟩,⟨⟨(R u45 Z633 45),(R (R Z5464 u86 86) u96 96),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1993,(R Z7485 u64 64),Z1993,Z1993⟩,(R u60 Z2958 60),(R Z4245 u126 126)⟩,⟨⟨Z1003,(R Z5868 u126 126),Z1003,Z1003⟩,(R u43 Z2212 43),Z3434,Z4745⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23486 ok23486)
