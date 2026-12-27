import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s30149 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260715) (lf 57349) (lf 57349)) (node (lf 2751782921) (lf 10939727968) (lf 2751782921) (lf 2751782921)) (node (lf 99135164195684672269221896) (lf 1080956277599633448) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 1004417078864248894) (lf 1908841) (lf 1908841))) (node (node (lf 92919001391241) (lf 3260771) (lf 92919001391241) (lf 92919001391241)) (node (lf 3154468879) (lf 8855355968876922372112) (lf 3154468879) (lf 3154468879)) (node (lf 44535523156041) (lf 1135007169977778230) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127393965) (lf 765702099425329164) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114908697059465) (lf 819744752580083736) (lf 114908697059465) (lf 114908697059465)) (node (lf 1089971177395601554) (lf 7822239225953552613400) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1827033) (lf 1135019264605683788) (lf 1827033) (lf 1827033)) (node (lf 2007157) (lf 765702100633337892) (lf 2007157) (lf 2007157))) (node (node (lf 999903581552427150) (lf 95668451147822) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 34638307647519) (lf 783713203023888414) (lf 34638307647519) (lf 34638307647519)) (node (lf 794719) (lf 140752454795278) (lf 794719) (lf 794719)) (node (lf 1153060609204256988) (lf 8781713142954398154832) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1204363) (lf 3522871) (lf 1204363) (lf 1204363)) (node (lf 15637749897) (lf 7084234350616960499728) (lf 15637749897) (lf 15637749897)) (node (lf 7181279307) (lf 864785692898099244) (lf 7181279307) (lf 7181279307)) (node (lf 132506789388457) (lf 140753462091886) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624500363) (lf 3178869) (lf 13624500363) (lf 13624500363)) (node (lf 105015105904807) (lf 7600770210677578252312) (lf 105015105904807) (lf 105015105904807)) (node (lf 62128917192777) (lf 138546787385402) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735787) (lf 1062942977795899404) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14295408787) (lf 83569326710808) (lf 14295408787) (lf 14295408787)) (node (lf 12819292327) (lf 7379562404179991855128) (lf 12819292327) (lf 12819292327)) (node (lf 5973385289) (lf 1144052852273938528) (lf 5973385289) (lf 5973385289)) (node (lf 8523817079) (lf 1044926379994873894) (lf 8523817079) (lf 8523817079))) (node (node (lf 6509764625) (lf 10939531322) (lf 6509764625) (lf 6509764625)) (node (lf 1144019871287656622) (lf 864777996316704798) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1990885) (lf 122606552842276) (lf 1990885) (lf 1990885)) (lf 140204310388927))) (node (node (node (lf 13221568645) (lf 3490121) (lf 13221568645) (lf 13221568645)) (node (lf 1053936882281627786) (lf 9297870661063897497616) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344827885064449117683724) (lf 1144009971319914542) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726091) (lf 8560027915313891016712) (lf 15906726091) (lf 15906726091))) (node (node (lf 113809185431691) (lf 3539325) (lf 113809185431691) (lf 113809185431691)) (node (lf 4362461229) (lf 756688306724732952) (lf 4362461229) (lf 4362461229)) (node (lf 1080978823360118984) (lf 9371864829330008408128) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 9372026984762366017710) (lf 1062977062656868364) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10671546515) (lf 918841536971112478) (lf 10671546515) (lf 10671546515)) (node (lf 33539064487979) (lf 8855355973274968883224) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007699) (lf 140751649439752) (lf 1007699) (lf 1007699)) (node (lf 2056315) (lf 8560145027595900534826) (lf 2056315) (lf 2056315))) (node (node (lf 10773348923200854310916) (lf 105559559266368) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 774711501327269928) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 116009885728810) (lf 7047258149) (lf 7047258149)) (lf 3252619))) (node (node (node (lf 1122313) (lf 3424599) (lf 1122313) (lf 1122313)) (node (lf 4094009357) (lf 1143993478645497872) (lf 4094009357) (lf 4094009357)) (node (lf 44535523139599) (lf 1135007169977466934) (lf 44535523139599) (lf 44535523139599)) (node (lf 110016824881924623227781164) (lf 8707800026287440527368) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1187857) (lf 878307490117713936) (lf 1187857) (lf 1187857)) (node (lf 7583637521) (lf 9297933715856727310360) (lf 7583637521) (lf 7583637521)) (node (lf 8117540287063797563540) (lf 9298239982621621616704) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363565) (lf 1153035863346249742) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671579275) (lf 107213658980392) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244535) (lf 1080947481506611224) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056347) (lf 127558314950668) (lf 2056347) (lf 2056347)) (node (lf 14020088513050675347516) (lf 140750642249788) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88859811120682653817520134) (lf 109964249989192) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 7822284270745919422504) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 122608297689148) (lf 15369543845) (lf 15369543845)) (lf 3359007)))) (node (node (node (node (lf 155655) (lf 3211569) (lf 155655) (lf 155655)) (node (lf 7046766629) (lf 139651063988320) (lf 7046766629) (lf 7046766629)) (node (lf 114912455598217) (lf 7084333445201925619756) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642341) (lf 1099000917376532542) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 6198790635083801870468) (lf 3309929) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7449468967) (lf 79172891050000) (lf 7449468967) (lf 7449468967)) (node (lf 53331750412361) (lf 918839882200645690) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368015970476) (lf 1062939679260966924) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13959831694) (lf 107212584730648) (lf 13959831694) (lf 13959831694)) (node (lf 1351829) (lf 9297978751853001097240) (lf 1351829) (lf 1351829)) (node (lf 1728711) (lf 1135020364117311566) (lf 1728711) (lf 1728711)) (node (lf 68727597867093) (lf 855774093315112996) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 532511) (lf 107214597996598) (lf 532511) (lf 532511)) (node (lf 96111964126363120197550110) (lf 7084369466302363254814) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1827023) (lf 116008409333780) (lf 1827023) (lf 1827023)) (node (lf 14093884496544902398014) (lf 1153052362060709992) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32438613270539) (lf 7822104113566684741648) (lf 32438613270539) (lf 32438613270539)) (node (lf 15772262603) (lf 9371810775139363586092) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461608) (lf 74770817318920) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5167751181) (lf 3408249) (lf 5167751181) (lf 5167751181)) (node (lf 131404458746027) (lf 711652312061558808) (lf 131404458746027) (lf 131404458746027)) (node (lf 101553901350691461298454544) (lf 7600959383852160712768) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192058063) (lf 104457765879820) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14295408773) (lf 89620399194136) (lf 14295408773) (lf 14295408773)) (node (lf 1499305) (lf 864774697781821464) (lf 1499305) (lf 1499305)) (node (lf 8120967257) (lf 122604673400840) (lf 8120967257) (lf 8120967257)) (node (lf 16577880247) (lf 1153025969352065062) (lf 16577880247) (lf 16577880247))) (node (node (lf 319523) (lf 138551552344122) (lf 319523) (lf 319523)) (node (lf 1144019320927797406) (lf 9371810767442782191646) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1990887) (lf 1071979317867429924) (lf 1990887) (lf 1990887)) (lf 9445881518900173848766))) (node (node (node (lf 882795696851320965) (lf 3359055) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 4094009387) (lf 8855193839290336739344) (lf 4094009387) (lf 4094009387)) (node (lf 121510062301381) (lf 864786794020339758) (lf 121510062301381) (lf 121510062301381)) (node (lf 15772246187) (lf 765686707470549000) (lf 15772246187) (lf 15772246187))) (node (node (lf 96217938927759) (lf 3441023) (lf 96217938927759) (lf 96217938927759)) (node (lf 3154452497) (lf 9371702677753190219800) (lf 3154452497) (lf 3154452497)) (node (lf 696403) (lf 927847084408291392) (lf 696403) (lf 696403)) (node (lf 9372022478413690945710) (lf 140753461166092) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1253401) (lf 107212987891742) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 8855364980474223640600) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810643) (lf 116009482878988) (lf 1810643) (lf 1810643)) (node (lf 8523833403) (lf 855781789896507442) (lf 8523833403) (lf 8523833403))) (node (node (lf 11342749829) (lf 105561169854499) (lf 11342749829) (lf 11342749829)) (node (lf 97926681115941660810297348) (lf 783718700582027304) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 950367284923760682) (lf 7852564549) (lf 7852564549)) (lf 3178761))) (node (node (node (lf 79790579942186610048679940) (lf 3440987) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926403915789) (lf 7822284257551779889168) (lf 59926403915789) (lf 59926403915789)) (node (lf 100948774286038799349235726) (lf 7822284278442500816950) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127639757) (lf 1153055654153191432) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1140973577) (lf 79171280199696) (lf 1140973577) (lf 1140973577)) (node (lf 11216124825265393434640) (lf 7084333434206809341976) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 729171) (lf 7600977402648716738632) (lf 729171) (lf 729171)) (node (lf 141303419363537) (lf 7010510426915794632724) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 499733) (lf 878307491996762156) (lf 499733) (lf 499733)) (node (lf 35738356211759) (lf 1143997876692516888) (lf 35738356211759) (lf 35738356211759)) (node (lf 8389402717) (lf 134154579509260) (lf 8389402717) (lf 8389402717)) (node (lf 141304224768245) (lf 140753058463804) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 100617059360903) (lf 112163273048140) (lf 100617059360903) (lf 100617059360903)) (node (lf 13893181639) (lf 9298023796645367906344) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 114354779979836) (lf 7047274535) (lf 7047274535)) (lf 3195173)))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 1138821) (lf 1138821)) (node (lf 92919941079177) (lf 138551552344184) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769540) (lf 864785690750566444) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 1098994320709419076) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7379454317793767399558) (lf 3195245) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 34637770743847) (lf 6198817661073102192664) (lf 34637770743847) (lf 34637770743847)) (node (lf 53331750412305) (lf 1080969471201902650) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826572574799) (lf 1044926379994693644) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3422724115) (lf 878307490654584856) (lf 3422724115) (lf 3422724115)) (node (lf 134152365310100) (lf 918817891968040984) (lf 134152365310100) (lf 134152365310100)) (node (lf 2023647) (lf 1135023662652194900) (lf 2023647) (lf 2023647)) (node (lf 16980549875) (lf 8560226089090658467876) (lf 16980549875) (lf 16980549875))) (node (node (lf 6509813785) (lf 954870335600754742) (lf 6509813785) (lf 6509813785)) (node (lf 106115691307167) (lf 864777994169171998) (lf 106115691307167) (lf 106115691307167)) (node (lf 843877) (lf 1062965520469164052) (lf 843877) (lf 843877)) (lf 141304358985975))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 9297843639466133225488) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634004080183119200394) (lf 1135001672419639340) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080992018976014504) (lf 140746615259144) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 43433863536651) (lf 3506553) (lf 43433863536651) (lf 43433863536651)) (node (lf 131403384938639) (lf 6420223625954293252120) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858316945) (lf 900825486644019264) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507191861423) (lf 129749620326412) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 3691192343) (lf 1144021517937393688) (lf 3691192343) (lf 3691192343)) (node (lf 12282306713) (lf 9371810764144247308312) (lf 12282306713) (lf 12282306713)) (node (lf 8120901657) (lf 1004393985495842824) (lf 8120901657) (lf 8120901657)) (node (lf 1144050111280365750) (lf 855777391849996330) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1368227) (lf 918839888039215168) (lf 1368227) (lf 1368227)) (node (lf 532541) (lf 927828391100006430) (lf 532541) (lf 532541)) (node (lf 1925315) (lf 1004396186532397094) (lf 1925315) (lf 1925315)) (lf 141304358904001))) (node (node (node (lf 4765048839) (lf 3539279) (lf 4765048839) (lf 4765048839)) (node (lf 24741897609229) (lf 774698307187736592) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 927837187193028654) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792478797) (lf 882780298319200264) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 113810124955787) (lf 734170311808974864) (lf 113810124955787) (lf 113810124955787)) (node (lf 7583686673) (lf 7084324427007554584600) (lf 7583686673) (lf 7583686673)) (node (lf 1728659) (lf 954868682172563520) (lf 1728659) (lf 1728659)) (node (lf 7584211049) (lf 7010510423617259749390) (lf 7584211049) (lf 7584211049))) (node (node (lf 10268876937) (lf 864783498371137576) (lf 10268876937) (lf 10268876937)) (node (lf 4094124077) (lf 8855392002071987912728) (lf 4094124077) (lf 4094124077)) (node (lf 1827019) (lf 116009885581324) (lf 1827019) (lf 1827019)) (node (lf 16980599027) (lf 882809985133166652) (lf 16980599027) (lf 16980599027))) (node (node (lf 8412490009117514285188) (lf 1135012670153392192) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377215173) (lf 7084369471799921393704) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 1071972721200316458) (lf 16443580645) (lf 16443580645)) (lf 3195149))) (node (node (node (lf 84122371432583) (lf 3375457) (lf 84122371432583) (lf 84122371432583)) (node (lf 129753983303844) (lf 9298023783451228373008) (lf 129753983303844) (lf 129753983303844)) (node (lf 131405666967755) (lf 9298023804341949300790) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057823949) (lf 140747017928716) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1140957193) (lf 734173610880778264) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 8855220865286147522584) (lf 1466419) (lf 1466419)) (node (lf 680007) (lf 954873078608461896) (lf 680007) (lf 680007)) (node (lf 141303419314385) (lf 1062930883168141332) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1302559) (lf 107213927415852) (lf 1302559) (lf 1302559)) (node (lf 69823350956079) (lf 756691605259616286) (lf 69823350956079) (lf 69823350956079)) (node (lf 761941) (lf 1004393985898496014) (lf 761941) (lf 761941)) (node (lf 141304224719069) (lf 140753863868476) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8486322024707362447522) (lf 113262784675918) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13893165191) (lf 8855355982071061905448) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 129757338239036) (lf 16577798375) (lf 16577798375)) (lf 3162407)))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 1138823) (lf 1138823)) (node (lf 128104447402121) (lf 6346364587667236257808) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769480) (lf 7379562415175108132908) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205353373736) (lf 1071986461069115487) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 2885804043) (lf 3285391) (lf 2885804043) (lf 2885804043)) (node (lf 61027123585067) (lf 711652307900809240) (lf 61027123585067) (lf 61027123585067)) (node (lf 44535388905489) (lf 113256140750906) (lf 44535388905489) (lf 44535388905489)) (node (lf 61030076637231) (lf 93462515236876) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 5704458261) (lf 954852741401444376) (lf 5704458261) (lf 5704458261)) (node (lf 11437512784544503578662) (lf 1080947480969297944) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2023575) (lf 1135039055815114848) (lf 2023575) (lf 2023575)) (node (lf 16980549845) (lf 7010564480006927826982) (lf 16980549845) (lf 16980549845))) (node (node (lf 794649) (lf 105564055535674) (lf 794649) (lf 794649)) (node (lf 140200551833775) (lf 7379562407478526738462) (lf 140200551833775) (lf 140200551833775)) (node (lf 942187) (lf 1004393987374891044) (lf 942187) (lf 942187)) (lf 141304358953151))) (node (node (node (lf 4630683653) (lf 3375433) (lf 4630683653) (lf 4630683653)) (node (lf 129204361732267) (lf 7084261372214724771856) (lf 129204361732267) (lf 129204361732267)) (node (lf 59928820162629) (lf 819750796135940142) (lf 59928820162629) (lf 59928820162629)) (node (lf 7181262891) (lf 1153002877594271752) (lf 7181262891) (lf 7181262891))) (node (node (lf 81605370723245044590043146) (lf 3391869) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 1071952929991475342) (lf 7379454317788934766616) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 132505178579145) (lf 7822338327135587500096) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203773452463) (lf 1062957271447273484) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10268893331) (lf 864780749256523806) (lf 10268893331) (lf 10268893331)) (node (lf 12953395353) (lf 8855337958876459368472) (lf 12953395353) (lf 12953395353)) (node (lf 119311240331416) (lf 122604673794056) (lf 119311240331416) (lf 119311240331416)) (node (lf 1693419988264583256) (lf 1062942977796046890) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 55528088969221) (lf 954868685058244672) (lf 55528088969221) (lf 55528088969221)) (node (lf 614467) (lf 1134993975838244894) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 1044957720237375526) (lf 1876069) (lf 1876069)) (lf 141304291885248))) (node (node (node (lf 11208351879) (lf 3490133) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964941) (lf 7084369458605781860368) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062970472097464516) (lf 1135002771931267118) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129722466349) (lf 7674701293364533772296) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7600842263877932630150) (lf 107212047859728) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583834157) (lf 7822194189957278826520) (lf 7583834157) (lf 7583834157)) (node (lf 102762089264516544363790356) (lf 105561170116672) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584194641) (lf 936826793187835918) (lf 7584194641) (lf 7584194641))) (node (node (lf 253979) (lf 92369916264488) (lf 253979) (lf 253979)) (node (lf 8389140541) (lf 1080947480969609240) (lf 8389140541) (lf 8389140541)) (node (lf 2056403) (lf 14965768204) (lf 2056403) (lf 2056403)) (node (lf 1144052860663513322) (lf 140750239547452) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 56628540153895) (lf 918844288233209928) (lf 56628540153895) (lf 56628540153895)) (node (lf 7822338331541218279556) (lf 92365419659304) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 1004407182454145074) (lf 15906676933) (lf 15906676933)) (lf 3424537))) (node (node (node (lf 84122371432581) (lf 3490145) (lf 84122371432581) (lf 84122371432581)) (node (lf 15839109284) (lf 900799096754339856) (lf 15839109284) (lf 15839109284)) (node (lf 8781650092566125297806) (lf 927841585239539766) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057627309) (lf 81367887151116) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5435957261) (lf 774708756306296856) (lf 5435957261) (lf 5435957261)) (node (lf 11289920815357227327522) (lf 819738698957897752) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 581655) (lf 8855365009061525962828) (lf 581655) (lf 581655)) (node (lf 1153054011731804368) (lf 1153052356423565332) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 105014031999119) (lf 864786796906020910) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705591) (lf 6715398556030482104350) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832804045) (lf 122605076447246) (lf 14832804045) (lf 14832804045)) (node (lf 1153060609606975724) (lf 1153049061109858372) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1384489) (lf 116561319755860) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 1080956277062631464) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 17181597756) (lf 16040911015) (lf 16040911015)) (lf 3326247))))) (node (node (node (node (node (lf 90117) (lf 3309867) (lf 90117) (lf 90117)) (node (lf 7046766631) (lf 13087211616) (lf 7046766631) (lf 7046766631)) (node (lf 99135754527527676485877768) (lf 9372026945722454507560) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642343) (lf 1044957721847988286) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 110511187435657) (lf 3309923) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449468971) (lf 8855364976076177129488) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412365) (lf 1144014369366736950) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368016167116) (lf 90163980304396) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9731948680) (lf 878301993096364056) (lf 9731948680) (lf 9731948680)) (node (lf 1466533) (lf 819738701508034584) (lf 1466533) (lf 1466533)) (node (lf 1777863) (lf 1144026463994642508) (lf 1777863) (lf 1777863)) (node (lf 68727597867123) (lf 7010528450110397169700) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 8191210140077751713934) (lf 107214061436974) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216672815) (lf 9297942726354516951070) (lf 69823216672815) (lf 69823216672815)) (node (lf 778319) (lf 1004392886789505044) (lf 778319) (lf 778319)) (node (lf 2089087) (lf 1153052360450097232) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335435) (lf 3359035) (lf 1335435) (lf 1335435)) (node (lf 1044928033423917192) (lf 7379382255796850196496) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5167996939) (lf 8855301941074556616748) (lf 5167996939) (lf 5167996939)) (node (lf 128108474212521) (lf 140753864745076) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 909820593553129611) (lf 3277173) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 96218744414351) (lf 7822131139562495524888) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750363153) (lf 139646433230906) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192090831) (lf 1071950177184858124) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10268876933) (lf 107212585041944) (lf 10268876933) (lf 10268876933)) (node (lf 105015642841255) (lf 7527136356769936703512) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901717) (lf 1144052852273938552) (lf 8120901717) (lf 8120901717)) (node (lf 8121147447) (lf 1071947978161750054) (lf 8121147447) (lf 8121147447))) (node (node (lf 6510092313) (lf 13087014970) (lf 6510092313) (lf 6510092313)) (node (lf 1144019871287656606) (lf 8855301933377975222302) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1876163) (lf 1004407181514620964) (lf 1876163) (lf 1876163)) (lf 9445881521099734106334))) (node (node (node (lf 11074183301) (lf 3293515) (lf 11074183301) (lf 11074183301)) (node (lf 1053937981793255562) (lf 6420223621556246741008) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 100344827939109294114897932) (lf 7822284274044454305838) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726059) (lf 747672308961034248) (lf 15906726059) (lf 15906726059))) (node (node (lf 87420906365063) (lf 3359103) (lf 87420906365063) (lf 87420906365063)) (node (lf 3154485265) (lf 8855193843688383250456) (lf 3154485265) (lf 3154485265)) (node (lf 1080978823360086160) (lf 7822347334334842257472) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8855513644349823500462) (lf 140753058463756) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671546503) (lf 89620801650718) (lf 10671546503) (lf 10671546503)) (node (lf 67624059232307) (lf 9371864807339775852568) (lf 67624059232307) (lf 67624059232307)) (node (lf 1007691) (lf 140752454746120) (lf 1007691) (lf 1007691)) (node (lf 8523849851) (lf 1153025969620500522) (lf 8523849851) (lf 8523849851))) (node (node (lf 11611218085) (lf 107215269396544) (lf 11611218085) (lf 11611218085)) (node (lf 46734412161093) (lf 6715398561528040243240) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 122606955495466) (lf 7852630117) (lf 7852630117)) (lf 3285391))) (node (node (node (lf 40133852274697) (lf 3490135) (lf 40133852274697) (lf 40133852274697)) (node (lf 7315365933) (lf 7379562399781945344016) (lf 7315365933) (lf 7315365933)) (node (lf 61028331806735) (lf 1144014369366425654) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091627) (lf 8781587002582412951560) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9346855575561) (lf 900827137522073616) (lf 9346855575561) (lf 9346855575561)) (node (lf 7583834129) (lf 9371720692151699734552) (lf 7583834129) (lf 7583834129)) (node (lf 9003002018649834406036) (lf 9372026958916594040896) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107217) (lf 8781713106670514438158) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 86871821664394) (lf 783720904101576748) (lf 86871821664394) (lf 86871821664394)) (node (lf 35738356244527) (lf 9298239960631389061144) (lf 35738356244527) (lf 35738356244527)) (node (lf 9224371956932425629850) (lf 129756532932620) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050675216444) (lf 1044949469739221052) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 100617059377319) (lf 1144024269602144328) (lf 100617059377319) (lf 100617059377319)) (node (lf 5302198343) (lf 864783493874843688) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 107757710114876) (lf 7449944167) (lf 7449944167)) (lf 3440927)))) (node (node (node (node (lf 155659) (lf 3244337) (lf 155659) (lf 155659)) (node (lf 57727112224777) (lf 131954482544752) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 783720899605282860) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500738601) (lf 140751649882174) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7379382255801213173892) (lf 3342697) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4228243471) (lf 1134986279256850448) (lf 4228243471) (lf 4228243471)) (node (lf 62127843434569) (lf 927847081589604410) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298226494919463764140) (lf 140748494503948) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 114358941237384) (lf 864774695634100248) (lf 114358941237384) (lf 114358941237384)) (node (lf 2007205) (lf 9371765728147973521432) (lf 2007205) (lf 2007205)) (node (lf 2023635) (lf 1144027563506270286) (lf 2023635) (lf 2023635)) (node (lf 66528306045013) (lf 1044925280483246116) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 794655) (lf 864791194952532022) (lf 794655) (lf 794655)) (node (lf 106115691372719) (lf 819742000042917918) (lf 106115691372719) (lf 106115691372719)) (node (lf 2089183) (lf 122605479100436) (lf 2089183) (lf 2089183)) (lf 14093884496544365527102))) (node (node (node (lf 1089541) (lf 3244349) (lf 1089541) (lf 1089541)) (node (lf 58827831877675) (lf 684626314640162832) (lf 58827831877675) (lf 58827831877675)) (node (lf 13758980235) (lf 918828888426643500) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 936823494652559368) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384971407) (lf 9297870665461944008728) (lf 131403384971407) (lf 131403384971407)) (node (lf 101553901350691461164236816) (lf 7822320312737077985344) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507192058031) (lf 107756703416332) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 954846693886673028) (lf 107212585238552) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1499289) (lf 8855301930079440338968) (lf 1499289) (lf 1499289)) (node (lf 6510288921) (lf 1004380791356112904) (lf 6510288921) (lf 6510288921)) (node (lf 17114783975) (lf 8560172046994641551398) (lf 17114783975) (lf 17114783975))) (node (node (lf 352291) (lf 139651063988282) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 900806793335734302) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 1099000915631702052) (lf 1892547) (lf 1892547)) (lf 9408965512754617893054))) (node (node (node (lf 1006706695) (lf 3408207) (lf 1006706695) (lf 1006706695)) (node (lf 3020251149) (lf 756683910288834576) (lf 3020251149) (lf 3020251149)) (node (lf 130306155323589) (lf 9371810776238875213870) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 7674611221371986198536) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113810124972175) (lf 3473791) (lf 113810124972175) (lf 113810124972175)) (node (lf 7583686697) (lf 6420241640352802766872) (lf 7583686697) (lf 7583686697)) (node (lf 1745107) (lf 9298086860234290741312) (lf 1745107) (lf 1745107)) (node (lf 1974385) (lf 140753863868428) (lf 1974385) (lf 1974385))) (node (node (lf 13745439023113) (lf 1134996726899245086) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738222026797) (lf 9298086838244058185752) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810635) (lf 122606552645644) (lf 1810635) (lf 1810635)) (node (lf 8255332411) (lf 1044932977064640562) (lf 8255332411) (lf 8255332411))) (node (node (lf 15369314469) (lf 105564055994432) (lf 15369314469) (lf 15369314469)) (node (lf 117111747322053) (lf 9297942731852075089960) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 950373881993625642) (lf 7852564517) (lf 7852564517)) (lf 3211529))) (node (node (node (lf 79791760605864921497911300) (lf 3490139) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59927477723149) (lf 864770299735310352) (lf 59927477723149) (lf 59927477723149)) (node (lf 100949364644900102929465358) (lf 864791190456238134) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639725) (lf 747675606019325964) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1140973577) (lf 107212048171024) (lf 1140973577) (lf 1140973577)) (node (lf 11216124835161132335120) (lf 7527055291976643887128) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 729159) (lf 918844281589432392) (lf 729159) (lf 729159)) (node (lf 141303419347177) (lf 765693304540315668) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 499725) (lf 94568939520044) (lf 499725) (lf 499725)) (node (lf 35738356211743) (lf 9372080980121890029592) (lf 35738356211743) (lf 35738356211743)) (node (lf 794717) (lf 134155384815628) (lf 794717) (lf 794717)) (node (lf 141304224768237) (lf 1099008059235991612) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 127005875364007) (lf 1080976073842098252) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503794375) (lf 9371810772940340330536) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 127558314950716) (lf 7449927719) (lf 7449927719)) (lf 3227941)))) (node (node (node (node (lf 1204357) (lf 3227955) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 139651063988344) (lf 128104447402149) (lf 128104447402149)) (node (lf 7969930299079227113608) (lf 94564442914860) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500509225) (lf 1044957723055947856) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7379454317793767399556) (lf 3244397) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 25841409253391) (lf 6346391613663047041048) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434513) (lf 105561169854522) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826572574767) (lf 1062940778772611084) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7748434236364146507923) (lf 900827138058944536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 927825091356999704) (lf 1499191) (lf 1499191)) (node (lf 1826967) (lf 1144030862041153620) (lf 1826967) (lf 1826967)) (node (lf 16443662549) (lf 765703200144965670) (lf 16443662549) (lf 16443662549))) (node (node (lf 6509813777) (lf 100066497658934) (lf 6509813777) (lf 6509813777)) (node (lf 140200686117039) (lf 86867861520414) (lf 140200686117039) (lf 140200686117039)) (node (lf 876645) (lf 1062972117538930708) (lf 876645) (lf 876645)) (lf 141304358985967))) (node (node (node (lf 2483134469) (lf 3178821) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267570048622626) (lf 9371630615761105649680) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1679437) (lf 1144008871808598060) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 639585917903945736) (lf 7449976939) (lf 7449976939))) (node (node (lf 43433863536647) (lf 3187075) (lf 43433863536647) (lf 43433863536647)) (node (lf 131404458745999) (lf 6715371531134182948888) (lf 131404458745999) (lf 131404458745999)) (node (lf 132505178595529) (lf 9298059838636526469184) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773485263) (lf 130849266171916) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3691175955) (lf 878297595452440606) (lf 3691175955) (lf 3691175955)) (node (lf 1581225) (lf 7527172385566955733016) (lf 1581225) (lf 1581225)) (node (lf 14564368585) (lf 950352988990685192) (lf 14564368585) (lf 14564368585)) (node (lf 66528440393833) (lf 882798990016872490) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1400995) (lf 918841539252813888) (lf 1400995) (lf 1400995)) (node (lf 17248559295) (lf 954849988864278558) (lf 17248559295) (lf 17248559295)) (node (lf 1990851) (lf 1004400584578973734) (lf 1990851) (lf 1990851)) (lf 141304224686273))) (node (node (node (lf 9597689991) (lf 3293521) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964965) (lf 7084333429808762830864) (lf 59926403964965) (lf 59926403964965)) (node (lf 990906280989769924) (lf 954858784957300782) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129722662989) (lf 936823494652952584) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 96217938911367) (lf 878285499884830736) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362444841) (lf 7379472332187444281368) (lf 4362444841) (lf 4362444841)) (node (lf 1744981) (lf 9298113881832055013440) (lf 1744981) (lf 1744981)) (node (lf 7584211025) (lf 8707610878401625505806) (lf 7584211025) (lf 7584211025))) (node (node (lf 14563877001) (lf 878307491728326696) (lf 14563877001) (lf 14563877001)) (node (lf 68723570860077) (lf 954846691940007960) (lf 68723570860077) (lf 68723570860077)) (node (lf 2056415) (lf 122606955347980) (lf 2056415) (lf 2056415)) (node (lf 16980599019) (lf 936853181466918972) (lf 16980599019) (lf 16980599019))) (node (node (lf 1368103) (lf 1135014321366990912) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 819747497601056808) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 1071979318270083114) (lf 15638241477) (lf 15638241477)) (lf 3293453))) (node (node (node (lf 92918464454791) (lf 3408225) (lf 92918464454791) (lf 92918464454791)) (node (lf 129753983303844) (lf 9371810759746200797200) (lf 129753983303844) (lf 129753983303844)) (node (lf 131405666967695) (lf 9371810780636921724982) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823917) (lf 738671705165299724) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1140957193) (lf 878288798956634136) (lf 1140957193) (lf 1140957193)) (node (lf 32439284424723) (lf 783709906099617816) (lf 32439284424723) (lf 32439284424723)) (node (lf 974931) (lf 1135017065582428232) (lf 974931) (lf 974931)) (node (lf 1153054011731837160) (lf 1071938082557100052) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 4228112399) (lf 1135014320024813612) (lf 4228112399) (lf 4228112399)) (node (lf 69823350956063) (lf 9371702681051725103134) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369933) (lf 950352989393338382) (lf 8389369933) (lf 8389369933)) (node (lf 141304224653533) (lf 8560226103384309628990) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8486285992611741450374) (lf 116559172075604) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 927833888658145320) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 134154579509308) (lf 15638257863) (lf 15638257863)) (lf 3211559)))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 1204359) (lf 1204359)) (node (lf 11342749833) (lf 6420151563962208682000) (lf 11342749833) (lf 11342749833)) (node (lf 8560262142083443753096) (lf 7527136367765052981292) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789404873) (lf 1099008065611399276) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5033517067) (lf 3342703) (lf 5033517067) (lf 5033517067)) (node (lf 61026049810447) (lf 7084261376612771282968) (lf 61026049810447) (lf 61026049810447)) (node (lf 62128917192781) (lf 116554675683386) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438291535) (lf 855777391849848844) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5704425477) (lf 954870333587488792) (lf 5704425477) (lf 5704425477)) (node (lf 11437512784544503578646) (lf 83570937249816) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798002143725928598) (lf 1144046255204073568) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443547861) (lf 1153019372282200102) (lf 16443547861) (lf 16443547861))) (node (node (lf 532497) (lf 107215269134394) (lf 532497) (lf 532497)) (node (lf 140200551833759) (lf 7527136360068471586846) (lf 140200551833759) (lf 140200551833759)) (node (lf 106994141370981130044981282) (lf 950352990869733412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304358887615))) (node (node (node (lf 4630814725) (lf 3408201) (lf 4630814725) (lf 4630814725)) (node (lf 783720904639398026) (lf 711647912404434960) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 59928820162573) (lf 9371765740242601426990) (lf 59928820162573) (lf 59928820162573)) (node (lf 109412288176133265261412394) (lf 6125057697579801018376) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 81605370723245044590043142) (lf 3416479) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1071961176664260750) (lf 7527028270378879615000) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912724066449) (lf 918839883542921280) (lf 114912724066449) (lf 114912724066449)) (node (lf 131407143362735) (lf 140750642249740) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 10671562903) (lf 864777994370547742) (lf 10671562903) (lf 10671562903)) (node (lf 105565331456152) (lf 7600977376260437671960) (lf 105565331456152) (lf 105565331456152)) (node (lf 761931) (lf 1004407179635572744) (lf 761931) (lf 761931)) (node (lf 13872496543863466164312) (lf 1071950177185005610) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10773096719422698307588) (lf 954870336271843392) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1614019) (lf 1144001175227203614) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 1071979318001647654) (lf 7315726437) (lf 7315726437)) (lf 1157564759124345024))) (node (node (node (lf 11208417415) (lf 3539285) (lf 11208417415) (lf 11208417415)) (node (lf 4094009381) (lf 819734303461523472) (lf 4094009381) (lf 4094009381)) (node (lf 1062970472298815684) (lf 1144009971320225838) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 68726792233005) (lf 7674728314962298044424) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7600842271574581174410) (lf 864770297587589136) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 7583670289) (lf 774702705234247704) (lf 7583670289) (lf 7583670289)) (node (lf 102762974726248130400632852) (lf 1135012667535917120) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584161873) (lf 1044913185855340558) (lf 7584161873) (lf 7584161873))) (node (node (lf 483355) (lf 92365419733032) (lf 483355) (lf 483355)) (node (lf 8389107757) (lf 83570937561112) (lf 8389107757) (lf 8389107757)) (node (lf 1728667) (lf 116011227922444) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 936856480001851452) (lf 2072701) (lf 2072701))) (node (node (lf 88858040197222780681601030) (lf 954873085252239432) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412634141899923931268) (lf 1144006672785031208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 104459175182396) (lf 15906676901) (lf 15906676901)) (lf 3490073))) (node (node (node (lf 92918464454789) (lf 3514795) (lf 92918464454789) (lf 92918464454789)) (node (lf 1433647) (lf 8855337954478412857360) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125265038) (lf 954863183003811894) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127590605) (lf 1044916484389896204) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 139273) (lf 878296495538143256) (lf 139273) (lf 139273)) (node (lf 11289920815357025861650) (lf 7084369463003828371480) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 974871) (lf 954875277631717452) (lf 974871) (lf 974871)) (node (lf 1153054011597586640) (lf 747687702123823140) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 999886538786652302) (lf 878307492130979886) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 34638576082975) (lf 783713200473751582) (lf 34638576082975) (lf 34638576082975)) (node (lf 16980353237) (lf 1004407180038225934) (lf 16980353237) (lf 16980353237)) (node (lf 1153060609606975708) (lf 8707908152260916215888) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 2751782949) (lf 1144030866671910996) (lf 2751782949) (lf 2751782949)) (node (lf 57729259970569) (lf 92367030583336) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 17180647484) (lf 16577781927) (lf 16577781927)) (lf 3162411))))) (node (node (node (node (node (lf 155653) (lf 3326251) (lf 155653) (lf 155653)) (node (lf 57727112241161) (lf 138551552344160) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 9372080988917983051816) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500755017) (lf 1062972120357503038) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 110512261177481) (lf 3342691) (lf 110512261177481) (lf 110512261177481)) (node (lf 4228243495) (lf 954842292282884112) (lf 4228243495) (lf 4228243495)) (node (lf 62127843434573) (lf 9372080996614564446262) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368016167084) (lf 855774093314916364) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 114358941237384) (lf 83566776311832) (lf 114358941237384) (lf 114358941237384)) (node (lf 1466517) (lf 8855256894083166552088) (lf 1466517) (lf 1466517)) (node (lf 2023641) (lf 954876377143345230) (lf 2023641) (lf 2023641)) (node (lf 66528306159701) (lf 8707628904894762926116) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 253977) (lf 1080971124630487086) (lf 253977) (lf 253977)) (node (lf 69823216672799) (lf 9371729702649489375262) (lf 69823216672799) (lf 69823216672799)) (node (lf 1040479) (lf 1004393986301149204) (lf 1040479) (lf 1040479)) (node (lf 69826975227967) (lf 8781713156148537688168) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1597579) (lf 3391803) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 7526956208386795044880) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 864785694508711980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789159081) (lf 639585914816921608) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3020038157) (lf 3252619) (lf 3020038157) (lf 3020038157)) (node (lf 131403384971431) (lf 711652310450946072) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843385361) (lf 1144052852273938490) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192090799) (lf 1098971775351734284) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117108257235077) (lf 1080953530968047640) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 7600923333064909127704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385241) (lf 116009886015530) (lf 5973385241) (lf 5973385241)) (node (lf 8523800631) (lf 140748628918310) (lf 8523800631) (lf 8523800631))) (node (node (lf 6510092305) (lf 131954482479162) (lf 6510092305) (lf 6510092305)) (node (lf 1144019871287591070) (lf 864777997927317534) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1876131) (lf 1044957720103157796) (lf 1876131) (lf 1876131)) (lf 9445881521099733975230))) (node (node (node (lf 13221666949) (lf 3375437) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 7084306408210998558736) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 864786792409727022) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943787) (lf 7674593206973476683784) (lf 16040943787) (lf 16040943787))) (node (node (lf 96216999387271) (lf 3383707) (lf 96216999387271) (lf 96216999387271)) (node (lf 7583686701) (lf 756688308335345688) (lf 7583686701) (lf 7583686701)) (node (lf 1080978823225868432) (lf 927847082797678656) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9372026984762365821102) (lf 1099008059235991564) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12282224791) (lf 107212987695134) (lf 12282224791) (lf 12282224791)) (node (lf 34638576115755) (lf 7822347312344609701912) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608356753915930) (lf 116008409006092) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8389615675) (lf 1153035865225297962) (lf 8389615675) (lf 8389615675))) (node (node (lf 95119098552453) (lf 1080969474624847936) (lf 95119098552453) (lf 95119098552453)) (node (lf 55531042086981) (lf 783718698031890472) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 950363986388828202) (lf 7315693637) (lf 7315693637)) (lf 3293443))) (node (node (node (lf 40134926016521) (lf 3359067) (lf 40134926016521) (lf 40134926016521)) (node (lf 7315234829) (lf 7527136352371890192400) (lf 7315234829) (lf 7315234829)) (node (lf 61028197556239) (lf 7379562420672666271798) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057873101) (lf 9002947931467330224136) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1140973581) (lf 79171279937552) (lf 1140973581) (lf 1140973581)) (node (lf 11215908652483279650832) (lf 6715398552731947221016) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 9002984002601856041108) (lf 1135012667536113728) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419363561) (lf 738671706776043540) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 499739) (lf 94568939208748) (lf 499739) (lf 499739)) (node (lf 35738356244511) (lf 9372026936926361485336) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321749) (lf 129757338238988) (lf 6510321749) (lf 6510321749)) (node (lf 14020088513050138345532) (lf 140751447654460) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 96218610196615) (lf 954875282128011340) (lf 96218610196615) (lf 96218610196615)) (node (lf 6912811079) (lf 8855301938875533361192) (lf 6912811079) (lf 6912811079)) (node (lf 7986815079) (lf 116011630624828) (lf 7986815079) (lf 7986815079)) (lf 3490079)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766601) (lf 1135039060579942512) (lf 7046766601) (lf 7046766601)) (node (lf 128107132035209) (lf 7084369473998944649260) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642313) (lf 140752455188542) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7379454313395251101828) (lf 3391851) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7449600047) (lf 1143993478645809168) (lf 7449600047) (lf 7449600047)) (node (lf 44535523123217) (lf 954868679756480570) (lf 44535523123217) (lf 44535523123217)) (node (lf 9298240007367613317292) (lf 91263491948556) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13959831688) (lf 864780748853870616) (lf 13959831688) (lf 13959831688)) (node (lf 2007189) (lf 864774695634288664) (lf 2007189) (lf 2007189)) (node (lf 1728663) (lf 1080980466318442580) (lf 1728663) (lf 1728663)) (node (lf 13724936101522781798484) (lf 1062939679261163556) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 2080579601) (lf 878307492667850806) (lf 2080579601) (lf 2080579601)) (node (lf 106115691372703) (lf 9297978755151535980574) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826975) (lf 1004407180440879124) (lf 1826975) (lf 1826975)) (lf 14093884494345342271550))) (node (node (node (lf 872488965) (lf 3162431) (lf 872488965) (lf 872488965)) (node (lf 32438747488267) (lf 8855121781696298680336) (lf 32438747488267) (lf 32438747488267)) (node (lf 15772278987) (lf 954857685445673004) (lf 15772278987) (lf 15772278987)) (node (lf 1049465172316979368) (lf 1044909887320064008) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 105015105872015) (lf 9371657641756916432920) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858317001) (lf 900825485033406528) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735759) (lf 114354578489356) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1237015) (lf 1134996726496591896) (lf 1237015) (lf 1237015)) (node (lf 12953510057) (lf 864774699392434200) (lf 12953510057) (lf 12953510057)) (node (lf 8120901705) (lf 1004384089891045384) (lf 8120901705) (lf 8120901705)) (node (lf 17114783927) (lf 8560226090190170095654) (lf 17114783927) (lf 17114783927))) (node (node (lf 417827) (lf 900825489529700416) (lf 417827) (lf 417827)) (node (lf 4362592317) (lf 918821191845249054) (lf 4362592317) (lf 4362592317)) (node (lf 1892515) (lf 140752454975524) (lf 1892515) (lf 1892515)) (lf 141304359002353))) (node (node (node (lf 2617319431) (lf 3440975) (lf 2617319431) (lf 2617319431)) (node (lf 7315234859) (lf 9297915697060171284496) (lf 7315234859) (lf 7315234859)) (node (lf 130306960662733) (lf 900815589428756526) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941613) (lf 7674647250169005228040) (lf 1941613) (lf 1941613))) (node (node (lf 113811198713999) (lf 3506559) (lf 113811198713999) (lf 113811198713999)) (node (lf 4362461201) (lf 6715389545532692463640) (lf 4362461201) (lf 4362461201)) (node (lf 1728707) (lf 954868680561950784) (lf 1728707) (lf 1728707)) (node (lf 62129856946281) (lf 738668408241160206) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330573011789929414664) (lf 1135014319085289502) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362575931) (lf 9371873814539030609944) (lf 4362575931) (lf 4362575931)) (node (lf 2056413) (lf 116009617113100) (lf 2056413) (lf 2056413)) (node (lf 8255266875) (lf 1153035865762168882) (lf 8255266875) (lf 8255266875))) (node (node (lf 11611185285) (lf 105561169879104) (lf 11611185285) (lf 11611185285)) (node (lf 125907840344261) (lf 9371729708147047514152) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 1044951123436044330) (lf 6778560549) (lf 6778560549)) (lf 3227913))) (node (node (node (lf 79791760605869320014209030) (lf 3539291) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 130303739125925) (lf 8855301925681393827856) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929432590) (lf 8855301946572114755638) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307900154029) (lf 78069352218636) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 139279) (lf 1080971122617221136) (lf 139279) (lf 139279)) (node (lf 11216124835161132302352) (lf 7822203197156533583896) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 974937) (lf 8855355999663247949896) (lf 974937) (lf 974937)) (node (lf 132507057856721) (lf 9002776801278559600660) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 4093812749) (lf 107213927219244) (lf 4093812749) (lf 4093812749)) (node (lf 69823350956087) (lf 756691602709479454) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241820749) (lf 17181597708) (lf 6241820749) (lf 6241820749)) (node (lf 139105067245805) (lf 140753326932028) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 127005338427527) (lf 112163273244748) (lf 127005338427527) (lf 127005338427527)) (node (lf 13490512007) (lf 900812290893873192) (lf 13490512007) (lf 13490512007)) (node (lf 6912794663) (lf 129749620514876) (lf 6912794663) (lf 6912794663)) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3277107) (lf 1335429) (lf 1335429)) (node (lf 11342766217) (lf 5829855753602429288464) (lf 11342766217) (lf 11342766217)) (node (lf 8560226109437932765320) (lf 1080958476085575724) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807456308923179341512744) (lf 140753059340392) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1006739467) (lf 3309933) (lf 1006739467) (lf 1006739467)) (node (lf 61026049810471) (lf 6420178589958019465240) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750395977) (lf 1135012667535654970) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856700463) (lf 1071947978161569804) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1220629) (lf 918841536568459288) (lf 1220629) (lf 1220629)) (node (lf 34638307680295) (lf 954846689523875864) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023623) (lf 9372081013107238862932) (lf 2023623) (lf 2023623)) (node (lf 139104664461525) (lf 7010528451209908797478) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 204817) (lf 107214598307894) (lf 204817) (lf 204817)) (node (lf 140200686117023) (lf 1134993975837933598) (lf 140200686117023) (lf 140200686117023)) (node (lf 942181) (lf 1098994317488193556) (lf 942181) (lf 942181)) (lf 141304358985919))) (node (node (node (lf 4630618117) (lf 3195205) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 6715326490739862650896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 819750793585803310) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742763) (lf 7674485120582419595272) (lf 7315742763) (lf 7315742763))) (node (node (lf 81604190059559036492267526) (lf 3219847) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 855780147877691534) (lf 756688304174596120) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912858284177) (lf 9371846814931498893376) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203773485231) (lf 134148203708428) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3691241495) (lf 107212987383838) (lf 3691241495) (lf 3691241495)) (node (lf 1581209) (lf 7822320290746845429784) (lf 1581209) (lf 1581209)) (node (lf 14564368537) (lf 1004400582565707784) (lf 14564368537) (lf 14564368537)) (node (lf 13872496543863466164312) (lf 936842186350624810) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1466531) (lf 927847087293972544) (lf 1466531) (lf 1466531)) (node (lf 17181450430) (lf 1080950779504492574) (lf 17181450430) (lf 17181450430)) (node (lf 1597603) (lf 122606687060006) (lf 1597603) (lf 1597603)) (lf 141304291885296))) (node (node (node (lf 10134560903) (lf 3391829) (lf 10134560903) (lf 10134560903)) (node (lf 33538124898317) (lf 783705506442493968) (lf 33538124898317) (lf 33538124898317)) (node (lf 1062963875027697860) (lf 1080959575597514798) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 68727060930637) (lf 1044909887320457224) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113810124955783) (lf 878288798419763216) (lf 113810124955783) (lf 113810124955783)) (node (lf 3020234769) (lf 7527046284777389129752) (lf 3020234769) (lf 3020234769)) (node (lf 64327135043605) (lf 9371900858127027437632) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695761) (lf 765690006005432334) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 972861642219094152) (lf 918841537642201128) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389107771) (lf 9298113859841822457880) (lf 8389107771) (lf 8389107771)) (node (lf 1826971) (lf 116010422517772) (lf 1826971) (lf 1826971)) (node (lf 17114816755) (lf 1044939574134423612) (lf 17114816755) (lf 17114816755))) (node (node (lf 30239724216359) (lf 1144019869408149568) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747289221) (lf 9371765736944066543656) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 140751649718314) (lf 15638241445) (lf 15638241445)) (lf 3162383))) (node (node (node (lf 110510650499207) (lf 3440993) (lf 110510650499207) (lf 110510650499207)) (node (lf 15839109290) (lf 7527172381168909221904) (lf 15839109290) (lf 15839109290)) (node (lf 8781650092566125297862) (lf 900819987475267638) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091597) (lf 747678904554258444) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 44531361882121) (lf 756694357796782104) (lf 44531361882121) (lf 44531361882121)) (node (lf 63225878470707) (lf 9297942723055982067736) (lf 63225878470707) (lf 63225878470707)) (node (lf 679959) (lf 1144024264971386952) (lf 679959) (lf 679959)) (node (lf 1085498367919587536) (lf 140747420958740) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 86441664369572064459407374) (lf 1144008874291871788) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576148527) (lf 7084324430306089467934) (lf 34638576148527) (lf 34638576148527)) (node (lf 761933) (lf 1004396184921784334) (lf 761933) (lf 761933)) (node (lf 139104664527069) (lf 8560226106682844512324) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8486322021408760414342) (lf 116561319559252) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259986953) (lf 954855486422417448) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 134155384815676) (lf 15638257831) (lf 15638257831)) (lf 3227943)))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 1335431) (lf 1335431)) (node (lf 15637749925) (lf 6715299469142098378768) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 7600923344060025405484) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 140753327775852) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476787339) (lf 3457393) (lf 11476787339) (lf 11476787339)) (node (lf 34637770711055) (lf 7379409281792660979736) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750395921) (lf 131948912312378) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826438094895) (lf 882798990016725004) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10268876947) (lf 83569326448664) (lf 10268876947) (lf 10268876947)) (node (lf 11437512784544503480342) (lf 1134990677303050264) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1777753) (lf 138546787582048) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980628) (lf 855775192826740774) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 794641) (lf 109964249595962) (lf 794641) (lf 794641)) (node (lf 140200551768223) (lf 7600923336363444011038) (lf 140200551768223) (lf 140200551768223)) (node (lf 1892581) (lf 1004400584444756004) (lf 1892581) (lf 1892581)) (lf 140204578889919))) (node (node (node (lf 10000343173) (lf 3424585) (lf 10000343173) (lf 10000343173)) (node (lf 1053937981860438178) (lf 8855148803294062952464) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 59928551661581) (lf 864786790262194222) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 738665109706276872) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365067) (lf 3441021) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071961176664227982) (lf 7600815246673852039192) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 132505178579089) (lf 918839885153534016) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773255855) (lf 1062963868517138444) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10268893319) (lf 878307491057238046) (lf 10268893319) (lf 10268893319)) (node (lf 34638710399027) (lf 7822338305145354944536) (lf 34638710399027) (lf 34638710399027)) (node (lf 1007709) (lf 1004417075240370184) (lf 1007709) (lf 1007709)) (node (lf 1693419988264484952) (lf 1098971775351881770) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10773348923201055662114) (lf 105559559241763) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1630403) (lf 9372080983420424912926) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 140752454991910) (lf 7852597349) (lf 7852597349)) (lf 141304291786944))) (node (node (node (lf 13356032135) (lf 3359063) (lf 13356032135) (lf 13356032135)) (node (lf 3020201997) (lf 864770297587777552) (lf 3020201997) (lf 3020201997)) (node (lf 1695823) (lf 864791188308705334) (lf 1695823) (lf 1695823)) (node (lf 110016382146554406048989228) (lf 1153029265873731592) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7600842271574581174406) (lf 864780748316999696) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 4362412049) (lf 8855211858086892765208) (lf 4362412049) (lf 4362412049)) (node (lf 134704470204565) (lf 1144019866924875840) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312605488510992464) (lf 1071934784022216718) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3959676955) (lf 107213658783784) (lf 3959676955) (lf 3959676955)) (node (lf 11658900736126696767532) (lf 1134990677303361560) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 2056395) (lf 122608297689100) (lf 2056395) (lf 2056395)) (node (lf 68727329366077) (lf 1044942872669356092) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88859811120685952419553314) (lf 109964249792584) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412670170696942895236) (lf 7379562412976084877352) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 116011227922492) (lf 16443547845) (lf 16443547845)) (lf 3391773))) (node (node (node (lf 110510650499205) (lf 3162467) (lf 110510650499205) (lf 110510650499205)) (node (lf 3154468903) (lf 7600977371862391160848) (lf 3154468903) (lf 3154468903)) (node (lf 8781650092016033906830) (lf 1080963973644025910) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127590573) (lf 1062930883167813644) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5435957257) (lf 783715955561054232) (lf 5435957257) (lf 5435957257)) (node (lf 16308953267) (lf 7527091320773662916632) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038938879508502) (lf 1080976068271931468) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7852679219) (lf 7674593222366639472676) (lf 7852679219) (lf 7852679219))) (node (node (lf 999903581552459926) (lf 918841538044854318) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216705583) (lf 7084333437505344225310) (lf 69823216705583) (lf 69823216705583)) (node (lf 16980353229) (lf 1044957718626762766) (lf 16980353229) (lf 16980353229)) (node (lf 1153060609606910172) (lf 8781695128555888640080) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 22542605918217) (lf 131952334995552) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 1134999473396383784) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 17181696060) (lf 15503777959) (lf 15503777959)) (lf 3195179))))) (node (node (node (node (node (lf 90119) (lf 3178801) (lf 90119) (lf 90119)) (node (lf 2751766537) (lf 139648916504672) (lf 2751766537) (lf 2751766537)) (node (lf 128107132035269) (lf 783720897055146028) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500754985) (lf 1071979319612260414) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 110512261243017) (lf 3228009) (lf 110512261243017) (lf 110512261243017)) (node (lf 3154436111) (lf 1080943082923098128) (lf 3154436111) (lf 3154436111)) (node (lf 44535523155985) (lf 900825483422728250) (lf 44535523155985) (lf 44535523155985)) (node (lf 8855504637150434525356) (lf 1044925280483049484) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 114358941237384) (lf 83567380480024) (lf 114358941237384) (lf 114358941237384)) (node (lf 2007219) (lf 819738703118647320) (lf 2007219) (lf 2007219)) (node (lf 1777815) (lf 113257751511118) (lf 1777815) (lf 1777815)) (node (lf 68727597867109) (lf 1153014974101405732) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 253969) (lf 107214061633582) (lf 253969) (lf 253969)) (node (lf 69823216607263) (lf 819741997492781086) (lf 69823216607263) (lf 69823216607263)) (node (lf 778271) (lf 950352989795991572) (lf 778271) (lf 778271)) (node (lf 14093884496544902529118) (lf 1153051262549065832) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597587) (lf 3506491) (lf 1597587) (lf 1597587)) (node (lf 32438747504683) (lf 7600743184681767469072) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893214411) (lf 9298023798844391161900) (lf 13893214411) (lf 13893214411)) (node (lf 1080992019110461640) (lf 747672307484426248) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5167521805) (lf 3375481) (lf 5167521805) (lf 5167521805)) (node (lf 105015105904783) (lf 8855148807692109463576) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192721) (lf 7527172407557188288576) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735783) (lf 140748897206284) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14295441557) (lf 1080971123154092056) (lf 14295441557) (lf 14295441557)) (node (lf 1581239) (lf 7822284261949826400280) (lf 1581239) (lf 1581239)) (node (lf 6510288969) (lf 116007603634184) (lf 6510288969) (lf 6510288969)) (node (lf 17114783987) (lf 8781505954281794551846) (lf 17114783987) (lf 17114783987))) (node (node (lf 303139) (lf 13087211578) (lf 303139) (lf 303139)) (node (lf 9371810785588483047582) (lf 9298023791147809767454) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1925351) (lf 1062972118612672548) (lf 1925351) (lf 1925351)) (lf 9445881521099197104318))) (node (node (node (lf 13221798021) (lf 3391821) (lf 13221798021) (lf 13221798021)) (node (lf 3020251173) (lf 756683908678221840) (lf 3020251173) (lf 3020251173)) (node (lf 130305886871749) (lf 8855301942174068244526) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 8560036922513145774088) (lf 16846250155) (lf 16846250155))) (node (node (lf 113809185431687) (lf 3408255) (lf 113809185431687) (lf 113809185431687)) (node (lf 4362461225) (lf 9297915701458217795608) (lf 4362461225) (lf 4362461225)) (node (lf 1728595) (lf 8855365002464456196160) (lf 1728595) (lf 1728595)) (node (lf 9372026984762097385646) (lf 140753326931980) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12282159239) (lf 1080971123556745246) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 927825092565123096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827037) (lf 122605478772748) (lf 1827037) (lf 1827037)) (node (lf 8523833451) (lf 1153049059365027882) (lf 8523833451) (lf 8523833451))) (node (node (lf 125905692598437) (lf 1080971125838446656) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 7084333443002902364200) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 1004407181917274154) (lf 7315693605) (lf 7315693605)) (lf 3350935))) (node (node (node (lf 40134926082057) (lf 3391835) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538124849165) (lf 7600923328666862616592) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929465414) (lf 7527136373262611120182) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873069) (lf 1153035862943596552) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1140973581) (lf 89619862126608) (lf 1140973581) (lf 1140973581)) (node (lf 11216124835161132335144) (lf 783709901938868248) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 9003002017000365523092) (lf 1144019866925072448) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074449) (lf 747678906030800916) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 172045) (lf 864785697394393132) (lf 172045) (lf 172045)) (node (lf 69823350956091) (lf 1134990677303558168) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321741) (lf 130856044576780) (lf 6510321741) (lf 6510321741)) (node (lf 14020088509751603462204) (lf 1071984262045827132) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 127005338443943) (lf 954875284275494988) (lf 127005338443943) (lf 127005338443943)) (node (lf 4899528711) (lf 864783495485456424) (lf 4899528711) (lf 4899528711)) (node (lf 7047274567) (lf 122608700391484) (lf 7047274567) (lf 7047274567)) (lf 3178789)))) (node (node (node (node (lf 1106053) (lf 3326257) (lf 1106053) (lf 1106053)) (node (lf 11342766245) (lf 1144046259834699888) (lf 11342766245) (lf 11342766245)) (node (lf 128107668906121) (lf 819749696624312364) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642281) (lf 1062965523690389572) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7379454317793297612932) (lf 3178861) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7449468943) (lf 9298239956233342550032) (lf 7449468943) (lf 7449468943)) (node (lf 62128917192783) (lf 105559559241786) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 855775192826560524) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 864774695835664408) (lf 1204243) (lf 1204243)) (node (lf 16443023509) (lf 900803493190123544) (lf 16443023509) (lf 16443023509)) (node (lf 1827015) (lf 116556286394452) (lf 1827015) (lf 1827015)) (node (lf 139104664576213) (lf 140748494700580) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 4362330137) (lf 918841538581725238) (lf 4362330137) (lf 4362330137)) (node (lf 140200686117047) (lf 9371765731446508404766) (lf 140200686117047) (lf 140200686117047)) (node (lf 12986944728738600517712) (lf 1044957719029415956) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 115457101795695841518534718))) (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 58827831894059) (lf 684626316250775568) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893197963) (lf 1080958476085887020) (lf 13893197963) (lf 13893197963)) (node (lf 1080992019110232232) (lf 1062924286097981448) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 43433863553039) (lf 3473785) (lf 43433863553039) (lf 43433863553039)) (node (lf 131404458746023) (lf 6346436649659320827928) (lf 131404458746023) (lf 131404458746023)) (node (lf 132505178595533) (lf 8855337980866691924032) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735727) (lf 127550328635404) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1677910023) (lf 1135014318682636312) (lf 1677910023) (lf 1677910023)) (node (lf 12953510041) (lf 9298023787849274884120) (lf 12953510041) (lf 12953510041)) (node (lf 5973286937) (lf 1004392885984198664) (lf 5973286937) (lf 5973286937)) (node (lf 16577781943) (lf 8781713119864653971494) (lf 16577781943) (lf 16577781943))) (node (node (lf 1351843) (lf 900827140743299136) (lf 1351843) (lf 1351843)) (node (lf 532543) (lf 9371864810638310735902) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 950352991003951142) (lf 1990891) (lf 1990891)) (lf 141304359002305))) (node (node (node (lf 2617368583) (lf 3457359) (lf 2617368583) (lf 2617368583)) (node (lf 33538124898341) (lf 7084324422609508073488) (lf 33538124898341) (lf 33538124898341)) (node (lf 130306960629957) (lf 918829987938271278) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722712141) (lf 855758700152324104) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 96217938911371) (lf 3539327) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583834159) (lf 774702702684110872) (lf 7583834159) (lf 7583834159)) (node (lf 1990867) (lf 8855392024062220468288) (lf 1990867) (lf 1990867)) (node (lf 7584211053) (lf 747675607495917582) (lf 7584211053) (lf 7584211053))) (node (node (lf 10268893321) (lf 1144021518340046878) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311931) (lf 954846690329395224) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810587) (lf 122606686879756) (lf 1810587) (lf 1810587)) (node (lf 17114833147) (lf 8781713126461723738162) (lf 17114833147) (lf 17114833147))) (node (node (lf 15369347237) (lf 107215269593152) (lf 15369347237) (lf 15369347237)) (node (lf 112713432342661) (lf 819747495050919976) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 1062965521945559082) (lf 15906709733) (lf 15906709733)) (lf 3293449))) (node (node (node (lf 79791760605869320014209028) (lf 3318163) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11611226276) (lf 864770301345923088) (lf 11611226276) (lf 11611226276)) (node (lf 100949364644899552838074382) (lf 864791192066850870) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091621) (lf 1071934784021839884) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5435957263) (lf 107212048367632) (lf 5435957263) (lf 5435957263)) (node (lf 11216124835160998084624) (lf 783709904489005080) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 729111) (lf 8855365006862502707272) (lf 729111) (lf 729111)) (node (lf 141303419347153) (lf 1044916484390223892) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10478164998019837231116) (lf 94568939716652) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 35738356146207) (lf 7084306415907579953182) (lf 35738356146207) (lf 35738356146207)) (node (lf 8389369941) (lf 1004392886386851854) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719085) (lf 140753461166140) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6715398561535624495238) (lf 1144026468625399884) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15503843527) (lf 918826689403387944) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 129756532932668) (lf 16040927463) (lf 16040927463)) (lf 3326245)))) (node (node (node (node (lf 1597573) (lf 3326259) (lf 1597573) (lf 1597573)) (node (lf 15637749927) (lf 6198790635077291409424) (lf 15637749927) (lf 15637749927)) (node (lf 8560262138234951729288) (lf 1144008871808286764) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487591464) (lf 140753059438696) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 2885787659) (lf 3162479) (lf 2885787659) (lf 2885787659)) (node (lf 34637770743823) (lf 6715326495137909162008) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843418185) (lf 1144019866924613690) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438324303) (lf 140748628738060) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5704425491) (lf 927848735823216664) (lf 5704425491) (lf 5704425491)) (node (lf 11437260579116744491030) (lf 83569326637080) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1630359) (lf 131949449314400) (lf 1630359) (lf 1630359)) (node (lf 16980549861) (lf 1153014974235623462) (lf 16980549861) (lf 16980549861))) (node (node (lf 532505) (lf 107214598504502) (lf 532505) (lf 532505)) (node (lf 105015642808479) (lf 1144001175226892318) (lf 105015642808479) (lf 105015642808479)) (node (lf 876647) (lf 1099000914557960212) (lf 876647) (lf 876647)) (lf 141304358953199))) (node (node (node (lf 2483200005) (lf 3227973) (lf 2483200005) (lf 2483200005)) (node (lf 96218878664843) (lf 711647909854298128) (lf 96218878664843) (lf 96218878664843)) (node (lf 59928820162635) (lf 7084369475098456277038) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449960491) (lf 7674512142180183867400) (lf 7449960491) (lf 7449960491))) (node (node (lf 81605370723237347941498886) (lf 3375485) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1071961176664260774) (lf 7084306412609045069848) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 132505178595473) (lf 7600977398250670227520) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203773452495) (lf 17180360716) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3691175943) (lf 864777994168983582) (lf 3691175943) (lf 3691175943)) (node (lf 1384601) (lf 900803494800850968) (lf 1384601) (lf 1384601)) (node (lf 14564270233) (lf 74772361216008) (lf 14564270233) (lf 14564270233)) (node (lf 1693419988264583272) (lf 1044928579018129450) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1351717) (lf 927848738507571264) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 86869472444446) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 1004407181648838694) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 1157564759124345024))) (node (node (node (lf 11208302727) (lf 3424597) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723179) (lf 9371729694952907980816) (lf 59927477723179) (lf 59927477723179)) (node (lf 1062970472298815690) (lf 95665565466670) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 68727060930605) (lf 140746615652360) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113811198828687) (lf 878297594512916496) (lf 113811198828687) (lf 113811198828687)) (node (lf 7583670313) (lf 7600833261072361553944) (lf 7583670313) (lf 7583670313)) (node (lf 102762974726248130400632900) (lf 1080969471202164800) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194665) (lf 855761998687207438) (lf 7584194665) (lf 7584194665))) (node (node (lf 1269787) (lf 92365419511843) (lf 1269787) (lf 1269787)) (node (lf 4362575917) (lf 9371900836136794882072) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 14160461836) (lf 1728715) (lf 1728715)) (node (lf 17114816747) (lf 1071961172301299772) (lf 17114816747) (lf 17114816747))) (node (node (lf 30239321546759) (lf 1144021520621748288) (lf 30239321546759) (lf 30239321546759)) (node (lf 8412670172896167502018) (lf 864783491727310888) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 140752455024682) (lf 16443613413) (lf 16443613413)) (lf 3293455))) (node (node (node (lf 110511187370119) (lf 3473761) (lf 110511187370119) (lf 110511187370119)) (node (lf 129753983303844) (lf 7600959357463881646096) (lf 129753983303844) (lf 129753983303844)) (node (lf 8191291231262545068174) (lf 918834385984782390) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091565) (lf 765693303332175884) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 139277) (lf 878294296514854936) (lf 139277) (lf 139277)) (node (lf 11289668611578869858322) (lf 9371729699350954491928) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 974919) (lf 9372081006510169096264) (lf 974919) (lf 974919)) (node (lf 1153054011731837136) (lf 1153049057888632852) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 105014032031887) (lf 107214061125678) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576148511) (lf 774706003769131038) (lf 34638576148511) (lf 34638576148511)) (node (lf 1024093) (lf 78070896099342) (lf 1024093) (lf 1024093)) (node (lf 9445872513900345131228) (lf 1153035866970128452) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8486322024707295297670) (lf 1080980471888609364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 8855392010868080934952) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 17180549180) (lf 16040911047) (lf 16040911047)) (lf 3309863)))) (node (node (node (node (lf 1597575) (lf 3506487) (lf 1597575) (lf 1597575)) (node (lf 128104447385737) (lf 684626312090026000) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302231115) (lf 7822284272944942678060) (lf 5302231115) (lf 5302231115)) (node (lf 128108608430249) (lf 140753327874156) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11476885643) (lf 3482023) (lf 11476885643) (lf 11476885643)) (node (lf 61026049777679) (lf 7526983234382605828120) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843418129) (lf 8053850170) (lf 62127843418129) (lf 62127843418129)) (node (lf 110620845065368920025317422) (lf 1044928579017981964) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108257235091) (lf 89620398997528) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388647) (lf 1143997876692008984) (lf 12282388647) (lf 12282388647)) (node (lf 6510288981) (lf 139646433427552) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 936839987327369254) (lf 2023543) (lf 2023543))) (node (node (lf 794689) (lf 116561319460922) (lf 794689) (lf 794689)) (node (lf 864796144030826654) (lf 7822284265248361283614) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925349) (lf 116009483075620) (lf 1925349) (lf 1925349)) (lf 140204578824383))) (node (node (node (lf 11074084997) (lf 3457353) (lf 11074084997) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 711647914015047696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344237589254090412032012) (lf 95663954542638) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 7674584199774221926408) (lf 16846266603) (lf 16846266603))) (node (node (lf 96216999387275) (lf 3506557) (lf 96216999387275) (lf 96216999387275)) (node (lf 3154485289) (lf 7822176175558769311768) (lf 3154485289) (lf 3154485289)) (node (lf 132505178546321) (lf 9298077853035035983936) (lf 132505178546321) (lf 132505178546321)) (node (lf 9372026984762366017742) (lf 140751447654412) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12282175639) (lf 900827138461597726) (lf 12282175639) (lf 12282175639)) (node (lf 34638710399019) (lf 918817893310365720) (lf 34638710399019) (lf 34638710399019)) (node (lf 680011) (lf 1044957718224109576) (lf 680011) (lf 680011)) (node (lf 1693419988130267224) (lf 140748897353770) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 88255274378863047984037892) (lf 105564055797824) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 7084324435803647606824) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 93464058888234) (lf 7047258181) (lf 7047258181)) (lf 141304157569216))) (node (node (node (lf 7305658333200028598407) (lf 3408215) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315234853) (lf 79171280125968) (lf 7315234853) (lf 7315234853)) (node (lf 61028331806795) (lf 100062001053750) (lf 61028331806795) (lf 61028331806795)) (node (lf 110016824881924623630434348) (lf 8560226073697495678984) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 7600842271574514024582) (lf 864770297789153296) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7583834153) (lf 774702706844860440) (lf 7583834153) (lf 7583834153)) (node (lf 9003002018649834406084) (lf 1080969471739166784) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107241) (lf 140747018305550) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671579283) (lf 1080971124227833896) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 1143997876692320280) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 116011630624780) (lf 1663131) (lf 1663131)) (node (lf 14020088513050675347548) (lf 1062957271447273532) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88859811084653856798556166) (lf 1080973874818842696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172895966150788) (lf 7527136365566029725736) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 104459980488764) (lf 16443547813) (lf 16443547813)) (lf 3522845))) (node (node (node (lf 110511187370117) (lf 3228003) (lf 110511187370117) (lf 110511187370117)) (node (lf 4228243499) (lf 918813495263854608) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 100063611977782) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 140747420631052) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 663569) (lf 878297595049787416) (lf 663569) (lf 663569)) (node (lf 16308920467) (lf 7600878297068635340824) (lf 16308920467) (lf 16308920467)) (node (lf 1777875) (lf 112158239883340) (lf 1777875) (lf 1777875)) (node (lf 9224480056519836713138) (lf 8560036937906308562980) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 999903581552459918) (lf 954870335063883822) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216705567) (lf 7822203200455068467230) (lf 69823216705567) (lf 69823216705567)) (node (lf 138553297895628) (lf 1071979316391034894) (lf 138553297895628) (lf 138553297895628)) (node (lf 1139548161054703836) (lf 1153049061915164752) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 57727112241189) (lf 131954482479200) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 1144006672785342504) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266164902) (lf 1004410481794383934) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244331))))))
set_option maxRecDepth 524288 in
private def p30149 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21ec3f242f991761f7214ac87910f622c20eec7430ec506fe0b0817c837315e41e584e0807717f42fd851a806f1914360400b8e5a1e92004c1b10bfa3fe2002c7811c7e400c17c827b1f8e39343c08e3f034e06fc0048e45000a397c10490050fce22cc3fd8811006e0bec0059001062900de3c08e3f000a397c10490050fce22cc3fd8599052900163c08e3f034e06e400285b90ba6070401d8e5a800b06e417c80371c6e07747e38e4d0f0238fc0d385cd05f600140e085cb06b917367e38e4d0dfa0d761868e6483bb06e43c08e3f034e205444c8801052a164c0ee4295801239140df82f904f61e0471f81a704660c5201bc1b90012391410b85f50f0238fc0d380371cc218a43758e66837b08e42db41b99cce394c17c81b91cb20eb43f588a510560d7414a87e711661fec0048e45042e17d40df827b1f8e39343c08e3f0c521bac73081bd062b392c1518fde852b173c2e88ff11cc108c643d87da837f06e472c83af037d00263c08e3f03f63f1c72681b91cb20c5417c827b034e40143f388b30fe220440ed800905ed06fe17c81b91cb209ec7e38e4d0f0238fc0d382311c6a06fc72282b10546398c725863704661ff445a880905ca0bac0fc82090d9617320dfc31503f60b9440588a5052a06fa2e6ce5f1f1e0e262fa8ffc84631e0471f82311016201c45288b30fd620b480281f903f608247228e5f0bea06c405682f90372396413d8d3d021605cc1c4831303ea016c0c08a3684630be413d87811c7e0b9417581f903f608243658e451cbe17d431485b90b9e174c7c78e5b054a00ec1188e4a8b2b173c34342f9837239647e38e4d067a394a14ac595034e204c17c41bd834e0d141298fcc83731e0471f81bd1c96091c0dc41bd837a1e0471f82a103f639120dcc1bd0f0238fc0d381b9114a1ffc0fd8e45055e0ab480c41b983721fac3c08e3f034e077680381c08373204c7e38e4d0f0238fc0d38595037238dc0888ff505f506e63c08e3f0b9639942e68e5b037a06e42c9827b034e01147d984331c56025c11a880310de1f4c05581bd0f0238fc0fd80e71fba39120dec7811c7e069c0de8e4505420abc1568e4b1cc638d412390110ffe22943f59004837f069c3f587f5037e00040ed41bda03e077472587811c7e40140de87e71c6a22cc15982951cc5407e0ee8e4b0f02091c71f41dd9f8e39343c08e3f0552398c2f581dd0fe222cc3f39003200b1e0471f81a7200a06ea80ec2e51fab3f543f4501b813e158a804c1b52011116e2fc864508b607da14ac637052940667318e35202318dc14d8099046906f60278293034e40640ef85910b2e06f48088ff2a033069c3f887f3116622d43f387fd037a164c7f95017833a2b0280ac199148d3fce04c829304690a5614a85eb1fe5404e5ba818b1841404654187e6a01f0fac20c41ff83fe3912806c3ed00510f261db84d5079108c60d38247013208c43ff88a50fd60702805c2171fb5006e0da85a70b5e07dc00d83009f1b18dc7c65009803200840fb85a90601401e3c08e3f200b00cc7154fc7860a3f1a801c25d1c5540060d3824704613ffe299851a9ffb173c3144ffb8dbe18aa7fcc05d03e9221e45288869fef18f43424ff58682394a7f9c1ab0fe21fec0ef800704691f4645a87d09fe31d747324fef8afa1dea7f6c8c5114d3fae1c786c09fd3039c1724fe78fe222cc7f2c80705c93f8e2ed868483bb06a413d81dd03be0c540278e59054e38d27f0cfc905d93f7e0768e34889f113c22385629f8f38dc7e38e528f03394c1848fc71c6d1de63bc854d0f013f761568e349fb717d431443df87760f7a451c89911453f667ea88908d1b18d40d58097087a1a327ebc05903e53f5645a88089fa707bc0f880190b4e090a346c68d04693f4645987f09f9f17bc31447c18f821fd2442c8050f8f166c3e388849f9b18d4119463f8c7e19042b14fcb85ce3f263f888b3100d3f1e0b68e2a99f322d43fe47c38f862052677c3bb008e17841ed4ced8f361ef2674c3bb008e17841ee4a8391661fea540c57908a1116e00c823e88ab116c2a5845494fb225453dc86f0fa520de452883694ef06bc02385e103a129d6449888f914a1faa01bc5c7006e070243fc649014209023f0c7c110fe166a346c65d0ff622cc44746898d12167c346449f8356013c14981de81bb23143f040db81b6006406e4493892629f453a849709022a0a249c49314ea29ec2428a768927124c676848719dd124e24f849319d129f62528499091a33e253aca7d1502122c53a4fc5809a17a40ef4fc3813a190c1214fc18bf218f43644fbf915e20fe44f883e8c631bc4317c6310b3a18ba720c20303f639027d2c5891f493ef61528d5d8c8a1b0a6adcd5b1aba146a7ddc647047d3ee62c583a71b453ede7ce81831f6b0584014441b87d60fb40fb44158836140c20a4fb3877613742ee83de9f6321cc30cc8bb10a9185e30c85910c2d3ebe0b080a29f5b22ec4394fab883e10fa7d4c42f08f91e762c5851b0f3a158a7d3c58907d2109c25684769f4b0fa423d4fa3884e1142363c64504851b1636385a70d893e8604f82409f3f178c31b869e9f3b05040af81829f370ac40fb4f998ba2189a7cbc6690cf616da7cac34d06ae304a7c9c66b0cfa16da7c8c5310e713e3e73186cf1cc13e360d58299067e08ca7c5c1a7037d) (ReplayFast.packedGroup 6 0x55428b841889c72abc3bb8c27184a30a442c8c1f0b1615dc4b38969033a062c5278b751c6e30441aa84e30b0214a409d8c110e8a1d8c45c88bb10e6163c23f88a90b16259c4b4906f0e4630341cd873f02fa06040df86010c26057c0618c19205200a483880450829138e604813b0996259c5578701024e0cac271815520e23964606854f00e2306460d81d502f607bc24a81011e3d41be294906ea0f31c8c39c48598e1213242948577033a062c5278b7518220d543a28763117222fc45d887b1152216426d811520e23064309873e985321e46148c20a0df41243b14bbf91521cd242ac7210e86148c3848739115222ec42a88b9177d30a63bb87b9184e30a4608818b16ea0d544b38969033a293c8378e371eb20cac1d04fed891241aa424cfed10911d4e3a987510b6d41562a785610efd20f6456883c8fbf20c43ef47778eee41548285073897e4182838c13b01060552829c18920a5227e3a7839d113d41565578777033e06240cd8b7714a225ac4b68e37058e302a3fac7ad0e9e1fd281bc7210e920d9c809c73d114e230e462858511861e22409c8a5102520963a4858506f21c943c445cb8b96209271bc13b0b1a03240bd815f02c2308e814810295a304ec2c680c9021605ec038807902be3ed23bbc77710f32b4461048398dba119c3268e368eef1ddc80947c58b161ab43d187a70a2a1cb41cf80cd1f991dde610907118521d3c612856b0eee1eb482a8aaf1846183c29485810276163441c855f0f8a306472d8c1d091e163c4388879118a21ec42488b11f5a1cf4606871f09ee0e6c3d581810d1e02b42364e5b8b1a0fa425a8e5a8f8b183c29485810b1a3f7c43c887b11623eb4606839b030203243e24fad8e461cf241ccc230b1a2abc0be839d0f8b0b2c6044777984a14a42b5858120e230a43a78aaf0016303439187770c1e1cf445588ad10ea163c0ce87c5091e293c0658c1c8eef41c46148c2320aa1d3c09d8fad0eee14dc0418155061a1dea3bbc74f20ee30747d68c2500162abc2948581027616344b389691832184c83983e30eee12f460d841f10722314424846908ce02b4347818102f61e8c1ce815f02c2141428a872b03e240a40aa805f206d20e641c83ff0786307c7fcc5351ff11dde3a79077183a41e43bb400b8b1a0e6c00547778e9e41dc60e8c1907c6309455786130eee1a3c2338849118a20e42018061021941e620e841f183619d422b4777984a2abc60c86130e9e16344b387a30f4e1cb4395839d181a30240f881d51e5a18b433787170eed41de2c686ad01961e8c28a8fcc9f5b04ec2c68c2512ce25a4557854f0afa15ec0bd8c1b183e02b406180cb017a307483b8c190a6e020c0aa81231f5941de20f84830a52160430983c307c60ffc2349075a0b620e2839c47f092a122460d8c1d0cea109c22b44d989921362838cc21184a304455787210e92161483888c511861e248379054a0e314a42b587210b0a229c438873d0b1e067423f9071149d41be09d906ea0e3184c8308c18a0df16341af837d03020324604506d87863de2835c3e3080541a61e183fe8f8b126c250848f183630647d38c1c801b003443787c49ff31c647fc50678106419625f810aa0c70fa473350618106043282fc51702a9417643d8858a0b7231442448018366200282cc3832099227e2c5889ea0af13bc276831c9c97132c72541b9899606e2828c19f20a1227e3d686af0f4d227644f889ca0ab067452744df87a2137a829c19f16ed41460cb8ada9ff3132c2bd8ff8a09f15f43be504d83aa0c72568c19915a1412e2658ff8a0931ce481ad0351171411e29885770992046438484db208b40ac39c50318992046481850438252048401450418c1a100a81fc57b0efd40f62138562a0771abc3df5039850a3b3a81bc123005140b62b7902ca06b22ec454502d8e861c8426485230e1240b27e3cfc70e6940ce26490318e12136a817c5351cb120862a78547104140b626d885510b222ec43d88a9118e22fc39a87870d9a1d7a815c619115140a603c80710051409e39085faa04b0c6c811c3471036408645d8824a03f13241e184d68fcb1d0c3f24819918a206235ac6b5200d40663fd88a690bb231442e84fca00f1c9c39585b6a00b232c427c89f109d400e33a9001897a115a7fdc7190af61dea5e0c523177f15dc26487090ec605a426d4aaf977e2f040cc8335155d2efe5df819f17813fe609384e29feb14b47f8c60d0e793f7e29384a10b1d3f760658fa69f9b12dc23d4fc789ee100a7d9c0cd1f4d3eb608e80289f1f15843bd481d915a20723ecc8ad0fb1399e35684749ccb162c1ca87a50ac205f2731c7570eaa16da730c4cf0eaa1bfa72dc0cb08ed3966265857909c5393626584e29c970f2c26f4e458b9e1a1271bc41d08b138d626584de9c5721ec43c45958c7a1b7c2ca40938b160e7435787a88123024400780929a7b17bc2e78ffa91331ad435c85b690af1d141a78762905b1a8435385b6905716341c68821828a05f240ac161017a05ea408c8311041200e2e588549003190c11f47fd90e21fee46288c28feb15f433a877c8fe30d640ee47eb8b0a1c941b687888fcb161439283850f111f7645d88b88fb721543e9c8bb107517f645688568bf716143a181dd0f12173645c85cb9176231a2ccc5ef0f450d767d688b8862b)) (q (ReplayFast.packedGroup 6 0x17c62f985f10a35445e2b284da8a572d4c2958d0ea1db174487650dfa1be0532461c8c30b1d06365c98b17031a297a88ac58d0b160ea2711c5652089387e70f875d1c45444e1e184d8983b1d0c60e8788a22338ac2c7510f8e72443614a858ea2171c843918b0a919f1c843918c829023204446751098a0e05f2883cf91220b406441251038ff6209267cccf9101144061f484b3083143fe38b8778a1fb1abc3d44fa38cea3e8a87dc74306fe30642e687889f9b1ab47e650f98d5e1e9a461c8c310e143de2be867508a143d63848738a1e7004404550f18d261e32877c09d005143b62e78778a1d7035c23e4fe38c863f8a874c74906fa1e22873c87d1f21439635890e3895e11e2870c3bf0ac5437e03084149f8b416c7e250dd8d5a11d284cc37d2131436e39087388c47187c31185b6a1b318f42db50d785621b0a86ac6b70d6616da869c5d907b543464b484d6a19f1cd442fc85f1161433605386551d8d230641488c0a197088437950c987d211d26aec2ab1ab930463378c10a18f107c43150c58a0a14640aa50c38cea12f437d50c18abe115a85fc3e3116541662b2851f092a0f0c82c50bd87ba176422b50bb819e034c01442f780b20bda85cc6131f5942de065810aa16b42843bf4fa3895e3e8a7e3c0650c263f1a859c7251fbd41ee41e887d20f542c62f083de90ef213c43b4879890622ca271c879066e138a857c6010e6942b620983c109b142ae31e8686a1530e6c0be5045a08a136a853c58502621c9442f88cd0f0d429623390050f0d428e28c817ca143157422c509f8082022a84ec72d07361eaa84dc743212b1c8484a50998d261e2a84bc7430f0d42563488786a12710a42db50919f2e10a422842fd8e520bf437f508f8a861e1a846c3d30825422e46387dd183142263a190878e421e1a421c4c9083210541f083c11086186426b47db8fb6135a842c74921071c843c4508187d211da83fc42b08a541f61f18468a0f71c243068fc6a0ef02140864fb19f62135a838c17f0a3215843d5506fa00a119a831c46d200a1e2a82cc4d90c3240c6439858e949f15b41e18a4f09b140ae1f19040a02305040144ff38e423f7e3a187889faf157c23e4fd58bba0f6a7e9d02b09ad3f3621384749f8b0f8c2364fb98d2a11b27dbcf8b1faa0bba7cdc41f08d139060a0811290d317e40fb400d801a21a260cc5770e8a0d543b148c58c8a090245dc74f0f4522d660c87a29167107c23348ad9c6a01141ed48ab884e11da452c69307061e3244dc03d0082138241cc5831071225e2b4906e8f8b41dc3e248918b1a3eda42cc53710b1223639290588d1b0964346488b8b1a3ee2441c4b320c521ee2c48fcc8fe315dc3f8483183663f4a22dc1a91fe50f1e0d9845a876f080472042fb840a3f120edc1a903b50bde0d88f9a835b06b417d4235835a0bda0efc1a903bd06ae0d58234846706ac11941c1876e0f1a0d3c1a7038111a62c1846889b7132426d44d78992135a2c7c5810b1d1e262c2878882eb161c0ba478b8b0a1e2a3c3c5850f0d1e3e2c2878e88df160c237446d8b0611b2233c58308cd11ae2c1846a8377069c0dd4829906220a2432c87b10c9217e43d885e908321ec42047cd914a1f3241ac8b510691fa645a87e8910322d444844fd915a13f243ec8ad115518ee45d863a90c322ec43048479176211a431c8c510c5208e4628822905f20bc44d486f905e222a212c86f0849214e43788528faf21bc3eb47cf90de1f3a435c8b310d521b645988968fab22cc3ea463b911a18ea2cdc8810b3521ae43e859a90d3220c2cd454590da1512433c8690a892196435854490c721942a2486190ce151227ec86109f9217e43184fc9087217c27e4425908610920f0c5e9035207827e1c5811fbd392e29985791c953ef609d817c8f1b16143c64f918e463e4226fc57b09bd16662c585989f7714dc83841bf8b1a06fa7d4c1ab20213e860d88fd69f3b06cc7e1441b8362106a733c5f91f7939860d98fba9c7f16247d446c783661b1a1ebc3bb07ad0f761dd83dc8dff133c37f4e3783663e82089c4d1022507460d781d083eb06c40fa41f7836207da11dc1b3047507ce0d881f283e306c40f841ef836207ba273c4cb09cd138626584e089cb132c2724431877e10c21ecc3bb07b10f6e1dd83da88ef162423b42438366090a11ec1b3047909060d98240847f06cc11f44798b1211e223ac58908e911ee2c4847a88fb162423e47ab8b161eaa3d1c58b0f451e9e2c587a698531e0471f4301836a0c020c0c58d030105ee2c6817a82fb16340be47a58b161e923d4c58b0f51309e3938e6090ff06cc43f4c258b1a3e72610c13902a9060e2c68182983f0fac28d417f8b1a05fa60ed0190e7120861cd8820983701840a6471582620c7226fc4cb0e2a137a2ccc72b0b31306638a870f105930463319006902b163440a4c0da0ba22fa3e9c3e31f5610043e98846981317543154b7583aa3c92527c7db07fd25a6815873a89c7138c43c48b9817a030c014451d8a6215dc81844e3985230943bb8c27155e138c281851d0a6a14dc6108c1f1832184c45c87bf0c5e30441aa8f689173309c38484c9182216042c5857702b60d543a28763117222dc45d88c510e621942c7854508fe122420e8e671839259e20a84130ba217cc31444e389c6308242cc4bf0106) (ReplayFast.packedGroup 6 0x149c655520ba41649540c5818524af0cdc59452558b1a2e840cc83371535494e0c4924b833e066c51d4b6d96da487c9254b738b1a06245b94b6da4a22db4194924ca4a30ec46f0524d8b1a4934927c37306da0d9c5c3524d8b1616349268c6306ca2e3a926c58b0b1a0d841b58b96a497162c2c683a297d7007c2db4b73833e2dc25b6c58b0b1a2db42c5858d16e62dbc1bf8bea96e7162c2c6836506ce2dca924c38506f22e42625c58b0b1a30f45be837f18950c661518318a4530134914524786ee325a922c27b051e0a246bd83191b6d490e1bd837d175149060ce8ba0a47f162c2c6837106de0d8c5cb523d8b12163491dc05301bd48e631b81aaa46f1b442f18614a46b162c3da429f809e0a7c91452338b1616341d252318b1616341d2922f864e4452916c37718812db65eb8b6d06e62f6a915c5ef0b12162c31e86df0d7d48a62f581dea44f2ea4912c18b19b944ae2c5858d225533e631b8283013233e2908c3332421488e33685b6a4230cd490852218cee1ef290fc3290656484290ec5e903bd486e2c4858b0c8a17e436452198b12162c32285ef0d91485e5f4835517ad48563e6880aa42721bc3fc5211a422365e0c28d96a4231634907cb7103322a426cbc18b1581364e6cb875d1b25483604c828119f333e4172520b8b1a2f8c904c18b16dd374e2fc8fa0863316242c6831889f709ec2c4858d04fe0a2c6e98d7f0633027402c80de862f0c6427d8316a40f0274151823ea40b091c901c02f1f15017602e805908ed45ee2f1917aa3ff025c8ff517b8b8245ec01950d78c7a17e4371847321ad00ce0198f8aa403102467751ff8c6e0a0c1748cf999f206aa8fec04f0bd23f2614382e91f92077a8fdc5910b2e19728fcc09704fa06aa8a3c391228d47de34e878a93cf0f8c244846893cb279c4f2802895c3066457044758d520fbc23a51f58816174c02083dca3e7149c244858ea3e3149c2b4858ea3df12dc37a51ed9642392c59150998e9242628f5c059234147a60a2838d0301479e247869109d61e1c27684f70b1e21dc23344eb919623344278e2b08ce13ac2c751e58a6a01e40928154a3c7149c25088c2a3c309e411e43db8082174c20583daa3bf190c2ed826d0d0d2fb6307860d17d947760cc8aaca3b70664553516fa3b245bc5db51d98316066455451d79256066450151d58af615f41ef51d38bb217743bc5031892a40c271dc2090406083471d4e879d0e3c2c12e8eae9d0f098412d8e868cf715f433d877ca3a3303c0cc8acc84d300f40474259a3a2096474c82531d05096612c8268a3a33ac478682511e713c168e8825504ce3c128e8cea1049e3a228e7c5db0ef1473600880210255472e0cc8ace9e8314a424d910e9e031b7c7fe4a37940618344ee4345868a28dc4ef849b13b128de250849513d50d164ff89dd091627c20c9c193068a0cf479b41939eaa0d047a0418d831a064c0d08191146d09a61348f00a3931ebc1da51c7854a470a8aed15d1605471671b8562a21b443439e51c38c8a08f28e0c18b033a28da8dfc19915c946f66058199159546ee52a819515dd46e62ba80a902dd0bde2fc82f6a2471e0c8859122a36f46dc24e84a7168146de516849b144946d637d864d06aa1d928d9c07b021946c63129100a35f159c2c751ad872a22e28d5c5670936163a8d4c567092a163a8d3c04309cd44262a7910909c94696021804709c1468e2cf86c2a34307dc39585f90f55467e1e59132916b1df445a877aa33b19d437d519b8a7e119a8ccc1810abe145c23e519790fa3fd28cac4bf0c4a10628c9c1e70bfd1ce63a1873920321e1a8c8c03b03ed0fc66129191030622442af83f108ed464628b814308ee10bc014518f8abe060a0dcc533037146363d88395076941be34e83e3083e41bc3c748b9a2e222e245ac74f182222d28c5c5cf044546260f282b4917322e47dad171030205fc0a18fb4a30f401c3d45185817e0314014407380f601cc01451838e8a1d8a8c0ce630d6b1e9435a87a6a2ff0214085517d810a42da8bdc61510de1fba818c3c30aca3eac423903090770f8c52783ff1076211c0b38faaa2f31d2446151778aba11428bac09d0d8d031e1f880c708ed45ce056818083272a640c98a1ea26702148994e238e42388a8b8c15f028205f2720c15f1c8145be0c28b5aa2db03247ce516b832a2a228b4c57d22cf1a043be51658c2a01ac444c7cf1111458e0af8562a2c3120c8afc41f08d545760ca819914b5456e0cc8b00a2b306540cc8a84a2af19dc3be5011828640428a3c0c902fd3bde8a38ef6a2ab0e448a9c0c90301454628285071cc9217e42f873ca29f0ed41c986c2a29b153c2a683952146452e1ca87a4a2931abc37949698a4625a426d514782d23da28a2c7450caa1d928a1c0d702fd45062f3800ca27f16bc343513d90ca22fa7a1c375044e3d0a89dc7570f5544e6155823aa26f196c3b25135883e2192899c625097e1052898c67704f144b6896824704ba096c74c512da25a3a041308f00a25f091c12f825b1e7144b612582491d0544ae895912d070e0df45c3512d96f20dfc61a512ba2520de41c28b7aa2530e041ba8383172d44662949118a24f19dc1385125819a042a891c725160d448680c873ca23f207488ec8c91049446e3c687fd8ffa163a88cc5230a622d3a2f9c56d09b5))) (q (q (ReplayFast.packedGroup 6 0x8246de84fb1c2d2e560b68d60971b09b491582b691171bac7fe43db8aa2151c20583db0122400431748058b1616344028c61194a0e145ca48058b1616344028c8506ee2ef2402c37f06f22e323ddc5470aa211646c58d591bea37c43dd8de6874b364c1d2816d1ad50e963ae816d1ac90e8e0c5893c83d707ac5b683a506120c342c58d750f72162c2c68e0d1b5a0e8c1908804874b07ac2c5858d074a35d43dc8e0d07460cac4458d2e874b0c2c0f58b6d03f20e9419d8d2f07624944190926e874b162c2c6832b07460e92697cd2f189706140c58b2883db16ac0f68028970b17d40fa488b876237f20f5c3af11160d7c5c28c4b02e614442898d7506160c1c38b8711064a06c40f585b71f2608e41384d758aa6162c2a38d718ef648843bf4c4b8b1616346258ba717220d543dc8dfc9897312c2c5858d244d34be2c68d2b9742066454d4c4b86fe31060c58c8e970b162c2c6899b13ae0dfc49e4b83973e0f0c5cc488b8b161634926888b24922dfe9238ba8911749342c5858d171231cc417c37f18b920160fd8dbc8d1b171434647bb89aa10f44f244fb8bea0a6602b81f484ff31140c58b7c846b163466d819183162e9a0b9cb6d03f208d40c8817303e207bc14c85f500ae44546ec417384fe0c241858303032208d40b98b6d0aa6162c2c6854709f60e9c1d9877b0f7607546a18db48f771634640818b171913ee27d8db704060a2413e8e031c0e48646e344fb8b1616341429129225636d46d9833d18c50a66146818f09f5064611a827f02e62db414c858d0a8e140418583091c9a06444028db71c12363410082031a76380c8fa8dff09aa2dfc0c58c528323162c2c68190853307e42c5858d03e207bc2fa805706160a640c8c3a70aa6151c19a83b30ef6064214cc8051bb108d619382348323163462c8b8303222bd211ac29904fe0c241908235074b37840b48d8c853309fc2888513060648cc192427f96da497413f926f05320c9c19583a503f648441d8858d24e50e965b68299064e09fc2c5858d074a08d46db429996da09fc92e858b0b1a1eec0fd8dbb05320e9c417429996da09fc3dd81fb24ba36ec14c882f9b6e0a3440247bb96da09fc937925d242236643dd8299100a368a3ddcd8111150a661d9926684ff07e413f81f103de17d402b82991b4a0cfe1068d2e853307e4104820724d109fe0fc8327064208d46d18209040e380c9308d3a846b162c2c682351882490c625418f8bf207c20b9c173245e09fa0b9c18f067e05cc3ad92351c1905ce5b68173031e09fc41785890b160cfc3628d2b04fe0c9c402427f8b12162c0c7833f0d8a1d6c3dd8d75246638847068dd705320eb4625418f82e635e46b892331bc22e1413f818e9ae305cc6bc8327245e2e12698c05903dd2e166f0880504ff0a1413f8db50632370a19fc17316da0cfc4178b851ae20c9c9178d7b050a20125c2cb6d02e60cfc4178b851afa0c9c9178dd9100a0a14698820d1b7135f65b6925b039e07342c6858901b607e491e80530202027413a86790a1e151c280833506160c240478e4d07be10425c2c58d067e162c5c2923d013a09d4375926307692e162c68589170a036a695c285051a36ea5c2cb6d02e60cfc4178c3b06122e146958d439b0a05b46a74d2b8402350a5c2c6f1021920be0fc882f170a35f42fa832703e12e160fc820d1a560c9c932482f83f2016419381ee867f2db40fc882f170a48cc6ba8d7f1b620cfc7d085f50bf21be40808dd9075a312c14684fa9bb334ec1068e029b6338346c0c3ad050a312a6bfc75b0b161ee219fcdb1067e36da6bacb850eb62db42c58319013a48f461d87b924bd0cfe19f8c41988208d691f82349883162c2c68c4b17220e1c64b4c3b987607ec1008d2e987734c41038d98970b05cc9198b84905f05cc2c6858901b61d6c2c5882e970b35ec1d68b8518960a146bf921b1ae12e166bd8d7504fe312a417c7b91b0118ce319865c846b162c2c6823518820dcc5bd42358b1616341b28367170905ce918817324da08d4402818f8eb6162c19387b9031d20162c5858d22562e149168c3a846b48c43ad8b6d1bc208d46db81fb0406368c701830b1c121d747068e050dd648d211ad23102e6371c6f0926d0eb62db41228fc11c0e3ea43ff8805102620bc11a8e090eba383470292350d961bac3778e031c02118c7cf423583f20c2c6d1830d060e08241038d8d1bb249a40888341062608d27e0cde116da16242c5925d1f8238143ae830b1c1149b614582811b8d05ce91880ad02e635fc90d8287051636da0b9d2710eb6162c0b983270f7105ce918858b0b1a49b46f0912b02e62e12936d2750b1a0d54936527586aa30fa938d231015a2db492f925d1afe499c0c7c3270656063c2c6927124e72df4622819115d149c61a78dfc831f163461e8b7b031e2b9a937cda103f636d2936c18b16f549ae02b81f2a4d307c40f785f500ae34fa933c1f91b5a07ec1038dbd1a86499602b81eea4c70c9c1d4525f84da497a930c0570bea07ca70fce1f1bf9497e6fe830b1c3d497692e82712432486c92d525d8b12162c9158fc124b7496c6cc82091b71496e10181fb1b4948466cc82891b512db69088b6ca4b30664564525381c6012c034524588661302905c58d24a535fe6bf828d248935fe6bf828b1c0d2db65b6920aa4ab) (ReplayFast.packedGroup 6 0x2e3a3edc4190826174c1ef47c38e9e1abc3d687a28e7f3d147a683411ec91c2e264856d10c101be296857307861c243ed83fe80db1c2c38281ad0f86166a000c06d000201ba39bc73709da1cfa6d2c78d200a457a4a6cfd30e7d252e4a5894d0051368e09e807702a936860668d9d896a42026ccc7210e921a448524d93828a0e5c0c0447b819a1af423d4d8f897e45fa6c6c56d22252e3e1b08367171d362e10191fc8e731c8439c4d858a52388a6c1c573228936062938ff0949f14845274c4b8312312a6bfc36d249135f612591f8914b1c944524141828205ea37ec207240914ae88c852a884b14c47d643b9877210922eec5650df913762ee84dc8fd71d0c3f54d7b8bde3c026bcc1452151220e2c58882878f0a941e34d6f8b0a40b226fc53309bd35ae3a483672105359639587271cc620b43d34d6189963ffa6a7c48907c6119a0eec721209207726a5c74923cd34fe1dd83bd0b56168c2998d3e9a8f16ac2d1862d194a18a26a1d111117d1d7e46387dd0ebd34fe2088413010a18a25b9c4bb16e534ee1dd8d398a6a049c2704d359ef61b3c7be4d2f96e6277a696c6c108f934a62b0877c946f28dc4ff4ca5897e2dca3ddc3350f750ede71d83b71dfe081c7234c8587760ef429b84169877062c0c388ea8f77062c3dd4beb830a25125e8c19511d52e3625e8b8c977b47841384b95895e2e361dd83bf21ed2dce1dd83bd010614dc2094b6d896e27ee1df83bd21b927be33b877893c7062c4a4488b83322442402c19712451eee0c289228ecf26cc1e189ba8ec327bc4f183c313f50306060842f08ed1bf628f858e8d4b180437944dd89ba0f7229ec7610a7a1d9a288c09d22710cf629891051f5908d611a8a9303322dda11ac18b030a2b6a002c005067a138c11a833e8a031aac35285b689f7112c67742358a22001419e84e30b160c2c28081d10bb613ec11a87b91c3d1406184833d007e1402289cbd10c263192280c5130a020554697455183162e8a06fc00f0022037a288c3370a21124e11d823d0022124a288c33d1a5d0bee0278fc8835306a417d44fb8aa6151c3bf830b09f6098c12d8da68a1f06cc12085b1005113ee6f8825f1b41124e2cf81d087b7065c0cf8aa4867b0f6c249833d24160eac2c5858d07620ebc169824b1bc2487c5b98dc3074e086c153810289270ec46ac43db800a163482943a5864217d40f8433f867a356412d8d4a867b09741308da083db25744ac902883d714b4818418d8baa087c0b9c03f03a1044e10c84fa821f092c8ff400596da07e40f58327066a043c002830b060e30ec19f85f50ba207d431480590226063419f83b502e61bc4085418d9a72081c6d041738b1a06341038da302e636720c6c58d1a6a34ec0b9c33d0319044e5b680050616043c61d8173054209ba002c10f03d605cc5b681f9000a09bc13c8c3b067e0a841d283b4800b043c0f5832702e62db40fc85550aa6144428985470a0206bc0e681cf06060c2437f81131c9a0f6c69c8201041a36d46f581ed0bea001413a43db8aaa151c18485011c9a144c18181130a22154c37f81cf039a06bc0db810f03d60c9c0b98b6d03f215440f68275000a17d45ca820d02d634a2002c1f90b12143c28081f5003e01642db86670cda3ff41ef8417020613042498005041a384a0f6c239046e07b41ed45519a860804694816d1a590f6e5f581f4867f0cfc69f82071b490cfe104833e874b17d4445410f83d60c9c5b6810f177a0c241d28d8b02ce35621d2c16b02d2351a087c5510eb62db40fc81eb064e043c27d8c85066a05cc2aa85130a8e14041d992351aca1bac37281cd06060c241ed82b7057a3934089823700a60e943dd455196da07e40f58327021e13ec6528c850aa605cc2a386fd076615443bf8b8d1b4205ac6a546fd990a151c2a9877b0aa307ac19a8804821f2db40fc8c8503d6043c1d98d4f064e015c0fa8173055a1bf45de8309036205cc2aa85510a2607341818113014607b26a7cb6d1c2e080c6de48058b1a20145dc881383322aaa402c18503162d7237ec5470aa607ac1d9877b066a05cc5b6850f0a2216340d9823905420aa492d85ff039e0c0c13686ff1c3e16dc49781851299043e65281eb066a0c9c0b98b6d03f215542898b95040620140878da30dfa36da402c1eb066a0c9c0b98b6d03f215542898da11b6a1bf60d781cd06060c2402b811303ea353c11b81ec863317e40fa410f96da32146528b95040607ac19383ab02e609ec0fc82451ac206cc11b880524b6352c02b8319054a07d46b78da90b56039c36882eb1016204c087830502da35aa087cdab0622367401e86fd067a00a408781ac900b32140f583270aa6151c184826d0efe0e944024d6183d60cd4193817316da07e42aa851304de06bc0e683030612044c6a18d4f80ae07d404485f903da02fc15d4b959b4a37ac1848b951b1d32960f5832716da353c0db8209194a05ac6b04d75977206145ae4d4f96da07ac19381b703f6082465281f909f605ac6a74ca583f249bc27d8dea990b0c2c6528c849ad707e46c181fb0412361427d8d8e994b0c342898555060e044c18581eb064e05cc5b681f90a8e140465287b31aca496c0d8805703ea09bc2ce85a90b5608dc38e889b005135963758278994b0c2c91a876f04f132160f5832716da2ef60fc8dad03f6)) (q (ReplayFast.packedGroup 6 0x43462ec83de89bb0f0c4f44045808a1372867c7231fe90dbe1b5836e9fab13847ea8e4ca0271c84809503f8afa1a0491e50338a6e04948d24fcd836a06c41924fbf82060434056847f08d12e5e1b98b969e8b1eb43578675097a1bda6f0c11b001911ee25d810883d30804914414787d211ea03ac075028e07a2620c719207d210e06686b110f51f961ff83ed9f7e3fd209fc189027e062c66d413f8312161c6f0927909921c242918c4b027e062c66b85fd18d604d439183ed096212ec6628cad07c6183486743ed8a461c242b783ed195a183486843ed8a461c242b780830a6e0fb209fcde124f2148c38484c9031212f409f9283031617f463587230fca229c83c47e5826a161c3fd885d0fca0f841f18fcd19b917f61958c4a827f378425e8c4b24f2148c384856f0312161c0418537027e062c63581350e460fb642186010e6a0fb445481151e8904fe6258537010649e429187090ade062409f8155022a40cc2fe88bd18323102868c73521a222a41e086190fba49cc81981690a7949e60c48c4b24f2062c66652799bc249e494387bf03120cdc093862f0316335c5f68ef69f9b3f346625279831237841959287250214b42bc8535066e049c726870103162f8c635927b24f14a1e09381b8a50b19e413c528383124a060c58cac87db351c1f68412a4ff0cdc5f0527d87c61204200527b91521f7460c8c8e9bc3062493d8c4b03160cdc1958cbb19ae2f8c6358c8f026a183c4e089bd0aee05642c383550e8a0ddc6f08d8321723eb445b88bf195a13a406e886502ea107420f80ad1b3a331293dc1891896062c19b832b19762f8c635927b191d413609a8381209949ee4e089bd1bc242e48398cac9bc31d1409a835502b21c8c1bb902505ea15dc45388a901ba206441187dd02ea0c741a48c191bc21d940ea81d90c6a02640d58707110949e685c8fad195a180442c52778bb2175c71a527580c241aa939c64d08a949c6298872310bd49be3d287a30d5e0e7a89cc5150a0a189489c526d83720c3472548ab896222aa934c0cd08ed499e25f8418a4c718343098be4a4c30664586525f8b4e1a1292ec4951955496e391910e90073fcc4018fc8a4a3195c7b551139c5647ca7dcc3e31f7138261a98764949f12ec1e584528e8f01ec081437f892e293a036c56d0a46132409a87230b0e184c70490b906fe217c45388a907ca20643fd86190636420c889874700d9493e084810d017e014c01450b98a5a42e2926c4bd02194926291870920f142f685e845297970b3c16f8bca90af1c2442b4c35897a115253ec0ab14fa19721ccc72d073240ea1b7c36f1869491e38986fea48712f4084523f90ca209a91ec4270962115a1f6c3c107d943d629190f4a34b0f4c44d91a5009142fe24090be9f9315bc7e452358a5a18341f184c910bd443e294910ea46712fc37d51b1886e1d925eec4831f3520be1c2882e8223183c3068bdc80db04440364c1f810e46c2397c72f183d0f5e2ec83d68f8b1eb43e252318e9e1eb43e1839f0f4948be1f484b50fb548b638b87110b6d16662cc8626a1a3148c868522b8d6211e239bc60f0e6d489e3248430a443121c7d5521f83860cea806c3bd2019293e2b6860d2226293c30c84f711523fd290dc72d07321eaa90cc72d073243f2908c4f110c1482e31286f4a40b091c78751ff8b9e189a8fec41f0e1537fe2b98dfea3f31dfc17e8f92a3cf479c62a82df1791479e16382cf17f1474e3848762a2ff2f241608aaea2af1cac3d54dd78e9e1eb46eb87c2a28b1c5c3888898a0771e9481d87aa9bd71d142b98dea9f4b12d47d2513f8e9e1eb48ab5139810a1062895c41f20b6218c890c4f11165445613986ef021944460fb83ef0bf211f201dc03b03e944162d185ab0c5143de2d585b30e623082873c5a30b56189a696c5ab077a16c41df8d2ca08b148c82250df88fa1ba423b50b186be4212854c047216141b6306906ca103474c1eb437f8e421d241bf9012a0bf10343175053896a4492824c2a71f391ca639787291f2540c639090830c1e4482816c1ef03e2016c01d50018f6a0ed27ffc0a104853ff62d0913e8a77190c1204443835e06cc1374441888214ec2214ff19fe20dfc1bb8c829fe3328c1c28c5e9c431ebc7104fd3838609e27e4c52320653f0602980889f631d143a18bda9f53148c2968cf09f3f107c241869d09d61e327bdc64304793d3624191ae9e8b18648194f07807a11fc0864f0180ea042a433c5fd10cd3bfe87388bc9c8f12dc23c4e239e7e096c7834e218e9e1df270fc6b1019a11e270bc58907d23582709c7b107693826309856d07860fb2703c09d057938161e084d521bd37ae6ff8353044e37aa701c823069138061be88c29bff1d146f04df5839a09e26f8c6670b6d37ae46083489bcf0dfc8424de186a644da6ecc6ad0e9e1e8c6ebcc110ef9371e2418cc69b7b1d0c46140c187d203026ddc49507863ec42c74db988f211f41f484c49b6f0e4c8e44db5844e0d226d9c89b02a9293616f82e31499318e81a8736972f0dac1b28c62971f493c5c78b969b631a548af461d8c3a18847314dad8e461c846394c21877a133428d494d8a6a047c61043ed8a4625320f4c0c503d20fb26d5c59f0b4e18b26d4c4b72249369e1e186131ef1351e281905e87db0fb402f4c858106351c6424b8f86ca) (ReplayFast.packedGroup 6 0x202c3e0829e9e0b0d349474ee7854617d47d04ee58ba60f72741c2450d0d29d633c845480b700240fa805b0a35069e53a81a69d03102c9714e75833e2eda51cca390312061c0c58a6a9473492c9208a389ce739cc740816702d207ec7464e739cea39cc0b58ee49ceb39d40b581fb1dcd39d60fd8e749d03059c0b48e8284b30064008808884af0964782826b04ae3a020a9c6cf0c6502460a9840f01214abe0a292af25cb15840c152e38ba618b28a1c39122854b865fd92e103322b12970cbfb066a067c5f352df872a4722085c0cb096e042a96ec8710ff6426296dc10125b3057c0bd52d781ae364a09ec13d018605ea819c0830a6e15e41e581b9097640cc209811f20fe403296ad2d51456066c59452d5833a067c51052d39cae0fec7b052d1885a11f2967c1271f754b36300910d8a524432965c09d048521464148850a2ff45fc16382d318154b26247910ea58f14a43068fc3052a1cd2962c3550e8a225a961c723112d4b0660c92bf917a21f487a52bd813a08ea95dc6d30da23dfa6d9c535024a36ca0bad0290219042e09d881502f6042c0af902882bb057409a837702e94ae63a787ad001547ae025802d01c601aa36ac5bb0bd20ff436a86149e1b16fc0d481c1106a1fca744cf0d1d11381e11e8e07048146868d091eb0286060a825c5352095469629991a4a56f191c1204033841200ca94fc04f050e077a786c25f04b609747584e899d12098c94f4e899d12098478652b58e4a0c72959c6470479431e2c18567218d4ac61d5806ca09b1c8c82652af8e5a1eaa235c46d08d613dc84752ad8a2e05ea955c5cf0c594aa63d892a8a27304ec0c0464986420ab410781ee847f192411f4db18ad238225cbc4851b612e3e5cb8b8ea1f30e4c87c51178a3e445a804c4bf22713ea62948fa89b1b14846c64da38a6e368a0a0c15f02813ffe3248ffe80370c8c15090090036090a7e3c52d1f8d41ee290907a83db02040f6506f890241ba3e9c4810fa54aa61c990f90d5e43f43ab86f70ce2401a953c6f908961bca952c4290c954a8e33c84b908ad0fae1f58410a5431224590529f84ca3a0a94ec3bf07761162892c7430ec93e7e35e912483fb3e7c0fe8cae9f3f12847cf50f98f6243e294dc6570ec94a668c28106a52f16f400651f98e9e486c8a286b923f1051e25a8146818312d4060529586f631721c3c3871fe5028e21580a2a1c3133487052938d5a41b2948c88f00654a2e531849119514a0e9418a63094e32ba36ec60d0db94a26251848914cd4a0e25184a114d949a633a84b908a148c65388ff914d1449606690e58962109c23c50e38d021dfa704c7450cae382286ec427095e115a848c4b90de941b621390e2a07b162481e43d587aa1382201c42721c901960328402a007109c25690c89e5b109c25790dc9e23109c4414e5f896e4372663c3ef10f51f8e1f488428bfb15f480141fd8942331a09fce5f1e2207f4796406d8fc614b4625806d031204fc2c38ff90bfa41b4040818b18d633345f181350e4613243098fad10be229c1f083e31032331482684b1084e49a4622506d8bfa04fc6258ff90312062c6358ccd099241b466b9091251542b61a88c8ea1231f8c3068723026a14b403681890b0e4a3442f88a707c62064662904d09624494622506d831204fc625818b1ff2333426485fd18d648c43f14dc7a452231a3f1c06d250612ec62585370106371c3f181890b0e0cac0c58c6b19ae333409a85230ae2424408a928b0a461324391860f20d942460c48c4b00da020c29b832b18d61c8c4df928109762dcc19b8da31a8e2f8c209928d079e229c0148819209a041405f8c44a0db4a3442f88a907c218648564f9f891e32a26e3cc4b20e64a0a3f1c13f1ff2312a1ecc5671f3d0dfe24d8dc681bb309c416406d9896062409f8ff901ba0dfc0c589bd138232ec6668cdd07b24a240408be30bfa31ac1c2806c87b303740c4818b1976312c09f8ff9199a0dfc66b83370c1a1ef41f9862f20da0f640918ef6880b1d24809437f81ba14b4625813f1ff206240c58cbb199a0f0c3f1929119ae183424b837f00c202042028be3107e22bc85c437f8312312c09f8ff90316333406e8cbb2522335c3f1874f2516125c3068723026a0f0c264852d0b0e42e445388af06fe217c40c883f022a0f8c8268405218a331462282010d7a424418e5291827e062462580dd03161f8c39181351ff23334264852d0b0e4a240408be30c26217c1f187c519894a2609f8189189603740c587e31ff233342649231a5161c8c09a852d0312161c30990b9114e217c40c83e3209a33146d48c448fc70cac63540dd989604fc7fc818902b21f8c941832b1b5a062c6668cdd18d6148c1c2813520e6335c94980dd0ff605d43c680ad0d1e1a447d28cc48fc74a0c62592310656056409f8ff90312062c6668cd7191e31ac2918377026a4a240ba87e310fa4a42949c8a725234a34945528f86a2138a946c60f1f594a260569288a5170cdc5f152899896020c0815281827204740aa52319896020c195813f1ff205c425f92310a6e145486281230fb549ee08c84daa4f31a047e947c58e9e1f12848c35f0f55188e2be84bb010a392c1e5870f082a187c84886229acb3934273853319dd1e966b287a4a4e70f54273523d8942126c6535229a0420d22663c489198d)))) (q (q (q (ReplayFast.packedGroup 6 0xe364b28391072a316c4b28391187e1d245678965071a0e441af8c3918ae04c441285311192404c40e92b50666080c5e44acf92ca0cd41c88aee92cb0cd41c88c1307222b5419a896503322bd24b2cc330a5225943918391072a0ccc1d9833506be15a47f98743118e404c46187dd0c0211fc0cc8acf236a2b9a619c391072a0cd46194ad592ca0cd41c8839506be0ecc1998c13159e06642b585290e461d6c5738af70e92404c461860108fe1bec861867715d62b5405483511d6d2b3e2948199159e2ac273dc30b239e0742619c19915ed304e0cc8af2959f2b9c57b8af10e9240c24b2c335071a0e448df4963848609d247dce3d04023bea47cc81d2569231619a88f9118a0e448de48c591f20cd418991bd00b71634064914722aa23142ad81610a0e146402d85a70bf2090415d48c58192451c15a82bd02c2231247cc8f9066a2abc189827b12c6438447d8c13159e0b2c4b287b1033230ba4b2c1d522e209ec4b28c3302fe3b440b0828104763c52619c1d504f60c4c06592bd1e2a4c941418f191e4e0c042d49342982f1c8c60ac60f1cf52b3e1ba8acf11f5304e47d8aaf12c60c4c47c827b21c207547948375159f066460948fb955e0cd44b1831311f209ec87081d511f62b3c79448fb866a23ec567c375159d23ee47c8963066a23ec45c8aaf062609ec87081d51e3a0b2c56e87b115be2b6c5718ad526222b640b481291dd125d60658e5b0abe05fa4b1caaf066a0d7c1ca896312c925be01f808e92cb2b3c60b8131111a207446488a521662b5460a4963872a0cd44b18ae3033230ca4b1c35f155e075419a8725104a232440e831d02622b7c13d8aaf03aa1c941af88251192207418e812d102a08ec18b833502620bc482b887d072a0c4c2c690b9251a2b4c56e8adb15aa4c4456c84cb0a6640b41d98f1691f30cd455788f9026225bc3918f1b12c607548e5835f072a0c744ba911f12c9472e78d8963155e06cc0d881b512ca4c9478c4f1b836606c4064839105693c5e0ea8f1b1e2e0d047924ffda0424bd273dc48f2219301e0b581691cf52b569a38ffd268a472c56a8c0703322b5c06584b70211472e570919d8f6629a256acae115aa301e6098c0b15b6209409888c9103a0ccc99e4ad5980e1ecc8e5856b0e4a1d2441288cd1c5606648f98acb15be2b4c1ec8529202612fc56a860123394d1e19a8ffd95c21ddc7fe9347066e2b6a9a3c19709c54d165708c3303322b8c9a283391ff94d160cc8ae3066a1dda9a1c5af0d914d061c183d8a67f05ec2af8e5aa67b2234557533b9196213c85f440381ae100a17ec71105f94cd62b88119208930c62af845087330e6c0a2817d0ac20e62570cc31266a2b8299cc12709c94cd699a9337866a138a99ac19f18614cce1ce9139819244e2998c6911b32421a89ed13d1b05484609d817d02f603241d04d999b324844463532f8e4a1e326b7c1191add4cb6392838320dd458e26891629ffb067c2714fa38afa3e8a701c2251c050e2e1c5926a9fdf04c44464c0787060de460347518ea23fbc7fe532b8d42192a994c4bb08ad4c9e2b0817c8fa70f0c3e9532583aa0dd478a83411e393c660ea8f18a6470abc0c74093872a43e404985612145408e811831683e307c40c7872b1175452e0c0817f0a3215848a550e183e234c40f785ab001e3ed278cc3751e31058e012802702c64382259c4b32191469e0cc8ade916b15ec3a788b48793173c36f8684829f14d471a403980720f22044c579234d015602a814f01114c8602090d2a63f16bc345531da17622426dac19f1a050d2e1a58db4a34f011c8d3531b9af2158484e53198192364a28dd0110a3511b61f1848d08d9418e34e9062a62f1d243c553158e42423a989c81d20ad4c462948c1d8e121c8460e436b86d60ddc64842fd8ea20bf289bc57706b644da847d1f30d3a21c482d87fb211e353a63ec11909b131b61be92f6960b31b463e8b04a61f032445c889b020531f60cc8c7ca4f715c493d51a582524692910c575014e4882984c57b0ac531b6984833518d94c361be930b918e408497b5309833e31f296dc13b102a4b6c81452f38ace120c97943cf8abe153c25d83cf08a54c1e1be869d0e921e3a85ac57d0d0242d2982ca43033a2f2224fcfd11506127c2cb845a9dfb4c1477e8205027d4c160db820b027d497e390878ca2af07c40c79156a38b15e41e5845088fb0e7406b87ab0aba158423e851703052e1e2b78709204d2dee896826f09c52de602c82a303dd008e43f86432389007600e802301b10dbe09d817a86d30dbc1b48b8706c62de21b4c36106d22dea1b7c36506dd30de2ce925e96fb30f45be8377186d4c0e95991c30f453f2606591e8981b1c2460c8c0d1f914c060b0817aa5ff2e040c28aeea1ff19bc87f4b85842e2e1297ed05b0ff622cc97dc4f70f0d4b1e39092c6a53715dc1ad929aa5d717346c14a8583aa3c72514ca29150929a61c883b48b970df41a985cb21d128a69758a69066a28a21aec35d235d28a60cc8a28a5f3184c244910ca5ef056c1a88db49c17382c8168f2886a71d141a98db4a5eb1d141aa815b068d4bce34e841f09d647da978c00b25df15846bc52ed90c2213c278846ea5d7067c54252e9a00e22ea973c0a91d6d4a3e33885b6a49705140be440586fa1012863c483235e431c438524185ce) (ReplayFast.packedGroup 6 0x16c423489ff00de245c1dd8017004e16ac49185310b9a1d9c28e86bf14121d243908691212a231c46486190fbe255409589f5023249ec3808ef306a242d44b647df90fa14c451b873c8ecf245c03784690b9a248c502874506aa46fc4fa857917a228141dd83bf08a615dc23f84bb146e277429883bb077e11643268765117e22f4420887d20d610940338995065a25722e6c92302b616c44ff85a313d2107c24285750b9a282428e8a050d060d5432a8ded1fd917362c187492661147696f8bea88d301bc48b85830ec211a4491815b030a06544a288eb0b9a27a420f851d0f664b7c50487490e42238c3b389f50e16231c9838a69130514762ba841f02b6248c2c18a050e8a1f7c4fa84c910ce14723efca0506aa1d142ba841f124606544758185128a056c2c183bb12fa244c5048ff3118e40843ee886106921d942788ddb1bc60e34140843920c517360ad83bb077e16c40128b8d097a29d4502824112da25cc3a285770fbe15e44be891308a228243268ff30b9a1d923efca050aee248c00b85b3004e168c09589f50e3a1c2428e811910b63bb43ef824b02dd244e1dd891292fb0eec4718a0912271ec48a691511c6a0c3427048e386f20df44ca931913051d9e47189550a0e27748aa906f130511a63b0806f122e25f42348b8d0ad614a40c5819911e6245496f848312621d2439088c30ece0de447f9319120511a60ad8529033224bc3a28355031623cc4898915083e120c7a690c710e213c482d87fb08d202b48f489031bee20943d88930922724bc2b58529097a25fc454887323e6244c936891b0e1241e4193890292ff0eec1df86190fba1d945e0864d1502246a4b9c35506a225ca4bec761033a0664469495fa5be46f24aac53311c715ec1dd87191c69215e3908766905704ec8aa48058e920de446147678a521d247004761866a01ba399c025003e1ec439945398a720e547de4733872a024c06c914a8a7320ac79544dd8f7601ba200c9f70e1228321a7c491091e23b21a2d2bf10ad01be3b3819f00dd0b8e1988c8480df1d9c03782e3032e248c19b8c8485c744f44db414b833628a2037d0f700de3fe43b3819f100901be0378f89068a13043b389d71f52439c48b858307760b8c4ef89ff13ee27ac1f184c90bba159482c83c31b7621c443a8f750e6620f4309885d0802257c0a58337124d0b8e0378f89068a13043b390f713ae3ea487389170ec21d3c171868f0d2a0d3c1dd860d1eea137429c91ab078621d44bf887d24360d944c84539802e009c012801f13ca25f42ee921b10ea263c43e83658e463602171c8e3068a13047d490e7122e0eec171860d1eea3df43cd87971ee60d941b084dd13b225044c78f270a720cc416f895493b346ac43b90be89bb13744fa42e3868a130448b89dd13b627642ee887120b60b8a471c3450982439c48b8f7f146e18344ed89d90bba21c482d92bb05c7457c05682e30212238a3b0c3450982245c1dd85b10b561afc3de8f831eee1a443b04f89a1ee15f43b3806f21ce067c51b89ff1f12162c3a781630336065c475892302760b3c4c1839d22a53e262d885ab13fe245c50486bf0f7a1a447c450f78ece01bc3df90f6a27b067c3b350f7a1ce0d340cf8a371ed140de09892709fdb1d142c1841f22793cae09d90f69b4f03241b7406f8ece01bc1a7c19f13b901be3b3819f00dd0d2e79f824d1ed901be3b383bb140601bc4f489b7171a12f45028745069e056c53a896d1e5622dc4118da713060d8c1a54da7897a2e34502834f1e5616c401283bb14ea09046d34f2b8aee1d141dd83bf18321d94384864d150227d26d3c8b70ff635ac50481890d5e251415dc39d01920aea53ac4bd14e926de4db8766987715e469d406f922e1d9c501852d0b56168c61d862d12ba184c0c489451b4e42fc347806f206e2822037ca0312ba184c240852d07c601bc98d89f5132a42e4457883f20d6018403389230a6a04ec09381549b4f280c30984810a5a0f8c426884f10fa20f44658fad20d60ffc6b5899500ce0f0c5048821124634ec4fa406f8c260eec6d3806f0f5a281261dc197066e248a4ebc19f1405263625c867923891d9e3b38fed11c1254e38492c08ecf270c61d89cf122e1d9c4c691cb0ad6254a4c6c4891e55254e4e789d70e421d2429488c306f20df48e74767939e14a461d8953122e1d9c4e3848f24fa15ac2c7887510fa4a344c685b10b564c64361931aa4fb472c4e7476787461d9c795c9af190a222a3b3c953139e1224309876713a647c443a887d107a42e478c898d00ce0cac48847678b4616ac1f9862d12a6273c30983bb003e2e3495c889f131a07d44bd81d51e561d9c7fc833aa39f263498c897a987730ec19b8910a39701b449e51bf823230328dec74f02c52efe1cd92ae8ec71d8c3ee8bbea36b05140c0512f8736002c0a292e4a117147c6dd50758f76251261dc1991385235661d8945033a235212bd12f04ad3fb60ce89c293e30d546c149b7833623aa48bc9f1122e067c4db491793e2066419a89169e5314d499c4f278b1a05146104f198a4e3fb278ac07d02193bee32192069a53153c6944ee998b60d8c6514ed18abe05f26f8c57b1c6930ce3398df0982706745144ad587c60f0c20f927d20ea11a21c6c33507192b3e7f9870921150e361c68391237606644b2c19d1435)) (q (ReplayFast.packedGroup 6 0x6dc0ed8d731aa209cc079806b009a36bc2558dcd0b9e1bb480545659b9a11fc699802f040e06ec3f38fd10ab2132c6e881e91b5e375410b85f500b22e140f986f117ee0c8490d8bf9180630042b28dc50f0a4432255c113048a06dc6a8827321ae3744368917a87af044c0db83d704e512a6017820703761fa440487e71fa2044c12281e91b5e085c2fa846f1b9e1b3c174827b051e3e846b9446f8b9e1bb431541e9851207a2097c0fd040e00bc2e086db07fa076c30a8617095201ac00084ab0bc6179c2f28531083e04bc27e884d08dd0f5e26583f307f6372422583d68377044c12281ba876317bc4db43ad87f62692089c1131b9a08246e0825b155e0ccc1d884e28227370412d8dd5022636bc0fd8aaf04420ccc69984e3005e0eb46e289d91ba20a240f487f30fd206ea4ecc6e519d9044e6e0825b042e2abc1038d3302260c846e283ad13af0c9c27149b7899e13342e790d8935718f436141db809603ac035404f809e0a740ed49a98af2115a4c1c2491d6125ee1ac85fa9267148480f453d8a7a1d94384857319f503d601680f500d5235e46b8b29032a29aa46bc19725a91ff62b485290ffa4222248c9830922067c4bd4491892224cc0c589828923235c4c1806f01960e340c0813b0921235e4c1819d11ad269e1b48b7c92fb25f495449a580623c324cfc02d24a508ce1248232882315dc208499d89763c524cbc7572655024e3d8809293230e548a5498f8a4a31f24c4c72d260500ce12e80328acf159c845498784da3f8a1e4c63d07911726292927a8123088404840398b9200e21d2c21707492616696806e92ff0284913423f814208fa4bec9fb00dd25de5b6806e92e72e54037497185463e842d3920692c7149470249618b0644aa4afc7ad1bb125562be9268929302148ca49358af2293a417c373105d0e2e3c3900508d908662fa82190716044a498c5a703ed245e09d91e511710ac61588dd292270654489482b90562a1c0ca8b58905720ac0ce8a2c90570684415491596c6066468c491383322a2a1eac57907a9242606492bc91ff06cc8b888ef0a1e08ec00f80d31f6923be0d98011004a02747da48eda57a08ec0b0817e90ef067450c48678b8e480a415c199150d1fc629b807f02a91eee3dd8195202d1eee80a8a168ec31d84797828f1da51d8614482871dc51ce6132873905120a1c73747399d2a0a3c7354733855645d231bc0c905790f6e62583db1a5508ce1418637068208ca23ec6bd08f91cc635e813b073a035c23e81830a2a3f5a2e6c06d0312238229cc7010e123ca4514434f8b9a2812037c34f00de1eec0c589c2869f062403742e380da28e2037c06f05c6268a197c7090e710b8e3f8858d00de16cc2d5886710ee04ec197882b133a14dc610834f0e620b8c3b0434f80de21dc1a7858d065e20ac4ce85370a7215ac2a7891725be26a469d899f0e121ccc96489a48e673294399432f869e01bc391832f131120ae0378877105625dc1a78917091204ec294856b0b1e423c43888731356416c30c87dd072a4b7c7de81811352153c0568d3b13ce267c471c543178120ae43b806f10561d8243bc06f10ed2176391813110b9236671a830f09c121de0cc890890cf01bc0cf899a90b71a741b8878c8fe301bc49a44dd89ba25123efc7090e424afc3f844ed8906159c27684f70b1e21dc45944eb8ace107c27592fd0f0e21c4276858e8ecf1b8c37080e71d7d1d860ce88d88a8f1844835451d833223ca26ec19f127912460cc88fe88230d64892434f934e01be1a78a030a8e23bc28e834f0922282c501806f082213744a492df14261d2448b882b130e15ac84c837d25e623344f68e2b16e647cc4f04547869e0674501449180de1eec037834f12920cd41a7806f12561244193899689230d3c48b806f08224b7c50987b30e4a04c45348987260e232440e888d06662582208c34f00de245c2088a0b1406066449584910a6a34ec2a3854f031614e44a4449194220664495849106aa15dc0ad874507760efc4fc84c90a3e1774863887110e627b441187dd0eca19340c5819d129223bc41584bd14ea261c228897106a6153c1af8fbc8923124424488ef194a278228ec199125510461a78a1106aa15dc0ad89170822147461d8a0313da360c7f688bf09d238ac8d5451d869e475a208c34f00de245c5018a1106aa15dc4fc87450b62009428f848f0b1e21cc3ee81991c121d9449589710c9a062c0ce894911de20ac4b1434f922e01bc28e85290ad60d3c247858f10e21fec20087610822066449892df031623ca208c7610a3a15ac48b8529069e123c2c788730fba10443b38c190e12066448d4411922e14741a787610ad614a4247858f10e61f74208876706aa360c0cc89148823123c2088767833224ba208c5790ad614a42c788730fba1d141aa87650c9a4a72043c53707760ef42088413010e4412234c58b12bd10063a49094869f14742b5891700de11a429484010ece1f7c4668e2b0b1e47cc23f8d2f069d1f7e0c5894702764b7c5078721260e26148aa819d11d91d9e23487670a39100623489170a3a28343ef840113d51f7e3a2815b0a520eec7a690c710e613243ee89f7183206643808f29124d1006234851d08021d9e0cc8926880311a450683550e8a01bc28e832f18762c1420092c28b9b1c244fa451d8ec2) (ReplayFast.packedGroup 6 0x334a1b1c36306fa33524c8c9911dca0664710caed1c422d42460ce0911820d4a710c33305962afa6acc57d0d0238824c8c9911dc934b6065929298070dd497b4ad9833e31a24c8cdb9167a304c69687b11806456c3d881991ba226445768ad9072a24247a14d2da2b606642c4815b15da2d545ab837d0e8a0d5479e88250cf2231c6968274980712f433c8a751fa609d46018d589e7b056c0cc872515da2d542e58ad89e734c646094f37897a2b426dcc9df066a36e2797c4bd117201e40864f2b8cca4a3a793c67f04e53c663088f189e1b12e49054ef389764182776c69d211119b6336823904e926764ce88b89dcb0664769c19f164d3a9e0cc8b549b73067c6464cfb81ae463c6dc4cb98cc6304a59eccfb167a067c65c4b3d99f60cd40cc8b3c8a8f444c466406789160fb4033453fa14a14fc85340678a5e019c2a34d998802107c6cc4cc7a25a09bc55746a98d52331a752c14502f53a860c7800910f53a5601f82729d231ab4745c0cb096e11e443d855f25593996391910c8cc70cd42c4ce650cc6449c3d9867706161de20b1c06f1c0a1624065816282270a1c7f081129ceb01342f491649cdf140c28285fe9cd73cec1478ed49ccb0ccc7324e05877e3812732c32716da1ecc3318e349c7f092c1308f369c6b38d479f82611d4d38d612582491d6d388e28082b69b9702dc3eb880c8d3f164c34f4d879c4609249024b6d96da08d2331c6631c5a1ecc87f83330ef21c446e58d871c6a1bdc37984bf1b5638fa723cff117162e4c1bc8bba9c7f090400c8011076a042408182a9097e432c04746639c5a198c120809d021212fc19982410032004404e808f020538d60d98501238538b63d98e278cee1de41859130926715b44994e1b830a2eca707c6f70bde1bea702c3bd1b9201ba700ce0104b609847454e019d6e097478745018d6201bc2804def8b0647f26f6cded1d6a092c79e4ded84c209247524dc39b86080c1008e2c9b87389c1068e909ab3041c39986f69aa735646e182611aa5356612582491ab1260e6f68def0496260a6f7cded1e7209847504ded84c609941268e989bc72b040c28b709bb3132c9844dd59766374e0c28b4e9ba306646e7c18b154537360c591dc9b0f0274399853b1b0e09026e5c23b257a04240818019002212fc0474dc9896e11da6e3ca0b172537160c28b5e9b83392c54e4dbba1763ed26d7d31900b6366e06487469b23125c1e184409b0f1bdc37984bf1b5536060658e469ae7056c6994d5184764af469dc09f02f534ce3a4822706fa371c8744d2f8af6139a696c225245134ae1bc8ace97b717543144bd5a6360ac40c04bcf8ac2153c8b34bcd81a238fa5e2c57d21c52f0e5e78bc3178a0de45e64bcf979e0df41ba8bd4979f2f3c1c18bda9a4b05143968e6499d712ec3408454990b02bc8314c7d904a0d549754c2198422dc40cf8b6f03320cd45484c21831606245f18185066a2b024d4c67914ea12f4942827519d23ffc4d44c038f621bdc37d86a71d0104162af854f0962032c22980410209269e384856687031eb44f7436986d2269c601837507022e42601d295171130060cb8b5a97ef4b540cc88d68d9b0aac029847302020362319c6cd0c652fae2e280350381036604e80d8841717041058f8a9733062c5cc4bd1833e33aa5d2c57d08ad2e562be84528a5701bc36191810d7d149629591190a3e14945ad4b8d976a06145ac4b858eaa1d5c44c918696fb0dd45c04b73833206145da4b6d918a47425b1c1b103660ada416c7550eae20b48c34aab955606140c5818714552aae5558199032a28ea555ca15033a2a92540c37503aa408a527c67908ad29066318c1886bb126c1ae8d82942718bc7b44a118caa335a507c18b174928360ca8a5e9417061458b49fb8f6245222e8d2770ba1174e0ce8a408ba31bcc2e985d11c6927e60c58aaa93ef067451849ed831239d24f5d02902a927960c98f4a93c3067c5c949df83322c524eec2f71e490a6e14d834893b7176c8c549d9828a03240c141a78b8e069c32e4931803224c24dbc33707b5269615392bc90a71d140ad923f06911fce1518f9c8bcb17946f747ef82da37ca3f4c31306751e1607382fa8c5709946f746179b22386c26a8e0e8bcf0744008853a8bcb05b46c84565881a18c2266c557099615248548ce9080e115a263c1b3099e133432185db0b6d12ae10181128953006436342ad86420ab469841bb82d606ea237c5f9055e07da1ebc21124d506ee0b38d8882570a0c91c40018002366c184812a836f07a414482011fcd04be1f98ce8822717a494f40018002044c095cd8702ce3542089c4cb09a2054401e812a800334cc0178113048a081c0dd87e70fde1fa47e8886f10120f5c6e580fd0002374436981e905d236bc13d828d1b8a0e946e685c107fa48da000cd3307ae372c07e802f040e06ec3f488090fde21bc3f688530f9e044c1228d25098e06dc6e686db07fa04bc17781a3000106de69983d71b9603f4017820703761fb43e784cb0bde06dc4db81b1002a36bc026806b07e60fe47728dc8836f044c0db827287af34cc25583f307ae373423786e7022606dc1388dcd0bde47fa237cd3309560f5c6e683f3005e081c0dd87e71fa237440f484a91b5e03ac10b85f51ae611bc2b286cf1b9d12ae699802f040e06ec3f687cf0226))) (q (q (ReplayFast.packedGroup 6 0x26463a787be92e70d8c4b98cd5199a06fc29491ab10e21fec4c88c43213232324c8c363199a06fc4b98cd50a5246ac43887fb13e62bb46099139216232324b9c9d913e60d8c6668991182604ec0df8529235621d443e887120b61d3c1b18b0112e631a2580c39b213a060434780ad019645846614aed86c6264466649f5890a27c434a89f493b30d8c6698ccd037e14a48d588730fba27c464643cf86c6264203ac14513b2032403a83cf11212afe3a485851b312a8e06b8fa693f7160c391860d09163fd41f188a7206e416c8cd49f592c222da4f9c3631dca0d8c6668197169d018e29880632055277e1068fac937714dc041922e933b183c886497d8cb22b8248ccffd118d20b625b8e1e9053183c7324363866a0d8a2e5ce7101de3afa2c4c8c71196218442791208a8b161420f869d23ee231c97688ca8a7b1c949a045158dde09e222fc54b0aba1dea1b1c36313be14541b1845f1d4e1624609451586c6117c2928515167a14f45a98b5116aa46ac43887fb0a8a2d5c0c58749104a421484c9095210e2a8c580835f15da2d143478145263233ea2a2cdb71c4114f60cc836388be326c688853d1a1a16241b1453d969e20a468983270a89117e22f89df0b96117c28a8b3d0ae614940ce8745145214f43d883271ba206645a98b0116ae442c4ce837915da230c979847f168a032c084453d8a4a14f22e5c45f0a4a172c28a8b3d064e20b44ef819d0e8a0d540cc8a29160237441998df7076a29a455f90c7071a2d140ea80cb1d423c922e5c5150b962cf2416c15b13bd172e4ef853d86aa0d740cc8b5088bf145459e89f313ea2d3c64d8d0f02b61d141aa882d08be1ec46898dd5064e31ec2e5882506f230b446388c920421f7440e8195069214f451482250c9a09c40e681c311722fd47f7838c88bf0d546878b4f0a2a2cf42928d0d1b0622dc45e905b10fa06545148dd308bd20b65a7818517660c9c63d833317ea0ed41ca838d1a26447c7f745cb9bfe22dc3fd882d104a344a22fcbb30b96117c63d45cba6323f248f48c531a0a02b45cb45158a2a10cc0df8c9a8a2b0cd421981bf169e056c4be8d130a2a34346878dd50e4224643d98d1122b212f44dd85cb185a19e44fd49198e9229a462990e906fa231c81092f7123126ee7ba8c5292fb0cd421981bf169e145468687b1105a2466616891922b120b641683951c3520b612287b1030a2ecc0498c5311da3d0c6928c7a8f4b20b43d24829a5be386a1c5c691071514564148433037e0cd428a48c182b615dc4604515985a2d3c1938c7b1c36145468985251a1e4b7c6888745253622f443e845fa51a117a28acb4f0a2a343a48dd30d213120a619a83271052356421981bf13e627d45a78d0f0a4a31ec688815b0e8a0d542bb833317ea4a3445388a910461f743b2864d032a28a413c8275039a08948d6834906ee2eca414c433037e344c1938433037e15165a78d0f18f6145619e860f08bf0ccc5fa4363945206545a741bf9b722cf428a897d166a117c65c819f027615ac4dc89bb199e15140df84e306c60e6c3a78cd1213a0674294868f145220a445c8d790302163c1e78105015a21c46558fc519850d8e6678cd5033a1d24514931918860d8c98590988a8b15143fecd790ac21efc005454599a6333c66a8c1310524c6462186930ffa33420dfc54507363b4c4dd89b902761d3c84e839b0d0215f40ce8d79037e28a42af86c7117211641e7891a8a8b333c66a854510e21fec84c8c43072e3b4e89c8c128a8b15ac7e1819d195615145144cb988be145459a897d1b722cf465c819f1e0a26e44dd84e31e5a3b4c1cd8f2f18253b4e669874502b633547698c4306c60d4c81088c70f1647dc0ce868f19863a2c5144f2d82b64ae466a8ed3188634cc3908cd09b7f08e49524d4ba2e242ec0c04ad9839a44c222fc45f12fa2cd428a8b3d033e333c6098ad90ad6334429488290b1e21d443e8973a51a49fa414c4a1091e32ac7ee8cc28a8b1a0481f84bb174a330c20e8d4a88bf36e44be8b350a2a2cf465c819f02b62b644b98f3d027615ac2c08cd309c61d147698c4306ea0d4c1138d15104e20a466a8e2b19a214a40ce858f1452354479f8f311b7e1e6c2a28e8b1e76117c6614ed3937626e47694cb9967a32e428a4dcf8cf212f44fdca7513f609d265cc679033a28a425e8a7513f641cc48d4973833e25cc56c815b137232e47828dcf1da73cdc6094dcf89c6310c68a87f519a934563928d32997326e44b98675033a32e451487ad097a3cdc5d283a10abe3ef265cc19d1e9628a259ac97d132127ee086810923ea1ccc37a4991833e062c5cf4919923249324bec3350a29246e6748272923312f433c8a7523ea1bea28ac1991da626446dc8b3d0a2a06646098b51123624644fd856b1f3e2d14247852516a637442c780c912fa21d459a883d0206183493a49fb8332062c5518f39133b2d5c3a48dce92fb0e444ce4515932215ac59e8cb903321ec41c986af0f521454796806f0e561c7c87c875512322d4c4be8f2b08fe4b344fd4cb9932232e40cc818b1e722a8a65ccdb9132232e468a81991b9d3dd625e8f749b9f14942b58b0116ae448c6e78379033a230c5148f7788fe3dd606481089a2b1d243a28d14932326440cc83271da53dce17892f49e9712f453a90c323ea043279ec355069a) (ReplayFast.packedGroup 6 0x2c5c1a6815b00f60d9c3a483311ad6231c8108349044a374c1d58121243e449a090c3ab07b6067c46b807b0662374c58b834d1ad60484064827b06ce1d240ad88c720420d1c58182f50692232443e87dd03361c841228b5d0aee25ec89287070c6a0cec48e892103f2363c1748b37101614b43f086050e7904865818b170e92248c48f878307562bbc1d08f2f1e5a46cc45c407b875604846ea819f11ae0f6c48f83d30192333c081807b05be2b021e9c19f02420d661678aee8243067c0908b5f16b20bfe3d68e2682430eac0cf88d707b6374c48f892316be048497893190736051498d88b918261ba43708e950219048658b8b5d123e0d641988b030e460d144f98121073a333c064818102fe040c283854f113504861988b1716061c8c1a289f306c2056c2bb8923123e3dfc0e18121117204a403d8049021a040c92683d3096e02b459f8b37168e27ac7c4884a82432c5c577857702b61d147bf8923123e04842ae87950f3e18746c086f30df22d1c326867908fe12fc3b28b3f166e22dc20f905b12c20a3c83e4121962e056c3a2833116060d847bf8723068a27cc491891f0242141439587270f321e848048c330de62cdc30086210a5a290439e85b70e02229c701864a82432c5c0ad874506622c0c1b08f7f03861c8c1a289f302421a3c3cd86ad168e0bfc283851702f225240848b37097a1b8c1398b3f044a42fc428834885ff1ab45a3858303862c5c3a2815b0aee248c48f8c13102a3e0c425877b248e0bfc178807325ea40949268fa08ef71ab45a386a70d1e248c48f8e0d18663c9c3bd8b45167d3e0e3a285770fba3e0c3b2412186622c0c1b08aef0aee056c7bf81c30e461e8c7458b47024204b40bc8f890212212c40d847f097a0c7459f82870512457a090ce8b168e0cc458183611efe070c391834513e63e6c09085830aee056c3a2833116060d847bf81c30e46390417892f5204a4a147d0c82709ea44d459f4f9b902a3a2c5a3815b0aee248c48f80731f12212c9268b3f083e160c2bb8fbf222a13c411288529f131d1481087dd06921d941128f838c9a09ca7bfc3ab067511962328b469efb04a42bc92729eeb15c42ba8b3c8c1335ac464887d0a461c8439e82cf21b60b6430486030e0a22140d54e2389aa11023efc1e71c45052e3ef814a9ee71d4c79c44eb890613aa1a2c56f06892b462808ad08c6716ec31947df8fbe0cc202dc39100b530762918c1c8dab081436a47c58cc61f12280c3bd0a01082e017820a97d710f45f5498f8ae2263a324c0590c9100ce2e080329da714d47694e0d8d4e1a84356806f0b6d382e7068e0a9dd30a1c920485d8a62217202dd31900b51a6e34d8ee89e9706c487047518ea21de277ec0611df93bbe77781671d5d343e36b8f6898031c9c9374b85873a1ad25abc27904de199c1214b0181920ad4987447d8e5a11f2500c64d21b90cc60cf819b066127b634e8b008cff390444a433198022a245c2867f18ae0cc41638bfa8cff27b4600867f1a1e3fe4600867f1a1e28045018c7f193e315c1a6815b1a3a1d1429a8127066e22549708b571c813b9629a8127209622541838e40970b2a2433f8d0f18022e144f685351402280c09d8ad11e6e369c25f91e50a9e049c7ea49eb883e3b9244ac13b102a27aa280c5a30b66140232ec8950cb90aee35782ba9e87398c3d548b58f5a22d279ec32b0742245a5c2cc01033e345c16f833725c11ad65c286b49e733e4c6204f2f858e2b02796c4bd097e12dc59f8b37265a2d1a6e0c0cb1f4935661a685771ab122b63808dc08c97192c952854b115a3932527c4bd149d3b96240907c9da704941ea4ea787a61392738c69d267647da710c68f1b01387e02384149ae32c1462a81d517f134466278c7703aa2fba23bc47700dd0f461e884e4856b06c40d982b49a0f18fc3424ad58a42120456a4cff80de461267dc54f0ac235c233fc67f033e066c54489ed1802344463f8a011406327c0ad8749104a231c19b92e105be345c67d810b1e6e341c6f78cfe9a2334440cf8d1e983f14dc60f4373892a41a21b6c36d06e62e2a1b8c37106da30e270dc36d06ce317a280c501077e43ac03742dd85ba0b345e44e0999062ffc0ea8c5a8d370dc41b38c3e8d2f1a5c34d87c69bab067c5af4dd3832e067c5ac4dd182063ebc03d807320224b626dcc54f217605ea33dc67b08aa115c1e690929b33066c0cf8a8a9ab30d9c0ad8743033e065c3f588c720421f741a484111c120b7c112864d20a22b040e182729a770e5c9254d2587c6120482d8f9a8ef71894919467f8656300233dc67f244519a62be874f0cf61df43bd8669228a4ba2688c9ed1802067c0cd8a89266633ea686c1f11e4933ee62b82c7066e2fea182c14507361cb41828324999f0e7465c917100de36ea65cc39d08fa035c28c818093231cb41cd87a98f5226443d54c9b917619ac8034c7b8f521e9c28c92e49803067c6004c138d8e1ccc69d4b5785e22a022d7c5a90b5d226635e806f11312d562ad817a96a7208c7b94b4f87562fda5a2d0bf166d16be2d786c2966b032c87248ab819622aa1acc34d06b22c724b9c97306c6333c0cf8d0c8b13107c24285750d2616140ad90990e921622580c0af08d925ce1b1897319a2067c6874aed83aa415c94649d98186017a4b9c97313e6067c16f833717e9)) (q (ReplayFast.packedGroup 6 0x166e32387588a7f23bc29d452f97062e6a27ecb270e122cb2233c82506f22462232cc8d19261c2464a44118b0a218442588c725f6119a1d5cef502ce3ada1b8c6591d610db632b865b19f90d860548eb086af168498f434d830e2a2a1a3cba119b20b8e0b882e2868b184c5204331890a2afa183c7331edd0b66245852f0e4a0b6216fc37d1ce10b6634883e30a7d0b3e34e8487015e3692166c61308090b061c8914301ae46620cbc577204d00360cb800c8337137c299872f1ee5062603791f88273070c111407b9ede277476f400d833e06240068337001a0cac03d8b7102720db45c5833100f604e400682c11ff22ecc291819b05be28ec5da8b930e92404c309907317550b06198807b027200341d58bb90fd628e4464887d21720b7c5d59073176907b66988ea082af1c848789019251904e60c4813900f60d345c941398312003419b807b001a04e47fc8bb30ae20cc45dd819b14760b044a2894316e20b7c5da86af0f861eb47a287c518222eb45d886f7097e0b745d54139859e0624166819b00f6003451d8bb917162e4c0f6807b06621c8c1a28bb3128a250c00682d305be2ddc5da82d9060e04e40ab8bad1b5241cc0818bb1175602b485c884913d50c1e006807b06621c8c1a28bb3024e14d40aa42d9801a01ec1988723068a2ecc093853506c21d140ad857701062eac85c8613114e22a452088230fba1c041a487651cb23ca4112864d19de09ca167c32b00190b360c482c180f600345c082c703db0cdc5b841ab8106499a0abc4bd1da64a6204dc4d512e501ee0cf807b001a07b4195809b066e055c1698bd282af06ac6d381570a9e44e41af80c901360cc42c282cd1ff20b043a48d6b119a0b641698bf912ba25645fa8f37021613242b88bef226a2fca166c357059e0b061698bd88357026c0cd82d30581026e09d809b102a369c064815f059a0d340d542cd81360b346d3854f22720d7c19883ab12d625b419b8ee50eee30b45c38ae0859b369c0af80c90276205416689951326308a166cda70a9e44e41af80c906621e0c1d582cd1ad6232443e8337059e3fe467d870121b6148c7d4906712e50b3e1988d6b119221f41678bfd05be42e468c906719e50b3e19887210aee21542fd8701209625cc5fa9067217233c2166cda702be032409d88150357268c4d08c22829721f485c409b81360d34166409b9c3609ec19885850336239447588e911ce296c52f815b0e9235ac46388c9204221f41a3834905e20bd40a58d991ff228a426485230ae2218480990db0c72026c2de860903561ffc54187e1100e181c174414b866235ac46387dd0276052c60c8535024e1c0429c81551c82412c0208db883db003418381ec859b066c52f41ed80f6003419581ec857701bc0658e05130907b60cd83310f0604ec1d58371074207b42488c0b130230fc52a89170e922054629818122e222e48148523066e07348098bc91a6238ea0f6c19b059a0cdc1d5878307420cc41b8813b0302032c0378fbd02ae45c440a82cf0576231c163895917b207b45f98bf9122e1d249268bf51bde2fba166c2c705810aee3908d6b24be216c64e868f1d16326203dc19f00f6003415d819b26660b34999873100de0e74545832b14b6104452f42bb82760cc45038a0903362a3440a8da70192153c2af815f20523b946898571066e2ffc16f8d1b1e6e20b48328db50576342a166c89f059a2a1a208c3310e46239c09d83451452352c1e9cfbd0a9e36ca1b3cdbf24590d6633c909080f7067c03d800d060f0cdc122917e859b0b7c160c337148d01ee006832b00f50aee16e8cf484573eec08f900c80f7067c1158337033e479c0cf807b18720b1c5e9407b80f625dc0cf83310576056c1a683ab0e460b044b58c0b0eee2b845578745068a2a0461682f10a6a049c33f42c186621c8c7488977033e0b046e78f75059a2f246298c4f18a20d1416e8c59189a1eb44f782f3861a3eea16ec5230c260f0c240883a859b1c8c1638bf5068a0bfc5fe42c1833e0b040938fbb1ff214d41b08331058e260462c8c4d112a42e47208b53114d0b0629a813b024e05547dd91e5102a25640f68ee51c8215e418383031e52434c13c407b866e067c03d42bb866e067c61f82c717b108ae1d58ca30d360e841a683371c1208a67a58f1c82df075418b41218e9a08bc1a4407b85ba295416682c7148d00361d583db033e2d3c15d9319162e04841ab815b00f60d9c3a483311ad6231c8108349045608a41a388c910fa1f7417c891d12422d3c15d80c90e42161458182d905e60bd46e982d30496093456084111b1e2cdc29690db0e7a16f4302859b11461c34264857102de046c006813707ce13f215dc33100f61c840908357033e2bbc6b98b1680f7048416c812100f6067c1d58b5f16b24ae41cc82c080f7048416c819f02420d5c5a7807b16be2d645818b1706c20b04064839d113e1abc15d8b5d1eae089443f85771bbe376c76b882d08ca214a160c2c115dd0486828807b833e0cc41e9807b25622a9203dc3d3024201ec98c835880f70f4c03d87830756048436587bd06621c842c28b03162e0d340ad87491ad6356416f82cf118e23245ae8ac115de21f493c8ff51bee2cfc59b8575010a2184829841f168d0f4e1d588d68243067c1d588d707b6048498c8aef058e0ca45604121833e) (ReplayFast.packedGroup 6 0x432073c0e705250d2e2e0802f1f6d0bae1258eac85cf00344df42a1877a0efc23b4293852639b20a9c5cf02a50a4e0778eac851b0064879427184da179a073c0f901ce3b6212ecd9f04ba355a12fc25f01f2281c729425f940e38a2128ce791d56135475a4219995a12046624153a00e103a04dcf091e6209447544069832a2d7a01ac67d1935000e0348035041e01a4001862d00d2000c01a815301363b7c1938b78813700d400180691eda054c7b7809b0d9e0a3c10c82a118aa0cd4129c19915e108660348003006a0ed40a9c62d001a3db47b786cf0136054c10c8c47051a0a3c7ac86491dbd086675b8245001a3db47b786cf01362f9413d82a31dbe039c1758809110225ec7b4820d0c66395c21987c50f85054e0068f6d1706138a04dcf6d1ede1b3c00686f30dee3b9c5c18edf051e3adc07382eb101620243e088810136395c0a9843310a5026e20685f0806b00d4199809a841300340f182a305422c147ac8c9106d60de41498ba281373c3c7b6825f000601a45c380351e1e08241d28f68806b3c3c7b6825f001a09e427140039eda01a400186cb006a1b5c4be8f68806b000c3658f3f1eda01a4787825304e21b6436b8f651ed2085c557820720be395a001c069006a083c01a81f90e623db479f800d00d23c3c12985c70006026c7b7400385060b9c4058807111e2a0c001409b842a07e472b809b065a0bdc76f40979016223c37e40359eda3cfc10c834b04ea18d453b8aaf1ec2171475b80970d1a10f401a82c914f908663988f6d1e7e01a4787825304e22abc10382091cae3da410c83b48e6300341a5827509c51b360ce8a6e8cc30a84398465f9a62063c4a140378bf20a9401b462d854a07ca1d2c3a5076917c6109862c860f0df466e4069860e0ccc0344307801a3c947b6806903f217c47b486d71d6e0994271827904ea086c1748edf001a395c4a28306813700347b68f3f069618d404d45f1801a3db475b826500d2138c10e8278898b197c2c98660893f3f840f44439893e3f92207c61d0f45102e2b1809f0d8d0fd60cc8a2081c7025407191eb01560fcc21984c4875b1d3c8b4429398f6338a0fdc19d11ad07860068a5280d33c940348f691d6e2afc1018292811b0a1c14483071dbd01a679280690119026e075920c811b3db4046862f0136395c82f840b1eca3d8436c843908aa2fc204dc62f07e63db45c1808d155e003404d8a111ede1b3c4a2409b809a3db47878271005e219c3f387ed1fa21f3c0f4806b03b63dbc07e8edf0bde1e647b2408d83f608047878e5706160c2477a8f710c5e102c2078f6109ca026a034c6cb1eda02347b486fb0de617a410180691d6e099455782750d9a1e1476f4069811a3da41018f6d0b761bec3658e57052601a40709233097a33bc7b092d316ed01a6365808d1ed21bec1018e57009a11fc7b685bb1bee37ec0068eb701e600b41328a4b148e39d4177856b0a520fd4405858f0f821f3443881e110ba01a217dc3ad1ec10a4e7b68f0f04be2e1a046cf6d001a17c45c18aaf05f6395c04685ef0dce3a047b28f61087209a476f8b870fc20a4c53a808317de066455d42939eda2e0c5c3803f1f820cd41494b8784f22aba046cf6d17062abc365800d0dee3dbc2068ee91dbe023401f827885f72e0c365804d128a3dbc3738f6501fa0bbc405888f10ce3c3c3f082fb1d6d2e0e1328eb68be307ec048cf0f06120eaa02ac09100aa17c25bbc0311ce92d4e0ce8a6c969f06745384b458a9e30c255fc30902ce3bd2072c0e51cda03a47144a57814a295a545c54d2141196e2a790c08953196c1b0429d801a335a14bc00d18890a4e0068be3033a29120f9c5f9095207ca02ec42700b90a461498f5d07fa3942078c29101e10a4e1fb83f91ca90a461498ecf05223b52149c29d052e3c4a078ced71e3a0a4c79840e581ca03c4719497f85521ad2047c0190022023a302c97f0c091e0650387809427091411e4a118baa3f3a28dc58d0a3526268088182878f26241e34a0781fa03cc75647e18bde1f82474c8e91ca603bc71949dd808e11624c2c1bb1aad1e0671480f90f0125f610e897b8baa3f6a316c5d50c5925b61018e4292d737cc6f284d51b1125160f482891f95250e735828305023b7248cc9191c7a083478549198412081c72a48fb91f6081c0fd8e42874b0a841d248e981fa03ac76c42fb87e620dc3e68beb01ea3d842038f6485d3039c6c5408d80a60232134c6d901de0a1c17d82e91fb247ea0a8c15104d1239610e862e91470abc295415382a607a431985c51e4a3da47b085f50426101c9714889813a14ea42dc2171e49214e21e8f61080e33ba095c6db0225000e09580031f15214613e8f248203395c7b092d30201212637190aa820300c42df81db111248da046c101011918b62fa862c907717bc10f8c088fff091410547eb8c22284a3f0c5d50c591f0e7b68279087a1f0a3e2c43b087a3d942048f608f8733bc7b045ed98d631140ea8be280a317b402881de8f3311cc6ae477ba3ce2f8c66b82cb18891dde65d8ccd078632b23acc39d0d5e31ea398c4a908dd1cbe9698f688cff01ec1a4464b850e3c92310cca319060dd462d407b84fa0a04141807a8c13190c7ff8605a036090a2d0c5a119b517ee3848c6286db0db468c897d1a0116865088cba86db0db461786551855))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cfa01bc02d000600cc3f98033042602440068b7a806700b40fc8e5700063c9402680331ed2088c2f48037013a477c13688010866112c13d82fa806f003479f827d1c6a077a019ce571e4a0134001802d03f20244006802f1ede17ac14481df048a222410e8d86805f18f42f784730d861e64159840f16f500b60488e57001a3b7c075802f1ed200b47b286db020e29b2016c02f1ed2395c76f80eb009607e4048800d000600b47b786d1051e040466b82ed0bb2112c4058807111e1f541c78f3f0132062c05a402d815600bc7b48e571dbe03ac02581f9001a37e400180f5054a00dc73383c708ba11c475b824504da00b43e58f0f051600cc7ac87ed0642102c53d87cf08de113407191eb001e12d486992d281eb17e4001863d01d6012c0fc8f3f012e0a042ed87c308ba1afc2e086c2815700bc7b48e571dbe03ac02581f9001a000c79289db050e044c09585e90da23d940ef8f6f048a17c4855402f9dbe07e40488e57001a03d47b7828f016e084c04b802f1eca1b4c1048c46805f3c3c01780eb0096003475b8e01012a3fa43e5880b101211743e687d10bce491405540b79dbe3dbc14780030b9e395c075804b012200346fe8df91e4a0a7c2f587f71fa2077c3e787d7100e091417684390c863914343857d1d6e02544cf80b70332008c348874f19b903d607a885a812f3c3c075800d1e7e361c140920d05ca164c04b40f58bde000c31e85cf1cae3b7c075804b03f20a1c07e82a103b606cc07a85b7079216543a88f99047a3e9c24086be83b717bc001863d001a3cfc0ed82451b0e0f240d7840c83b70a1c0ef8597241903f62f780030b9e395c37e862681eb0034001824504da077c1728eb71e1e1644948880a8123395c07a8207012103d60ed80fd01ea0ab476f40f583b6094c36580fd1cae003400180eb01ea3dbc147832d05da202c403888f0f9a1f541418f6902020abc787873104150abe1368a768507012c00186ed1eca118c05b80951d6d03d6075804b0d96003400186e30dbe3d947b483fd01ea1f3c40682ed05de0a0412291c71e7d076e72b87c505063dbc07e81db03f2094c3658e57001a000c3198f69055e1742141c1db05ee03f20edc1f904a61b2c07e8e57001a3b7c07582171ed2076c7b7828f05da202c447820f1e1e00cc75b41db9dbe03ac10b8f6903f21b2c00680030dc63d941fe81db1e7e3adc8f587cf101a0bbc12291c683b73b7c07582171ed2000c3718f6507fa07e4365800d05020bb440587cd03b600bc1078f0e84a703f412982ad04a6395c3148f69041a03f400680031dbe03ac1418f6f0da204041478a4905da1764405888f065a0e3c2258106871f1f84001432d9e7e0abe0878eb6850703ac025820d001a000c31e85f90c5a0abc1c78f3f0132198400680030bb6103c75b86ff08ba1f22129c0fd0b72395c3148f6901f6000c17b8f6f0da20834006832d04a60a0c2e8cf3f06733bec2e8824506963c3a129cc550672094a196c20d001a09ec15182ed1016083c4478f0f1b0e082a17bc32d05ed16e672b86291ed2083407e800d1dbe03ac3c28f6f0bc61b44080828f05da202c403888710da16e47b283fd08c61a7c91b45b981d60834006828f0da20bb4405888f0006176422585b90fc3190c8ef86870ffe3c3a2dcc20f0b711e1672b8edf0c5203f4001863d0f0a0e3e2fc827b05160a04360838f1eb11e162fc80030c7a03ac0258f69041a00343c286c30d8211743e183c71d6e09143e5c0950f93372c7f447c3801a3cfc04c80b70faa201c71a82e48f0b3da4106800d054a083c330cd871e1e407410546298006173c07e85f50c5218ce10b80fc8b73003479f8d8719f10e3e79f838f0cc103f62dc86cb1e4a395c006820101fa3dbc14481e91fa2201c07d82ec81fb3c9472b85b90c663da410086cb009a003400186e31eca03f41fe81131dbe1a343e546338402003400186df0dda3dbc24f8f648b730ccc7928e57001a000c10086331ede0a242f581e90ff221bc3c28f690da2251437f85b90bb24b4c91b47858402013400680030b9e1f2437fc7c3000518ce79283330dfe395c3198f690bd21a343c247cb85de485407a47858402013400687850f93077c3e2c0f31d6d1e163c2800283bf3f9c0ef46338402013400680030c6634f47b283f301fa1a3407a87cf101a0b943c2c27b0d791bfe72b8201001a000c76f80eb050e1e147b485cf0dfe3dbc0f48fd1100e0b943e1ce3504e238023c2c2871cae03ac100800d09561fdc7e887cf100e0b94398c2451cae3adc70091eb14ee4b4a37fcd7b00051bf61f9828701d608040068003080e179c7b087c90f961f3c0188fd1106a203494f82e50b2209140e084330b2903d607a8eb6893f03f4144849e8d7b09f47ce8f3e8d1b09142888e348c933adc079800d04f60aac0d48e351fcd18ce31e84730bde453c35f45f18866112c17d449f8da6127a2f3c3f3080e076c0188f6088730a1c0068f3f1c6a10e2156c2ad07690e9614883a48ba309b477d45c58b3a17122e3c5050ba117162d3868a855f17e499182af1fd5086610c8495090632a22e0c5f903621af4451440d8bb610342db452b801a2912240c6bd00de06cc4bf4477807e0432205c58b0f3e102a207c63d035e176c295440da45a1d421d2cf631ca60fec7ad436b8ea61bfc7c942938436) (ReplayFast.packedGroup 6 0xe448004253833219fc129882b16322d945b087210fe60c9c5828af10ad616040ad8749104a231c464887d103a0ccc56190b9111a2ce427a8861083a396c5a4853d168215f434093288fe72bc45b28add16321fb60ad83511a6519fe0cc867e8337132c17e819a8cff094c33f87ed064e1fcc35e8b690a522c2c2b588090b1e21d443e928d06662b22404c48f09362d3481f8b428fe71fcc0ce8a2f0a520ccc40447f38ad60b2c3f991230e920df484c91e3119a38ac41a852910ae46ac23f848f105d20d61998ac4905f20bc93c8b3b22fa2cca417cabb207e2af23ffc47f02111fb633f82c515c61fb419387fe901b26745644809833a28bc50e8a1702af0e0c0ab47ffa24619fc2b587f301561d241be8adf159a478c42b88c515a611fc2478085216e2b5a3f9d1230d262c6c57c85290706446c247849b09422c4c5888fdd161d1f9e47e8491071a15ac193833311722ac47a581cd0c1e39cc783910c8cff2bcc57b852906662ac41938ae5251a229c3fd882515cd094e129891504a61ed40cc8327160a2d9457887e70e8642cc46390210cfe2c62129c2530f6a0ed4199838d0596066456342538f6a0c9c1da833306be0e341658fb10fe6094c92c47f3918e40840cc8ab50cff056c1aa867e8fdb28641688aca84a71a4c12947e796ca0e0c57847e1828a2f5211ec57d10fe3dec11e4105884e12c4063903d02c2057c0828028847b08f411d809f08b2167c0088dd907b91f5e3eb84a1190d1f5e247849b19163f7464446b18d623a2a3e9cc5d066e42e45eb47d188fe12244da8ad08be344e41af9319196226b46438cb51b5a2b443a485f08f9b151c0954573a35615ca279c56b0b02089c3a4837d02b635cc10984f30e42209c8108cb11c56219446391f3083a1e2c7108cc88cc32ee40c286608f1f0df43a4878f260e1a3c7458d088f970cd42f747c983322c745848af50d1a1d243928c032042231c983878f16961a3c0ce8e8b14611f1633c84bd0cb50b0635882c08f8745ac5ad4799801a270a3c2c00d18d51d4625f86bb249d1cc65068b168e3f00345d441a18342298238ac48919911bfe0ce8199143d09ce0e682728dfb47cc24a8b251646032c92146bf833221da35ec199033a28ca35dc4bf1e291a7e122869f05f606748918d73071a287446988d1145e0de441280b7032e231c1c487dd1bfe289234fd1231ae60e3434688fd09222bcc4b281971fbe22e446383890fba37fc575468d86f20df45724661866a2d72324c00d174118ce3fd8de722dd18b65c58185160518a60068c8e8bf7244c4fb45f188fe230a2f7c19916d517ae0068b2a8bcf324c23292c7190d174e7d98a9e8ba30cd42e3c18b23b515ce591857316411706307833c8b730b1416b8bc68b2f147c92a4595836643bc4484593a4ba06fa2c8c54f0a0e2c022b9c19d0b1e28842478fdd164914860cc85208adb06644fc452183162a6224fc90d033a0f6c6678d9b144112060ce8a2088e314cc238447382b61d142bb89f488e302144a48625083604e2237c4a10c1a4432231c16720b1113665990b917d110e61478bdc881f0cac5c4440b8e46102a206c19d03b9102e14f8a2887eb07ec1fa417f873a05fc0c085610a3240ea1e8ceff18310f260ce8a5883af1c8c0eb831c878f15a46d8848f1a850e3e0c585d287170dd446043898e021c247be8362869704a4196c5331d4d0bde3d8839321fa0bdc19643398ae63fb2196c71f053e0d8a17dc33300b50bde357839316c60bbe3d886af21f20e4c87e86b50a9a171a074c53307a100de1e18521014e00dc91080e91a4a2112172c74502b6218a16fc1bb1a4d0ace0068ce4855f003467042ad801a2e9a14fc7090ade43d481a918281332e3c04c428399a632cc6658ad5197d094e3c5878d0e861d243928c6084271d241a4420b8e4a0e2a104c6bb2325081e52c928d1489077e0068b9e83bb003452e41db801a298a0acc52d208104ae586882515f5044e0ac8b90821f17ec01941018e920b7a07bc0fb01da03dc71240fd961a0de457d409981322dfc6394099905e026207ac74906f240c2075c5832469038e1958a58816f45c46dd40b58d1e0b02055c749123502666bf8b88812f1c8c38a404b8192040a01bc56d0fa500ce2b791d2805f15bc384852303b900b624d8a648007395c07d802d0122395c006803300063c941588f6f005e3da410686d117c900be0168003006e3c92001c033005a024472b800d000608045f2802f1ed21b447b786490d7a2f1a017c091001a00b472b82010066000c0178f65093e35ec7b7402f800600345228be3005e3dbc0c5828916de03245e34033805a024472b800d00063b7c025803301323da41068be50da23dbc31e862d0bf23cfc04b82810bb62f1c2e08eb71c6a1afc22e87ca813300cc01680378712000a019ce571dbe012c016800d1e4a080414380331ed212ac2f487f703be1f3c39840339cae3c94100802d000635ec05b402d9cae03ec01681f91cae003400180331eca02647b486db006e0ce401b80331eca02647b486db03f2395c006820f1e1e361c1a54099842e00de0198f65005a07e472b800d1e4a127c7b7868d006e1ccc79f4037809a003413e82e503be201c2cb8a831afa3ada019c02d03f2024400680030066435c7b780371ed21b4466b8a6d1d6e062c0878ba322da)) (q (ReplayFast.packedGroup 6 0x28840d08afb03ae2ba40bfc0c902fd075e006815b033a28843a2856b18060dd441388231bd638ac45b8c190e0213f474891ed23e62c920d0c041001a2cb458684e3165e06745108351012202341cc8ae9044e068459392f109c62c34574822707362444486931b104223b445c8e910dd2469459292a11e6906861cd8351181a059c4768e9882df0aec470412ba0b23192048c1990122023400680410ad62c345968b310a521d24390816f07ea04ac358931909922c9407e87cd164e230c38c848323d904ae020800d161a1d24271835102b602342b5858107ea1ac498c80c9164a04ac07e87cd218e231c4618b2116464084430847f1b1e15f433a8349083a1184228824714ee3b320b7c041001a2cc40488b2f001a01042718b0d06a21d240ad856b07ea4c6409580fd118e40843ee8349049a4492048c199011a003402084e315d22c3459881d70e920df481088c70f1647dc3478b251d160fd2046c08d012201040b78199001a1204064800d121a1d1c667416f833205ba0c7c54f1f1d05be02087bd011a024400684e30ad62cac5868b2d16620d4424087490e42000c0429319164203f48f141659046075a048c09100820cea048c08d033201040069319090102360208199001a138c59582c515d101061998041012238b40cc8041012202340c780939e3614041c8816514d10236020808d01264b7c33186bc812702340208091012604b40cc8b6b125a24bc1ca87b10f4904b62cf81cf0ce62ef2046c199012201040b787b313de1c6429283630e020c9c0968783033a1bfc517815b0e9236140b4808c831f024c4fb416f825a024c2fd412d833205bc1c6835f064e010433180930ad62c745848ac70e4a07541d98b670a52421442b8405119211fc300881d0df20c5c18e818f05e204b46098f1682df0c9c0208663012606647a58b1d16122bd4563868d03aa3c740b58e8e8123010404882fb012646742fd4091812601040f780910126010412c87b325be198c11481a102dd09668c685ee8123024c020809103df2b8433186be8123010412c86630f6606640f78af301222c6a12cc32701261f24020422986a2024452b8eb682df05bc11487b325be2c7c0488af684532c7457a8b6b0f6202420f7c8770e42067437f87ed143502461a8822701223cfc12c823a82df2b8496f8ae282671c1c381869681270104099809303320104099850102de2c7c58d86ff035a21544f9416f82660ccc19383550e8a01041c88501033a05bc8858897053e1c041b181ad0d7a2874468869f08ce02dc1e382f1039a04a418841ad872245542c8914682df0e4402083b5033a0c9c28081ef125228bc0b2c0b70192073428a8108826701048c68199064e0ccc2b5858104522c7c483890515ce2ad458d8af90e86215429483832166075458a9013118e2324466860b0c26181c3ee887d103a2c3c83c92b502de1c0438184f5026606b4725881716221f1c210865110ca05948924229864e0ccc0ad83550e8a08a4294808d87160ecc1c6809124ca01ec792808d1e7d0e2e8858f4b06322bdc585867f15910c66346878920263c74463820320422ac413e821284531d141aa815b0ad62da458381ef15e60df441288c720421f741098765044a193413a41ef86aa2da434f91a681e320c432f404184a60e548e48041122a06740208253064e2c14078819916322494516892716c20d548aa9147235a1c8c02585070a9e0a7c44d8b5081e30104193833304a60e540cc8b0516322b0c578835503aa0dd41144041833a010202dc1e7054a3d0a020c1990666094c02d83270ad632e40208a2f143a285c60b8a26808332e40378395239203248aa91471e36012c8d681090a0e14640a1854f0ac2018401f803d008201f423f84e10f5627cc18c85dd1ce621d45628ac720f62ae202dc33304a6016c19380f1143e2c6c57c872307161f9a078c333072a03c40f78d3122ae050c97240f1872a47240788a311436287450b83550cff0dd454240f1872a472407885290cfe2acc47a88f7158e1c8c8d683550e8a0d7444b8389157519fe1ca91c90cfe0b2c57a467f8c1e14a41aa835d148219fc39182cb0fcd19fe480890315fa0fc61c491ac81e32bcc1658ac480b715ac07883270666016c33f8a2f0e462872078c25301e20ccc573838b85962ad2078c32706660e5447691c91e960f1c0788ab315620e2c56343c796da21da078c35107e214a41e380f114390f1e294928d114e22a440c87dd1b622bd41ba932502dd03c65728b0901e20f1c0658afe87e32bcc5b3838b160d094e0cc825285cb15dc17242a185420fc20ebc74918d904de09b81d683f703840fd41ab8a6e06aa2dac39b0fc1077e1b181de8a0316d4280480d872236ba03ac39700e920261028e7480c7129403147ff8a023cda29ec0d700de42ea129c53d16ca094c2b58b610a521c8441580c9263204245828b1908fe201229ec19d0a791fce896853b1d1114f619382530a7a15ac3f987ff16d228cc8858333101220323ffc3330ffe28bc50e8a1f142e03d629480f48fff448c1c880c9228e45542a785070ffe14a4084847f221a163c3078871156a440c55947ff8192448c4958b0716361ffc580874906f2149446147f38fe60bec51947f38ad6448c199867f80b6285c517860f221a123c25091b7144e2a8c511453d84a6) (ReplayFast.packedGroup 6 0x11fc253848f005a021c533802901a23e9a058c041066e04ac12c819b008200340588115024e04444b940b18256038c12c8529033615ac00682e5071a25cc0dc802d0b1e21d443e80b1251a0f22058c00d17d202c41ae8bde805b129c016438d83360034269819d02d729c452c8355081504ae02080e30a6e09640cd813b0ad6003440a8fbb010609cc19b8115024e048c08e832b061a01bc4b98c0d025605ac4e2802905e604f40eb818f26661ef20b5c13b04e601bc04188150a6e05ac300860f12a240340148419082e04f425d90d120a905ae09d827300de3eec08a8083102a14dc1e3933303ae0bcc4bc82cb12a104ae2b5800d055e2fa46658c1718e1038e020833701c504466068b4e81c709642b58529001a066c08892830b1e21d443e80e28223010419b80410276205412c838d022a049c4b9811d0246066c2b5800d0c5e04440b582e5078e04ac58289c5138e1c8c0148969221a04f438083c5031d04ae020800d0ad6066c12c838d022a049c4b981110c5e05ac17283c726660fd40958701222e25a430c872310e63f0c632412b82220f1c3a78bc5247a4434391812a87eb00342dc84e2878f1ef49088dad031e1c044b4416b8f7e3da40b58ec281c7066c020800d033a076c52290b901c50e36020833707190f1623f81fd019606040bd879b0abe11e21c6c25903360034088862f0717301c77741118222498c65742598336003412c86cc86cf1cac3938f930e9e45a45e2879706cd0df60cd8349801a1b3218bca73104a296212cc00d0336096466f80412666312419b82cb17cd0bce014900d13b1096612c819b008215ac00687bd19be339c3a482e518de4844392837923c632c4179818e85cb0cac020427381964cfa12cc041033600340bf87bf000602040418cdf19621fac970424d872202da114c87110ea1fec43e88251a46301485c8cf683df05ac76441d78b1a34c45aa902c834305a40b58e7e83370cd4020412b8256319a0c4c57d1156142481e417f86aa0aca07ec00d19a60d5464640b1801a485a046c00d18ba0d5463840418082003404692608123487c188408d8332010400683f502fe01040068911121a03f404680910bd619dc45a87f5113e1eb44f98b23025a27bc38087110ace383459084bf0ded024607e817f0e9e01040068b2d0a5202c457d856b012221d443e928d156e0624593857b1882132c04681c3008200342c6849f0c1209ba0c4c041001a02340bf80b115f62cb4294856b012221d443e928d156e49e4591887301fa02340e18041001a127c13c808d038618644238041001a19340c48b21010a09bc7ce8102831336340b38d9082ff010400683f50082003459781d70e8a02c457d80fd02b602342b58189165a14a47488b2502fe2ba41238b231e9a120c863887112c213c482d8438831301040068b2f06aa1d145968529011a15ac595809110e621d43ee887d0eca4a343268fd3156d03f60cc8189016201042b5800d165a2cc488585290e9203f41fa8f77118506260cc804101620624046800d15f6096433b8fd30fd106260cc818900821ee40ad80b10ad616040068b2d165e2bec598910b0a521d141aa882501fa09346fb88c711860324430847f03423b7c20e85eb08c248ac5924189833207ba058c0410162003493040b184520514046819b07361cb47e680b11a7611f42a7818881630664020800d07ea00340208b2d0a5215ac114819b25722cac048887120b624441cd81450e5a3f343a7800b0f560bf404682730e021c5c3b7877121aa2c940588719164d02c60068041165a14a42b5809110ea21f4439861910e2416c574890f12161eac347815b0992136c26b811b022e0f041728b23078a2e5c27690c710f202c405987350e961d348a042e59da21162139c39b0e5a1d3c3d5868f028a2f145918181015a032c8b08b24833708a40468041001a09cc0cd83970a0206644868ad9016d066e11482730332056c0a2808d008216342b58581001a24344888b2d16622ba429488570e421d2487488c7119a0fd471586fd1642066c59384c910c2107472d8b251e9a17f4591427384520234020856b001a1ef41398d3b031e2f3c380819916462cb45988b2b0e423d02139c041033209662b5800d165a2cc45958ae90a524b740484229833208a2123ca75079626a2114c08d008200345968b2f161a14a43a2835502b608a41cc8d3b0f722cc42af8df7048e09343e2882d1646431c592424d801a0fd2123c00d165a14a42b58b2b012221c43fd909b25ae2c92114c041001a2cbc58681d7121a07bc3fe824704521c4c38d8e0d2635091e020800d165a14a45868911121a2c8c0ce8a21048e3d347488b24848f02341aa87450ad621cc3ee87650c9a0e6c0a28815263622e4363827284530234020800d1c9626a41fa41ef801a01045748b2f161a075c0ad83550e8a2cb4294808d0ad616043dc8b311bee215c390847f21d20fd446388cd0fba21847158765083a10dc048864d164617ac8e289a883af01040068b2d0a5202342b5858109fa2c9c60c84c907ea22dc45f82e51c564174048858f09ae17ac21a83c114ea2c8a0d0c00d15f62c343a2856b0e4a03f463e91e3164611ec59040919f8615ca046c19901220234006804109c62c341a881a10f5a1fd49738b228343003402084e3161a02440468b2f033a))) (q (q (ReplayFast.packedGroup 6 0x25604a80b1802a066c020813b001a11940ee8c8d190e032c2b3817b1912153c2ad80b0812b00342b5819b002a023661e8c93190e4c54645403b8bce3242016c49523e100560ce8095011a010409381b9066e3fe4269803b0a520054016815b033615ac0068a7114ca29141aa874505ca02cc52c87010a721c8c825854b01c6220c53390c709063d346f48875081221f44ef8d3681c7296453887450b021ee453983171bee0de446391790fba46c44304095833a0b9404a808d002a00b40ad819b0ad6003451480e314ca00ec00a819b001a2964391802d008215ac19b8a45022e227c3d68a5303aa3434782816907021c048224117801a296439184c911b6237c294815b0ad6160453983170e920de446388c910c245e4809861910fa20742108423086a182c3039079026e13643828111822e3782071c4c90b0212e42be86750fea29cc18b8749118e218420e8456812b067401d8041002a0cac04a408d833a0234020832b033600541a485290ad600340ed8a5914ca12542c78875066e21f485c8a44811b0104046832b0336005429a81270692134c72c8701033a02ce0cd8041001a296491887232589023600a802d0336023401d80b3033a00340ed8a2914ca038c1e185670f5a1c0484083811e0a3d82071c00d03b628a453289a714e102ce01d808d033600342cb801505ca36b40ce856b001a076c5398a5914ca1254402408d802a00b401d82e5011a1fd40ce8095833600340b5408d8076066c0068597002a00b4020808d08060cdc0ce800d03b629cc52982cd14890236006819b05ca15ac2cb8015011a163c43887fb033a0c5a046d289251500ee1be801580820054967803a80f33eec08f8083097e329409d91e50a6a2054071403b808204ec00a91e50a6a132c04a8529102a00b40cd858d0ad6003419b832b1ff2049c0aa8071007601e47ea854f24223ef44bb8e9106be075c10c858f10e2208c0468e41205206bc0d98b7a811b0034178830325ea39cc5f44079824e3fe419b8535001a15e461d8e591dca1c044d68951068a274200ac041002a04ec13980831f7614dc01684bf012a20540cd856b001a0cac940812300f21f6c80685a5136a262c4d883df0e46120c966841480f3010400a8fbb061a0cac08a8095005a066c0068433037e303403c89d10cea1fd482a921080f332943ff80d4802b0254016819b008200341728079036a169400a81af131626e44d683dd0e46044404680b3136204542b38701062102363fa808c822300344dc895313a1023625e800d131648444ea854f0abe0de456784510cea274203cc0950a52010409d8815005a056c0cd856b001a04ac0b1933312ee3a4403c81150246047445c802906be030c09e808d0222164c0df8cc3188603f4669858f0e8a21c4863896110460a6c6bb4111801a3034088408d8a9e1eb489f818f09c60c3c7004079805a01040b18e9102560b9404a8529033615ac006833703ae08648d7887110ea208c43e8079011a31a465590b917c101e6748897702762054006806100f240a496d88b902be39041af817b05e202b497a82830f5a06847b2408d80820cdc01681631d224ccc09582e5012a14a4070819b0ad6003486281d7043246bc43a887d02ea0d5478282ff001a11340464175801a15ac0eb82190d9605d43d68ef5210222ec72b8f651ec2343408d86e71dee16fc1e1880883af329c6338bdf02fe32da0b1c12b05ca0254294804102762054016819b0ad600349088dad0a9e157c2b0815f02c640a40eb8115024622e41af83a1105a17c43e8820722f2416466a41d78082066c17292110abe003404a8dad0a5200b42b583371a8e075c1038219235e21c43fd822918d2209466a4229801a36b42b58219221e1c0429491af12a608ac7828cfb04520232115c00d043214a48d78873108e0be46d6856b221e1c040ad817519f64154271864d237202a47114207994e319c65b8cc1091220120ebc0cb1b9104ae1728041005a066c2198dcf037e04ac74887f503363c1404a8041066e05d62b5800d02ea31c46598be9199605fe39192f882eb00343a28953021e1c8c289412b8ffe04ec25e881524220aec0af8174822332fc82c8cb281c7245c568822b05e6252419081d6812b010404a802d097e32940cd800d13962b4406ac0831f7614dc09d8815066e048c08e832b03ae0bca04ac041005a066c04a853502b604ec006833706563fe40938be71396273c637817f0566055444a874525b6390456882f115023122059c9ad20b226c204ac19b001a025406a8cb119a2416465e409585ca066c0068597008200b40ad856b139227346588cd118de132408d811701aa32f424a91af0ace0f0c438887310ea416c3fd8847107a209467393331d22312466483e3217e431c4f58fab07fe178c34c874b012a02cc94b40d58336003465889cb008200b409d87ff097a373c62484e31e0a3544279822719ce3cd4748871481a31efc00140b18ac20412016c19b001a04ac5a98041066e0104058811d0246096409580e30a52066c2b5800d033a00b4172858f052a081a016c8dd091e00b40688a6701aa3e9a058c259008202c409580e3033615ac006833705ca067429b8529027623745228a59040e183c39188a7221a1fec247802d0fe2368c18b8a670afa03441f4842709a2057c3ce917081a3) (ReplayFast.packedGroup 6 0xb2c5ac4147805603d41938335011a26844d18c5f162e46b43919047001e00440e68363208609bc0d688311ce503d619a808d1aea0cd48b7802b011a0cd419380f5072605bc1da8327066a1ec43168355066a1c8c14f8363028e2a945da8531251a22a43ee89f1175a49b47cf8bab00ce2ec20a3c35502b60e4c1bb8ddb030a2d643078a411eaa1c043178e4b028e2cfc19c8b4682df0cd46e340f59b8e0d5407a92ff02de03c41d98f2503aa18b20b7cf590f6205ba07ac0f517160dec61c416fa5fe0b2c5c640f586ee2df2049c391012502c600881cd16ad02ae1b18643035a090a049c093200100ae19980ab0056065480a40ab80560ccc19a9017142d00ae0158e2d064e0cd401581a703ae03d40b7819501562a2454385c114b502ae058818b015505be0ca816f04a6297a07ac327066a03d40ed8749033a2c0c5ac8923123e2d6c1bc88250c1e404c46485250a5a21f440e8719166e2bb40c3834b15de093455241db8dfe2c5a07aca1f143a28bc51680f51455075e01581a7066a075c0ca86bd1519075e35e8b5e834f0cd496f8aaa82df470452f406986f220940988069067902ae51a8a15147e170451e40699192080c47c402b864e02ac04681d7066a05bc19a87c3066a233c0ee895306c6076c0f5833503ba2aac28086cb119e254c1b181db05820e443a2835502b615dc122915d00d20654412858506f2247c5a388c71bb6093481087dd10c200ac0e68213224a18e420f81a71e11076e5468a2b11d6296c473818507a20cf451d87010c26076c53c41dd866a1cc20ebc335011a02ac0eb816f03ba07ae19a82e11055077619a8a5f14562a1c52d88e7151214c41e8928d11521f740c289f1147629fc1c48cce83b70d2c12641d78726384a055c327011a02ac1d98335237607e4555915d072a07540ba816f06aa328c58b8163193d05d60788f24815702340ba83351c2646ec8ae80ab03aa075c0fc8f4b02de3c74164835514bd075e1c1862082eb02340ba416d9d9205b477c41cf80fa040c08684b501bd06fe1848d6482eb05d452a82e118a906f6291832e831f1c84823417f9cd2397426a8e3882eb0b241658a8682df244c5ae416b839a04a4739414b9fde0e0c40890b281570c9c0558bbb176e2a945c08b8b1772233c1c18fef10223f7a055cdc5030a2d6c0558aef02962d720b1cfef070620744648ff282970e1c408904c827b00545fd41379b2e483a08bc5c71719038e0cc8b7105964bfa055c18b1605023619a80150ada038c0c58117033206740558327066a005454f8a15002a0d54294835d154e01e41998c21011a23cc4788a9705de1ec454a80f116e90236199801506aa14a41ae8aa7152e1c8c3a2815b0ad62ab40468379153a230c2418aa10fc607b41d48318825700540cc8a9e822f067408b411d897a4a1433c8a7503861bec70783cb25c5045e19a80150a42066400a856d0316045c0558015142a0c9c00a8a970e4601e408e8a9d11e60d5429485790256373417b8a95048e0ccc54982bf184104ae3a283550ad620941bc88c711861f742448765140200ea046c825119221f485c808c823b06e41e58e4b14ea0c3c549893510fe44b208bc0150a42062c00a856d01561d141aa8079002a15ac0cc85c7064e2a5c04687230a52183c3b1846f1159041605f8108816709e413a81cf037901e60ce807881570cd4055408d86662a4203cc0e3031601e405983350cc60232059c363066a045a03cc3350166041419a818b00f2005408e8db70666066454a82cb152104761b18117802a0c9c409801503322aa454b872312a5041600a85d080f301e4071c335016502ae00a91d880f30cd40c580151b9a0054071807906c6147c1938749002a15ac0cc85c70156448c54b837922f2478c247849b153a174c01d40ab802a15ac0cc85c722de2a540558857046a123c24d803b207e2a7a071c363002a0c9c2b6801503322aa46958a9681670054290408d802a01e60cc8a14807700540cc818b1541005600a800d033602340208ff9007602c42b58c93033a1b2c03c8a5d190e0cac748833718ba322c0bf8bd6811b067405880b3001a01040cd8015011a324c64b87f5113e26644cd8c8d14ba322474880d51916321c23181ea807702340cd800d13aa00ea059c0150336103400a819b001a11940468c97192602c4020856b1d22322c999899b133203541958c8718ba122492d40b1812a00540cd800d192210342b580150336003464985290fae163c43a887d00824ccc4cd899901aa0cac3e98c86812b066c046800d002a325a03cc999192201e452e408d833a00540cd800d13321e0c01d80411ff200ec00a819b008204ec2b5800d133607746468815012a321c04680cb02f6153c2ad855f0ac2057c08290291912159c82c8701022a063c6a390df0f79025606a8fbb0106369c064830d20ca1ef40c7408d9916324c643808d23e64c6419b887518ba052c5eb403b833a00ec04a801503360104006899b03ba369c2a78ee4812b00340cd816f007600540208f3d03b900ee0cd8015001a025464b80150336010401d800d192a07746498c8d22723eec1af8115100500ee00a819b001a00ec4cd80b08077066c0068015008215ac23281dd19263234643803b26321ffc19b856703ad02560cd8015001a05bc64b8095002a066c02080d503b9)) (q (ReplayFast.packedGroup 6 0x198c17183bd00de0efc0128e5f10860aec013866309b9009609a80250a022352012c5b1004a090a09ac027026a08d403c8ff903f504d6013802b03d61ecc71a4027804e1e6412b800d026a0ef403783bf1cbe210c15d80e1004e04ac2e6893c826b067c013812b0b6216ac2d18683034a04d4313800d135e274c4d989c70c1a19543df8f86826b01e409a806e834b009c11a8799034a009c3df8235033e168c2d8868313a626cc86689c6833f009c3cc80791876067a013c22f004e00ac0f585b10b461a2c50289e906b612a2117c02b045d009e00b8027004a007c12980150316252a117c07900de0eec1df85b10b4608ba129c02b00f201bc1dd83bf0b62168c129822f8af208ba129c015005607ac1ad85b10b461a2c0c584a9128104ae501801513c501e60958079001a094a12bc19d046904ae3cc8079825600ac0f5825700f228141ad8a03069e16cc2d1871d0b623dc43d889ff0d0a4942095c02b03d6095c03c8a0506b6280c1b1802f0255095e0068257140601e44e74257801a09d412b827504e50a0e03785b10b56400c55186c084eb01bc1dd83bf0b56168c13a802b03d609dc00a88eb014a09f47d18b95134612b41a88a370c4e3aba13ec02b03d6029400a85b10b4627a44d183511d6e1ecc4ff868706e109de015806f002e16c401383bd004a168c00f88ab0cc61a1c287822884eb00543cc427380f241d212cc00d139e1e6400a825785c624f2129c0150745067e0cf888a848f149c8d44235801a2382117d29d08a612bc342422b9d1207aa114c98304ea07aa10cc27704ae07aa103c4290c7e11420f6c147020507ae0f58219181e081c56d800d09c608a40ca81ed14a108a610382348433081c00a8234840f003499b41ff870a30720f6c333118907ae00689d683bb15a46de419b8336069a0edc29d0cb207660068cba83af10ac5d241a79a6a1b4c36c8f8483371b4436d8f80827f3bf409f81ff185105d61248e7709aa3a720b7c09d047e39842b1416b94ee23620b1c57924ed057663b8c4f02962fba0abc6910821051e0668cfe826b12d469f412b80f22822078c19b16bd024e1c7809281c70a8c1528bbe816b0754452838302ae4c4c4644093869a2ee2025c5f71ac100f644c87aa80570ccc015403b8ae20b72015c03b012600ac01e8663016a25645ec8bff12ba2fe45fd8335158206141938b7117a60cf45f680e3049a01f402540e3807602d45ec802b007a198c0498bff066a2b041938bd317f61c841bc8131104a232440e831b05ea0c743ec88c70c322fe419e860317da180488385bd0e92256c4ab875b17921a4c07183630e1a49b44508d1110d608bc32784210c75038e3808bd30262056c2b8898f0782258c85a84b51a220cc45f940b58076024c01580b51a3e327c19a832718fe45bc88e8b5b0262280c3ec881d1fde315c0d683630a4a03c205ac03b012600ac01e866301c60cd409a8327119e04ac05a8b59160a04c41bc833d104a232440e8203063902d63a4860f028e14c42e0873d080a229c61c87fb08021e1c05a8c78828f1d244918b0306f2209480988c909de149440e888d035a2bba095c03b0126233c015803d0cc628245af8d1b190614c4098928d114e22c440c82310256320c3108e09063904d6015803d012600ec07183350cc6268c6518c9d162e1c8430785310e7a229c45887fb04620c9c62f8131114a30fc095c1ad06c603c608c8c1b0095038e01d8093005600f433183351b8e0c9c0718bbb176a2e2c2e08aa481c700ac3318dc7064e3fc42c3815b1b8a1d246f38633030a232446688a716062d6440e928d15da1cdc85c84e90a4a2bbc3808b371c962cfc2ba833110ca2d1c20e8da08077066c01d80b1866a04da01dc19b066a45bc015803d01260cd4331819b0b8e15ac307818b23ba1c8460a910d0076126c81f812a812700f496f809300f202c419a8de28163024c03c803d1b6e4b7c0158663066a2e34058818501c502c61658aee812700f43d780698e9e3fea01ec02b011a00f40348bd917fa2ffc0ad835518420cd4193809315822f4c5fd8bc31792209446388c920422074109827d012d01a601e808d005601a46508d2101560cd4193809316ba320468e8c590e4a17047f78d19103a23243c740ab811a1982034c03d011a00ac122857701560cd41938093057603d41aa814701e201a44c98c7f1872233c29890e9080a231c300860f0c261f745828c75224a02c432688b9076648ca034c14b00d2315a078cc5b0c4238240788134828f2d7c5818aef0d1a03c40ea813582ea0ecc78e40f5993e328c58b8c5f02c630fa055c08d066a0c9c6e3862d22de02ac0c28069177502ae1aa815b119e15dc48e8921154a2d7c7f8813521f618cc6f387070e0622dc46388c9119a4494810881d062a084c95a815d0c6a0764442845a807b0234015803d12b22f645fe895d184204f48d68011066a07345608cc704f246fc055403d811a00ac07a918d007a051c62c82cb1a31051e01580f5007a4634046814718ae0b2c68b403d872a32e478d914722aa01bc8d685610a32012c0e687ab007a09bc1528e72828f051c01580f5072a0c9c19a808d1e9605bc5818993132a46fc8d6816b06c505be1aa8395231a05bc29883d1034e31546b883751e39069e94688a90fba360c165849113020fc4627416f95de) (ReplayFast.packedGroup 6 0x12f408484bd0526004a103c5ff0359004e009836b0bb612f40b9810c8027081c0098579097a30d41c0907719d10ef6006801519b5081e05e80c3035e0ef402384708027032424084770026124c103844308524b2c1144207890211dc009849302be134406580c9097a06bc2c6838103a2081c2ce85d50dea1bec248829a8927176c0e8836a88ef12f40d780c3017a11dc01444918f361b22240c0bd018606bc0e4847088fb3aa41258f3088f71ee471a44798b1a458c0d78029008e114a238c02908df0c241818e4088d30a7c3794465831606c2231c1b1031607620c8ccdb002a06421a7c463053a02541a74463801a0a7404a855088b70e5c05b4245848a3fda1abc24506ad08be122822e82df09140b741eb848a1fca0b5c24502d5005e00b81ea88af4a8c0f5444d9bea07aa221ca4f03d5047608e81ea86730ce40f5402b805607aa048c09103d504b609681ea847b091411e443988e207aa21ac245186d0c8619081ea82e709140b943ad875a07aa218c245109110ae122853e827304e40f5441599f607aa1acc35903d50c4618881ea882345a40f5440d848a341a01ac03503d5102e1228800880b19b40f5440395b207aa200d03f03d50fd64d481ea87e333ac0f54023848a008a1efc2451c890f2612289a4878f09144b843c5848a24221e1c2450a750bce17981ea877f26340f543bd94ea07aa1ddc245256d0ed612292b28753091470343a3848a4af211fc245047d0e3e94281ea871b09147bd42a3854607aa1c4c9ef03d50636122818c870f09148e14385848a14421c0c24514ed0df6122887e84a7094c0f5437b8cd607aa0e2c1c503d507360e681ea86ef091471b426d84da07aa11cc23903d50dc61228f94846f08dc0f541c3838607aa0e8c24503a108ee122823a86db199c0f5436b8cf207aa1b3c2450d110d86122868a84830914120427984f207aa1aec67d03d5071e0e381ea84df09bc0f54327848a1a12166cbc503d50afe34081ea816702cc0f5429d857e2c14193829c857f03c468c829d005607ac1ad82bf19fa1a241b68360857f0a740788d19057e045c4158b59030a27f404582cd193a345c1c483d0811710cc017808a869f0cd408b40f1857e32745ac8b73053a4b7c68d815b053a00ac0f5835110560c9c0788b051a2a31521a6cedf0f363b5a1a4c5630c7e10c21a2c02b03d613940c742d7801a0b5c19a8ba285af005415fc3350539094624382cf09ee321211ad301005107fe1318ec083eb45bc3078116831f0d8c072c0e504c2098c75c8ec509aa39f2007c30b031e00ac0f581ff066a003c73d88ff0f6608d2007c1ff00560cd4249830914ee34bc1b1832703d6003c008803f0a7609043bc85a70f662f6c0fa80e504c2370c058880d0f7508d605882d7022d07fe015830914ee34bc1b1817503d5063e015830914ee07ac1d98e7b06160044697877906c614ec0bacded031e09840ba418f84a2092c0b38eea827b1bfc39840f5802a291a072c25104ca3bc47af84d51ed5022e68f8bb71a3a03c419a832718fe2d6c62b8333029604f2017c08b011a0c9c15f802f01ca0cd407a8aa5031e0d8c0ff926d175507fe07282bf005e03d419a8aa506662dc429887430c26391c80940f5857e00bc0728335066600ac0f5835b030a2c0c560838503fe08d40cb8363114e1c0485c8e4b166d00be199802b03d60afc1ad80e5064e03c43908335005e0d8c93680f50fda2bbc5e48c39189a184c19e40f581ea2f6215fc02b03d61984078833318b20afc5fe4017802e19ea059c0170165093600b824c81ab005c06a4339802e0d9a198c0170ea10cbe00b859480b7005c02d40b7802e02da190c01706d5054e00b81528633005c28d4317802e262218ac01717090c4600b8f38861b005c98e42ff802e374217dc0170cd100d600b803480eb005c03a40dd802e037217cc0171e550bde00b87a485eb005c35a42f3802e30ca085c017021501ce00b807285df005c45a42e5802e48b216ec01720210b3600b91ac8583005c8a242bb802e188a159c0171bad0a9600b895e8547005c394429f802e187214dc01711710a5600b8fb48507005c3a9427d802e40a213bc017208509d600b900684e7005c7314259802e224212bc0171f2d094e00b8f92835b005c2db4029802e00a20aecff31022025a078c02b05f5039607287cb1a410396072832706662ffc19a8b5f119e411c1b18017066a2d7c01581eb030a2eec15f81ad18b5039619a819901e23732045c0e50116340a072c25704a6095c12c80e5002e0c9c0c78363035a0ccc0ae42598332095e19a8b3f002a062c54f42538332340211ac7fb216618b2117c5c5255508ae0158e0103d507f613c822a836300345cd41a586da00ac00685a0833f07f46568cc50916335a0a7c00d241104d67658ebb09aa39fa095c00d195903960c28bac811700540c58bae810f19dc0f540798e5a06c40da839b028a0c92037cbcf03d5009e0d981af088644b40f540258b3a468a00fc54d22ed005e00b818b00f2009c2bd83bb003e053c38080170ad6005412c8469004a04ac4a789470e424b1c887893f08fe021a00fc0170316005c00a851c802f096483a812b00f2009c2bd825908d228243908025005607ac0378017003e09dc4d188eb0fda0d4413e84910506035c7fc808b01c90096013812b004a)))) (q (q (q (ReplayFast.packedGroup 6 0x2a3a0f4c1e904662612136c26d09990c061a08c9480730c2401c4267801a32fa124c1e91aae08ce1318d6283d309843154039861600e207ec6ed23bd00e613383f3035e133c26885090a16143427f80fd082e104c22982df130a0d9c0dd8d451abe0e4401c83b10dda477c4198d6700023f4454181e9046609246a68d551f1a0c041918d5a8723132c2a483630ab21dfc6b1843d001a334a07ec391130a099c04984cb06ce10ac07e839106ce10ac01f85db099627cc4b9833703a2021a1c8c2670ab2132c2a4877f072200ac006836708ca10f42158cd2887b132c21e875d12d62cf2232c5e51ac510f6232843d1c221d746f244659aae1d746b4445386ce10ae0dd842a872315642a4877f09960d9c229836307222cf2229c96b0c2e09ac215cd4509aa357a1c8c4cb001a02a4669835b1aad0d9e6ca87ef1ad1099e13385570a12152427f84590bb60d8423b841686c3176c1248001098e187c0e8801107850d5e0008249849609246ab42678aae152422c82bf0056099c25c830906971efc0dd8d6c85d70c246d142678aae152422940c38ab615642ab850d0a922fdc1ed84bb102a05ec061847884ab0d8c0068b26845f09547818267045d04f609e825c8523079c1d4425b8506008a12ac09b04aa08ba127ce9f04923aba126c24d04923abc3688eb2849b3a8c3688e9e83eb07d423e422f81363a6c1278e8484570e341e1809d0eb104f612d8d48812700ac09e864304560d842ed822f06ce1ec43778357052215fc015833f03660e342cd83c30046004404e825d049a04240494291805608ac1b3813d0c860d842ec822f0dde175c0d98f29071a0f0c008809d049a0424555422f827a190c015822b06c2176c700422b805604f4321822b1d06173c8ef8e87066608bc12fc42b07220e32117c335026d08ae09e864308ca004433784a70f6608aa09ec49d06ba176c253830b066a04f41a58470827b00ac24f813d0dde38d209ec35d00560ccc2ed8173021a0234015835d066608bc19a85db02e60e0409e82eb04be0a4453c42eb85d63cd2049c02b06b6024a09ec3510279129e015833303a1127e0158367093b022c1ae449185ba28e20fac26104923a6a017c02f155504de0fa8136891f0ed43d5448ba212139a243c00f130d017e281850700bd12062ed804303a111c61ae802b13e642a4184817488cf08fc1da901b047510d621a91fe8817027420544298796392c4aa84df0e1e10a40d64073902a050403943738a4e0dca13fc00d04fd1196120802a88c3478410c437f8b5a0dfa20ac48b1f710d76896826e86430d74190405584420152179c02b082902ce17980b288ab1074385437f8b5216743ef41a7834e0e3a13cc1c504f10dc61e1826c864b098c75e4317857e11520d4ccd90582283a035c1a90ff221bc3fb87cf0bd201342df83fb0c2a0b6c035402f805e45ba18ac6bb05350bd600a8c6a85bb005453542d9870a0422160c01519b10aa600a8550852b2cf4514849d090e3412149c6e1213a1ee20a9c6df0dd6054a02cc059232107de24b8cac80bb01740fb427d8e5a0c9212cc01508c9071e365800d038d095e0068be2838f0dfc2478cb6833f00340cf411f823e00a20c4c08103d9060e25d808e812b005404a40c780e605ca04ac0410026025414e8183018e071c12287bf0311071e0638041002606bc0e387bf0629031e020839d019206bc2be8257057e07141148237018e0c5a12bc0410e9e15f435c81af04ae0b043bf4257835e095c26780410e9e15f41ce80c9184a06bc2c681c900460a4c8c480288307010404a933303060cea063c55f018d06261ce81af05ea17540f78d0f1ed9031e020839d019206bc0634183a6320252063c9dd052902560208013012a031c3cd829d052e0b14020874f0afa06bc15f818303120a4c0c081af039a0b720c4c58d0d8e3ffc00c801102c2158c286825883071ccc11440c78082025400983ad053a0b1414b40a386e242b204ac0a30026031c14b8095130e18f436181ef0bf2214479f40958306004c06380a3012a399c1144183817a1b1c11440c780261efa051c0410962032c21388ab018e145c0c4827d0f261e6c0c1854f014509f6065912f222202520f7c00d191e0d5466d4095852e00341de8095191d062621384b1018e01042be874f0312028e0b08478812b0d543258ede8083004c0d38041069e11c404a81ef014612c42138e5b001a323c1aa80031eca20ec36d8f68814707bc0068041034e004c04a8cdd08e20d3c0d78cc50d8a03246478355000600fc24880a3052a0aa4594814104f90aa606483551dbe37dc0ad800d09021d0c2c2857706be0e5c154878b0f0a231c16c846710c232b4178846109761cfa051c0c90032058405182a904b11246064814505ba1e140b080a306f20aa47ac41ef8082069c009834f001a025466e848103de3dba240c68f0d222cd466242458bb60912238c041077a003400a8041034e004c64784710ef2176c15f8351000611de10d817288e3005402081a7191e004c2ef830f0e3225cc23b8471082111de1a880031dea05cc08c925688e315742be876d0e3211649948ce882e337e41308d6c80830104045c333001d010619a81710082022a0d3c1a708e2004c00787b488e30ccc0d34443812a33320d3c0130f79066e0cd86d7034d0a4e0b080a28027) (ReplayFast.packedGroup 6 0x53a193d33301a90c961fd8eae85d3003c00a8c4485c7003c06842cd801e0ef20b8c00f02e108ae00781fd06ba0cfc01c82c7060e08ac01187730f7108ae11586e1071a0e7485187aa858f003c1ae81fd0c8600e419f80270a9a119c12080111c021dac66787b883f7003c0fd42b1801e2fda09fc483027d0a060fe828104510a16007801503b10a06086818d060109ae007923d093612845e840a3801e076c051817e833f003c0cf418f801e063a134cd9304bf003c19d425d801e0b8a04cc30b1c020d740fe876f013109160078a388477003c38c87bf1c6a261c117420d83660d72104c00f0145080e00783da84030e04184830b01c907ce130826502fd00ae01581f304ca3ab20f9c26b064900ae0bf82611d79003e00781f3045e00aa0f9c00f005607cc1e18e010022176c25341f3801e38d401541e1858218340b8c015195903d60068015198903be1f78208807b1d3c16687110e2e0ce401e40ed802a0b9a05dc0bb0ac5039e3aa8c0081b30a0c13987b880f7003400a82f5052e0dd431440538d5e1a8411492cb0d9607f4029807b0f621b94374879b02fe039c06c8ed91ec63ab413282e9041e3c7a06cc1fd02fe05c406c8e8d1cda3abc255821b0ff238a443786d481b31abc0fc817f04ca10ec0f080d920720d3206cc26905163c7203dc05303fa08bc0e1405380a600ac3d8822e80a71ab4357807b01b20ac402980ed041a25b2076c0ed04023c943728f2081db395c3728e5481b301ec35386af03fa036437286e90f3603bc07681e1058e1242076c20311d203b41eb8ece81df3b6c7b18f5501de0a2c1d78a5281b301ec35386af03fa3b7c07a80d91ed21b9c7b280ef03c1036610682031cae0f5c792407b8d5e036403d8edf047603d6357828705023c940f98f3e80f71ab435782b101b6014c7928e5701ea0e6c3998f3f01f601ec52140f58d5e3d64142930481b31ab435781fd0dd2091402980db0f0203d2029c05301b208a2122c0e70a5508ee0768a42840f06dc3ca8468831f0cdc5fb4183801e1eda0bfc1fd1d620c240b38ef082e3083c0fe4137801a097209accef03f9045e01f8171042216740e840f388160422074c00f0f7d02ee285820681730d6c1de40b1999a330c2418b3c815705fc07981348153005414e409b871a026a04cc5d70117190c19340898132003400a82f519ba0de4314400f8666003c0458089066a07f401581730bbe167c1c08309022e03a40478240800f02e400380ba805f1ce43b0400f811207f4007833307660224015838106160c242458116801f0ecc0458089005602ac199800f07020c2c1848117068a139c282853501622aac2a68103021a0e1431883c70f56370c054802e81570224199802b07020c2c18480ab01d2045e0c7802a815700ac1c0830b06120744072832d06c5024e1308e2e811b08ec4988a12811708a4044c02b01120d8c199808b06ba0c241c0830b02e9022e049833307660cd40c1802a8113022419a802b0116190c04680ab07be3a1c12f8333026d02ae015808d067e024c045857909961dac011408d8126022c044857909960cd40158341130e2aac3b5858d0045022e1ae85db066a0d2c555808b021a00fc253408b81260d7419a834b155602242bc84cb089612ec46c8505011645bc08b835d0bb600ac6a9809308661034122802f086a15843d5824f07261834055808d17550d2e1ae808b06ba176c0158d530112024c2bc84cb081a09142b087b5072a1eac282830907aa129a044c33501261ec43d9867106960d74253830b01110d2e0498433005e097c015424f9c7e093a126c24d04961b441308f3a815702ac046835f00564bfc4608a0a8647027c008856306460004261907e86830d0419984868683176c377810d066605ca191c4470896113c6ec80012179060e1e1809d11de2aac084818302050c1e2a7802286030b6437a42df84861b1c89d42af821a48ec08442078a12133c10342ab828a427498c8c1283ef126c0fb406b8d3631141838c8e806300c403542a9897214cc21483cb0c360faa14cc60d0a5a1f9213ec0151651049600a85ec8227056c089411f824a047a136c015079d0976154829c84670e6c11942578c92126c0d841a9801a06a2119c14504f9053e12b80c3029d08be117826504c23db2117cec704c63ada0cdc19b069d07a615382ab0f5106ee137860903f9026e117809a836f06bc0d9821882e3084414c414787c2217a09ec03f1c3d033e0b080cf02f50386139899704ea1e8a061c01517c500e609e826104b9005e23086450c7a0862000c0390612005c1c0820f000207a200bc039099642a42ab854908ae0c2c191400180021d6c284850b06ae0d844c384c70bfe1b840b840018616132c01c90a9018608741c080470bc2129c18483030ab20b3401c838104da000420384cb23ea011c85481af0aae133c2688549099a115c00b82df07620abc2fa823301c2041c0a381bb179635340db8d66846726140dd8a4d06023552061c039008e178425384cb215208cc1c08337018508ce01c80470bc2129c26590a9035e156416682330812086c181832309260d6437d80dd0f710c8e01c84cb215215641668309008e1784253834a846700e426590a90aae152422b8039008e178425384cb2152142427f84190976112c3df8e151c3a35046b686d701e6)) (q (ReplayFast.packedGroup 6 0x1922016c00f07b605c400783db00763fe4016809a8077003c095805301ba192424a8a3907b6077c01d8b9d0222416409b816702d212dc756412980a6003c1958b890a3e177443a887d251a3eb409b8601001103ae00780eb0c9215ac09480528223003c0ef85dd10ea20f443988470ad624ec49b812b0a5e41642b38167066e10fc220814f0842108c329861106e60f9c1f281110e0a014a094c00f07b628e432480dd1ff20cac5c48129026e095c4144129801e0cac5c480090c023994087c4830d7626ec5ce4009801e12fc29b8083065607e442c81ab22020c24004813f173903ae0078a3907b6026c07480e7029e41cc016c00f00a619241ed80dd025600b443a887d2172103a073c00f136d038e007922481c3003c00a8cdc81bb003c12c8cba8187003c1a340b3810604aa04dc00f0321023e2a5855d0ef90236299807d2119017e3f8812a80b3003c04386af243222ec44f82b32292039c395854b21da06b411c80e080af43240954053801e06a2009c00d001e004c0a7805700ca017c09582cd05ea014c2b480c30c2639942518489092a0b7407a8d2d0509014e061800f00ae004c19d800f066a017c0f782cd0aee1d14095852d00ae0bd4009814f0c263eb445487dd0eca19340878ccd0e461d8c380904b1e5215e409a401380be018c0078013073a0d7c02b83370136014c0a1817917ee023404780590f3621a43254059811a01641438f22811f0d3476e408d80b20a3c1448ece80b30854081405380260e7402b80650256014c1078215042e07f402c835d011a190c1b582430022434a02cc72f0dde0e92029c33500260e7404d806500a600be0d781c303960c0c185822701ba00bc1c68f3b05123c4a017c229079200ba029c1fd041a0194009839d066e014c1b6815304460d7412188150519014e1c6835c802701942c5805300261abc8b8817d16c6156c2b087ab0e4e1cac02c82bd056e14f40e480b3060e07f202cc6af02fa15843d5872b0e4e1e9c5b1820f011d004e007805700ca162c03d8f591bba004c7ab93270f56141404d828f05123b5c02c8f1c813700341744053801e015c03283350a2e14640a180e300f63d6419b80130f5603ac3ab81b5035e06cc0db8f4901361bac0c9401382561a8437486e10dca014c7a984611eaa004c1fb8cef1ea103ae19b87ab0eae0a7c7aa809b0396083c2ff8272813704ac23086ef1ea60fdc1fe8f511c9e4c8484f809b07e9038e28c851700ca1abc5b190fd0f561d5414f919304e6072c047c22b0165015e194800f029e017c031872d073603ac02b88fb06560e6404780d185be0d7202bc0eb00ae36ac2fa92ab0432038c2304057801e03ac0a780d1066a017c031872d0736051448c805702a20c7c720839905262792075c5b5060608ca068c12b0186184c194814e8187003c1a040798d5a4c6a032c00d001e01e417a812b00ca0ba465c80f507c6067c02f82cd01520b043918ff5115e22c441f8e2b02b247c403081ef01a101e603282e900be003c1cc406580ca02a402f81c5001e02a43df81e105c6019e1108f6880cb017c031c2cd06aa0cd202fc00f001a0b0403c82f50e460bbc09580a907da003c177800d0152018c02f82e905a20b7202fc00f001a018c17482c100f20bd4391812b0a5a0bbc054860d00be067c07a83e307fe0f0403280ad082a465c4264065801e04ac05482c105ea1a544fd827d07c618341b7854f00ca229c457905b113a42fc41c828480cb003c09580a90582433c17a405f801e0034160807905ea1c8c09582ef01523fd4007800d05de02a403180c3050a032c03282e900f201ec11e82c105ea1c8c3a7858b0256229c45888191c56019c13e8131012e0c6c0e982f100be091c1f082e7058a070c0758bcd25a2090c13740eb8f2e1acc35b801705ca0c82061c00f166a100404a838706b9017e00780cb025614b4306828503ee091c1ff815905ce1ddc1e08061099615ec62087190c1234bc6f8832d00be09da033c33700cb003403182e905de07140544063801e0034160807905ea1c8c095852d05de02a43068cb901ea0f8c031814f1f5a019c457827d107e4ccc03282dc80c7003c00682c100f20bd4391812b05de02a41f6800f05de32e4061800d05ba04ac07a82c10152018c19b827c8187003c095800d197203d41f182ef033e0e74160807905ea1c8c054874f2666032413e9171056a04c44fd829901d61a3c1e089f30f5618dc2bd85050a3207942708129061901e6007800d05de02a403c82ab0652030a155c00f26320b8416e4079801e0bbc00680a90e9e0ba416882dd00f20716165814e80f30e6c03c82ab05360b140e2835c847b1d3c7fd800f0682003417783450e9e0cd42c5812b015218341ac802705f6413c15f82e9047a089c7a34359801e42047bc834b802a1dda1a2c74f21da1662177c00f05de0d0600682c080d31eb403442ef802a003c095852d25720cd43fa87ad05ce1e140ec82ef0e4642040068ccd0eee3d841a890ff010e0e2438087111266383430c88a90d4a1cea07ac00f01e90ce6007827c866b003c00a862886670b240a740538dc2014a197c21b12dd0cb6065842f1f5d0a4e197801105bd04ae006812a82e30cdc0a7412b801e04ac0b88b988257003c095400b801e002c84e87bf0526014a032c611094a01920a7c00d001e) (ReplayFast.packedGroup 6 0x176c7618ebb097e04ac1fd84771c6100c62bd857d044600c475f822f1c6a380416a82c30eea03f485491df029e3b2c7618ebb0dc616f4764821b041e38c474b83fb009a487490992368063088c3b9802b056200c416d82d7031603c2018c57b0afa1dcc0fe90a90de2093c75c8ec105aa0b0c0a7821b041e38bc0188e92849f07f416a8263029e086c000424d801a09b40c74217801a085a04dc00d0135038e071821e849714dc095423f801a08020acc00d02b108ee09b806d04ad08d606c8e00842f062c004420181fe014a0edc35b042d071e11a812a82fb071c0ec848501f700340c840a5867204d204cc28303b5000607d817f04fa0004100812b052208bc04c82650de20c94755409981f600040bf81370cae0294545809903b608ec006817c847703ec0bf8657059a062c10b41db8afa1dfa052c0fb02fe029409b86590522080426081db01ee032c125421d870a4324066823e8403029408680a5097e04dc07d817f0cb2029425d81fd045208ec59e80f7070a09fc10e82008497062c0d8420181f608040fe423b81f605fc32c8657014a12fc25d800103fa14cc11d8df104cd000607d817f045202940008291097e101c09b827f070a03da000c0fb03fa33bc67485790002029404c904b0406004c02040fb81f60d74148824d09f6093409580fb04e6093c14783fb0495093607d8291014a12fc1ae85db097610c4139824f049a04da139c29101f60d7405286ed052609cc2d3821d17b50a4e14886ed01f623941ae4291821a0292125ce2904963922147ceab04963cca146c005004509ce2e786ed09763a0a07dc27301ed029611180fb014a38a2144c4b902550a063a7877e84ff1b3c36b8f6684fb09947144273813a0f0a12fc33f0ac506fe18581be820707f4824835c81ef040c07b8222846b184c0294233801a00220a0c1410469089e04881c3022a306c0764223848a0034139405788fe125c02b41c9801a064a07fc0ff002a0586195820281ff04dc01780ff0fea097400440ff813600bc101813700da056400480ff00d221d4095811190fa42e40b8402f805e004a07fc06d0ad204dc1018069025647cc0c986ad1f3e41b412181c907ea0e8c0a88111044e0d44798406981064932017c335026e003407f801502c20214312839d05d20964016835f064e05e402980691036025c0e98139044608240174069805a0c9c89983c102b60ba48108619131e27cc034843906a60b320b0c02d064e097a07fc137002a08cc18a40d184ba014a03ac72d0736079c03a80951af2058406840f98b9603e43b38ee0817303fc015400f801e02e203dc00f00f504de00781368163003c05841e1801e0782044c00f011107de00781f684af003c12b406b801e01aa089c00f02250496007812484ef003c2314267801e099a0f4c00f03d109ce00782dc84b3003c17a4247801e110a121c00f04fd08f600786288363003c0d84239801e192204ac00f0129071e00781c683df003c0f74233801e0b9a0ecc00f03b1076e00781da8123003c048422b801e0a5a110c00f0f09087e007871e842f003c1564215801e1dea106c00f0bd9081e007852e83eb003c3d441e7801e26420f2c00f19d90726007836880db003c0364005801e00120dac00f189506ce00789c0835f003c4de41ab801e24e20d4c00f137d067e0078cba8327003c5ce4191801e33120c7c00f199905f60078cda82f3003c594416f801e1ef20b4c00f0741059e0078ba082b3003c5c44153801e2e7a0a8c00f172104fe0078ba8826b003c54d4129801e0e9a088c00f073d043e0078cdc820b003c63540ed876e088c0a7405b8e421c242b787430ebe425a000c00f01da19d402d80010ac215542ad830708f503b6007805b0002158432d81fd0972178402383dd18821ee411740d9801e1ee202dc02700b60e040fe802700b60e04000866506ee0d7202dc05b0cca1a84786801301cd016e02d8671021d016e00083771c6a00041bb822906ba054c370844b0002153c1848477041e0c0c1858c2705f239bc09a8e4d19d10006007810501da1764332867502521b840138111000203643dc879500b607d41bf832900f60da202dc7950f220e3402d83a88223003c0768129004e1b8433a86650bb20414088912d01b21ee41c681e70f2a0ea2094c0ed025204fc000c00f00020014227413f822204a6700800f01da19d42ec844b020a06bc094813f254e087c14f847b020e02741dd413f801e06bc09f82d908f504d6737900e81db003c08281fd0002001409a84b9089211142b180ed045d050e38c8778827f1e7c17b40ed99d2178437886e90452003c0d780d9027e03b41da81e71cde0c24726413f8c8e081c3c88291091d04d61408129831e04161c08105089607f2082c381020a044619f81fd0072113a082c1050702003c1638a38820b04141c0835d0aa615642a6816f02110416082838103d5043e2f081fc81db003c3b487b88003132c0008ce881d7003c1a5403b8a8e47da016c00f01d9002600786490ad628e41ed80dd005a0cac5c480e7029e00ec00484bf0c02014c0758e65001e043a075c00f07b628e4041853706562e2494086490ad624e40938da31a8e02347328029090603045ce403b801e00b4073814f01d60f6c51c808301ba04dc001825700762e7c09381a08077003c1ed8a390252))) (q (q (ReplayFast.packedGroup 6 0xac2013c69d00a606f44f94003804e1b2c13d8031005a005402980430026000c01a803f01aa013201fc00d0e0200fc725818e809b005400681790262014c2988013097600b47c888a91162186411885c9031e14cc0dc83cb1c9604540a68061047a259c1e882bb0135000e01880430026000c347869501ea370401a4003800600d616882228007000c45486190062010c0098015001a00b413d80350e0201540bc85c9009a063c06583e9018212d44ba84cb0a6602347d287a1063100d600180310086009c365827b006a01360be8003114e416c0188285002a03ec45984f922be206401380530e4609ec143807b063900d645388190026014c00a800d019636747d2855f003625d41af81e5012e00d40428124806b117c0f782e28037003401040038062014c00a800d004e0134307814f0036000c01a87790e023e4419b8338806b1b2c0d281ef02fd000e029804d0c1e053c30080310086004c00a800d005a009c365827b05a20b141118085000601540bc8f910e0204e40f7803508be17e472d89aa80ab004c01680d48037014c026860f029e18040188043002600b401386cb04f6006c168822301aa004c0748005001a1dcc3b7874f00a600542c681791f2201540c784cb0a6637c401181ba80ab004c04280e9000a0dec3b9874f050a15d408c81c30272074c20d813100a614c400987230b1a01ec18e881b103e186411884d90782258c20b84b509fe1814137401b80861b2c074874f000a014c026860f029e18040068031050a004c0138723002a00b413d81c31882063c36b817f05a208641118085064e04e40bc81d302623e44380877f20aa152c8d08e5b06be079400d80fb063a08f470c8f4f083e206c0ad83430e1501360188053002a003401386cb04f6109419c83370429010e01380530e4600c400a86cb001a03840b788a50d262324465887d113a010c026812b00ae078429686dd0e6a19340d287010ef101360068031004e038445288c9103a21f402980b5029e0e0c19b86cb02de014c00a800d02f2025c21281d30c021b2c1588085000602c409c4043804e00c400680e1114a232443e88c70c32014c05a814f002a010c19b81791f221c0472582471ade263c04d82b1078200141f84043804e00c400680e1114a232443e80530e463fd4095403181a200c201fc7010e12026c01cc0050afa0afc1404031840608e40298529046615ac013803108fe163c43a887d048a12ec1b2812a806307141228081021900ae00281db0001009e006822104b2062c0ac4019800a0a0c00c4023a152011c2f091d5037d0066129877e80231bd40cd4005807e00140fe8477000a07f400c822303960b540a74005807e01b402186430482027c008838d06fa008c013803f003200ac3b580390bb6074414680050062142c263867501de0c8a01cc03904bd00c604f801103a20844002803080870d742ed8477007d008e01f818d06ba0cfc01c85cf004e006401581eb0046004402a8282807f00040588019048900c62ed864323be028437080ba80430dbc19c4019807e08a4124804d005600c42c680190efe177c010837d0ac50086013809f02be0f1406380f6803300c401f822f04520134013802b0ac21d3c1da83bb0ed2369c02083c50032008440a810901ee141c90088d9239a039412a804306620cba021c0a30346091a018c03f04520134013802b0406010c185877f0776004401081ed03120634041814f038e00c2021c02b076a0c2c3bf403f809a019401f80730cea12ec25880430bb6080c04980f701be0272039c065009a176c03980ab017202140b940b9800202c600a82088157176c0e78203013b0cdc0e84073807e019404e80730dde04dc1628242813b01342ed802700e61bbc74191df0982190406582ff02e603da039c38d1c6900fe032804d0bb6009c015810d021203cc01f8173010a024c6a98e3506ae080c3b580cb017a0a6c009817700820d22032c065009a176c0398e3504061dbc7fc8093021a1bbc0738481070205d44b94093810205ca039c04d0bb6009c1e18011004211dc0f64065809a176c013802b0b1a032498c810901ee045c0c6803f02e6333c03980410a1a145c28c84310bfe096c15c404d80720cfc0fe835d0056008c3b58e0080870194020403183e607fc757402b8afa00ac04e80310156152c114847f060204240268136806302742bd857d01e242a4015818d008604ac000803107f2098c049403183e600c2021c0f1015615ec2be90a90056152c0219133026e014c0be8e5b0475010e078818d0baa02ac04e857b0afa42a4015847f029e07441178229020e010c3b8821d01ca0b4c05840ab813a00ac23f80b9044502762bd857d01e200ac2a587730eea027411180fd0256088c854847f1c6a477c07c86f909660634312848101560a5207cce35070a03e207ec4a30932076204ec0f10ee600ac07e821b1c6a11fc083809d06e103f607887730bb609c471a40f183fa1dcc7004057825609ac24b81d8809b05f41c280cb00ae09da015c02b03e61dcc026806d9c02176c23b404d80560984000402b809a15f42bd800d03fa42a4018802b026e01b40bf820901d7005410b406d8cb20372018ceb904c63aaa015c0530af600c4026802b097e00342be80eb00da081a026c0310af615f43b98ebf1c6a380407e90a923be) (ReplayFast.packedGroup 6 0x4c5c12888c71192232c14290210fba21f442792f708da0dac0958025013607bc02982b1250e00cc0c74025801a15f43bf82a900a61c040c7852321b5005e011835f003e002c00c86cb001e088c057800d004a005401680e10d3a08f43a4931704a2231c46488cb050a408430c887d109e4bdc236836b0256009c00b8edd1dc607bc1aa857d0efe0aa426280530e02063c44987210a461cd42b8883709b6135c2dd811b0381009e20881ef1dbd005e00c800d004a008c1af800b01c2003c1118015000608f43a48251050a02bc34e93171196213c236812b0972231c81092f706d618640a2827b0dca005c09e84b906d60034016801502f605042af8b45077e0f040c782eb131e05e2011c00f048a008c8da80028047002c006827b001e117406d80e10d3a00540018019044602bc925855f047a01ac3a4931704a2231c46582852042186442792f708da0dac09584b9077e00ac5a2401f8ac215743a0800b0032003c11180af08ba000c13d800d00460d7c01380db002a038434e91f704a208f446388cb050a408430c884f25ee11b41b5812b09720efc00f802b831e0f044c7832b02f1009e0018ea5004b003c1224023801e000c92582448017003c122801900064ae400a800f03de4bbc005401980320a7400780348033003c013401381d24bc2007c00f002a00fa007c00f026e1a5422e827b001a008c04d8005047a004c362810f02de3dbc2c4819f057e15f4208808f0ef22a2c994804502d9004e22e800f04f6000c01781e70b5e004c0a2802301361d3c396858b000a00340d4801912e6012c1884019805e000c1cd814522e6003401780230136000c19583390232014c298845d001e09ec0f385af004a06a4015819f0736004c0028137172e212c30c85f3131e1c041e088210536006403e81cd009217e4182402f80a600340174023847a1d6c029800d0352003c09b869508ba000c13d835508e6008c0cf802b005f09740b3402b80ea004a011c6c503063dba007c00d001e008c061800d0352000c1cd83150025008e00786cb047d003e015800f0ad6008c09591f310e21fec82d84890d3a11ac6a78543051600ea007c00d01860034087802f033e12f4018804101360e3c3a1800f116e059411e402f801a043c011812b020208f2011c003005e008c04d80530056097411c8145001a12fc018819f0aea001404381b704f61aec11e806b02b61d242a280ad1e020502018c005010e117413d838f03ae0104157402f801a00540cc818b026a3bcc10b4023801a008c3a1803f00a63bb446387dd001e1d6c017824d00620364006811d033e107c0f787430aee1d6c2c1805301b23bb46fb88c710c2056c11e403f82c2000a018c7430d3a003400a818b09d606ac0189033040500be017802a80630a140d8402f8d3a1d6c02980d90a461c243908eed00b62324326887d215e48ca015c00d004703840714003800600340178023007d009e00a82448047014c07f80d1009a1c8c017856b002a00ac01380232252087c1ec908f036201a4095402f81a20134013802304f600340d48239005e043c1c18043119221f4018814f0592088c02990b901aa04aa017c023066e034411c8003005e088c0068023005601340318285014e09ec106805d0f5a07c474b405d81a208e4001802f044609ec006820d004600ac0268063050a029c009853700a6163404d805d031e132c81681ef1d190176391805c80c70034029872300261fd4943809b031e01764a9823c80871a74997402b800604da013c003026e00ac0958043004e03440118c1f029e14dc13d800d009a075402e81292252382c06c8005048a1004004405d8046307c0a7802d02160b241114043804600ac0958537000609ec2c580431e22220c60f854b0aae053c81680d1009a0754119802f005a0a1411182a5014e018c746404d801a09640ac4043800603ec07a8054805700ac1f98043001a013406140578102088a026c02b009a0fcc021800300ab00341008244809b0fcc021800d01c5010e006801301c100ae013802300061e0c1a7802b005a042c01fc223066600c619b802280570fcc06882390a4e00ac10b800508020912015c15907061c9411c800d0f0609ec0948003069e008c04d81dd0012091423f842707ea11d401581db00ba020478e81d5029d009e07d80f503160722011c0230406000c00680e1005e0ac2011c203000600342c28783069e008c12c8339005a03d40988725070607ec11180cb004e026c002808700a614c401888c90f1a1e24347854123de21ec30081468063000c3c1834f000a021c25b80cb04f620747f7814f04f205a41504027840600340fd82230f0609641c18725067204c43a190b30296231c464814f0fba21f43ec881d001e014c0ae85311f22109418d81d30e0218041788226801f15dc3ad800f226e1d94142864d008207f2011c203001a0ce4101801504421a740018783069e080c39283830f1a2324465887d103a213c7f7814f004e026c002808700a606547c88425012e088c380860103a61de40d38285217e04ac8998085004603b2013c20300061e0c1a7875b07061a74392878d1196213c013812b217e27b41428223008208d41c740278406000c3c1834f004e1d0c1c1869d0e4a1e34464881d1fde053c46387dd04f600c414282cf226e10e41114031a33e)) (q (ReplayFast.packedGroup 6 0x6740c3823901ae002c0f781910e8a12340298709006622fc45e884110fa3f1c0b840078002001404d802d000600340078007005e003e0068005013600042b880150316004409f8743001e04dc7e188730c321f745e08052801f0674006800f01ba01740324011833a062c00a800d001e037402a802d002a00042b8800d1f8621d441e80f700ca018402b805b029e3c640c9400f886603ac0178005013600b40008003001a001e09d818100160d7c1ce810f159e014a002c0010006001c00680190036043c002819f001e034411c800b0022364c0108105104a231c30c89330e0200ea008c01b01a208e4007800d000a067c000800301ae013401b8190801f006c017802d001a006c0d480030276092c007928102aa048c29e80f6801f04ec067800f002602dc0a0802908de040a002c01b005a007c00e81870472002c0168025001a006c0d48019000a000c09d80cf0022008c7de836f01a60a9c226802908de0d72008c01f001a006c0d480030032043c3a4815b0afa00942c280010ae2132401f828900a602dc22d8523119e0d7c0828789118e2324809886110fa180420e90790022114438086ab002e010200fc00d0032006c08781a9005a000c00f81870472002c3a48027007e014c05b845b119e0d7c082878902222322013c10f026e008c1b78d3b015a035c082820b0321008e0b7802a803f009400680190036043c01680010ae2134c264801f001607f409b815b0e9204bc2be80250062116423f805b083a055c0c8401b803200b4000857109a613240068581002a062c0ce8217027e00942be800b022607f43a4801f026e00747e1887110c6107422c89dd00350076031801c803f00940fe803500ba17840238069003e018a00cc005005a000c0068019026e014c12e8023002a067410b81ab004a00e4013822903fa10142ef827503d203dc032805700c61594187860d0715008e029825d000600b4000800d035208e409d839d197202dc036803d0322048c0cf803700bd006601181b7003100d602e8030805b001c006802c8003001c0068001005b06d40524001801a00040c781a900063fe4093805304ba08e401a80d9005900d609d839d07a6333a000c00d002a000429a818b02a5000600a818b03be3fe40058015042e15e4006818b03560674001809b06aa010c000805702d607ac022806506ba07f402e81630069010e769800300860124025811f205e00b4074830b071d012e2bc8237008a08a4032844b1a71010e4a6804b01ee0114014402d83420eaa001c003001a0ba4016401b8bc2007a003c199000d00663d68042800f006c0f7807100a6006c0ca806b000e04dc17180190c1a019a003c071001a01bc0ca806b1bee061411c804d1dbe07e402985310036026c0d781b300061b2c3ac82ed01c2202c403880f0e861f043ea8007009e420c7ac819711920e5c099881d04b2429c0288096809f000c0fc800d0d960bb440587c1009a3b7c039831303c6013c7924073809a1d64044406b80de061411c801b00d501c60ca8185047201bc0a4804d04d101ae07480d90d5e01aa00dc053001a061411c806f029207ec0268d9304b2002c00d80e1104a232440e87d90e4a022409880050a620cf404b8071063618040e982f1012204540a68061040a04e40a7401b801a061411c806f029207ec0268d9304b206a444f8cb900d6333c029813703221a3c4fd801b01ed01c600687010e324cd40c7401d803a01a2037c003045501ae026806b073a41c2005c23d00de0054005406f831608f2036c13b00d5012e02580f680d70e74026818080d3043411140658212088a00ec01d0445006e00d82228033006411140638166088a02ec4bd0445016e258822280b30334111404d8192088a025c0c5044501260388222808b02fc1114043800a016201ec005007901060128098807f0014201403b800a0bca01ac005011500c60028316805b000c121402b800a01ba013c0050759009600282be80470014043401f87e60f7200ec4bb0255006e03e812a803302140954017879a04aa009c0770255003e03f812a801727840a84003807e0054001800b01f600b4007801300f21cb41cd81f50d6e1acc00282fd05ca094c82a8d788027000c00b800d01c2003c002802d0016005407d800304f608f417e8019003602a43499099118e232c44e80128037032c3548d81025a10b40d640198006003c00a800b01f6032c17e8005005a09ec00c834f0d521a8c09681ac8033005413d8003001603ec035823d001a0384347931711962274463800f0027014c06586cb0c3200340708015047a1d240ad80050802067c2c2802d028a05bc009864d0546006470b8e5b08aa063a00cc12b03ee1b72009c015001a34a43bc814300361c042e4818e801f003400a800304f6026c2bb800f0152014c074801301c21a4c84488c720421f7400c8223047a07bc035815b13e23dbc1099125050a0254112864d0431006600782d10151003e005801501f6000c00784b7002f0cac158400f8016005407d800300f20364029809b001a03843a185850d9615dc13d800f118e40843ee823d00d607bc0ad92f71832449410981211eca37dc43085c3045a10dc1dc865c801f1d0c03c806b2105002e13d800d08ba003c11180af0032002c00f802306be005c06d801d002a038434e823d0e92) (ReplayFast.packedGroup 2 0x1404d800100a61c24016825d000600540058c19117a0cac43e92490441000e001802d001a08e4004819d0039000e0298003000e003c02c804d015a001404d80010ae2003412e8239032647cc438887320b618643ee88e313cd003e0038001000a026c0168003001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30149 : (runProg 6 (evenMask 217) (s30149,get4 s30149 0) p30149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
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
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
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
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 29] [40] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6571 := (m.poolC false [29, 30] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [53, 54] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h64 h70 h78 h88 h90 h92 h93 h94 h112 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30149 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3522,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z995 24),(R (R Z4698 u112 112) u124 124),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1859,(R Z5412 u124 124),Z1859,Z1859⟩,⟨Z2628,Z6608,Z2628,Z2628⟩⟩,⟨⟨Z184,Z3771,Z184,Z184⟩,⟨(R u24 Z1151 24),Z4879,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2050,(R Z5700 u112 112),Z2050,Z2050⟩,⟨Z2780,(R Z6933 u70 70),Z2780,Z2780⟩⟩,⟨⟨Z386,Z4074,Z386,Z386⟩,⟨(R Z1306 u93 93),Z4996,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2227 107),(R Z5830 u112 112),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2946,(R Z7414 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z775 u80 80),(R Z4402 u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1589,(R Z5230 u112 112),Z1589,Z1589⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6168 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3210 u94 94),Z7837,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3579,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 Z1035 92),Z4741,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u45 Z1898 45),(R Z5468 u112 112),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2667,(R Z6708 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z239 65),Z3842,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1185,Z4930,Z1185,Z1185⟩,⟨Z2066,(R (R Z5745 u93 93) u112 112),Z2066,Z2066⟩,⟨Z2815,(R Z6967 u70 70),Z2815,Z2815⟩⟩,⟨⟨(R u90 Z495 90),(R Z4103 u112 112),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u92 Z1391 92),Z5012,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2244 43),(R Z5868 u112 112),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3005 43),(R Z7534 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u16 Z795 16),(R (R Z4534 u93 93) u112 112),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R Z1620 u93 93),(R Z5272 u112 112),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u113 Z2508 113),(R Z6316 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3658,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1093 u93 93),Z4782,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1966,(R Z5541 u93 93),Z1966,Z1966⟩,⟨(R u113 Z2713 113),Z6788,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z330,Z3879,Z330,Z330⟩,⟨(R u24 Z1203 24),(R Z4947 u112 112),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2096 u112 112),Z5767,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2835,(R Z7027 u70 70),Z2835,Z2835⟩⟩,⟨⟨(R u107 Z551 107),Z4224,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1471,Z5032,Z1471,Z1471⟩,⟨(R u45 Z2307 45),(R Z6026 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3105,Z7607,Z3105,Z3105⟩⟩,⟨⟨(R Z908 u26 26),(R Z4571 u112 112),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1731,(R Z5322 u112 112),Z1731,Z1731⟩,⟨(R u49 Z2526 49),(R Z6414 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3322⟩⟩,⟨⟨⟨Z141,Z3719,Z141,Z141⟩,⟨(R u24 Z1109 24),(R Z4858 u93 93),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2000,(R Z5661 u93 93),Z2000,Z2000⟩,⟨Z2760,Z6870,Z2760,Z2760⟩⟩,⟨⟨Z353,Z4012,Z353,Z353⟩,⟨(R u24 Z1220 24),Z4964,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2203,Z5784,Z2203,Z2203⟩,⟨Z2868,(R Z7162 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u109 Z659 109),(R Z4304 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1573,(R Z5051 u124 124),Z1573,Z1573⟩,⟨(R u109 Z2327 109),(R Z6084 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3180 u64 64),(R (R Z7781 u64 64) u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z960,(R Z4612 u124 124),Z960,Z960⟩,⟨Z1784,Z5376,Z1784,Z1784⟩,⟨(R u113 Z2558 113),(R Z6572 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3546,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1002 24),(R Z4708 u112 112),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1876,Z5421,Z1876,Z1876⟩,⟨Z2639,Z6624,Z2639,Z2639⟩⟩,⟨⟨Z188,Z3799,Z188,Z188⟩,⟨(R u24 Z1155 24),(R (R Z4895 u112 112) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2054,(R Z5709 u93 93),Z2054,Z2054⟩,⟨Z2784,(R Z6942 u70 70),Z2784,Z2784⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R Z4080 u93 93),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u92 (R u90 Z1347 90) 92),Z5000,(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u107 Z2232 107),(R Z5845 u112 112),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2958,(R Z7453 u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R Z4472 u93 93),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1593,Z5248,Z1593,Z1593⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6198 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3234 u64 64),(R Z7847 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1050,Z4745,Z1050,Z1050⟩,⟨(R u109 Z1924 109),Z5472,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2676 u124 124),(R (R Z6722 u70 70) u94 94),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u14 Z267 14),Z3859,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1189,(R Z4934 u124 124),Z1189,Z1189⟩,⟨Z2074,Z5754,Z2074,Z2074⟩,⟨Z2819,(R (R Z7001 u70 70) u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u90 Z505 90),(R Z4110 u124 124),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u92 (R u90 Z1441 90) 92),(R Z5016 u112 112),(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨(R u43 Z2248 43),(R Z5956 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3041 107),(R Z7545 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4548 u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1624 u93 93),Z5276,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u113 Z2512 113),Z6340,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3262⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3680,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u24 Z1097 24),Z4795,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1980,(R Z5548 u124 124),Z1980,Z1980⟩,⟨(R u113 Z2726 113),(R Z6809 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z334,Z3883,Z334,Z334⟩,⟨(R u24 Z1207 24),Z4951,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5771 u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2839,(R (R Z7035 u64 64) u70 70),Z2839,Z2839⟩⟩,⟨⟨Z565,(R Z4244 u124 124),Z565,Z565⟩,⟨Z1490,Z5038,Z1490,Z1490⟩,⟨(R u109 Z2314 109),(R Z6042 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3121 45),(R Z7697 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u90 Z923 90),(R Z4577 u124 124),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1755,(R Z5335 u112 112),Z1755,Z1755⟩,⟨(R u49 Z2530 49),Z6422,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3351⟩⟩,⟨⟨⟨Z162,Z3737,Z162,Z162⟩,⟨Z1114,Z4862,Z1114,Z1114⟩,⟨Z2018,Z5666,Z2018,Z2018⟩,⟨Z2768,(R Z6883 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u16 Z358 16),(R Z4031 u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u24 Z1224 24),Z4969,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R u43 Z2210 43),Z5789,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2874,Z7207,Z2874,Z2874⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z4332,(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1577,(R Z5055 u124 124),Z1577,Z1577⟩,⟨(R u45 Z2332 45),(R Z6094 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3185,(R (R Z7790 u64 64) u94 94),Z3185,Z3185⟩⟩,⟨⟨Z979,(R Z4632 u112 112),Z979,Z979⟩,⟨(R u107 Z1815 107),Z5380,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),(R Z6577 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1018,(R Z4724 u124 124),Z1018,Z1018⟩,⟨Z1884,(R Z5454 u93 93),Z1884,Z1884⟩,⟨Z2647,Z6646,Z2647,Z2647⟩⟩,⟨⟨Z192,Z3811,Z192,Z192⟩,⟨Z1159,Z4921,Z1159,Z1159⟩,⟨Z2058,(R Z5713 u93 93),Z2058,Z2058⟩,⟨Z2795,(R Z6954 u70 70),Z2795,Z2795⟩⟩,⟨⟨(R u1 Z414 1),Z4084,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5004 u93 93),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2236 107),(R Z5855 u112 112),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u90 Z2979 90),Z7474,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u16 Z784 16),Z4492,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1606,(R Z5258 u93 93),Z1606,Z1606⟩,⟨(R u49 Z2490 49),Z6218,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3238⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1063,Z4749,Z1063,Z1063⟩,⟨Z1939,(R Z5501 u112 112),Z1939,Z1939⟩,⟨(R Z2680 u124 124),(R (R Z6730 u64 64) u70 70),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z316,Z3863,Z316,Z316⟩,⟨Z1193,Z4938,Z1193,Z1193⟩,⟨Z2079,(R Z5758 u124 124),Z2079,Z2079⟩,⟨Z2823,(R (R Z7005 u70 70) u94 94),Z2823,Z2823⟩⟩,⟨⟨(R u43 Z522 43),Z4120,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1447 92),Z5020,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u43 Z2252 43),Z5976,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3047 u124 124),(R Z7597 u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4558,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u24 (R u16 Z1639 16) 24),(R Z5293 u112 112),(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨(R u113 Z2516 113),Z6352,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3299⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3688,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1101,(R Z4808 u112 112),Z1101,Z1101⟩,⟨Z1990,(R Z5567 u112 112),Z1990,Z1990⟩,⟨Z2742,(R Z6849 u94 94),Z2742,Z2742⟩⟩,⟨⟨Z341,Z3974,Z341,Z341⟩,⟨(R u24 Z1211 24),Z4956,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5776 u124 124),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u24 Z2847 24),Z7087,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u92 Z605 92),Z4274,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u14 Z1527 14),Z5043,(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨(R u109 Z2319 109),(R Z6050 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3137 109),(R Z7769 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z932,Z4582,Z932,Z932⟩,⟨Z1771,Z5353,Z1771,Z1771⟩,⟨(R u113 Z2550 113),Z6438,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3373⟩⟩,⟨⟨⟨Z172,Z3758,Z172,Z172⟩,⟨(R (R Z1143 u88 88) u94 94),Z4866,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2025,Z5670,Z2025,Z2025⟩,⟨Z2772,(R (R Z6900 u64 64) u70 70),Z2772,Z2772⟩⟩,⟨⟨(R u16 Z364 16),Z4054,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1254,Z4975,Z1254,Z1254⟩,⟨(R u43 Z2216 43),(R Z5802 u112 112),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2883,(R Z7261 u94 94),Z2883,Z2883⟩⟩,⟨⟨Z724,(R Z4360 u124 124),Z724,Z724⟩,⟨Z1581,(R Z5203 u112 112),Z1581,Z1581⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6116,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3196,(R (R Z7796 u64 64) u94 94),Z3196,Z3196⟩⟩,⟨⟨Z984,(R Z4656 u112 112),Z984,Z984⟩,⟨(R u107 Z1828 107),Z5393,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),(R Z6588 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1025,Z4736,Z1025,Z1025⟩,⟨Z1888,Z5464,Z1888,Z1888⟩,⟨Z2654,Z6691,Z2654,Z2654⟩⟩,⟨⟨(R u1 Z206 1),Z3823,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1163,(R Z4926 u93 93),Z1163,Z1163⟩,⟨Z2062,(R (R Z5733 u93 93) u112 112),Z2062,Z2062⟩,⟨Z2803,(R (R Z6962 u70 70) u94 94),Z2803,Z2803⟩⟩,⟨⟨(R u14 Z472 14),Z4098,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1382 u28 28),(R Z5008 u93 93),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2240 107),(R Z5864 u112 112),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u90 Z2991 90),Z7514,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4514 u93 93),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1616,Z5268,Z1616,Z1616⟩,⟨(R u49 Z2499 49),Z6296,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3244⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3652,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1072,Z4774,Z1072,Z1072⟩,⟨Z1955,(R Z5527 u112 112),Z1955,Z1955⟩,⟨(R u49 Z2700 49),(R Z6763 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z324,Z3874,Z324,Z324⟩,⟨(R Z1197 u88 88),Z4943,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2087,Z5762,Z2087,Z2087⟩,⟨Z2831,(R Z7018 u70 70),Z2831,Z2831⟩⟩,⟨⟨(R u107 Z542 107),Z4214,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1456 92),Z5025,(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z5996 u94 94),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7601 u94 94),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z899,Z4566,Z899,Z899⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5305 u112 112),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2522,Z6384,Z2522,Z2522⟩,(R (R Z3313 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3713,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1105,Z4839,Z1105,Z1105⟩,⟨(R Z1994 u70 70),(R Z5579 u112 112),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2750,Z6857,Z2750,Z2750⟩⟩,⟨⟨Z349,(R Z4008 u93 93),Z349,Z349⟩,⟨(R u24 Z1216 24),Z4960,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2177,(R (R Z5780 u112 112) u124 124),Z2177,Z2177⟩,⟨(R u24 Z2856 24),(R Z7139 u94 94),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z4294 u112 112),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u14 Z1535 14),(R Z5047 u112 112),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u109 Z2323 109),(R (R Z6068 u70 70) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3153 u93 93),(R (R Z7775 u64 64) u94 94),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z945,Z4592,Z945,Z945⟩,⟨Z1779,(R (R Z5368 u93 93) u112 112),Z1779,Z1779⟩,⟨(R u113 Z2554 113),Z6504,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3434⟩⟩,⟨⟨⟨Z178,Z3762,Z178,Z178⟩,⟨(R (R (R Z1147 u70 70) u88 88) u94 94),(R Z4871 u112 112),(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,⟨Z2046,(R Z5688 u112 112),Z2046,Z2046⟩,⟨Z2776,(R (R Z6908 u70 70) u94 94),Z2776,Z2776⟩⟩,⟨⟨(R u24 Z369 24),Z4062,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1276 u26 26),(R Z4991 u93 93),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2223 43),Z5819,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2891 u88 88),(R Z7291 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z767,Z4382,Z767,Z767⟩,⟨Z1585,Z5223,Z1585,Z1585⟩,⟨(R u109 Z2360 109),(R Z6136 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3206 u94 94),(R Z7826 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z989,(R Z4684 u124 124),Z989,Z989⟩,⟨Z1850,(R Z5408 u112 112),Z1850,Z1850⟩,⟨(R u113 Z2614 113),(R (R Z6598 u64 64) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3524,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z996 24),(R (R Z4700 u112 112) u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1862,Z5414,Z1862,Z1862⟩,⟨Z2633,Z6612,Z2633,Z2633⟩⟩,⟨⟨Z185,Z3773,Z185,Z185⟩,⟨(R u24 Z1152 24),Z4885,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2051,(R Z5701 u112 112),Z2051,Z2051⟩,⟨Z2781,(R (R Z6937 u70 70) u94 94),Z2781,Z2781⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z4076,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u92 (R u90 Z1335 90) 92),(R Z4997 u112 112),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u107 Z2228 107),(R Z5831 u112 112),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2947,Z7415,Z2947,Z2947⟩⟩,⟨⟨Z776,(R Z4404 u112 112),Z776,Z776⟩,⟨Z1590,Z5233,Z1590,Z1590⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6176,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3211,(R Z7841 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1038 u88 88),Z4742,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 Z1899 45),Z5469,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2670,(R Z6712 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R Z244 u70 70),Z3847,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1186,Z4931,Z1186,Z1186⟩,⟨Z2067,(R (R Z5746 u93 93) u112 112),Z2067,Z2067⟩,⟨Z2816,(R Z6968 u70 70),Z2816,Z2816⟩⟩,⟨⟨(R u90 Z499 90),(R Z4104 u112 112),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1397,Z5013,Z1397,Z1397⟩,⟨(R u43 Z2245 43),(R Z5872 u124 124),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3009 43),(R Z7536 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4536 u93 93) u112 112),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1621 u93 93),Z5273,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2509 113),Z6320,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3668,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1094 u93 93),Z4785,(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1969,Z5545,Z1969,Z1969⟩,⟨(R u113 Z2714 113),(R Z6797 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z331,Z3880,Z331,Z331⟩,⟨(R u24 Z1204 24),Z4948,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2100 u112 112),Z5768,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2836,(R (R Z7030 u64 64) u70 70),Z2836,Z2836⟩⟩,⟨⟨(R u107 Z556 107),(R Z4234 u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1473,Z5035,Z1473,Z1473⟩,⟨(R u45 Z2309 45),(R Z6028 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3108 45),(R Z7611 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u90 Z920 90),(R Z4572 u112 112),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1742,Z5328,Z1742,Z1742⟩,⟨(R u49 Z2527 49),(R Z6416 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3324⟩⟩,⟨⟨⟨Z159,Z3722,Z159,Z159⟩,⟨(R u24 Z1110 24),Z4859,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2006,(R Z5662 u93 93),Z2006,Z2006⟩,⟨Z2762,Z6871,Z2762,Z2762⟩⟩,⟨⟨Z354,Z4016,Z354,Z354⟩,⟨(R u24 Z1221 24),Z4965,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2204,Z5785,Z2204,Z2204⟩,⟨Z2869,Z7167,Z2869,Z2869⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4314,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1574,Z5052,Z1574,Z1574⟩,⟨(R u109 Z2328 109),(R Z6086 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3181 u64 64),(R Z7782 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z967,Z4620,Z967,Z967⟩,⟨(R u43 Z1789 43),(R Z5377 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),(R Z6573 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3547,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1005,(R Z4712 u124 124),Z1005,Z1005⟩,⟨Z1879,(R Z5426 u112 112),Z1879,Z1879⟩,⟨Z2643,(R Z6626 u64 64),Z2643,Z2643⟩⟩,⟨⟨Z189,Z3800,Z189,Z189⟩,⟨(R u24 Z1156 24),(R Z4896 u112 112),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2055,(R Z5710 u93 93),Z2055,Z2055⟩,⟨Z2785,(R (R Z6945 u64 64) u70 70),Z2785,Z2785⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4081,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u92 (R u90 Z1348 90) 92),Z5001,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u107 Z2233 107),(R Z5846 u112 112),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2960,(R Z7456 u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4474,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨Z1603,(R Z5253 u112 112),Z1603,Z1603⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6200 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z35,Z3601,Z35,Z35⟩,⟨Z1051,(R Z4746 u112 112),Z1051,Z1051⟩,⟨(R u109 Z1925 109),(R Z5483 u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2677,(R Z6725 u70 70),Z2677,Z2677⟩⟩,⟨⟨Z270,Z3860,Z270,Z270⟩,⟨Z1190,Z4935,Z1190,Z1190⟩,⟨Z2075,Z5755,Z2075,Z2075⟩,⟨Z2820,(R (R Z7002 u70 70) u94 94),Z2820,Z2820⟩⟩,⟨⟨(R Z507 u78 78),(R Z4112 u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 (R u90 Z1442 90) 92),Z5017,(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨(R u43 Z2249 43),Z5960,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3042 107),Z7547,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4552 u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1625,(R Z5280 u112 112),Z1625,Z1625⟩,⟨(R u113 Z2513 113),Z6344,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3682,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1098 24),(R Z4796 u124 124),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1981,Z5550,Z1981,Z1981⟩,⟨Z2731,Z6812,Z2731,Z2731⟩⟩,⟨⟨Z335,Z3884,Z335,Z335⟩,⟨(R u24 Z1208 24),Z4952,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5772,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2840,(R (R Z7036 u64 64) u70 70),Z2840,Z2840⟩⟩,⟨⟨Z567,Z4246,Z567,Z567⟩,⟨Z1521,Z5040,Z1521,Z1521⟩,⟨(R u109 Z2315 109),(R Z6044 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3124 45),(R Z7700 u94 94),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R u90 Z924 90),(R Z4578 u124 124),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1768,Z5338,Z1768,Z1768⟩,⟨(R u49 Z2531 49),Z6426,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3352⟩⟩,⟨⟨⟨Z164,Z3739,Z164,Z164⟩,⟨Z1115,(R Z4863 u112 112),Z1115,Z1115⟩,⟨Z2020,(R Z5667 u112 112),Z2020,Z2020⟩,⟨Z2769,(R Z6887 u70 70),Z2769,Z2769⟩⟩,⟨⟨(R u24 Z359 24),(R Z4032 u112 112),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1225 24),Z4971,(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨(R u43 Z2212 43),(R Z5791 u112 112),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2877,(R Z7218 u94 94),Z2877,Z2877⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R Z4350 u112 112),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1578,Z5056,Z1578,Z1578⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6096 u70 70),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3186,(R Z7792 u94 94),Z3186,Z3186⟩⟩,⟨⟨Z980,Z4636,Z980,Z980⟩,⟨(R u107 Z1818 107),Z5381,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2588 49),(R Z6584 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3557,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,(R Z4728 u124 124),Z1019,Z1019⟩,⟨Z1885,(R (R Z5459 u93 93) u112 112),Z1885,Z1885⟩,⟨Z2648,Z6656,Z2648,Z2648⟩⟩,⟨⟨Z193,Z3813,Z193,Z193⟩,⟨Z1160,Z4922,Z1160,Z1160⟩,⟨Z2059,(R (R Z5714 u93 93) u124 124),Z2059,Z2059⟩,⟨Z2796,(R Z6955 u70 70),Z2796,Z2796⟩⟩,⟨⟨Z455,Z4088,Z455,Z455⟩,⟨Z1360,(R Z5005 u93 93),Z1360,Z1360⟩,⟨(R u107 Z2237 107),(R Z5856 u112 112),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u90 Z2982 90),(R Z7492 u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u16 Z786 16),(R Z4494 u112 112),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1607,(R (R Z5263 u93 93) u112 112),Z1607,Z1607⟩,⟨(R u49 Z2491 49),Z6220,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3239⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1064,Z4750,Z1064,Z1064⟩,⟨Z1943,(R Z5502 u112 112),Z1943,Z1943⟩,⟨(R u49 Z2682 49),(R Z6739 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z319,Z3866,Z319,Z319⟩,⟨Z1194,Z4940,Z1194,Z1194⟩,⟨Z2081,Z5759,Z2081,Z2081⟩,⟨Z2827,(R (R Z7006 u70 70) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u43 Z528 43),Z4200,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u92 (R u90 Z1450 90) 92),Z5021,(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,⟨(R u107 Z2270 107),Z5978,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3054,(R Z7598 u94 94),Z3054,Z3054⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4560,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u92 Z1658 92),(R Z5298 u112 112),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u113 Z2518 113),Z6360,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3694,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1102,Z4816,Z1102,Z1102⟩,⟨(R Z1991 u70 70),(R Z5572 u112 112),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2746,(R Z6850 u94 94),Z2746,Z2746⟩⟩,⟨⟨Z343,Z3976,Z343,Z343⟩,⟨(R u24 Z1212 24),Z4957,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2155,Z5777,Z2155,Z2155⟩,⟨(R u24 Z2850 24),Z7091,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u92 Z611 92),Z4276,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1528,(R Z5044 u124 124),Z1528,Z1528⟩,⟨(R u109 Z2320 109),(R Z6052 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3139 109),(R Z7770 u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z936,Z4584,Z936,Z936⟩,⟨Z1772,(R Z5358 u112 112),Z1772,Z1772⟩,⟨(R u113 Z2551 113),Z6440,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3378⟩⟩,⟨⟨⟨Z173,Z3759,Z173,Z173⟩,⟨(R (R Z1144 u70 70) u88 88),Z4867,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2032,Z5671,Z2032,Z2032⟩,⟨Z2773,(R Z6902 u70 70),Z2773,Z2773⟩⟩,⟨⟨(R u24 Z365 24),Z4056,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1266,(R Z4976 u124 124),Z1266,Z1266⟩,⟨(R u43 Z2217 43),(R Z5809 u112 112),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2888 u88 88),(R Z7262 u94 94),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u16 Z732 16),Z4364,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1582,Z5207,Z1582,Z1582⟩,⟨(R u45 Z2337 45),Z6118,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3198,Z7803,Z3198,Z3198⟩⟩,⟨⟨Z985,(R Z4674 u112 112),Z985,Z985⟩,⟨Z1837,(R Z5398 u112 112),Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R Z6594 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 Z1029 92),Z4737,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1889,Z5465,Z1889,Z1889⟩,⟨Z2660,Z6694,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z213 1),Z3825,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1164,Z4927,Z1164,Z1164⟩,⟨Z2063,(R (R Z5738 u93 93) u112 112),Z2063,Z2063⟩,⟨Z2804,(R Z6963 u70 70),Z2804,Z2804⟩⟩,⟨⟨(R u14 Z477 14),Z4100,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1383 u28 28),(R (R Z5009 u93 93) u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2241 107),(R Z5865 u112 112),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2992 90),(R Z7521 u64 64),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R Z4516 u93 93),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1617,Z5269,Z1617,Z1617⟩,⟨(R u49 Z2505 49),Z6298,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3246⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3653,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1089 u93 93),(R Z4779 u112 112),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1959,Z5531,Z1959,Z1959⟩,⟨Z2705,Z6779,Z2705,Z2705⟩⟩,⟨⟨Z325,Z3875,Z325,Z325⟩,⟨(R Z1198 u88 88),Z4944,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2088,(R Z5763 u112 112),Z2088,Z2088⟩,⟨Z2832,(R (R Z7021 u64 64) u70 70),Z2832,Z2832⟩⟩,⟨⟨(R u107 Z545 107),Z4215,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R u92 Z1464 92) u124 124),Z5029,(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R u45 Z2299 45),Z6000,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3076 u28 28),(R Z7602 u94 94),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R Z904 u26 26),Z4568,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5306 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2523 49),Z6392,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3314 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3715,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1106 24),(R Z4844 u112 112),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R Z1995 u70 70),(R Z5580 u112 112),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2754,Z6863,Z2754,Z2754⟩⟩,⟨⟨Z350,Z4009,Z350,Z350⟩,⟨(R u24 Z1217 24),(R Z4961 u112 112),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2178,(R Z5781 u112 112),Z2178,Z2178⟩,⟨(R u24 Z2859 24),(R Z7140 u94 94),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R Z4295 u112 112),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u14 Z1539 14),(R (R Z5048 u112 112) u124 124),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u109 Z2324 109),(R Z6070 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,(R Z7776 u94 94),Z3158,Z3158⟩⟩,⟨⟨Z957,Z4600,Z957,Z957⟩,⟨Z1780,(R Z5372 u93 93),Z1780,Z1780⟩,⟨(R u113 Z2555 113),(R Z6569 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3437⟩⟩,⟨⟨⟨Z179,Z3763,Z179,Z179⟩,⟨Z1148,Z4872,Z1148,Z1148⟩,⟨Z2047,(R Z5693 u112 112),Z2047,Z2047⟩,⟨Z2777,(R Z6912 u70 70),Z2777,Z2777⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z4064,(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨(R Z1279 u26 26),Z4992,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2224 43),(R Z5823 u112 112),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2892 u88 88),(R Z7402 u94 94),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z772 u80 80),Z4384,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1586,(R Z5224 u93 93),Z1586,Z1586⟩,⟨(R u109 Z2361 109),Z6140,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3207 u94 94),Z7833,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u24 Z990 24),Z4692,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1853,(R (R Z5409 u112 112) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2616 113),(R (R Z6599 u64 64) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3525,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z999,(R Z4704 u112 112),Z999,Z999⟩,⟨Z1863,Z5417,Z1863,Z1863⟩,⟨Z2636,Z6616,Z2636,Z2636⟩⟩,⟨⟨Z186,Z3774,Z186,Z186⟩,⟨(R u24 Z1153 24),(R Z4889 u112 112),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2052,Z5707,Z2052,Z2052⟩,⟨Z2782,(R Z6938 u70 70),Z2782,Z2782⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z4077 u93 93),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u92 (R u90 Z1336 90) 92),Z4998,(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u107 Z2229 107),(R Z5838 u112 112),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2949,Z7419,Z2949,Z2949⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4408,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1591,Z5234,Z1591,Z1591⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6180,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3229,Z7843,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,Z4743,Z1042,Z1042⟩,⟨Z1913,(R Z5470 u124 124),Z1913,Z1913⟩,⟨Z2673,(R Z6713 u70 70),Z2673,Z2673⟩⟩,⟨⟨(R u14 Z261 14),Z3854,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1187,(R Z4932 u112 112),Z1187,Z1187⟩,⟨Z2068,(R Z5752 u93 93),Z2068,Z2068⟩,⟨Z2817,(R Z6969 u70 70),Z2817,Z2817⟩⟩,⟨⟨Z500,Z4106,Z500,Z500⟩,⟨Z1412,Z5014,Z1412,Z1412⟩,⟨(R u43 Z2246 43),Z5903,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3018 43),(R (R Z7538 u64 64) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u16 Z797 16),(R Z4540 u93 93),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R Z1622 u93 93),(R Z5274 u124 124),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u113 Z2510 113),Z6332,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3671,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,Z4789,Z1095,Z1095⟩,⟨Z1970,(R Z5546 u112 112),Z1970,Z1970⟩,⟨(R u113 Z2720 113),Z6800,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z332,Z3881,Z332,Z332⟩,⟨(R u24 Z1205 24),(R Z4949 u124 124),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2101 u112 112),(R Z5769 u112 112),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2837,(R Z7032 u70 70),Z2837,Z2837⟩⟩,⟨⟨(R u107 Z557 107),(R Z4236 u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1477,Z5036,Z1477,Z1477⟩,⟨(R u45 Z2312 45),(R Z6034 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3115 45),(R Z7622 u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z921,Z4574,Z921,Z921⟩,⟨Z1748,(R Z5329 u93 93),Z1748,Z1748⟩,⟨(R u49 Z2528 49),Z6418,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3325⟩⟩,⟨⟨⟨Z160,Z3733,Z160,Z160⟩,⟨(R u24 Z1111 24),Z4860,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2012,Z5663,Z2012,Z2012⟩,⟨Z2763,Z6872,Z2763,Z2763⟩⟩,⟨⟨(R u16 Z355 16),(R Z4029 u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u24 Z1222 24),Z4967,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2205,(R Z5786 u124 124),Z2205,Z2205⟩,⟨Z2871,(R Z7193 u94 94),Z2871,Z2871⟩⟩,⟨⟨(R u16 (R u14 Z674 14) 16),(R Z4326 u93 93),(R u16 (R u14 Z674 14) 16),(R u16 (R u14 Z674 14) 16)⟩,⟨Z1575,Z5053,Z1575,Z1575⟩,⟨(R u45 Z2330 45),(R Z6088 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3182 u64 64),(R (R Z7786 u64 64) u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z968,Z4626,Z968,Z968⟩,⟨(R u43 Z1792 43),Z5378,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2577 49),(R Z6574 u94 94),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3550,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1008 24),Z4716,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1882,Z5444,Z1882,Z1882⟩,⟨Z2645,(R Z6628 u64 64),Z2645,Z2645⟩⟩,⟨⟨Z190,Z3803,Z190,Z190⟩,⟨(R u24 Z1157 24),(R Z4897 u112 112),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2056,(R Z5711 u93 93),Z2056,Z2056⟩,⟨Z2786,(R (R Z6950 u70 70) u94 94),Z2786,Z2786⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4082,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u92 (R u90 Z1349 90) 92),(R Z5002 u93 93),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u107 Z2234 107),(R Z5853 u112 112),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2971 u26 26),(R Z7457 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u16 Z782 16),Z4476,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1604,Z5256,Z1604,Z1604⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6204,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3606,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1056,Z4747,Z1056,Z1056⟩,⟨(R u109 Z1930 109),(R Z5494 u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2678 u124 124),(R Z6726 u70 70),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z300,Z3861,Z300,Z300⟩,⟨Z1191,Z4936,Z1191,Z1191⟩,⟨Z2076,(R Z5756 u112 112),Z2076,Z2076⟩,⟨Z2821,(R (R Z7003 u70 70) u94 94),Z2821,Z2821⟩⟩,⟨⟨Z512,Z4114,Z512,Z512⟩,⟨(R u92 Z1444 92),(R Z5018 u124 124),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u43 Z2250 43),Z5964,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3044 107),Z7552,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4554,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u24 Z1627 24),(R Z5287 u112 112),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u113 Z2514 113),(R Z6348 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3292⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3683,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1099 24),Z4797,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1983,(R Z5554 u112 112),Z1983,Z1983⟩,⟨Z2734,Z6833,Z2734,Z2734⟩⟩,⟨⟨Z336,Z3885,Z336,Z336⟩,⟨(R u24 Z1209 24),Z4954,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5774 u112 112),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2841,(R Z7073 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R Z589 u28 28),Z4248,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u14 Z1522 14),Z5041,(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨(R u109 Z2316 109),(R Z6046 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3125 45),(R Z7722 u64 64),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u90 Z926 90),(R Z4579 u124 124),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1769,Z5339,Z1769,Z1769⟩,⟨(R u49 Z2532 49),Z6430,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3353⟩⟩,⟨⟨⟨Z166,Z3741,Z166,Z166⟩,⟨Z1128,Z4864,Z1128,Z1128⟩,⟨Z2021,Z5668,Z2021,Z2021⟩,⟨Z2770,(R (R Z6892 u70 70) u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z4036,(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨(R u24 Z1226 24),Z4973,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R u43 Z2213 43),Z5792,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2878,Z7225,Z2878,Z2878⟩⟩,⟨⟨(R u14 Z688 14),(R Z4352 u112 112),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1579,(R Z5197 u93 93),Z1579,Z1579⟩,⟨(R u45 Z2334 45),(R (R Z6098 u64 64) u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3189,(R (R Z7793 u64 64) u94 94),Z3189,Z3189⟩⟩,⟨⟨Z981,(R Z4640 u124 124),Z981,Z981⟩,⟨(R u107 Z1819 107),(R Z5385 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2591 49),(R Z6585 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3559,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 Z1023 92),Z4734,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1886,(R Z5460 u93 93),Z1886,Z1886⟩,⟨Z2651,(R Z6686 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z195 1),Z3816,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1161,Z4923,Z1161,Z1161⟩,⟨Z2060,(R Z5715 u93 93),Z2060,Z2060⟩,⟨Z2797,(R Z6956 u70 70),Z2797,Z2797⟩⟩,⟨⟨Z459,Z4092,Z459,Z459⟩,⟨Z1371,(R Z5006 u93 93),Z1371,Z1371⟩,⟨(R u107 Z2238 107),Z5862,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2989,Z7493,Z2989,Z2989⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z4496 u112 112),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1608,(R Z5266 u93 93),Z1608,Z1608⟩,⟨(R u49 Z2492 49),Z6226,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3241⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1065,Z4772,Z1065,Z1065⟩,⟨Z1944,(R Z5521 u93 93),Z1944,Z1944⟩,⟨(R u49 Z2688 49),Z6742,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z321,Z3868,Z321,Z321⟩,⟨(R Z1195 u88 88),(R Z4941 u93 93),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2082,Z5760,Z2082,Z2082⟩,⟨Z2828,(R (R Z7007 u70 70) u94 94),Z2828,Z2828⟩⟩,⟨⟨(R u43 Z531 43),(R Z4212 u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 (R u90 Z1451 90) 92),Z5023,(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,⟨(R u107 Z2272 107),Z5988,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3073 u64 64),(R Z7599 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4562,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1675 u80 80) u88 88) u94 94),(R Z5303 u112 112),(R (R (R Z1675 u80 80) u88 88) u94 94),(R (R (R Z1675 u80 80) u88 88) u94 94)⟩,⟨(R u113 Z2520 113),(R Z6368 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1103,(R Z4821 u112 112),Z1103,Z1103⟩,⟨(R Z1992 u70 70),(R Z5577 u112 112),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2748,(R Z6851 u94 94),Z2748,Z2748⟩⟩,⟨⟨Z344,Z3984,Z344,Z344⟩,⟨(R u24 Z1213 24),Z4958,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2175,Z5778,Z2175,Z2175⟩,⟨Z2852,(R Z7098 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R Z613 u80 80),Z4284,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u14 Z1529 14),Z5045,(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u109 Z2321 109),(R Z6058 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3143 109),(R Z7771 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z941,Z4586,Z941,Z941⟩,⟨Z1775,Z5362,Z1775,Z1775⟩,⟨(R u113 Z2552 113),(R Z6446 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3382⟩⟩,⟨⟨⟨Z174,Z3760,Z174,Z174⟩,⟨(R (R (R Z1145 u70 70) u88 88) u94 94),Z4868,(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,⟨Z2043,(R Z5675 u112 112),Z2043,Z2043⟩,⟨Z2774,(R Z6903 u70 70),Z2774,Z2774⟩⟩,⟨⟨Z366,Z4058,Z366,Z366⟩,⟨Z1267,Z4977,Z1267,Z1267⟩,⟨(R u43 Z2218 43),(R Z5810 u112 112),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2889 u88 88),(R (R Z7264 u64 64) u94 94),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z750,Z4366,Z750,Z750⟩,⟨Z1583,Z5212,Z1583,Z1583⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6120,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3201,Z7818,Z3201,Z3201⟩⟩,⟨⟨Z986,(R Z4676 u112 112),Z986,Z986⟩,⟨Z1847,(R Z5403 u112 112),Z1847,Z1847⟩,⟨(R u113 Z2605 113),(R Z6596 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 Z1030 92),Z4739,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1890,Z5466,Z1890,Z1890⟩,⟨Z2661,(R Z6698 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1165,Z4928,Z1165,Z1165⟩,⟨Z2064,(R (R Z5743 u93 93) u112 112),Z2064,Z2064⟩,⟨Z2807,(R Z6964 u70 70),Z2807,Z2807⟩⟩,⟨⟨(R u90 Z488 90),(R Z4101 u112 112),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1385 u28 28),(R Z5010 u93 93),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2242,(R (R Z5866 u112 112) u124 124),Z2242,Z2242⟩,⟨(R Z2993 u124 124),(R Z7531 u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R Z4520 u93 93),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1618,Z5270,Z1618,Z1618⟩,⟨(R u113 Z2506 113),Z6308,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3250⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3654,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1090 u93 93),Z4780,(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1962,(R Z5532 u93 93),Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R Z6784 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z328,Z3876,Z328,Z328⟩,⟨(R Z1199 u88 88),Z4945,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2091,(R Z5765 u124 124),Z2091,Z2091⟩,⟨Z2833,(R Z7023 u70 70),Z2833,Z2833⟩⟩,⟨⟨(R u107 Z547 107),Z4216,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1467,Z5030,Z1467,Z1467⟩,⟨(R u45 Z2300 45),Z6008,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7603 u94 94),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R Z905 u26 26),(R Z4569 u112 112),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5312,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6400 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R (R Z3315 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1107 24),(R Z4849 u93 93),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1996,(R Z5653 u93 93),Z1996,Z1996⟩,⟨Z2757,(R Z6868 u64 64),Z2757,Z2757⟩⟩,⟨⟨Z351,Z4010,Z351,Z351⟩,⟨(R u24 Z1218 24),Z4962,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2201,(R Z5782 u112 112),Z2201,Z2201⟩,⟨(R Z2861 u64 64),(R Z7142 u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4296 u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1541 u26 26),(R Z5049 u112 112),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 Z2325 109),(R Z6072 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3176,(R Z7777 u94 94),Z3176,Z3176⟩⟩,⟨⟨Z958,(R Z4604 u112 112),Z958,Z958⟩,⟨Z1781,Z5373,Z1781,Z1781⟩,⟨(R u113 Z2556 113),(R Z6570 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3452⟩⟩,⟨⟨⟨Z180,Z3765,Z180,Z180⟩,⟨(R u24 Z1149 24),Z4876,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2048,(R Z5698 u112 112),Z2048,Z2048⟩,⟨Z2778,(R Z6913 u70 70),Z2778,Z2778⟩⟩,⟨⟨(R u24 Z372 24),Z4066,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u90 Z1284 90),Z4994,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2225 43),(R Z5828 u112 112),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u49 Z2902 49),Z7405,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z773 u80 80),Z4392,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1587,Z5225,Z1587,Z1587⟩,⟨(R u109 Z2363 109),Z6152,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3208 u94 94),Z7834,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z992,(R Z4694 u112 112),Z992,Z992⟩,⟨Z1856,(R Z5410 u112 112),Z1856,Z1856⟩,⟨(R u113 Z2617 113),(R (R Z6600 u64 64) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3545,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1001 24),(R Z4706 u112 112),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1875,(R Z5420 u93 93),Z1875,Z1875⟩,⟨Z2637,Z6620,Z2637,Z2637⟩⟩,⟨⟨Z187,Z3795,Z187,Z187⟩,⟨(R u24 Z1154 24),(R Z4894 u112 112),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2053,(R Z5708 u93 93),Z2053,Z2053⟩,⟨Z2783,(R Z6941 u70 70),Z2783,Z2783⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4079 u93 93),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u92 (R u90 Z1337 90) 92),(R Z4999 u124 124),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u107 Z2230 107),(R (R Z5844 u112 112) u124 124),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2957,(R Z7422 u64 64),Z2957,Z2957⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z4412 u124 124),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1592,(R Z5247 u93 93),Z1592,Z1592⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6182,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3232 u64 64),(R Z7845 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,Z4744,Z1044,Z1044⟩,⟨(R u109 Z1918 109),Z5471,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2675 u124 124),(R Z6717 u70 70),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u14 Z262 14),Z3858,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1188,Z4933,Z1188,Z1188⟩,⟨Z2069,Z5753,Z2069,Z2069⟩,⟨Z2818,(R (R Z6970 u64 64) u70 70),Z2818,Z2818⟩⟩,⟨⟨(R u90 Z501 90),Z4108,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u92 (R u90 Z1440 90) 92),Z5015,(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,⟨(R u43 Z2247 43),(R Z5954 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3037 107),Z7543,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4544 u93 93) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1623,Z5275,Z1623,Z1623⟩,⟨(R u113 Z2511 113),Z6336,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1096 24),(R Z4794 u112 112),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1975,Z5547,Z1975,Z1975⟩,⟨(R u113 Z2725 113),Z6801,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z333,Z3882,Z333,Z333⟩,⟨(R u24 Z1206 24),Z4950,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2102,Z5770,Z2102,Z2102⟩,⟨Z2838,(R (R Z7033 u64 64) u70 70),Z2838,Z2838⟩⟩,⟨⟨(R u107 Z558 107),Z4240,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1489,(R Z5037 u112 112),Z1489,Z1489⟩,⟨(R u109 Z2313 109),(R Z6036 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 Z3119 45),(R Z7626 u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z922,Z4576,Z922,Z922⟩,⟨Z1754,Z5330,Z1754,Z1754⟩,⟨(R u49 Z2529 49),Z6420,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3328⟩⟩,⟨⟨⟨Z161,Z3735,Z161,Z161⟩,⟨Z1112,Z4861,Z1112,Z1112⟩,⟨Z2017,Z5664,Z2017,Z2017⟩,⟨Z2764,(R Z6873 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u24 Z356 24),(R Z4030 u112 112),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1223 24),(R Z4968 u93 93),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2206,(R Z5787 u124 124),Z2206,Z2206⟩,⟨Z2872,(R Z7206 u94 94),Z2872,Z2872⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4330,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1576,(R Z5054 u124 124),Z1576,Z1576⟩,⟨(R u45 Z2331 45),(R Z6090 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3184 u64 64),(R Z7788 u94 94),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z969,Z4628,Z969,Z969⟩,⟨(R u43 Z1793 43),(R Z5379 u124 124),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2578 49),(R Z6576 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3551,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 Z1017 92),Z4720,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1883,(R Z5449 u112 112),Z1883,Z1883⟩,⟨Z2646,Z6638,Z2646,Z2646⟩⟩,⟨⟨Z191,Z3810,Z191,Z191⟩,⟨(R u24 Z1158 24),Z4899,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2057,(R (R Z5712 u93 93) u112 112),Z2057,Z2057⟩,⟨Z2787,(R Z6951 u70 70),Z2787,Z2787⟩⟩,⟨⟨Z406,Z4083,Z406,Z406⟩,⟨(R u90 Z1353 90),(R Z5003 u93 93),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2235 107),(R (R Z5854 u112 112) u124 124),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2978,(R (R Z7460 u64 64) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u16 Z783 16),Z4484,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1605,Z5257,Z1605,Z1605⟩,⟨(R Z2456 u64 64),Z6216,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1057,(R Z4748 u124 124),Z1057,Z1057⟩,⟨(R u109 Z1931 109),(R Z5499 u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2679 u124 124),(R Z6727 u70 70),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z310,Z3862,Z310,Z310⟩,⟨Z1192,Z4937,Z1192,Z1192⟩,⟨Z2078,Z5757,Z2078,Z2078⟩,⟨Z2822,(R (R Z7004 u70 70) u94 94),Z2822,Z2822⟩⟩,⟨⟨(R u43 Z521 43),Z4116,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u92 Z1445 92),Z5019,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u43 Z2251 43),Z5972,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3045 107),Z7561,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4556,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u24 (R u16 Z1633 16) 24),Z5291,(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨(R u113 Z2515 113),Z6350,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1100,Z4803,Z1100,Z1100⟩,⟨Z1986,(R Z5561 u112 112),Z1986,Z1986⟩,⟨Z2737,(R Z6848 u94 94),Z2737,Z2737⟩⟩,⟨⟨Z340,Z3886,Z340,Z340⟩,⟨(R u24 Z1210 24),(R Z4955 u93 93),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5775,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u24 Z2844 24),(R Z7086 u94 94),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u92 Z599 92),Z4252,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1523,(R Z5042 u112 112),Z1523,Z1523⟩,⟨(R u109 Z2317 109),(R Z6048 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3134 109),Z7727,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u90 Z927 90),(R Z4580 u124 124),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1770,(R Z5352 u93 93),Z1770,Z1770⟩,⟨(R u113 Z2549 113),Z6434,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3357⟩⟩,⟨⟨⟨Z167,Z3756,Z167,Z167⟩,⟨(R (R (R Z1142 u70 70) u88 88) u94 94),(R Z4865 u124 124),(R (R (R Z1142 u70 70) u88 88) u94 94),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,⟨Z2022,(R Z5669 u124 124),Z2022,Z2022⟩,⟨Z2771,(R Z6898 u70 70),Z2771,Z2771⟩⟩,⟨⟨(R u24 Z363 24),(R Z4040 u124 124),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u24 Z1227 24),(R Z4974 u112 112),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨(R u43 Z2214 43),Z5798,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2880,(R Z7260 u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u14 Z696 14),(R Z4358 u124 124),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨Z1580,Z5198,Z1580,Z1580⟩,⟨(R u45 Z2335 45),Z6112,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3195,(R (R Z7795 u64 64) u94 94),Z3195,Z3195⟩⟩,⟨⟨Z983,Z4648,Z983,Z983⟩,⟨(R u107 Z1827 107),(R Z5392 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),(R Z6586 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3561,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 Z1024 92),Z4735,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1887,(R Z5463 u93 93),Z1887,Z1887⟩,⟨Z2653,(R Z6688 u64 64),Z2653,Z2653⟩⟩,⟨⟨(R u1 Z200 1),Z3818,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1162,Z4925,Z1162,Z1162⟩,⟨Z2061,(R Z5716 u93 93),Z2061,Z2061⟩,⟨Z2801,(R (R Z6958 u64 64) u70 70),Z2801,Z2801⟩⟩,⟨⟨(R u14 Z466 14),Z4096,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1381 u28 28),(R (R Z5007 u93 93) u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2239 107),(R (R Z5863 u112 112) u124 124),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2990 90),(R Z7500 u64 64),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R Z4504 u124 124),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1615,(R Z5267 u93 93),Z1615,Z1615⟩,⟨(R u49 Z2495 49),Z6228,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3242⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1071,(R Z4773 u93 93),Z1071,Z1071⟩,⟨Z1946,Z5522,Z1946,Z1946⟩,⟨(R u49 Z2694 49),Z6758,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z323,Z3873,Z323,Z323⟩,⟨(R Z1196 u88 88),Z4942,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2085,Z5761,Z2085,Z2085⟩,⟨Z2830,(R (R (R Z7008 u64 64) u70 70) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u43 Z532 43),Z4213,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u92 (R u90 Z1453 90) 92),(R Z5024 u112 112),(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨(R u107 Z2277 107),(R Z5993 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7600 u94 94),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z883,Z4564,Z883,Z883⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5304 u112 112) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),Z6372,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1104,Z4825,Z1104,Z1104⟩,⟨(R Z1993 u70 70),(R (R Z5578 u112 112) u124 124),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2749,(R (R Z6855 u64 64) u94 94),Z2749,Z2749⟩⟩,⟨⟨Z346,Z3996,Z346,Z346⟩,⟨(R u24 Z1214 24),Z4959,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2176,(R Z5779 u112 112),Z2176,Z2176⟩,⟨(R u24 Z2853 24),(R Z7137 u94 94),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z618,(R Z4293 u112 112),Z618,Z618⟩,⟨(R u14 Z1533 14),Z5046,(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u109 Z2322 109),(R (R Z6066 u70 70) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3145 109),(R Z7773 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z944,Z4588,Z944,Z944⟩,⟨Z1778,(R Z5363 u93 93),Z1778,Z1778⟩,⟨(R u113 Z2553 113),(R Z6448 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3388⟩⟩,⟨⟨⟨Z176,Z3761,Z176,Z176⟩,⟨(R (R Z1146 u70 70) u94 94),Z4869,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2044,(R Z5682 u112 112),Z2044,Z2044⟩,⟨Z2775,(R Z6904 u70 70),Z2775,Z2775⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z4060,(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨(R Z1275 u26 26),Z4978,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2222 43),Z5816,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2890 u88 88),(R Z7286 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z764,(R Z4380 u93 93),Z764,Z764⟩,⟨Z1584,(R Z5217 u112 112),Z1584,Z1584⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6133 u94 94),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3205,(R Z7822 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z988,Z4680,Z988,Z988⟩,⟨Z1849,Z5404,Z1849,Z1849⟩,⟨(R u113 Z2613 113),(R (R Z6597 u64 64) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3578,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1031,(R Z4740 u93 93),Z1031,Z1031⟩,⟨(R u45 Z1892 45),Z5467,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2664,(R Z6700 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z237 65),Z3830,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1167,Z4929,Z1167,Z1167⟩,⟨Z2065,(R (R (R Z5744 u93 93) u112 112) u124 124),Z2065,Z2065⟩,⟨Z2810,(R Z6966 u70 70),Z2810,Z2810⟩⟩,⟨⟨Z489,(R Z4102 u112 112),Z489,Z489⟩,⟨(R u92 Z1388 92),(R Z5011 u93 93),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2243 43),(R (R Z5867 u112 112) u124 124),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2999,(R Z7533 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z4532 u93 93),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R Z1619 u93 93),Z5271,(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u113 Z2507 113),(R Z6314 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1091,(R Z4781 u124 124),Z1091,Z1091⟩,⟨Z1965,(R (R Z5537 u93 93) u112 112),Z1965,Z1965⟩,⟨(R u113 Z2712 113),Z6787,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z329,Z3878,Z329,Z329⟩,⟨(R u24 Z1202 24),Z4946,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2094,Z5766,Z2094,Z2094⟩,⟨Z2834,(R (R Z7026 u64 64) u70 70),Z2834,Z2834⟩⟩,⟨⟨(R u107 Z548 107),Z4220,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1468,(R Z5031 u112 112),Z1468,Z1468⟩,⟨(R u45 Z2306 45),Z6012,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7604 u64 64) u94 94),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z906,(R Z4570 u112 112),Z906,Z906⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5317,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6413 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨⟨Z139,Z3718,Z139,Z139⟩,⟨(R u24 Z1108 24),(R (R Z4854 u93 93) u112 112),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1999,(R (R Z5658 u93 93) u112 112),Z1999,Z1999⟩,⟨Z2758,Z6869,Z2758,Z2758⟩⟩,⟨⟨Z352,Z4011,Z352,Z352⟩,⟨(R u24 Z1219 24),(R Z4963 u124 124),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2202,(R Z5783 u124 124),Z2202,Z2202⟩,⟨Z2867,(R (R Z7144 u64 64) u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u109 Z657 109),Z4300,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1572,(R Z5050 u112 112),Z1572,Z1572⟩,⟨(R u109 Z2326 109),(R Z6074 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3179 u64 64),(R Z7778 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z959,Z4608,Z959,Z959⟩,⟨Z1782,Z5374,Z1782,Z1782⟩,⟨(R u113 Z2557 113),(R Z6571 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3458⟩⟩,⟨⟨⟨Z182,Z3769,Z182,Z182⟩,⟨(R u24 Z1150 24),(R Z4878 u112 112),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z2049,(R (R Z5699 u112 112) u124 124),Z2049,Z2049⟩,⟨Z2779,(R (R Z6916 u64 64) u70 70),Z2779,Z2779⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z4068,(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨(R u90 Z1290 90),Z4995,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u107 Z2226 107),(R (R Z5829 u112 112) u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2942,Z7406,Z2942,Z2942⟩⟩,⟨⟨(R Z774 u80 80),Z4400,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1588,Z5229,Z1588,Z1588⟩,⟨(R (R Z2381 u78 78) u112 112),Z6160,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R Z3209 u94 94),(R Z7836 u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z993,(R Z4696 u112 112),Z993,Z993⟩,⟨Z1858,(R Z5411 u112 112),Z1858,Z1858⟩,⟨Z2626,Z6604,Z2626,Z2626⟩,Z3521⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30149 ok30149)
