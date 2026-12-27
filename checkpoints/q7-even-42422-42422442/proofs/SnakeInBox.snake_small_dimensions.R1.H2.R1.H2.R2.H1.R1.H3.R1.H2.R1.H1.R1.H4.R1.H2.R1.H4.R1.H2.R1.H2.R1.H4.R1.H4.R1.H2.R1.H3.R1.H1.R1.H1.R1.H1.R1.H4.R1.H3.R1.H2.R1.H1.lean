import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s38511 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178773) (lf 8707908112678497615880) (lf 57349)) (node (lf 88521357615247) (lf 13087719478) (lf 8707908134668730171440) (lf 88521357615247)) (node (lf 128106595147973) (lf 1008893184392282140) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 139652204838996) (lf 15638257831) (lf 15638257831))) (node (node (lf 22541666230281) (lf 3227973) (lf 130851279847436) (lf 22541666230281)) (node (lf 10994736873683535806474) (lf 1117004870861127756) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1071978770998050958) (lf 1135030259721961500) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 132507057627309) (lf 1144030867007455316) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 43432789811215) (lf 3449251) (lf 1044926383753330726) (lf 43432789811215)) (node (lf 131954281685136) (lf 105562780467216) (lf 131954281685136) (lf 131954281685136)) (node (lf 16711885013) (lf 9372062969021915398174) (lf 16711885013) (lf 16711885013)) (node (lf 16577880243) (lf 1044957719029415956) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182728842672787832836) (lf 1335324) (lf 97867541135396) (lf 10182728842672787832836)) (node (lf 1423205656265326620) (lf 1134990677302902808) (lf 1423205656265326620) (lf 1423205656265326620)) (node (lf 12986944728738600517712) (lf 927851485944463404) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8389615723) (lf 1062977070374420584) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1204363) (lf 3473695) (lf 81373255860236) (lf 1204363)) (node (lf 106113677861009) (lf 15033983072) (lf 1044942872669454404) (lf 106113677861009)) (node (lf 7181295691) (lf 12885426204) (lf 7181295691) (lf 7181295691)) (node (lf 136904835915977) (lf 8855301946572114755638) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1006739467) (lf 3424597) (lf 8781415869095107444750) (lf 1006739467)) (node (lf 3288703013) (lf 1135043456478969976) (lf 3288703013) (lf 3288703013)) (node (lf 1728707) (lf 94568603549726) (lf 1728707) (lf 1728707)) (node (lf 69826438291535) (lf 9372081032898448162936) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 927828394254614662) (lf 3473791) (lf 96767761317936) (lf 927828394254614662)) (node (lf 16443138197) (lf 8265006115321614434320) (lf 16443138197) (lf 16443138197)) (node (lf 679963) (lf 954863182198259752) (lf 679963) (lf 679963)) (node (lf 16980549875) (lf 1826976) (lf 16980549875) (lf 16980549875))) (node (node (lf 3691175943) (lf 131954482479132) (lf 6494019617145101828134) (lf 3691175943)) (node (lf 140200551833759) (lf 113259898847256) (lf 140200551833759) (lf 140200551833759)) (node (lf 106994141370981130044981282) (lf 9150593961442522431532) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088513050675347548) (lf 8559919828922833928200) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 9463472261) (lf 3195179) (lf 8560027917512914272268) (lf 9463472261)) (node (lf 1400995) (lf 918841538581725238) (lf 130857453863016) (lf 1400995)) (node (lf 100344827939109294114947140) (lf 1135007169977434140) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960491) (lf 954873085050912832) (lf 7449960491) (lf 7449960491))) (node (node (lf 42332338626571) (lf 3490145) (lf 1071944682177413140) (lf 42332338626571)) (node (lf 130304007577765) (lf 109960826683408) (lf 130304007577765) (lf 130304007577765)) (node (lf 729159) (lf 116558836432926) (lf 729159) (lf 729159)) (node (lf 62129856946281) (lf 950340894631034892) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035389090457605734408) (lf 109964250185744) (lf 1310800) (lf 10035389090457605734408)) (node (lf 12819292327) (lf 711652306021744664) (lf 12819292327) (lf 12819292327)) (node (lf 2056395) (lf 1135019264605519912) (lf 2056395) (lf 2056395)) (node (lf 8523800691) (lf 14161330214) (lf 8523800691) (lf 8523800691))) (node (node (lf 1261056275853246472) (lf 918841536971112478) (lf 6567833617236861780010) (lf 1261056275853246472)) (node (lf 1663171) (lf 8265006119719660945432) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 13423345728) (lf 1876069) (lf 1876069)) (node (lf 1148555360443678942) (lf 87970057682952) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4764852231) (lf 3506487) (lf 96766418878476) (lf 4764852231)) (node (lf 1035927981061849222) (lf 1008913531800387648) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062970472097464460) (lf 136352864600092) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727060930605) (lf 9298113881832055013440) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112711552835723) (lf 3285391) (lf 134150351650836) (lf 112711552835723)) (node (lf 62126769446953) (lf 819734300642836496) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728663) (lf 7822284265248361283614) (lf 1728663) (lf 1728663)) (node (lf 132507192107185) (lf 14161117196) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 792721505079361672) (lf 878307490654584856) (lf 91270471270436) (lf 792721505079361672)) (node (lf 16845889707) (lf 7084261376612771282968) (lf 16845889707) (lf 16845889707)) (node (lf 15101305037) (lf 113261241024556) (lf 15101305037) (lf 15101305037)) (node (lf 1693419988264583272) (lf 122608297836606) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 2080595979) (lf 131954482479144) (lf 130853293113386) (lf 2080595979)) (node (lf 8412670172896167502018) (lf 9298167903037351002136) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 116561923440716) (lf 15906676933) (lf 15906676933)) (node (lf 3514795) (lf 7010510420318724866056) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155659) (lf 3408153) (lf 129751499767816) (lf 155659)) (node (lf 105014031999119) (lf 13087801408) (lf 9003074054247129382960) (lf 105014031999119)) (node (lf 128106595131529) (lf 327708) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 139653010145376) (lf 16577781927) (lf 16577781927))) (node (node (lf 110511187370119) (lf 3293511) (lf 792721504877281294) (lf 110511187370119)) (node (lf 1053936882281627786) (lf 1117009268907638868) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62127843434573) (lf 1144046255204073500) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127393965) (lf 1144052857240010876) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 87420906365067) (lf 3187075) (lf 11141382182) (lf 87420906365067)) (node (lf 1378164161560985618) (lf 123154966773776) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 15101272217) (lf 12885426216) (lf 15101272217) (lf 15101272217)) (node (lf 68727597867123) (lf 14161182740) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14295408787) (lf 107214597963804) (lf 8560172045895129923620) (lf 14295408787)) (node (lf 69823350956063) (lf 900814493674995736) (lf 69823350956063) (lf 69823350956063)) (node (lf 123709890961569) (lf 1144024268058640428) (lf 123709890961569) (lf 123709890961569)) (node (lf 17114833147) (lf 1071986468652433516) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1597587) (lf 3195173) (lf 792721504743063564) (lf 1597587)) (node (lf 864779649745617040) (lf 16643981347) (lf 130855037943876) (lf 864779649745617040)) (node (lf 15772278987) (lf 14227767324) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803273) (lf 954873084379824182) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 80396297311661228071944203) (lf 3359063) (lf 107761669537806) (lf 80396297311661228071944203)) (node (lf 59926672416781) (lf 6346364587667236257808) (lf 59926672416781) (lf 59926672416781)) (node (lf 64327135043605) (lf 7600833264370896437278) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735783) (lf 1004392885984198664) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 44531361898509) (lf 107214597963811) (lf 1098975076840013872) (lf 44531361898509)) (node (lf 16443023509) (lf 9371810759746200797200) (lf 16443023509) (lf 16443023509)) (node (lf 104576584825608356753915930) (lf 1144014369366392872) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980582645) (lf 1004399484933111844) (lf 16980582645) (lf 16980582645))) (node (node (lf 12282175639) (lf 139651063988252) (lf 8560081975002093977638) (lf 12282175639)) (node (lf 175926223028272) (lf 136349643374616) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876163) (lf 9298276000423524368428) (lf 1876163) (lf 1876163)) (node (lf 139105000128748) (lf 6493893499862860808200) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 10000375941) (lf 3178801) (lf 8560036924712169029644) (lf 10000375941)) (node (lf 10773348923201055662114) (lf 1116992774085738550) (lf 134156391448686) (lf 10773348923201055662114)) (node (lf 100344827939107644646129676) (lf 927847081589604380) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726059) (lf 1144024269400817728) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944059559941) (lf 3195235) (lf 93468420816916) (lf 15944059559941)) (node (lf 1062946280693907620) (lf 1134986279256293392) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 778263) (lf 138549069316126) (lf 778263) (lf 778263)) (node (lf 62129856913457) (lf 1004392886252634124) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 88520417992841) (lf 1134986279256350736) (lf 15570567272) (lf 88520417992841)) (node (lf 9076653868811560468630) (lf 109961363554328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 1144027563506122792) (lf 1810525) (lf 1810525)) (node (lf 17114800375) (lf 122606955659306) (lf 17114800375) (lf 17114800375))) (node (node (lf 88520954912905) (lf 1134996726899245086) (lf 96768432144426) (lf 88520954912905)) (node (lf 11953940561512599404548) (lf 9371810764144247308312) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047258149) (lf 123158187999296) (lf 7047258149) (lf 7047258149)) (node (lf 9408965512754617893054) (lf 1098966279136378888) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134560903) (lf 3211583) (lf 8560172032700990390284) (lf 10134560903)) (node (lf 57727112241189) (lf 1135014321366990912) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028331806795) (lf 1008918473160097820) (lf 61028331806795) (lf 61028331806795)) (node (lf 110016382146554406048989228) (lf 9150666030031676768320) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112711552835717) (lf 3457393) (lf 855774099891798052) (lf 112711552835717)) (node (lf 11216124835161333661736) (lf 1008885487810969616) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1630359) (lf 9371810767442782191646) (lf 1630359) (lf 1630359)) (node (lf 1085498367919587504) (lf 1004393985898496014) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 82814444134824463330082835) (lf 1008913529116033048) (lf 8560054952304818077732) (lf 82814444134824463330082835)) (node (lf 137451705614506) (lf 8855148807692109463576) (lf 137451705614506) (lf 137451705614506)) (node (lf 16980353229) (lf 136350985551916) (lf 16980353229) (lf 16980353229)) (node (lf 1693419988130267224) (lf 1062965523690389572) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1269907) (lf 139651063988264) (lf 97868346441776) (lf 1269907)) (node (lf 8412670172895966150788) (lf 9372026936926361485336) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 138552156323916) (lf 15369543845) (lf 15369543845)) (node (lf 3227913) (lf 91268592222216) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138821) (lf 3522841) (lf 6493893502061884063756) (lf 1138821)) (node (lf 8191210140627843072142) (lf 13691805772) (lf 8707746006181656166450) (lf 8191210140627843072142)) (node (lf 1044945627757707400) (lf 123151745089564) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66528037642343) (lf 138555109113976) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 110511187435657) (lf 3457357) (lf 6272631653468280750094) (lf 110511187435657)) (node (lf 26941055131661) (lf 1117015865977405536) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434513) (lf 109961766305822) (lf 62127843434513) (lf 62127843434513)) (node (lf 9298240007368015970476) (lf 9371900865823608832078) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 113810124972175) (lf 3391869) (lf 93469226434602) (lf 113810124972175)) (node (lf 1466515) (lf 139647641436176) (lf 1466515) (lf 1466515)) (node (lf 9150593986187708924056) (lf 14227767336) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 68727597867093) (lf 122606687879206) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295408773) (lf 13423108124) (lf 11006509092) (lf 14295408773)) (node (lf 12953575583) (lf 8855211858086892765208) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095008) (lf 9298077842039919706156) (lf 123709958095008) (lf 123709958095008)) (node (lf 17114816755) (lf 15839518828) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1409359877) (lf 3326245) (lf 1062937482385784844) (lf 1409359877)) (node (lf 8265006124671624741008) (lf 16912449571) (lf 1071986461069115472) (lf 8265006124671624741008)) (node (lf 59928820162635) (lf 16912449564) (lf 59928820162635) (lf 59928820162635)) (node (lf 1117020816129425608) (lf 9371900852629469298742) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13624254603) (lf 3391835) (lf 129751902421006) (lf 13624254603)) (node (lf 7315234829) (lf 8855121781696298680336) (lf 7315234829) (lf 7315234829)) (node (lf 134704738771141) (lf 9150359766565317345310) (lf 134704738771141) (lf 134704738771141)) (node (lf 140203773452495) (lf 1004407179635572744) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 26939175837705) (lf 774708755769425936) (lf 1044939577892864062) (lf 26939175837705)) (node (lf 30239992635415) (lf 1080973871396290576) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056413) (lf 1008911876090232872) (lf 2056413) (lf 2056413)) (node (lf 16980549861) (lf 1062972118612672548) (lf 16980549861) (lf 16980549861))) (node (node (lf 12282224791) (lf 10940039198) (lf 8560172046994641551398) (lf 12282224791)) (node (lf 12953460897) (lf 900819991233216536) (lf 12953460897) (lf 12953460897)) (node (lf 1892547) (lf 112162400469046) (lf 1892547) (lf 1892547)) (node (lf 139104597410012) (lf 6051198663690790535176) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 13221666949) (lf 3162419) (lf 8707628891700623392780) (lf 13221666949)) (node (lf 11611185285) (lf 1144014369366392867) (lf 11611185285) (lf 11611185285)) (node (lf 130305886871693) (lf 1116998268757737500) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846250155) (lf 9298077853035035983936) (lf 16846250155) (lf 16846250155))) (node (node (lf 42334217805837) (lf 3342691) (lf 8560145015501272629268) (lf 42334217805837)) (node (lf 1450033) (lf 86871082516496) (lf 1450033) (lf 1450033)) (node (lf 103367511432038938879508502) (lf 7822239229252087496734) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 62129722499121) (lf 1004407179904008204) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 97316510998665) (lf 107212584484888) (lf 16375873652) (lf 97316510998665)) (node (lf 16711688375) (lf 1080947480969052184) (lf 16711688375) (lf 16711688375)) (node (lf 6510321693) (lf 1135030259721961512) (lf 6510321693) (lf 6510321693)) (node (lf 16577880247) (lf 14966669354) (lf 16577880247) (lf 16577880247))) (node (node (lf 14563942553) (lf 327715) (lf 107763548586026) (lf 14563942553)) (node (lf 125907840344261) (lf 1144024266716463128) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 139650862661696) (lf 7852564549) (lf 7852564549)) (node (lf 3227907) (lf 6493992579054663139336) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 1062926485121794060) (lf 11208351879)) (node (lf 26940786647049) (lf 116561655914580) (lf 26940786647049) (lf 26940786647049)) (node (lf 100948774286038799349235726) (lf 1008919572671741980) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127639757) (lf 927853686846767180) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918828891648401546) (lf 3178869) (lf 1062939682751217700) (lf 918828891648401546)) (node (lf 106114751766673) (lf 94567664025616) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510288981) (lf 9150539910550412492830) (lf 6510288981) (lf 6510288981)) (node (lf 132506990739632) (lf 122605076611086) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1220629) (lf 1116999920173121560) (lf 7010555471708161441828) (lf 1220629)) (node (lf 1126004372394033306) (lf 10200875032) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1040479) (lf 7527091331768779194412) (lf 1040479) (lf 1040479)) (node (lf 136905641238745) (lf 14161576004) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1946329101) (lf 918841537910636588) (lf 8560172052492199690288) (lf 1946329101)) (node (lf 12027736546106338197510) (lf 774706000279355420) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274567) (lf 131955220676686) (lf 7047274567) (lf 7047274567)) (node (lf 3244301) (lf 8560081958509419560968) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 720657313635139596) (lf 1138823)) (node (lf 123705863954585) (lf 14228676692) (lf 12751339582) (lf 123705863954585)) (node (lf 1663051) (lf 11543085084) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820840) (lf 7527136373262611120182) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 900803497552822404) (lf 3490127) (lf 91268994875406) (lf 900803497552822404)) (node (lf 59926403964965) (lf 1135039055815114787) (lf 59926403964965) (lf 59926403964965)) (node (lf 62128917192721) (lf 1080950779504033822) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826572574827) (lf 9372026969911710318676) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7600770206283894702214) (lf 3359103) (lf 11409817642) (lf 7600770206283894702214)) (node (lf 1466517) (lf 9371765723749927010320) (lf 1466517) (lf 1466517)) (node (lf 761883) (lf 16912449576) (lf 761883) (lf 761883)) (node (lf 13724936101522781798484) (lf 127558315409512) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 2080579607) (lf 116559171977244) (lf 8781713118765142343716) (lf 2080579607)) (node (lf 140200686117023) (lf 100065759117336) (lf 140200686117023) (lf 140200686117023)) (node (lf 942181) (lf 8855392013067104190508) (lf 942181) (lf 942181)) (node (lf 2056427) (lf 16376389748) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 6493992581253686394892) (lf 4630618117)) (node (lf 352291) (lf 17047249022) (lf 16375513168) (lf 352291)) (node (lf 59928820162629) (lf 918834384642424860) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 9298276005921082507318) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624500363) (lf 3375457) (lf 765699907515662356) (lf 13624500363)) (node (lf 95119232770189) (lf 711647907975233552) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117540287063797563540) (lf 105563719991326) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144046262788374734) (lf 1099000913752653832) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10035244958226898321416) (lf 9664225296) (lf 127554087092304) (lf 10035244958226898321416)) (node (lf 11437512780695877238806) (lf 9372026932528314974224) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826971) (lf 138551887888424) (lf 1826971) (lf 1826971)) (node (lf 2023543) (lf 1004407181648838694) (lf 2023543) (lf 2023543))) (node (node (lf 1261021641035644936) (lf 878301993499017246) (lf 127554489745446) (lf 1261021641035644936)) (node (lf 581699) (lf 9371765728147973521432) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 131953610063926) (lf 1925283) (lf 1925283)) (node (lf 14093884496544365527102) (lf 738678308946083848) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1006706695) (lf 3309875) (lf 8560081960708442816524) (lf 1006706695)) (node (lf 10847144904496058220550) (lf 918839888039215168) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130306960629901) (lf 113263120072732) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930667) (lf 9298086860234290741312) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 81000834017453136196747268) (lf 3178861) (lf 1062930883168305172) (lf 81000834017453136196747268)) (node (lf 35737416605713) (lf 9150296708473952649232) (lf 35737416605713) (lf 35737416605713)) (node (lf 2023641) (lf 9371765731446508404766) (lf 2023641) (lf 2023641)) (node (lf 13577312605488510795824) (lf 1062965519932293132) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 720655664502898824) (lf 774708756306296856) (lf 747687703466000420) (lf 720655664502898824)) (node (lf 2039961) (lf 711652306692849688) (lf 2039961) (lf 2039961)) (node (lf 8389369933) (lf 100067101294636) (lf 8389369933) (lf 8389369933)) (node (lf 9372063017957968363702) (lf 14161412144) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 2080612379) (lf 107214597963816) (lf 11409162282) (lf 2080612379)) (node (lf 125907571875973) (lf 8855392002071987912728) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443580645) (lf 16644636792) (lf 16443580645) (lf 16443580645)) (node (lf 3293443) (lf 8781388844198808289288) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7305658333200028598407) (lf 3506497) (lf 127552744914956) (lf 7305658333200028598407)) (node (lf 10920940892388331913224) (lf 139651400097918) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 131405532717199) (lf 1080980466318344220) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057823949) (lf 1008919579651211342) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 17043571204107) (lf 3252619) (lf 765703206855852070) (lf 17043571204107)) (node (lf 105564995944592) (lf 9150359758868735950864) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510288921) (lf 9150666011339979096094) (lf 6510288921) (lf 6510288921)) (node (lf 111830139851395719213236274) (lf 14966439950) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 15944596496389) (lf 107212987154460) (lf 8781442902787499622436) (lf 15944596496389)) (node (lf 8388976669) (lf 954846689523728408) (lf 8388976669) (lf 8388976669)) (node (lf 2089183) (lf 9150404810258172526636) (lf 2089183) (lf 2089183)) (node (lf 1121531563521933528) (lf 129757338239056) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10551960982613777399830) (lf 1116987273641484332) (lf 1062946276331094064) (lf 10551960982613777399830)) (node (lf 15503843527) (lf 109961766223900) (lf 15503843527) (lf 15503843527)) (node (lf 6912794663) (lf 123159530176596) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 104462731952136) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 90117) (lf 3277077) (lf 8781695088973470040072) (lf 90117)) (node (lf 88521357582479) (lf 12885426211) (lf 8781695110963702595632) (lf 88521357582479)) (node (lf 110514274869385) (lf 1080950779503951900) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 131956428636256) (lf 16577847527) (lf 16577847527))) (node (node (lf 9740061023700435124228) (lf 3260741) (lf 134149814779916) (lf 9740061023700435124228)) (node (lf 11611234443) (lf 1144026468625399884) (lf 11611234443) (lf 11611234443)) (node (lf 1071978770998018190) (lf 1144037459110920220) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104127590605) (lf 1080987069293920352) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43432789794827) (lf 3473785) (lf 1062940782262845478) (lf 43432789794827)) (node (lf 1466419) (lf 13422952464) (lf 1466419) (lf 1466419)) (node (lf 14564368537) (lf 9372080983420424912926) (lf 14564368537) (lf 14564368537)) (node (lf 16846315699) (lf 1062965520469164052) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981046450943836164) (lf 548892) (lf 8560145024297365651492) (lf 10182981046450943836164)) (node (lf 1564735) (lf 1143997876691861528) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 1008916279237279788) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 8523833459) (lf 1099005867393450088) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 1335435) (lf 3490079) (lf 738678309214519308) (lf 1335435)) (node (lf 123705863905425) (lf 16107044899) (lf 1062957271447371844) (lf 123705863905425)) (node (lf 13893214411) (lf 1638428) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803301) (lf 9150449851752004452406) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1812045835) (lf 3473749) (lf 792711605111881742) (lf 1812045835)) (node (lf 59926672416805) (lf 1144052856904466556) (lf 59926672416805) (lf 59926672416805)) (node (lf 1990867) (lf 6715389548831227346974) (lf 1990867) (lf 1990867)) (node (lf 13503584176538450182222) (lf 1004379691844468744) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1187857) (lf 3506559) (lf 1044931881311469616) (lf 1187857)) (node (lf 1351829) (lf 8855301925681393827856) (lf 1351829) (lf 1351829)) (node (lf 1007691) (lf 1008906378532012072) (lf 1007691) (lf 1007691)) (node (lf 16443662549) (lf 1004393987374891044) (lf 16443662549) (lf 16443662549))) (node (node (lf 10268893331) (lf 136350381572124) (lf 8560054953404329705510) (lf 10268893331)) (node (lf 1144019871287656606) (lf 116558433779736) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1892581) (lf 9298167914032467279916) (lf 1892581) (lf 1892581)) (node (lf 139105067245805) (lf 8707493781512778776584) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 10000343173) (lf 3244331) (lf 8707601870102859120652) (lf 10000343173)) (node (lf 1466531) (lf 954870335600754742) (lf 134155988795496) (lf 1466531)) (node (lf 100344237589254090412032012) (lf 1144014369366392860) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 1008916280579457088) (lf 16040960235) (lf 16040960235))) (node (node (lf 24740957888523) (lf 3514795) (lf 1098966279941685268) (lf 24740957888523)) (node (lf 130304007577741) (lf 918813493921284112) (lf 130304007577741) (lf 130304007577741)) (node (lf 974937) (lf 123155906297886) (lf 974937) (lf 974937)) (node (lf 62129856946257) (lf 1004384090159480844) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 79724190736521) (lf 918841536031588368) (lf 1062977066146562152) (lf 79724190736521)) (node (lf 12819292311) (lf 83565568294936) (lf 12819292311) (lf 12819292311)) (node (lf 1663131) (lf 1144026463994478632) (lf 1663131) (lf 1663131)) (node (lf 8523800679) (lf 14966636582) (lf 8523800679) (lf 8523800679))) (node (node (lf 84122774184073) (lf 954870333990141982) (lf 792726998274670634) (lf 84122774184073)) (node (lf 1613893) (lf 8855301930079440338968) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 112163071557696) (lf 7315726437) (lf 7315726437)) (node (lf 1148555360443547838) (lf 1044923083607834632) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2617434119) (lf 3178813) (lf 8560145011103226118156) (lf 2617434119)) (node (lf 1035927981061849222) (lf 1080971125838446656) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854107422429315212) (lf 138551887888412) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722466349) (lf 8855446067257749012544) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 95117487743109) (lf 3375473) (lf 747687708834709540) (lf 95117487743109)) (node (lf 62125695639569) (lf 109960826781712) (lf 62125695639569) (lf 62125695639569)) (node (lf 1827015) (lf 8265006123018195828766) (lf 1827015) (lf 1827015)) (node (lf 132507192074417) (lf 14966423564) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3422724115) (lf 109964250251288) (lf 6494019616045590200356) (lf 3422724115)) (node (lf 12013887643) (lf 7526983234382605828120) (lf 12013887643) (lf 12013887643)) (node (lf 16980386013) (lf 116559775957036) (lf 16980386013) (lf 16980386013)) (node (lf 1693419988264583256) (lf 1044957721847988286) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10671579283) (lf 138546786926627) (lf 134151828045866) (lf 10671579283)) (node (lf 7822338331541218279556) (lf 9371954879332323426328) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 123158993305676) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 8560036922513145774088) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3424537) (lf 130851011411976) (lf 548883)) (node (lf 8191075032088930599054) (lf 1638435) (lf 129754184122416) (lf 8191075032088930599054)) (node (lf 128107668906121) (lf 100059182333980) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 136355548954736) (lf 15503777959) (lf 15503777959))) (node (node (lf 84122371432581) (lf 3375437) (lf 1062937482520002574) (lf 84122371432581)) (node (lf 1417261) (lf 1135023667417153620) (lf 1417261) (lf 1417261)) (node (lf 44535523155985) (lf 1144052852273938460) (lf 44535523155985) (lf 44535523155985)) (node (lf 9298240007368016167116) (lf 8855446073854818779212) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 113809185431691) (lf 3219847) (lf 792727003643379754) (lf 113809185431691)) (node (lf 1499315) (lf 131951059927056) (lf 1499315) (lf 1499315)) (node (lf 16711885001) (lf 1638440) (lf 16711885001) (lf 16711885001)) (node (lf 66528306159701) (lf 14966489108) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10268876933) (lf 105564055535644) (lf 1044925280483409956) (lf 10268876933)) (node (lf 69823216672799) (lf 7527046284777389129752) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709958095064) (lf 8265060173910305767468) (lf 123709958095064) (lf 123709958095064)) (node (lf 16980599027) (lf 1099008065611399276) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 882793497290637324) (lf 7158066364012550996100)) (node (lf 1008894837821472912) (lf 16644333688) (lf 1062977062656868432) (lf 1008894837821472912)) (node (lf 13893197963) (lf 15033171996) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579048063176) (lf 1135017069474971702) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9597722763) (lf 3408215) (lf 1062927584633421838) (lf 9597722763)) (node (lf 3020201997) (lf 83572547584016) (lf 3020201997) (lf 3020201997)) (node (lf 102762974726248130400632900) (lf 7822194193255813709854) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192058063) (lf 1004393985495842824) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 26939175854089) (lf 878285499884830736) (lf 11812470832) (lf 26939175854089)) (node (lf 134152365310100) (lf 918844284810657808) (lf 134152365310100) (lf 134152365310100)) (node (lf 1827037) (lf 109964048203816) (lf 1827037) (lf 1827037)) (node (lf 16712114405) (lf 1004407181514620964) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671546515) (lf 774706000279396382) (lf 8707655927592038826022) (lf 10671546515)) (node (lf 12953575601) (lf 138548666662936) (lf 12953575601) (lf 12953575601)) (node (lf 1876131) (lf 9372080991117006307372) (lf 1876131) (lf 1876131)) (node (lf 139105000128732) (lf 8707502788712033533960) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 11074117765) (lf 3211569) (lf 8707610877302113878028) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 1116999922186387510) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827939109294114897932) (lf 954868679756480540) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846282987) (lf 7822338327135587500096) (lf 16846282987) (lf 16846282987))) (node (node (lf 24740957921293) (lf 3228003) (lf 792714903646765076) (lf 24740957921293)) (node (lf 1062946280693907596) (lf 1143993478645252112) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 974919) (lf 139648580960286) (lf 974919) (lf 974919)) (node (lf 62129856716849) (lf 1004393985764278284) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 97316511015049) (lf 1134986279256612880) (lf 1071986464424575084) (lf 97316511015049)) (node (lf 1581239) (lf 918817891967795224) (lf 1581239) (lf 1581239)) (node (lf 6510321749) (lf 1117009263874179112) (lf 6510321749) (lf 6510321749)) (node (lf 16712130791) (lf 1044957720505810986) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805780629) (lf 1134993975838007326) (lf 8707664936990316838954) (lf 10805780629)) (node (lf 11953940565910645915652) (lf 954873082366558232) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852630117) (lf 131954281152576) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 10738532360) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3244351) (lf 8707745985290935238668) (lf 11208302727)) (node (lf 26940786663433) (lf 1144021520621748288) (lf 26940786663433) (lf 26940786663433)) (node (lf 61028331806735) (lf 1080976068271767580) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091627) (lf 9298276011418640646208) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 774698310208405636) (lf 3482023) (lf 882795697656070180) (lf 774698310208405636)) (node (lf 11216124826914660876304) (lf 1080943082922639376) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 2023575) (lf 954873082769211422) (lf 2023575) (lf 2023575)) (node (lf 1085498367919587504) (lf 1004399483456716814) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013707411) (lf 1080947480969109528) (lf 8707628904894762926116) (lf 12013707411)) (node (lf 137451705614490) (lf 9150296712871999160344) (lf 137451705614490) (lf 137451705614490)) (node (lf 1135030266232471756) (lf 138550008840236) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 136905775554793) (lf 1062972120760156228) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269899) (lf 11544059948) (lf 8560145030894435418160) (lf 1269899)) (node (lf 1630279) (lf 9298275989428408090648) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 139651667968076) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293449) (lf 6494019600652427411464) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 639588118269378572) (lf 1204357)) (node (lf 8191210140077751713934) (lf 13826023502) (lf 127555295051826) (lf 8191210140077751713934)) (node (lf 8560262138234951729288) (lf 136347495235612) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500754985) (lf 139654620758136) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 684626317392527492) (lf 3359055) (lf 8560027918612425900046) (lf 684626317392527492)) (node (lf 59926672416811) (lf 1135030264486920288) (lf 59926672416811) (lf 59926672416811)) (node (lf 62128917192781) (lf 918821190502776862) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298226494919463764140) (lf 9298239990318203011150) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 113810124955787) (lf 3416479) (lf 1044928582776586282) (lf 113810124955787)) (node (lf 1990835) (lf 7084369458605781860368) (lf 1990835) (lf 1990835)) (node (lf 761939) (lf 15033172008) (lf 761939) (lf 761939)) (node (lf 66528306045013) (lf 122607358967856) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 954846693886673028) (lf 13423370268) (lf 8707908128071660404772) (lf 954846693886673028)) (node (lf 17114341567) (lf 9150359763266782461976) (lf 17114341567) (lf 17114341567)) (node (lf 123709958062240) (lf 9371864818334892130348) (lf 123709958062240) (lf 123709958062240)) (node (lf 17114816747) (lf 15973638254) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2483101701) (lf 3162407) (lf 1098966279404814348) (lf 2483101701)) (node (lf 1008911880453030032) (lf 16912769148) (lf 1099008059235991632) (lf 1008911880453030032)) (node (lf 59928551710789) (lf 17046683676) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117024664621465800) (lf 8855446061760190873654) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 11476787339) (lf 3440987) (lf 130851414065166) (lf 11476787339)) (node (lf 97318390292645) (lf 9150269686876188377104) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307415701) (lf 9297933719155262193694) (lf 119311307415701) (lf 119311307415701)) (node (lf 9372026984762366017742) (lf 1044957718224109576) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 44531361882121) (lf 878296495001272336) (lf 12751994942) (lf 44531361882121)) (node (lf 11437260579116744491030) (lf 1117002668415320080) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1810587) (lf 1080969471201902632) (lf 1810587) (lf 1810587)) (node (lf 16980549845) (lf 14161313828) (lf 16980549845) (lf 16980549845))) (node (node (lf 12282159239) (lf 10603749406) (lf 1044926379995037734) (lf 12282159239)) (node (lf 106115624206496) (lf 8264961083723387158552) (lf 106115624206496) (lf 106115624206496)) (node (lf 1892515) (lf 113261912113206) (lf 1892515) (lf 1892515)) (node (lf 2089087) (lf 6124985639985762959368) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221798021) (lf 3195187) (lf 93467883945996) (lf 13221798021)) (node (lf 15369347237) (lf 1144021519950659638) (lf 15369347237) (lf 15369347237)) (node (lf 130306960629957) (lf 1135012667535654940) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 9371864829330008408128) (lf 15772246187) (lf 15772246187))) (node (node (lf 80999653353768227677749252) (lf 3211625) (lf 104463537258516) (lf 80999653353768227677749252)) (node (lf 35737416605737) (lf 6715326490739862650896) (lf 35737416605737) (lf 35737416605737)) (node (lf 1777875) (lf 8264961087021922041886) (lf 1777875) (lf 1777875)) (node (lf 62129454063665) (lf 950367282910494732) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 97317584773261) (lf 878288798956634136) (lf 6272640672762163413028) (lf 97317584773261)) (node (lf 16711606425) (lf 1116976278524887064) (lf 16711606425) (lf 16711606425)) (node (lf 6241820749) (lf 1144046255204073512) (lf 6241820749) (lf 6241820749)) (node (lf 17114783975) (lf 1062965522348212272) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563877001) (lf 1335336) (lf 1044928579018293290) (lf 14563877001)) (node (lf 112713432342661) (lf 8855355973274968883224) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 14228717652) (lf 7852564517) (lf 7852564517)) (node (lf 3252619) (lf 7010501413119470108680) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355835527) (lf 3408193) (lf 1071933684510752780) (lf 13355835527)) (node (lf 57727649128485) (lf 123158725681248) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644900102929465358) (lf 1117005965339246620) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639725) (lf 1008918480139583564) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918828891447050372) (lf 3195253) (lf 1071946882005975076) (lf 918828891447050372)) (node (lf 132504104607917) (lf 6715389541134645952528) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120901717) (lf 9298113863140357341214) (lf 8120901717) (lf 8120901717)) (node (lf 1990771) (lf 1044957718626762766) (lf 1990771) (lf 1990771))) (node (node (lf 15944596496403) (lf 1135014318682636312) (lf 792723699739787300) (lf 15944596496403)) (node (lf 4362444829) (lf 819738698689347608) (lf 4362444829) (lf 4362444829)) (node (lf 778271) (lf 7822239236948668891180) (lf 778271) (lf 778271)) (node (lf 16712114409) (lf 14966882372) (lf 16712114409) (lf 16712114409))) (node (node (lf 10478164980977407000588) (lf 1008900885470511148) (lf 8707746005082144538672) (lf 10478164980977407000588)) (node (lf 13893181639) (lf 10603446300) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 136353267253326) (lf 7047274535) (lf 7047274535)) (node (lf 3293453) (lf 8781442887394336833544) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 6051198665889813790732) (lf 1204359)) (node (lf 106113677910161) (lf 15033172003) (lf 127556100358206) (lf 106113677910161)) (node (lf 5302231115) (lf 819749693805658140) (lf 5302231115) (lf 5302231115)) (node (lf 13282160193960349040680) (lf 7600923349557583544374) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 900803498022609030) (lf 3539279) (lf 765690007347609614) (lf 900803498022609030)) (node (lf 3020251149) (lf 1135039055815114819) (lf 3020251149) (lf 3020251149)) (node (lf 696403) (lf 1116979577059868702) (lf 696403) (lf 696403)) (node (lf 69826572574823) (lf 9298240000213807661152) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 927820697673220230) (lf 3383707) (lf 801737501433020464) (lf 927820697673220230)) (node (lf 2007219) (lf 900825488254566416) (lf 2007219) (lf 2007219)) (node (lf 778315) (lf 17046683688) (lf 778315) (lf 778315)) (node (lf 139104933028083) (lf 129756533358700) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1677910023) (lf 116561319460892) (lf 129753378816036) (lf 1677910023)) (node (lf 12819292319) (lf 105563317338136) (lf 12819292319) (lf 12819292319)) (node (lf 876647) (lf 9150539918246993887276) (lf 876647) (lf 876647)) (node (lf 2072701) (lf 5239505895649074839560) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483200005) (lf 3326247) (lf 7010501415318493364236) (lf 2483200005)) (node (lf 417827) (lf 864791194952532022) (lf 8781713156148537688168) (lf 417827)) (node (lf 44535388872717) (lf 954863182198259740) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742763) (lf 9372080996614564446262) (lf 7315742763) (lf 7315742763))) (node (node (lf 7453250302387237781643) (lf 3408225) (lf 792721505279934484) (lf 7453250302387237781643)) (node (lf 130303739125925) (lf 9663905808) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002018649834406036) (lf 13423067166) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144046262788341966) (lf 14161084424) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10035389073414974177288) (lf 13087408144) (lf 129753110380624) (lf 10035389073414974177288)) (node (lf 11437512784544503480342) (lf 9298275985030361579536) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1728715) (lf 139651399532584) (lf 1728715) (lf 1728715)) (node (lf 8523817079) (lf 1004410480183771174) (lf 8523817079) (lf 8523817079))) (node (node (lf 10330573011789929414664) (lf 878307491057238046) (lf 129753513033766) (lf 10330573011789929414664)) (node (lf 614467) (lf 900825488791437336) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 136351656640566) (lf 1990851) (lf 1990851)) (node (lf 14093884494345342271550) (lf 747685508200841224) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 2617319431) (lf 3326259) (lf 8707655913298387664908) (lf 2617319431)) (node (lf 100066766635142) (lf 918841539252813888) (lf 100066766635142) (lf 100066766635142)) (node (lf 1062970472097464516) (lf 116561655005212) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129722712141) (lf 9371873836529263165504) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 81000834017453136398098436) (lf 3244397) (lf 127553281785876) (lf 81000834017453136398098436)) (node (lf 62126769446957) (lf 9297870661063897497616) (lf 62126769446957) (lf 62126769446957)) (node (lf 1777815) (lf 900825489194090526) (lf 1777815) (lf 1777815)) (node (lf 13577312605488242360368) (lf 1071979316256817164) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 792713258540826760) (lf 774702703288090648) (lf 8560036937906308562980) (lf 792713258540826760)) (node (lf 136352328237208) (lf 6346391613663047041048) (lf 136352328237208) (lf 136352328237208)) (node (lf 6241755165) (lf 105564659515436) (lf 6241755165) (lf 6241755165)) (node (lf 2039929) (lf 14966718512) (lf 2039929) (lf 2039929))) (node (node (lf 1946378259) (lf 13423370280) (lf 8781695107665167712298) (lf 1946378259)) (node (lf 117111747289221) (lf 9150539907251877609496) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 16913072252) (lf 15638241477) (lf 15638241477)) (node (lf 3318163) (lf 90169080578056) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 3522881) (lf 8781713105571002810380) (lf 1122313)) (node (lf 1342096881098178570) (lf 954875284275494988) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 131405532684431) (lf 1135023662652096540) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057823917) (lf 1080977173689270350) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 43431850270731) (lf 3375481) (lf 792724804620124198) (lf 43431850270731)) (node (lf 131954281685164) (lf 9297933711458680799248) (lf 131954281685164) (lf 131954281685164)) (node (lf 8120901657) (lf 9298239963929923944478) (lf 8120901657) (lf 8120901657)) (node (lf 16577896691) (lf 122606285127700) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190542357) (lf 2684641308) (lf 9002803831672416895012) (lf 46731190542357)) (node (lf 173727132516380) (lf 1008889885857480728) (lf 173727132516380) (lf 173727132516380)) (node (lf 1826975) (lf 9297978762848117375020) (lf 1826975) (lf 1826975)) (node (lf 2056315) (lf 130856849883216) (lf 2056315) (lf 2056315))) (node (node (lf 10551960982613777399822) (lf 12214255651) (lf 1071953475720052784) (lf 10551960982613777399822)) (node (lf 13893165191) (lf 918821190502694940) (lf 13893165191) (lf 13893165191)) (node (lf 16040927463) (lf 131955623329876) (lf 16040927463) (lf 16040927463)) (node (lf 3490065) (lf 107761266884616) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 155653) (lf 3293461) (lf 127552476479496) (lf 155653)) (node (lf 105014166282391) (lf 12886237248) (lf 127555160834096) (lf 105014166282391)) (node (lf 128107668906181) (lf 1134993975837704220) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 136354475212896) (lf 16040911047) (lf 16040911047))) (node (node (lf 84122371432583) (lf 3293509) (lf 81373390077966) (lf 84122371432583)) (node (lf 15772000427) (lf 1008922877850550356) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092016033906830) (lf 1117024657037197340) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127590573) (lf 1144046260170244208) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43432789794823) (lf 3506553) (lf 1071947981517602854) (lf 43432789794823)) (node (lf 1378131176212152338) (lf 112159850332176) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 15101272265) (lf 11543085096) (lf 15101272265) (lf 15101272265)) (node (lf 9224480056519836713138) (lf 1062972117538930708) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268876947) (lf 1597468) (lf 8707718976887310499876) (lf 10268876947)) (node (lf 35738356211743) (lf 94568200896536) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401457348688) (lf 1117002670294368300) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 8523833451) (lf 15570985064) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 1597579) (lf 3522847) (lf 747685508469276684) (lf 1597579)) (node (lf 123708011454617) (lf 16107044931) (lf 13153992772) (lf 123708011454617)) (node (lf 15772262603) (lf 13690830876) (lf 15772262603) (lf 15772262603)) (node (lf 132506789388489) (lf 9298023804341949300790) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2885787659) (lf 3490133) (lf 8707655914397899292686) (lf 2885787659)) (node (lf 3288702989) (lf 684626310076760080) (lf 3288702989) (lf 3288702989)) (node (lf 1728659) (lf 900814494077648926) (lf 1728659) (lf 1728659)) (node (lf 140203907735787) (lf 1004380791356112904) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9346855575561) (lf 3539327) (lf 1062946279820984368) (lf 9346855575561)) (node (lf 2007205) (lf 9150449830861283524624) (lf 2007205) (lf 2007205)) (node (lf 614427) (lf 1116992771199516712) (lf 614427) (lf 614427)) (node (lf 139104933028069) (lf 1004396186398179364) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10671562903) (lf 136352529055772) (lf 93469628776486) (lf 10671562903)) (node (lf 1581121) (lf 123155503644696) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 9371954890327439704108) (lf 1925349) (lf 1925349)) (node (lf 139104664527069) (lf 76974940848136) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11074084997) (lf 3260715) (lf 9002749775282748817420) (lf 11074084997)) (node (lf 1351717) (lf 1008913531129298998) (lf 130857722298476) (lf 1351717)) (node (lf 100344827885064449117683724) (lf 109964048203804) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846266603) (lf 1080973874617516096) (lf 16846266603) (lf 16846266603))) (node (node (lf 42333143932939) (lf 3539297) (lf 10738630676) (lf 42333143932939)) (node (lf 130303739076749) (lf 1008885487810871312) (lf 130303739076749) (lf 130303739076749)) (node (lf 729111) (lf 131951999451166) (lf 729111) (lf 729111)) (node (lf 62129856946225) (lf 116009215295500) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88520417992845) (lf 1008913528579162128) (lf 1071984265401319528) (lf 88520417992845)) (node (lf 12282290327) (lf 10200776728) (lf 12282290327) (lf 12282290327)) (node (lf 2056347) (lf 1008919572671741992) (lf 2056347) (lf 2056347)) (node (lf 8523800631) (lf 1004399485335765034) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893333) (lf 1080971123556745246) (lf 8560081977201117233194) (lf 10268893333)) (node (lf 55531042086981) (lf 9150449835259330035736) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852597349) (lf 113262583201856) (lf 7852597349) (lf 7852597349)) (node (lf 1148555359906676926) (lf 1062937482117349384) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4765048839) (lf 3244349) (lf 8707718963693170966540) (lf 4765048839)) (node (lf 26940786663461) (lf 1116998271643877440) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062970472097415308) (lf 139651399532572) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68726792233005) (lf 9298167925027583557696) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112709673787525) (lf 3408241) (lf 765702107344224292) (lf 112709673787525)) (node (lf 62126769446929) (lf 918813493921382416) (lf 62126769446929) (lf 62126769446929)) (node (lf 2023647) (lf 8855301933377975222302) (lf 2023647) (lf 2023647)) (node (lf 132507057856689) (lf 122606285078542) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3422740499) (lf 918841536568459288) (lf 6567806592340562624548) (lf 3422740499)) (node (lf 16845791403) (lf 7822131139562495524888) (lf 16845791403) (lf 16845791403)) (node (lf 14832804045) (lf 123156845821996) (lf 14832804045) (lf 14832804045)) (node (lf 13872496543863466164312) (lf 1071979319612260414) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10671579275) (lf 138549404860456) (lf 801737496064311344) (lf 10671579275)) (node (lf 8412634141899923931268) (lf 9150666008041444212760) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 131955086458956) (lf 16443547845) (lf 16443547845)) (node (lf 3178761) (lf 8707610875103090622472) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473689) (lf 134149546344456) (lf 77978150488493595035746308)) (node (lf 8191210140627843104918) (lf 1638467) (lf 130853695766576) (lf 8191210140627843104918)) (node (lf 1044953874296258756) (lf 13422100508) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9076870068535266164902) (lf 138554572243056) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110510650499205) (lf 3391821) (lf 1071944681774759950) (lf 110510650499205)) (node (lf 26941055131685) (lf 1144030866671910996) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192783) (lf 10603528222) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167084) (lf 9298167931624653324364) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 87420906365063) (lf 3277179) (lf 801734202898137130) (lf 87420906365063)) (node (lf 12282388627) (lf 136349106503696) (lf 12282388627) (lf 12282388627)) (node (lf 14564270233) (lf 13690830888) (lf 14564270233) (lf 14564270233)) (node (lf 68727329415253) (lf 116009483894820) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117108257235077) (lf 107215269134364) (lf 1062939679261327396) (lf 117108257235077)) (node (lf 1432179870104207390) (lf 7822194189957278826520) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 1013431976714764448) (lf 8855355984270085161004) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 16980599019) (lf 1099008066416705644) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1089541) (lf 3260709) (lf 87970326118412) (lf 1089541)) (node (lf 1008911880453079192) (lf 16643981379) (lf 1071984262045827152) (lf 1008911880453079192)) (node (lf 8634004080183119200394) (lf 16107044892) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117024664621465828) (lf 9298077847537477845046) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10403029131) (lf 3424599) (lf 9530114062) (lf 10403029131)) (node (lf 7315234853) (lf 6715299469142098378768) (lf 7315234853) (lf 7315234853)) (node (lf 102762089264516544363790356) (lf 8264916051025648255006) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203907735759) (lf 1004396184519131144) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 44531361898505) (lf 107212047613968) (lf 1044932980823097394) (lf 44531361898505)) (node (lf 1499191) (lf 927851484065415184) (lf 1499191) (lf 1499191)) (node (lf 1810643) (lf 918839882200645672) (lf 1810643) (lf 1810643)) (node (lf 16712114389) (lf 1044957720103157796) (lf 16712114389) (lf 16712114389))) (node (node (lf 12282159251) (lf 774706001822973982) (lf 96768163708966) (lf 12282159251)) (node (lf 12953575585) (lf 139648178307096) (lf 12953575585) (lf 12953575585)) (node (lf 1925351) (lf 105565330604086) (lf 1925351) (lf 1925351)) (node (lf 139105000063196) (lf 78074452492296) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 13221601413) (lf 3244337) (lf 91268860657676) (lf 13221601413)) (node (lf 10773348921001831055364) (lf 1135007172595253302) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 130305886871749) (lf 1008911876090232860) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 8265060184905422045248) (lf 16040943819) (lf 16040943819))) (node (node (lf 42333143965709) (lf 3260771) (lf 8707655917696434176020) (lf 42333143965709)) (node (lf 1062944631225090188) (lf 711647908646338576) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 581655) (lf 7084369466302363254814) (lf 581655) (lf 581655)) (node (lf 62129722695761) (lf 950356287794053132) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 97317584773263) (lf 1135014318145765392) (lf 15839002732) (lf 97317584773263)) (node (lf 1499289) (lf 954846689523630104) (lf 1499289) (lf 1499289)) (node (lf 6510321741) (lf 1135023662652096552) (lf 6510321741) (lf 6510321741)) (node (lf 16712130743) (lf 1099000916034355242) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268876937) (lf 1135014319085289502) (lf 8560172049193664806954) (lf 10268876937)) (node (lf 97926681115943859833552900) (lf 1080973871933161496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 136352327729216) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 6125057697579801018376) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355786375) (lf 3277119) (lf 107761535320076) (lf 13355786375)) (node (lf 57727649128487) (lf 112163609403468) (lf 57727649128487) (lf 57727649128487)) (node (lf 61028197523471) (lf 1144026463994478620) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057873101) (lf 9372062987713613070400) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 918813498284261508) (lf 3506545) (lf 90170691551268) (lf 918813498284261508)) (node (lf 11216124835161333628944) (lf 1116971880478474256) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 9076798002143725928598) (lf 8265096195010743402526) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 132507124990128) (lf 1004407180038225934) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10403111059) (lf 1080947480969371672) (lf 93469494558756) (lf 10403111059)) (node (lf 137451705548954) (lf 9297870665461944008728) (lf 137451705548954) (lf 137451705548954)) (node (lf 794719) (lf 139649520484396) (lf 794719) (lf 794719)) (node (lf 16712130805) (lf 1098994320709419076) (lf 16712130805) (lf 16712130805))) (node (node (lf 1946378261) (lf 13087637548) (lf 104465416306736) (lf 1946378261)) (node (lf 6912860231) (lf 9372062965723380514840) (lf 6912860231) (lf 6912860231)) (node (lf 1892455) (lf 116562057658446) (lf 1892455) (lf 1892455)) (node (lf 3358987) (lf 8560054936911655288840) (lf 3358987) (lf 3358987))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 8559928838321111941132) (lf 1335429)) (node (lf 88521357598865) (lf 14227767331) (lf 8560172060188781084734) (lf 88521357598865)) (node (lf 1044953874296258696) (lf 138546786926620) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 66528037642341) (lf 139654889193596) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7379382255801213173892) (lf 3408207) (lf 8707601871202370748430) (lf 7379382255801213173892)) (node (lf 3020251173) (lf 1144037463741677664) (lf 3020251173) (lf 3020251173)) (node (lf 53331750395921) (lf 954849988058611742) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007367613317292) (lf 9150593983432754987092) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 113810124955783) (lf 3473789) (lf 1062942981286101034) (lf 113810124955783)) (node (lf 16308920467) (lf 900819990696345616) (lf 16308920467) (lf 16308920467)) (node (lf 761931) (lf 16107044904) (lf 761931) (lf 761931)) (node (lf 68727329300565) (lf 122608298491966) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1237015) (lf 112161125400604) (lf 8781695104366632828964) (lf 1237015)) (node (lf 106115691372703) (lf 9297933715856727310360) (lf 106115691372703) (lf 106115691372703)) (node (lf 843877) (lf 8265069181109560524844) (lf 843877) (lf 843877)) (node (lf 2089211) (lf 15973736558) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1409392645) (lf 3211559) (lf 10738565132) (lf 1409392645)) (node (lf 303139) (lf 16912449603) (lf 15838576720) (lf 303139)) (node (lf 42336231399437) (lf 864791188308672540) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621449416) (lf 9371954895824997842998) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 13624270987) (lf 3473755) (lf 738678309751390228) (lf 13624270987)) (node (lf 97318390292621) (lf 9297843639466133225488) (lf 97318390292621) (lf 97318390292621)) (node (lf 134704470204565) (lf 9371720695450234617886) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144046262788374758) (lf 1062972116733624328) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 44533509398541) (lf 9663963152) (lf 1098986071956291652) (lf 44533509398541)) (node (lf 11437512784544503578662) (lf 1135017066924834832) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827019) (lf 1135012667535654952) (lf 1827019) (lf 1827019)) (node (lf 16443547861) (lf 14966620196) (lf 16443547861) (lf 16443547861))) (node (node (lf 6715326495144419672198) (lf 13087522846) (lf 11140726822) (lf 6715326495144419672198)) (node (lf 1597507) (lf 9150404799263056248856) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 116560447045686) (lf 1990891) (lf 1990891)) (node (lf 14093884496544902529118) (lf 6493920521460625080328) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 7231862348606289805445) (lf 3227955) (lf 7231916387398939181068) (lf 7231862348606289805445)) (node (lf 1026915284114751620) (lf 109964049014848) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793800333) (lf 1144019866924613660) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023324234301610) (lf 7822347334334842257472) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000833945388945089052676) (lf 3309929) (lf 8707745989688981749780) (lf 81000833945388945089052676)) (node (lf 26941055115281) (lf 8264852992934283558928) (lf 26941055115281) (lf 26941055115281)) (node (lf 1827033) (lf 9150404802561591132190) (lf 1827033) (lf 1827033)) (node (lf 13577312605488510992464) (lf 1004410478438940684) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 97317584773257) (lf 107212584583192) (lf 6494001601647080685604) (lf 97317584773257)) (node (lf 1581209) (lf 1134990677302804504) (lf 1581209) (lf 1581209)) (node (lf 8389369941) (lf 1135043453861691432) (lf 8389369941) (lf 8389369941)) (node (lf 17114783927) (lf 1062972119417978928) (lf 17114783927) (lf 17114783927))) (node (node (lf 7969714099905612644488) (lf 548904) (lf 1062942977796210730) (lf 7969714099905612644488)) (node (lf 125908377215173) (lf 9150512885654113337368) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 15034024032) (lf 6778560549) (lf 6778560549)) (node (lf 3260675) (lf 8560027915313891016712) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208417415) (lf 3440961) (lf 9395896332) (lf 11208417415)) (node (lf 57727112224777) (lf 131954818703472) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929432590) (lf 1144027563506122780) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307900154029) (lf 1080976074177642572) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918828891648401540) (lf 3228021) (lf 1098968479770247204) (lf 918828891648401540)) (node (lf 132503030833297) (lf 8264916043329066860560) (lf 132503030833297) (lf 132503030833297)) (node (lf 5973385241) (lf 9371900839435329765406) (lf 5973385241) (lf 5973385241)) (node (lf 7852679219) (lf 1071979316391034894) (lf 7852679219) (lf 7852679219))) (node (node (lf 46730922074131) (lf 1144021517937393688) (lf 8560081973902582349860) (lf 46730922074131)) (node (lf 8389140525) (lf 109961363652632) (lf 8389140525) (lf 8389140525)) (node (lf 1843423) (lf 8264961094718503436332) (lf 1843423) (lf 1843423)) (node (lf 16712114393) (lf 127550328823888) (lf 16712114393) (lf 16712114393))) (node (node (lf 1302559) (lf 1008913530458210348) (lf 107763951239216) (lf 1302559)) (node (lf 15503794375) (lf 819741997224149020) (lf 15503794375) (lf 15503794375)) (node (lf 7449927751) (lf 138552290541646) (lf 7449927751) (lf 7449927751)) (node (lf 3293455) (lf 96766150443016) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1335431) (lf 3408159) (lf 6493920523659648335884) (lf 1335431)) (node (lf 123705863954577) (lf 15033720928) (lf 129755123646526) (lf 123705863954577)) (node (lf 7181279307) (lf 954857684640038940) (lf 7181279307) (lf 7181279307)) (node (lf 136905372803303) (lf 7822284278442500816950) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 900803498022609028) (lf 3375445) (lf 8560054940210190172174) (lf 900803498022609028)) (node (lf 7315234859) (lf 1135039060579942512) (lf 7315234859) (lf 7315234859)) (node (lf 679955) (lf 1134993975837786142) (lf 679955) (lf 679955)) (node (lf 69826572574799) (lf 9372063014101892137072) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 927828394321764490) (lf 3408255) (lf 855780696961564720) (lf 927828394321764490)) (node (lf 12013838485) (lf 7527136352371890192400) (lf 12013838485) (lf 12013838485)) (node (lf 680011) (lf 864791188308672552) (lf 680011) (lf 680011)) (node (lf 16712114419) (lf 130856850292846) (lf 16712114419) (lf 16712114419))) (node (node (lf 3691192343) (lf 123156241842204) (lf 130852890460196) (lf 3691192343)) (node (lf 17114325175) (lf 13423018008) (lf 17114325175) (lf 17114325175)) (node (lf 942187) (lf 9371900847131911159852) (lf 942187) (lf 942187)) (node (lf 8389615733) (lf 720652915320127496) (lf 8389615733) (lf 8389615733)))) (node (node (node (lf 4630683653) (lf 3424553) (lf 7231862344203410636812) (lf 4630683653)) (node (lf 1351843) (lf 878307492667850806) (lf 9003074085033454960744) (lf 1351843)) (node (lf 59928820162573) (lf 1008906378532012060) (lf 59928820162573) (lf 59928820162573)) (node (lf 8255299691) (lf 918844288031883328) (lf 8255299691) (lf 8255299691))) (node (node (lf 1155085) (lf 3440993) (lf 87970862989332) (lf 1155085)) (node (lf 130303739125901) (lf 819734300642738192) (lf 130303739125901) (lf 130303739125901)) (node (lf 9002984002601856041108) (lf 112160789856286) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144045712696983758) (lf 14966390792) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10035389090457605750796) (lf 878301992559493136) (lf 130852622024784) (lf 10035389090457605750796)) (node (lf 12282388647) (lf 9372062961325334003728) (lf 12282388647) (lf 12282388647)) (node (lf 2056403) (lf 1008918473160097832) (lf 2056403) (lf 2056403)) (node (lf 8121147495) (lf 122606687223846) (lf 8121147495) (lf 8121147495))) (node (node (lf 1261056275853262868) (lf 109962102816798) (lf 130853024677926) (lf 1261056275853262868)) (node (lf 1614019) (lf 7527136356769936703512) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 138550679928886) (lf 1990819) (lf 1990819)) (node (lf 115457101795695841518534718) (lf 765699906710355976) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 8781442889593360089100) (lf 4764803079)) (node (lf 126456052375714) (lf 954870336271843392) (lf 126456052375714) (lf 126456052375714)) (node (lf 990904631520952460) (lf 123158724870172) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68726792478797) (lf 8265096213702441074752) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95117487743115) (lf 3260781) (lf 129752305074196) (lf 95117487743115)) (node (lf 62125695672337) (lf 9371657637358869921808) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728711) (lf 7527136360068471586846) (lf 1728711) (lf 1728711)) (node (lf 13577312604388730732592) (lf 1098994316951322636) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 792721505079378060) (lf 13087473688) (lf 8707610890496253411364) (lf 792721505079378060)) (node (lf 12819259563) (lf 86871619387416) (lf 12819259563) (lf 12819259563)) (node (lf 8389369885) (lf 13423181868) (lf 8389369885) (lf 8389369885)) (node (lf 66528440393833) (lf 1004410480989077554) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1946378251) (lf 116561319460904) (lf 127554758180906) (lf 1946378251)) (node (lf 125907840311429) (lf 8855446045267516456984) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241445) (lf 17047289982) (lf 15638241445) (lf 15638241445)) (node (lf 3326211) (lf 6272640657369000624136) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13745036271623) (lf 3547567) (lf 9003074034455920082956) (lf 13745036271623)) (node (lf 1342130966025822242) (lf 1008918479804039244) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1071978770998051014) (lf 1144030862041055260) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104396091597) (lf 1008922878186094676) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 17043571204103) (lf 3408249) (lf 801732003874881574) (lf 17043571204103)) (node (lf 131953275011216) (lf 9371720687753653223440) (lf 131953275011216) (lf 131953275011216)) (node (lf 15101272277) (lf 9372026940224896368670) (lf 15101272277) (lf 15101272277)) (node (lf 16846332147) (lf 1004396185324437524) (lf 16846332147) (lf 16846332147))) (node (node (lf 46730922074117) (lf 13086556188) (lf 96768029491236) (lf 46730922074117)) (node (lf 173731159212076) (lf 1080947480969150488) (lf 173731159212076) (lf 173731159212076)) (node (lf 1843297) (lf 9371765739143089799212) (lf 1843297) (lf 1843297)) (node (lf 8523849851) (lf 1728592) (lf 8523849851) (lf 8523849851))) (node (node (lf 10551960982613777367054) (lf 12215148598) (lf 1098975073886928944) (lf 10551960982613777367054)) (node (lf 15503777927) (lf 927828389891653660) (lf 15503777927) (lf 15503777927)) (node (lf 16577798375) (lf 136353669906516) (lf 16577798375) (lf 16577798375)) (node (lf 3522833) (lf 1044909887320621064) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 90119) (lf 3375385) (lf 8781713103371979554824) (lf 90119)) (node (lf 105014166282383) (lf 12885450816) (lf 8781713125362212110384) (lf 105014166282383)) (node (lf 119310502109321) (lf 1144001175226662940) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 138553498501216) (lf 16040911015) (lf 16040911015))) (node (node (lf 110510650499207) (lf 3342661) (lf 738678309348737038) (lf 110510650499207)) (node (lf 15771984011) (lf 1080980471888609364) (lf 15771984011) (lf 15771984011)) (node (lf 53331750412365) (lf 1135039055815114780) (lf 53331750412365) (lf 53331750412365)) (node (lf 130307497500845) (lf 1135043458961997944) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9961593089371192508422) (lf 3539321) (lf 1098969579281874982) (lf 9961593089371192508422)) (node (lf 1378164161762451490) (lf 116557896908816) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 16711950553) (lf 12214255656) (lf 16711950553) (lf 16711950553)) (node (lf 2007157) (lf 1098994317488193556) (lf 2007157) (lf 2007157))) (node (node (lf 117108257235091) (lf 100066497314844) (lf 104464611000356) (lf 117108257235091)) (node (lf 69823350956087) (lf 6715389545532692463640) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457315920) (lf 1135017068803883052) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 13946306041455445950570) (lf 15571083368) (lf 13946306041455445950570) (lf 13946306041455445950570)))) (node (node (node (lf 1335443) (lf 3178789) (lf 765699906978791436) (lf 1335443)) (node (lf 123708011454609) (lf 16107724912) (lf 129755526299716) (lf 123708011454609)) (node (lf 13758980235) (lf 13825064988) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899593) (lf 9371810780636921724982) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2885804043) (lf 3539285) (lf 96766553096206) (lf 2885804043)) (node (lf 7315267629) (lf 5829855753602429288464) (lf 7315267629) (lf 7315267629)) (node (lf 1744981) (lf 7527046288075924013086) (lf 1744981) (lf 1744981)) (node (lf 132507192090831) (lf 1004384089891045384) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 26939175854093) (lf 1597475) (lf 1071953479075741744) (lf 26939175854093)) (node (lf 2007189) (lf 9298023783451228373008) (lf 2007189) (lf 2007189)) (node (lf 1007643) (lf 1135007169977434152) (lf 1007643) (lf 1007643)) (node (lf 139104933028053) (lf 950356289404665892) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10268893319) (lf 138551552344092) (lf 792724799251415078) (lf 10268893319)) (node (lf 4362592305) (lf 131951596797976) (lf 4362592305) (lf 4362592305)) (node (lf 1990885) (lf 9372026947921477763116) (lf 1990885) (lf 1990885)) (node (lf 1139548161054703836) (lf 720654014831771656) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13221568645) (lf 3309867) (lf 90169349013516) (lf 13221568645)) (node (lf 10773096719422698307588) (lf 1080971125167358006) (lf 134156257230956) (lf 10773096719422698307588)) (node (lf 100344827939109294114947084) (lf 918839882200645660) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 1135017070146060352) (lf 15906726091) (lf 15906726091))) (node (node (lf 42334217674763) (lf 3162467) (lf 8707628896098669903892) (lf 42334217674763)) (node (lf 792728653582860428) (lf 1116971880478375952) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 680007) (lf 136350046027806) (lf 680007) (lf 680007)) (node (lf 62129856913489) (lf 950349690724188172) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 97316511015053) (lf 1080971122617221136) (lf 1099005863165591656) (lf 97316511015053)) (node (lf 16577388711) (lf 864774695634042904) (lf 16577388711) (lf 16577388711)) (node (lf 9224371956932425629850) (lf 1135020364117164072) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16712130803) (lf 1004410480452206634) (lf 16712130803) (lf 16712130803))) (node (node (lf 10805780631) (lf 1134993975837745182) (lf 8707655929791062081578) (lf 10805780631)) (node (lf 46734412128261) (lf 9298023787849274884120) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047258181) (lf 116561118134336) (lf 7047258181) (lf 7047258181)) (node (lf 1148553160883421374) (lf 1071944681372106760) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 9597689991) (lf 3277117) (lf 104463000387596) (lf 9597689991)) (node (lf 22542605918217) (lf 1135012670153392192) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 954875276826345500) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630956) (lf 9371954901322555981888) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 112711552868493) (lf 3441009) (lf 792723705108496420) (lf 112711552868493)) (node (lf 11215908654132547092496) (lf 927820693310341136) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 2023623) (lf 9298023791147809767454) (lf 2023623) (lf 2023623)) (node (lf 132507124990184) (lf 1004392886386851854) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3422773267) (lf 954870333587488792) (lf 765702101975515172) (lf 3422773267)) (node (lf 104465551409306) (lf 8264852997332330070040) (lf 104465551409306) (lf 104465551409306)) (node (lf 16980353237) (lf 131952938975276) (lf 16980353237) (lf 16980353237)) (node (lf 1693419988264484952) (lf 14966833214) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1302683) (lf 138551552344104) (lf 8707664940288851722288) (lf 1302683)) (node (lf 8412670170696942895236) (lf 9298239960631389061144) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 136353133035596) (lf 16443547813) (lf 16443547813)) (node (lf 3211529) (lf 8781397851398063046664) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3490073) (lf 720654015100207116) (lf 1106053)) (node (lf 8191210140627843104910) (lf 1638595) (lf 134152230699056) (lf 8191210140627843104910)) (node (lf 972888033719779464) (lf 116553870016540) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1908841) (lf 139654083887216) (lf 1908841) (lf 1908841))) (node (node (lf 110511187370117) (lf 3440973) (lf 10738581518) (lf 110511187370117)) (node (lf 3288703019) (lf 1080987068958376032) (lf 3288703019) (lf 3288703019)) (node (lf 53331750412305) (lf 819741997224230942) (lf 53331750412305) (lf 53331750412305)) (node (lf 8855504637150434525356) (lf 8265096221399022469198) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 113809185431687) (lf 3375485) (lf 882798996190953514) (lf 113809185431687)) (node (lf 16308953267) (lf 138548129792016) (lf 16308953267) (lf 16308953267)) (node (lf 16711884953) (lf 13825065000) (lf 16711884953) (lf 16711884953)) (node (lf 68727597867109) (lf 122606553661476) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14295441557) (lf 13422059548) (lf 1071946878650286116) (lf 14295441557)) (node (lf 12953575607) (lf 8264916047727113371672) (lf 12953575607) (lf 12953575607)) (node (lf 1013431976714764448) (lf 9150503889449974857772) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2072827) (lf 15839420524) (lf 2072827) (lf 2072827)))) (node (node (node (lf 872488965) (lf 3309861) (lf 1044923083876270092) (lf 872488965)) (node (lf 1008911880453079184) (lf 16644595832) (lf 15570108496) (lf 1008911880453079184)) (node (lf 1679437) (lf 16643981340) (lf 1679437) (lf 1679437)) (node (lf 1080992019110461640) (lf 9150539923744552026166) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11476770955) (lf 3359067) (lf 8781713106670514438158) (lf 11476770955)) (node (lf 59926403915789) (lf 900803498021683216) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974726248130400632852) (lf 8855211861385427648542) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203773485263) (lf 1004399483054063624) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 44533509398543) (lf 107212047712272) (lf 11946688562) (lf 44533509398543)) (node (lf 34638307680295) (lf 954873081829687312) (lf 34638307680295) (lf 34638307680295)) (node (lf 1810635) (lf 954868679756480552) (lf 1810635) (lf 1810635)) (node (lf 139104664461525) (lf 1062965521542905892) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10671546503) (lf 10603487262) (lf 8560145025396877279270) (lf 10671546503)) (node (lf 106115691323553) (lf 7084369463003828371480) (lf 106115691323553) (lf 106115691323553)) (node (lf 1990887) (lf 13423263798) (lf 1990887) (lf 1990887)) (node (lf 1139548161054703836) (lf 720657313366704136) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11074183301) (lf 3260721) (lf 6494019602851450667020) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 1135014320695902262) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713566560397) (lf 1080969471201902620) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 8855355995265201438784) (lf 16040943787) (lf 16040943787))) (node (node (lf 42334217707533) (lf 3309923) (lf 96766955749396) (lf 42334217707533)) (node (lf 1062946280693858444) (lf 6346391609265000529936) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 974871) (lf 7527091324072197799966) (lf 974871) (lf 974871)) (node (lf 62129722695729) (lf 1004399483322499084) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88520417976457) (lf 1144021517400522768) (lf 15973220462) (lf 88520417976457)) (node (lf 2039991) (lf 1008889885857382424) (lf 2039991) (lf 2039991)) (node (lf 8389402717) (lf 1117015860944044072) (lf 8389402717) (lf 8389402717)) (node (lf 17114783987) (lf 14161362986) (lf 17114783987) (lf 17114783987))) (node (node (lf 10805780617) (lf 1144021518340046878) (lf 8707746001783609655338) (lf 10805780617)) (node (lf 117111747322053) (lf 1117002668952191000) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 138551351017536) (lf 7315693605) (lf 7315693605)) (node (lf 3195139) (lf 6272631650169745866760) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 1044912086343876620) (lf 10134610055)) (node (lf 57727112241161) (lf 113263121031246) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465414) (lf 954876376337989660) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873069) (lf 9372081002112122585152) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7527046280383705464964) (lf 3359091) (lf 1044925284241702948) (lf 7527046280383705464964)) (node (lf 91882494649641645356941328) (lf 1143993478645350416) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1777753) (lf 8855392005370522796062) (lf 1777753) (lf 1777753)) (node (lf 132507124957360) (lf 1004410478573158414) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 7748434236364146507923) (lf 1080971123154092056) (lf 6567833613938326896676) (lf 7748434236364146507923)) (node (lf 137450900242586) (lf 9371657641756916432920) (lf 137450900242586) (lf 137450900242586)) (node (lf 778319) (lf 900819992575393836) (lf 778319) (lf 778319)) (node (lf 16712130793) (lf 1099000917779185732) (lf 16712130793) (lf 16712130793))) (node (node (lf 1946378253) (lf 918828892922937388) (lf 882802289357127728) (lf 1946378253)) (node (lf 5302181895) (lf 86864103194652) (lf 5302181895) (lf 5302181895)) (node (lf 7449944167) (lf 123159127523406) (lf 7449944167) (lf 7449944167)) (node (lf 3178765) (lf 792708306576998408) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 78074720927756) (lf 1597573)) (node (lf 106113677910169) (lf 14227767363) (lf 107764890763326) (lf 106113677910169)) (node (lf 1044953874296242312) (lf 139646432772124) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 66528037642281) (lf 900825490804703286) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 900799099506311300) (lf 3457359) (lf 90169483231246) (lf 900799099506311300)) (node (lf 24741897609229) (lf 1117024662070427760) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418129) (lf 1008893184392364062) (lf 62127843418129) (lf 62127843418129)) (node (lf 1957999) (lf 9371954912317672259668) (lf 1957999) (lf 1957999))) (node (node (lf 711647915559436422) (lf 3506557) (lf 1098971778305130538) (lf 711647915559436422)) (node (lf 1466533) (lf 9297978747454954586128) (lf 1466533) (lf 1466533)) (node (lf 1007709) (lf 16643981352) (lf 1007709) (lf 1007709)) (node (lf 13724936103172250681444) (lf 14966587472) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1677910035) (lf 112163272884252) (lf 127554355527716) (lf 1677910035)) (node (lf 140200686117047) (lf 9371720692151699734552) (lf 140200686117047) (lf 140200686117047)) (node (lf 876645) (lf 8265096202707324796972) (lf 876645) (lf 876645)) (node (lf 2056435) (lf 16376291444) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483134469) (lf 3227943) (lf 6272631652368769122316) (lf 2483134469)) (node (lf 319523) (lf 16913031292) (lf 15972810832) (lf 319523)) (node (lf 59928551710733) (lf 109963377033244) (lf 59928551710733) (lf 59928551710733)) (node (lf 1925227) (lf 9298239977124063477814) (lf 1925227) (lf 1925227))) (node (node (lf 11476885643) (lf 3318163) (lf 747685509006147604) (lf 11476885643)) (node (lf 130304007577771) (lf 9371630615761105649680) (lf 130304007577771) (lf 130304007577771)) (node (lf 9003002018649834406084) (lf 100066161770526) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1080995317913796814) (lf 1071979315988381704) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 44533509398537) (lf 10939924496) (lf 13154648132) (lf 44533509398537)) (node (lf 11437512784544503578646) (lf 9371864802941729341456) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056415) (lf 116561655005224) (lf 2056415) (lf 2056415)) (node (lf 9298276040563618513108) (lf 1004399485067329574) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1253401) (lf 819744752982736926) (lf 8781695105466144456742) (lf 1253401)) (node (lf 565315) (lf 9297978751853001097240) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 123157516910646) (lf 1925315) (lf 1925315)) (node (lf 14093884496544902398014) (lf 81372987424776) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1105927) (lf 3277107) (lf 792710505600253964) (lf 1105927)) (node (lf 10847144912192706764834) (lf 109964250579008) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 130305886822541) (lf 112163608428572) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 8265069192104676802624) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017453136398098442) (lf 3342697) (lf 8781532965983954173972) (lf 81000834017453136398098442)) (node (lf 62125695672361) (lf 8855148803294062952464) (lf 62125695672361) (lf 62125695672361)) (node (lf 1777863) (lf 9297978755151535980574) (lf 1777863) (lf 1777863)) (node (lf 13577312605488510992432) (lf 1044957718492545036) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6493974569610265067656) (lf 774702701744513048) (lf 7010510435711887654948) (lf 6493974569610265067656)) (node (lf 2040001) (lf 1143997876691763224) (lf 2040001) (lf 2040001)) (node (lf 6241820701) (lf 1144052852273938472) (lf 6241820701) (lf 6241820701)) (node (lf 16577781943) (lf 11811840048) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 1597480) (lf 1071950177185169450) (lf 1269787)) (node (lf 117111478853765) (lf 8265096191712208519192) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 16107765872) (lf 15906709733) (lf 15906709733)) (node (lf 3285391) (lf 8707601867903835865096) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13356032135) (lf 3473729) (lf 8781695091172493295628) (lf 13356032135)) (node (lf 57727649128457) (lf 138551888470140) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644899552838074382) (lf 1008922871206674460) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091621) (lf 1135019269706186828) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1171471) (lf 3277173) (lf 11007164452) (lf 1171471)) (node (lf 132504104607889) (lf 8855211853688846254096) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120967257) (lf 8855446048566051340318) (lf 8120967257) (lf 8120967257)) (node (lf 8255332403) (lf 14161133582) (lf 8255332403) (lf 8255332403))) (node (node (lf 46731190509587) (lf 89620801110044) (lf 8707655926492527198244) (lf 46731190509587)) (node (lf 8389140509) (lf 918817891967893528) (lf 8389140509) (lf 8389140509)) (node (lf 1827023) (lf 8855256905078282829868) (lf 1827023) (lf 1827023)) (node (lf 16712016089) (lf 127550328922192) (lf 16712016089) (lf 16712016089))) (node (node (lf 10551960965571011592206) (lf 1116987273641295907) (lf 1044931877553176624) (lf 10551960965571011592206)) (node (lf 13490512007) (lf 864777994168942620) (lf 13490512007) (lf 13490512007)) (node (lf 7449927719) (lf 139651802185806) (lf 7449927719) (lf 7449927719)) (node (lf 3375377) (lf 8560145008904202862600) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597575) (lf 3440927) (lf 8707529812508821061644) (lf 1597575)) (node (lf 123708011454623) (lf 15033172035) (lf 130854635290686) (lf 123708011454623)) (node (lf 5167996939) (lf 12214255644) (lf 5167996939) (lf 5167996939)) (node (lf 132506789404873) (lf 8265006136212335362102) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1138699) (lf 3391829) (lf 8707628892800135020558) (lf 1138699)) (node (lf 59926403964941) (lf 1144046259834699888) (lf 59926403964941) (lf 59926403964941)) (node (lf 1745107) (lf 1144001175226744862) (lf 1745107) (lf 1745107)) (node (lf 69826438324303) (lf 9372081028500401651824) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 927828394321764486) (lf 3441023) (lf 882802294725836848) (lf 927828394321764486)) (node (lf 16443138213) (lf 7600923328666862616592) (lf 16443138213) (lf 16443138213)) (node (lf 1007699) (lf 918834384642424872) (lf 1007699) (lf 1007699)) (node (lf 139104664576213) (lf 1728672) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3691241495) (lf 123158389325852) (lf 134151425392676) (lf 3691241495)) (node (lf 17114325151) (lf 112160387203096) (lf 17114325151) (lf 17114325151)) (node (lf 942115) (lf 8855446056262632734764) (lf 942115) (lf 942115)) (node (lf 8389566573) (lf 6493884492663606050824) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 4630814725) (lf 3162411) (lf 738667310071709708) (lf 4630814725)) (node (lf 1368227) (lf 109964250497078) (lf 129757942218856) (lf 1368227)) (node (lf 59928551661581) (lf 1116992771199516700) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960523) (lf 927851487286640704) (lf 7449960523) (lf 7449960523))) (node (node (lf 15944059559947) (lf 3473761) (lf 1044923084413141012) (lf 15944059559947)) (node (lf 97318390243469) (lf 864770297587531792) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002017000365523092) (lf 113260301500446) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1974385) (lf 1004380791624548364) (lf 1974385) (lf 1974385))) (node (node (lf 10035389090457605750792) (lf 878307490117713936) (lf 134151156957264) (lf 10035389090457605750792)) (node (lf 16577388723) (lf 9372080975723843518480) (lf 16577388723) (lf 16577388723)) (node (lf 1728667) (lf 1117004865827602472) (lf 1728667) (lf 1728667)) (node (lf 8121147447) (lf 1044957720237375526) (lf 8121147447) (lf 8121147447))) (node (node (lf 1261056275853262856) (lf 109964250300446) (lf 134151559610406) (lf 1261056275853262856)) (node (lf 1630403) (lf 7822284261949826400280) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 139650191573046) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140204310388927) (lf 792721504474628104) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2617368583) (lf 3424567) (lf 9002803818478277361676) (lf 2617368583)) (node (lf 126455045701766) (lf 1008911880586788928) (lf 126455045701766) (lf 126455045701766)) (node (lf 1062962225558880396) (lf 131954818023452) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68727060930637) (lf 8855392024062220468288) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112709673787531) (lf 3260783) (lf 130851816718356) (lf 112709673787531)) (node (lf 35737416572945) (lf 9664004112) (lf 35737416572945) (lf 35737416572945)) (node (lf 2023635) (lf 7600923336363444011038) (lf 2023635) (lf 2023635)) (node (lf 132507192107241) (lf 1099000914021089292) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 792721505079378056) (lf 878301993096364056) (lf 8781397866791225835556) (lf 792721505079378056)) (node (lf 12819194011) (lf 6715326495137909162008) (lf 12819194011) (lf 12819194011)) (node (lf 15101305045) (lf 112161729380396) (lf 15101305045) (lf 15101305045)) (node (lf 13872496543863466164312) (lf 14966734898) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2080595987) (lf 123158389325864) (lf 129753781469226) (lf 2080595987)) (node (lf 125908377182341) (lf 9150593950447406153752) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443613413) (lf 113263388508236) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 6494001586253917896712) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13745036271621) (lf 3178821) (lf 129751768203276) (lf 13745036271621)) (node (lf 10994736873683535806474) (lf 1080976073842098252) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 999912930287337614) (lf 1080987063388209180) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104396091565) (lf 1135023667752697940) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 43431850270727) (lf 3424633) (lf 91270203179046) (lf 43431850270727)) (node (lf 1080969475564863632) (lf 100065222246416) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14564368585) (lf 9298275992726942973982) (lf 14564368585) (lf 14564368585)) (node (lf 16443662515) (lf 1004410478975811604) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190509573) (lf 286748) (lf 8707664933691781955620) (lf 46731190509573)) (node (lf 173731159048220) (lf 1116976278524985368) (lf 173731159048220) (lf 173731159048220)) (node (lf 12986944728738600517712) (lf 918844286689706028) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8389615731) (lf 1826896) (lf 8389615731) (lf 8389615731))) (node (node (lf 88521357615255) (lf 12214362166) (lf 11811815472) (lf 88521357615255)) (node (lf 8486430125394151096454) (lf 954849988058529820) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 138552693194836) (lf 15638257863) (lf 15638257863)) (node (lf 3391763) (lf 9127460872) (lf 3391763) (lf 3391763)))))))
set_option maxRecDepth 524288 in
private def p38511 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x230c40d88c1270207e298ac49f26294ede9af8199118a07e4412c87d10494ed62b0858ca76715143d5485f9202217a9d8c55109f24d7c0de93af917a4eb6480880aa7571d2c3a385bea6ab246c9aa53a9a4ce4d8a9d3c563274b1e3c3d553a390e221e448d88c3103623040fc85190b054d069a0891891eb1c5c43288f911e94e86356847ca6ef4ddc40d47918f261e442df539f804203ca9cec4a30f221c12402c49f10094e6e2bc8795073e1f229ccc11108fd4e5e24f856509754e5624f84baa7270f3c25b53918bae1a329c7c49f096d4e3646188c0a71715a49c4c6430dbe4b5a9c3c815101149ae93581bca70b06bc04ec3f709d9026e04d800f01394e0e2b187aaa693188c9a452f58bf6175c97a5381898a160a9bfc71d0e5616fa9bec30b06cd4dee185836aa6f31a9435485bea6eb15c49ba5377923622e29aac57126a94dd62c188b912364d5640d891926a94dce0f2810904154d6627a849b26b14dc646088c310f14dbe45c936d923624629b5c12503e54da63c793678ad219f43d653658ae21d141c387b6a6c715c43a2838b0f6d4d861cd81b124b14d7e27c8582a69b15d49a6535d87e61052488c9131221228648088a0a6b7126c27884af251a494a9acc4af037a4d5e44f891310114d560fc84cf0f6d4d4e40d891b1172160a9a8c7950e924d3e2bc83930f854d362839346a69717ec3e053498e9215e430e85bf0f261a943e047258e361c942df48239186208a40ac91310294d1e2b1858ea68b23044618904a687206c9a0c91b10e14cfe0d292588d2b15d434a533d8ace140425d424b807e092a99dc565079e12e299cc4fb037d4cde2159274a66b02bc95853338c16182427653318c9e1ad2997c795265b1d543e14261847e182c130532b920a203e461880ea65302bc075532790a2209a992c5d70c594c8e2ec862ca5cf176c94c8630a5af175c34740f5a5ae20a2078c0f1002203d2415d2e710554c8628584ec90831b942eb86010c5920ce32182cc84ff190413f459b8c024b622cac05f046a20cc12c85950b360924987827e906708d441988351212242c41388410492165c13f531f8616341a98ec117263701bc27652a389ae1364951486791c2219a98cc7890f554c5e2fd86b484ff029c13f53158abe12ea989c0b305114c462b387aaa61f20fc413530d801e045a442c8b711094c2e22884590a8d4c261fa8414a60f11542a353058bfa16fa981c3ab06011ec636087b0a6030fdc01552ff876e12a41e552fd846a174c12452fb8d7e1a2a97cc6bf0c594bde27f84eca5eb1b7c317426180ee0982948c05125214bce321868ca5e307ac0f4802aa5df16d435a47cb8f960032976c12705cd4bae0f4836a8f9f1f3c00652e98bc61a32973c8f910c923ce479890b11a50bb696782ec87d30ef422b83e8a5cb0edc2e884a907994b8e27f84baa5c3114c226854690a324244284811837e1f8e3f1881091b3150423047b18c7217bc33385a111b2242446347a98f5214c43d852df877a0fa296ec5fb0c5d4b6e2fd862c91ef238447b47cd8c7608e43e652d980e2097a96bc90b10951f36052843f0f994af62d08835121623223e6c66911b21f3495e4837921220ca3e9c7d3106d1f7e2d087df11a14b5634592d38c8a191c2a352d185d24b3e419890910914b36485884088cb08f496682550b46169423252cd801e004412f85ad05114b2e324828890af058c18247d78fae215a3f7c83f0fdd4b261de80530bd20f92963c3bd00a617a41f348058a0212f23edc7db100920fe484883ea58b20d4429c90b10a5119612f80190511117e232852f08bd4b0e2138460a583143420a47f3916e1fca95fc7f1110323e444052bd907e09fa95dc23d00a617a412a52b991b64ade47c882aa56b173c01d824e91971f4c46585a0a56702cc958c64f05114abe334883f1212236234ac55f09fa1632348c6910b4a1a52598c91b1035047e268881f120222b208ec11d0032047a596d2af16562cc42448b2ca55f4abc73a848b1cf54abe24b84911ce14ab602d85f304b11bfe37f85d90e6d4aae2df86ab0d1d4aa630386430d794a9e39d8767254b0ea447f890110e94a8e2ba87c10a8211f231ac5750a0a1632319c6350b4618ca950c2e5174d4a7e2ba849f09fa13b27eac26d04ca3f5294ec5750a0e163a93bc57724ed4a6e05782b501d54a66202840109d94a5e32786b68ca31944144529586de4a4e3cc87970b7d49969328213082f07940154411882e135c2085291877a12d42f283e8a51f19343258546a51b22ec945c913113d4a260f280baa50f07cc942c8a12507240440b52818aa207cc2c08815122622ea44cc41b08851f863f08898a4ff08945fb527d8a0a15d493a852f0b1549ee1cf8ddc8993133c26487b6a4f315dc1f9842308fd49de1f98482a4eb0fcc2ba847ea4e71e543e252718aea15842c5526f8f1e1eba35dc42308b51ae635d85ad0d7149b60df926b9036246c40352698f6e499e41188c312450da6329854686cf0da42a28366a4cb06ac0f18212a4c719c434185bea4c30b9424b925f819a04f292ec57303b2495292dc6730d0a16fa92cc1e70419495e27d8762a4ab0e1492852538ada13c42a58582a4a3067c0fc524f8ada126427c85868aff15342b68495016313e42bf40ad815a02c42a3524d846a092a925c04901d9) (ReplayFast.packedGroup 6 0x51262678766a8430b84a1054479182511628494438aea158c2c554418c2e4812a1fc8930fed4ffe2ad93fea7f71b749e6c8ff1202239a9a9c2230c694c4640d891b11f61d9a460c80b0f1e23046ad93fb26a62e3c0cc943f1036246c40393cd09ea365c3939310a87f07642b9925d03f235d41c4942d1b494f369e681bd1b2e05c49dcc50127714d4e9fd88c126a613c427c8b8d2717159ca12535391820d3c40588c11ab64fec3c78729287e4d4ca20933d27160e0c280943b171951065cb8d7d070a50ea9a9c80b1ab64feca1f81d911821544394857328824e2c28593531add4e2e3c787490af21f043bc942527161ea2a20c1d90ae62e5c6be819902f649ac92a543f8aa207642b983890b0650ec45c8b871236206c92a543d85c20ea29fdc35911814d4e9a99254918323046b249ad87121cec2b9819909f626b49fd47d9801a22dc3ec48c1918235a2a1dc55103b24ede2b993b6a7871ccc9e1543983d64ac612092b0a86b06640de44bb893e159c25d542f83d6109c2a348c19ab6202c2b993c91172246c40d925d1182230c48281f50f1e3414a179435045a50ec2bc943ca86b202c2b993c91172246c40d925d1182230c4828d0509ee1e3c790943d287250eca1a913328460e242998da70f56185c3838768a87b13dc9978d7705c2185c42e876707061ce43e1543b869a50e62b993c91172246c40d925d1aee35f4170838910b950be4058d5b03ea50bc116834d0ae64f2445c891b103649746ac542f901615cc9e488c11186241445c891b103613dc790942f06b64cbca1a9133071235b2a1bc081037d50d62b993c91172246c40d81d9070607e40cc8b84a85f202c92e878f285e4d9c0789035069a50c2a19cafd019a364aa18caf3019a35c2a17c80b0f1e3c84682942f0ece183ca1880911f96104413a92bb21ed50c61a68d6ea85f07642b98739099e1cec0fc83830f860d346be52518ae60e2c928542d8af24cba9d0c3f3274150ae286809102c2057c05580f3009a0124a14c40f1fcf13a40ea480b90163f9c6505427819a40a2452c8c311494b2e31991488ffb21f43fe4fe78ac650949654fd9a0063f641348fe69127246c44954258f1e1ca43d552cb8b1e079c965835b28471e3c9bd54218c2e4a9a965c58f07360d6a2c7c5630aea0864284858e8383090496541b9838213140dc53b9893e4ee2a0fc48f0aa215b420d941d0fee1fe448d88eb112622fc23884c10b014e4e24f9392a83b0334245813ca677127c99d48e991d623a2a0dc5690cfa1e9aa09c74b0c3a1de21ffc4ed0ef218a41ff48d1833a4ec2405c8d110163282a08c6170ecd21762b694129017202c6b244b787aa12da405c78f073e079c1b5824325660db4405878f267a35a21eec3dd00a9202e18194110ada4f2445e89011016230446189051172246c42e8d0509ee35645c2873f281e1d9aa08c2430af2079c1cf81a5042602cc144864f24e54cf62bc87490f854b8e24f85670e664b8a959c75525664e6a468cd6d11a24cf465053b98e4e4ee299ed411267a50663c781e726f54cf699e8d64a82350446b2541790e20ea2a0ac4f5279950461cd933ca787127c2b393c2a67b35a41ac8d590ae22e140ce93b102e205ec394933d1ac526ae2b487ac91a335b46ad88d119421e3c0f3836b06060c2c4d583871ab126ae682875b13560d6a4d6c91b10e223ec40383a90ece09dc0df49ab8af61cec2b8933f042a359427b93c91172230448d88c310ba21e448283a90ece0b7c136833515e52346468839b194123461c18d050e7615c4a0889ab135a32b465184f7279222e4460891b1186217448c8879120a1edc1d487630ece1e0c3c285c50c2609b40b2c5a102ca2344437885aa8231d6c0f3835b070615c46829411042a5052a08c1a50ae234142bd820b282250565788d6505be504e9ef93c8a82315c439d810d1a0a27ac6b2825b09ee4f2446088c310f224141d4876704ee09b46ae80911f75503e0ce833904de06faa06c49f27854ace3ca839d03ce4acca0152698ae249a29fcc4fb27f14a0e2ad80cd10164a0c0f9540b89f6157424d817b0e2212bca04d3eb0ec5501e38387aaa7df126c0bd93eea80b06440c4802aa80715ec0d881e7042550062b387aea7ff03340f953fd8846151a9e3c56d0a9e1df49e353fb903624640fc85270f6d227e2aa889ea7f306f49958762913f1df439d849b09e61c4444f53f78aae05ec0cc9358a4d349a40fc53f58eaa4f462bc93d0a7e714c4299836aa7e3126c9f7c711095d4d862bd9360a65f0e74997534383f24d0c1d453ed8aea164244fc4af113e229448988c311fa247448b875f0f6a1b043d053eba51623f29f4c08b010a00aa9f3c91b10b94f9647e8762a7c74db447d48a9923622a426853e18e9e1d4c2df53dfa6e20ea29eec52726c512ee28184baa7b71c1c3b153d98aea14142c5487b90fa21ea9ebc921112f23ac44b53d582f61c449ac53d38cbe033422353d18f121f0a9e7c73326214f360bd81bca75315cc1c593a8a063033481853cb87260eca9e4c4f70aa2160a9e3c7b726de160a959d2b306d9059619a833b02ca0c229e2c57b073e49629e1c18f09754f062518546a77f1ae478e53bb8af64eea9d4c77d275249429dec4e509d64eee1c89258a67b127c99e53b98ace12ea9afc55126bd4e0643888791236)) (q (ReplayFast.packedGroup 6 0x16bc39b41ad835a0c32a75c0b3256153a6a6d932b24ad539e32b86d8a9cb1cec3db54638e0e518aa71d28f08f210b2a70c3f308fd537ea09878d0f555376213845ca9b706740df48d38e764f1a30cc619115722ac46954d9808e0f8aa6bc4250a8d53562838592921306cc48454cba9962272a69c5070b154a1e2ae817b250e4fbaa68c19903b207daa67c54b0e22494c94684aaa99b15442c181d91172532e59881f6a9934a2c45d85829147224445154c7895a4a2c45d85808fc31f8447654bba9761f22a62c1ab0055530e39d94c18efa1edaa5fc1e7041552f632f86d8a9771a5c23a54b989f20c22a5bc3830f750c36186816ea7d74fac25553e5884611f2177c4f50e22155425793592516133c9f240f5a49a03d417754b5883611c2a59c52508e152c60d5816ea95f181c13154ada51e1adaa3ac6570f5151263c487c4a7931f6445653b1a75a22c427d944928294e8e27d817b27de4e169ab81baa703197c36a535b8f96200295ac71124ad4ab63c487c0a557106c23752818aa252a293fc05107c91f9e211847e8fa3176c1f047cf8fa21fc20bac03102ea020c3e787e6a4cb0fcc206406d80ce01b423f4fd58086011c25c491b8366244e03684ec921b1c1c0b884bc9217157c2c54909835a00aa480c44108de224c44548ff8c864aaa47cc56d276123be2b693a291d715b49c048e18af6499246bc56d2501233e2869474919b0b84a2048c98a964d6a3e6c29f0f99092e2ea824a918f15b49e448c38af64e1245bc26b1fa9215e11d8856916b09bc95648b3846a4ad22c3c21924fd07ee2b981fa861315b42c3430784760c1a182c23b061109ee11d830484b308dc12c4257846e095a11cc23904f50a0611c828084fb08e413e43c9876e0f221e5c3b707950f361db83cc849308d4124424f846a093a238c56f08e112be24d84ae8957126c25545858ada16123dbc5710f6d07de2b981f683fb15cc0fe47b98ae21ee23dac5710f691ef62b887bc88ef15bc23b44758ade11d2237c56f08dd11ce2b78472849b08d41264247846a091a3fdc8c30ff51f4647c87d08fd323e43f448ab921622aa3e7c90b0f9d20a64858828912323ac44847f991d61fe2268c90109a120f6480883c9163240447f47ed92261fb20b4c91302d12236489888c8df3246c37c47ff92361ffa054c91b015121be43788d6910f21bc44343f1916e0fc23fac8b70fe91fae45b87ea8f0f23843c3486d91c221b2401c8e1100522be48488ae8f9724243e54787921a1e1a37cc8ef0df1168646685a0915f231c2d048ad919e1682455c8c90b4114a645a8528911322cc29447ff915e14a23f6c8b10a51134645684d08fbb22ac26843f191120fc20b4c7ff02d102a63f680a8801b1f7400647d58faa00323e8c7d1001952ae0cf81f98ae607e2a54c4f90b0315b42c0539389fe15949c954a7834a08323ddc5710f75495e39f9256a4ab15cc92a44b78ace12da9a5c5792695516e286945aa94b089c9f6533f8af64cfa9a3c579268d4b9601e92e484ff08e413f531384824c4a96cc23f25b14cd61209334a947181c94b465184821942939c57924e50f861de83e087cf0ef41f3470589461c120b7c4a502dd095611e825484c708fc131458d8aea163212fc23f04bd097611f825c84b708fc12d44bf893e12fa25cc49f097112f624f84bc885b0f0421643e3877a0f8a1f2c3bd07c911fe2bb847e8b2715d42c9428984820a22240c577090111f62bb847c890715dc24144858aee12123e4c5790f911f062bc87c08f8b15e43e242118af60842105c57b041549662bd9258841b15ec106420f8af6083a3e1c5790f851f1e2bc87c6a94314149da54038736500aa4fc78926794fd61cb93f4a73b1d3c9ce459b847e166a232c2b308c952762829270a937068c0ea42138af6084aa4cc3f509d9525e249865f246952560ce80b189f215b40df93af0161524e27c881124a55246211846090232044462548f8a1652363148778a9174f8c3b154898082024aa43c5d90e6e1cbe2d7862c896f127c39784b6a6971d4c9a554858cd64f82a41c5fd0c6152062bb83f309d94dce2bd9372a8ff06749ac547d8cae117a9dac575276923462b688d0922f07649d448a5914a245a9afc56d26bd51ee27d871127de1d969f58764a8f30424086802aa7df13ec2ae93eea8ef06949e245838ada160aa3ac09103aa13a420a54738e7e1d8aa38c1bf28df4cac3b3546d8ac2116aa35c21926c151a62ba8219267d519e2b9819903f1206e30b881aa8cb4d041d4546382e24e523c6c78d0f1616faa30d3af0371517e39487a8a8bb16fc39287470ef121f63c49366903321f440c545b834a085404881d4a8b3158c9ec54578c1e1bbaa2ac76711f6246648d857112321edaa29c575268d215647c8854a8a34d143b35375a6ea131426192688b2315d410e8590a73315ec1f99398a88f1cfc3b353c38a064f0a996c57b07424cb2997c0e5005512b624d84ac9183033424a9074901723042b19425288e202c46085630aea1e3c2c584fd28a21eac3839453265e0d6aa29cb9727ee3672a28c8c10ac651442c5c5750b15514646084fd0ac64f64a23880b1ab61e3c68287ab0e0e51444d68b88a8a32e4c9fb8d9aa89f155ca26c17b26b1512e2b19424a68715cc9a1481b8ae60ea443888751236240440d88ff03f2) (q (ReplayFast.packedGroup 6 0x4a2c45e84ad0b021eac2b48d8d092a10ec57b81f304360764657477f9832356c3bf8b8495531c443b1477f8efe35aa40bc50b0c5210323bfc17b06ae205cae892532b9e1dfc45d48179ad2205c6ba8aa91af5205e0ce88169553494c94693ee902f05ec17788f91b4519666b18d5b183219641a5881692b306640ec84f502f6155c9c284af113a229c598881926d607da40bc81712b22e124adc19902f6155c4ad93a492b325643c7856315524f646b74aa989ea05ec2ab873f280e54924acc56328964f646c24817844e205c4ac949d171125665548b950d7e1a44a8e8b8a902f05ec10f8227102e255e4ab895905de32ca4accd6b0332076494393ef27460494a65495785de2bea40bc21f044e255c40b8959293a32924accacf19661afc34880f12a2e329a40bc4f502f6155c0ec819915e607cc4ac881695e7076457980cd15f24ea46c8949d1b0d2be6a18949d1add2bce57d93a915e5255e11386bf12ae36a457c8b5b0d2203c4a8b8d8e96b752746c249578d7e4d446d589570d2250cc078956f1b25255ea4e8d888cb319646b140bf819a02fc1e488870019203e02580ea8cb3356c1a595d50cb22e3460c880f12ae2e124fcc0b30055255e6ad8d6524a622f49d6817b0aae22ec94584af0e0e06f40ca878f03ce0e441b68213262619243d4480f8456255c5c78d751b4254a4407890513f1255e92988bd1162255c5c98b8713f31cfca0849578246255c6ad49f78bae1ea24adc70726b125669d681bc92af05ecae44781833223e232ccb8d183250e4aea86591ac501f63ef807d001919666ad86590f022e3c6d18da102f61dfc38888fd101254423c0cd5b24a622e445d88bd26da22c43c095871b511e0648885570efe25645ad8b930e22563c9598b968eff4a2c9f78cb1072b0e54a7b46598cb22e3c6d18da10df305ec1774659a4a622f49d686592b962e5232cd253117a22c445d89112516223445c936d0aae126c4fb895712b62d6c5c98b8704361c44a67958f0e7e2aa42578b970ebe12640bf83990f2a185430881e706d60c0c32c85230efe1e04457887f27a519663d086f90cbe1964aca49f7a4a622fc47488bd275a22ec945888d117215b42ab849b02f64fbc25784ad196227dc4fc8d790e1a1c5410d819d15f206ec24c807f00fa576c46b80cd02621e7c3ce83c90db21b743ff887f0c7e17bc45755db8a4a076c0ee800d110e4f4e9e983c8abb3197c22355d7915e21faaeac3571ab5574e0bd88d0ab93365c47c5439971a3064ae48d631ab6155cae98b8f172a2e4c3889253117222ec45e936d122222c4ac78b9707261e54a398b870616564c3aa836728721f22974c64925d1574e0bd95cf1b4657461778da0ab9f0664ae6c17b11f1572ea948d7aab93358c60c8b851ab60d446ad93512b9657246ac55cb833205ec47c8da4ab9307649d4838b2876368aae3c52f0b1557160578288ab8753f445c55c1808e4b7aadfc3c10a8d56f69c69252a56b4ad49a29252ab770f0c22e55b9918a1ff409f55b78a961602adac6ad08f956ce9bb9252ab631c1c9d255afa4ce1eeaad6c3ad293d56ae30786daab5317ec3c855a789d6084aad2c7910f815046a088d04ab47194c05c8288ab43218442f882327bb247c9ee559f8e761d8aacec5a50511566e32185beab334d1492b559781023412058c0810161565645688850791564e18595918f2a0daaac7c77d0e761e843af86c10f69563630b8768aa670404a998472ab17040409d5589820207da6cbc19d03322bcc10d8ca2971b56245c684f91b2d562627a84f1171d561e1a58d050c2e1da4a2387111af5524e0409492a92b0204a4a5585a3ea12a486755838d621abc2df55818bc20f92abac7c10f861a5c1c1957508e955fe0f28113041555f60ec9250aaf7224c238557983b207e2abbc5531132228c2555575913620940fd5535aa6a07daab9d41d0d8a111aab8c8cb10c955be32f907eaadb2094483556b920a55a69c68582aacf02ac075556591621d8aab1c4e7082955861f9847caabf148c223555da71a1612a42c6772909556e20d87feaab31d1c382555789b213ac0ea55558cfa1bc2aa9c04d07c555462a18460aa9f17941f3554d821e00aaa64d4c9095d552e1f385e108c155260388262aa3f547c3d75547828a11faaa2d3770b01550e3c495418e921f0232dc65b088d54fe3a294c0aa7b06540fb553b8bd24b7aa9cd13921fe09a48765537912e22faa9ac4cd08e154ce29281f6aa630e0c34b87c8aa5754ac404552f902a07caa96d3af250154ae0669506aa530674a0a55278a821ebaa92d409095d548e02683e4914b22943d0552188de4f5c3da5385a70a12baa8fc54108c553b6a769414aa1f1df439d950eaa3b03c4a8bc65f2a2d546e1cf95198f2a1f0aa8bc0cd20fd545644b8820813b01bc04e55138efa1ed2a88c1bd099e1d8aa87c69d0f695436023804108bd542e2a084612a13116c02683e6aa0f156c40a888d03e614942215505809203aa187c751061e1c12a81c5230f69540629387b6a9ff0f5c20754fd96624db49eed3dd24a1242e27e890aa9f716fca7cc4290d4e11f2a7bc1e70616500c1b583670f324c4aa7ac60f0dd553ce3be873b0f694d8e9b193e324ad53c624d841508220fac1e187dd251612aa995d4db2656511aa77c1e7042553b63f18924861b) (ReplayFast.packedGroup 6 0xcbc198838113b227744aa944f12f92766134826d22e10e068f590d12306485483182650baa07c41c0476593b2291c5218a4b1482257c30b85530eca05ec4c451b1a7ea4f443a787530f1258943d6962b293e19fc99287ab064a1a1434487330f8a190cb0d92df05161e6c1d2962f2362456c01f85d52c520df2b17c7892c4a1eac3d6962d056e0c9c9e887530e9e0af49fa962b064a0a2c3cd83a522c258bc416886706f958be2e4824f049200ec01b8273203958b61818366ac5708fc131801f24b558a643292b7049d589e19287a8ac4b0c0c9f9562393b2291c1518a4aac431ff4462561f819a0502b0ec5510545479e1129452a39727dc3165027a04e0a5481151c1a2fa411c154919aa2ff40d48a6829f223132c66588766a2df09d413b916584de4552151c4f70c2e51442c1429385460a4c8f3828d22fd0a4e149829922dd0a8e8e591c105464592075c0ad2a5a03aab0dc015002e4f82aa4c6072a9158662fe8758ac2f13dc2c1561582e25792b09c7c50f8e1d4c3c856118a9a1602b07c39928f1583608a81130055582e0789034ac130134b03c0ab01d9581605780ecac074ebca6d48ab9156186ab00c04f097d57fe0278053097157f62d885b70d6d57ee2d286b6ab87098c3a986070f912e2e0cf873f09ee0e2c5c59463ab86160a9adc03128ce07f429081d903c2077c02c84d103060ee49ad533b91624eb4a314afb89fe4e4c99d870702e22beaafcc23704760ce2afbcd89117557d61b3836b03d60a22a97d52f103957ce40e80cd0ab654baaf8c4fb0379518e27d946324ad57be291846ea8c7518c0de4afb8e7e2beaaf6d25b0f5957ae298853306d956be1c595af2af94f8e3be876327c61ed2af4c4e9035e11fcaf3c42b0055579627f933aabc713fc20a55e18c1e1d9aaecc2890c9e1924376552d8092013425c5479ab1e51e420bd58f0422083c0d78416915b02ac08d451d892e57621f8d52d2829017628e841b083a22a4456805d07e1575e223844b083a575c1e555df89f2160aaeec79f088d576e8ff813120e94d3e3ca934eabab186c4378830aba3086cae5c391076557262a0845aab670e440f3836aab5b079c107559dab6652aa9a2d257268a4d7aacbc3fb021e11faacac745278d563e0f181ab041953262a594c8ab0f1d1419b54b183c652c2ab7c391041d559634487ac817f032405f551d8c36020c46ac7eb11a9545e0f18546aa230104076550b890e532e20d8472a98b1c1c9fc548b8cfe1eb2a3fd565103d51363c7836aa8731a743dd5433835e531281cc17b09ea076481c5431833a06645fa541b8e7e1cec62154118a0a1052844c711211150262b093eca7a71cfca3d476589e61d9425753a38aae0674a26538583b2519a9b5c67f0f514ace2828592a51b1ceca05528780f6103a844d409095540e60cf926b29553e9e39f8b5a9d2b1e4c3e44daba56e1fc26d4c4db0b19369e33f82ce9b4b369415082950556413a6d2cda520720a6c8b14da5851e0a9481b4bd789ee2f5a6d1c67f059136860cc926b28cd365e02892de9b2b145c2c14d938f7636469b7858097af13cc27d8bd69b1f17fc2fe84ec9b1b152c2574bdb97b613e474a4d89911a111a6c3c553088e228c25749f78bb227da415c295054247221c0c24910560e026c2c7450eff1dfc2c04d7b8e761cfc58c4d77833a06f26bacf910f3e3e626b7c38b1b69359e3be948b0f6d32d639d873f1c6132ce3b18cb1a68a1602657c73b0e7e2ee2656c73b0e7e38d2654c4fb11624eb43b384cf037932961b5865106cd328e0088288972b1e3c3d6836f171f0af40e04b8d815e56725c5c5190a2e49a25c4c2850b7d2d6e27987110aaa549257dc19d27f12be639f940a95ef403c7d3813121112bd624c85848cb319646b14af381363e92567d5c1081927d63e187c50e9e52149bc89f38e621ea232cc6591709256ea2c85630cfa542c9b34957871e24c618593f28cb3356c32c821f044e306449894590ac6087c4ad8ca4926324c46ad493387163562498c93106ae35a2498c17b12ad196632c8b848eff246445c46598efe2e3460c8d5b126219641a5893293e302040dc49ef8ad219f422d49338ae205ec2ab849b1ab624cc4fa89f31aea06743a2952926b2201c4048707166222a440a888d2afa0fac65687a90436195c33e867715ea362c06681f303ae1494223848b0f1e4e941c8836b1b2a14bc18988ff08f924ce4998d5a91af125406688d6926705ecae68d9724a622f49d695970371196632c8d66926330643bf8b8d0cb2356c5678af3069605ec2ab893113ea27cc6ba8da11b4a067439f95290f124d64403870727ce1ea433b948527a21f041c19379066e0c0c9ce493193e2086c0bd8557075a24c4499819d1ab124ce0bd8557282a4d649d68707117a1ea42c0849513dd24c61d689311266365c57e935927a21c1ca4287a893e305ec2ab822b0246365cae78cb5194615e43c4952926b24eb438388bd2836160465384870f563294654852f274127be33e8d9313de27c4a4293d095e7356c3bf8af706a22bca57bd5ad1b492bce6ad8c190cb22e343bf8acf02f6155c1d6949f1afa51fc0ce8707282a1ea440493ad0cfa205494588bd1b2612b42c0849508762bf40f9821b03b232d2567c17b0aae367c6d393f50f1235dc0ce952926b220249d68707102a)))) (q (q (ReplayFast.packedGroup 6 0xbac190c123025604dcb30409f8d961b147bc4005ac963a8c771884905a22bac14582c9000a209c4178837107e221404f832087cb1904140432185160c8401f85d510920c841e4842f07ca09f6320827c87cb3d2436582eb092a2b9a190c5970c823d1a04fc005009a115c2f083e5013e3ae41904005848e001412443218bc2013422b83e506421904413883f0969027e75c83210c8200cc04f930f048d0c8675383209d73172436485ef2baa092204fc033048e20bc3f5809f1d4f3d24365813705d5027e0268281013e001c0418d97824603b22cbc5770af63d1c13f82811dde027c00396672c863cea25ac04d08ae0f9413e83219d5a10247a540058ba617242ea85990b2e17040168003000a00cc01d84b50502210c42a8d971dfe3dbc19083051eb9365e22b83e51b2e4a447c18a911d71365e75384091e01212611a828b109a212495b883f0496091c1248003006600ec2e085970b92174c2e78f05057a0a0425acf471dfa3d3422b84b51b2d3c167828f809d473d6c75182b51dc53b0e02f96669d473d6c7618f672c963a8c413883f0aee15e42bd8edf05e20bcc1d7811d277e0a2c7a8827f1df13b7e2bc857b2cb60e8a76ac1430239002e182800b0fbd3b0e29c853707060dac1858d070af259641c58d1a9d4708d4145824b048e0924019803b0b92174c2e796711e0a0b0c76a8ea31d8659d476f4f059d6a3c147c68f6b2ceb12d4afa56738aee15e437086b8ace33e041618ed6acdf0bd4b36c11d1df159ae1a6822cacd31f4c12c56678bee0962b32c5770af21b7c35c4df78aee15e42bd8ccb1bee040458856638d7e58cab2ac6750b7d592e5758f349a8b017c2f982589a7b15dc2bc864f2ca92baeb2582b91dc52ba60ec855103e52b9e2bb85751a8a122c69e4ae58aee15d45738ae915ca12343408aeaacc30474778565f84560d54117565b8a7214dcb2d55b789e256dab2ec38306d9596e185836eacb315ec64656578aee15ec64681011a1d595630386bcaca70e9c7b34ae58aee15d45748ae7090e2b92b28c5770af2593e35f86b8ac9b181c96c564b8a7214dcb24c31706dd591e01b8246ac8b15dc2bd80b32c8701c409043358a121632199c335099e0ccab20c03907924afc06a563f80664932b1dc649056e4c4ab1bc5cf2c6e4ae695c8668ac6f00dc92652cf80be17cc17592cf04b1581e2848223276939ee02081432c0d39d673d8e749ce3124c7384e73891239ca738c48d1ce139ee2438e7aac67190c34541c380d2070cb1b562d8a02159c393938eac4b1aac1fc847cabeb10242ed804707cd562e245958aa7eb024446781d50c4a13a496f840ea303175c2ef87788f63170c3d84a9780e2570a237c48d0d3a24843da84c309961604a9b846e924324844918897271a11bc26085808117140c045818d03a92a4602385db08120f92540c6490bc60aec3474955a296449c367914487e30ae402580f285271e2414987ad0f520cc618d93f285270d5419885690ace3f4414980170b6e00942d487890f8a0e948c083f10d1e03cc32c86e1051209546d243f18662159c7e882930ad2158c2a493d10e72527c9fa867f07e22884b118955150e25bcae989a092ab0a8c4ee897d2ba625521f8ca4b12e22a245408a97134a0fc4548518186623f4414985690b6e16a43c487c507661b843479171856e57aa198c3550f124f3c3c487ab22e21c1c7e8829327ea0cc452351719fa20a4c2db87890cfe0c6cafa4331a93e3f4414993d10f1245c43d585b70b520cc43a986bf0d1e0c948e583bd06360d9c15b96332302484c8f4827313b545c67e882930b6e0094344828922e1291e5438a4712de4e8c4d0481989f6155c0bd84af114e1f8c40c952903e6032c49e554791d222fa8b8c7890f560c6c1b34fdf8ace15a496f4fd18482090c1b34fcd8bc217943d4476598be185c60646838d0609cc13682771f991a0e7e8827504d23f7a149c78905261a0c2d287c527a21d3c3a9962d2c6a1d941d984e709d61cc43d587a90a5e14cc2b1925b290a1adc1aa91712c4a551c99a9165ac7658fa7e8d1651fa158fe8be82ab20c158f68bd82ab20bd58ee15082a5208d589611596250426044c144530da61a03b2149d3d10f121f14b1696350eca0cc49f086430c9e1ea4164917106360a4a3b2c7530e9e0c943d4864324b61d928e2d1c5051e0a848b451c5a2ea0a548e256358f124f3ab16d3d10ea61d3cb16963524b627cab1ccb0b019a3792341c5690d061eb2b1ad62d0f121f149e887530b4a58d435b84e70e621eac29795eb262611fab1bc043013158d63c487c50dc227cab19c4e709b21032b18d63122da0aac829563185360a54823562fa06a0aac87b562da7a21e243e293e10c86193caf587acac5758ac14d82ab22d558ae8288295208558a62f187a887e3124c0ce83f0ac4b03c417e8da4ac37051c23f55478766551c6d25215802200840c951eb801e006c0c951b18dbe4c928b8c3a507660d5432c433186061e2419890d1a7e61eb2198c7890f8a0c0c19886432be9418e307801f002e0ef4049841313b507260e4809293b3007400f93e08ecb178cb0d82548703178c12a4331a7a21d4c3a787390f121f14a4f93f50f360e9414596250f5a1eac32186850d1219fc38387332c364b7c19293252c5a090415b82bd24b60d5419391b10eca) (q (ReplayFast.packedGroup 6 0xe1460d4c1d83e212a460e4ea59e1e09941398f11063a3c62751cf3504ca09cc7a1831d1f0d37c601b80a11a7b2bac127484f9eb63c8479a81cf04e23af23e6c5cd0f990c76300800b80d6098a002c00b000a15e42bd8317063a3a8c1d1431d8a7214dc1b5400b869634f2002c00b000a3afc18e44b5833251c218ec00500163d0c18e825d04b6180403584b51e5a09dc75444b584e609c4752431d86823ae2005c84f1eb60c7400285770a6e15e42bd852b00161ae437086e305ea1eb425a83a31dbe0d041598eb2896b3ae46fb8df11ec63ce413784b480173e5400585390a6e14ac75587ad056e0db2757ce151c1a3ab634e8df49d573e54005831d1ece20c675c8df080170a2c2bc857b07463b7c1ae832d06820acc15b82b51e863cd47c88eb71ebe3b8c11b85f7006e18e42e78327049e3e6441388310dea2144005484f8aee15e44278f5b05e60ec49df4df78c0e09726f8c5790af638546648cbf871636f2427c34b06ae3d6c2bb857b05e20bcc1d8811d1dca15dc2ba857b1be237dc34e8cbf1bde36cc5c58df2863b0c74756484b8d3a309a18ec31d000a0d2c425884e95cb0c5c1b5431d8a7214dc572831d1d5e0db2424c07104b50c767568ae5000a59140598849063a3aaa756cead1eb53abe75680051dbe0a0cb228849063a3aac79b8eaf04ce3ca2755ceab04ca09ac7544eab9d5609c47914ae59d5a2b9476a8edf0af615e41d18ead15ca3bac00283411dd20c741328ee69dab3bac77683a70af215ec6e88eb91da93ab65728ead0af615dcb374ead95ca3ab41808ef9029a3c82756c5770af60bc4b364df18aee15ec5858cc5020237c2572cead15ca3d9a6d5ccb91b8a040458046698c7219a2572cae51d5a15e42bd8eb91b563b546658dbf070a374276acecb19720e1c65b4ecb87120e2c6d64dab8aee0bc46fb8dab071636cc0808afe9b5715dc2bc82f30d720bc46fb857b197e36ac6624ae59d5a2b947568005063a3ae44278f5a9d7314e429b937a9d5b00142bc857b1d5a0e8c76f8341063a3ae47a18f5b1d7f099479a4eb99d5a3b7c2bd857907460c74185832d05160adc6ba8f35064e3ade7af8f911e1622cc75ad32710ad3ace7a18f3504d23e1a758c06b04bd3ab6425800507560d2c1d68f131e1e099413982711e223a9612e825b0c0201ac759484f9e6a09941388f431d7a2136035825a909714e429b9649063b0aec18e482980d61656300825e863b0c946ba42e78a6e14aca4540058b2a212c42683a505160014433884f05ce3d6a002c595074a0a2c1bd8595109620a41d2828b000a0c741948f9906fa212c41485390a6e1e7c7c882bb06dd001600281f11e1521362bb857b0246595cb36484b9d4a16542bb857b05e20ebc08e8adf2cae3b92414cea50b2a0e94002828b0aee15ec414811d0246212c173884d256e591c1d68f0e90970eb47894829800a16541458829074a3d6c14592ed109a4adcb238f3490530e947738eeb2c8e20a442582e7026a3bc2752c5370a720dac185859506ae3a92753d2670f793a962bc85750af632346898d1b1a0e2e2c68b4ea3875a3c822cbc1230455165668485950642001405e8597058e0d747b3857b191a0e1498f45978b2e3b7c572c5390a6e0db22cbc321000a0a2c2bb8579056e3c842cb82f50d722b926d5c69d1f29165629c85371a7a16541b54d3d8aea3c842bd966a95d736ac0694ae59efe3cd47c88f95087a1b0c31c96368b2f15d42bd822e8b2b15e42bd83a2864314e429b85790aea15ec18b836b07460d341168f2085d7016cb3342e980d60926303825e813f1bd4183400585163a8c002809f2c9600cc12388291096092417596511f2909262bb857b0641027e0028ea305a2592c575809f05920b1c14582491d6e165c1748ef51ef604bc57242e98aee15ec76a42498aee15ecb3282491e963acc1748ed51de50ba6b3285770af216549548f3e849315dc2bc85c9049220a442582e91d5a34f4752859525523aaa69ec5770af2593c2bb857b05d620de091811c85d315dc2bd8d3d1daa17241248829109620dc75382e8906f17241248829109620dc1758ea78da63d2477885951e7934f62bb8579255120de0918efc813f0014b25828b013e0af476d96651dae17241248827106e3a9c69e8eca9d4f15dc2bd85f304b2015c02f8ebf0166048204fc0051d460b44b258aeb05160b3c78088291096027a424c5770af617b60338120813f0a2c04f812305d6594475b8597829e3c7204fc28b013e0ba4b288f890da23dea12bc5770af21ae204fc3a70af615dc08e83a5051615e47808827096a20dc1d18285065a027c69e86b90d7a1afc2f682eb04ae3ad204fc5750af6165c78e40059d46592c14585770af63b8c4248005057a3ae408e809e8b2f0d3411844b58aea15ec78a8eef1d61027e145964b1d463b8c4248005057a12d42ba857b1d4e3ae404f859705d20e947808827106e3b0c77f4f01846a092c123824925fa00ec2e485cf1e093bf61d285750af63bf40978eff9dde3b9277ec5750af63c5c777c1cf04613ae6091809f05d53ad6b2b8ee89d4f3a9475a86c52cae0baa2cbc28b2c963a8c7718849000a0af404f82e905d63a8c77180052cae0e9c2bc857b074a165c7748eed15cf0d041d145978aee15ec08e81452c8a3c4225ac2bd10920a2c2bb857b013e) (ReplayFast.packedGroup 6 0x12fab22c5a70b6a1a2a490c9210f7558462439610ac874a2c9f85637815e03baaa6c10b2a9957be141836cabcf177c39b4769866e0cec18285f90ed14f7640f93dcabab4724150916cab274eb47f8558d8f121eb2abac57707e63d52aafc39324e552063a885bd290153a61fa860ca9c719bc2df54db8bb61bc2a67c1012ae9531e26c9518a97b0fcc75f443392224a2c2ac84f30e2212ac2198552a9030fcca408ebf12113a56b198e950d1510ce21987a0a9371534aef5471a86a4ebcaef546d801e004408b54198a0a4d729fdc3891232131495353e3a7f61d9a919cb3126da4f8a911d23321b212a491153f58a2e557a48cc73b07120ea49a188710a4e24629f5c5251b114f8e1c493d5a9ca149ca3353bf89f61d9a25ac4fb09694e868bb8295238d4cae39f873b1c4d427e84a8295213d4c9e1df84a109d94c7e06e80e300554c3e2818187293526e627989b8a5fb0c440b7505fa0be12a480e416f834605ba97bc1a700f11e9e2f387a69fcf3fe490d8275230d3d2e26b8fe69e4b02447a58f24a5db105420792cf8bb64b7a2a9c49b0aa61fb24ccc999133600aa954c989130e00aa948d4cb0fc21b6a3b4c7d70b411d863b084c30ed1499e39d869d0f764f5ca6549b9a7d61da24dbc9b7137200aa4e4c9c9139a00aa915c1a701120752108c211041e136c299858ca3cf135c2c651b78ae24db4454851f29c946c62c684d709b611fc2a1820aa35309b496751758aa2518a8afc73f0545456e39d93e29fe313eca1b4fe389f653a27ecc4fb2b193e6627d932a9ddb19247764e759ce239d2739c48d1ce5072602181c897b72f5c5ed4f9189e2533a7c6c39d2b253e2627d9446893b13eca6d4169893a05a27a6c5791e993e0e3be93649f0317ec8d843f1815e0fc27bdc39b28313de62bc93a0849708d4125489f8ae2227a7b9c4f10a96531a7aec1a51eb93a8e27e8ea29edf14248f344b789fe12da7b5c78f279d3d9e189939c9ecb15749ea4f638d3a57bc3dc4f618efa0e249ba4f5f890612041fd95e69ebb085c9dd4f5b8ea61d3c3c893790f893d5624f92f6816b151c05a94e29203106c4804f5183ce15ec3c785690a8d3d3625083bf0a1e1d242764f4b8b6216a478286309e93247448887a09e8f0ef41e0946c9e8b13f42af938e9e6f0f042db83bf0b623cda7a1c3bd077e16c42d485050c5a103279fc0d112853bc67788fd904de09d48af4f3d8a0e4ed279dc503031e12e279cd22b23ee1b149164f378d6a11f2798c6b509093cb62a287ac9e57289c794c69d14713bc680191b704ce465245bc6831de222dc8ad82711fc53c961de83bf0a1a104a791d5fd2a813c763db8f19899e07e278bc017004a27bc0794f15848a0ab4b154f1386be151a788c78f0f593c3e3c7854694df29b42438a6e93df0ef41e089ee9e171534243841b2bee56da782c3bd077e0244286840e9e030ef41e085690cfa118a77fc50d27e93bf61e083bf2b693bc63418ff122ea099c8d44817877a0efc40b4eef8a1e12841df874d035213b2776c2b70d1d3b460da84ec9d7f042c215847e9d7358cc34586450f8122962aa88a5095d3a9624b94bc9d47157c25c4ca7819603346534d758bf6192c2df4d618a124d1a69ec5170a4e4eda1c0cd3d07023bc269ec3811a7a3cd475e82711eb534f6190834b07023a8c7ad43e9809a17841f443218702001429a8d5b064234f46b08f29052a0ab47a28b8f1ea935861c080050a6a356c1908d3d1ac20a3c1538f25171e3cc26b0c0050a6a0a846ad43818a7214dc1c0965d1d7124ce0078011024120c65198a370b7d0e060028ea5106258ec3248289002202bc1c089331e563bb476882ab2ce63d942bb8d6108d63d82499c8311d4a24cc0028649051200441c080af1d7e3b8a418cf911d4a3ae4499852b0a6e1eb415688311aea0c9479a4eb99d4a3d9a499c0050af215ec6508d6d1d7224ca752c5790aea15ec79083af2cd60e8a5cac24304820dba5c7c0af171d2e3638285be916b19542df484f846e22d229ac84f0a6a0e9400282f902a63c82427c84f1dde3d6c427834f06b22e545c685351e6a09c475e804100d6024c0a78ea4909f2e545c68ef1074a3bcc185884f06b53bd62d682889de714e429b85790af62b9c1b54b8d8a6a001429c853700960c5c12a8b8d06dd3bc60028d051eb60a8479a4eef800a341429594251de52e567788eef172a3bce1ba8d18972b14d429c85370a561eac18d836f015e2e52777c0051ddd3bc60028d051ddf3d0c7ad826504d609b479a8ebd1d663e1a775c01501e53ba602583809dcf169412a4ee589e2518a76fc5dd1db7012c12a4ed7829a0472767c60104b93b2637a83049d6f0e8c1b54d3d9a7a3b3c1508ec89a7b0aac1528f28983b00dc69e4bf180320a2229acf21074a30747ad8bf11d6e3af477180050a6a14ac26a8f7f1dae3cd4191832525763c2c7cc93951ee611740f884a90876319a76bc2ab1a0a09d41338f871e863b56300834104b92fc61d285750af608b47b38ee3000a14e429b857b069a072c785836b03e20c5c5f88ebf85563cd275bc5750af6073c0aa8230983b594c77180050a5613541528d051d6e3cd4191832525763c2c9ca8f99183a3dca75bc26504e209cc7a18ebd1f0e0d0418e4eb38bba3aae02282549d530c2c1d14c1b81061fac4174bf197e2))) (q (ReplayFast.packedGroup 6 0x50ec1c188f902f205cc27f812309ee5b8c45e88b10eb60d6c196830b225e09ec42c87eb01065c8c38383250ec209d487b5723861605c4b90d3f327295c7e9929148ae3b07640cc81f701ee06fc03d971b82be0bd4b8cc3791ab55c5e0be8c20ae2b05f46e057138b5a1a32a14d71312092d6e286854f09ee2d6c8448171078650a2b89d38d2dcd5c460cc926d03ed4c6e039931aae1f1c8c18753b78a9e4edaa38c54f28e15c3627992fd8e2251ca919c199033e2eda0c0cd9529c905f60be81810f660e940fa83892da135360f492fc82fb0d34b86818102fa2eac0cc84fb254626b49198707100e50d40b88c15282a4c546a6570d830205f41a6970d1aa25bac5c0570d935a2eaaaa5d54b08b95a8eb518b0eae1705f45d54181830205f49598ddaadef0e140cf93428e7b1cf440f5615915e23c20c0c17d1c0e58540c056d1874644ca0c0c181118e22e4598925d02fa36f2773c04b015e0ae4773828891e71c64479861aad235b84a1d561582fa4d6ea168e14a58b37d40808b0e830330c40bec3a503ea06040be87b3071244cc1bb83a3069a5ac4491938d2dce0c2c897823b2d222d3a0bec3772dee05f41bb92c490df13dcb7188c510f622f445888b927ce2cc443752c589ee5b8c462887b117a22c445c93e71662307c437c73f070a067c43096e924aa0cec3b383a903fa1c240ef805f0be609b442bc305258a09620bec34d06ee06046158b4502fa13dcb7188bd11722cc49f38c1f09ee06649d681bf286a15cc39f8385256a4d6a39ec1992da105f60be961506ee13ec0cc832d0d7e0c2cb7b96e3117a22c49d69435037e00c4897816310ae216442d87db10de060c3888f9122a21d843b185c7064a1cf487b82750c355bde0c08c2aa673201c99c5615a85a0ddc5ab535babf24d6a0bec75b074a0d6cb7b875b03020cb4185942d225e0ddcb0a84a70e2245445ab82ef02fa215c1928851290e43dc413914906ea5c162e4824eac2b50b46448b5718fa13ec6418c172dc6185c45e8c652c2a32a2b7bc3772dee50b46449705229a197c6365705a85a3224b32875b264a5a0c60b4c0f98f20b84607497b8a12164a0c0c97b036e5c141bb8181069a307a0c0c7110aaa13cc24d85730e7e0e140cf947321122d6c47d83b7007a2cc49f388a924aa07f4afc8180ae130f0c4dc57058d2a0ddc61456fd85060dba4bdd6fd2d62248c41183892e0a5a444d6946703b225eab82d6fd2e0e1a54b825707ad62247c458873b155313cc554570586ee2d32a3ec0bd28f95c0e2ea824eadfb5bf434a8bad186606647b28e00ae03197c388914d2c8a4542b7fc37718495bf6a1696f6adf7122461356f9870a307ab7bc3a52deb1d6c1ad56f380e2045ab78d52d01d95a7e220969f0f415bbe1eb8fd52a5a57fc02a47ed8fda1ab4297853108fa139c3e056ed86163e341b3824125e15bae27b83890e7606649198d3d2dcb22e4b729268adcf13dcb7151e78ac2479c9f248618e7e067c19b8861271a208cb7356e9a8e623ec4828b31271a5b9e92a96e58a32160ab71c54f0b0532ce27b8cb2adc30e146de47e18db61f8423a56df8ac20cd28d4c73f070a067c19d8767075246a40fe56dda2563f2c13890f6adb70b9457f52a1a5422aaab6ccc0905be2aeab6bd42d1b795b561e18410ada7197c63f547fa4ba1cfca3f56d18e7e0e14b4b56cf85be0ea2b66c73b054552d624394b4ad9741847fa8125214d5b263ab9498ac6f0ae4b1b56c785be344ab62c6e10f815b0e3aa839d0f8d5b062f083e0ad5b03dcb5656bf85ea5a12b5ec3f325d95aee39887210b7d5ae6383865724dd5ade1f98505159e10342f296a50f5d1f4e3e987f0ad6b185c3b052a5a54a1d8a329c389175910b6329842cad67122c44c56b18712530ab57c6970f8d3d263888f48ad5b0b440ab531589fa4c52b55c50507e6103a980c3bf26015aa616c8d6cad4f0f0c751568d8f1a5a32567c3f30a0a2b3ca0c56a58bc2175c20656a385ca3832b50d6972cf321d41d452a389f61cec1c496788fdb1ab4951858a898f131c3f6569f87861c1c7a2569d8cfe49ba0c0c06103be07843ea880303015a6e2eb862aad2f22c49d6885f1f12495caf89339066e0cec37a81632d2d38d61c483851c695a6670182e11a255a5e18292c5109d214e1c48e08906b20d442983049d530dbc754836cad2b1d4c3e45693870a36dab48c19909f615cc39d83890efa1edc9ea891f124623ec40388230ec64ce40de871126b54f56598936d27a95a3e3c4948aad1b1eb43d5871f24b55a2e2d485b10c5959962d196648eb316c42dd8759264d3cc62d883bf0b6e0f0479856898b5616cc316552589e65492055c0ab2d0f019c08b568581220582b41c61722915a069b687baaa77014ca9d567f9f9a0f828e5d34b239559f62d285ad0c5959eead0838b066d59e63b188fb16624db4a809466896b020425a56778eae1d4492d567584b6097403a9332ace70fdc7aa56718542466a225c23d04820b1a222c4450a2a112ab37c0810c2e3e62b36c5e10c8e1a2ab35c6490d1559962d6868aacc31e7c91f565d83324fe2b2dc10108e1596603380929e931df47a456578b4a16d439b565389e613ec5ec45e78bce0afc76d56518bca013496f5645ac8a579a7a4cf492985593e161869089ab13542a3564b85864532b23c5df0bc2) (q (ReplayFast.packedGroup 6 0x1fac0cc81c52c855b1621a8552ad5b0664ae68dc6ac87590c6e0568583320764a33943b103e39749d69414ac8723e4ab5c17125c555a69ca84bf09fe4b227adcf5b0f8554c639c9530aaaf178496f54f1838a3082a2ad119053a4532a15d0f704ca44229fdc70728e54d9e92e8b98978315a45e0526389ae11fa0c0c8fb0302241246ec86711b948aeab488789dff1cec77f87670a2e55aa77fc73b28a935360bd8da096970c3c93187ae838b07143f58b4b0ac60cd2574c2e12ded07165a581c515d23532719cfcb21ee099c8844d4d83ea0d3471a96d0986f06146a64ae995d207145a58c3703b21fac3c793c3069a233cb4996992dee4d0c7198d23098a206a574cc2b038b30dc5a581c515d2231c45c8b31069a3bfc46388b916620764048885d03f60b4407b815e9dff49741c48dbe98fb13dca154ae9869a1fac9e18123183e13dc0cf8385171623bca788c7d182e0ea445c88bd0a96457c1698b3127ce22c48d441c5969630dc77f87eb278650b43c788cf118e22e4598925d117e23a445e88b103b215e428680910fd607140c5955703aa06540fc83830f8e341c6dc86972c8657842b484931b6107163ad8f250fd6231c45c8b3124ba22ec40a855103b21434048878f245605c40c281c506322ba405e936710ba5ab40fd536787060dac68389fd1b7214fc0f582a326021ce4276522ba4ba0764286878f1a9a48ac0ea819503f20e0c4fe92f100560dcc1b6828310153bfe3f58b4b186e50b4b8d8efe9e97067c1c281fc9dff1e3c46784f72df23bfc1d4887911de4e340cf97149dff30241708c2c919f14340488eff0316555c7a588cf0f82103c371804d2d093bfe9b3850d01223bfc976832709ce4fecb6287a8ae372d2c9e187eaae2f14340c696ee986f30dc6ea542b90e221e40c0d36d271a060261bd71b28565c5c61b8b8b18c95c6ea168c232e2f231c45c8b3124ba36bab8ad253187550ae1a68b4aa6ef4ddc92e53fba6d650aa5e1c2e10c2e4fea5a5c7eb1696158c31a8bc317395c262b193ec97871fac27d8b4b0ac618d43ad8bc32e12308c0ec8da102e205ecb808dd2ae130e246ee57018e664c52a4dd34709b24f42a00c70726292d2e5a58ba51696500470489ad1a25388613582ea9697526c27b8e210fd62d2c45c88bd118a4db4458887b2802194c3f583a92e022dc41708ba6ae03194c1d482d12e0219fc5d6873b0f761d9c34b94f4ae032d14b5cc3731709590e30b82e10ec25ae436b4b4b89ee231c9298583169a153439993931695578630b82e10db5526e71096eb033213dc3f59401293630ccae68e00a9e3231c9298c7ca937066439992e3272605c4a1a88f9275a31b445e949aa8031d6c5e153f19f9a4b7a39ec73d24a939f639994009c4338846ea8b9d24a622f49d68199282a308a710c75b168e2f2c73e96eb1d022f0ea16835a978319f49374b5b86b60c2c1954b479ed61faeb8e817d0ae62d6c71087eb2c0e2f045e18e1f033e1cfcb038e4309e61c442aa80910a1a2d1a5e1c34d0fd52f065ad97171c4213cc2aa817d27e12d1ea78860f0ebe2f0c47e81712c851fae5ad940902fa1fac5a38e2109e615545ad8bc127e35b8c45d928b2e464fc472ac1f1206938865ad817d2e2a581c7108e5d189613dc0ec96e3117222f459888b12e465c0472f8e412c0e397427b80910a1a45040ac848d01ee39540fb935d099e5782b80c17d16b65c547108c4b2e463904b5f9718aa7b22c4a394e2182fa2d6c6e08d2d831e579268ec68105ea0b3a61ad59725e12f0e7a59709081d2d6e5ad897b2e292d6e5ad9728977b0fac2074b5b9a3a1fac0be854f16b62ef45e18e4f069a34b48af8e1897871fac68e8b5b177a1d6c27b817d2dc622f4458834d17864544b22914d0cbe51cc7104bc382fa1c446e34bbd8eb605f45de8bc32e022efa5adcd1d02fa5c54b8f84f716b65b8c61a88bb251622e459881d90a9e13dc048850d2e3654f407b817103ee4fc40cf8e1c986b13dcb7188bd1162371c38894731c2d2d6e6258c45186a024439f8b5aae3f0d34b8a530fa61e00aa995c73f28a134c63e08f6726f13476b96875b2e6a05f468e8e4d0cbe34c48a686172cca5c7a725c5e10bbe4e3a68ec7eb2e4a5cd4b9697330aba05f468e932b0546392c6964d1d82fa34748af8d089a3b386468e865f0c2e0a8c8a691490e72175c75c572dae6a5cb2b8ac7eb2e295cd60be8dc90fd65c94b9981d902fa13dcb7188b916625cd40cf81f701ee3704b8d809117355cd627b96e30fd605f45d78503031e385ca9ec8b916620764048971b03aa03dca9e573382fa0d345cd57258fd605f4b928b4709ee5b8c45e88b109ee0d340c78c35288e183c4678c44ae6301240c947eb82fa1fac6e7489b913620940fb572f8ab607644038809166220540fb81f301ee02f4068815d05ea356a3f5d71703323d943f556ed873a5bb23f5c17d1b8e1a543f5572d82fa372ab95c5e10d195ca60be8dc8ae4f579419393928fd705f43f58dc8ae4b05f462647ebae3a05f4b8b87eb2e46066481a81f111f15c8e07397188fd706dc3f5571d82fa373a725d7231a651fae27b817d2e2e1facb8a96e3117a4eb445c8b3103325734725971d1cbe5c8e24991408fd705f43f58b9aae2b05f45cd47ebae2e5c5427b96e3117a4eb40cc81bf03b222e459881f700b2) (ReplayFast.packedGroup 6 0x103abc2c3990525078e0f1820aae6b089419a553591262cc40ec9534ae2f069c10a810d04155376048850d0aca0f3caf29717081e061c98080df29b959ee3a2967a879b5cd41e6578384ce09c48d652678912499abc0c2cf2eff59949924c678a9615342a88c66aefb327464c865f192532c627b8cb0aef759d497b577989ee5332afbc41b090e197cafb8584aeef087431a5775aa065dceb10813caee30e7c0f3951924e613aca758212aedf5dbc90286c723fd5dbe36586c9245d5db602c802f024a020abb5c1cf0125570ea029314a383004408d50f5a1ea4702ad3c0b52b4d2a5eae18a97035e084aa06c50328195bbe27f96eeaed30d2c6ad576783e2060aa63cd651ab235a4a638ca0aecb13dc184576391264db423957618e224a8aa00c17128015d7e23e848107f6045ababd2b10032097ab36c03503e2034a87ac2a1055a0aac82d50eba1ea42d425490eaa7071e249c155738e8a0ceaa81c54d092a1612a1fd43f28394f5e10c81a5297d1f261d287ea88eb1d543e4447388ea11cc2659502a36304448d8821d0a5e14cc23f889b89d2082a28ac8bd0e7606741c3969688ef123cb3688b92eae14520fdc1fd03f6133426785250a4e11dc9eb87bc83ef106c24581010ab603340ec81f711362074410888d0ff255cabaec7950f815d6e3249312a98f30645c58d6d03b213dca638d6b05261e241c1975b279e2e146a68d62a98f2e2c6b68393298e3064b7388bb25160d545c293ef1ac622f49d6819f11623e245c58d6d072622e49f384f70e7e4cec9f98303281e3412badcf5d19420e3c1c98d59171635b2bacc5510b0540c6078903089930e2426457238c4e18843c844c9a6da2cc4264566d91262cc4b9145158b0a0c2428a9758a967153c2c244c1a96622e426051b1843a46c228dc44d2cd9017628d805c87ff504c1ff5063877e418a075c49f01d53d862a78f60abd306acaf4572bae561172baac6210ef15d261c4869d1b29596e3039330aa2b067cba444c18202123cbaa83090a32145426081fb2a2a596ab79c0b32de55d66262889aaeaf14642c2489b8202226c23955338202123cbaa8585070622e43e48b3111261a5ca995753a9fa5d4a9aac38926a913260fd81fd0a4e1322baac48f0b0a52cc45c4f198cf21bc26cacb3126da1ee43dd85271e3123be1c4887110f223bc9b6938d1b2a1322ba9c8b90b0955963c79564aea30f041de8462a027404c09890a2ae9f3a8469e8e38ac2b585438b4f638f76132c7b1574d87f211fa467c8cf1c895d2e24c94949a7b13e40cc838b0e8a518c69e851924d15d263a29268ae8f14049cb57458c521042a38c4f928e121862788860ae8717349e457418bca116ab9fc01f004a0efc08b847ea967224c598810103fa07ec26694b2ae7b06640fe573b89f25b8ab9cd5570821060627b8180adcb34f40cc84f70e764f54b7256818c4a5a02b1bc04b2c6d5ba626d83488a2703dca85405f80be144ab40c61f0b7d59a63bd87a0a623109c05d4b4b96961c8498855bf960e12646fd53118b7e1cc45a551a9894256fa6c6c6ad2e5d23ce340846090df126418448618e0e363242bd681117117c634487ae80bf13dc0cf838511de0ea4437873f05c20b6c02f858306121464369931124a9017e39f819f117222f459893e7116207f419d876706fe017c2f9966910c9144e27b96e9070a218437a819f11de0ea4437873f0ae6215c2c192530a32144c92a881f1162217c2688767067617142f8826d11e5215e1c283a90e7e067c45c88bd16624f9c458925503fa46a419d876703be017c16985f310ad5cde0cc95f0ae6b200c44157338f6a1a5c377572f884612029fec57727f90f6e1ed84b8ab27564c45e572d813618cc45b5729abca4e4ca62c17129895c7e3cf9234aa675c7ca995725884a0a22a99c48f2a655c8e0809722abaf197c22283b72bad539e34b94e6ae4754ccb8fc4cd08e921ae465886aae3b108cab0571b8aee58949e05715891e15342c088b91662224ca9a56f5884658942bb83f329f24f0433c83d10d754f062df9293278154d620d81012a695b4621195b4ad0b054c3784e379a4e185c71b4ffd9ffa462c13391b29c7f1c1c93748cf891a38fa3f5c1c50fd65a14467566787f213b2b21cd8f0c594af6b3385f7257953c69ce9378919f07144678dc8968f183c36a48cf838a53c446784f7168e45d46e8556b869a36b2467d4f1038a590c6e488cf0aa255ac5a3915f038a34225a3c599069a2d1aab5c1c51b95501e30b94468347068c0c281d4968f07146d648cf8fd616649e18789119d1666ab58b47281216625a3c1c51b922d1c3f585990ad253c40e2878f2da2501c9af88bb2516154427d9345095e3872b68c7eb0f1e53c4a1d83830b3215a4185942306ce07ac3d686890ce20a22257c17b095d5a162b186351b8151be27d861728de50522ccd6850b315ab699d93dcad0b1fac2b186352c8707146e0556b838a2e6a2ccc1c50b322e6a72ec1f1088921560bd8dc68b3353c40e287eb0f361e3c72e86bf2dea0cb47b5830b2d0a44bc1c193f306ce1eac3d687311502192487b868f05160af41be903510ca00dc95b8855049e16641834e5d838a53c427d956b2c86398c7268e5d02f65b42b21d4f1038a5ab2ab5c7eb038a53c427d96431cc63934721956b2da30664b979434ac87))))) (q (q (q (ReplayFast.packedGroup 6 0x1eca7f8d5cb08f011404c582983ce1e3c1c8820f06d60db4c1495d091df123434e88eeab7b56f449157f5afea136c9dd5845832a53baa0bc2e5070e3d8ca0b56a1833a1cfc1c396a0b087105420883d32601246e48d8fd501250c3e390830eae6f1ae49065615895e12b42e89614ad5b05c4b9b558b8a86116aa90c18f0979543e0cc96aca73f067cad0957283f712440fd4f63a6da224c34e84911ec51f3e3e780d2898f122cac5447182020b940fb84cd08e107ee1c481fa88e71df439d84890836543c34e9521098e24720fdc69d08e604040fd404980924e7c0c9584187123532455c7130e1622aac1fc17b113d60f610e94d48a431484268500f819a403ac1dc57d194157062f295c0aa2f139c3a394fa894b1294a8b58398e9a13b21b4c36906e119562988654a70f4e1ca0a58378d4a195278cc6251e3156a600f8029036a4c9a69bc7491a6e56a43e158358af237dcb3a853d2a81438e8718273220160ce13890e2b0630bdc1d9582f868237da6a6c1d909ea3532c16c4f930570674a1b54dfac5a1c9c2b38fcd29bd60a618d97aeb04f09746fb86090f8d580612e884904b616c40078416a5ff1c1c9c1510f8bb21cdc886c5af0c61439624a94949b43088c4bd4d8383b236826bfcd83090e35fa347c6430dc21a3a85cd75f02391c662ed952285330a7414c865705164394886910f22fe0a9c8858719064642e238cc03d0e31445e01e92fea21b0a6487288f785164aea441c5652c011c6695d910f0b9a179c88b84a925fe220c47b879f0e321bd418b910cb04b058c764429985324462878d0e5053a43c2c11c4a9226d6086156829522294b5e37292d6b03f011cac0581d89ce1de2595c43b02662caac0dc29b05564392c0cc29b2231605e14d9112b02b40d48958291223150a62da8692a6770a2c0784d9584461faa492d4291551225e10e9360904b067499d482187123652239c825124a208444b81010d3a11ca21bc5052b8e558203ec07f00f910c62188437027958060299600b02708cc11781a529dd60461c29038b01f50cc276459f876e17441e4887f110623dc38b859f0dea05a43e548ef91de56dac06c4f31acf1c4439d8d66861f1e2c1875599ab32585ac05c55101960b64bf455658ad25592256c17b095916661168598b0130e24a1d485790ae4d7ac03c059033606eac02c7112991600e3a49518b003089c94e57ff85e25742bfec1712e8d12be2ab84aeab170334a9a87f72b155fee0c896eeae8f1cb4ba3409580820254bfcc01901d95fde2ab817b03e55fd610f9452afe7156c06696b2afe31d24a8d57ef8ace151a7b0c1d91ec15fb65989578841b079c0d2821504195fae0d28215297d5fa6bb98584afcf14b427657e5918600aabf1c0f702715f860cc8918afbf22c45545679a75a59e2beec7fb10f1547e2b486892a3d5f6e2858414afb30c7c1b356438bba590ab88d5eb1e213ff6b88915904de3ff2b88c24504ea3ff2a1fc1d902025c42238c41b287e11c2bebc73b0f755a5612e8df72d295f5633f8f10afa7175c34557d18aca0f3c22d57cf8d2a072c98a5461a8c2160abe6c12503755bde0ec96f6af97090c1208370af93069410557bf85ca2c32b89d029024a3efa6b2c5a32e2532866b28ca12f7e2e12be0c18b00a95efebdf8c19044a356c284858b0ac65f22650cca11ac912d630b84b499433064be08d5b194235a4a2597c986ee35aabe0c1b72f825efa650c1b72f7e3284be0c3a512161962650d7c11ada3284be3d7712f8b0e7c0f3879506d95f0660c873b2f82242c6b157c3864e3d12be0c17b0aae502ca928d6b0e0e4e9a650cc191ab632840ec873d1aba35649ec942d1216158c6b68d632ec235aabdfd2b31ab95ef607b93d6af7717f46c7929907ce140431953218c5e18b43a69320af73054c0a3820aaf6f4ea470357b583ca082ab30d66124855ece04d8e32a3971e248e557b186f230aabd7d63b0f515eb61c98292af57022404795ef80564bc4af749f38cee27ca353c6a72ac15ea610a9476af4f15a4344926eaf4b08644bd57a38b7e18b4949871d0626556276bc2071dad5e860e881c709d95e7e0e6804302965962ab7c21f2add5e7634e84910efa3a94471979b91264db495584cb0f695e66332865f1b314f1e27c93c6af2f124c2c2579587065392a42d4850dc24ab2bc9d25503b2017abc8c67f28bd234e27b88d2ae83535c2df550180ee097a477d7631171130e43888ef11d64db4261950092b719f42b187ad0f52256c2a097408cf319e42df578f81c203a4015447588ea1d54b268348ac8f15a49d24d378e921f1a5e5d647097e4e5422b84ff2a4522d625084a30a7614f445a4b2f979634dc0408b2eaf1b176c1f3562b85161a3a459c2ad11654b963009036a16b1a0422f503784c2098c03a84ec910f1b9499247f58032004404b43cd85763aca126c24d217642d413290b6849b09340f89022849b07c48148265204908d600c80110125031eb1582b1053a40da062c6c30cd1030e37d87010655003625482350ba20edc062824f018600343ea888710064b9406881828187030c06383cd0305031625483b7104e20b441787cb100622140c180c525c9041e2e9803b0499029e053827f020e1fd44235609ac1239ec207578b843a4acabc4c5db0c610cd61118334af0f1434980802b0112) (q (ReplayFast.packedGroup 6 0xe1c9b296cf0a461e0c50883b5124e1862494c017004a03fc0768a131276123c014801f1252290495480cd20e924a650980ff145e0ef4b168c671276123c2c288c510f60e1cb6780ff142228bc00b802501fe03b449d89290c52276a494d079019a26123a1ca2f01fe1d0cc5e46198c32171c2e1844090d72a8cc428a9c8eff29fcc428a8288430694012801f08411d0e1ab8a090f36284c49d854f091e5fc42c288b9318a4db43bf8743318e21ac52990e513d121ae247854f0b0a22e49b68f8314011d0ebf881e70af6143c0d293270e721d0a3bfca831f0629023a1c1a5004a007c08d82130706530451c47418af64d84777823281ff28bc3bf80ff1275167e0c989b681ff28bc1ac80fe88df04044da4421823652fa07fc95d145e03fc3bf801f12f20094c618a1331b628fc27c848f0afa267c2c088bd275a264c27c8d7702f629c207fca2f12f213e4509848f0afa142c40b986d133e160445e93ad01fe36e40ce943713c103fe27c8a13091e28bc2be8979102e142cc368efb133e160445e93ad11764a2c45c936d0b6e16c43bf823326a21acc1c883a5002e00a4c6d8193078212847a881f5085e0ef48608f630d3a5d8c07b80ff01f653bc0ca8421134e62dc545989521ae06ec257895300fe149c2cf44218d3a13e41da80170052009400f877d2a26254c23787430e824aa44948a43071a1084257871510d5430654689a92ba6294a77dc9790a1661b440b84f91426123c2be80170052009400f899f31b616040c988bd275a3b9477d92a9305a25f277dc17b148660b44ee4ee594265fc4afe8f2b218125e63bf857d1426005c0148025003e04644cf98db0456064c772850b102e44f44bc89c302f661e477d874930e256a289ec101211d3b9627c848f0b0222e459889bf033256240ec899292a71a743a287b48eff1dfc1a9857d31a6254c772822ca17b205c51349b78d3a4304c49895c92a7005cc6c802931b6064c2be8953133e284c2db85b130fa1accabc98c9117622f440a93ad136e123485e913d0d3a61cc4ba49b792de26dc5435579aaf226a44d0869d227961f6c6d857d133e261440b98c9117622f440a93ad12c628644dbc4f103b20664bfb817b299a06ec05e80f700f605624a9d8d331b21dfc00b802912f226dc1a9895331b6270c0c9817b31c661e64e78a130b6e16c4359987d138926dec69877f136e3b961a8877e936f15f44dd822d0a6a3bba3bfd8d90afa284c00b8029004a007c4cf89b7310e55e44d492a907161d14772877d31aa1dfa772c57d133e3b94c3c5887936e636450998dd310e637c55158878afa267cc7081d9071653f469e959d1172621c782988eb1c3637c52758dd936e0764c6c8a39275228024dbd8d931a6284c00b8029004a007c4bc89cf136e1d14c7098dd138a638e40b89beb1bb1a74a898923271a4d7cc6e8952b1c32734c6fc5692849637678289beb1b70ef428085650e5a4e3a7a6c1d9287607e4a5581951e9a257ac6cc5b10b6e1e54aa086b731af205c50758d3b1a60d5c50458d3b1a62612c6ac99309f23c144a858d3878212847a898d186ee62f2c67c17b1aed63364d483771545632e1bb83731ad563269af9886b18f25ccc43895f12ea22e49b68f82aadf079cab758c5804a007cc61c11b280563061138694b17f14341de83bf2d161032c5ec5b70b7616c42d48830b1771c4454258b9948254a453d58b782e205ecaf28a8ab14b13fc2b383bd314962d61de97c3af863a8ac59c9670e2225cac58c71114ed62be795908ca387470c1509166b15b3d0c54758ab85ca0ea2c54c48f091a251ac4ec3bd002e0efc00f85053139629e54a949d1bd56296399938eb1470ef4c50c7331e89626ec4d9452b13f0874a0450b581ce42d2beed7dd07516276049840eb1371364afe92acb133087434a58978236084ac4aca4f30da142c53b589382f62862c48c35714c1621650985b70b621afc34e86b3246d61ce1de817102f661cc5465579891a550e4c9881713413c56afe9542818f3c540635545aa8a55e24e4c3bd002e00a4012801f138658b44e4499fb10a267c2ae855730f5623e1de8a712c5a29dac42c54f3109623610c96dea01f04048074f019e2e3c02c45ca9f3113205c53c58878b0a258c246881712dd62162a8854b30f1620e0d28f4cb103141c938587f877a2a34b168aa2b0f70ef4c3d587d8d3a4302c3dca932c5a2a12c3cc3bd002e00a4012801f133258b44d35877877a1cb47a2474d8e9a6082c3ac78f235161ce280872d097946a62bd81e7235161c6afe96c2b00b13dcc02586f8e0e54862819520b04315d42839326a1e360848785829843660a2c36c74d0af606c4993586b9e0a29baaf9c1d92be655e2c34c53d0a6e13b2295c52b0a5a363ac33d12b04da4422c32d7730b013cb62998f2ca1a31e3c868586382021fdca0e58618ace4e3a59bc0d101962cdaa71c67b29c5617e2838778b0bb154415184cf11f1616e1598eaab0b30e4c7ad585786aa2d12c2ac32324960b1ac29c1271f39614619287789607613c58151c1801e4702c27cd0b01022e72c26c19d2be24ebcb0b54dfa9be0ef4b16584baf623282c24c69d229d537e28094deac530c94b148254846f08dc2fb87dea9ff0e444f58355043627b4a3c8b85033a4eec26d84e91832328427c935f2b9a22f46b193ad037e) (ReplayFast.packedGroup 6 0x1cec27b85832fbe22f22a9c77f30ea154c4df477f92f228241e084a11ea21dfc2a980ff142626ec50889c1138b3dec50049c1942603fc27b96110a2a25742868a0e93770f042508f5109ee2a3454189a92c2222f49d68f7b14a654a44ba850d14f11dfe2a980ff09ee15f42bd875b142626ec3bf8a8d1506584445e93ad0ad626a47bd875914a60694a9489748eff26ec2a980ff142613dc2be857b0eb615ac4e0877f132e58447bd87591312069428a89508eff286446388bd275a3dec2bd875b0eb206540d2877f12b9270627b857b0eb6296c4c68a5d2c2222f49d68f7b0eb206540d2877f12c126fec668a6a93770f042508f5112f1269e5468aa313521be44ba49798b6e16ec2d885a910620ed4504495f8952437a490d8b114e11d36c0995ac8aa71e548d4854901fe13dc1de8583117222f444988b1275a2484a16874d0aa62624486947330de25423a6c7952352152407f84f70b0650b449088bd11621d3400b8029004a007c4d389892e1a2662490d42d12be25e43a6839f03ce009400f892112e525e64af839f03ce009400f837712f1257e4af87952352152407f84f70b0622f49d688b11172224c1de8a190aa62804486d257121a35da2a9c795235215941cf81e709b2136c27f939b04261a5c07b855292bf1e548d4854901fe13dc2c188bd275a22ec945874d285a257ca9493ef149d25e6490896092bf1e548d4854901fe13dc2c188bd11621d34493897325fa257a493c39f03ce009400f8921834a5ea4c4b477f82f657c23a6c795235215241cf81e701fe13dc509951b0f8a13ac34b821301ee160c45c88932a160f042508f510f2a0e7c0f3951b09d6084c8d4854901fe13dc2c188bd275a50b42b38025003e265c53d8a412a522594bd4811a8aa7284c53794cb14d9077e28283bd002e0efc00f92b3081e089c112809281ff03fc4da8a2f1242154c0ef8a6b12f2249a0efc553145e4d44c448553145e4d440ef877f032a067c3a68a528eff28bc9a8855303be26a407f8a13002e00a4012801f0efe6004b9a8119129e25d4c3b810130e6064c842477f953e158454181f7129e089c3bf4553945e0d5c2a949b7820224ea44ac2272565154e0ef89b70ac224845178a1314b6154c24489be8aa724840ef89b70abe29744c681d9142615bc2b18a690efa158452d841b0aa6247444a8a2f137626fe4bc8a6293771a7495584cb2a2526de51794d303bd25e640b8a56925315d41e084a10ac63c3a493ca2f0b6e16c43a486b72eb9248623781df289628ba210c38b0e8a3a9cabe40ff81fe1084510486b85324492210c421145e24844358927043224a44b7881712c524a6aa1850730da24a46dc8817147d24a6c3b819d12f22a1ca0a880726da3e0c4948a9c92f361dc40b8a71033a5054403936d1f0624a453b486b945e248410c98770a0e61b4210886b142616dc2d886bf2fe21acc4bc869d136e24f4583892b125a0e1c3a2819d29da1eea4dbc69d002e0864014819321be2574a0b898902f6290a4bcc9a906ee2a8c494c56330e92486210886b145e4d3449089290d7e633494e85311e4524a64908927afe2622a490c921269a141cc368a13124e24a4a0b8a4e92530b94bce89292942505c51f4929a82e2902493d34d124e2a7440b8a76924f0ddcaa14921a69a25341bb892c884321ac5178921124e25e421089611252005c014898d30ee29740c9817b1dc925e649f80170052009410c896130ee064c4c68a5d02f6295ca4e80ed14b603348104929902e295c493c025003e046cab7492181fe6244517486b81fe28bcc1e8a208eff4acc53c446f946e0ed61bb898483bf03fc51041058ac2087494e40ff945e041407f97f1147103fe51780ff08de04145088a13090e153420d81df0efe1d141da89208f9f25747828a0e8eff0d3c50041df869e0e0c3bf8a01070e077a3bfc4870a9a56b499f895d01ee13e42c088b92ec60ed634e90bd141d077e10d8a08820b03fc5088a2f08de1864513877f136a048c78a93510e92284cafe96c30f8e0e0c51b865f090e153420d83b50b0a57dc45c88bb166222347a684411412249c500803906ea3d2c92a81050206077c3e7477f944e16dc2d886b31472284c34e8a13090e48da30cd8d7145d11be07f8a2f0c3211ba3a1c7492eb9049e83a812723fd11bec6b846e8e8323143fe813a88df284c49d848f077a0efc3a1846f0f361d0408089c51376272478a82e52b6e273c4df88bf0d3a142c20688e92b551d0600f80250232284c3a0893a88df007c0128119142624ec24785b70b521a2c3bf87490f2a11bc855886b138a29fc2a6953290d7123c43584c108ee0e0cb57486b9382197c4e6477f8b5216dc345801f004a0464509848f0efe21aca4b90ad020227123a1c01f004a0464509893b091e4d443a08101138a62144e74741891e42b230cca2f06ae282451780ff2fe2284c49d848f0afa0ef400b85b7004a16c43a1962d18ce03b43a086190d6624a42c288b912f229fc52083871ec525e62478985019a3cac8394929802e0094076848f15062a7c4d480cd1e5241ca30cca2f2fe228e451787430afa03fc3a083bd2c5a319c49d8a13091e161445c936d0c3228043a283870f75186607f8a2f0e860ef4b168c67142624ec2478585118a21ec45d888d11724db435f857d0e821a8434f89291402))) (q (ReplayFast.packedGroup 6 0x253c5c5834b127924b65308a5b127e13dcb8a40ef81de4da44cb40ef92560a2c00b8025085e03bc4968101019e405a495c98513de24ac53e8a5b2f5a2a0c5c5834b148124ae1458f1703ea005c2d480d112563c14c52825512d2121c816903f045a0bdc150905692d3005c014819305163c5c5308a8512d20bdc0bd8975a03a0a8480d492b9256121c539492b85163c5c52b82f71256159c0688a7314e23c2c1539060925703442ad841b0f1e1eb432b8447111a22ec53984f72c21206623b856328b22064a528a569033154c0fa81c528b211dc07f8a13004a007c08c89930d663c5cc1d89ef128e2064494c101202d2066359983b1252075c2b1893f1ede4e94c51892b0e0e2c1c1a5881892a31acc262494781963cfa359c5632fa9167e2b193ed28861306284822888ef11dc0e2856309821e3ca4584c586e660ea260d459132511de23b8a2101fe154c51c96eb124e0d344ae4477804a154c0fa801f038a0484a1683a501fe284c23b87eb13de08b451081230aa603fc27b986b061222e4598898888ef0e940fa822f0d6507163c7855301fe284c26289510b3e5eb423b8a8f14c626840e28551128e62a4a9984c10eaa0e146dc44778b3e5eb44a884c50aa603fc50987eb12ea29844c6893f09ee11dc08094cd0d2e067cb618a3c92eb167cbd689510aa6131407f85b70fd6284c2d8893b09221adcb618a2109820e1450046b3936e423a2cfca27142603fc2a984c512a216dc2d886b3130a28e4510869d0eb6005c01484771276283c79298a50b3d25462628a130b6e16c44a886b312fa26644ba9849135125d62a981f501fe284c012801f12ea3dbc535869d0fd6046449f8101211925d6c518563274a1c1cc24897527ee2a324ccc56314c63dbc9d286950e0e0d2c523497d8aa603fc509897d074a26844d487eb03f624b24bec5b70b621acc2a981f501fe284c012801f12fa1f2408c8947020262ba4bec553074a15f40fa80ff1426005c012801f0fd604644be949d01da26644a7900f314d26660fd893a92fb0e943f58a7903f625024a8d89b098b03fc4be84c5285a28844a8875b1e8628fa4a8c0ff0aa625444be8a2113320e1439f819f1252075c92a881f166221c42b198ab2d2e257419a893a898b13144be899994ea03fc3ad98ac898b284c07f855312fa25442628a950eb63d0c53c44c58e760e24ba4943911f6248c4118a210f1e158c49481d703f21eac26293da92a325f44a880ff14c21d6c7a18a5692fb25f42a980ff12a226645318a9f134250b446393771b7126664be89510afa154c0fa80ff045e048c27b8a13091a0c2445c8b31147250b45048989af2628024bec9510aa603fc27b8a1312fa123418488b92e9228224bec7b314c6268446388b91e5620824a8c55301fe25444be89850aa22e2c39d875b0696588a4bed7ad147125e6065813c92a316dc2d897ad0d661e3c2a9897912a22a542b18f6f044e26a43d598a312ea253c3838959151925e654785631ede089c3d598a312de26844a3870712b22a1a4a8c55303ea284c00b8029004a007c34e8a211ede089cc518119032642cc86f8101125624b40bd8b06924f28045c58a388aa7154c4da8025003e249c9b089792805250e388915a924f03fc4da8927128625444b9c4db0b25257e924895f24512586275951a92a313ac0ca81e71252087410289612a3225f44b9837712a125f61de897d1312269c5298ea31e8a1cfca624989802e00a4012801f13761cec1c38f832d2e247a4bed89d14ed258610f81e712520ef44b08a69147a263439f8f6514ba3a8ca628f44928726d4012801f12860e7c9e294ef12f3087408d4943936a079c494857b01fe1d6c3ac84ef0a0a13f44a18979277649645348a5d14d60e0c6b34979843e295a4a1c3a5136a079c4948978924f26d42bd80ff0eb6069449385530a1251ac3ac45538aa62882493c9271369154e4da85531eba250a4b3c73f033a22a24b2d38f065212e24a1ca0f01fe250c10d93bb09b625343ad85b10b5218b417b95d0929b0ef41df840c928725944e4870701fe13dc50983bd002e00a4012801f318a25343bf84ff272612f49c781710a92250c2c088bb117a223445893ad12ce24349548a4f1482106c06695dc92cf13dc6bb893c9287123c2438942929b272407f8a1312ce123c24398a9160e250c4f787111299259e4b280170052009400f8967133224b4c62854b131252544be4967b18a25944e4935f117a4eb44b38b072a5224f24b3d35f117a4eb445d888d0aa2631438380ff12ce276c521949513b9276e3889529149d259ec6283c109423d44c5c8a1308360334a3a844692cb272407f84f71426005c1e084a100520094495848f13b6259c38895b712e622ec7a8888d12ca03b40c989512fe603344f0c4a92041276e24787070efe4e4c4b9895112ca153c20d9611019a22ec3cf8d889393272427f8391077a276c19383310971276e1de89cf897a4e3c4e6c31927e5272607f8a1312ba272410d89cd318a266a4e6c0ff09ee26fc92988bd318a22c492b8988939313dc9b0899b0a9626fc4e48989125a1cfc2478cb29337290c9a2899a93934eec26d83912b5a0ef41df840f029657424e0c3790cb126fe0bd94c88aa726d42a98a0893770ddc95445538aa611bc3bfc56730e9154e2a9877f30ea28dc50c80ff0a9e) (q (ReplayFast.packedGroup 6 0x7c41bd4a45893e137426995572d82011c20a4a398ba6093a51bc34110912116103822c847360943eb88450471289e0a496589443011caab44a18bf6128250cc5db081d28461a0884c8943128c25085d72b35283e3708a098c861ada500c53b093e14b4aa583e289ab134c26a49d7afda22e24e2c9c505620a7482749c5a0b60a6c8e348338b46169435a401f803e009408b47cf80ce277a117c833040e053476b8577075e08a411787cf0a12162c2978531136a1f0423d97a0936b139c3df847c933f14bc23e4985930a41b4912843d244d26164c29235087641fa4c2c439087e41d24bcc0b3022d20ce10383af029a20cc114493b87524d043dc4833840e0ebc1a683a29063167c11748178d6a4cc441947cf8a5a0ebc0a68207045208bc30cc5090b1516de2b085632c6516c61b08f128b531d4498244c9a0be415210bc1e72b2104fe09f86190992085c504813f134e28e41e080ef077e11fc4bc8a210b6e16ec2d885a9133e20c44f78a11092a24ec3e781112dd626d2264c13f134e28e44bc8a21042e282407783bf078211f434b847f01ee16dc2dd85b10b52261441889ef1422153440b8a2f09ee160445c936d09925f5c4da83871389261609f89a7147225e451080ef077e0f0423e86970c32153c27b8d9129e5205ec6b813e842f03bc1e083bf08fe085c08889b5027e03dc4bc8a21141e1f3c40b8199145e5de44c2499f92f2288409f89a7147203bc1e083bf08fa1a5c27b94f312464e34bac8984842f04fc4d38a3901de0efc1e0847d0d2e25e4510893b141e205c51784f7042e125450889ef146e5b8c460d36f29e5085e8a08955042e25744c28979144224ec09f89a7147203bc1df83c108fa1a5c00b85b70b7600942d885a926be22e49b68a0f102e28bca79883113de284407688c092f3267c4bc8a09044e28024bcc979130a512cc68497993ae25e2500c21f12a925e6077813f0fda28e4517873b077e0f0423e86970b5228dc3be94f3123a247c48888b1316a286438885550f42195c7a384f30ebe183c4bc499f81de0efc1e0813f08fa1a5c3f68a390b525354b848695145e28dc50c873b0efa53cc27987110aaa247448f891111621e843af86570c1e3d1c4bccacf141d04fe4cf8979137604fc3a49821141e03bc1de83c1004a49d4b55820302925a1a4ebd4430a0a283a4bcc979133f291c09f4979a9aa04fe09f80ef078225e44da9399141d25e609f8a21141e03bc1e094e11e0a03dc4ae84f9033253344c2446f871e0eca16ec2dd12f104fe5078a27127604fc17189d6827f288449d8a2709320ef41df8a57145e142c23780f7133e291446287fd250e04fa237ca21127611bc51380ef139249e45089503117e23a4bd68a01146d295e2378a21144e24ec24c80ef077a5d9446288bf0ffa23a44c28a572f5a28dc50080f7027a02f40668a112e3a539c22f4a5781de16dc2d886b513925c7407b925f1421280607783c1077e121493c86971d4a2842237c5b10b5216dc51385bb144228242378a2f130a283c500895d06ee20c4c528a1902f661744eb4a01b17e11be5108a09144e03bc2bb846f1432494c45c88c5166221ec4c28a571dde28044eb925d287a26d41c398831471295e520846f1432261400b802912ba064c119817b060242ea237ca09077a58b42374a538cae1eb2523cf43141d29162c28a209483282451382e51275130e1c484c2801b00ec0064a3f8436583a51ec0352ecd284e27b8efe92fb15544be49bf89e226fa4f6c4fb1aed1e4e3c9983693d3153487244ad89ea12b24efc1552ed5277615d92e893b7087cbfa46a78e92617a055c143015512be27a84ae885310a435349cf8ba2445a4aac3c112a905f63cd817c93933cc407749bb9e6e03ba4dbc2bf1dbd26a61628ee8885b02e421649a79dfa03ba4d0d2d90b5a4c4a3b4c4cd0ed10eee2ac95d680bb0eec02e43ff81de0ffa4cdc569169526663ca8d30932f158cb5b49938946520205fc3b7017d2636244929093131cec8db497d89e642224b4c19f2cf5258e0738d1c92ab5cfc077494f8ac6522a4a3c5512a89251624a977490ff21fc41f8280928348fc8cd8275201124b602683e908ae578cac0492b87ae0f4c2b543db8aca0f6a494d585241d249e493892922e609b48c5492984d209948fb4927a366469c1399158882f090400880250166105a490c5cf2c7d20664aa88190d8a1b248a14819a24a1b04891472f8a1a023c0ea4553a29e423c235914088ef453c8a086c322990ed62d3872e838b4f14275939a81ff0e4408895ac8193155c064817f03e503be07785b70b7616c42d48831076a28241aa80ff0aa603bc4c281c503b211dc1a58927152629149d48a9488ef50b407f855301de26140e2895d072611dc1de934f09b2288440c8707139d20669a28a0088ef20641a5847712b92066c5988190696231c45e93ad13b6286240cd8bb152511de9fb899b150907162dd80ef0b5203fc3ad81c512161cda0e2c1df130a03fc2a980ef06aa0ef47a280170052064c4b1892114e205ec4ac90c3044e250208cc7110ec103be40c8a2101fe154c0e2847701de28244f697ad0f1e522c4ab892681df206423b81c50aa607d407f8a13004a007c145892b023203bc0ec8f171e02251c49697ad125229f44a28101091654d43fb813d05aa277a494c9471252) (ReplayFast.packedGroup 6 0x33b4415d5d510560a3c8be4ced86960bdc1d28d0519da35fc32c831d9e1e0c74b6e4ced85ee33b433e983b0cd61b7c7758d05077e27dc01485bf0bfe18047878145090635721dfc3bf078211f40774ced80520d2c17b87a919461bb41d28d050e6619646fb8f0e9947328c676828f054e45aa676d177053a458a651c2a1055a4e82544c31125d5290e0578f22934b1dac23e497189ae60723b5d4eb2b4611fa392ca2108190b9e651825480533dac01482e70cd60bdc3b58725051202cc1d6815c8e4b1e3c1d287248ed72e3c1734725876619648b28325062e4fcc3d542e78052090417b8f110f5214bc3768d810c9e53ac7a196ba805309041a582f70cfe1ea4383878f2ba21accbd68f11050a14bc2a4856719da25c401487250ed64e8c38382f7138656641738cf08ed719fc3d4870705ee4fdcacc8d812f222a24b5d47258f521c1c3928e3127ee3362392c7a90e0e1c944df8cd08e4b1ea438393f71ade290cb728e2f05cf1c9437840298696307c33f87a912e219fc17387a90e0e56641a582f70dda1bc46c086bd2b2e5aec1df8029134a06d43b5497186962e645d682f716ba2e2c6c0945f12e25aea676c34b1c122e943838f5b19da334c9d18c009eb71c1c6158f5b103a4a2c2578df89eb707649288db69e9b1ccc3d44d818dda17ec3784d7f8ace1e2c38f87aa9abb03bcb408d7f23b235748c84d7f9afe36027a5d153051e45527a3c2a1052a46826aec2951ab93d0e1df847f01dd3cfe0c0959e9e6f59fc02a4f3183b206649c397f69dd7008c7754f2b85364182794c28f054a414a792c5412c4a1e324e2c9c5051e0a9c15290509e4701040794f179a26346c68b8b712dca323278ac5a50d793c4e24f97ee9e1f50ac8954f0b85324452782c2d51f7d3c0627b85809dff159c25f4efd8c861b7c98b47258c3a1c9277dd5db1ffd3bbe026978c9dd30b4409b812b20250c362d1830c9dcb4d441c9862d25b61d4c3e34ed7a6a2345a753cbab1b7a33246ff90391861398e24c95b9249d364624c9773249d29be41992db148f1ae44198ace93a7327c64c8c9d113e325241cc5af25dd17c62b485f0848f13dca39410787560d2c123810722660cbe5378d06820f0d2c1d5828b074a44cc4e98d072c024424197912f06320c5c18d90c521ee4544083882d10ce291c1be90350f3e592a123c3ab22660a4c1a5828b074a3464683955f1bee4424197912f06320c5c18d90c521ee454401d82470f3e20b48a688670586291c81a47d986aa026a3ebc3130e09016639f93451f1205cc24e80590faa1f643eb8839304a213c19c4d89a51612ba6c2c7951eb5359e0bd92832829357e17b81609a63231c45f88e90aa20b8415195e12a62217268ec4932701319e10e934c83e712a429281f297bf0e1c6c247418e8256da5edc79506e12f5e14495a303d6151a5dec4df2b4d2e3639c84cb29752a8e285874929192a7e7a2927f2629085e1cf82168cd31b043344a9d8166046a54ad1211f8204c48164a938dc61052547c2c125752a2e2e482752499283e00792de915b1a24510462b828e22b20b6c6e307562a2c0b643978a020f9a0b6c3ab072e176c37185fb027e2a7417d862d0c5e18ac11e8053058229a4159800502da1ad435c864b0c9a5534507820983d2151a0b6ca690a16176c2fd87bf25320274104834306b22a3c0b681b4951f08f418b9294941f14cc29881110d5e3aa2315c3970bb61b8c2fd8a9d0296166c1178a0f0c562a3c5498e331a292a4e7199141091a343a507c3970bb61b8c2fd83ab05f62a740a5859b027e08bc50788170d5e5e8a547ce331a25283e71989d28fc309041ae8b8c8ee315949fe447b8a0213b21cbc6e30bf61f8423c847b141e15f454e814b2c36044454982f129d60e5c54787710c5e175c22f80c7153d0e5e37185fb152a18b499285a5018e1ad41cb94c6952708bc3f0847b153a11e4b0d81110bf62a4c551888708bd2a8e2fd8aa3110e2612551cde71b861f2465e4a93845e166c3f0847b153a052c23c961b151e2a8c2fd86e30ee22a4c31785d708be38cc6864aa38fc211ec54e814b151e27dc5514b4b930a3092551c6e325b91dc62ee862e8ed71ea43d6876b0ee25f9a54fc9851abd2a763719302952b17743164a8d89324502507c3ab0fc211ec23c86e30bf608bc507814b2c3604445468dc919861f247028a8f1ba92a4e21789850c865f4a546d4d52d564fb4a04969b0ac626146e196ff1bd1283e3718300931b0ddc70347e18dc617ec3078697045e03dc16886b7141e169431587e11c0637bc4c68de308be051c584849122811f862fd86e30d6e16945078697151a0bec30780f705a20e4408e814b028e18b4317845f130a142c5de87e0951b2a341c882f102392a3e285840e951b17ec3718a0f045e2a3422f89851bca377c2469140951b1b8c545c147060118aea6a85930a0a18aa3f0cde51bbe12343f04a878e6a4e52542cbdb17ae13c427a8bde943328643194a838d02039c2304a7f8cbe398a53ed333069129ee1cc821b306129e62ed85d9271d025e009809694ef09ac68c4a7585be3462539d72b0d2129c62119509292129be68d838b191929b61c38e0e91b73c0c7c584a91ed1220646d8881079129ae7b8843f1f1d29a629d849f0a5a1184a9d4a61867a37da52ec6072ead295e3f98858948f)))) (q (q (ReplayFast.packedGroup 6 0x2c4bd6834b1add02c65d18dff06ae02c2690cb07207237841d286912f32196481840b19bf20d2c6cd80b11387270c6da40b1a072366c1a58df91bc24d7c1bc88bd275a156c6b997ff160e12546a580b113d23442058cd211b32133c0584f5b8bea01726cccf5b1b7135ce6cc8d729b372e8c1a58d9b1bf235be6b78e009b3b15042a1836a9b3737e4a1693510f2a0e4c9af88bd275a22c47e88dff1b36557cb4a86ad01de36141bc8db51bfa531c6888f89093a0bcc129916e9b3740e46fc942d26a237842ad8d9d1b6936666cd8d9922be3412740c52f0a821eaa71fc17113e111866c086ed08c2108c71f4e299d0239fc48b8e28a07340e4a4e8dd29ddf076470093a91b691186378845b1dde118281cc42f2043040c6fc501d844e50227a1c4f71e85406e1288da695eb154457a500f86f239827b0c5310a82117271fc4250d7938be34090b52bea1bc26a5ce2f305a352a6cecdfd1bf6358e8af8d10996719f4a2f4a1585e60eca43ec21b0765040e0818c288cf308549b041819c7e567a081c1031bc236747b08180848f19b433c4181830228547bd8cc0830315442be900f048e371c0c08cc11b6a37f4a3b97a9073e1cfcc098b072b7e03dcc058cb306ee358c38397a71bfd060643e95650ad21e3c3d5870703020dcc6b94247a01e371c123899a90fb38046ff8dfd1fd6234a123c5690cfa21f493787071b6a06067008dfd1fd60604123500fb1be28527f5c3871b693d866ce81031ec237827c5d55d10f13d867f58dc71f1650b47b04f8b9b8e55947c54feb86b2371c6da925d166222e44638dfc9f170dcc6b14f619c023d846ff4f69a2ca3d8e5c7882a9b3b0d540814d8d8dba1e7c3af4caba58e258a081cc291b1a040c50a499b86ee37fa23ac30b0f2a11d21cecf631c01040e0818f7b0f1e3da46c68ba3020615f46f0822d26be22e45988dc719565b0c1ce8f8d1fa24df40eb864f198206646fe813f0fd6266c58386b12b1237b2655c78f0ad255943d583730e0e367465592a31b353da61a781029ec7371cc048cc09e973fc426782a29d331234bb14d8d8696040a678c7072f4d040e6f08f63020628546144a1781be4cba50acdff06ee371a081cdb518522e8c0818a1513864d7c45e93ad116222e49f384f9142e37f439f8f891a22501ca078f691d31285e9a88e00942b4d7c45c936d0e8a37fc3be87b50d2e270c6fd89531bda5c746e949c387223f449af88bd275a22c41ab8dfd1f121274688982d04ee09bc583821b05ee580487d410397464d7c45e93ad116222e49f3819d09f23d2c4e18cf1299a03dc7008a15142e4d446fe95f11ba605e402c9279020637b2678c55119de33d49a88cf122be32524e1cf8b26be22f49d688b111724f9c0ce84f91386533407b8e01142a285c6c693511bda37f408195f102f201624e1cfd1275a270c67a935119e254646c29273093a13642738ceb00f62a4c78c4f8b87060e4ca1d8cf481ff086c07f4f698606085a41ac38709f23d1a175c78304d620d41754f63974630a46da8de10ad250946fe95b1268935be7a58d6f19a13d6e1518d209e9734f46604d6f9ade50ea7a3cf2b0752145c9154f4390de4dc4c55496192c24f125dec79513af079c2bd839f2a362ef4939405f870a067c02f89d7118d3caea3293649e530b3c1638e4b2cd53c969648964921f1a743be85590cbe106cbcd888b121e5a7a791cead1c293bfe2848219034a0752118c231225538c62b093fc9b4713e4a30489b822212042418543113535fe3c793a51abb14cc1b74d45a41e467c138900c93d71cfc658492d925a0a84b1e492da2f60a94822484f8b4e4432014c355002f0bdc00b80291b4619fcb1342ed909221340ab401793d6005c02589f304a9005e17b8e3105da0d2c00b89eb2aaa24b4377884f116e181c792492d85ee0bb4718801713d60d2c6bf8d450052328caaa8d5d1dfe089c6898d0d1a16121c2088d0f07e624b277fc2f721cd351617b884f829e439a176ce31002e0bdc014834b13d635fc8e283a50d7e048c77f82ed02861bbc8488df71e9609b46a242ed9dfe0bdc0148017069635fc8e28e31074a1afc0918fcf05da005c17b8029069635fc718884f1e953bfe00b834b051e35fa427cdf70ddd0bb613b82ed109d35161768d449c630d2c00b8d7f05420bdc014834b002e27ac6bf8f231c6200cc8e28eff0b921afc09186ef0be637dc7a34f2584c6003c00c80f28be7016c2f9951c9e4700a417b814f052a442a77fc2f704d209d47a3884d1c630a547f54d7f85ee34147188eff240a09a413a91ad1afe3fd277fc2f704e609c413290051afe46e2718c2f7232e45f413b826d1fb645846bfc06b295e1bba4f5c34b13d600a417b8da530760d5c6828e311afe3c3a718cd05109a0bdc6bf96dc99db1e3c1b743c187823d0a4f5c9f304aa003c1a5825b05ee005c4f98255009e4aec1d289eb1a0a0c9477f865930ce45224f5c2f700520c767948f2b2391005e01482f713ee0c7411e8eb313d6086c6768edf02b6271412a86df06ae0c940078011002e048479287ab0a5e5894ab0863099db0bdc18e89eb074a19642b3832325760c9425f49eb9d663b7c0b0431d80520d2c17b8ced1b4a341418e802905ee33b46d2834b074a086c32c983b13d6537ca634d7f8436531a6aed1c3051e45ca676c2f70052) (q (ReplayFast.packedGroup 6 0x3c8c3dd891f275a54a45d549c78e8a0e1c2b885570936271c4e58b6d09ea06749d198cf0f6f201c40493e726da22a49459573066e1edc3dd85f90dea18f4b0a4755869e0ddc70384f124a622f49d683590eaa36f288bc7852c291d56c678baa87430e841a687549b331ab493b47558eaa445c6cc84c5225e44846dd512f8f12253c70551218eaa445c6cc83a11ac208641118b0d05ca5bdc66350458d0e5952224c4a908913cb610c94768a272a143c489a72d1e19fc4f9852f1e5a4de4289975c950b1c847b347559b321d542ab8e0509e2160c45c8b3110c336ec92e8cc68eab5f1c88b8755074206946cc97a9073e53bc7e880f713ea2a1427885570b0623143fe88bb25162c34705849924c25fa46f381f110c25e9a4fac9f5208a5122542d7bf1c151d566cc8e04874350b4542434983620e843aa8319069111d61d08474950b36645d48a851b3236ec6cc9811198d2a1654289d7222d42f6a8d90bd2111445e6cc911586ee3842542ca85222927d63ca89f4950b0e7c6cc8ba9150a11d60d8847528052a160bd8d99094e2a142ab8e050b0622f49d68d771b7544566cc910d9752331cae78e04a1cb155ca0a90d7a6ae12b2861c155029656b2860c111217b1d4c94b505fa0be4e6a855d2ad0ce64f82846c079263d42261cf9272a10b546c82fc39f09d653ba82ac39f03ce0dc2828d0fb224609bc7df47f580821fd4076504f86e6202a796cf2d1729411635680eea07f158cac64e7f8b5e39fa81cc7912a8140c61bb8dbca043560c6d9501786ee2c3a7f5c53f04153bbe299820a9b330d646cc4e918e524e0a73fc5b50d6d3666bf88d989c530444b9747e782221f9a6e9c6b70c86117a05ac56b016936666cc8dd316ba512c0ec949f285a0e0c6f6cb992b3a2e926e9c17b293e50b41c18d4d196e067447c944b198536666b1879330220ddcb6b4d6386ee33223c9c37717551cf6abf811500550e766fe839d1745144e9f082850f250e7659785130e7a0e72675c6b330751cf639e942d1b69144e6fe8ba319d60e7c6798b2f1ac637e408188c71172224c4cd94492a361a5c35684eb1bda144ca774ceb99d633cc5978d631c0237e446385151ae5358e4a8899a99e737ec118cdfd0462005c5978d630a1236646e98cf3160e38a4660821927ae03dc7008feb315621dc3fc93b524c23782714cb2f002e08c46b18d991ba614246608219268e266a679cdd30a12088c71491b128a633ca714cdd31c52581c6f08e011bda33047f597bd24cd38a6bd48cc09ba7365458382e52dee36d26ccc2311ac62cbc6cc946b19813666a168e0117863442679c37719e5358e6cc8df90aa2358c6da4d9b821a01e26ccc34d0461352e1cf874c846337ec5d18dfd1a962cbc1188ceb0e7a275c39f819d1c020e1cb50969705ca247c58397d7236236624ebc78f0ac60e7c9e889d709b249c239eccc103b21cf26a5cba31bfa33ac6a58d739ef636d26a5cdb5165e50b41cece01198226b468842319bf637f411890210ab6358c6fc4231974637f45978017204210bc6758df926be23143fe839d160e0b940668f4324c20e0c07b874d046608c481a80f105860ad4b88439d9bf240841ce8db5280603dc0888d4b0d2e5b0c6cc4d4ba6be22e4449950b1bd90e7600b8df92042124c116839d19d62cbc00b87eb0f1e34c464a4ceb99d637fa690c6171fe2133c9df4ceb86ee2cbe00b8dc6938309dca234957a29a0b0c81a44c7ac0a0b220fbc6631ad502c6491938d2a05005e1aa8c29016211cc05881f72072378426394590d66005cc1d80f101a22702263c1f7016240e46f084c7256633ac58380cd165e0bcc4ab4b2f8162131c95993cb07660e3c5974ceb83ee131c675838f05ee4f2c6ff8eef198133ae0fb9831098f0eb42634b2f9c5233aa579c40d12e70fd435e44c792e602c411381f72072131c6e9850527b20fcc29795eb08fe0a0ca36968725d9131e7e882f3044e37840778d21098e4f6429895eb15e62e3c14298590dda360435e44c7844e2c1c6f08b2f1982131c6f64d21823a0bcc58380cd196b418480b812f20e92bce33d86250de127065978af292e702c41d2865912e627041bc8e7e93834f6421b83f30ed657aa4b9c0b1044e047481c80f11bc22c1c06683a5202e27049628cf292af03c45978d9a8b6f003cbfc41f7816207dc239c21f072225cc92c41f7816207dc2b18d7288df158ca5241f7974637ec6ff90391bc211bc58381f70162197c1bc8d211a9633046e98e01122e18d44ab8db483ef37fc6fd846f207237840588cb519822c1c32f8d4b033238040fb89171b6907de583835103ee197c24b8dd308e64f6421b9235106616da239c4731d21352e1c98497019a374c9ec923520ea0af4af5446f816240e4818846e88e707642b9855b08e511be11392b31cfe33ac6a58e2905e211ba6ccce011b3237b2818c0b1044e3ae69a784d90b25366e04d8f9c9b331a746fd4d73a7b2374a239cdfd08e637b26b7c74923023ae26a5cde10d225e648a64cb5874a2702058c0b11851270e066894481632e8c0588d4b196a37e44e1903926be23143fe8de1002e2c1c24a80cd280603dc6b74cb58162352cbd690391bc237e46b98dfb06ae40e46f0855b1bfa32d41518d109ae74d7c46287fd26c2500c10d80f7160e033424a8d6f827602046884d4b9bf2) (ReplayFast.packedGroup 6 0x1d242bc8501093e1cb41a7877906b2188c4cc801d004e06d41ff86ad0e8506360c683da97474bc4015828317b528a61ac8a2894ef6024a1d83851c750bae1bb8b6d19ae0bac6814a29820a26346b1834f03b215441bb8a2917ce2edc1c288eb287a2e02514c3772d210416082944b0192266c082491b893e246a4cdc99b06ee157c19bd3d91bb5041619b8105019228a41ac938b14ee0e9411993611b6929de9c58387160e37e40819503118a21ecb6782eb16f128a61ac8105074a08cc9b09031066e26341bb82eb17550cde064833700a228a2516d2932e81215e3a593ab2526535a41ac487145a542a19dc3d709790cdebf88e00820b03240828c673132266a082c105019229dc19d805106b21e4a175d35f117a4eb445c936d27ce13e43a28387033a20d4468957326ca215c19b81bf02e60baa53bc0c9020a0cec5d1805106ee0d3c53b819d1b7929de6de935f117a4eb427c81bf11724f9c1c3883514ee55ca028c77f00a12e8e064810506760ddcc3d805113190ede9cb832312c5014639681e7093e15ec3c780510ace0eda19dc99b1ae60d645d1819d070e1d146fc883509f24d7c45c88bd27ce4eb419d81bf04d63442550c49f1c964b52082c10501925fc4514879b30fe3804028c78f03ce2e542bd856703ce127c3c78547277258b402887270a0249bc0c4958125a6392c9d588c3005602e418c8cec945b54dc2c24a29afe21ef2430c3d509790e86064899a820b04141ac83a08fef15a498c43b7ac5a4b8493743a1885e0324bf883a1175a0d3c704935f117a4eb427c8dbf2ffa35da1d0c1031d2d07ee26d820a82cf3bbc2c640fda16a528465540c982ce0d341db91591b763cac4308aa10742131435983b7071207643a2865329fa067c3fb8813111649a40648e0b0f061e142918697071221841db8557094e07ec34d8df3145228b477f8de7019a125c93095f308864fd407e80f902ee5d0a795c3b7198e0ddc1db886102ce142410c8f2a9dff5e9c344971d0e621c5a479c56111e5059e77f816699ff075c0f797e30425059e0b383b722b233fc7bd8cc695430edc586886106ee0edc55082230a123caea298e1095432a8477fc3b7175261041d04cff876e36ea550c86106ee0edc77f8aa10f1e331c61b97eb03ce04345ca8a2e954330dc67f8aa12fd60434517416787420edc0b38ba89dff21841d083b71dfe2ea2517c223034a4dcc8d880ef145d3bfe0b38dbb112e331a0b3c37702cd35a62b7955a945f4fa4015818b1dfd28ae29993b290c30edc43083771c223dec1a6910c90c30e84795915924a6231443d88b916620edc6b4915b1b7621845158a2f1a2e0e1cb6791631d4e2c328b1c3a11e56494c1c383b7118a21ec705943d1a2d456e1d08377076e36ec0b38ba89ad30dcc1db8d68a2b30ddc1db8e10a03710a4b1296ba9e570edc7024ea7986e0bd410a81e7034a4dccb8b931f203600aa1d0c3b70742384a1dbc359076d1d1e3a5874729c50ede79583b7074245645d6913d069e0ddc1c484a71d4d45661d087bd30820d3c1db837702ce335a8aac917173144f61bb8b6ca25f0e1c6db511785be346a86bc38715fd413e0688b048bf304fc01544cdad522c421dbc3590bf20edc266979109890ede3c9834f02f617e4c1e83b70e0e4e8c25788a70fc60ddc58b81b90102349a1dbc4cd0bf20e8482790d706ee38ac0b3c57109ea126c9d1819d2a521d141c390e5100e20249d688a9076e17449f3936d251655ccafc8167066d435e1bb8e88a09f05ec28385570c521de427397db081a01ec1e190d7037117e62fc8f2b899a37b61d29791209d1ef61bb8e148bf317e41a790308bf30e843de85f917563e0c491938d24a62e922fcc19d06ee573470344cd899a512c2fc4a9b82225faa266c4cd1c060e8470784f10aae2a6c6629463069e36e254dc5f915360d645d34a9b944628941d08e0f0f36445c7bd8db895330e941c38ecb196d23c629795268ca71d14ad744cd86b2133447883a116ba0764329834f1bd923c62fc84cd0f360e8454c88f11536573c1a78cb695370d3c6db4a999c12573c6654a71ad92496a47cc0e72a3d13362fc8f7b14e213345cc96db0bf21ca41b98db715fe356492984992f4e23146d887fd2c3e020468344cd8bf23dec5388b990bf229c41b9817b1ef61ca46db8d5924a65e9c45c88c51b62224c43d8d0705c223e41d48195099a0e0ca7780f7022252d46d94a718bf21e6c1d087bd11e20e1c5d29253118a21eca1e8b7091e305ec0ce88f9143e286c88b47bd975a05ec0ce88f91c111ede0ca95cc8eab0e1c79545f986b217e238bc56114e118fe27693332a0117e61a783a109360ddc3aa8e9f17ce2a6c54c8db90ae21eda0b3c5f90dea13d42b885570936585438b878511e21ef4428863f060a059c44451178ae2126c3dbc19d09ea1d14a94880711520e1c9f395730bf24e8c19b86f510124a2c9b68557222e4d923aac37717561d541bb83a11c2a1edc1728dbd22430e1c4e5d6792a51252e0dd80f730891ede2b8855709362ad44a58949162e13d4a94819d27460e1c3a287b6938f0e1c5cc4755938e0d4c1bb83a11c2a1d54c208baa836706cc48492f12df91d563aa89c7112e358a08fc7450ae255f40cf811e938f0d641d083771c2a36f470683a10eaa272c4e398111755272e3a283872362))) (q (ReplayFast.packedGroup 6 0x3241d286b3032e0e0c7bd937d16de08a456e817b19821c1c93785f106020af4a138dea832f04e435980bf285a03247bd8b6f15ba33f41d4887511624eb46908c9e817f131405f8139074a065c1c19469199620c46b04197827202fc064823709e6065c5888f2d27062b4c38381f2832f04e405f80c9046e13cc0cb8f2d27061c1c65b81f38e7e4a920cbc0bf046e36fc09c86b30aae0324279878f0ac61cfc95283a90e0e21cc93785f1102a223432b8deb019a065c22381f30889065e2848497192a163205fc4c5017e08dc2ab81390ac603240cb817b19821c1c93793831622032409c878f02f6155c66087070be24e0c6f586570d6636fc06685572a52067453688091ace125c9f54197975a275c5ae40bf817e04e411b85570192065c0bd8cc113961c1c9c18b18832f2adc4eb8aa6817f08dc26281390aae032427983a9017e21cc43a8525111a22c40cb817b1982272c38393831b7d065e09c86b30f1e158c064825928e61c1c93793830be2195c5f48deb019a125c22340bf8272155c06483a910e621d440a928b275a0e840bd8cc12fee12b4a0a87070e26065c0cd9383017e272c52843a190ea22c4439888d102a04e435980c909e61e3c2b1825928e61c1c93793830be2195c5f48deb019a4ffc24b84a9088909665dc89d716bd08de09c890b020a32ac1ce4139874204e41c4899b1a9a08dc1bb834d175508de1d0813907120ddc0ec80c90e76242c08283a50a4636541ce9233093635349348bb70f0a1e0cb7b811f8ca6264c2fb93dd11621cec27987630ece047c389826d0772019411b883b04b1148e1bb8dbd02720ddcb7b8a75161d112606683870aae0324279873b254a4a9c1d4870b10e221cc9b68815111a4d94beb85270a461ec422493fe87db03240bd8557198213cc39d8387224254a40ce8b79100e1f8c48f93e7120e4d94beb95730ece1e1436485ef19dd07268f581c882730ddc09c83ed199228cc9eb810d186e28ba1f6c13906ee2c3c664946b0a1208649da8de9034a03244858dff09e604fc51983a11b7a4f5c1c380f7186e29d495383ed0c1e37d46ed873d011e4d721f6d7dd283904e61bb83a10f6604e41f68cc91c1a46c410e86b91d5a453a1f6c139121604141ce8557019213cc1bb83a10e761afc6648a31146a2eac8d8821d02f637d4a9293611b7a0e1c8909529033a2de440387e31312247c9f3890707da5394ab98f890f0a33be13688aa82730ddc1d0813919de33246ed839b06164fcc9ec4cefad4603245d596a11b7904e64858105073a0ddc6778b0f19922eac0d8817b28060e6c18580f714ea4fcc6ce8d1913e20204404880d102a4a2c3fc84ad19fe04e41e193ff017a11746f44cef8d7e03244858105073a13cc1bb83a10e762c3c5188a35175636f41c391212a524e8c0ce8b7905be201c3f1891f27ce241ca7297d72ae61d9c3c285f711550e860648d7319de0e946ca83a09ae733bc1bb935b03b20ddc4cd96e1246607e440f93ad1756358e06484f31a0705eca1a43a1a02e0e841bb8a7487430ddc67787bd285a0e82677c7bd06ee33bc6644cf582f63302677d42d1e5a334608283a506b5091e123845a99834d6426795249957242c2c78cc0992b086467e4c6797120db24c9c38b273d16ee2dd8992877f0efc7af4c4b81be4b0a334c5c30cd12f6e245953490bb21740644bd98f2a4152545c03315151f5e3cb87d6895b155c2564bbd802e312a0c6c50303192ece46380c8820b1d6c08247698d521a9435680ef0b7d132e265876896f30674b4b490d89f624325bbcfd12f552d962d197ba824f1b840934b638e96545a238c48908e1259e27d896695ef08fcb004ae980f63ff253ec00f04b504ae57b97130256614a53bc55f09fa0b3c16480af2de11d5e1728cc48ea31d5c3a84a71a6021052514c1e70abe13f42ba849f061606c41cd8fd105d61e5cb87475189ce1d44a7d42eb85d61d5c53e43a1adee36f2064c3a1019126660b896a708850e867b583a091d7157c5de4799862252c21edc19107b506ce3c781b314e1061e33e81872fa115de2bb87572ccd061e21395e5079e061cbc340c9820a03246fe43719b021bb435e864f0f320dc243cc9a729091e0639a83df2a410e860829114870b044493b436985ca2c42175d29306d216fa082c2eb12160412175c10528960e82082c2eb1bda0bac08280c9069e26645148a7710f24ee40b893c3070a60245d3838903b215449ba877b3012130c9e18729074a0dcc40585f10f0250f45b9478189860e24ba9943d09262dda1c2c1d90aa21e041c288d111d62e0ca1e8be88f031e045dc4879a77205c49e1872915d22d945b1878f10f12d8e5af8c8f26be0b849ef48798aa20e944688b5906e650f440588790be24e34bcb8b6295d34f0c9dc817115322ba25b2cdb911a22da2574ccd911a22dba53bca29133215440818ae914ee37ea574ccd119de33d464a8493070e3e2ca1e4a778aa2040c249858511722cc492e8db494531e249e78359293e0e0c4cc8551020628a40ec8551287623ac5ec943d16f128a66778c9516ca124ca1e9371295126661a789991bf2330c71a81d9278628a45d98bdd15d22dea514c1d903325a649a149998f124f3c6fc40b181623e0a1ffc261116d0bae1a783590742041451483ff131a0bac1bb8a7717550bae17583ff934e) (q (ReplayFast.packedGroup 6 0x3dcc38383c30c7a568c0e08d710ad2118a31ed7a71b6118b61d2880b01922ecc45e88b109ee51cc38397a70c5a0b9416f8d148c5b03245d988c50ffa1544316915f24c23432316cde52c7225122fbc55101920ddca8d87391c1a163e1518d188a47079c3ca839f2f9627d4bd49017186e0e94bd480bf1a9603dc0f38795073e5f2c5d988c50ffa22f445880c909ee0ddcc6582172f8a0c4c14182851b7a1cfc3b3860f14ea376c09f850d16ee4d742918df5283a37a2291c50d16ee5a04c2144cd83ce04e40d283a5186e1ef43c793c3172a1334588821515365c5c9b980ef00564fa40c5945b1016559498f82511e6d133609c83350f7a35b488b8bb3118a21ec45e88b1019213dc0d28d1b1b7e51ccb67870707065e9ca778deb098b03dc4e144ab94f218b219ac335285a11b2238c7070be2378a19ac139017e0cd4bd48e08866b02fc6db8377066a11b41d280bf1a9603dc10b8139019204147018ca11612344c70393c319e613cca0389030ff249846f1831b2f4d11b605f8e08866b02fc1bb8e09143a0da470342d9ad8e2c2209cd6b901920b6439d8335027215441518b7087db1a7474c4335817e0e941f6822d01920cd43f58b5c866b04e45d988c510f60fb416c8b5d15560e2419a43ed83ce0fb41cd94230f250fb61f68139176622f445888b926da032427b82d90e76271c46997d70d2e2e9c5d5867f05ea53d43b343ed82722ecc462887b05b202fc1d2823326c2271c5558335ad9e2dc216cc2d9175a0cd43ca80c9017e0e941f6822d08da1f245d28aab093234c45b8446d96ba0fb67bd80c9027215441dacb9922be2dc219ac0bf074a0b6435f8335175a44f41d0c961210a546c84497c5218208ca16cc2d907422ecc45c8b31175a50b49b343a185b20cd405f8be30a262f7219ac0c9017e0e940fa822d2e150b663c982d916de144c5b442d9974e1e3c0f38b9506d22eb20dcc2f501ce058209ccba5017f032408283a5121604e43cd80bf0ae607640dc8d95073a126c279855705b20cd40cc8d631a9a0964798984121ca201c40683a70e0e1c2c26283c3166223a49c188f929a237ac21f843508761ffc36c86dd0c7a1e1c308875d11be22a423686a2866b02fc06481b9066a0b645e183a51b2a2dc219ac0c9121604141d280bf0272158c0dc8d95073a13cc9ec93a70e0e0e841da942d17a10b66262890b020a03241d280bf027206e46ca839d05b20e246a686b3174d0b6626281390d66383c09c86b30192242c08283a5017e06e46ca839d09e650b49c18db90e0e0e82118c843050106e605f81b905b203245e183890d7e041448582311a9a0cd41a68b70866b06e405f80c905b21afc082890b0462047c5e18d0685b302fc0dc83891216041416c8cf31a9a047c6dc834d174d047e24d83890192076432989692a2a5bdc31e86f7023d07ce2ab855b1bc106e60dc81f3285a2c420dcc1f3019206e435f8105121608c42798139017e0cd49c1870715fe0e86a3f80c8866b07cc0dc80bf16325bdc1708aee83e706e419a84c5285a1afc082890b046207cc1a68bac866b06e419a84c502724e0c398878f0ac61eb4542956507410ed69ec8bb0874304e405f82e52dee04fc4fe8db1215611c48104335817e06e417296f71b7d07ce05f81391e62256406687072f4e37aa0dcc1b905b22c2a0dcc1b9285a0b6470741b9817e04e448580c9020a0b646798db909e61cfc92e96f7103e0b7c45887630e0e4e0c6a940bf874202fc0dc81390ac607cc9a98cba83e7131414583a1186e04e405f80c903e61e3c35f8105121608c42ab81b90f362b443ab813f197626cc4d789b1066a32f4224834d196d0cd62b183348743131405f81b903e61afc3d989bb19762d7409c856303e61afc082890b0462032405f82590e0e49bc28284f303721cec2ba89b3135e26c41f68cb7061e496c646946f284206541c196c90a7e508a19ac4f30be21a24383959f11fa4a2c25583c308b6117c21380e92f0d07ce16c80bf198a06e609c858f0272158c0dc977703e6242c082839d112e283450583ed1b5d06e60f38139121604141ce81f3066a0b647bd81b9127224d41f68afe837304e43c780c904b21c4c385870702f6155c279873b0f66158c48582e5224236bc4fd89ff24de195c26285f10d0a36c4066849703724f8cc55860f07062b3c523836d1b660adc15e869d20b907ce09c856303e65ddc5ce41f385b24a8409c878f066a03244858105073a13cc5ce8aab1ef62e644e384c5282e07cc9538ba10e0e183cbd38996866b0cd409c890b020a0e7416c8f7b07410cd616c81390ac62f34bbb8ab10192242c082839d09e61e6c7bd8db9070e131414592a1066a33c40f943a19b72288c51283ec866b25b44b58db908922f4a05fc1390ac602fc19a82d907420ed409c8105121633cc5ae92ff04b10ed666583a1817e087409c83a1293604e42b1977724f50e8609c80bf0ac65ddc6ee42d992a204e20dcc497019a21cc43a8815111a4eb465493ff0372184429281db03ba196c03e42598aae33d406442379e223f4492d40bf827202fc16c86b3046e0964796875715a10b66c1d84cd05b20b6c568893716160da61cf89f4846f02fc11b85570272032435992a102f63304383938304b30da47074197876a586205fc0bf069a131409c80bf285a08dc2ab878f0ac6) (ReplayFast.packedGroup 6 0x26600c8011013125aeb6c8c2092d31d7462949598bba4b6a4a8c57b301d2516a1982129273180c35e49378d5a03bc35486a527c21f846c246318bf6177431840db8ef62fca06ac0a101a9035e9f284d724e1000e06b800301b524d626f853d0f81020e01780829243242ca9d490fa5a23882406c6010eee203247ccb0b11bf125470148d58b9e4ae449048c985660bf2455c2b30c9e0b9a44bc64f0fa50356017812501a91f4e15a95c4818b031401f888081ab3b0c3e980d48def029437b80d890e70ae499a485d839e08ca429c03315d62a2a425c34709d9186ebb688d50c35210e2f182c11d5520c6050883090770acca754831825210ec2e3964090430c5c1b3481f8bc2548a40dc7012c3120363b7903690175a646e447878f0e2d323e4c84b18651ef67398e788f631fac5a947939826603460a478796a62d5cc068b548ef72aec0808c268d471a8c732475d98a21c445de45a799ba197c67341f78b4e3a6c0fb8e8c8eaf3204b698c688def1fbc1f246a394fe39322d3c5a71b3e197c6c54665895241aa32dd019205612a4819465380ca156c2ae8e508c7b39ac3f58ce685ff0a2c17f45a78cc21994745453584d64582238c5a7285111a62118c3527f9112603280cb01a22c721d0c1d92f6e36da1bbc38b2a290dce0328dc486e32c6c0408d2a866b372c34e8dc485b34a4c633425980ca371a0f7c0651b9d06ce244890e8303209448f413980ca372a082c0651b9903260328dd0817f2e6c032c3a500ca0dcc40598ca80cb18f408280bf03de03240d9818114562ecc45e8551066a04e403281b71ed6508c1ce838302f64ec442e8da304ee3c5a0d9c06506e206640ec81ef0a6a02fc0db83a5066a08b409c80c9020a1fac16c838310a6508c7e88789027e2c24299853f1baa06cc1ce82591ace1c1cbd38de283670c2c1878e7d2ff613fc0d942d986e203241d280bf00ca06dc19a822d0fd606640ec82d926850dc6224833582723dec0f7c13908e20ddc0f780c900ca0dc49ad41ef827211c419a8377017e0e945d988b926da03242a8856d00ca06dc1d0830b0736079ca01936106d608cc3bd814d0222051435c81ef074e539490f8f231d3d07be8308f572e6e47fc0f78f230ffe11a47494335866a18f6a168138866b0ddc23880c900ca0cd470a8371add6332219ac13908e202fc1d28bb3117a22c445c936d019201940db83350e764efc307830b0736079c9b0836b04661dec17a9732866b04e423883770a6a041405f83a5176622ec94588bd019201940db833528064d841ce8233276212b40a4860f0786104474443358362127c18581e728064d841cd836b046605347e893f326fa1e5c2fb8111021a04240a4814506e2501433d82bb035a0bac195802b096201520c0c065036e04143838733137e0e720b2cf6b073904e603281b719a1047e3838711281a33ca032c139069a047c5d988b9166218f492e81d9118a21ec45e88b101920594683837306ee36f43c781811b725ad45e187071b7e0cd403241819b7a35644ff89fb09ee0e94289867f074636fc1c493551042284c0c083a90f061ec413993f3062e461231ec63d023e03242a881650ca61cec64682a31989194e09c834d023e03242a88165074a332c1bb83731992202c662865322be3232329c795023e2ecc45e88b102ca032464796b51a621c1c24997a7199d18f609c834d0c7a1ecc08f8bb3118a21ec45e88b111724f9c06484f702ca0e9454c83a30752234cacf8a1306e63324383880b0cfe49bc9f98303196e323413683328c7b05946658165074a0ddc1b98cc90a26202a236c7390f850cd62498d30823f04e41a6846d066a04e423893c3017e36dc05f811f1bf111b609c834d08da0cd41b98377027202fc1d28e0710164f0c28980bf01925a4c0ec810519e613ccb4c8d131036380a316c6c10ecd148e0488414889302fc6614335817e330c0b2c139066a112431e816507060e1c1068aff1ef6405a0b2c63d0c5a0b4461b81e701922ecc45e88b109ee567c39d87670b8a183c45c936d27ce0e9446997d729ca0dcc34b86c90bde1dec3c28783172a148c7bd813f186e202c0b28adf1d4e34520b2c13f034a09dc1368165042a4dccbf593e910923eea0b2c939126a059457f4523827e069458798cb1c1a08549b9971727d2148c0dc931f0dd200acb5f96c10316094402a463d8c5a0e9c31682e505be03245d988bd116213dcacf873b0ece22e49b688d32fae53942f7878514ea4f0c0648d1113a22754455462d81922ecc45e88b109ee567c38381a510ba0e0c1c3837706e60834a7780f7069a435c4e180659b7a18f46ac406380ca018c4c4444986e60cd422481388bef03bc08883c0889311240d280bf03ce30dc09f8a1d161208549b997170056062ca2d8dd4889311247bd8471817e2632224c0bf0246032416c85f72786032405f812305b217dc8978db7074a202c06480bf02460b641d4887126da53943bd94c310ea22c406480bf143e286c6fc84f3089211c4acf45f7a25e0ea4438936d2986381a291c08b261d0cd61b9833481d703c42b280ea899b5604167433582720d3419a8139099a5ea429185f715fe03242a88b0b22be2b7a2fbc3a52f5202fc6a585f72f8a02cc08293c319e603dc5d988c50ffa03242a884f70c5a36e4172849924c2619405e81f11192)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13e424c81411cc607c44a548c3872a0ed46748a4926be22f49d68399052615441ab8475161a3f44be28217050a0a0c18888c322be54a44f69345125e33cc0b8870715c6127c430833b09fe4f84bf248c3a6be22f445888bb25161544570893d162e0a8cc2e8fd927de1ce40b88b150e0e33cc27f833b093e230ca1988e094934d7c45e93ad07320a4c10d82f12b1e0d5c692935f117a4eb41cc82f10696086c1ab8a492b1e22ec9458293149a4fbc5254a498732086c1ab834b15ee563c1788293149234960ce9415149733cc7e897c5042e03fc0e293c52b5a4ef4141831701de4a5c26d806f2866168c1ed931f1d2a0b3a524c21b06ae0d2c1788a491a4a292c10b8a3f149f0c5c18c80e3049929369af88bd11620e641498d271c6e2934527985d1fb24ec451f81711c561c1c19d8cf299d35f1c1ca4cbd86f2341264ac1c5192a5f125ffc6bf1979243e135890e93df109cb9246f785221bda0c3c9ef030d2e4e1e095e8960b0194b7c47bd8f7a2c124cbc55f132d148e286852290af005c5ff481f88ae207a02cc05913d9132e1dc84ca8fc3137c42b418d8c9e1f820c3c18d030d17ce13785f2906b153441a40fd8d2a03f25c3c2f51c5d28f671c8f4b1a4d200e5f5915f170116865c98d0522be2e1a1cac3950b4228f41a58db906ae4d7c45e93ad1c1627b4a9488031bad28f65d385a1872a0ed42d0935f117a4eb42a88a3d19d22c447a58d1a99d31d6c1a58ce8947b0d5c51e45a1876a0d5c2d04d5786ae2ea21dac357076a2ea2694d52902f661746944ce98aa21cec151935f117a4eb46f489ed2a52200c6854a3d8aa22c341a58dbb2e96345a401c17125c6005a2d0c551069616846df8e1322be346a2d0d35f1172154410d839101fe56b407b83ed1be65b3468743b58aa20d2c1da43958b420e545d3834b1b72067427c835726be382c45e8d1511624eb44e081be8b4316842a88e1506ae28f22d0c3950aa20d2c40185a11b1a2eb22d0cce9069615441ab85a099d32aac57ac2e316e1200e16895d0872b200c1ca8ba726be22f49d684f9069636e4585982b1a290e56401839504360d2c6dc912b13ab0bc4a7f4803872a200c6b589d517564d7c45e93ad0aa20d5c51e8ea1167e3d2c6ab4a3d9c225b3468c49d584360bc48954803869633a457a83570aa236342d0cde709321df49af88bd275a22ec44688b926da15446f4819d0e8a5d2c3da8d1713a2275434c869b307e4d143878709093a27b42d080171a165ca403f81731006343451e83ba9bd336ecb668d069bcf2c3439d82a315bd36366df8b112e96346a57acce906ae2aac5d68ba909322bd427b873b16e222f445f8617116223a46c64d799092096c0d794ee99d30e542a8834b06ae5ffca7f8d791af90e566f58ce905160e541bc8de91bcd37ae1bc8e0c9bd315445d58b0f2e9634626f3c3791b7933a610d80ff0d720de4757914e99c713c427c8b4c89870e242614c07980a05ec5b64c019c3e019461e4519980e0194674451799c6019460044c390e2130c598936d0a32145c78e4de59cde01946454db5845a44ca6bccd052d9a35e26d1c4f91689367e86691f3095248226cac4a9223d2f66121824117b1238612089f911c1362e6208c1515925d2c6434d7785aa3fd23c8c5010ef11cf609f87908e5f0694a58872f0e7935ce626817d180116660fa85989ae3064419dc4ff0675218627f88609adb01946d64d69a3fe47d421d90609ac7242c00b4d619a222d22224c4491ab5354ea6a85070c52073c9ae4d3184d23fa2688c081181933fe0328dc299eb4314c11915099e3530ca9f8e2299df35a444e4ce1830a05ba66dc4f502f606ea52cc0651851265652c806513292ffe670806517fd334666d806517f1333e58d80651581332e50b845e978b2d843f58bc4998356ec25643dd81d20f7208fc75b023d32f619a8dd099573efc891827521cd32a6673838b1c493256a7595ac990b01946124c8191ce1b72633ce310241314e0328bf298a344fc89481371f9130d60328c32983704bc09a8f9a97e304cc8084be380ca30ba5eec06518612f4e1c48bf297a30e745de4bcf80ca307a5e6c06516892cce5998081179d2ece0328c08976301946114ba1868a18fa019c03304ea306c5454a518c920adc5288eed0d1a15a45004b79833213e4a66484b868a212a5b7c6490576178c1734a7594ea267258cce6900ca3212582ce751d052a662bc85b08f7b39c43de4a7f813659642858047081929d60328a5e83c706ac0f14a018c9229d2317c5d70c92090430e93ab0b7e4dfc3eb41c38812011c3178a0103862d9253ac78f17ad26d623e89b507f25692505ca0b1d9d29b6a169548941718042ca8077141529462d185a517e2097a523c28b051128d605782b9101d28ce5808a3180ca2aea09cc1391859244e0348912945f14ccac5408380b6020a515c3b106012896280850b258d236629888d8944714ccaa84a1f834a084a107c233041d2876227930692e7142cbed935d12e5286e6e48a0d80ca30aa505c0752641275e2ee92dc9067225caaf464d8bf61ae435a88330c9a538496e49cb92a24c724e3c25b04ba006477a447b893e11ea4d9c4d92ce926c66ef8b05091e378a4d7c78b13ee35d24cdc5310b15265e27e8f248d77158435d498d8bf64cc24c4c23d27564dfc4b6c3170e09) (ReplayFast.packedGroup 6 0x1e5c1c2839d280a06b401582510656015439a84b105d50e169af88bb251601946e693ef1b9d059603f8385069e02a401e816500ca4d7c45e93ad098a0674396850109f228146e88dcf2b2a23441c18171037e4e5403d8dc127e657ac314833b06220a0c53844c5869e36b21c2c34f01524d7c45c803d1ada4db40328dd11b9e372c3be874512a6544c6e28dc10d2e0e12218c3232ad1107e0328dc08777052411941bda59213320b2c06510aa01944688dac817f17dc49f407f80fe019401e8d5b071a02a405f81bd02c90e361cd94f685270194ae98dc6837b4d7c45e93ad01830194a948dac817f0de40f7407f81524d7c45e93ad00fe014401e8065017e0674a0a8dc6817f019401e807f1ef636b2054c03d017d01fe01e80651b9e00f4032971880bb04fca02403d80fe017401e867f26d60e4418d90d0807b017403f82f3007a15441c8834b1af20d5c5d584f91c22585c45e88b1275a34640ca8dbc80ff00f402e834b00fe02a46b58d052f0a00a45cb8d7d15fa13e49af93af305502a603f803d00ba079c1c897c71c2a00a44f993690f1e3dac0788b3706d60db400b831b06320c5c3d481c10022105c96f83b1099225d4054892c80ff00f4032807f1ad6079c1c8878f1ed60dac1b68659063656b4bd783b280ff017403f802903ce0e449b4878f01e20dac1b6831b062e1ea40e0841707624592054c2a1095240f203fc34b06ae00f402e855117563844b0b88bd275a02a4587807f305a346203fcd2705aa02044f88e2b00fe05c40bd8e2d2bca005a054c5512c2e22f49d688b109f2086c17b83bb27761edc00b407f8afe588403f403d807a017405482f3018232f4179935f117a4eb417b982d06f22bc2060c05d01520bcc1a5843081530e441a58d79007a13e402e8551037a5b9c45d88bd111a4a2c45893ad27de005c05480c12ba2066c6df8f89093a0654307807b15de34ec57d84ff1a8624349ae8495019a0f0c44c8d4883370e447e88795042e5f149a7927306360c6426c8937097a19eca6d40c1917a4eb44588391069635e4be380c11a36065624e8f89052609bc8d640c186f235f2054c1bd007a5b9c45d928b27de005c45e93ad116222e49b693e7069613e41c88fd103ce017435f855100ca1ceca79860d05165744054819d2b323e2424e89ed0e0e2c0c0b8813f15f60cec27f882527e657ac1818283281e0ce44a28adf1a1a243c26240a9adce22e49b694f311a622ec94593ef002e22f41c884f9275a22c40fa806515fe0e3468389fb13fe27c4434886d1fe205e40b992cd2b3e36bc0ca819b04fa1c1c9c994ef0faa36c407b81dd083e0304054460d837a00f4b7388bb25164fbc00b88bd275a22c44468391069635e427c8551077610c4acc8f89093a27b4383860f00f62c0c0b88afb0676218427f8255121a4d7434183c31a1e2b7cbf98d0c88630de46ac43bb8e760e441a58d791fa2079c10d85f7277656b4a3c84db032a04240c887672b3e06fc652860f0e0e01ec18b88b7272a12f468295eb009a070487a41bd86ae00f427c96e3117a4eb4ae881bd06ae0d2c6dd41bd9a2e60b4586403d80ba00f417981bc807b0e447e8805d00ca0d5c01e8a7b0f2a085cbe2934f210a49cc18b831b06325dc426c873901ee1ab449b8a9d0cf60b3c05e85b71e324e5c5e8892516fe2acc5ea8b33091e1d0201ecbad1aae13dc1a5895d195e0e446bc8fd100ba1df4b7388b9117a23149b688b10ffa1ed434b83bb007a005c5cc8b71155651cca238707173a183c9c98b9f06f22e141ed80f729de13a427586e90c1a1f5ca7143db819a125427b89c3138204ea01ed6e7117a22c445d891109ee15442b68f910e2260143af87a1007a07b41cc85c3086622021ddcd57069632bc4ae96e7117a22c41ab806504360eec5548bd087774eec26d83912b5a0d2c6bc8fd103ce51e408483db03222dc41dd8325063609340718ca487770cec25e92c9009a09321ccc3792dce22f445888bb122213dc2a8856d0e2260143d0875f03da10cc334439584ea45f2149c9c1093906f61bc8b8480ff1254b0f405d80ba0e5403f81e71f1a36e45d3935f117a4eb4c168d1480ff01741ca81e71f1a36e410b879507323f4454b807f037a2c2c0ce97c505060a14145821706220e647e882930436275407f81c5278a56b418b80ef252e136c03794332b9a168c98f8017059e0f6c34541bd85162ac44b7821b13aa28fc5278b7c80ff01741ca8399192a086c585405d872a0e6414988c306ae01fc24c855106960ed427c9281117222ec45e88c5111a22c49d687fd147a0674c1681bf037a50546aa89e713c627940b88cf31a723e2439f934509fe579430a86110e0e20944868d4110c214bc1e180cd0886111444c805d0d9e10c46a386f301ee560c24043b590062eda03fc34b076a230c24c94b3118a1ff445e93ad06ae33a41ca83990e1201fc36c83b1020d01fe24c94b3117a4eb445888bb251622344e88d171a0e4fbc0ce849d0e7e4d147c48cf300fe04c4c27972907751b661ca839911861264a5988bd275a23143fe83b506ae0d2c3848217063233a4be28283117e23a445888bb2516345c9f78cf30db203dc6c881f1219d1c2604082e3125d1b660f38fd1024653bc82f84db0d2e3a9436c86db0f3e418c92b894507b6347a1ddc70f0e1218441dd8d0c925f)) (q (ReplayFast.packedGroup 6 0x1ab49cd841f08523de44d393e10a5e2a1a064c3b700ca040c0648d2a820703ec02893c3041a0edc2be97a91a9603dc3088103069a063c28181050193014407d93c3041a5ea41db8d2d0afa352c07b8611118e22e44498795073e040c1b9848f171a0322082c8c7118a1ff445e88b109ee019470b947307b61c1c9cb8e3c82070edc07d8051278608342be97a91a9603dcbe2834d00ca063c2fb8b25164e2c4c58f84f7118e22e445e889311622c6c6968b1d28e6121c1bc94cb0e0e356c34b8861153a0a144ec939a81f703ec075808b17b20da207dc0fb076e15f4028820d2f52352c07b8065069a184446388bd118a22c43fe8105020638741ed8d2e820b014410683b70afa5ea46a580f701f6041407586ad2736139cb6880650c22231c45e88b10e720d340bb88c7118a1ff445e88b100ca2aa471283db1ca104161db80651b8e0edc2be8051041a5ea46a597c5153a0edc2be8051041a5ea46a580670276184446388bd116222e444984f72f8a02cc1a68c3701f603dc3ca839f00ca04145c6816502ef2aa469a4165918e23143fe88bd116213dc03283b7041a2f640288aa91c4a391c1ed94470a1a05fa09dc0510c22231c45e88b109ee0d3407d83b700ca12542478103020b386c97e8e5881f70edc028820d2f5217dc0328b25160e2c9c27b88c7069a1c4445e953d162503ae0758105076e022c2be80512f52352c07b879503ce2f6461b82172f8a0c4c84490bd03420594ac187812c1903ae03285f7076e03ac734808b00a20d346dc873f042e30dc5318cf309e21e542be97a91a960e7c0f38bd90aa2160c45e88b101f6583454b813b011e34cc18083170d061d9a09dc065076e3914075c065076e022c2be80512f52352c07b8105093217dc67984f10aa2160446287fd05ba356c5ec8c372f8a196409d80ea82cb019452089c314b504ee1f981150a1a0a143ca839f034a546cc5f8b7711c24f841ec840e81f7022c075d0bd2f89022e045860c817f1a1ca8683dc81171ecc02881a5076e15ec2a8806503ce1964286808b017e041409182590f1e1dfc2b384b71e26106407580fb2a06125406688b9117607b440a888d0e4e1c7c22183c3097205c49ff8527172a04ecaba92650ea2586209dd36d085a3734bca836c81f701440f38659011602fc12c813b01d71e3c5ca8186817f022c0f3857b020a09643c78f13083202fc2b385512a06125406688bb111a294c22340bf80a2196404582590a1a06941db80651b86079c2bd878f1e261ecc03295e52726068421284272aca0ca435c83351ab60a248ce91e1052e0a34840920d2f7203aa045c3b700ca371c028865901f6022c0829253118a1ff445e88b111724db405f81a5076e019468485f71b9a1cec7bd8dad07b603dc93b94ef0d2e52da045c08b02770edc67f40fb876e01946e385f7020a494c45d888d11724db445e84f1093602fc0458051034a0edc2b680651b8a370c5018a071b9a5fcc39d83c5078e3dec6d6813b01ee03eca77838329ca1eec293878311ae05dc0b2413b876e032646287fd0275022e0828659085e040c92988b926da022c06492790ad261d427881e7076e019450296f51b96126419840c9820a10bc081925311724db404588bd116213c409183b70aa201946e285f71b9a1cec0648dcb1ef62f049fd8dac81171ecc1db805100ca022c5338fd1069a0d6436c43318aa2160c46287fd076e03dcab280651ab60b746e542598f6608361db8065140a022a0f6c56700ca07b4b4e8448820b0edc0328a0502090596350816483db140c25d986102e20f0ca834105876e0144032866900a20edc0778659030a28ca064c4f10afa23bc34e848d01ee364c1c1874c81170edc06483b700ca373c05f808b024615f41db85f700a2041446983830e9a03dc32c81ed022a044c28181a50af630dc0c7834d0eb200ac19d83312ddd07b6b7388c50ffa1cec1db80511a5a04ee2a880651b8a370c684848f019a507c09d8277196105fe30798431ca102fe2fb83b700ca373c1db85510ada1df4082873b2dce22e445d936d122253cc12c8f91300a1c440bf81ed0f420e6421985cd1101022e03283b7017e01441068b0103ce069410a937301165c5c61b802a841b0edc2fb805100ca02fc1068b29030a3922106c679076e0144032869f041a0614593420d876e014403295bd041919e61db80651b9e01941db8051041a56f4720420d9602083433c86d9870633c234fc3b704b10dce1db83728cd32a6c580460d876e0322060c2f501810616048945b0a1a069410a9373031606141a6860c820b0edc082465980ca0edc6e0460d898a183230ac0651c8d131e26382ce8c230edc03285f71b99183601593011b3517de1ac80508aff18cc2869642899b1b048fd44c58af621247f5967487df395486243b786aa01421c2c74b29310bae04082e31cc50a4e31d92af0501068624f877082cb1a7c9e481a107de1342060c6290de102a62b487e709ba4ff203fc5010e5a0eda028c07f1ef602a49af88bd275a00f40288f6b01820e72028c07f015200f402882931ef635b203fc07f007a5fc423a835a80ff15f401e807f046602a40b2935f117a4eb40328a33305a34220b2d3611ad901fe01e816506b617dc0b280a903ce01fc01e857b073606c4a01936106163f44084810d029205149f9836b0a7a) (q (ReplayFast.packedGroup 6 0x7b46dc968301e107b61b9873f03da0da468984b516110da639f8369181212d455d433b872606eca8c873906760ed41db8bf519a636e4b0e8c8e876f33140758cc286770e4ca8c8739067636e46db8369183d03c66918c0b01e2349a19dc3930f2a5a541b9839326a20bc4a8c873906760a5c1db8d130c2e48147cc826b23710ede1b48c09076e30c219dc33b174e2e9408c854f22be2d0a075c0eb17de30141dbc54f22bd03ae2a888d1268a231c8af8707117632449c984ff2efa324c24980ea876b2d9c5a08b692c3a2d621ccc2f107650a5e9a88393052e18ca1b9ce0d1c06046461643698aa203c42c741eda6a22e940f6855116890cee5aa8be117ce15444014335ae9e2faa16ed52b13d90966656965c82ff05fc1ef804d041905fe07684c70bc2083200fc01f139104661aa80f186960d5c08c817f01e20d2c064857d02ee06ee17983930f2a269cb4a95192abe3f4454483b309d6139c3a9874f0ed208aca718253059e05140a7908c82ff0d2c1ab811901e20d2c17981d9019215f49db838302fe08ac1d9417f812e07649db838316f203dc7e8947102e20bcc0028357078205fc3ca8d850f8601fc1d987350cf6094c43084d9097a0b3c38c968482ff15440ec93b701920cbcaef88bd275a22c445c936d09f2025c24f81bb02fe36fa0ddc1bb29e61cec34b94570ecd05fe7098ddd0277065427f967481e30d2c2a8817f06ae0b7412c9471027605c40788b0285bb15440f6c33b16e104ee2a8825900f613e41ab857d019205fc115834b03b2025c2a893b72bbe2de412c9471070622f407b817111624eb409d8795151207b40838d0b2e4e0a5c20883bd07ae0cc42db812b15bd07b63ca969506ae020458681ed07de0afc71941ed8f2a5a540ca8afe8277154412c84f901920cbc0f680811af60a8c09d40f18afa032411580972e4e03c41f741879f921e7c7e2417f869607640bf83570696154416e807b04b20cd41bc8186866b0d5c2a8807b04b205dc04b83351a160cee5d48b9922be2e9a19ac795151213fc043808d052e2534198cfd12bdd0b761a5835702320d2c1ab8fd1012e154417882dd02ee1e5454483312d2a18cc68588b706460c9418b825106ce4fcc15c89dd2ad24e54ba884d709b613bc5d1807901ee53345d484cf033e0a8c6dc433189fe5464ab1829789fe0d5c77285a314f2273414b42dd85e20d2c1ab85510afa2de412c828901ee18cc685815b01ce0b741308df709061ef4917827723fd0b7645b831707e20d9a144c005012e127c27f967505e20d5ca388171051254642738753082a0a5e772932310c10a262a895df117a4eb445881d9276e13e4064832f03da06546dc96cd1b7d096627c81991022577a0bfc383072605fa106c2c7059e0a14345417fa76e05de8aa8bac82cb1c8c7b3410588b62e3c22e40fb89263474aa394b281d722340b884bd0786397203fc681216a01fc3788d81079e5e2204bc01709e215440b285830206025c082817f2f5a0d545d640978696005c278855102ca160c45c810301f6048c9b4809703b253f44fe8db1027e125406697151b6641d4078936b2faa14bc80d8dae812f040c07d85510192059404b9369002e13c42c188bd1162048c2be83552b3e08ac383936b194e582a04bc10306ae5eb4709834b002e13c42a8858311720d5c04b94fd1b75025e1ab80ea8037006c04b410386aa040c00b925309e205940bf8bab0aa2005c278816524a60d2c45e88b102fe08340bb83930f2a2ea42368aa882ef13c40bb8caf155108369a88bad28c62e620c3c5a1172105fe45e93ad1176205445c8b3103b205ec0cc94d12f9a5fda081c01706960d5c0818551002e13c4064858311764a2c5ae93ef01d505de5da946317d9059600b8357030e0d541a5816524a622ec45e928b275a0834bd68b0d02fe05da106caff24a622f49d684f10aa2518ca948ab6830f03ec1ab8029002e061c92988bd116208349a783550e72573c5d48aa9175508361aa820d030e00a400b9253117a4eb445d928b069609645d6817b27de27b471d4259a4a622ec94584f122ea36f49f78b98841b061c00b84f1069607b670981bba2ea36ea0c3c02906aa03ac00b80c90696040c38889bf16b905fea948aaa82ef2ab49f78b1682cb03240b28ad882d30d54115416581922a9c0bd935f117a0d2c9d689ed15a503ee1aa80fa823303242be8379298d03ee1ab80fb0696005c0b29253117a4eb445884f102d2573c08c8be91b725eb4a39871117cd04662a881190e7e457c5548b832f5a0ed208cc1772f5a2dcc5db8617023105de6948bb882d305a40cf95cd175105a692988bd275a13c46818bb482cb0d541a58017019215440bf818702ca05dcbd681030aa21cfc064940b02d1061e67c8cfd16d25eb495a8cfa82ff032466c8cd516be5eb40bd980519ad05de8af8c9e82cb03240b240fb86ae04141aa834b002e13c48ba8db909e245d46dd89fb13fe03ec5cc410586aa04120b4d15f16b1041600b834b01920412081c0c902050596ae98b6a827736e4a318b38820b2d740bd88d1196d040e6038b6d11a2335a07dd253117a4eb445d928b102a22e459881d909e205ec4df819929a25fdc25689ed30ba1c2c0dd980701425db401c87e510a21f2c183816881d7331c064c05101f6140c07583b72786063c1068bd90192) (ReplayFast.packedGroup 6 0xb6208cd49d0d02158423040f1837602d40838225052e005c078832f038a04640bd8d4d13a6326a08ccb7f170660345c040f1820e02d41128297002e06ec1d883ad027606fc078808102f604640bf8ff50392433a0bfc2e3198a58e47984119a93a158404d8633023222dc0bf8fb681e302d41128297002e0ec419d80f106d20d44426825b109216dcb65436986460c94a9d892886a346b48be978304d23fd490282352a225e02078c22507620eb4a4e8561013618cc08c8ff5072a03c219dcaf5174d06fe09d8b452862020427a81bf18621f8c4838c2f28362aa209dcaab02762aea14bc90b016904ee0bd84f5027650d44038b31162255f457f413b82762b5a08cc317258e367408c8366837702d40838225075a3f441d887952a321f14b4a8025151213643a9874f052e06ec4d392711b0a1a94a718253059e29dc05e97312a22005c19d8b711e62326c64e8af9191d0cee34188b72d02443c19d835102f602047d88fb504ca3eca1a8cbab17521c446a2433b955e3cc45698adb27a62b620ddc297020e0eb4a8c873909b202d411283b124e206ec56f8b711ac60cec64d940b19390cee0cc81d91ace34fca058d40852f041c1d695190e9e1d4c27384d9016a1e5401296950f8a3f441d88297134e49c46c286a529c6094c16784c72a22013419d840f18190cee45b968118450a5e6048107075a0ec405a81bb8f2a1f14a8c87532d2a1d3c27384d9004a3f442c589550a5e14cc9f995eb05b20c5c94b847f2d0e286445b410786ae02d40838323064a1a5400b92b3258e33d2083c355016a041c1d581bb052d0cd608b924b02550a5e34a801707260e0c14b96dd04e10a5e1c196dd03890a260e28271991a35345b841c58f26305a083c0b506aa0ecc0838271038a0c640bf93f30c6a5eca138c31705660d9a0e2c0b50d2a005c0e2825b001e1a5412e830d0b4609c496f8cf484e3096c007869504ba0c342d1949d07ce33d20e2c1bb076638cc08341bb816a4acc3ec4195a7c254620bfc25d04b6098430491eb00ea4a7a0b4c177175504ee56e8adb113e2b6208cc2bb0572118a081cc6d1912197c64540ff84e209dc8cb40eba0fe1e7c84140b586ae0d2c07f8e0701fe03ac08c80b505e60ec417881071b6e3814701966f161102d607f8db701fe344c07580b5020603fc3a28119072235e47ae8fd1027e3814a0580170276086ca3c825101c60644126413b827e3f440f38b09010237547cc8fe309fe183c38382a3116e35c411a9659128904667ae8ba4816b03fc05a8e08820730ac07fc0ff01d603246188351072203247ae810305e60ec417881072b5a03dc5a281191b720bac55e41198a9e2aecba58c2c820703246048f5d072203241a88b45183e13e4b7188bd275a0324c16887d157503fe07580c9186203ac06483911eba03fc17983b105e2041cad680f7168a2aec1758c2c81ff03ac0648c2f01d603241a580ff09f25b8c45e93ad11620e446bc8c09032a307a07fc0c91eba2d12075c0b501d605a461580eb86ae0d5405a817f06960d5405a80eb1c2a332419a8b8b1b7903ae1a5800501d6040c24f835502322d7427c935f117a22c49d680ff05e2331c09d8cb681ff4d7c45e93ad01fd03ae1aa80b501d60d445f98c33183e34f45a240eb816a0d540754169869605a209dc13b197503ae1a58bf3186603ac5a98d3d187d066e60b8b4317de34f4605417f86960cbc78b416999860e8470440ff95a260b465b40eb9716307a05ac3930f2a4d4405a8025285a05a40f38217038a05fcbff8a9706360c6418b80eb03360a5c07f4169872654643a7875309ce13643ca87c5285a02d47e893512d2a03ac0b482f1076608840dd829705460cec45b8d4f193635546098b7f0512342a19dc149029e0b1c16783c1252e411423f852f1e510a8e1918325062e5c820b4c39305460bcc0b483b2854702d4a16835504563b5c1c983b326a203ac14b87952d2a30bc8a4910904d243dc19182bf07dd05fe6a780c9182503ae05a9351017f02fc7024025804a03aa077c26d1f7503ae00c801100420cc205fc097185d02d61c987950af203ac00b80ef1eba079c23a81c50f8a546484284df0e7202d405f86810de2183c0bf8c2b174a51ec70340bf81de079c1c9951909be1e543e280eb0af2421405a89610e72139c26c97ff042e11d47ae831706322a2454b81c52f8a005c85e811527fa152419d80bf054622dc5bd8c1128163542151c7d90546289a05fd3510f2a0e4cb458ee5017e0cc219dc0c924a622f44588aa91b162d52151c92b0819083687581ed995609cc1388fc2834330f463f8b4f2cde2b120bfc01709e6025c92988bd1162511c3b08711188103be075801707260d541a581bb01de546439c817f1b72380c00b8097190e4ad45a8417f82fe2e9470386f9185505fe2a582a281df005c68980971686302c95a8c1481d70e4c3ca80eb042e2a2418d8319062e03bc0e2951909b212f40cd97c505061e540f390bd034205fa0e2c3b112c103fe45b87d909fe5c9c0bf84bc81df5f1414283931fa2086c53d82f101fe4eec0e280ef0d6e136c0d785a3272e4c7c10640eba85a0d5407540f1a2920ec490240eb83760cec115829701e203ac6dc9683191d03ae39f83b501d6067467b8c0315ae3264ac9935e81d71cfc1da80eb192e59bc56a40f18456)))) (q (q (ReplayFast.packedGroup 6 0x30641ec983b00ca531c6ad4197833e0e2c0cb43d998320194bb443c7844e4f2a1e2c0c919410f06b5892a3123e1c1c9d696ad262906060c08f82866b0b4419a833a851f0a3c15391de877b0ef48cd829d22d90ef614a82ad23bd0ede726806518d10ed624684931bbd0e8652f80c913150e6603b884a872b09045c4438fa00a099c8dc43859e6a3e1c13a8ebc86e75dbc90692410da648da1b4cbb31a110d8e1a891f724021b0c901435186a21b34363920686a313348fc433b9e721b2c368923a866b1b243699230865f2ba47ff43159f4a411c13a907885e70a7484842d785ae30b2178c86b051e3c2a176c2b124150bae81482a120450b669b694c3185d0abe05995a30ca2151a151c3632b46135214bc0cb209d0a2687a9329194509c6158923484b74aec4b24259b036409a127d0f7229a0abc81a424da5162054bfb96c5095908de0ec952f270908ae6d196e2817f18d429780be8443242c4ad420d8ace5a320f6c78d2bd9077e39d873f1b7d06f67cb8f7109523c22015d29325e200ac1b5831505b106ee2858384834351ccab694aa83374cdca88419783b21cec3be926882ef19cc92d93ab2ea905a644a8c0c817f29bcab040b5912a308a01ec4f70c2e5144437402db01a30c2002c34b0009007e8da826f245d00160028355003e02d43c797ad0e660c6c00b95b3065e09c4604400586ae02d4002846f016a001400f831b064a1c84178802d2aca00a4178878f2f5a0ecc9f98d9d06ce2a2486889bb046e0af401e80be81ff42040f890de817f05fc424815a804b32ac0f68fb904ee43ba00fc355016a00949d285670ac61ea41d6838f07220014bd6801f017e0c5c15d8d7e817f005c1c782f1017e2134767825b05da47ac1f4820c817f0bc4787402586960d5c012409d88fe12041fc9330804b02d401287a9274a57ac15d93f30ace3a0400280292f5a26ec113822104363f443c785f115120c4c18c925b003e005c4dd822705e2027401ec84d029200f431989272e9a1ef204ec17f1d9e096c0079557125203fc0e4403d811a021c19840258732001200fcd1303be066a002c0b5000a0eac179956503760c6c39883671dda4342002c35706960d5400280b50f1e007c2b193a5279e0c9c18d8325002e00941d686350fb25b748628c0d02f62dd2012c6b313b65eb42b18f112aca1e3c6ce836706d60af429f8025065e302486981f120cd00960128df7109a3b3c42482612cea12142828b2d245e47fc13b8ffe804b5164b96401f803e02d43c78c09279e077a00fc34b003e0c94012802d875a3c3c42696dc804b007c18d80b50e661c1c1ab834b06aa1e3cbd693f306d6522c0f38017017e068404b8ba502f60964661401f86ae0d2c1aa8005016a1e3c2f893a50f524f3c296801f109a3b3c12d9675001e5ce4288401f816a007c3d483ad02d20c5c787401f816a1e3c9e780b50f1e007c0f3836b062e0c641a58d7906aa005c9b587a9052e009401e8b0905c6380a012c2891859007e05a878f004a3f442f8835706960d5400297ad045628540168e7d003e05dc6ce836705760af41959405013a09746fb884d1d9e212403a8609090207b4b3987bd21d9027624f972d09fe0fdcc3081bd2d0e065c04e41bd845606f40958a912a7211fc4d8849711f106f65868aff16122c445c58ad082ef159c18c831725c612fc5e5972d14fa06f2016c01706aa08ac05a878f0be20d5c3cd828b074a05dc93793f306320c5c16784c7009a00b487580bf06fa219495b824f0e26175489a4177816a0d541158a152f5a005c3c780250be20d5c1a5879b05160e9434282eb06ce0db4c2a83170a8609342db83e92a2203b412d811721d600b40bb80bf06fa120443282a3256e025c1278b090e263142175c0b50d0a0d541158a150f1e2a2401285f106ae0d2c15d82bd049a064c8f58043066a2aec04b8b08849b005c115824d109a3b3c12d8a0f0419093600b822b049a02fc0d0cabb168a0684a189492838b42dc13690be82ff07140bf97830a690a8e5a28c2b157630b406d82ea852f05fc456892885130b8c55d41df812e344a0ddd3a522e21ea20cbc197116d05de16382c90b6e3bf4a4488b682d335fc15d8f0e81e313cc4a140b581e211cc05a410786960cba078c357069602d407898c1002e041c1788227279605a40bb8e15037633220dfc50525d906ee65f8d4c82ef05dc0dd928d198d06ee0cc8d4d1eca0e2c6dd417782ee336457c8d0082ef06647b28e1282d330c46198bf33182005c617877d0e224d8c60f41078696041c1aa8b5c820f041c09dc3551755041e05a80f105e2089c9e5985706aa05da078c34b06ae02d4083822507620eb40dd80f1065e0a2400b84fd0abe5f0c151927127b229dc04d881f16e204ec8f68ff90262419a09dcaed15de2b34a878ae081e302d46b180f1037602d4083822507620eb4253811902d206fc1918325062e54ec9f993d9013604ec04081c9a01a3fec2548fb6837f05a405a8107076206ec07884a7075a06fc09d8081038a37dc76786ee838b05fc7ed82651fd104ee55d8ad103320714872813b2da907160cc8b351eca2c320b4c0b5020e08940dd8b5d02d22d120dfc3b1023208941d687d9046a5a1ca888505027649f416382cf0dde0a145108af282ff3fd4bc1917c82773f449ec81df0c3e189429993f30626) (q (ReplayFast.packedGroup 6 0x24b6496892f80ca2492496c3ef184124ae11e810d0dd204242fc8053102a117c08481c1063924961ba8c309223116418e44a58af612943acc23d0bf21ba43ac485f8a8214c4025875980a61172267c5f9078b0c8c18b94b08343247c42f8758812f30b409c81a10116331409c8355027206840028379012e0d2c6dc83c51a7a2e2c5f3938b17c90f1609c81a1000a0de42a88097069636e45f48e9f2bbe159c9c588bd1d3a209427f8e8482ef05dc1e2428b8516133a487c28b25e511c61458470855f0a2c157425b8516096a151c28b054504fe09f83c4872b0e541e2428985160a22015c02b07891d5e3ab83c4823304641e2490d95060f1203fc07f0789131e26383c4818303041e2433186620f12002c00507890e36145838c92130a2c6b248ff8516297247cc28b148523ce1458a0091c30a2c75548d785163b6a468c28b138d233e14589ee91870a2c9c448ad85165412024c28b009106e60dc83c4913f5a741e2489994ee0f12289c51307891c2638483c481fb03f41e2489592ae0f120e0c28b03810b9e14582e6910323cc1e2487d85163baa437cb8707891dae145876a90db0a2c4d2480f8516203a435c28b17ad21a61459390902f205c1e24865851629ca42ac28b13411ace35983c4903f0a2cbad4815a16a0f12408c28b2f8d200e14592d68d1f0a2c34747fdaaca0f123f2c28b2b451f864b183c48fb3253c1e247d5ad1e0f12304c60907891f2e9b583c48f8b0a2c75947c385163b7a3dbc28b29d51e8614592b08f270a2cab3478d851657623c0cda707891dfe145933485af0a2c16b46518516194205fc0bf078919d633a83c4858b0b141e242c185820f12128c25107890ae615c83c4857f0afc1e242c385860f1215ec2bd078903a607483c485770aec1e242b385660f1215bc2b707890ad615a83c4850b0a141e240e181c20f1212ac28b04a90be614582f885f70a2c17d42fd85160bf2337c66f07890bd617a83c48d031a041e2469185161a42349c28b0d2503ce14580f2859f0b3c1e246878d0e0f12342c685078919ee33d83c484a7094c1e242c7858e0f12346c28b0d19037606e83c481c7038c1e2428385060f12344c68907891dc6aee84ae82ef1e2c3d181768ecb06c4b6441ed83da0f123afcc7900ca397a1c5d28b1981039e07383c4834330b470184df03423dbc70641a19c1a512c48589db274e0d2c1ce87071b724e8c5f48b6917ca07641c59653034105de34281768eb30e1cac3451faf6a17e225ec323064a12f2268c0170993132415282a720d641f4254901e89970014b148005064a00443d481c1062e0c946bf44c99b3e0ac426443778c9e02d2106c20d00520014c25420d8052381a0b9c1d9033213ec39d857107160ddca7e93dd2b42360c28f87850f0623ec0b984d10ec61d9c2e284ca827f04fc10641ed827e07b21cac13f072905de09f8176805704fc0154757827e5e3a3a8c13f2c19065609f8194830b04fc0c24331827e0cc2397c13f0e5d18be09f862e8e9f04fc4d7474d827e26d23a3c13f13951d0609f945c8e6304fc4c44727827e584a234c13f08d11c7e09f89448e3304fc81c4713827e28b2123c13f048d1c2e09f8a288e1304fc3a346f3827e1f82374c13f142d1b6609f94f08d8704fc9d5418d827e063235bc13f1b0916a609f85a88d6704fca7146a3827e2d8a350c13f1a6d1a7e09f954c8d0704fcb5d467f827e50ca33cc13f2f4519ce09f95c28cd304fcb404663827e5c8a32cc13f2781184609f971a8c1b04fcb764609827e59da2fbc13f121117c609f8d748b9b04fc97845bf827e560a2d0c13f0f19163e09f937e8b0704fc9f44581827e4d2229ac13f27c10b5e09f88fe82d304fc949413b827e4a5205fc13f24b502d609f85be805300a417b80b5112a375a05ac89500520bdc11380b5269a04ec96540b580520bdc1138005016a502434840b5912a00a417b80bf0d7202d400283c505ae18cc0b4856106f23c8c2c0923b055a0a7429a45818b0234e229ad19523b64aecad1810482d302d444a802905ee02fc35c8227000a05a41e242d7816a225401482f7017e1ae41138005078a3cf40b4c3791e46452c3318e76817f00a417b98c1044e53540b494a1017d05a600282272e1202d401683c48277342c30b8dd8805b0de46ed4029827630cc1ab813b02d2225409d98c1002e089c16b802907660e0c0168c2e88df3184c068c6285af04ec29a82270c66448c09d800505ae0f1209dc46f09be04ec26f98c1002e089c1d983831a9a0e4466445818c2e3a1a2b6c5551e91152e0028f69078914d63b28c608a230014ae24503827e332a26fc00506f20f1226ac00522ca0f12267d2b1018d133666e806517f507de0fb8757000a019435144b9919e390a101c13f09da25441019288852324a425a8291096f420c4f0906c896b478c86484a923a1123e67a801688db11b482382b1233511b6156846c88eb43dc14a911888e7001412783c488db0aac83f44638cfe0f12230c4f707123cfa225c065134511260328980888703b4063443380ca261a216c241047a112c6d283c485930b2465183c4884f168cafd441f8a6257221efc13f048227e21eec24d10390f6e3be875487b30ab48be42cd872257aa165c9c505960f12147c28f23920a7490540c7859a031c1e2cc1900ca356c1ab8c19078a) (ReplayFast.packedGroup 6 0x7f63f681150bcd04160c087e510da135c082814d0b2504160c080b30f1903d64858181016603d43db81c10dcd03d617a80f505761bc207ac0ab022a090414280f50b260bd416787ed0446041438486ef0ef21aac2c7410585ea1e042f340f581560bd40c081050fda04541e080f70aea1afc26984ef0a0e14240fe81490b121bbc23c85b123da461c90c90671fce03d490b41fd80ca0e940b0859d00f6314c0cc926d03f9041608280ab03024b241f082f506860b3c27e96c087c34b240598a47038243d42d2814d0d2a0f821a1c105259202ac3f68115074a090417a82cf0cf65b045228a9f09f61c8c3598343063636721a1c3a3068615da27dd6250e461aca082c181021e02ac0598115074a09042148a47020a0524959410585ea10a428287ed28325aac2ed86690c3e041402982cf1dfa10da082c02b0b760e8a055c181022a02ac082850507e65aac026949d2c125af40a28694820b060408a83a509f615842118105009a148494d86110c3208a2308c115084615843f683c100ca0e942ba93b509a616c44b5911c8a43051407387b723cd13ee0c0811501664c340a294d500ca0e9462987eb18c10bbe03282ef184a2aecb038b4488df066427d852128cd04be0978fa8878301945e98c32830306041f98bb085b330d4237806507520b64438418188fe14bc0c0858a85df01945f98c33186230bc1e082ee830311fc29794d3030204543f684fd0a12179e03282ef168916763d88b4085df01946178c31186630a4bb08bf28303510c1f684d70ed633aa08ac11528865c2426984d7030211fc2a087e50fb106062b1857504020abc6754115a36201943f6811529aa08641778207030228c42ce8c35070e0d3c60f459d80ca2d2404d8d111ff10bbe08a94d30a5e49d45d841818c520fcc53f9418822b1fb45ee81150a1208640d281670b1a1a5429994a717c60e0c10c8065048251ac1ae8c2900ca60346218fa702e21cbc632411580ca30bc5ee87ed022a06040328c291866307c1c3980c830301942af84fd18662d140c08c1e822b1fb4120940301660454177867306fb1cd438542ef8736019452c82ef01e21a5c1858d9d2ac2308a177d403022a0e6c0f3806504822d5c1778171071a0c2c3cc828527e636741ef86112c4a094496c832b06fa17642f2926518c911be0328c62845711bc632408b811608aa2a7c30b06b50bae2a782a505d5153e17582ab21cd140e87a82892676013435d44a58c92175c349445984521c8cbe74419a432485c7fc8b2b20cd0fe67dd8fbf04ca3ee21f6c4830902135cae3428182960c0213dc83f10a209ec18380090b3a0a021bfc5cd06dd0dde1bb8ee91ffd0df626c96e8855340d48a682a922550dde7748c1a86c717ec1bb41c38bb6070a19dd02d055643b219acdd11b5a32e448b8dce863f14d4bae424b8af61d9207ac135006e175421d824b01ea20bc03287f300050c266f08b07092a122c747412f825e04a47cf408b825a022a115d013026e2fc2109caeb249908361068b21092e380a106c49509262c8a0ffc4b900ca07fa0f2c419121906be0328c42824b01945ab40ff8cd61d0206fc3eb296902a61bf806506f9022e7749013024a415a028c06900a2022c08884230fce565c9cc84e907f2027435a80df0c86192c25285330aca082c963845f01ce054c147408b80a201a435c405180a2627c0348097035e01940458e6703ca02a41bc80e701fe0ca4924879f248a202c160920c83cb1a5c34e8e291cad06be0348097035e1a5c71487c88363178c48741af9866014461080a90efa01a404b989f047a079c0d784e9034a06c43f38c2b0a9e2d146138c1f09f212345ef41af812e0c241098215041603dc08886b9041a06bc0f29236835f53740d792368427025c10988b90455084e3be936d0f720e0c10980f702220fb46134309b13e30aa106c8ef030a3162054d89f015201444958c30815302a42b4878f03ce33b418f87aa840b3b841528f5881531ff42b480690fca1e3c0f38f5101521ae43d587ad06522e3c04b8f931e123b840f887c880a360a41028069041a0d5402886b90436025c3e4914e840b086c034811108461f9cacb809d03c6037c3ac84e91ddd07fe62e81e5891a31620dcc6dd2a8e0c220d7c48d18dd06ae33f820a80ff0d8c19a86cf067501a603482f5102a06ac03f92c6835701a407382f5102a06e40ad83cf10dd01a603481ab0cfa06e422c856911ee095420f87a6835715a433e88f708be107c2f387ae80d301a447b81ab035e5ee44d48a2e835f01a417b81b911ee117c4218159043a24420d5c06911ee06e411e81af0356140c374893716de210c42f815903fe08141b64069837208f4496821b03c605740af806903c924b6c4f891083cb06e422c820b11ee24dc51740df81be0794988406980d21ba2488c4cf18620dd461044cf86f224aa22cc04b008a056a0dcc109099e1a040e081b908b2053448844598372133c22c86810bc615a449b88e1009e357c49644cf899e24f40a2893f91ee117a49ec4cf11ee133c22f81470dda1edc178492b80ca032473244cf8212043411e881500a6133a0dcc92b127a24342a08a890f32081c0c4886f037124f64958013126e23dc12a845f0bba051c37849378bc60954340492b8212043411e85f90dd2013c029881508be19f449582f7029a))) (q (ReplayFast.packedGroup 6 0x51645ee406180ca2aec0308507307a162c0ba80ab0a6614c43d983a51d5105d60328c230f66141ca25890b00ca00b4492862905ea0304377866f0d7a1814392897280c301940308a3118a65e2c611406182ea2f8c030838900ca242c6d081e128b22d220f0c0650f661e1a0bacbe307120e940b981750abe4f64667417580ca2b24c068b0682e7516466740618e760e249ea88fb277e183c0cc88072be205cc03d97e105a2242c4d6857100ca1bbc34b97d7123e248c411846f2e7a519c1f583b900c20784a08898f02ea316a0b9c19907124f5499c40fda1ea0b3a06bc5311ab900b611780d73102088407e802d164a2cec26f8ac6805b03f4016822f0402035c0b9877d03ca2afc6b1821f0e222ae49b1834b1579079606b80fd040208bc0168173251a358c580417381fa00b4117820101ae08844a48ac9164e087c56d817306962c5a07ec561294a08841178dcf01fa0b642b0802d045e08040db988112162f44115855509361df42b893ef03b20de445081e5111108ae2b094a5045e308207ec22f040206dcc4080fd17a21584a529899045e32e207ec561294a08bc1108dcf094e0b642b094a5005a08bc100857501fa5ddc10e81e704564ed426984db24b252fc1c182af053215b207ed28d17ed00b611780d7005a1584c40824701fa2cf4a528e6c848f035c016856104422cfca528de481fb08bc10081b701ae00b4c408247000a315459480fd102a087428c81991eca2f441e78e48848f08bc0168561048e035c01683791595091ea52837918a908be110806518620dd406b8a31005a620411080fd043a035c21782ee840308bc1a18200845f035c2b08221000a4074b9a8aa506f22ad2100c0d71736581c51940d7a8126204117821f311a035ca01835a83fb064c195411984d23f8206bc22f02466204110802d043e623406b86810546091c07481192536081c10085610aea242c2c5949d09a607f41f086e7251e0ddc38b85ab06ce0c443a843778d7a0c341bb43e1845e087cc408221311a52740fe890b221e0dde0c08336823300b406b890b02310a8ea868a26848f035c117820711026204117821f311a153c6ce41fd824607f40328d6081af048c11780d70f260804103890b0ac2162ca4e954b0a823674151836c81af08bc10080d70227048c8e040d7921608bc08984232c4a048c2b08377002a035c40788ad009a091c25193fd0e061bf419540d788461584a48845d03820f4c9638da50dc2035a1bbc4230ac21e4ca4e954a843f087ca0443378c2a318a117c221045e158419b422f824608bc2b0858b0a1250240028228845f52741bc8c22805b49c4a048509045e00b41d2822924e21364a8d4343a4e214245e6402d8ac24f641108377005a49c411784d90ac20014a8d834286ef30841b8d27109b24d3a117c561294a08bc610890b310249c4284822f17a215849ec822b0b22529426c822106f22f1c67395190706353216cd881045e1584a528dcc845f15849ec890b04560dd41108bdc8457205496387e083fb0dc45dd4197832e3c9c1538f2e832f0a841568f52830340343cf9008822b001410f87e5022a164a097c47d0906081c6ce401b803615841a18423000a49c408ac4d710d9006e00d80f1015604540978d531b9904be07880ab1b810456078859f0156373c00d80f101561fb46e88cb91842065cab5401b815603c4114801b022a0d0c2c981178a5e498a08ac0b32d0e50646e0410589ae164a078c01b000a1f9443684d707f6164ca2189790902193c1d880f081eb4cec23640f1a6761bc434985e322c9006e00d80050fca21b426b83fb288625e4240864f0dc603d42ee82e68037006c37183ed068602cc29790b88037167c3f6801b01ea03c4059946d098e3bf426040f181e20f8423f40f181561fb46e880ab0036167c07a8115113232e46e380ab0b3e0fcc1f6869709ae164c1148e47184203c43be80ab08420d340828e22822b1fb477e83ec81eb1294281401b8b3e02acb1b801b0fca1f1443683fb12f2022c5938379157d006e07a8241022a0114082801b24fa18c200dd27700360efa08ad6370156022c5804105a9aa0d64114408b81163ffc1bb812e81eb02cc08b807329f251b4b4382bb0bba090407a810506c61bb2082c5dd0b5e1e5c398884e81eb141433492ed08b21a52055c3a5022a041407a8343015607f40c081150166041407a811700e653e4523946d2d0e14bcbaf86e3098e2484b558bb0815707f40c081150166041407a811700e653e4523946d2d0e02ac3f683c10aea0904a0c822b0a5a14bc2af962507c608bc28386f10e8e0acc351858f0bd508bea0c83a50b3e01941178c61074a3344032817d18c508bea0c86f1045e1062115c1810166045408280f52d0e50640fe811700e653e452383a50b3e51b43f694d305b2131c1e0899704550b66a6981810166045408280f52d0e50641d2859f0fda0b62115c0650456316a16cc2d107820b620fec1810166045408280f5022e01cca7c8a472de60e94b4382b7057607f4260d0b907c314bc1a1c58b09824fb20fec0650fda3bf4a0c88b71819041605581810166158421188810382524207ac10505ea03d448582411b420d0c0fe86230c3a1a8c1f086490d6611e62c787d687c3534c29886230482187405582cf0dda193c39883628687118c3ec874f0dd9) (q (ReplayFast.packedGroup 6 0xa8c1138337a89635ba113d03f031a0a8c28394d50b16089c0aa814d02a614bc2989541066e538473f84270ee60c94a0880c705f60fd41ca4337a9aa055448585070b1614c499e94d5044e0634151832506b21dcc1c1850724e2131c0328c5f00ca315c0328337181a197c4a044c7988a2eec28497f119a10636283859329a614c4aa084d5267a0eac1c186a72696157c29784c70a0e0a8c9c192711ade1d24111814d02a6087427d8627031a5384063953b0646140c61084e5173614846f08d4d09991486284885719be169c24492228a1335346e3450380ca2d2a27dc7d109f601944c28c5689f731145dd8e411a9a334226ac74909aa5d72272cce5174e35343af44d58d4e141c151938324e235bc26a82c913ae4f6426fc31701ad135635385fb08860a8c3a484d513ae1774331818d0d41135628384d513364cf226ac6a70886141c1519383098e49c46b780fd09aa189c05e822b07060d741cf8da10b160cac2a48171176233445dd8237188913562fd87490d421cf40c644d38c9e190c16444c789a6131c35382a30a0e1e5499e954125ea275c07e82c9015e0d74938924b0655134e15184cb899614c4515929c89974c0c99e44c78d4e110c15186270d424c0c3a482a30d4e189c31084430cc61a8438c818d0a0e4e0ca4e8d6f0592131c18b80d72539131e35384430c4e1a841d683592fe208a2221c2a30a0e08f412084c7293a3a446b780c70592110c0a992b28887090411e8015004635bc22144c786ae112452a44c19b5601943bd42a38e92141c3ca87430d521a94151858b0a662e542c785810d4d12965928065158d128e0a982fe837b06f415f8317009609542d2853f0a7a1f4c1b741bd8a7e14f41918317064a06f45b7836e837b14fc24f81bd258e14f425182b306dd11e652b9824837b06f422dc53f0a7a0c5c47b836f05720aec53441bd86460c940de845b062e14fc29e836e88b7116c1f841bd89ba134c20781bd0a7e178c022853d062e095415d836e837b116c29e849f0a5a1ebc2518005037a019423c84c10f3e39847288a6b0949130676c81f11e0506f622d853d0a5a1ebc24f81bd1bc231ec7c784c1087e1e7c7b644c18f3e3b72251c53d0a5a1ebc25184c711b613041588edc898f127c63d83751779128e29e852d0f5e127c23c84c1002e128a260c8db0562129676084a91da5128e24f8065201d11e678381f11db911be61682e11841119e6078bbc88b714ec26e852d09a6116c22e840f081a1f1416243bb802e2efc0328b4c875f124c24c8ac2819f033c5604221875e0c7205cc0b907620014233822106390e9677088f28443088432480050bc6132c349422181720ec411042a19e663cd42a3422188ce13520c9cecd05423b1a05cc46f000a02e432486930bc6119cb1740b986aa02e4002846f0c9258ac2f085df1502119c0e08f6b0022008400b8193074902e6237864908ce00141108677002202e405b8471070211e43d187a50776151a23cc46f0c92088405b80110cee11c4233800508f20eaca2693a51ed60c647ef83a5002d11e623786490442004433b847108ce0bac002447184aa0012237c00508ce606481a4467971e0014233933b05ee26a4415446788ce00144d48f6288cf001434883ab171e0d9caf5831b274911667a782951e65108699d800488333c6c1568f0c87c7428484e86c721350f868c282ab20c90f76332901e87773c341558ec4874b43ac155865a85e7132c4ee42cda2220a54876429da1de0aac8174291a1da0ab489d422589ae136c03c411da13e0ab408e421184220a7415691668423475414a918c823b0bcc84f404f8bc6013c12a4115b02e444c8178295135243ba078c7e50b61032e11280cb00520bdc9e540cb81962aec112800525665c2406583791669032e11280cb0246572c1d580f1059a36a49dd40f1822a0842065c355005a0014091933b074a089434a875b019603c49f682910a6214cc1d5836c819708949598123013600b4002933b309e047406d80cb1f390476091811d1f590e961128695005a0c943ad80052e12595c1d283bb0a22093a1ddc005018e0b2417b933a874b11c4af34225805a0014113933b076208941929164844b1d6c1128227005a001499d83b10776459400283a504b62f44a9d84cb064613241e3c6490bc61a4a12dc00509fa157c12d43bb805a05d416585e3064a0a442af93d9153d0a460ba8005074a2f44a9d832305210ee614e907e842308449dd806f15390bb6176906086ef3ef414a8fb886c707641ee9384869709d47994343870e3d1a177d14d055a43da16cc02d26750b3e2a69796855f500c1dd9360854716f423c40db8246036a14cc3c11841091e4678004807f00fcb81422f84820d8a115c3c7005108865238004843f1d34393420189ca1bca0f2c7c9012d05d618e82c681572ec403281e5184e0e940308123256605d411493d90a6614c429780ab24ea081c1b6417586b205d4959821903ca01941008c6f18e65c1c5fe420182ea4acc10c877d27b214bc03081230f6601941d29561078225ac34b893a83cb4acc030802d03ca086403284670246036c08e820121590796016806127b205d41d28123256608a40f28065043e0e6c60f877d024601941d2896b0ea9087e03292190403122c61241e580ca0e0c1c38931183d07861d391fe82eb) (ReplayFast.packedGroup 6 0xa418b80790a82150c123836e80f301e40148017062e001447b8b6f01ae117203cc029002e24fc002404b809600a400b83171b3a4fcc00288f708b9012e014800511ee0c5c9f9804b06460c94ab4848e80970ec405c8029002e0c5c1d983250759005e0148005002e02bc52385a50095005e00b800500f2155417f8079935200a60148017000a0a7417b80e507261e54bd6951924e650b4c138fd109b213ac273875301da20cc0a8814706da01e42a181e90b9a586c374804d1412103c3de821081db005c17b800501da031c1b695eb0c86150c43240ed802e0bdc00287a11d7e4a5a072c00501da041c05c80e5171e05ca083c017053a0bdc04b80050b3e054c878889708ed03b600b829d000a03b41c8821b2b5a051c08482590382093a076c381002e0a7417b800506ae0eac1d882ef21ee3c7c8998475020e24241558a51171e221c26a4029802e03b4014429d8a960a9c00242259ed20a9a00bc29d0762005c0029165053a0ec400b8005054e2e3c112429d853a0f6400b800505fa0baa14ec225000a0bcc0e0881f07b2005c17586e10dca0cec14e8355046a40d487b908f229e186c7e542f385e60f661128017000a2e3c17742f3802e11ca112c017000a089441542a785e60a9cb3842f3854e482a110c7c305d9005e00b83d908a20c5c11082f3000a23241764221800a08841b34451800a26a451a8451051d005e1ec800511ee116405c89a9009e24dc23488830762005c49482a5096d11a622c89a9000a0f645b782212fb111660028451051e28d417643ad800a23dc1d6832327e6132425f801688a30ec41ecc45107b2001447b917f01720c5c06b845d1ec2150c1b7445187b20c5c5b7800511ee0c8c192845127e612fc2474451800a0eac15443d9800a235c2d2851107b20eac41043d9800a0bc64d482f085ff0a3c00242a7854e0f62158d21d0562419a14dd1d9053641d2072c0e508ea1ff2072c0e50762196a112c3b108e90396c6f80e483ff08b412c40e58ffa20ac17f84a30ffa039422581ff2c62115c0a881530822502453a87eb137a03244c841ff81ca1374b4440e585fe128c33884dd07021ff42b4878f0f561a0cb18845908a2115c23480e502a2054c98582951ea250242e683fd097221049a58225012e103c0ff44b9852a104425c81ff00ca2c643f58bf885ff13743fe82ff1055128e26e82c9018e1ff4251866289bb1ff433e83bc88d30394b0d84dd08d1198e87887fc8cb720ac3fe465582a658c2325c243065518ce46e80a88b071dcc3d4444b88962992284c4092bea2a44ba38632894b58c40e0921516b50e9661b858284ff3da43404173ac62070405b87e50ad21e3c15082ab1dc60e92065c27f02e6032a13fc02d04fe032e06584a50a120d5c563450981961294002835706f22cea252c50900261292284cb0100ca1422065ca3101962c0213fc56301723c42053c2ed10e60a3a050c39f0e3d000613f88470fe60284235812901a600040534631af4a026a30dc5c90bde1b1c13a861a8b471f0c15c40d5a59254ec06a8f5484ab011400585a304a9188e6f784891bc51866479831c844b051c0a88224852b464414a91d88c2b05444db88f7082118460a982ee8be70d5c17c413b82760d9c0f383a287730ee48ef82b120a50ee614d83b88bcf072c11945bf8db21f022ddc49711bd16de970955688df11bc60445b18cfe52fa146d11921ee0a3489541c982a20be2098c929039204c425b45af8da244aa109c037042501461168051046506563278194865316ac2dc868b0651035626c9562819f033c06a420980421f9432882088b4f1924346459f88da00122cec2ab045514863eb80b485db1484176459190f21ea2197c32f02aa54e22c4c3110bf1160613491aa8af3473c25490c6806300c42f94293887a029414945778aee1b3436391988aef4634360918e8adb0014684455582a651522a4cdc901923082266c51709261332290c2a5054e41fa284c061159505de3d481770f5512b645184ac895f12bc94297f680eb01dc03a98392ce90ca611e82410591046608c83288a0715544dc44fb989e311c2448c4889cb423c094903489ab41e48238269209913468c882ab20e9132e6548e6e898f1364273840f290511c61379152888714d43e043e18a160f82210c4212346099c7f6442184ea09a47ee4119823246bc1338ff6823309d408c43e18ef253a42c743719fca09a48004337864e1de2194d18322ae09bc7e942ad8a5e1952151c3e105620ab481d425b85563b82115d19722c209bc7ed4227a2ba464c1378fd681db089c00282a304b60c8c1b8953b064a03b4268837104550a8e1b880ed044e03f4115c22b0841089e1d88eb8831b02bc079404b809611c2076c3710171004e15182270996089c0c684430546141c19494d30a5a14c42b095410e3a1cac2df83250e9215e407e82c9015e16dc94b97f1285a03b4302801306b23b42194c507054649c419b419383260a941558f26844f089c263822b0651131e396818c86535fc4283818d08860ca42c585312a821ac4357858e86530d6426380650a0e0a8c9388e911ade089c0c6870709aa13345b08ce519be215c2d3841b091205ec27a8d8721b202f419480fc89ab0194c0183830a122e6a263c507054649c47488d6f184a04e4618865f2df648d2113c50724e2))))) (q (q (q (ReplayFast.packedGroup 6 0x18cc333400f847e003c00c80710e3d04be1e7806517f904a63148aa30e92142cc1a81fd0e560f842d6871880630ce42e28030824f0e0ca4f8388822f31ac032844a820b32d40828129026a429a082c1272159032e63a806507b10256642833080370254267812f0036032c08282f5022e03f20cbc3f30555041600d80cb012a133c0978197005a23e43f280fd10da0554082419785920544063401b8556048c09784cf012a00b40cd80c700365e940cb419b8a0a0fccb04819a832f0aac091812f099e025401682352a2203f40cb86e3086d065e04a84cf005a04bc48582ab0a0a0fcc2068acf0bca065a097c2ab025e242c2678095005a0fcc28296ab25da2a4c02680fc825f06fc12082fd0036135c155842907e614149ae86350cd20c4c09742fd85fa135e297835485fb02540df84cf09ae1f9417e44d788fa120426b858d029a051407e41bf9216133c04a80c7005a1664aa9804d07e606fa2cfc56302dd1666b5582aa899f0aac267802d02de157ca9d852f012a0fcc28294e12d5655842068067008a1b8c2c982cb144e30dc1ef44cf805a05bc2af953b0a5e0aaca708e7b2d55001600284ce8277001409d41c9800a07222cac0050bcd01460028050899b001426644cb800a132a0f7c00503dd13ee00284fa8983001426042af800a0aba140c0050501153e002854e8a2f001428b455d800a25a2106c005041915560028a74876f00141db4299800a0a622a5c005180115260028db48a33001428c453d800a35ca29cc0050b3114de0028bc48a2300145ff44eb800a265226ec00510b9135600288448993001457344c3800a1d7225fc0050c7912e600286528967001475b44b1800a3aa2190c005064112960028eca89470014779448f800a281a23ac005140511ce0028a0485f3001417c4301800a0c02116c005045908a6002822888df00147134469800a28ea230c0051ca511660028cdc88a3001470c444b800a393a20cc0051c990fb60028b1c87cf001462443d9800a396a1e7c00519bd0efe0028e1a877b001472b43a3800a38721cbc005175d0d960028bc886b700146264337800a311a198c0051b850c360028dc885d700145cd42d9800a2fda16bc00519990a860028cb8851300145b0425b800a0d6a104c005074506d60028dd083272a24198416fa7b20aaa04ac0950dbe10dc1554095812a50641554143800a0c8c18b81ad02de0d6a079c8b704dd02560a18095008200b433d82d9029e164c07984d71d7d050e01681430cf6242c0da4143805a096c0a1823d10861bbc32186ab05ae0824349414384b600b414486e10c8605d40c9814284b7178c12d828987da1bbcb1d963084b7178c12d40218c92291c40f801100420efa12dc6e11ed1082611e878b0ac61a0c3d5414382861a4a0dacacf0555050e2ba84630ac623ca04ac095022f050c0a78593022e4fb204ac095039e25ea04ac90b005a2b3c04a4197921600b437886e7032e17ac56781b5018e05443fa41b5836a18c400d41b585ea368404c87a0832f242c01694d9008e4acc3e7927c81e343dc7e58e3304ea16548a440a7ae3e48e2048c0f101220bb404880a705921dfc37640a78122029c376409191ee024402680f10c220baa048c0f114460242078c09108ae19b447b85390a7e1514299886b2c610246002809111ee065c07887e5064211b422992e104b60a82078c1972c61024647b81972c6200140cb88d905120be437285e10a7a14dc29892d311ee09040e080f104120064008816906ca06d4048830d096612c4195430d800a135c33e85e111ee0f9c18685230949024600288d90bc205a417c86e50cfa23dc0dd83e7061a4c2404884a483770f3c15541b58d860e5c19b9747072e504caa79309037602441a790c303690e5e2858396851323dc112419788aa115c0cb8289189623dc1de81530ca243c21dec65105910e860028dc4851323dc22b804d0512115c02682eba5360ef20cbc00508ae0bac22d819705f20bac22d8457032e054c20c42eb800a113c22a83210a8d07fe5c782ea81830014a2c80c106b232cc07f823d04820e8443e81fe8183118c06040ff8c52142c394945f13e6504c07f43a1800a0e821d9c35907110ec604882aa875b104415543ab8b5608f42de87370c950e4e29785410f590cd6002833487233664155438997c60bea1c0c1e707364dea1b4cbdb30c50d5e2118355aac20aaa19dc71127ed0cbe00287ea841f001450f820e85ff511c5e742fd85ea1bb217dc0051b990bde2f1868a85e7001423742ef800a28ca16dd3df29710aae5d882aa85a715cc9c28363103a1e746c442ab800a37020d0cf83033a06820f0c1e1243108ce0028232853b1574445889d0ee109be0028368848f44a46ca90ba848700142a4421b800a31242488c4e83fb2a8c35486a50b1d07a60028dac832b001417d4173800a373a083c005143503b60328c3301da0b6c0b9809681db30d408380ec82e7041c00282d306d104e6002838907522464261819f1801041e1c48a0d11a6118438387cb17b903b60028097186a2f0c1b440e5800a3082013c0050f12090c00a8027047a112c1ac8729279e07f205cd089073e0654be240af815e09ac13b91b2815f47dc13791a680f316843d5404b865e249a014c0050271005e94b80c6800b00a400b80050172012c1d582ec8053) (q (ReplayFast.packedGroup 6 0x8167df8a95026640a20dfc0530b9a16da0cac2ab297a0ed20c6c9a9044620aa08bc223003e081430c4105a5824b1a07ac00505f1033e8c882672369013e17781bf0b7601941db83af022d007e07a8195055615a400f80cf0ace54ec0278105075a03d4297856304120aa40a494e1076a04c63788028820b033c027822081eb013c2b4933b05f20bb2027c5670ad2033c00f85630a5e1e9407a933b05560be4177953b063a2a0408286ef2ac21f1402781310611041618e87b7020903d62b18569019e03d4297801f0bc606345b7831c831b0014347802902a70d541da40f59352033e00f85630ad214cc29780f5019e1e940c6821f02a63da210fd63122ca58ec0028029076a083ea7082aa831b4cecb2f963122ca58ec107835d0b2a0caa067c01f0ac615a429780cf054d03d6112801f0ac615a429780f5031a001401483b505565584a70868f1186052c7e68410831b0bbc99d96312c76139207ac01f0ac615a429780cf81ea001401483b505565584a7094bd028e0a2a00fc18d017a159c2b4821f054a134414d91ff2a76210c2f1864908ca2a04b1d8fff0d1e200c8da8005215a007c91b8411052e033a111c2f9032b00140ca421f84e20632108c40f055506361559075031a08262b4822507e226a4147418d8ad24cec2b3800502a206341f48411136e175c7768294831b4cec0a88153031a10444db8290831b54ec026818d042107be1858208838305ec2ab9385046e207405e838a8273033425696b281ff07bc618409b84460bba04cc7290f52118c33e8099267602643d484630be602643d48463085a0d6407f809a81331ea42318005044a26a418e87a90cd619dc11e86c30c5e1de4287948f0cee19ac23182e703820d3c09c809911a203ca04dc09b05f20bbc137823316063c120fcc25301f9072628682aa837b0dc41134185ac9205d2094c129055504e62eb861d0b1e1b0c290402b9fa200aa08ad12b22821b4c8a440d18bfe17ec24140c197ea019416b40b780ca2d02048c029228216bc8a6407f80520cbc266406980ca02da024c07f005100860488f60800b03040248065022a01a40108005024606f4068899d130e017c4bb40d180d201240328115018258d40de80d113e60b442c889f50e0e1c841c18769255a1ce495240d189ee13cc63b40c1809201a4010800502460304083820900ca0b44068838900be04e462140d187820d642a440c1800a314c024c00505420bd40108069022a012407281d913e60304b1a81bd030a152c228846907462a1427b80d110f216443b483932b1a1c1c956831f095e136427382ad050e0aac1cb95b5074a0efc2078487078655da0c2c185037b0e24013887928bd06160cf89f308e6041c04a887913ea2a1427b839307061da44a38487043e10c2060c021030a046406041858042001410482f501ca0454024845108de0344252913302a6419a08cc4a5036903060cf806901ca07640fc8b31117203041c488c7020d030608a80c10555045608c811505e9046649782f480d30bd4034892f00d215d4010826f000a0bd40de94d529a6141c009815502a614b42988533041259d40c2836b062e0a8c3728118837b3684010825a830b0a641bc84ca80d33684010944b04b5008617a8123004250b42cf8069022b039405bc37902e501a6032806106ea322a010d42d0041012633e8091083e26aa010c34d0042019400282f5045a0de41a784bf0712019400282f50a6e0cbc7b5936910ae11640bd80d1218a012481a402185ea01a4372802111ee210c1d64021816e01a43728005053209bc17a802102aa3f9c264824e80430bd40028069016e58c437082410042207c1a78389065e154c09740b780d21b9437082f502a607240a389a9171e0454041d277055501a617a80690c22061417a406985ea11b417a800511ee117c1a781bd11ee0a641c483b905621f941b0835f0642151c19287a90ad6548429c8c5305b1001612c806905ea23dc05b8083043a054c19287a9130a00146124259816e020c0a9846d05e902de041826f02a605540a682f50dca02dc5b7940311a2093e2ce8314816f1b9417a808302aa02dc47b83ac816f0bd432a808385ea02dc12786e10dca226c04182590392051c08ac26f06ee0b3421b8275022910de84390f3082f11ac2184259810602dc12c82f48107093c05b82f5103e2e3c041424f85ea02dc127861105e902de17a80b7030b185415540b7847a02dc9b0825b030a0aaa05bc0b702960bd447b83d9ae8a0aaa05bc0b71086056205bc23d05ea056447080450b4a105c1e783d9016e611a20bc2f50032291c1dc40b789d2136c47b87c50819020e0ac814b02a215ec37282f5297e136c27084e9034a58c432487e50382004405b841701320d842a3840d2d4a020c7ef8692810702443f0402f805e000c3f887e90106469437b91bc810709ac0414431984e01941d041e583ca019428844298e2233ca209c41305550ed61da8622877b0ef40328c708833527415543f3864a10c21f6cfbd1f863f247e2863b0d9e066a178c0fd0bbe0bf20abc69f05dd04ae0ab812b05dd0a36178828c87c3096c13081cb01865e821ecc1a5079f078c28f433987ce13ec24682ab29420d6a17ec0fd2cd605d211ac2c108bd0836155899f0c6907f628282aa837f083420c83ed0932112a0cdc5cb0f3e) (ReplayFast.packedGroup 6 0x2064303982f2c9a0d9c15c8eb10255011606c809f062e03bc02282b914220d9a022c0ef01b2027c165806b008a08f442681ad050617e20d6c06b008a08f42e68323035903be06c809f006a03bc1e3812a81df0ae419283ed04ee450c8a3819b2225036604f828d11fe012204fc035062e027c19280d9038a09b40779102833718ec0cd41c5a28603be3cf87a901fd027e04f832501b226a42f1832311c2071415d80ef04da40bc889912d014a08e2077d0fd204a43e437a8163014a07c4182885910a21fcc431966d05be0dea06cd10704da451a04fc09f04ee03ba04fd10104d63f0a01ad123013e414487d826921ce0c948948255051a442c1a289a920520c8c18b80a52176446c0b1803503e2609442c87f30fb603640c1842f094e2884123434584d2439c12a910b051a0c9489485c5224a18ec3cf831722361bd40cd80a90c2e23d212acb6f1dce40a41929129224a1e7c07f926f2c8e159ca9d911f087e37841918246813f448c19e911b04aa0cb41a0834506ce447492c93f307a20094873806b04925b0c02481ff057a40a414c803703e25c1485d8827064e214404f912887a32dbc892832522520636937818c878f59340244255909a37dc42480250256449c12a89a9064a449440c91290c72066a19ec33d062e2134012425584c2095447b8413046e072412d40bb847e0b14095806b008a0dfc2e68541017617e461b809302b9061e19289a9030d0efe89890e904e644721b5c347067a0d041a298690946212c29f836a8773039c002822d02c10ede0cb82108763124c1d7c29700510e96144835c80432364010868087470ab400e82aa872f0b941cb861719010aa6211820e83231c4424d873f24ae3f8c4be88fb00f60f0c4b383eb04210156a9681911faa57fc1548054872f22c49d68d20871f00b4014415782ae01721c5c0e702c10dde04d96de86e31a04014410982120f3a1b2c1090bf10d8e12784ec86c3072410e81d486bf065c156435d84960ab21a4c01f125d0cd611b819705550c0615592cf0421048e48980938246024a08dc12302350be6091965e85df048c1804233824608ca114c12304510a7e09182f882c30584177415982b20bba0aec15d05dd057e0af82ee811b02341774087810e0bba10ec3b105dd039e07382ee828b05141774147828e0bba0a6c14d05dd05560aa82ee82a305441774215843a0bba086c10d05dd043e08782ee82230444177410982120bba06ec0dd05dd038e07182ee829f053c1774085810a0bba0a5c21505dd042e08582ee82930524177407f82960bba002c00505dd013e03f804e81db03b41c441398ab604e2106c197041902860f380a085270a7c149432f8ae60d8a146c28d30290c7600f851280b3032402c4315878e0aea187c01f0b4d0c2600f889e8363007c0d842f5803e1e02176c01f10d10b9e15887a885b3007c3fe42d7803e1a42166c01f0fa90b1e00f86888563007c23142ab882a0aaa156c40d05550aa61eb82aa854b0f4c15542a3880a0aaa046c08d05550a6e20082aa852f18a415542958c3e0aaa148c3d505550a3e1e882aa8517189415542898c420aaa143c40b055509c631382aa84bf10241554259880e0aaa043c0870555022604482aa811f023c155425389fe0aaa127c3f70555092e1fa82aa846f142c155422b88a2019461c40b7816e0a22110c46100ca31b2092c12506c906be0d7846e843f11d4032897e841310cc23441ed889211ca0f2c48f00ca260a0cfc257295905e600f81ec82cb5cec27c9602824f08ac1c782751a6103e6249809480b30194150848f08ea07940f480f901fe4f0c1758d3d2876016409381b481f3019415081d903ca07a40cf84730f360cd40b28209031e03e41c484f72dce5de445c88bd166222c4a55838302f2087c3e387690e6a2184155421f81ee139ca2382ab0c1e366429184c082f30e242a8802922be09ba07cc359041101662be935f117a4eb445888b927ce2de40cf8551309a14e40bc82ef01f20162104c1e500ca07a4150879b066a1e54137857d00ca0bac9af88bd275a50ec1c1982d05de14e499e838883cb3dac07f834f07125b9c45e93ad039a15f4032834d05d614e40cc82ef1fe209ba0e6c0650541047e1c4811f085101d603a825e832b0e240bb9257280227b20c6c79f01fd047e2af811e82ef06dc032952917a1056e0ce81b700ca4e0c0098707289e2f4200bca09002d04fe38387110fee03fa08bc5db25b502fe0298116812f007c09f40498dd60122045c08b00bb056c177404b83ca025a00ec01d008e012c2f293c325bd012e00e87a91442073425d401d808e4fc47a6818d1522011c00f868508c62884c0f8fdf09fe100c00e804b0b1a013c8a0404b9216137200ec01d003e118c014825b04de512c02e823f09d61554249804a80bb096c39984ff003e05da00ed2e309fe0c8424f801f08c60d3c187884b071209bc00e80870052185c10f80bf00ba092c104892728860652104c08713be082489c421f84de0e240148617010e16cc275822113be087c31a834900fe54e2110c241124e0b1c249814f0c6a155210fc029010e0b0cbcf89df102e18d491792770769007600f891b012600743044209841200a40aa863503290826114858d009d063602381178bd254ec7ef83f2803f045c00f8f10822f0c8408b8b8f0319))) (q (ReplayFast.packedGroup 6 0x1941754187809a086401186bf04de0bbc0124139811217e2011c023008f5e940264023809a00a4016801b02e601940238389004604e498a8f4502e20f0c175833103d210c424582dc827301340168139097205cc383804d0abe13f4016801b00ca0bac19881e90862067424580cd08361cfc41293f9111e266209cc73305cd008e1c4817300ca0e7417581e9033a4e8c7b2870705ce03fa00ac023002a365c2164047805205cc023804d1216013400d8065086200b41758331165e04e41e183d8808f013401480130a0e00b400d816f052e157c0c3897128260ab40238a2125be3c543734187809a05bc2af80650e0e0bac0f493a3165d05ce1a7817282fb1afc177417382da0e241a6806505d601340b98b2f02f64fbc453838d26c21f8c10a89f10ad905ce026837d009a3d14148870a82db3dec07f4153ae022cba09fc21d071504d617c821c8193069c1b14059826a09ba026c065061a013402c8b2e809b0194121830d24a622e4026833101920bac150813f036a53f40a9413f8766494c45e88b109e2019409f834d28e607a208ec34f07110136064806505d60c34217811d092a124c243821d005207242188005032e084415583c3052e0bec02c8b2f060254ec7c8804d05ea03fa08ec26f00ca0c3412180c905d6019402c8b2f09e215442c288bd11620a841a681e922ea04740da802906b20c7417d970d02e5054e1a681e8823b15448af83b28193041c06480650542066408e95cd165d047602c810680d3007c03440c5823a0314858411d853e0ad2062d0b3136e03140418430818b047431c812b0d7e122c0a98fad1dee425c77c80c511aa099c14d82a32132212c767415384be031684b80c52151051e80386cd200504ae0148083092210c205dc3c1017503e612582aa81eb178c18782ba81e343cc8a282692209025e0788045053e025ca6a80f1003e03fc1ba83792f6201148a0800500520ce43308493032e453419b82a927ca051c0d8962e81e3025ca6a914101e200a414b8153008a041c0028495012903c604b8237228201140788499091a09bc07a84310552065c9f2807f0216043cb2682ab1c6609c4144816d04a200aa07ac0f9228103c604b94d5020d025e022812b0052025c07a8f211e3e450437286e304de45348a7817d21ee031489b825f054603c471983992ce903162e78439018905f601486e5229a001415f82b3206a446409987cd1f96097c89b4097825600a404b815301eb03d40224153805245248a086810dce1bc48a680050b8609bc0a98fcb05d2442413490f7057e40d422f828f11560a4c88c415384ea04cc87b82bf2069025e022812b00524504002815301fe0ac4b8486e7012a0ac48a687a9092a122c21e84390aaa0ef481a91370d563f3404b965082a704ac01480052282025424a848b02a60194186801b0861054e095802902a60d6c00d83e682a704ac014838902fa054c29e801b025d054e9b0825b2f4a041a095c38902a604acb84801f0d7e45040c382c7076a066c8a786cb22562104160819704de120c1408e32833704ac35f89f725b5061e09589f70d7e066a095c6bf071203fc0a981870256066e96d8476825703fc1c48153030e1afc0cd96332fa6191c095419b81fe0e240a98187008a10bc32b86bf1082066c89b967d25b60bb48a782c1056e225487b91190072175432080a510fe0f220cdc25f151e38cc1374153a292185c137412b8256054c8a0418d8d7e4b6a0c3c5d70bb2027a095c1fd0b250466164845702e903be13a826e8123070c284404584de009602280ef051a009403d812b012209ac87c90ff026e05844d483252206441c368819a81230094095807b01de06b44d49125064a0c5c89480d7031900960778119059204d401480250122256423b4091823202440124119830e26a408c40d9843a021c14385b30512363c06c825a830f00940c380ef02ea04d41918325062e14240d480ef03a605d20d4c42d0bae17ec32180b5273a20e20c3c135005201140d48fbf05c20c8c7d7818713523e740f880e4830f3efc0228135005200940d485dd01de0b2c7e281870d8a03fc7e3858325b504d6077828d008a1afc0e28fbd035204d44d48fc5064a066c7e441ff8df20baa0e2c0451e1e03bc1468025038a26a436f86811522074e077912b223240d48a0914f226e0c8c21d803907de1bda0e2c6bf01de0a3488c914d064a066c8a840ef81de07147e541359f3a3efc0b081351f810716022910904d644aa0d6c20502c106a61fc812b8256099c13590e682570114c1990fa81df03bc08cc0451e1d024614b809081df009419283cd0f5203fc04fd14d0f3e4542035c6ed2c8501160128829008a0094035812b0b460c5c04f40d9808206a42fb809301b9027e76a836680d7166c0124045804a180475896dc804b00d4022802501b2438c04f806b0492012204fc035008a0364871809f008a009401a80d921c62844022803501b2438c19e836681b309b413290ee81770464150409f808a009404f82bd067a284405d964d0166212496c8d9d26c2182c23e85ec81770cf4022802500d601ec01a83bf074e56b46ce884d1d620924b61860b05320dac24284ef03a610c415082eb287e057204fc1ff008b0c5c04f80451352178c05d828d10aa238409540bb85760d9c51b80ba808b027c18b80d9008a) (q (ReplayFast.packedGroup 6 0x2461bf93110b110216116809680db014c11e80870b9901960828053047a01942e68067010a0452032c0e70642024411e845b00a60084082856500da4b840328116822b039c51182c102ba242c028406da7fa108c03685cc820b0084190805308b608f4afa80870b9a06fc03281170552052404b406581ce08f40aa807f056612c498885b0804314c40b7802101ce236416081dd01ea17a411e816904961e5c3ca8541085e01942f8860104be11f4017c04b241a402c017908080cb1e5401081dd01ce236416080290bd208f40b4824b037604540828064822b08740288114804317a411e816900a607c449b829500420afc37841f18a6205bc01481bb0f2e1e3c2f4820103e209bc12c8a2505c61cdc0ff81f284031e3c01485e9047a05a412581bb0f2e15042f8825f051211f4a43826f01fe0b8c0ff80a7093212441de41ff858a0b040348efa83e31e3c014832503e209bc1c482e30c2e481416081f384de03fc1c486172cc107c62a28531047a0804c2841dd81ce00820edc1c903fa08b20ecc2df008d074e01180e6839b0dcc01441c5867e206a00ac0151839070600a8df0805f005401741b3802a086a000c015000106c600a821283530054179419b802a13ea0ccc0150ab9065600a846681b7005406d4193802a0a62081c0150205062600a8ce2830f00544294183802a130a0bdc015106105de00a858682e700540c14171802a0dea069c01501a5000e00a800282cf005460f4153802a30ea09cc0151689047e00a8c3281cb005464140c3802a30a2056c01517e5023e14b833480d341840998ff480470054011406580a20e2a026c233012d011e00a80e480470b94072401580d2005200dc08f027100560268419015a011c01180150452011200ac04d008e02b41ac834d02a6047c137801503fa05bc48585930a5a14c40e581cf02ce0a5414581710d6e05cc00d80c30f7e1acc376401b809a006c02380230aea0194bd083eb05420cc421881d90916533a0b9d53b062e0c9426385be82e3011c0568359069a054c08f804d03fa09bc4858593039e059c145829502de14c400a817104a254ec18b83250602131c382824f0d6602d4376864f06fd05c602681fd015a0d3413783591216164c0e7816702de14b42ba817f07c258649724167875a0aaca9d83fe823f03fc1378389009a00a408f86170ec2240c474826f05c601940b384970661059e03286dd0cbe0cc20a9c59f009904f615586c30afd04863fc88e9027a51f436e40ad815a04840268065005a0cc2056c02300ca0a84056804d003604861778046815b0b4402383690861011e026890b008d0276244841b0882240444683eb11ca2d1c1554047809a011c04d8121073a0e24011806505420bac04e80ad067603fa04ec04d008e026c090839d00ca0bac01182a103b206a4198838903e602740da815302bf167c07f415389364fbc3be8cee824306a402680470136008c0328013289603fc15082eb06622cbc0da82d3069e129208bc6b9009102760268047013601941758117013903360fe819706010276066802300ca0a842188b2f033205ec27a809d01ee49aca68409d809a006c014806500460a840cc81b5013a03fca2583890e7651bc137409d809a006c0328023054207640da877d275207a404e8383065e0cc42b0842303810276185937d1b3a0272066c04d008e026c0098389015a03fc0668199022e3d941ce411792160132066c023039902b601180650f124f3c150804d0026158c1668cf327061c1c9fb4047804601340328695008e0a841988b2f022e03fc056806927da023410e80870a620bac1698383032502b60118047022e03fc0268695019a02b41bc80dd01c6054c014801b000a057c09081fd00e60c020a9c065009a1a5419881fd0602065c21884892281045eb84804c815b01340568161000a00a41c4826f0c2e056407b82d100ca013434a83310cbe07f408b84311266106c24483010dba0facabd88e2822f01340fe83b7041a065c08b82aa819b5354026407d803600a2023d4090099008e011807d009a0854a6a9709071203fc032804703fd02b6b8480fe80fb013410a86950361015610a858d0a5e044423f84e902cd008e0d480650662008c0bb807d009a07f40d486bf0aea125c0a980ff0cbe079c0d8855f00aa2a840568189019a1504026806503da06d40d98431032e056e3a8847e819b01342af849f03ce197c06684970aea01942a381b5036610c4215815a815b01342af849f01fe03342ad85751d464c541e18707088a41fc4488d97122a59a4056415380fa0134032817302e2054a0b9c1730046061c24b804d032a0f0cc50807d03610656066804d2a0e23f4404944b009a0194175819503d105de03e804d0352061c009839d11d601320adcd9720e101f60d480950aae129c011817300ca125c066819b09ea079423a81e9033a056c0da874500fa03fc6b38745009a1494293944b071205dc40388090fc64db444689070f6a18b4223407d8ae213d40bd80cd092e155c24d865f0efa22943868715038a14940ed81dd053a14749b688a9111e544c2fa93ad0d3201f466d41c58efa15c427a855709365fdc1268813101224743ee87ff19b63d6ca89415b894e0134009815b07121be407f41c38ea20aa20d8c065165d06b60dd8ea283531064026419b830e) (ReplayFast.packedGroup 6 0x31c1378005020a012c1428114822f0d5c1378675022a012c082cf951f26282c0824115aeba14d43a4968882130d5c137845f1ec2032c16081150bfa1804084411585820d5c1378887046e084427484e709c618fc084c7c1009604168ce91bd04ce402a00bc01f04de00140738105013e0eb400d80170c0e049a04fc4271cfe17ec1178a09013e117a048c0e701220a942fd8dd2820b04141544045829e0112073c0e7003f007c07ac0ff01c30dd402340d58392087410840cb8a5a14ec22e40af83fa0842050ca890bf1022e045845e813f006c0634093846e0e92048c08d054a0eb2047c3fb021e11fa045c01b01f902268c891b504d248ba037c295005101b637781cc80d70cc41d0979d0369019658280ac80b31bec39b405385920fa40ba405188423f3c238916880930e140248f8506963aea024c84b2ce9008605980670235006e00d953b0122006ca9d806b004100b608381e909ee4cacb73402180de016400d80bf0042183c1a6838901fe011c08384f72dce22f445882fe80430114024806f00b2006ca9d805304a602fc190845b047a04d417c832507e6071c03685310a66050c06a80f909ce093c01685f90d6603740104049864a01bc00d953b00b206942f4805304a602fc190845b047a503429785310a6601b40448065053614ac973834d062e0f14028808b2c3201242da815b0d79022e9ce87690dd9014612f82c500a1022602c81a5003654ec0c7805304a60754be48089078a0f7c047406588b60c8400d80bf2a76094c0378059034a01b402c801b2a765034298852f00a6094c05f832108b6019401684e7039e0aaa036c06d01fd01be1ac8059808e022c00d826f2a7601bc048805880df022c00d826f2a7601bc03980918566023e18b80d707e501be00d80bf00de17a4029953b011603fc11e8095011e00a413782e101220b04a4b8106812303fc014865f047a02443d9834f24160c54b3283170275024607f80290cbe0244190823d01ca1d2404983b5032e04445c9847a812747e418b83f3062a035a048c029092647fa047c0ff04de094c0028297069e04a404880e5024a06bc0b2807b011e0aac0658261090e02ba048c13902ce03fc1c38745278e041a045c01b124101ae2af83f2809301ac0244073845a0092038c005005101be137801b2a7602fc192832307e6096c98a853100de0e04116406f81fe0094160809e80db0e2413780292c8606a430b920505825982032c23d0de21bbc16283150d6618143018202806b0e2407f8b2f0332140a00cc019021100beb738106805b0c944b64021859602cc045401b80360acc26f801b056600d461b802f00420c8422d942f00da019401682f903ce5922032c01b05de00ba00dc035047a014c61b845b0642008403785f9034e17a40e4802f04de019401482e300e2006c14280c90d860e242bf944080e330dc03681c90642116c22a8a1d03ce162c17c401b80ca00d411e8053186e116c190802100de17e40d385e903920b2c33a801b01164c6c039813c80df07ac070828325c20b2a032c035186e014c49b806500da038414182ca80db014c0e4823d0bf2069c00d832303a901960168035005e0084190845b05f2079c50e81cf00a30144103808a80a3079c5724035805e01441378035005a016201ac051006a00bc010832100a617a422d823d04de01642b0940903fa50bc11481e70cfe4ff42a38425089e022c08d931b00e61b0cb2182aa80b308cc012405180a200ba01ac02f006a0146177802d009900d601780530126019c154825f003201ec11e8051005209bc17180350142012c35c812b23f500d601a8229281100d62cb826f05c600d2028c23d005a01442cb805880a308cc2d8402f80a200bc002806502920112032c06501ce014c028802f126e00141658283005a008411e816100da17e426a8a8880db0194028802f005a04341dc40658042039c028802f000a014c49b82cb050a288c19085e908b608f410e81c9186e04fc1ef814b00e64c6c1558535052a16a405a8701096501460738053047a01b40ae805d00ca24dc01682cb043a0a0c11680a100a101b607380210642014c11e800505820acc0328a2306da0dbc0488159061601b42b0824f00de08b41cf805080df116c037406d94460dbc1858313047a014c04883210bd2116c38983fd00da01be0e4977a80db288c0ac806d00a20854258406daf8a0452017c06501ce0084217832100a617a422d823d00da072461b8117029a055c03785cd144601c498d80f50cea14d449c802e80df00840328117029a30dc2f480530392039c190845b047a4b84165828507be01bc29a931a822f039c0b082c10566288cb24406d80ca039c036853303ce288c1608161022b05bc116406d80ca0084190805308b608f4970806d00de04541b6837f06220d940f7411581ce0acc14183df02c22a24028820718cd01be19080530bd2116c11e810d00de043c25882b3050a045c5b2867880db01940738021064217a422d823d00da04340378073022a0acc14281610a6a08b40fe84ec822b0c8422d92e1022901b6190845b00424b8403280e700a601b408ac2cb020b053404b406d81ce0acc14183df02c20c44544821718ce1352032c26f00ca01fc0a4802480cb0874010806501ce01b402985e9047a021c048985b0506057405084190459)))) (q (q (ReplayFast.packedGroup 6 0x540c462887b069a011c01e801704de5b3c1c19827210a5f14844883b02320222010c021020d012601080170466258401e4021807a005c03e81fd1216008201ec03d040a005a01ec07d0862005c03e883701b6001400b90ad09160252010c005210a5f14a8d81130042139c1804031972600c410580358a86023a018cb93079d005e00b8096805308740504017808e00a400b8031029600d40c9803d00920e2463e826f0752284c13680ad1326059a024c34d006100f608f80358062052c0148017071202b402f942d02cd00c600280290afa08b40388035007a00c41cd942d0442121c0f04031800a02540148017071200f401a84f70a9a121cb0888b9117a4f9c45893ad005215f41168139023e059c10b873f033a61344f59257093a0c0c018403d806a00a400b838909ee00f40179611027214540b3403d806a00a42be822d00e20e6c00281e1090e025201ac431005215f411680170712079c088819703e2020c09f847f0d2e043c2978541172a047c01a80ff0d06075201ac8c12dcd005e00b8359027100be0028094802f001404a80290afa06dc11697f1002e00bc014857d036e08b4a018111086100be2be809901fe5cec45c936d02ce3e0c08f4017805215f404c80ff2e7622e444981b7045a01c411b83af005e00d41ba8017055603e400d824f04c603ca01ac07b02ca059a017c57d28060abc07b80df055500a6023810700c200a4016c013023d00a61c48047020e018408f8047020e167c07f809b042a0184014942d121604e4061857303fa06440b340298b3e03fc03e80b7025e14642b7942d00260304485838910ae07f40c8402381ce07e200bc3af0759002e130800b0825003e0938df704920d040074005805e00f400280290046005c0168035039209bc04b805905d2092403b804880b300bc01e80050052005c016809e804700f40028371005a042a002c00504360164011402f805a00bc01e806906e204c2034c02f00d2086c8ff4069807a074a017c419000a013401e8059056a0b0c15f802d021609bc017812714c260bc1b3405982fa001201ec0e105b203fa016c02d006b001420c804c805b00b4017c1cf012d00b630782d906b20e2401a802d007a01643838761120a4e341c7802f01fd016600281c9005a080c037838f042615ec1ac82d901fe029c099812d026e025c07581cb272e0eac0658119041a0a7c15a8357116a031419582070c56056c0e280c8807b09bc002837101ca07bc16a91ff0f8601a201ac02d04de0b6407f8005006a06041b880e51aed00d60e4802d040601bc75d838f042606942bd8359006a0844127803d01ca0c940f7403d8406117c517803d0aca3cea01ec2d9000a1bfc39b8ce1064a16f43ab829f044900d616c81bb00b24b9a016c26f000a0b8c0e1802d06a6086c7bf91ff1efa3ffc106880d019d00b60e1803d000a09bc17182d90c1e0e240e480e9039600b40bb81ad006a06641e196b50422240c0cb83a103660404090402d871200f416c80ff0c1e0d3401640e981d200120e1c005039e03a6b6f8a8d020d00f604b8359045e086416c80ff039e0dd40e581d1000a04ec3cc8235007a070c0748251054a5f0211ac13b0172546c2738168845f001417c81d124e1086e00284990832041a109c2050009083600289b7053e005a102c2f9012d008e01191fe812307f4156402b8d7e0242014c02b0051041635f810480971afc0254203851600a204cc0990051080635f82f083ff1afc17e404f8d7e013a0d9c6bf036507de35f82f683e30e4401441ef84fe00a20f5c6bf065106a635f81a883371afc0cd406180c200a20eec6bf131902ae055802883ab0c2401441cd8d7e0b5a0e3c6bf03ed06fe35f967c832b1afc0ca41038d7e040a0d7c6bf2cb5069e35f864c833f1afc4ac418f8d7e12aa0b7c6bf264505a635f8a1882b71adc01441578d7e5f4a0a1c6bf2efd04fea7c8028827b1afcb32413b8d7e5a2209ac6bf239504ae35f851a82531afcb2241258d7e593a08dc6bf290d04663718028822f1ab4014410f8d5600a2085c6e70051039e33d802881cb1b9401440cba4161e7c907403d84660ecc1a6826f03be185c01e802d077a0394a0b854a813f073c0934091aa820242045c8f7003500ae340808a803f073c1164005813e1e5404f80e7003e0014045802b0d0e19d42168442813f007c073800501161a040d4802b06ae007c073800501161a04048c04b241900ae00f80e7000a022c340802b0ac207f404880cb08ba150c211819f013e0d72048c02b03fa0ddc00f80e7000a022c34082a50122282435c809f002603e4043860d04b50246073801f000a022c22682a5005607f4a0485610d02095c3438675085a0aa40cb810f02920aac2e685fb0cb100ae00f80e7000a022c3408687085a02441548423032e043c088810b0142072410e80d50556006c08c82a508a617ec2508efd153200aa050c07304dd0246073801f013e00a400281a904de024400d845f1412024ca2083888123039c00f809f0d720244002842d02ea528c0798087043a01cc3ca8283073e028208ac107091a10c2002c0050213055404b4017803608d2002c01706ae007c137800502120eb400d828f070a049c08a804b233a402c13a9240822b08fc49a87272eba0d044d94109802e0d5c00f800501ce042400d828f022e) (q (ReplayFast.packedGroup 6 0x5b9c09a404181fe09bc1c4802f01721d840508077279a0122010c325069e1dcc1908775008600841379675024d0086021872b0e5a1c7419287730eda0d6419087750042015c020812302a20594036809309a602d202bc179021205f40bc4043864a0d3c3b98f33008609bc7c28f3304d221347a040439f0a03bc75d400d82aa4502004c02d008d001e003800904e609ba004cb6f00664642003c13716de0adc8be8137057a001c15b803320ad001e09b8649056e00cc3078007075a3fbc2f08a8b013e20b43cd8008800f2dbc09b82bd056e001c0bc879b0c92016401991ef007e20b4004c8670151001e2e48137038200cc09b82b70c9201648f785c9214600dc09b82b7048202cc8fe8a39002a209c003800910a2019c00690cb008617e40b58ec923c900ce04a807900ae04dc15b8649006601648fa403380ae04dc15e8b6f056e025403e860f0046017402d905d22f23fcc0c380070065016e5b78137056e03cc536812c80af0254047920b0046024415a82b3016e023c07e904301323e8c019805700b60924825409981220acc15a808f01fa410c04c80b681fb024407e81050b920702082c0910566023c8cd40fd81220ad415980b7011e183c07e909500fe5934113826e81fb172404882b5056602dc0478015000e00cc07e8fab02aa422a07ec08f0c1e01fcb2681bd04dd02de03e808f0c1e41ec0b680230b92070400a90af000e01fc01981468123088c03c8095011e04bc8f9877f11ee03f203cc095011e01e404880b7025e1edc852817b0efe416a05bc223012301e430783c3075a171c03e808f0006024415a82b320f6410c04cc2e9209609a41374091804601e404780950b8e000c82d82b922ee04bc30783c3075a021c13782490b0101e609b82bd012a2dbc15b85c700f1000e011843b0072000a03cd06122fa00dc011843b00070f2495f800280cb065c0484059803a178404f402d805a0d6408280ff04de0e2405c802d00b202dc01180652d9e21d443b88b111d2042c02487070e220284be78098807b00f4138828900f101c62f080e9019e0d52016c14100b200b40384141828203fc03880b707b60d3c0b3414180e2512c02c402b83fa00aa038c07102430e2405ec0b904dd01c60118139020a03fc0388389010206441374081814200ba038c34f00b2041405b80230272004c090804911ce20f447687fb04de020413c8141048a02f40be80712416175c0bb412181fe02dc08180a107b60632082c59f00b101c60be920480cb01640fe806504b60414114899b0701019602c810504320d340324059816e041c038826f02420e2405c805882430414119875b0765016609083832eca22fc47488bd116213dc09d80590ece1d8432b86970e721cec38387c70f52040a082c26f02fa0092015c197031d005e015801680d7041400b4005802e0014035419583e6005a04ec09d002d06461cb8016828f051c00b404b8096005a0c7c005074505f60be8016817f001405f401d800a0072066c00501990636002822a82f3005c002820082ef005c00281fe809f00140278016822b045400b416f802e00140fb416d8aee005a0b4c017000a13320b2c017000a07aa0adc1a9002d055e00b80050335050e0ee8016827f0f8c00b413d859e005a09dc1b9002d04de00281cd002d04d600281c7002d04ce0df80168263065400b412f86a2005a081c0050206005a07dc0fb002d04b60d780168257069c00b4129833e005a092c18f002d04867a18016823b05bc00b411b831a005a08cc0051489045e0b48016822700140ab8016821f005c002814282175ad400b4101802e001409e40f98276005a075c135002d03a6095801681cf0014094801681cb0014092801681c3046c00b40df9d4a005a06dd497002d033e00b80052cc503264668016818b1a6400b40c18d92005a05cc617002d02de172801681630b8400b40ab8d36005a050c65f002d027e00292fb002d02660028de0812f122400b40958da6005a047c6cd002d01f6363801680f7124c00b4077892e005a038c499002d01be36a801680d31b5c00b4063a5f2005a030c0050661016636d801680931b7400b403d93ee1c6c14481788047005c24b802e80430014ae04017808e005c0838021023e242c0554017800a00f42be80230712026407f801700420254058811e807b059c08e8023802e008c482938d2a0600ba011c4f7004200f40ef87630ece171402486f50476005c01784950a9a540c45c936d0692008c0b381e5070e2f7c7c18d930f0a02a42f79570807b012411d84f7002e0084196802f092a1534a8188bb118a223443d8349007a1bd4011873b03ca1d9c18385c510b2216c428826f110a218c30996cf0fbe0f04054865d083a0184220844700720f2a024c017009201640179503118a21ec1a4830b04de0b7cb67838326fa0acc8f440618e2205b202cc03d09ee00840ef87670b8a00840ef80590045012601e80170042012401784950a9a008c0ef8cb10b8a016600b802f2a06231443d88b926da4f9c2a6849509ee059c0f2821f070e2f7c19996cf00c61eec3c28783257901260028707002e0254a8188bd275a0c2c1a6826f065638fc09c403d89ee0084acf811e8047047c010c005004207b401e8017210a5f1484480b910220a0c08b81131b2e008a010c021000a02540248017092a) (ReplayFast.packedGroup 6 0x8b40cb80d480235c24014400d805e002e03d9140800f0444003854324c60152003c11103f60152002c011034a0062001c79b0003000c00280f5000203fc0108047001602043b7860f005e001c009975d020e1a5c07d4007869e047c3b787d706b21ddc168860f001a0a241388395000e041c1d881890275001e0b3858b000e0c0c06b400d9216036c083400b81ea011c0168003000203fc0108389005e028492387110016153c12d942d018600341b38d9d02860d540259244801b0e6c485808480170e24923871104de0d340e4821d1d9e06048dd82672336006c25e80c2800b000407f802102b6032a001c0030002008c07f8021014d000e001808b004203fc000800b046e59844b88005014e0aac0198151018d002e00080ff00420e2405e9660800b03fc1648033014d000e02380030042000407f826f000a0e2438880b9010248f2003c1a1027100160108971046e0ab2001c0210002000c0108001000a17ac07f83750632030c0ca8501271e14c406b9559072a1d2c3c84005800a0c8c00080ff004209bc0588929005a0dd415f82b301020c5c923857907ba029400384a921b9001e86a921108f259b2002c00100420c8c001c195100a030a000c021026e00041628b6f058205bc32280470006001c1918004800f011c00081370582005c1c480c904dd001600d8805062e04c41ac834f0776054c0ce818506ce075c0f383832686215a001c01b064609bc05889288003000c34b800b02b6178404f8649000a005c010800100a647dc038811500965f3c00996c304b5000600585e1013e192409b800301d2001400b8037020203940be8007001a45a4820800121260534877400d82fa09bc34b85d3001a005480a8481082d005603f92d91f42099c824400d83820054052813f00fe4b640284007826e002c0be80e50bc2027c3248005002e00dc8c591d320de174c003400b8016001400b815b2409002e0728137056e00dc00b80050072002c00680028073174c2e89188801b00348c49069000e4732006c00d208245a4052803904fa1fbc069400d807e209c41f827d23b9002e0028003006e04dc32b80ff004200bc01680230ab211d4247826f03b20124476938d00ae010c7a28013165e06d438a870d018a02ac457886302e100160908321000601f400b810106b20d3c1378237000a046403a8088800b09bc11b80c1020203fc005800d005e00b417581e913d2041c0098004801b01f40068926800700ec2f080cf0006039409b82b7002e00dc08080ff00820e243878045004609bc05c91db232a001c83b4045826e1784067922d231e475c83980b9014a00240d84041869e0974137817d1de20554078403b80060b4400b803701fe008401d802f005a01dc06f855911da4e3402b875b076601340098507000b0d7c002403b802e00ec017809700f60104218403b8006005c006c00d0759001e05280148007005c01b8101026e195c07f802100760af40bb85c10bc20164003805b000601148fb400384de02c482c800323e1016e030805b0ab241bc037918b1eea48847bb80150f3a23a421a80a30a510166017802d00ee01640c18359069e09bc02689270a0e002a02ccf452a420132022c0b104dd00ee01d8175008e005c022403b82ea04dc023802d01ba038c0b2865701fe0f0c2f083e900e2027c129864500760162022c02d008a0eb202dc07b02ae01060328106802f044c321804101ca19143238017021d016601784310ab2027200bc15b06aa005a02bc38903063c047a281068083044c32386430c9216e42eb8101026e043c38c8041058205f402b835500964784840919d245202942ea801480af09bc12f8355009601aa020c1010226192408786430b72175c38c826f0c6e00dc09b80ff004205dc191801b100a010402b80b1026211d424781b50e2a1c344af84b5096e02ac46580a50461015e83091c9219e47d405289cf257e59b2020c02d03b224a4597403784de00bc02081370042015c08986490c86420c92491e3014a0f9442387f3006e467c19182c121c2483c0ec966c806f00dc06980772471015e0ad81370042015c921920f237e0b04134919e80af008402b83890172490a02bc101069e0972021c02f027a041a020c0e50042056c907403b810e17e4188837e8043010c010803b0bb21c1c08780e100c609bc020849f0c020c8419282a702f203640bf40438e0e00ec307802107121d8448188e90bb2043c031811b04de0104300832500ae03fc04082d1008601a202bc021007604cc2ec811b01f20c7a021c04b233646ec041826700fe402201dc04304de00ec192812680771c1c07f8021071209bc05c876111f64db4021803b07060d04a61832500ae040c4a0810104b9015e010803b06820c84c17838904de02e47c289b32eb900ee01d834d304e00841c4826f0172486c02b8d790175015e1a6803b8e0e00841c4826f01721d84482938d04b60c9c192831b065a00ec0fe8021008609bc1c4825b064a015c19080b91f0a2e840934057868e049a021c0210e0e0c9418d832704de0e2405c8761120a4e34020821d04b60cb4021404184de0764020404380760c6c193832521b6465c9098043247e3ad445940438042242c073403b871202e486d9197242600ec0b18043247e04dc2ef80e7013e129c324817323ba09ec400404381fe))) (q (ReplayFast.packedGroup 4 0x1e03d802e8007011c01680030016083c07f8e810636000c023800b041e001c00680ff07260d2415e85430a820dba006c003008e03fc02e801d04de02c400a400b802204440564007801604440a68007002205a48a0400b8006011c1a4826f01fe002c0aa81970026020c1078543001a0eb40c7801b001e076a006c0d11f020474478400b805e001c005800c800f004400380ac801b00340ac80110a2e15540468030801b000c07f8011001a005cb848516802f011c1a480e301ba001c0f185550bf200d40d5401183ea0064008875b07660212009c00301fe065c11b818f0eb6020c107812b0a5e009c01e4011800600640cb80ff03ea0e2400981db0022063a009c04f228100460cb8011001205540a68117002d00460238003001200441a480ff01c6004c00f856303fa00ac9f6814f028a03340688124803f000c009819704de03fc008800903ea01cc0e480d5004a063c2ed8145002f046c0414013800609bc07f81f528960d640394011805e00240fa80130032007c137815b032e00a400881db0556166c00b807b020d007e0ae801f00b90066001815e802f45cc7f78267234d00566b4802e8027000c00980bf01fd004e00481f50026004600180ff00220582009c003001203fc009944b032e02bc03281490252020a009c00903ea) (q (ReplayFast.packedGroup 3 0xca018107000e0024088804b0019000e003834f000600540564003800a001c0018193002e041a006d403086203dc008400380060452003c001001a001c1c4878904de03ac05c825b265a08b48a440078002527c1c1800502b6041c0038016801b06dc002c139001e0014a228000800b02b40048003022a08740e4814b034a0d340d18361076609bc0c580b9098a00640028555041200344f54005829600142fc4019843a093c08692f6801f006409c83b3020e0d34004800f02cd006600080090ac64fb404d8138802f0b6c023401581da011a009c343008d004641a802e801f017c023400d8a9a00ba005c0b1008d) (ReplayFast.packedGroup 0 0x2167c1378003000e002c083811f000a13e400981668007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38511 : (runProg 6 (evenMask 217) (s38511,get4 s38511 0) p38511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6655 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h36 h64 h78 h84 h87 h90 h92 h93 h104 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38511 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3412,Z6874,(R u1 Z3 1)⟩,⟨Z752,(R (R Z4376 u23 23) u87 87),Z7678,Z752⟩,⟨Z1866,(R Z5068 u78 78),Z1866,Z1866⟩,⟨(R u113 Z2605 113),(R (R Z5576 u23 23) u87 87),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z158,Z3635,(R (R Z7035 u64 64) u128 128),Z158⟩,⟨(R Z1067 u29 29),Z4640,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R Z2046 u104 104),(R Z5185 u78 78),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2776,(R Z5806 u36 36),Z2776,Z2776⟩⟩,⟨⟨Z309,Z3861,(R Z7315 u16 16),Z309⟩,⟨(R (R Z1252 u84 84) u87 87),(R (R Z4816 u23 23) u87 87),(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨(R u107 Z2271 107),Z5311,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u113 Z2934 113),Z6216,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z480 u26 26),(R (R (R Z4134 u23 23) u78 78) u87 87),(R (R Z7443 u64 64) u128 128),(R Z480 u26 26)⟩,⟨(R u30 (R Z1545 u26 26) 30),(R Z4950 u84 84),(R u30 (R Z1545 u26 26) 30),(R u30 (R Z1545 u26 26) 30)⟩,⟨(R Z2457 u16 16),(R Z5474 u36 36),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u45 Z3113 45),Z6676,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3464,(R (R Z6916 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z820,(R (R Z4404 u23 23) u87 87),(R Z7818 u104 104),Z820⟩,⟨(R u45 Z1904 45),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2662,Z5668,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z195 1),Z3710,Z7104,(R u1 Z195 1)⟩,⟨(R u30 Z1106 30),Z4722,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5208 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2804,Z5872,Z2804,Z2804⟩⟩,⟨⟨(R Z352 u87 87),Z3884,(R (R Z7337 u16 16) u104 104),(R Z352 u87 87)⟩,⟨(R u90 Z1343 90),Z4863,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u45 Z2308 45),(R Z5357 u84 84),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u90 Z2979 90),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4176 u78 78),Z7489,(R u43 Z532 43)⟩,⟨Z1617,(R (R Z4972 u23 23) u87 87),Z1617,Z1617⟩,⟨(R u49 Z2505 49),Z5500,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3179 u64 64),Z6726,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3519,Z6941,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4484,(R (R Z7847 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1964,(R Z5136 u78 78),Z1964,Z1964⟩,⟨(R u49 Z2694 49),(R Z5755 u36 36),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z251,Z3762,(R Z7185 u16 16),Z251⟩,⟨Z1134,(R (R Z4759 u36 36) u78 78),Z1134,Z1134⟩,⟨(R u43 Z2212 43),(R (R Z5229 u23 23) u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2841,Z6034,Z2841,Z2841⟩⟩,⟨⟨(R Z379 u16 16),(R Z4016 u36 36),(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),(R Z379 u16 16)⟩,⟨(R u92 Z1391 92),(R Z4904 u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2325 109),(R Z5395 u84 84),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3011 43),(R (R Z6398 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4224,Z7567,(R (R Z591 u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5016,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2522,(R (R (R Z5542 u23 23) u36 36) u87 87),Z2522,Z2522⟩,⟨(R Z3258 u128 128),(R (R Z6773 u16 16) u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3578,(R (R Z6981 u64 64) u128 128),(R u1 Z101 1)⟩,⟨(R Z986 u84 84),Z4572,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1993 u104 104),(R (R Z5162 u36 36) u78 78),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2749,Z5777,Z2749,Z2749⟩⟩,⟨⟨Z283,Z3823,(R (R Z7292 u64 64) u128 128),Z283⟩,⟨Z1219,(R Z4787 u84 84),Z1219,Z1219⟩,⟨(R u107 Z2234 107),Z5271,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2870,(R (R Z6098 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R Z405 u104 104),Z4084,(R (R Z7410 u64 64) u128 128),(R Z405 u104 104)⟩,⟨(R u93 Z1507 93),Z4927,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2357 109),(R (R Z5424 u23 23) u87 87),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z6608 u104 104),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4300 u84 84),(R (R Z7631 u64 64) u128 128),(R u45 Z633 45)⟩,⟨Z1778,Z5049,Z1778,Z1778⟩,⟨(R u113 Z2554 113),(R (R Z5560 u23 23) u87 87),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3337,Z6798,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3433,(R (R Z6880 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z767,(R (R Z4384 u23 23) u87 87),Z7683,Z767⟩,⟨Z1879,(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87),Z1879,Z1879⟩,⟨(R u113 Z2616 113),(R (R Z5580 u23 23) u87 87),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z176,Z3649,(R Z7056 u16 16),Z176⟩,⟨(R Z1091 u87 87),Z4684,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2052,(R Z5189 u78 78),Z2052,Z2052⟩,⟨Z2780,(R Z5816 u36 36),Z2780,Z2780⟩⟩,⟨⟨Z328,Z3866,(R (R (R Z7319 u16 16) u64 64) u128 128),Z328⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R Z4821 u23 23) u87 87),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2275 107),(R (R (R Z5330 u23 23) u84 84) u87 87),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2947,(R (R Z6230 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u90 Z495 90),(R Z4144 u78 78),Z7469,(R u90 Z495 90)⟩,⟨Z1582,(R Z4957 u36 36),Z1582,Z1582⟩,⟨Z2474,(R Z5480 u36 36),Z2474,Z2474⟩,⟨(R u109 Z3134 109),Z6692,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,(R Z6920 u16 16),(R u65 Z32 65)⟩,⟨(R Z824 u78 78),(R (R Z4409 u23 23) u87 87),(R (R Z7831 u64 64) u128 128),(R Z824 u78 78)⟩,⟨(R u109 Z1930 109),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2671,(R Z5674 u36 36),Z2671,Z2671⟩⟩,⟨⟨Z218,Z3716,(R (R Z7157 u64 64) u128 128),Z218⟩,⟨Z1111,Z4736,Z1111,Z1111⟩,⟨Z2175,Z5215,Z2175,Z2175⟩,⟨Z2818,Z5972,Z2818,Z2818⟩⟩,⟨⟨Z357,Z3926,(R Z7341 u16 16),Z357⟩,⟨(R u90 Z1353 90),Z4867,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 Z2312 45),(R Z5362 u84 84),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u90 Z2985 90),Z6304,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4188 u78 78),Z7507,(R u107 Z548 107)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z4976 u23 23) u87 87),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2509 113),Z5506,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3206 u94 94) u128 128),Z6736,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3545,Z6954,(R u65 Z66 65)⟩,⟨(R Z905 u26 26),Z4502,(R (R Z7852 u64 64) u128 128),(R Z905 u26 26)⟩,⟨Z1968,(R Z5150 u78 78),Z1968,Z1968⟩,⟨(R u113 Z2714 113),(R Z5760 u36 36),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z258,Z3767,(R (R Z7226 u64 64) u128 128),Z258⟩,⟨(R Z1143 u94 94),(R Z4766 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u43 Z2221 43),(R (R Z5233 u23 23) u87 87),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2847,Z6044,Z2847,Z2847⟩⟩,⟨⟨Z384,Z4041,(R (R (R Z7391 u16 16) u64 64) u128 128),Z384⟩,⟨Z1412,(R (R Z4912 u36 36) u78 78),Z1412,Z1412⟩,⟨Z2329,(R Z5402 u84 84),Z2329,Z2329⟩,⟨(R u107 Z3031 107),(R Z6428 u104 104),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z602,Z4246,(R (R Z7577 u64 64) u128 128),Z602⟩,⟨(R Z1754 u36 36),Z5020,(R Z1754 u36 36),(R Z1754 u36 36)⟩,⟨(R u49 Z2526 49),(R (R Z5546 u23 23) u87 87),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3263,(R Z6777 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3608,Z7017,(R u65 Z116 65)⟩,⟨Z993,Z4584,Z993,Z993⟩,⟨Z1999,(R Z5167 u78 78),Z1999,Z1999⟩,⟨Z2757,Z5783,Z2757,Z2757⟩⟩,⟨⟨Z292,Z3829,(R Z7299 u16 16),Z292⟩,⟨(R Z1223 u23 23),(R Z4794 u84 84),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 Z2239 107),Z5276,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2888 u128 128),Z6116,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z429,Z4104,Z7418,Z429⟩,⟨(R (R u93 Z1514 93) u94 94),Z4933,(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u109 Z2363 109),(R (R Z5428 u23 23) u87 87),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3078 u28 28) u64 64),Z6638,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4312 u84 84),(R (R Z7642 u64 64) u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1782,Z5053,Z1782,Z1782⟩,⟨(R u113 Z2558 113),(R (R Z5564 u23 23) u87 87),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3353,(R (R Z6805 u64 64) u128 128),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3439,Z6889,(R u65 Z20 65)⟩,⟨Z775,(R (R Z4392 u23 23) u87 87),Z7714,Z775⟩,⟨(R Z1886 u104 104),(R (R Z5083 u78 78) u84 84),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2633,(R (R Z5584 u23 23) u87 87),Z2633,Z2633⟩⟩,⟨⟨Z185,Z3675,Z7069,Z185⟩,⟨Z1098,Z4700,Z1098,Z1098⟩,⟨Z2059,(R (R Z5199 u36 36) u84 84),Z2059,Z2059⟩,⟨Z2784,Z5842,Z2784,Z2784⟩⟩,⟨⟨Z335,Z3874,(R (R Z7326 u16 16) u104 104),Z335⟩,⟨(R u93 (R u90 Z1286 90) 93),(R (R Z4825 u23 23) u87 87),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨Z2294,(R (R (R Z5334 u23 23) u84 84) u87 87),Z2294,Z2294⟩,⟨Z2958,(R Z6240 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4154 u36 36) u78 78),(R (R (R Z7478 u64 64) u104 104) u128 128),(R u90 Z505 90)⟩,⟨(R u93 Z1601 93),Z4962,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R (R Z2485 u104 104) u128 128),Z5486,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨(R u109 Z3143 109),(R (R Z6700 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3496,(R Z6928 u16 16),(R u1 Z37 1)⟩,⟨Z828,(R (R Z4413 u23 23) u87 87),(R Z7837 u104 104),Z828⟩,⟨Z1946,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1946,Z1946⟩,⟨(R Z2678 u84 84),Z5697,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3735,(R (R Z7169 u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R u30 Z1115 30),Z4747,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2195,Z5219,Z2195,Z2195⟩,⟨Z2830,Z6000,Z2830,Z2830⟩⟩,⟨⟨Z365,Z3990,(R Z7372 u16 16),Z365⟩,⟨Z1374,(R Z4872 u36 36),Z1374,Z1374⟩,⟨(R u109 Z2316 109),(R Z5377 u84 84),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u90 Z2990 90),Z6336,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4198 u23 23) u87 87),Z7547,(R u107 Z557 107)⟩,⟨(R u92 Z1668 92),(R Z4993 u36 36),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u113 Z2513 113),(R (R Z5524 u23 23) u87 87),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3210 u94 94) u128 128),Z6749,(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3553,Z6967,(R u65 Z70 65)⟩,⟨(R u90 Z926 90),Z4509,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1979,(R Z5154 u78 78),Z1979,Z1979⟩,⟨(R u113 Z2725 113),Z5766,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z267,Z3774,Z7267,Z267⟩,⟨Z1201,(R (R Z4770 u23 23) u87 87),Z1201,Z1201⟩,⟨(R u43 Z2225 43),Z5252,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2856,Z6072,Z2856,Z2856⟩⟩,⟨⟨Z391,(R Z4052 u78 78),(R (R (R Z7397 u16 16) u64 64) u128 128),Z391⟩,⟨(R u92 Z1446 92),(R Z4917 u78 78),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u45 Z2333 45),(R Z5410 u84 84),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u107 Z3041 107),(R (R Z6448 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u92 Z610 92),(R (R (R Z4257 u23 23) u84 84) u87 87),(R (R Z7617 u64 64) u128 128),(R u92 Z610 92)⟩,⟨Z1769,(R Z5028 u36 36),Z1769,Z1769⟩,⟨(R u49 Z2530 49),(R (R Z5550 u23 23) u87 87),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3321,Z6781,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,(R Z7023 u104 104),(R u65 Z126 65)⟩,⟨Z1001,(R Z4600 u36 36),Z1001,Z1001⟩,⟨Z2018,(R Z5173 u78 78),Z2018,Z2018⟩,⟨Z2768,(R Z5789 u36 36),Z2768,Z2768⟩⟩,⟨⟨(R Z297 u78 78),Z3842,(R Z7303 u16 16),(R Z297 u78 78)⟩,⟨Z1241,(R (R Z4799 u23 23) u87 87),Z1241,Z1241⟩,⟨(R u43 Z2243 43),Z5300,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z2892 u104 104) u128 128),(R Z6148 u104 104),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨Z459,Z4112,Z7426,Z459⟩,⟨(R u93 Z1518 93),(R (R (R Z4938 u23 23) u84 84) u87 87),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5446,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3092,(R (R Z6650 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u30 Z688 30),Z4340,Z7668,(R u30 Z688 30)⟩,⟨(R Z1807 u36 36),(R Z5058 u78 78),(R Z1807 u36 36),(R Z1807 u36 36)⟩,⟨(R u49 Z2578 49),(R (R Z5568 u23 23) u87 87),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3375,Z6824,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,(R Z6901 u16 16),(R u65 Z24 65)⟩,⟨Z810,(R (R Z4400 u23 23) u87 87),(R (R (R Z7807 u64 64) u104 104) u128 128),Z810⟩,⟨Z1890,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1890,Z1890⟩,⟨Z2650,Z5664,Z2650,Z2650⟩⟩,⟨⟨(R Z191 u84 84),Z3686,(R (R Z7094 u64 64) u128 128),(R Z191 u84 84)⟩,⟨Z1102,Z4713,Z1102,Z1102⟩,⟨Z2069,(R Z5204 u84 84),Z2069,Z2069⟩,⟨Z2789,Z5859,Z2789,Z2789⟩⟩,⟨⟨Z348,Z3880,(R (R (R Z7331 u16 16) u64 64) u128 128),Z348⟩,⟨(R u92 (R u90 Z1336 90) 92),Z4848,(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u45 Z2301 45),(R (R (R Z5338 u23 23) u84 84) u87 87),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2971 u26 26),(R Z6276 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4166 u78 78),Z7483,(R u43 Z519 43)⟩,⟨Z1608,(R (R Z4967 u23 23) u87 87),Z1608,Z1608⟩,⟨(R u49 Z2492 49),Z5495,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6712 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,Z6934,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4420 u23 23) u87 87),(R (R (R Z7842 u64 64) u104 104) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1955,(R Z5130 u78 78),Z1955,Z1955⟩,⟨(R u49 Z2682 49),Z5705,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3758,(R Z7175 u16 16),(R u65 Z239 65)⟩,⟨Z1127,(R Z4751 u78 78),Z1127,Z1127⟩,⟨Z2203,(R (R Z5225 u23 23) u87 87),Z2203,Z2203⟩,⟨(R Z2837 u87 87),Z6024,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z3995 u23 23) u87 87),(R (R Z7383 u16 16) u104 104),(R Z374 u16 16)⟩,⟨(R Z1384 u28 28),Z4900,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2321 109),(R (R Z5388 u36 36) u84 84),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2999,Z6372,Z2999,Z2999⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4208,(R (R Z7560 u64 64) u128 128),(R (R Z586 u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5001,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z5528 u23 23) u87 87),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3235 u64 64),(R Z6764 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3560,Z6977,(R u1 Z89 1)⟩,⟨(R Z959 u23 23),Z4558,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1989,(R (R Z5158 u36 36) u78 78),Z1989,Z1989⟩,⟨Z2736,Z5772,Z2736,Z2736⟩⟩,⟨⟨Z272,Z3810,(R Z7279 u104 104),Z272⟩,⟨Z1215,Z4781,Z1215,Z1215⟩,⟨(R u107 Z2229 107),Z5257,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2864 u64 64),Z6086,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z401 u104 104),Z4062,(R Z7405 u104 104),(R Z401 u104 104)⟩,⟨(R u92 (R u90 Z1455 90) 92),(R Z4921 u84 84),(R u92 (R u90 Z1455 90) 92),(R u92 (R u90 Z1455 90) 92)⟩,⟨(R u45 Z2337 45),(R (R Z5419 u23 23) u87 87),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3047,(R (R Z6490 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u45 Z622 45),(R Z4268 u84 84),(R (R (R Z7622 u64 64) u104 104) u128 128),(R u45 Z622 45)⟩,⟨Z1773,Z5043,Z1773,Z1773⟩,⟨(R u113 Z2550 113),(R (R (R Z5556 u23 23) u36 36) u87 87),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3325,Z6790,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z139,Z3618,(R (R Z7030 u64 64) u128 128),Z139⟩,⟨(R Z1015 u28 28),(R Z4620 u36 36),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z2038,(R Z5179 u78 78),Z2038,Z2038⟩,⟨Z2772,(R Z5797 u36 36),Z2772,Z2772⟩⟩,⟨⟨Z302,Z3854,(R Z7307 u16 16),Z302⟩,⟨(R (R Z1248 u84 84) u87 87),Z4810,(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨(R u43 Z2249 43),Z5307,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2916,(R (R Z6168 u64 64) u128 128),Z2916,Z2916⟩⟩,⟨⟨Z470,(R Z4124 u78 78),Z7431,Z470⟩,⟨(R u30 Z1539 30),(R Z4946 u84 84),(R u30 Z1539 30),(R u30 Z1539 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5451,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3099 u128 128),(R Z6660 u104 104),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4359,(R Z7674 u104 104),(R Z747 u16 16)⟩,⟨(R u107 Z1827 107),(R (R Z5064 u36 36) u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2591 49),(R (R Z5572 u23 23) u87 87),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3395,(R (R Z6862 u64 64) u128 128),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,Z6875,(R u1 Z4 1)⟩,⟨Z755,(R (R Z4381 u23 23) u87 87),Z7679,Z755⟩,⟨Z1867,(R Z5069 u78 78),Z1867,Z1867⟩,⟨(R u113 Z2612 113),(R (R Z5577 u23 23) u87 87),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3637,(R (R Z7036 u64 64) u128 128),(R Z164 u36 36)⟩,⟨(R u93 Z1076 93),Z4648,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2047 u104 104),(R Z5186 u78 78),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2777,(R Z5807 u36 36),Z2777,Z2777⟩⟩,⟨⟨Z315,Z3862,(R Z7316 u16 16),Z315⟩,⟨Z1254,(R (R (R Z4817 u23 23) u36 36) u87 87),Z1254,Z1254⟩,⟨(R u107 Z2272 107),Z5312,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u113 Z2937 113),Z6218,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z484 u26 26),(R (R (R Z4135 u23 23) u78 78) u87 87),Z7463,(R Z484 u26 26)⟩,⟨Z1572,(R Z4951 u84 84),Z1572,Z1572⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5476 u36 36),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u45 Z3117 45),Z6684,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3465,(R Z6917 u16 16),(R u65 Z29 65)⟩,⟨Z821,(R (R Z4405 u23 23) u87 87),(R Z7819 u104 104),Z821⟩,⟨(R u109 Z1918 109),(R (R (R (R Z5106 u23 23) u36 36) u78 78) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2665,Z5669,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z199 1),Z3712,(R Z7112 u104 104),(R u1 Z199 1)⟩,⟨Z1108,Z4732,Z1108,Z1108⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5210,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2813 u23 23),Z5956,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z353,Z3885,(R Z7338 u16 16),Z353⟩,⟨(R u92 (R u90 Z1347 90) 92),Z4864,(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u45 Z2309 45),(R Z5358 u84 84),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u90 Z2982 90),Z6296,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4178 u78 78),Z7496,(R u107 Z542 107)⟩,⟨(R Z1623 u87 87),(R (R Z4973 u23 23) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2506 113),Z5501,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3189,Z6727,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3521,Z6942,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4492,(R (R Z7848 u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1965,(R Z5137 u78 78),Z1965,Z1965⟩,⟨(R u113 Z2708 113),(R Z5756 u36 36),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z255,Z3763,(R Z7186 u16 16),Z255⟩,⟨Z1137,(R Z4760 u78 78),Z1137,Z1137⟩,⟨(R u43 Z2213 43),(R (R Z5230 u23 23) u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2843,Z6036,Z2843,Z2843⟩⟩,⟨⟨Z380,Z4020,(R Z7388 u16 16),Z380⟩,⟨(R u92 Z1392 92),(R (R Z4905 u78 78) u84 84),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 Z2326 109),(R Z5396 u84 84),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u43 Z3016 43),(R (R Z6400 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z593,Z4232,(R Z7572 u104 104),Z593⟩,⟨Z1731,Z5017,Z1731,Z1731⟩,⟨(R u49 Z2523 49),(R (R Z5543 u23 23) u87 87),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3260 u128 128),(R Z6774 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3598,Z7011,(R u1 Z102 1)⟩,⟨(R Z988 u87 87),Z4576,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1994,(R (R Z5163 u36 36) u78 78),Z1994,Z1994⟩,⟨Z2750,Z5779,Z2750,Z2750⟩⟩,⟨⟨Z285,Z3826,(R Z7293 u16 16),Z285⟩,⟨Z1220,(R (R Z4790 u36 36) u84 84),Z1220,Z1220⟩,⟨(R u107 Z2235 107),Z5272,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2873,(R (R Z6100 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u1 Z414 1),(R Z4088 u36 36),Z7411,(R u1 Z414 1)⟩,⟨(R u93 Z1509 93),Z4929,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2358 109),(R (R Z5425 u23 23) u87 87),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3075 u28 28) u64 64),Z6612,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4305 u84 84),(R (R Z7632 u64 64) u128 128),(R u109 Z657 109)⟩,⟨Z1779,Z5050,Z1779,Z1779⟩,⟨(R u113 Z2555 113),(R (R Z5561 u23 23) u87 87),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3339,Z6801,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3434,(R (R Z6882 u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z772,(R (R (R Z4385 u23 23) u36 36) u87 87),(R (R Z7684 u64 64) u128 128),Z772⟩,⟨Z1883,(R (R Z5076 u78 78) u84 84),Z1883,Z1883⟩,⟨(R u113 Z2617 113),(R (R Z5581 u23 23) u87 87),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z178,Z3671,(R Z7064 u16 16),Z178⟩,⟨Z1095,Z4688,Z1095,Z1095⟩,⟨Z2053,(R Z5192 u78 78),Z2053,Z2053⟩,⟨Z2781,Z5828,Z2781,Z2781⟩⟩,⟨⟨Z330,Z3868,(R Z7320 u16 16),Z330⟩,⟨(R u93 (R u90 Z1281 90) 93),(R (R Z4822 u23 23) u87 87),(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨(R u107 Z2276 107),(R (R (R (R Z5331 u23 23) u36 36) u84 84) u87 87),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2949,(R (R Z6232 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u90 Z499 90),(R Z4150 u78 78),(R Z7474 u104 104),(R u90 Z499 90)⟩,⟨Z1591,Z4958,Z1591,Z1591⟩,⟨(R (R Z2482 u104 104) u128 128),Z5483,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R u109 Z3137 109),Z6694,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,(R Z6925 u16 16),(R u65 Z34 65)⟩,⟨(R Z825 u78 78),(R (R Z4410 u23 23) u87 87),(R Z7833 u104 104),(R Z825 u78 78)⟩,⟨(R u109 Z1931 109),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2675,(R Z5678 u36 36),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z221 65),Z3718,(R Z7159 u104 104),(R u65 Z221 65)⟩,⟨(R u30 Z1112 30),(R (R Z4737 u23 23) u87 87),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2176,Z5216,Z2176,Z2176⟩,⟨Z2819,Z5976,Z2819,Z2819⟩⟩,⟨⟨Z359,Z3976,(R (R (R Z7342 u16 16) u64 64) u128 128),Z359⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4868 u36 36),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 Z2313 109),(R (R Z5373 u36 36) u84 84),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u90 Z2987 90),Z6320,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u107 Z551 107),Z4193,Z7508,(R u107 Z551 107)⟩,⟨(R u92 Z1656 92),(R (R Z4977 u23 23) u87 87),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u113 Z2510 113),Z5508,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3207 u94 94) u128 128),Z6744,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3546,Z6955,(R u65 Z67 65)⟩,⟨Z906,Z4504,Z906,Z906⟩,⟨Z1969,(R Z5151 u78 78),Z1969,Z1969⟩,⟨(R u113 Z2718 113),Z5762,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z261,Z3769,(R Z7232 u104 104),Z261⟩,⟨(R Z1145 u94 94),(R Z4767 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u43 Z2222 43),(R (R Z5234 u23 23) u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2850,Z6048,Z2850,Z2850⟩⟩,⟨⟨Z385,Z4043,(R Z7392 u16 16),Z385⟩,⟨(R u92 (R u90 Z1440 90) 92),(R Z4913 u78 78),(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,⟨(R u45 Z2330 45),(R Z5405 u84 84),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3033 107),Z6432,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u92 Z603 92),Z4247,Z7584,(R u92 Z603 92)⟩,⟨(R Z1755 u36 36),(R Z5023 u36 36),(R Z1755 u36 36),(R Z1755 u36 36)⟩,⟨(R u49 Z2527 49),(R (R Z5547 u23 23) u87 87),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3317,(R (R (R Z6778 u16 16) u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3609,Z7018,(R u65 Z117 65)⟩,⟨Z995,Z4588,Z995,Z995⟩,⟨Z2006,(R Z5168 u78 78),Z2006,Z2006⟩,⟨Z2762,Z5786,Z2762,Z2762⟩⟩,⟨⟨(R Z294 u78 78),Z3830,(R Z7300 u16 16),(R Z294 u78 78)⟩,⟨(R Z1224 u23 23),(R Z4795 u84 84),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u107 Z2240 107),(R Z5279 u36 36),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2889 u104 104),Z6124,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u65 Z440 65),Z4105,Z7419,(R u65 Z440 65)⟩,⟨(R (R u93 Z1515 93) u94 94),Z4934,(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R Z2381 u78 78),(R (R Z5429 u23 23) u87 87),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3080,Z6640,Z3080,Z3080⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4314 u23 23) u87 87),Z7662,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1784,Z5054,Z1784,Z1784⟩,⟨Z2574,(R (R Z5565 u23 23) u87 87),Z2574,Z2574⟩,⟨Z3357,Z6806,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R Z6895 u104 104),(R u65 Z21 65)⟩,⟨Z776,(R (R Z4396 u23 23) u87 87),(R (R Z7726 u64 64) u128 128),Z776⟩,⟨Z1887,(R (R Z5085 u78 78) u84 84),Z1887,Z1887⟩,⟨Z2637,(R (R Z5585 u23 23) u87 87),Z2637,Z2637⟩⟩,⟨⟨(R Z188 u84 84),Z3680,Z7077,(R Z188 u84 84)⟩,⟨Z1099,Z4704,Z1099,Z1099⟩,⟨Z2063,(R Z5200 u84 84),Z2063,Z2063⟩,⟨Z2785,Z5848,Z2785,Z2785⟩⟩,⟨⟨Z341,Z3875,(R Z7327 u16 16),Z341⟩,⟨(R u93 (R u90 Z1287 90) 93),Z4839,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u45 Z2298 45),(R (R (R Z5335 u23 23) u84 84) u87 87),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2960,(R Z6248 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4156 u36 36) u78 78),Z7479,(R Z507 u78 78)⟩,⟨(R u93 Z1602 93),Z4963,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R (R Z2486 u104 104) u128 128),Z5487,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,⟨(R u109 Z3145 109),(R (R Z6706 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,(R Z6930 u16 16),(R u1 Z38 1)⟩,⟨(R Z829 u78 78),(R (R Z4414 u23 23) u87 87),(R Z7838 u104 104),(R Z829 u78 78)⟩,⟨Z1949,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1949,Z1949⟩,⟨(R Z2679 u84 84),Z5698,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3737,(R (R Z7171 u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1122,Z4748,Z1122,Z1122⟩,⟨Z2196,Z5220,Z2196,Z2196⟩,⟨Z2834,Z6012,Z2834,Z2834⟩⟩,⟨⟨Z366,Z3992,(R (R (R Z7376 u16 16) u64 64) u128 128),Z366⟩,⟨(R Z1381 u28 28),(R Z4873 u36 36),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2317 109),(R Z5378 u84 84),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u90 Z2991 90),(R (R Z6346 u64 64) u128 128),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4199 u23 23) u87 87),(R Z7552 u104 104),(R u107 Z558 107)⟩,⟨(R (R Z1675 u94 94) u128 128),Z4997,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2514 113),(R (R Z5525 u23 23) u87 87),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3211,Z6750,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3555,(R (R Z6970 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R u90 Z927 90),Z4512,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1986,(R Z5155 u78 78),Z1986,Z1986⟩,⟨(R u113 Z2726 113),Z5767,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z268,Z3794,(R (R Z7271 u64 64) u128 128),Z268⟩,⟨Z1212,Z4772,Z1212,Z1212⟩,⟨(R u107 Z2226 107),Z5253,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2859,Z6074,Z2859,Z2859⟩⟩,⟨⟨Z393,Z4056,Z7398,Z393⟩,⟨(R u92 Z1449 92),(R Z4918 u78 78),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u45 Z2334 45),(R Z5414 u84 84),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3042 107),Z6478,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u92 Z611 92),(R (R (R Z4258 u23 23) u84 84) u87 87),(R Z7618 u104 104),(R u92 Z611 92)⟩,⟨Z1770,Z5032,Z1770,Z1770⟩,⟨(R u49 Z2531 49),(R (R (R Z5553 u23 23) u36 36) u87 87),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3322,Z6785,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,(R Z7024 u104 104),(R u65 Z127 65)⟩,⟨Z1002,(R Z4604 u36 36),Z1002,Z1002⟩,⟨Z2020,(R Z5175 u78 78),Z2020,Z2020⟩,⟨Z2769,(R Z5791 u36 36),Z2769,Z2769⟩⟩,⟨⟨(R Z298 u78 78),Z3843,(R Z7304 u16 16),(R Z298 u78 78)⟩,⟨Z1242,Z4801,Z1242,Z1242⟩,⟨(R u43 Z2245 43),Z5301,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2893,Z6152,Z2893,Z2893⟩⟩,⟨⟨Z460,Z4116,(R Z7428 u104 104),Z460⟩,⟨(R u30 Z1533 30),(R Z4940 u84 84),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5448,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u92 Z3093 92),(R (R Z6652 u64 64) u128 128),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R Z693 u16 16),Z4350,Z7669,(R Z693 u16 16)⟩,⟨(R u107 Z1815 107),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),(R (R Z5569 u23 23) u87 87),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3378,Z6826,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,Z6902,(R u65 Z25 65)⟩,⟨Z811,(R (R Z4401 u23 23) u87 87),(R (R Z7811 u64 64) u128 128),Z811⟩,⟨(R u45 Z1892 45),(R Z5090 u78 78),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2651 u36 36),Z5665,(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨(R Z192 u84 84),Z3688,(R Z7101 u104 104),(R Z192 u84 84)⟩,⟨(R u30 Z1103 30),Z4715,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5205 u84 84),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2792,Z5864,Z2792,Z2792⟩⟩,⟨⟨(R Z349 u87 87),Z3881,(R Z7332 u16 16),(R Z349 u87 87)⟩,⟨(R u92 (R u90 Z1337 90) 92),(R Z4859 u36 36),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u45 Z2303 45),(R (R (R Z5339 u23 23) u84 84) u87 87),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2973,(R Z6278 u16 16),Z2973,Z2973⟩⟩,⟨⟨(R u43 Z521 43),(R Z4168 u78 78),(R (R Z7485 u64 64) u128 128),(R u43 Z521 43)⟩,⟨(R u93 Z1610 93),(R (R Z4969 u23 23) u87 87),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2495 49),Z5496,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3158,Z6713,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,Z6938,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4474,Z7843,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1956,(R Z5132 u78 78),Z1956,Z1956⟩,⟨(R u49 Z2688 49),Z5707,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z244,Z3759,(R Z7176 u16 16),Z244⟩,⟨Z1128,(R (R (R Z4754 u23 23) u78 78) u87 87),Z1128,Z1128⟩,⟨Z2204,(R (R (R Z5226 u23 23) u36 36) u87 87),Z2204,Z2204⟩,⟨(R Z2838 u87 87),(R (R Z6026 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z3996 u23 23) u87 87),(R (R Z7384 u16 16) u104 104),(R Z375 u16 16)⟩,⟨(R Z1385 u28 28),Z4901,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2322 109),(R (R Z5389 u36 36) u84 84),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u43 Z3005 43),Z6376,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z587 u16 16),Z4216,(R (R Z7563 u64 64) u128 128),(R Z587 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5012 u36 36),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z5529 u23 23) u87 87),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3236 u64 64),(R Z6765 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3561,Z6978,(R u1 Z91 1)⟩,⟨(R (R Z983 u84 84) u87 87),Z4560,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R Z1990 u104 104),(R (R Z5159 u36 36) u78 78),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2737,Z5773,Z2737,Z2737⟩⟩,⟨⟨Z273,Z3813,(R (R Z7286 u64 64) u128 128),Z273⟩,⟨Z1216,Z4782,Z1216,Z1216⟩,⟨(R u107 Z2230 107),(R Z5268 u36 36),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2865 u64 64),Z6092,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z402 u104 104),Z4063,Z7406,(R Z402 u104 104)⟩,⟨(R u92 (R Z1464 u84 84) 92),Z4922,(R u92 (R Z1464 u84 84) 92),(R u92 (R Z1464 u84 84) 92)⟩,⟨(R u45 Z2338 45),(R (R Z5421 u23 23) u87 87),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3052,(R (R Z6492 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4280 u36 36) u84 84),Z7624,(R u45 Z625 45)⟩,⟨Z1775,Z5044,Z1775,Z1775⟩,⟨(R u113 Z2551 113),(R (R (R Z5557 u23 23) u36 36) u87 87),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3326,(R (R Z6792 u64 64) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z141,Z3619,Z7031,Z141⟩,⟨(R (R Z1063 u23 23) u29 29),Z4628,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z2041,(R Z5181 u78 78),Z2041,Z2041⟩,⟨Z2773,(R Z5798 u36 36),Z2773,Z2773⟩⟩,⟨⟨Z304,Z3858,(R Z7308 u16 16),Z304⟩,⟨(R (R Z1249 u84 84) u87 87),Z4811,(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨(R u43 Z2252 43),Z5308,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u113 Z2921 113),(R Z6172 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z472,(R (R Z4125 u78 78) u84 84),Z7432,Z472⟩,⟨(R u30 (R (R Z1540 u26 26) u29 29) 30),(R Z4947 u84 84),(R u30 (R (R Z1540 u26 26) u29 29) 30),(R u30 (R (R Z1540 u26 26) u29 29) 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5452,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3105,(R Z6664 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4373 u23 23) u87 87),(R Z7675 u104 104),(R Z748 u16 16)⟩,⟨(R u107 Z1828 107),(R Z5065 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2602 113),(R (R Z5573 u23 23) u87 87),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3397,(R (R Z6868 u64 64) u128 128),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3418,(R (R Z6877 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z756,(R (R Z4382 u23 23) u87 87),(R (R Z7681 u64 64) u128 128),Z756⟩,⟨Z1877,(R Z5071 u78 78),Z1877,Z1877⟩,⟨(R u113 Z2613 113),(R (R Z5578 u23 23) u87 87),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z172,Z3639,(R (R Z7052 u64 64) u128 128),Z172⟩,⟨(R u93 Z1077 93),Z4676,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2048,(R Z5187 u78 78),Z2048,Z2048⟩,⟨Z2778,(R Z5813 u36 36),Z2778,Z2778⟩⟩,⟨⟨Z318,Z3863,(R Z7317 u16 16),Z318⟩,⟨(R (R Z1275 u26 26) u29 29),(R (R Z4818 u23 23) u87 87),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R u107 Z2273 107),(R (R (R Z5313 u23 23) u84 84) u87 87),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2942,Z6220,Z2942,Z2942⟩⟩,⟨⟨(R u90 Z488 90),(R (R (R Z4136 u23 23) u78 78) u87 87),Z7464,(R u90 Z488 90)⟩,⟨Z1578,(R (R Z4952 u23 23) u87 87),Z1578,Z1578⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5478 u36 36),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u45 Z3119 45),(R (R Z6686 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3467,(R Z6918 u16 16),(R u65 Z30 65)⟩,⟨Z822,(R (R Z4407 u23 23) u87 87),(R (R (R Z7822 u64 64) u104 104) u128 128),Z822⟩,⟨(R u109 Z1924 109),(R (R (R Z5107 u23 23) u78 78) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2666,Z5670,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z200 1),Z3713,Z7114,(R u1 Z200 1)⟩,⟨(R u30 Z1109 30),(R Z4733 u78 78),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5213 u36 36),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2815,Z5960,Z2815,Z2815⟩⟩,⟨⟨Z354,Z3886,(R Z7339 u16 16),Z354⟩,⟨(R u92 (R u90 Z1348 90) 92),Z4865,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u45 Z2310 45),(R Z5360 u84 84),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2983,Z6300,Z2983,Z2983⟩⟩,⟨⟨(R u107 Z545 107),(R Z4180 u78 78),(R (R Z7500 u64 64) u128 128),(R u107 Z545 107)⟩,⟨Z1625,(R (R Z4974 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u113 Z2507 113),Z5502,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3201,(R (R Z6730 u64 64) u128 128),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3522,Z6944,(R u65 Z64 65)⟩,⟨Z883,Z4496,(R (R Z7850 u64 64) u128 128),Z883⟩,⟨Z1966,(R (R Z5148 u36 36) u78 78),Z1966,Z1966⟩,⟨(R u113 Z2712 113),(R Z5757 u36 36),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z256,Z3764,(R (R (R Z7187 u16 16) u64 64) u128 128),Z256⟩,⟨Z1140,(R Z4763 u78 78),Z1140,Z1140⟩,⟨(R u43 Z2214 43),(R (R Z5231 u23 23) u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2844,(R Z6038 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z381,Z4032,(R Z7389 u16 16),Z381⟩,⟨(R u92 Z1394 92),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2327 109),(R Z5398 u84 84),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u43 Z3018 43),Z6404,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u92 Z594 92),Z4240,Z7573,(R u92 Z594 92)⟩,⟨Z1748,Z5018,Z1748,Z1748⟩,⟨(R u49 Z2524 49),(R (R Z5544 u23 23) u87 87),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3261 u128 128),(R Z6775 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3601,Z7012,(R u1 Z104 1)⟩,⟨Z990,Z4578,Z990,Z990⟩,⟨(R Z1995 u104 104),(R (R Z5164 u36 36) u78 78),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2754,Z5781,Z2754,Z2754⟩⟩,⟨⟨Z286,Z3827,(R Z7294 u16 16),Z286⟩,⟨Z1221,(R Z4791 u84 84),Z1221,Z1221⟩,⟨(R u107 Z2236 107),Z5273,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2879,(R Z6108 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u1 Z420 1),Z4092,Z7412,(R u1 Z420 1)⟩,⟨(R u93 Z1510 93),Z4931,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2360 109),(R (R Z5426 u23 23) u87 87),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3076 u28 28),Z6620,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4306 u84 84),(R Z7637 u104 104),(R u109 Z659 109)⟩,⟨Z1780,Z5051,Z1780,Z1780⟩,⟨(R u113 Z2556 113),(R (R Z5562 u23 23) u87 87),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3351,Z6802,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3436,(R (R Z6883 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z773,(R (R (R Z4387 u23 23) u36 36) u87 87),(R (R Z7686 u64 64) u128 128),Z773⟩,⟨(R Z1884 u104 104),(R (R (R Z5079 u36 36) u78 78) u84 84),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2626,(R (R Z5582 u23 23) u87 87),Z2626,Z2626⟩⟩,⟨⟨Z180,Z3672,(R Z7065 u16 16),Z180⟩,⟨Z1096,Z4692,Z1096,Z1096⟩,⟨Z2057,(R (R (R Z5194 u23 23) u84 84) u87 87),Z2057,Z2057⟩,⟨Z2782,Z5830,Z2782,Z2782⟩⟩,⟨⟨Z331,Z3870,(R Z7321 u16 16),Z331⟩,⟨(R u90 Z1283 90),(R (R Z4823 u23 23) u87 87),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2277 107),(R (R (R Z5332 u23 23) u84 84) u87 87),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2952,(R Z6234 u16 16),Z2952,Z2952⟩⟩,⟨⟨Z500,(R Z4152 u78 78),(R Z7475 u104 104),Z500⟩,⟨(R (R Z1593 u23 23) u29 29),Z4960,(R (R Z1593 u23 23) u29 29),(R (R Z1593 u23 23) u29 29)⟩,⟨(R Z2483 u104 104),Z5484,(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨(R u109 Z3139 109),Z6696,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z35,Z3493,(R (R Z6926 u16 16) u104 104),Z35⟩,⟨(R Z826 u78 78),(R (R Z4411 u23 23) u87 87),(R Z7834 u104 104),(R Z826 u78 78)⟩,⟨Z1939,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1939,Z1939⟩,⟨(R Z2676 u84 84),Z5685,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u65 Z225 65),Z3719,(R (R (R Z7162 u64 64) u104 104) u128 128),(R u65 Z225 65)⟩,⟨(R u30 Z1113 30),Z4739,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2177,Z5217,Z2177,Z2177⟩,⟨Z2821,Z5980,Z2821,Z2821⟩⟩,⟨⟨Z360,(R Z3980 u78 78),(R Z7348 u16 16),Z360⟩,⟨Z1360,(R Z4869 u36 36),Z1360,Z1360⟩,⟨(R u109 Z2314 109),(R Z5374 u84 84),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u90 Z2988 90),Z6332,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u107 Z554 107),Z4195,(R (R Z7511 u64 64) u128 128),(R u107 Z554 107)⟩,⟨(R u92 Z1657 92),(R (R Z4978 u23 23) u87 87),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u113 Z2511 113),(R (R Z5522 u23 23) u87 87),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z6747 u64 64) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3547,(R (R Z6958 u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R Z907 u26 26),Z4506,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1975,(R Z5152 u78 78),Z1975,Z1975⟩,⟨(R u113 Z2719 113),Z5763,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z262,Z3771,Z7234,Z262⟩,⟨(R Z1146 u94 94),(R Z4768 u84 84),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u43 Z2223 43),Z5248,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2852,Z6054,Z2852,Z2852⟩⟩,⟨⟨Z387,Z4044,(R (R (R Z7394 u16 16) u64 64) u128 128),Z387⟩,⟨(R u92 (R u90 Z1442 90) 92),(R Z4915 u78 78),(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨(R u45 Z2331 45),(R Z5406 u84 84),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3035 107),Z6444,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u92 Z605 92),Z4248,Z7613,(R u92 Z605 92)⟩,⟨Z1756,(R Z5025 u36 36),Z1756,Z1756⟩,⟨(R u49 Z2528 49),(R (R Z5548 u23 23) u87 87),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3318,Z6779,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3610,(R (R Z7021 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z996,(R Z4592 u36 36),Z996,Z996⟩,⟨Z2015,(R Z5171 u78 78),Z2015,Z2015⟩,⟨Z2763,Z5787,Z2763,Z2763⟩⟩,⟨⟨(R Z295 u78 78),Z3831,(R (R Z7301 u16 16) u104 104),(R Z295 u78 78)⟩,⟨(R Z1226 u23 23),(R Z4796 u84 84),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 Z2241 107),Z5298,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z2890 u104 104) u128 128),Z6140,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z443 65),Z4107,(R (R Z7422 u64 64) u128 128),(R u65 Z443 65)⟩,⟨(R (R u93 Z1516 93) u94 94),Z4935,(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5430 u23 23) u87 87),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u92 Z3082 92),Z6646,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R u30 Z677 30),(R (R Z4316 u23 23) u87 87),(R (R Z7666 u64 64) u128 128),(R u30 Z677 30)⟩,⟨(R u43 Z1801 43),Z5055,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2575,(R (R Z5566 u23 23) u87 87),Z2575,Z2575⟩,⟨Z3361,Z6813,Z3361,Z3361⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,Z6896,(R u65 Z22 65)⟩,⟨Z808,(R (R Z4397 u23 23) u87 87),Z7798,Z808⟩,⟨(R Z1888 u104 104),(R (R Z5086 u78 78) u84 84),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2639,(R (R Z5586 u23 23) u87 87),Z2639,Z2639⟩⟩,⟨⟨Z189,Z3682,Z7078,Z189⟩,⟨(R u30 Z1100 30),Z4708,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2064,(R Z5202 u84 84),Z2064,Z2064⟩,⟨Z2786,Z5854,Z2786,Z2786⟩⟩,⟨⟨Z344,Z3877,(R Z7328 u16 16),Z344⟩,⟨(R u93 Z1299 93),(R Z4840 u36 36),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2299 45),(R (R (R Z5336 u23 23) u84 84) u87 87),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2963,(R Z6264 u16 16),Z2963,Z2963⟩⟩,⟨⟨Z512,(R Z4158 u78 78),Z7480,Z512⟩,⟨Z1604,Z4964,Z1604,Z1604⟩,⟨(R u49 Z2490 49),Z5489,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6708 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,(R (R (R Z6931 u16 16) u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4415 u23 23) u87 87),(R (R (R Z7839 u64 64) u104 104) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1950,(R Z5128 u78 78),Z1950,Z1950⟩,⟨(R Z2680 u84 84),Z5701,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3738,(R Z7173 u16 16),(R u65 Z233 65)⟩,⟨Z1124,Z4749,Z1124,Z1124⟩,⟨Z2201,Z5221,Z2201,Z2201⟩,⟨(R Z2835 u87 87),Z6016,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z369,(R (R Z3993 u23 23) u87 87),(R Z7381 u16 16),Z369⟩,⟨(R Z1382 u28 28),(R Z4874 u36 36),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2319 109),(R Z5380 u84 84),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u90 Z2992 90),(R (R Z6348 u64 64) u128 128),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z559,(R (R Z4200 u23 23) u87 87),(R (R (R Z7556 u64 64) u104 104) u128 128),Z559⟩,⟨Z1678,Z4999,Z1678,Z1678⟩,⟨(R u113 Z2515 113),(R (R Z5526 u23 23) u87 87),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3232 u64 64),Z6752,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3557,Z6975,Z87⟩,⟨(R Z932 u84 84),(R Z4554 u36 36),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1987,(R Z5156 u78 78),Z1987,Z1987⟩,⟨Z2731,Z5768,Z2731,Z2731⟩⟩,⟨⟨Z269,Z3799,Z7274,Z269⟩,⟨Z1213,Z4779,Z1213,Z1213⟩,⟨(R u107 Z2227 107),Z5255,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2861 u64 64),Z6076,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z396,(R Z4060 u84 84),Z7399,Z396⟩,⟨(R u92 (R u90 Z1451 90) 92),(R Z4919 u78 78),(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,⟨(R u45 Z2335 45),(R Z5415 u84 84),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3044 107),Z6480,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z613,(R (R (R Z4259 u23 23) u84 84) u87 87),(R Z7619 u104 104),Z613⟩,⟨Z1771,Z5039,Z1771,Z1771⟩,⟨(R u49 Z2532 49),(R (R (R Z5554 u23 23) u36 36) u87 87),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3323,Z6788,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3616,(R (R (R Z7026 u64 64) u104 104) u128 128),(R u65 Z128 65)⟩,⟨Z1005,(R Z4608 u36 36),Z1005,Z1005⟩,⟨Z2021,(R Z5177 u78 78),Z2021,Z2021⟩,⟨Z2770,(R Z5792 u36 36),Z2770,Z2770⟩⟩,⟨⟨(R Z299 u78 78),Z3845,(R Z7305 u16 16),(R Z299 u78 78)⟩,⟨Z1243,Z4808,Z1243,Z1243⟩,⟨(R u43 Z2246 43),Z5302,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u49 Z2902 49),Z6160,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z463,Z4120,Z7429,Z463⟩,⟨(R u30 Z1534 30),(R (R Z4943 u36 36) u84 84),(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5449,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u92 Z3094 92),(R Z6653 u104 104),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨Z724,Z4352,(R (R Z7672 u64 64) u128 128),Z724⟩,⟨(R u107 Z1818 107),(R Z5061 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2587 49),(R (R Z5570 u23 23) u87 87),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3388,(R (R Z6828 u64 64) u128 128),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3462,Z6905,(R u65 Z26 65)⟩,⟨Z812,(R (R Z4402 u23 23) u87 87),(R (R Z7814 u64 64) u128 128),Z812⟩,⟨(R u45 Z1898 45),(R Z5096 u78 78),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2659,Z5666,Z2659,Z2659⟩⟩,⟨⟨(R Z193 u84 84),Z3707,Z7102,(R Z193 u84 84)⟩,⟨(R u30 Z1104 30),Z4716,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5206 u84 84),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2795,Z5870,Z2795,Z2795⟩⟩,⟨⟨(R Z350 u87 87),Z3882,(R Z7335 u16 16),(R Z350 u87 87)⟩,⟨(R u90 Z1341 90),Z4860,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 Z2306 45),(R Z5353 u84 84),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u90 Z2976 90),(R Z6284 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4170 u78 78),(R (R Z7487 u64 64) u128 128),(R u43 Z522 43)⟩,⟨(R u93 Z1611 93),(R (R (R Z4970 u23 23) u36 36) u87 87),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u49 Z2499 49),Z5498,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u30 Z3165 30),(R Z6715 u16 16),(R u30 Z3165 30),(R u30 Z3165 30)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3510,Z6939,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4476,Z7844,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1959,(R Z5133 u78 78),Z1959,Z1959⟩,⟨(R u49 Z2692 49),(R Z5753 u36 36),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z247,Z3760,(R (R Z7182 u16 16) u104 104),Z247⟩,⟨Z1131,(R Z4756 u78 78),Z1131,Z1131⟩,⟨Z2205,(R (R Z5227 u23 23) u87 87),Z2205,Z2205⟩,⟨(R Z2839 u87 87),(R (R Z6028 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z377 u16 16),Z4004,(R (R Z7385 u16 16) u104 104),(R Z377 u16 16)⟩,⟨(R u92 Z1388 92),Z4902,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2323 109),(R Z5392 u84 84),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u43 Z3007 43),(R Z6380 u104 104),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4218 u36 36),(R (R Z7565 u64 64) u128 128),(R (R Z588 u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5013,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z5530 u23 23) u87 87),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3237,(R Z6766 u16 16),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,Z6979,(R u1 Z92 1)⟩,⟨(R (R Z984 u84 84) u87 87),Z4568,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R Z1991 u104 104),(R (R Z5160 u36 36) u78 78),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2742,Z5774,Z2742,Z2742⟩⟩,⟨⟨Z276,Z3814,(R (R Z7289 u64 64) u128 128),Z276⟩,⟨Z1217,Z4783,Z1217,Z1217⟩,⟨(R u107 Z2232 107),Z5269,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2866 u64 64),Z6094,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z403 u104 104),(R (R Z4068 u23 23) u87 87),Z7407,(R Z403 u104 104)⟩,⟨(R u93 Z1503 93),(R (R Z4923 u23 23) u87 87),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2339 45),(R (R (R Z5422 u23 23) u36 36) u87 87),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3054,Z6508,Z3054,Z3054⟩⟩,⟨⟨(R u45 Z627 45),(R Z4292 u84 84),(R (R Z7626 u64 64) u128 128),(R u45 Z627 45)⟩,⟨Z1776,Z5047,Z1776,Z1776⟩,⟨(R u113 Z2552 113),(R (R (R Z5558 u23 23) u36 36) u87 87),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3327,Z6793,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z146,Z3620,Z7032,Z146⟩,⟨(R (R Z1064 u23 23) u29 29),Z4632,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨(R Z2043 u104 104),(R Z5182 u78 78),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2774,(R Z5802 u36 36),Z2774,Z2774⟩⟩,⟨⟨Z305,Z3859,(R Z7309 u16 16),Z305⟩,⟨(R (R Z1250 u84 84) u87 87),Z4812,(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨(R u107 Z2269 107),Z5309,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u113 Z2924 113),Z6184,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z474,(R (R Z4128 u78 78) u84 84),(R (R Z7433 u64 64) u128 128),Z474⟩,⟨(R u30 (R (R Z1541 u26 26) u29 29) 30),(R Z4948 u84 84),(R u30 (R (R Z1541 u26 26) u29 29) 30),(R u30 (R (R Z1541 u26 26) u29 29) 30)⟩,⟨Z2435,Z5453,Z2435,Z2435⟩,⟨(R u45 Z3108 45),(R (R (R Z6670 u64 64) u104 104) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4374 u23 23) u87 87),(R Z7676 u104 104),(R Z749 u16 16)⟩,⟨(R u107 Z1830 107),(R Z5066 u78 78),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2603 113),(R (R Z5574 u23 23) u87 87),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3399,(R Z6869 u104 104),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3432,Z6878,(R u1 Z8 1)⟩,⟨Z758,(R (R Z4383 u23 23) u87 87),Z7682,Z758⟩,⟨Z1878,(R Z5072 u78 78),Z1878,Z1878⟩,⟨(R u113 Z2614 113),(R (R Z5579 u23 23) u87 87),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z174,Z3641,(R Z7053 u16 16),Z174⟩,⟨(R u93 Z1088 93),Z4680,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2051,(R Z5188 u78 78),Z2051,Z2051⟩,⟨Z2779,(R Z5814 u36 36),Z2779,Z2779⟩⟩,⟨⟨(R Z323 u23 23),Z3864,(R Z7318 u16 16),(R Z323 u23 23)⟩,⟨(R (R Z1276 u26 26) u29 29),(R (R Z4820 u23 23) u87 87),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R u107 Z2274 107),(R (R (R Z5328 u23 23) u84 84) u87 87),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2946,Z6226,Z2946,Z2946⟩⟩,⟨⟨Z489,(R Z4142 u78 78),(R (R Z7467 u64 64) u128 128),Z489⟩,⟨Z1579,Z4954,Z1579,Z1579⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5479 u36 36),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3127 u29 29),(R (R Z6688 u64 64) u128 128),(R Z3127 u29 29),(R Z3127 u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,(R Z6919 u16 16),(R u65 Z31 65)⟩,⟨Z823,(R (R Z4408 u23 23) u87 87),(R (R Z7829 u64 64) u128 128),Z823⟩,⟨(R u109 Z1925 109),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2668,Z5671,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z206 1),Z3715,(R (R Z7117 u64 64) u128 128),(R u1 Z206 1)⟩,⟨(R u30 Z1110 30),Z4734,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2155,Z5214,Z2155,Z2155⟩,⟨Z2816,Z5964,Z2816,Z2816⟩⟩,⟨⟨Z356,(R (R Z3918 u23 23) u87 87),(R Z7340 u16 16),Z356⟩,⟨(R u92 (R u90 Z1349 90) 92),Z4866,(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u45 Z2311 45),(R Z5361 u84 84),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2984,Z6302,Z2984,Z2984⟩⟩,⟨⟨(R u107 Z547 107),(R Z4184 u78 78),(R Z7506 u104 104),(R u107 Z547 107)⟩,⟨(R u30 Z1627 30),(R (R Z4975 u23 23) u87 87),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u113 Z2508 113),Z5505,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3205 u128 128),(R Z6732 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3524,(R (R Z6945 u64 64) u128 128),(R u65 Z65 65)⟩,⟨(R Z904 u26 26),Z4500,(R (R Z7851 u64 64) u128 128),(R Z904 u26 26)⟩,⟨Z1967,(R Z5149 u78 78),Z1967,Z1967⟩,⟨(R u113 Z2713 113),(R Z5759 u36 36),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z257,Z3765,Z7223,Z257⟩,⟨(R Z1142 u94 94),(R Z4765 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u43 Z2216 43),(R (R Z5232 u23 23) u87 87),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2846,Z6042,Z2846,Z2846⟩⟩,⟨⟨Z382,Z4036,(R Z7390 u16 16),Z382⟩,⟨(R u92 Z1395 92),(R Z4911 u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2328 109),(R Z5401 u84 84),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3028 107),Z6424,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u92 Z597 92),Z4245,Z7574,(R u92 Z597 92)⟩,⟨Z1749,Z5019,Z1749,Z1749⟩,⟨(R u49 Z2525 49),(R (R Z5545 u23 23) u87 87),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3262 u128 128),(R Z6776 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3602,(R (R Z7015 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z992,Z4582,Z992,Z992⟩,⟨Z1996,(R Z5166 u78 78),Z1996,Z1996⟩,⟨Z2756,Z5782,Z2756,Z2756⟩⟩,⟨⟨Z289,Z3828,(R Z7295 u16 16),Z289⟩,⟨(R Z1222 u23 23),(R Z4792 u84 84),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u107 Z2238 107),Z5275,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z2887 u104 104) u128 128),Z6112,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z423 1),Z4100,(R Z7417 u104 104),(R u1 Z423 1)⟩,⟨(R (R u93 Z1513 93) u94 94),Z4932,(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u109 Z2361 109),(R (R Z5427 u23 23) u87 87),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z6628 u64 64) u128 128),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4308 u84 84),Z7639,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1781,Z5052,Z1781,Z1781⟩,⟨(R u113 Z2557 113),(R (R Z5563 u23 23) u87 87),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3352,Z6803,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3437,(R Z6885 u16 16),(R u65 Z19 65)⟩,⟨Z774,(R (R (R Z4388 u23 23) u36 36) u87 87),(R (R Z7687 u64 64) u128 128),Z774⟩,⟨(R Z1885 u104 104),(R (R Z5082 u78 78) u84 84),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2628,(R (R Z5583 u23 23) u87 87),Z2628,Z2628⟩⟩,⟨⟨Z182,Z3674,(R (R (R Z7067 u16 16) u64 64) u128 128),Z182⟩,⟨(R u30 Z1097 30),Z4696,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2058,(R Z5196 u84 84),Z2058,Z2058⟩,⟨Z2783,Z5838,Z2783,Z2783⟩⟩,⟨⟨Z333,Z3873,(R Z7325 u16 16),Z333⟩,⟨(R u90 Z1284 90),(R (R Z4824 u23 23) u87 87),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2278 107),(R (R (R Z5333 u23 23) u84 84) u87 87),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2957,(R Z6236 u16 16),Z2957,Z2957⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4153 u36 36) u78 78),(R Z7476 u104 104),(R u90 Z501 90)⟩,⟨(R u93 Z1599 93),Z4961,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R Z2484 u128 128),Z5485,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6698 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,(R Z6927 u16 16),(R u1 Z36 1)⟩,⟨(R Z827 u78 78),(R (R Z4412 u23 23) u87 87),(R (R (R Z7836 u64 64) u104 104) u128 128),(R Z827 u78 78)⟩,⟨Z1943,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1943,Z1943⟩,⟨(R Z2677 u84 84),Z5695,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z226 65),Z3733,Z7167,(R u65 Z226 65)⟩,⟨Z1114,(R Z4742 u36 36),Z1114,Z1114⟩,⟨Z2178,Z5218,Z2178,Z2178⟩,⟨Z2827,Z5984,Z2827,Z2827⟩⟩,⟨⟨Z363,(R Z3988 u84 84),(R (R (R Z7352 u16 16) u64 64) u128 128),Z363⟩,⟨Z1371,(R Z4870 u36 36),Z1371,Z1371⟩,⟨(R u109 Z2315 109),(R Z5376 u84 84),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2989,Z6334,Z2989,Z2989⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4197 u23 23) u87 87),Z7541,(R u107 Z556 107)⟩,⟨Z1659,Z4992,Z1659,Z1659⟩,⟨(R u113 Z2512 113),(R (R (R Z5523 u23 23) u36 36) u87 87),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3209 u94 94),(R Z6748 u16 16),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3548,Z6959,(R u65 Z69 65)⟩,⟨(R Z908 u26 26),Z4508,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1976,(R Z5153 u78 78),Z1976,Z1976⟩,⟨(R u113 Z2720 113),Z5764,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z263,Z3773,(R (R Z7237 u64 64) u128 128),Z263⟩,⟨(R Z1147 u94 94),Z4769,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u43 Z2224 43),Z5250,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2853,Z6056,Z2853,Z2853⟩⟩,⟨⟨Z390,Z4048,(R (R (R Z7396 u16 16) u64 64) u128 128),Z390⟩,⟨(R u92 (R u90 Z1443 90) 92),(R Z4916 u78 78),(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,⟨(R u45 Z2332 45),(R Z5409 u84 84),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3037 107),(R (R Z6446 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u92 Z608 92),Z4252,Z7614,(R u92 Z608 92)⟩,⟨Z1768,(R Z5026 u36 36),Z1768,Z1768⟩,⟨(R u49 Z2529 49),(R (R Z5549 u23 23) u87 87),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3319,Z6780,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,(R Z7022 u104 104),(R u65 Z125 65)⟩,⟨Z999,(R Z4596 u36 36),Z999,Z999⟩,⟨Z2017,(R Z5172 u78 78),Z2017,Z2017⟩,⟨Z2764,Z5788,Z2764,Z2764⟩⟩,⟨⟨Z296,Z3833,(R Z7302 u16 16),Z296⟩,⟨Z1227,(R Z4798 u84 84),Z1227,Z1227⟩,⟨Z2242,Z5299,Z2242,Z2242⟩,⟨(R (R Z2891 u104 104) u128 128),Z6144,(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨Z455,Z4108,Z7423,Z455⟩,⟨(R (R u93 Z1517 93) u94 94),Z4936,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5445 u36 36),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u92 Z3087 92),Z6648,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R u30 Z679 30),Z4338,(R Z7667 u104 104),(R u30 Z679 30)⟩,⟨(R u43 Z1802 43),(R (R Z5057 u78 78) u84 84),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2576 49),(R (R Z5567 u23 23) u87 87),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3372,(R Z6823 u104 104),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,(R (R Z6900 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z809,(R (R Z4399 u23 23) u87 87),(R (R Z7802 u64 64) u128 128),Z809⟩,⟨(R Z1889 u104 104),(R (R Z5087 u78 78) u84 84),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2646,(R Z5663 u36 36),Z2646,Z2646⟩⟩,⟨⟨(R Z190 u84 84),Z3684,(R (R Z7081 u64 64) u128 128),(R Z190 u84 84)⟩,⟨Z1101,Z4712,Z1101,Z1101⟩,⟨Z2065,(R Z5203 u84 84),Z2065,Z2065⟩,⟨Z2787,Z5856,Z2787,Z2787⟩⟩,⟨⟨(R Z347 u87 87),Z3878,(R Z7330 u16 16),(R Z347 u87 87)⟩,⟨(R u92 (R u90 Z1335 90) 92),Z4847,(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u45 Z2300 45),(R (R (R Z5337 u23 23) u84 84) u87 87),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2968 u26 26),(R (R Z6272 u16 16) u104 104),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4160 u78 78),(R (R Z7482 u64 64) u128 128),(R u43 Z516 43)⟩,⟨Z1605,Z4965,Z1605,Z1605⟩,⟨(R u49 Z2491 49),Z5494,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6710 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3501,Z6933,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4416 u23 23) u87 87),(R (R (R Z7841 u64 64) u104 104) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1953,(R (R Z5129 u36 36) u78 78),Z1953,Z1953⟩,⟨Z2681,Z5703,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z237 65),Z3756,(R Z7174 u16 16),(R u65 Z237 65)⟩,⟨Z1125,Z4750,Z1125,Z1125⟩,⟨Z2202,(R (R Z5223 u23 23) u87 87),Z2202,Z2202⟩,⟨(R Z2836 u87 87),Z6020,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z372,(R (R Z3994 u23 23) u87 87),(R (R (R Z7382 u16 16) u64 64) u128 128),Z372⟩,⟨(R Z1383 u28 28),Z4882,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2320 109),(R (R Z5384 u36 36) u84 84),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2993,Z6356,Z2993,Z2993⟩⟩,⟨⟨Z565,Z4206,Z7558,Z565⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5000,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z5527 u23 23) u87 87),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3234 u64 64),(R (R Z6763 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3559,(R Z6976 u104 104),Z88⟩,⟨(R Z958 u23 23),(R Z4556 u36 36),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1988,(R (R Z5157 u36 36) u78 78),Z1988,Z1988⟩,⟨Z2734,Z5769,Z2734,Z2734⟩⟩,⟨⟨Z271,Z3800,Z7275,Z271⟩,⟨Z1214,Z4780,Z1214,Z1214⟩,⟨(R u107 Z2228 107),Z5256,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2862 u64 64),Z6084,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z400,Z4061,Z7403,Z400⟩,⟨(R u92 (R u90 Z1452 90) 92),(R Z4920 u78 78),(R u92 (R u90 Z1452 90) 92),(R u92 (R u90 Z1452 90) 92)⟩,⟨(R u45 Z2336 45),(R Z5417 u84 84),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u107 Z3045 107),(R (R Z6489 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z618,(R (R (R Z4260 u23 23) u84 84) u87 87),(R Z7620 u104 104),Z618⟩,⟨Z1772,Z5042,Z1772,Z1772⟩,⟨(R u113 Z2549 113),(R (R (R Z5555 u23 23) u36 36) u87 87),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3324,Z6789,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3617,Z7028,(R u65 Z130 65)⟩,⟨Z1008,(R Z4616 u36 36),Z1008,Z1008⟩,⟨Z2022,(R Z5178 u78 78),Z2022,Z2022⟩,⟨Z2771,(R Z5794 u36 36),Z2771,Z2771⟩⟩,⟨⟨Z300,Z3847,(R (R (R Z7306 u16 16) u64 64) u128 128),Z300⟩,⟨Z1247,Z4809,Z1247,Z1247⟩,⟨(R u43 Z2248 43),Z5303,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u49 Z2911 49),(R (R Z6166 u64 64) u128 128),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z466,(R Z4122 u78 78),Z7430,Z466⟩,⟨(R u30 Z1535 30),(R Z4944 u84 84),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5450,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u92 Z3098 92),(R Z6655 u104 104),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R Z746 u16 16),Z4357,(R Z7673 u104 104),(R Z746 u16 16)⟩,⟨(R u107 Z1819 107),(R Z5063 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2588 49),(R (R Z5571 u23 23) u87 87),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3392,Z6858,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3463,Z6913,(R u65 Z27 65)⟩,⟨Z813,(R (R Z4403 u23 23) u87 87),(R (R Z7816 u64 64) u128 128),Z813⟩,⟨(R u45 Z1899 45),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2660,Z5667,Z2660,Z2660⟩⟩,⟨⟨Z194,Z3708,Z7103,Z194⟩,⟨Z1105,Z4720,Z1105,Z1105⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5207 u84 84),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2801,Z5871,Z2801,Z2801⟩⟩,⟨⟨(R Z351 u87 87),Z3883,(R Z7336 u16 16),(R Z351 u87 87)⟩,⟨(R u90 Z1342 90),Z4861,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 Z2307 45),(R Z5355 u84 84),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2978,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u43 Z531 43),(R Z4172 u78 78),(R (R Z7488 u64 64) u128 128),(R u43 Z531 43)⟩,⟨(R u93 Z1614 93),(R (R Z4971 u23 23) u87 87),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2503 49),Z5499,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R u30 Z3176 30),Z6719,(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3517,(R Z6940 u104 104),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4480 u36 36),(R (R Z7845 u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1962,(R Z5135 u78 78),Z1962,Z1962⟩,⟨(R u49 Z2693 49),(R Z5754 u36 36),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z249,Z3761,(R Z7183 u16 16),Z249⟩,⟨Z1133,(R Z4758 u78 78),Z1133,Z1133⟩,⟨Z2206,(R (R Z5228 u23 23) u87 87),Z2206,Z2206⟩,⟨Z2840,Z6032,Z2840,Z2840⟩⟩,⟨⟨(R Z378 u16 16),Z4012,(R (R Z7386 u16 16) u104 104),(R Z378 u16 16)⟩,⟨(R u92 Z1390 92),Z4903,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2324 109),(R Z5394 u84 84),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3009 43),Z6384,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4220 u36 36),(R (R Z7566 u64 64) u128 128),(R (R Z590 u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5015,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z5531 u23 23) u87 87),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3255,(R Z6767 u16 16),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,Z6980,(R u1 Z100 1)⟩,⟨(R (R Z985 u84 84) u87 87),Z4570,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R Z1992 u104 104),(R (R Z5161 u36 36) u78 78),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2748,Z5775,Z2748,Z2748⟩⟩,⟨⟨Z277,Z3822,(R (R Z7291 u64 64) u128 128),Z277⟩,⟨Z1218,(R (R (R Z4785 u23 23) u84 84) u87 87),Z1218,Z1218⟩,⟨(R u107 Z2233 107),Z5270,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2867,Z6096,Z2867,Z2867⟩⟩,⟨⟨(R Z404 u104 104),Z4076,Z7408,(R Z404 u104 104)⟩,⟨(R u93 Z1506 93),Z4925,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2356 109),(R (R Z5423 u23 23) u87 87),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3073 u64 64),(R (R Z6532 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4296 u84 84),(R (R Z7629 u64 64) u128 128),(R u45 Z631 45)⟩,⟨Z1777,Z5048,Z1777,Z1777⟩,⟨(R u113 Z2553 113),(R (R Z5559 u23 23) u87 87),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3328,Z6794,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z152,Z3632,(R (R Z7033 u64 64) u128 128),Z152⟩,⟨(R Z1065 u23 23),Z4636,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z2044 u104 104),(R Z5183 u78 78),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2775,(R Z5805 u36 36),Z2775,Z2775⟩⟩,⟨⟨Z307,Z3860,(R (R Z7314 u16 16) u104 104),Z307⟩,⟨(R Z1251 u87 87),(R (R Z4814 u23 23) u87 87),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u107 Z2270 107),Z5310,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u113 Z2928 113),Z6208,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z477,(R (R (R Z4133 u23 23) u78 78) u87 87),Z7440,Z477⟩,⟨(R u30 (R (R Z1544 u26 26) u29 29) 30),(R Z4949 u84 84),(R u30 (R (R Z1544 u26 26) u29 29) 30),(R u30 (R (R Z1544 u26 26) u29 29) 30)⟩,⟨(R Z2456 u64 64),(R Z5473 u36 36),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u45 Z3111 45),(R (R (R Z6672 u64 64) u104 104) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z751,(R (R Z4375 u23 23) u87 87),(R (R (R Z7677 u64 64) u104 104) u128 128),Z751⟩,⟨Z1833,(R Z5067 u78 78),Z1833,Z1833⟩,⟨(R u113 Z2604 113),(R (R Z5575 u23 23) u87 87),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3403,(R (R (R Z6873 u64 64) u104 104) u128 128),Z3403,Z3403⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38511 ok38511)
