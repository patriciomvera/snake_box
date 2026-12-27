import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s16948 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 9372080983420424912926) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1126004373065187498) (lf 8707628904894762926116) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 16040911015) (lf 98966985670672)) (node (node (lf 43432789811215) (lf 14227996756) (lf 43432789811215) (lf 43432789811215)) (lf 99135754527527676485877768) (lf 68727597867093) (lf 1144021519816441908)) (node (node (lf 1269899) (lf 801728703997820940) (lf 1269899) (lf 1269899)) (lf 1777863) (lf 139104664527037) (lf 1135020364117164048)) (node (node (lf 7449600039) (lf 6789203541226405904404) (lf 7449600039) (lf 7449600039)) (lf 1040479) (lf 3342663) (lf 1008893184392282140))) (node (node (node (lf 1089541) (lf 16643981356) (lf 1089541) (lf 1089541)) (node (lf 516127) (lf 93469628776486) (lf 516127) (lf 516127)) (lf 7449960523) (lf 1008913529116033048)) (node (node (lf 10134659219) (lf 1135030259722092640) (lf 10134659219) (lf 10134659219)) (lf 131405666967695) (lf 139104664330421) (lf 1135030264486920288)) (node (node (lf 10805829785) (lf 93467883945996) (lf 10805829785) (lf 10805829785)) (lf 6510288969) (lf 3162371) (lf 1116976278524887064)) (node (node (lf 29140480991253) (lf 936838893184614436) (lf 29140480991253) (lf 29140480991253)) (lf 1013431976714764448) (lf 3408225) (lf 917532))) (node (node (node (lf 1006706695) (lf 1144050653250650156) (lf 1006706695) (lf 1006706695)) (node (lf 1548449) (lf 103366038880306) (lf 1548449) (lf 1548449)) (lf 138554371817700) (lf 138551552344092)) (node (node (lf 954862087250813074) (lf 1310803) (lf 954862087250813074) (lf 954862087250813074)) (lf 62128917192721) (lf 17114783975) (lf 116553869918224)) (node (node (lf 12148056197) (lf 738678309348737038) (lf 12148056197) (lf 12148056197)) (lf 761931) (lf 3277077) (lf 1134990677302935576)) (node (node (lf 134702322573477) (lf 1062942981286101034) (lf 134702322573477) (lf 134702322573477)) (lf 1925315) (lf 3457393) (lf 1135043453861691420))) (node (node (node (lf 2885787659) (lf 1116991671688364084) (lf 2885787659) (lf 2885787659)) (node (lf 1026937276495052932) (lf 127555966140476) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 139654017630414) (lf 109962102112300)) (node (node (lf 10330573028832560988168) (lf 720654014831771656) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 102762089264516544363790356) (lf 8389615723) (lf 900818886352863248)) (node (node (lf 33538124898341) (lf 130851414065166) (lf 33538124898341) (lf 33538124898341)) (lf 2056395) (lf 3227941) (lf 139648178307096)) (node (node (lf 11437512784544570589206) (lf 1062952876890751036) (lf 11437512784544570589206) (lf 11437512784544570589206)) (lf 15638241477) (lf 3187075) (lf 9371756724247253647390)))) (node (node (node (node (lf 1335429) (lf 1116991671687872556) (lf 1335429) (lf 1335429)) (node (lf 1126004372394033306) (lf 9002812838871671652388) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 66528037642341) (lf 123158389325840)) (node (node (lf 927828394254614662) (lf 15033303136) (lf 927828394254614662) (lf 927828394254614662)) (lf 7969930299079227113608) (lf 68727329169461) (lf 14228676692)) (node (node (lf 10478164998020038606868) (lf 936836692819181580) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 2023635) (lf 1139548160517701820) (lf 136347495825424)) (node (node (lf 7717937171) (lf 101165002326036) (lf 7717937171) (lf 7717937171)) (lf 2089183) (lf 3457359) (lf 136347495268380))) (node (node (node (lf 4630585349) (lf 1144027563506122796) (lf 4630585349) (lf 4630585349)) (node (lf 1564831) (lf 8707691958588081111082) (lf 1564831) (lf 1564831)) (lf 15906726059) (lf 1116982327987077144)) (node (node (lf 15944596496403) (lf 1144052852273938544) (lf 15944596496403) (lf 15944596496403)) (lf 8781650092566125297806) (lf 9150688575524852891828) (lf 139651063988336)) (node (node (lf 123156108132504) (lf 7231970430594467725324) (lf 123156108132504) (lf 123156108132504)) (lf 5973286937) (lf 3482023) (lf 7822131139562495524888)) (node (node (lf 33538930286613) (lf 801732003874881574) (lf 33538930286613) (lf 33538930286613)) (lf 942183) (lf 3514795) (lf 1144027563506122780))) (node (node (node (lf 11208351879) (lf 116560312827956) (lf 11208351879) (lf 11208351879)) (node (lf 581699) (lf 103366441533496) (lf 581699) (lf 581699)) (lf 16913375460) (lf 810737553727979550)) (node (node (lf 2080579607) (lf 14161362986) (lf 2080579607) (lf 2080579607)) (lf 15034097870) (lf 13872496543863466033208) (lf 10603446288)) (node (node (lf 1368229) (lf 10738581518) (lf 1368229) (lf 1368229)) (lf 679963) (lf 3490073) (lf 7822230218754297856024)) (node (node (lf 103915996881045) (lf 1044932980823097394) (lf 103915996881045) (lf 103915996881045)) (lf 1876069) (lf 3506547) (lf 10603560990))) (node (node (node (lf 13624254603) (lf 9372062981116543303732) (lf 13624254603) (lf 13624254603)) (node (lf 13893181639) (lf 134153036005436) (lf 13893181639) (lf 13893181639)) (lf 62129856913489) (lf 123151745122339)) (node (node (lf 7969822190145161576596) (lf 846764700003172360) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9003002018649834406036) (lf 16980599027) (lf 1135006070465789968)) (node (node (lf 59927477723179) (lf 846764700808478740) (lf 59927477723179) (lf 59927477723179)) (lf 6510321749) (lf 3359031) (lf 9298113859841822457880)) (node (node (lf 8120639513) (lf 1044942876427747396) (lf 8120639513) (lf 8120639513)) (lf 15906676901) (lf 3416479) (lf 10604118046)))) (node (node (node (node (lf 1335431) (lf 1008916274136809516) (lf 1335431) (lf 1335431)) (node (lf 68723570810909) (lf 9002839860469435924516) (lf 68723570810909) (lf 68723570810909)) (lf 13282196226605860044872) (lf 138551552344080)) (node (node (lf 9346855575561) (lf 16643981424) (lf 9346855575561) (lf 9346855575561)) (lf 8560262142083443753096) (lf 139104664576213) (lf 16913031292)) (node (node (lf 10551960965571011592206) (lf 6272631652368769122316) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1630359) (lf 14093884496544902529118) (lf 1144050653250650128)) (node (node (lf 1482805) (lf 127553281785876) (lf 1482805) (lf 1482805)) (lf 12986944728738600517712) (lf 3424597) (lf 1008905279020367900))) (node (node (node (lf 11074084997) (lf 1144030862041055276) (lf 11074084997) (lf 11074084997)) (node (lf 12819341497) (lf 104465013653546) (lf 12819341497) (lf 12819341497)) (lf 16846250155) (lf 10939105308)) (node (node (lf 46731190509573) (lf 950357387305697292) (lf 46731190509573) (lf 46731190509573)) (lf 53331750412361) (lf 8121147507) (lf 810731499300257808)) (node (node (lf 417827) (lf 104463000387596) (lf 417827) (lf 417827)) (lf 16711885013) (lf 3293449) (lf 9297870665461944008728)) (node (node (lf 64325255864341) (lf 1062940782262845478) (lf 64325255864341) (lf 64325255864341)) (lf 1990885) (lf 3309923) (lf 1135023662652096540))) (node (node (node (lf 13745036271621) (lf 138550545711156) (lf 13745036271621) (lf 13745036271621)) (node (lf 1613893) (lf 104466221613116) (lf 1613893) (lf 1613893)) (lf 69826572574799) (lf 1008913529518686238)) (node (node (lf 10671546515) (lf 1098994320172548156) (lf 10671546515) (lf 10671546515)) (lf 1745107) (lf 1121531563521933496) (lf 109955994976272)) (node (node (lf 1351817) (lf 93468018163726) (lf 1351817) (lf 1351817)) (lf 104576584825608356753915930) (lf 3440925) (lf 9297969744653746339864)) (node (node (lf 9002857885867424759972) (lf 882806692772347960) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7047258149) (lf 3252619) (lf 1116979577059901470))) (node (node (node (lf 24740957921293) (lf 13422690376) (lf 24740957921293) (lf 24740957921293)) (node (lf 57729259987013) (lf 130855037943876) (lf 57729259987013) (lf 57729259987013)) (lf 1657386792662171728) (lf 954862087988478004)) (node (node (lf 1269787) (lf 103363220307976) (lf 1269787) (lf 1269787)) (lf 974937) (lf 2056435) (lf 13825064976)) (node (node (lf 59926403915789) (lf 1098966279941685268) (lf 59926403915789) (lf 59926403915789)) (lf 6241820701) (lf 3350935) (lf 1134990677303492632)) (node (node (lf 16711622837) (lf 1062977066146562152) (lf 16711622837) (lf 16711622837)) (lf 7449944167) (lf 3383707) (lf 9298086841542593069086)))) (node (node (node (node (lf 1597579) (lf 13825065004) (lf 1597579) (lf 1597579)) (node (lf 2072765) (lf 103365099356196) (lf 2072765) (lf 2072765)) (lf 16712016073) (lf 83567380365336)) (node (node (lf 1225023080250851340) (lf 139654620758136) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 100949364644900102929465358) (lf 136905641205941) (lf 1117009268907638868)) (node (node (lf 105014031999119) (lf 90169349013516) (lf 105014031999119) (lf 105014031999119)) (lf 6510288981) (lf 1148555360443678942) (lf 10200776728)) (node (node (lf 64325255864371) (lf 747687708834709540) (lf 64325255864371) (lf 64325255864371)) (lf 123709890961617) (lf 3424599) (lf 1144013269854748700))) (node (node (node (lf 13221601413) (lf 1144037459110920236) (lf 13221601413) (lf 13221601413)) (node (lf 12819308705) (lf 130853293113386) (lf 12819308705) (lf 12819308705)) (lf 68727060930661) (lf 116559171977244)) (node (node (lf 117110136316053) (lf 1098994316951322636) (lf 117110136316053) (lf 117110136316053)) (lf 62127843434513) (lf 16712130803) (lf 1134990677302771728)) (node (node (lf 1466531) (lf 129751768203276) (lf 1466531) (lf 1466531)) (lf 15101272217) (lf 3408145) (lf 954846689523761176)) (node (node (lf 64324987297813) (lf 828755800662409258) (lf 64324987297813) (lf 64324987297813)) (lf 1990887) (lf 3342697) (lf 1135030259721961500))) (node (node (node (lf 10268778631) (lf 9150539922645040398388) (lf 10268778631) (lf 10268778631)) (node (lf 125908377215173) (lf 8781587031169715273788) (lf 125908377215173) (lf 125908377215173)) (lf 1144045712696983758) (lf 1134996726899245086)) (node (node (lf 10330428896601853558792) (lf 15839420524) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1744981) (lf 1121530463204868280) (lf 7516553232)) (node (node (lf 1908873) (lf 103363622961166) (lf 1908873) (lf 1908873)) (lf 1810587) (lf 3440927) (lf 123155503644696)) (node (node (lf 3825623079) (lf 12349341752) (lf 3825623079) (lf 3825623079)) (lf 7852564549) (lf 3449251) (lf 7822230222052832739358))) (node (node (node (lf 9463480452) (lf 123159127523406) (lf 9463480452) (lf 9463480452)) (node (lf 57729259970569) (lf 130857722298476) (lf 57729259970569) (lf 57729259970569)) (lf 111830139851395719213236274) (lf 1135006070465789987)) (node (node (lf 2080595987) (lf 81373255860236) (lf 2080595987) (lf 2080595987)) (lf 581655) (lf 68727329366077) (lf 16643981328)) (node (node (lf 7449436199) (lf 6789140490831622602772) (lf 7449436199) (lf 7449436199)) (lf 16980353237) (lf 3260741) (lf 9372080980121890029592)) (node (node (lf 16711622809) (lf 15839002732) (lf 16711622809) (lf 16711622809)) (lf 16040927463) (lf 3506559) (lf 1116979577060458526))))) (node (node (node (node (node (lf 1106053) (lf 12080021548) (lf 1106053) (lf 1106053)) (node (lf 1126004373065187482) (lf 93469494558756) (lf 1126004373065187482) (lf 1126004373065187482)) (lf 9076870068535266164902) (lf 286736)) (node (node (lf 5301739535) (lf 136353669906516) (lf 5301739535) (lf 5301739535)) (lf 128107132035269) (lf 68727597867061) (lf 13423370312)) (node (node (lf 33537050976269) (lf 828750301762093068) (lf 33537050976269) (lf 33537050976269)) (lf 2023641) (lf 1139548161054703836) (lf 1117009263874179088)) (node (node (lf 7449403407) (lf 6936777493816350752788) (lf 7449403407) (lf 7449403407)) (lf 778271) (lf 3424585) (lf 86868935032860))) (node (node (node (lf 872488965) (lf 16912449580) (lf 872488965) (lf 872488965)) (node (lf 1040447) (lf 103365233573926) (lf 1040447) (lf 1040447)) (lf 16040960235) (lf 83570400190488)) (node (node (lf 10403094675) (lf 1144037459111051360) (lf 10403094675) (lf 10403094675)) (lf 131405532717199) (lf 9298276040563618513108) (lf 1144037463741677664)) (node (node (lf 123705863954585) (lf 6936804511016068513804) (lf 123705863954585) (lf 123705863954585)) (lf 8120967257) (lf 3285391) (lf 1143997876691763224)) (node (node (lf 64324987412517) (lf 1062939682751217700) (lf 64324987412517) (lf 64324987412517)) (lf 1013431976714698912) (lf 3440993) (lf 16643981340))) (node (node (node (lf 2617319431) (lf 7822320306140008218676) (lf 2617319431) (lf 2617319431)) (node (lf 1515681) (lf 129754318340146) (lf 1515681) (lf 1515681)) (lf 15906717924) (lf 139651063988252)) (node (node (lf 954862087049461892) (lf 1728672) (lf 954862087049461892) (lf 954862087049461892)) (lf 123709085573321) (lf 2039929) (lf 7516422160)) (node (node (lf 15369412773) (lf 747685508603494414) (lf 15369412773) (lf 15369412773)) (lf 1007709) (lf 3375385) (lf 1143997876691894296)) (node (node (lf 134702322573461) (lf 1098971778305130538) (lf 134702322573461) (lf 134702322573461)) (lf 1925283) (lf 3482023) (lf 1144050653250650140))) (node (node (node (lf 9597722763) (lf 1135006070466281524) (lf 9597722763) (lf 9597722763)) (node (lf 1630279) (lf 8781713131959281877052) (lf 1630279) (lf 1630279)) (lf 1144045712696983758) (lf 1597484)) (node (node (lf 10330573028832560971784) (lf 738678308946083848) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 102762974726248130400632852) (lf 8523833459) (lf 12080021520)) (node (node (lf 24741897609229) (lf 134149948997646) (lf 24741897609229) (lf 24741897609229)) (lf 2056347) (lf 3309861) (lf 8265096191712208519192)) (node (node (lf 1515577) (lf 1098981673909780540) (lf 1515577) (lf 1515577)) (lf 15638241445) (lf 3219847) (lf 900806794409476126)))) (node (node (node (node (lf 1597573) (lf 1144013269854748716) (lf 1597573) (lf 1597573)) (node (lf 1548349) (lf 97867541135396) (lf 1548349) (lf 1548349)) (lf 66528037642313) (lf 7516479504)) (node (node (lf 113259295359110) (lf 136354475212896) (lf 113259295359110) (lf 113259295359110)) (lf 8560226109437932765320) (lf 112434676557187077582389300) (lf 15033983072)) (node (node (lf 10478164998020038606860) (lf 1044923083876270092) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1728663) (lf 9335178535360133824700) (lf 138546787516432)) (node (node (lf 11289920812058490978322) (lf 9002857866071852417044) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 1826975) (lf 3539279) (lf 139646432804892))) (node (node (node (lf 2483134469) (lf 1008922871206674476) (lf 2483134469) (lf 2483134469)) (node (lf 2089151) (lf 101166478721066) (lf 2089151) (lf 2089151)) (lf 16846282987) (lf 1116999920173121560)) (node (node (lf 29139004497941) (lf 9372081032898448162936) (lf 29139004497941) (lf 29139004497941)) (lf 8781650092566125265038) (lf 9298262528114529304756) (lf 1135043458626453624)) (node (node (lf 303139) (lf 8707709956493916209164) (lf 303139) (lf 303139)) (lf 8120901657) (lf 3514795) (lf 8264852997332330070040)) (node (node (lf 64325524332597) (lf 828753601639153702) (lf 64325524332597) (lf 64325524332597)) (lf 106994141370981130044981282) (lf 3539297) (lf 1008922871206674460))) (node (node (node (lf 7305658333200028598407) (lf 123157382692916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1614019) (lf 104465953177656) (lf 1614019) (lf 1614019)) (lf 1957999) (lf 878300893987373086)) (node (node (lf 204823) (lf 950362887414054962) (lf 204823) (lf 204823)) (lf 123159329751240) (lf 113643491687329514818043960) (lf 1008893184392282128)) (node (node (lf 1368201) (lf 8707601871202370748430) (lf 1368201) (lf 1368201)) (lf 1007691) (lf 3522841) (lf 8264952076524132401176)) (node (node (lf 134702859460773) (lf 1062947379332612146) (lf 134702859460773) (lf 134702859460773)) (lf 7315726437) (lf 3178869) (lf 954849988058644510))) (node (node (node (lf 11476787339) (lf 9372080995515052818484) (lf 11476787339) (lf 11476787339)) (node (lf 15503843527) (lf 129755123646526) (lf 15503843527) (lf 15503843527)) (lf 62129722695761) (lf 123151745310764)) (node (node (lf 7969822186296669536392) (lf 1044923083607834632) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9002984002601856041108) (lf 16980599019) (lf 1144013269854748688)) (node (node (lf 59926403964941) (lf 882793497827508244) (lf 59926403964941) (lf 59926403964941)) (lf 8389402717) (lf 3424567) (lf 9371900836136794882072)) (node (node (lf 66524279119897) (lf 1062957274937262148) (lf 66524279119897) (lf 66524279119897)) (lf 16443547845) (lf 3441021) (lf 136350046027806)))) (node (node (node (node (lf 1597575) (lf 1117002666804314156) (lf 1597575) (lf 1597575)) (node (lf 68723570745373) (lf 101166076067876) (lf 68723570745373) (lf 68723570745373)) (lf 13282196226605860028488) (lf 139651063988240)) (node (node (lf 44531361898509) (lf 16912449648) (lf 44531361898509) (lf 44531361898509)) (lf 15772278987) (lf 139104933028069) (lf 17047249022)) (node (node (lf 10551960982613777399830) (lf 6789140486433576091660) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 2023575) (lf 14093884496544902398014) (lf 1144052852273938448)) (node (node (lf 33538930286643) (lf 129752305074196) (lf 33538930286643) (lf 33538930286643)) (lf 1585320401457348696) (lf 3490133) (lf 98963563118620))) (node (node (node (lf 13221568645) (lf 123152819290156) (lf 13221568645) (lf 13221568645)) (node (lf 1564861) (lf 8707908131370195288106) (lf 1564861) (lf 1564861)) (lf 15772246187) (lf 13086588956)) (node (node (lf 46732801187861) (lf 828739302820610060) (lf 46732801187861) (lf 46732801187861)) (lf 44535523123217) (lf 8523817079) (lf 10200743952)) (node (node (lf 1351843) (lf 107761535320076) (lf 1351843) (lf 1351843)) (lf 14564368537) (lf 3326217) (lf 810731499300421656)) (node (node (lf 33538661720085) (lf 1098969579281874982) (lf 33538661720085) (lf 33538661720085)) (lf 1876163) (lf 3178857) (lf 1144030862041055260))) (node (node (node (lf 40133852274697) (lf 139650057355316) (lf 40133852274697) (lf 40133852274697)) (node (lf 11953940559313576148996) (lf 107764756545596) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8523751535) (lf 86868935073822)) (node (node (lf 711652314142883974) (lf 1062965523690389572) (lf 711652314142883974) (lf 711652314142883974)) (lf 1728707) (lf 1121531563521802424) (lf 360464)) (node (node (lf 1908901) (lf 8781451897892126474254) (lf 1908901) (lf 1908901)) (lf 1810643) (lf 3522845) (lf 9371756720948718764056)) (node (node (lf 9002857885867424759956) (lf 1044936279357980728) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 7852630117) (lf 3375481) (lf 1134993975837818910))) (node (node (node (lf 9887652990688889487364) (lf 136352864600136) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 40136939708425) (lf 130855843250256) (lf 40136939708425) (lf 40136939708425)) (lf 1657386792662138960) (lf 954870335466537012)) (node (node (lf 2080612379) (lf 129751499767816) (lf 2080612379) (lf 2080612379)) (lf 729111) (lf 2056427) (lf 14227767312)) (node (node (lf 59927477723149) (lf 10738630676) (lf 59927477723149) (lf 59927477723149)) (lf 8389369885) (lf 3547567) (lf 1143997876692451352)) (node (node (lf 136901614280857) (lf 1099005863165591656) (lf 136901614280857) (lf 136901614280857)) (lf 7047274567) (lf 3408255) (lf 8265096195010743402526)))) (node (node (node (node (lf 1335443) (lf 14227767340) (lf 1335443) (lf 1335443)) (node (lf 16980091061) (lf 127554355527716) (lf 16980091061) (lf 16980091061)) (lf 1117020816129425608) (lf 810737553325326360)) (node (node (lf 1225023080250851336) (lf 9372081009808703979598) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 100949364644900102929432590) (lf 136905641074869) (lf 1135023667417153620)) (node (node (lf 8191210140627843104918) (lf 91268860657676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5973385289) (lf 1148555360443547838) (lf 954846689523630104)) (node (node (lf 33538661834789) (lf 765702107344224292) (lf 33538661834789) (lf 33538661834789)) (lf 123709890896033) (lf 3359067) (lf 954873077803057180))) (node (node (node (lf 11074183301) (lf 136347495825452) (lf 11074183301) (lf 11074183301)) (node (lf 1564833) (lf 6936804531906789441586) (lf 1564833) (lf 1564833)) (lf 68727060930605) (lf 116561319460892)) (node (node (lf 117110136283269) (lf 950362885400789012) (lf 117110136283269) (lf 117110136283269)) (lf 62128917192777) (lf 17114800375) (lf 1143997876691730448)) (node (node (lf 1351717) (lf 130851279847436) (lf 1351717) (lf 1351717)) (lf 16711885001) (lf 3440913) (lf 1008889885857513496)) (node (node (lf 101716973740197) (lf 846770199171924010) (lf 101716973740197) (lf 101716973740197)) (lf 1892547) (lf 3244397) (lf 136347495825436))) (node (node (node (lf 10268778629) (lf 9371900851529957670964) (lf 10268778629) (lf 10268778629)) (node (lf 117111478853765) (lf 114361826410556) (lf 117111478853765) (lf 117111478853765)) (lf 139654017663206) (lf 1135014319085289502)) (node (node (lf 10330573011789929414664) (lf 16376291444) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 64327403610181) (lf 2056315) (lf 136347495268368)) (node (node (lf 1044936279761125512) (lf 8781505941087655018510) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 2056415) (lf 3473695) (lf 10201464856)) (node (node (lf 4228325415) (lf 882808891795603516) (lf 4228325415) (lf 4228325415)) (lf 7852564517) (lf 3473785) (lf 810734801861902366))) (node (node (node (lf 1155204) (lf 13825343566) (lf 1155204) (lf 1155204)) (node (lf 57729796874249) (lf 134156257230956) (lf 57729796874249) (lf 57729796874249)) (lf 16443662515) (lf 1135006073083625524)) (node (node (lf 2080595979) (lf 738678309214519308) (lf 2080595979) (lf 2080595979)) (lf 974871) (lf 14020088513050675347548) (lf 16912449552)) (node (node (lf 7449600043) (lf 6936714443421567451156) (lf 7449600043) (lf 7449600043)) (lf 138553499295956) (lf 3293509) (lf 86864371630108)) (node (node (lf 12819259563) (lf 15973220462) (lf 12819259563) (lf 12819259563)) (lf 16577798375) (lf 3539327) (lf 1134993975838375966))))) (node (node (node (node (node (lf 1138821) (lf 954862082686615596) (lf 1138821) (lf 1138821)) (node (lf 1126004373065121946) (lf 6789203550022498926628) (lf 1126004373065121946) (lf 1126004373065121946)) (lf 1908841) (lf 1335312)) (node (node (lf 5301854223) (lf 138552693194836) (lf 5301854223) (lf 5301854223)) (lf 128106595131529) (lf 66528305913909) (lf 1144024269602144328)) (node (node (lf 10478020865789331144716) (lf 846764700271607820) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1777815) (lf 1139548161054703804) (lf 123152819290128)) (node (node (lf 7449600015) (lf 6936804515414115024916) (lf 7449600015) (lf 7449600015)) (lf 1843423) (lf 3457353) (lf 1134993975837704220))) (node (node (node (lf 1409359877) (lf 17046683692) (lf 1409359877) (lf 1409359877)) (node (lf 8523341855) (lf 129753513033766) (lf 8523341855) (lf 8523341855)) (lf 16846266603) (lf 83570400452632)) (node (node (lf 12013707411) (lf 1135043453861691504) (lf 12013707411) (lf 12013707411)) (lf 8781650092566125297862) (lf 9298276040563618513076) (lf 138546787516451)) (node (node (lf 15100813471) (lf 8707691942095406694412) (lf 15100813471) (lf 15100813471)) (lf 6510288921) (lf 3326211) (lf 711652306961285144)) (node (node (lf 64324987412501) (lf 11007164452) (lf 64324987412501) (lf 64324987412501)) (lf 1013431976446263456) (lf 3473761) (lf 16912449564))) (node (node (node (lf 11208302727) (lf 9150485879449511854132) (lf 11208302727) (lf 11208302727)) (node (lf 104466222612640) (lf 8707709980683172020280) (lf 104466222612640) (lf 104466222612640)) (lf 16913375466) (lf 89620801224734)) (node (node (lf 954862087250813060) (lf 1310815) (lf 954862087250813060) (lf 954862087250813060)) (lf 123159329751240) (lf 66528306077753) (lf 86864371630096)) (node (node (lf 1026919682161262724) (lf 846764700405825550) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 761883) (lf 3408153) (lf 7379508360984463310872)) (node (node (lf 103916265447589) (lf 11409817642) (lf 103916265447589) (lf 103916265447589)) (lf 1990851) (lf 3506545) (lf 810734797835304990))) (node (node (node (lf 10403029131) (lf 1144013269855240244) (lf 10403029131) (lf 10403029131)) (node (lf 6912811079) (lf 129754989428796) (lf 6912811079) (lf 6912811079)) (lf 62129856946281) (lf 116559171977260)) (node (node (lf 88520954912905) (lf 747685508200841224) (lf 88520954912905) (lf 88520954912905)) (lf 9003002018649834406084) (lf 8523833451) (lf 98963563118608)) (node (node (lf 59926403964965) (lf 747685509006147604) (lf 59926403964965) (lf 59926403964965)) (lf 9224371956932425629850) (lf 3326245) (lf 954846691403137048)) (node (node (lf 3825639449) (lf 12617777212) (lf 3825639449) (lf 3825639449)) (lf 16443613413) (lf 3375485) (lf 116558836432926)))) (node (node (node (node (lf 1138823) (lf 13422362668) (lf 1138823) (lf 1138823)) (node (lf 33538661785629) (lf 6936804524210208047140) (lf 33538661785629) (lf 33538661785629)) (lf 13282160193960349040712) (lf 10939662352)) (node (node (lf 113260302033034) (lf 138553498501216) (lf 113260302033034) (lf 113260302033034)) (lf 8560262138234951729288) (lf 112434528969722038816768052) (lf 1597552)) (node (node (lf 10478164998020038557708) (lf 1062937482385784844) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 2023647) (lf 1139544861982818492) (lf 139646433361936)) (node (node (lf 12148170899) (lf 103364025614356) (lf 12148170899) (lf 12148170899)) (lf 1843297) (lf 3375445) (lf 12080021532))) (node (node (node (lf 4630618117) (lf 1117009263874179116) (lf 4630618117) (lf 4630618117)) (node (lf 17114325151) (lf 8707709972986590625834) (lf 17114325151) (lf 17114325151)) (lf 16040943819) (lf 1144021517937393688)) (node (node (lf 46731190542357) (lf 950340894631034892) (lf 46731190542357) (lf 46731190542357)) (lf 8781650092016033906830) (lf 9298276040562678857908) (lf 1144052856904466556)) (node (node (lf 319523) (lf 9002857861673805905932) (lf 319523) (lf 319523)) (lf 15101272277) (lf 3547567) (lf 711652311524687896)) (node (node (lf 31339638464533) (lf 846768000148668454) (lf 31339638464533) (lf 31339638464533)) (lf 1892581) (lf 3162467) (lf 116555749425180))) (node (node (node (lf 1122313) (lf 12080513076) (lf 1122313) (lf 1122313)) (node (lf 1630403) (lf 107764488110136) (lf 1630403) (lf 1630403)) (lf 69826572574827) (lf 900827138461597726)) (node (node (lf 253975) (lf 950362887816708152) (lf 253975) (lf 253975)) (lf 15034097864) (lf 13872496543862660726840) (lf 86868935032848)) (node (node (lf 1908903) (lf 8781397854696597929998) (lf 1908903) (lf 1908903)) (lf 614427) (lf 3375389) (lf 810731503327019032)) (node (node (lf 134702322458773) (lf 11946688562) (lf 134702322458773) (lf 134702322458773)) (lf 7852597349) (lf 3195253) (lf 1008893184392396830))) (node (node (node (lf 13624270987) (lf 116561655005256) (lf 13624270987) (lf 13624270987)) (node (lf 13893165191) (lf 134153170223166) (lf 13893165191) (lf 13893165191)) (lf 13577312605488510992464) (lf 136347495268387)) (node (node (lf 7969822190145161576584) (lf 1062937482117349384) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9003002017000365523092) (lf 2072827) (lf 13422362640)) (node (node (lf 33538124849165) (lf 1044923084413141012) (lf 33538124849165) (lf 33538124849165)) (lf 6510321693) (lf 3506487) (lf 9150593950447406153752)) (node (node (lf 1515701) (lf 1098986071956291652) (lf 1515701) (lf 1515701)) (lf 16443547813) (lf 3506557) (lf 138549069316126)))) (node (node (node (node (lf 1204363) (lf 1135017065582231596) (lf 1204363) (lf 1204363)) (node (lf 1423205656064065580) (lf 8707709969688055742500) (lf 1423205656064065580) (lf 1423205656064065580)) (lf 16712016103) (lf 878288798956634136)) (node (node (lf 44531361882121) (lf 17046683760) (lf 44531361882121) (lf 44531361882121)) (lf 1053955576127045770) (lf 139104933028053) (lf 1008922877850550356)) (node (node (lf 10551960982613777399822) (lf 6936714439023520940044) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 9076798002143725928598) (lf 14093884494345342271550) (lf 83565836730392)) (node (node (lf 31339638579237) (lf 130851816718356) (lf 31339638579237) (lf 31339638579237)) (lf 1585320401457348688) (lf 3539285) (lf 1116991671687872540))) (node (node (node (lf 10000375941) (lf 1117015860944044076) (lf 10000375941) (lf 10000375941)) (node (lf 12819341473) (lf 9003074050948594499626) (lf 12819341473) (lf 12819341473)) (lf 1941613) (lf 107214463729692)) (node (node (lf 83418980840614172431630340) (lf 950360685840629772) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 62128917192783) (lf 991351) (lf 83570400100368)) (node (node (lf 1368227) (lf 114358605185036) (lf 1368227) (lf 1368227)) (lf 15101272265) (lf 3244301) (lf 900803493190008856)) (node (node (lf 64325524299813) (lf 11141382182) (lf 64325524299813) (lf 64325524299813)) (lf 1876131) (lf 3211625) (lf 123152819290140))) (node (node (node (lf 9740205138888510980100) (lf 8265096207105371308084) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97926681115941660810297348) (lf 8560226102284798001212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7584211023) (lf 86868935335966)) (node (node (lf 1253401) (lf 14161576004) (lf 1253401) (lf 1253401)) (lf 1990867) (lf 9187586568371679461560) (lf 116553870049296)) (node (node (lf 15637717129) (lf 8781478919489890746382) (lf 15637717129) (lf 15637717129)) (lf 1810635) (lf 3359007) (lf 9371846792941266337816)) (node (node (lf 9002857885867424645268) (lf 1062950677867495480) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 7315693637) (lf 3408249) (lf 1144001175226777630))) (node (node (node (lf 9463480452) (lf 1144024264971518024) (lf 9463480452) (lf 9463480452)) (node (lf 57729259986953) (lf 129757942218856) (lf 57729259986953) (lf 57729259986953)) (lf 1657386792527921232) (lf 1008913530995081268)) (node (node (lf 1946378259) (lf 720657313635139596) (lf 1946378259) (lf 1946378259)) (lf 778263) (lf 2072701) (lf 15033171984)) (node (node (lf 4228210727) (lf 6272631656766815633428) (lf 4228210727) (lf 4228210727)) (lf 15101305045) (lf 3178821) (lf 9298275989428408090648)) (node (node (lf 1515673) (lf 15570567272) (lf 1515673) (lf 1515673)) (lf 7047274535) (lf 3441023) (lf 9150539910550412492830)))) (node (node (node (node (lf 1597587) (lf 15033172012) (lf 1597587) (lf 1597587)) (node (lf 16980091061) (lf 129753378816036) (lf 16980091061) (lf 16980091061)) (lf 7449976939) (lf 878300893584719896)) (node (node (lf 1225023080250834952) (lf 9150593983432754987092) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 100949364644899552838074382) (lf 139104664461525) (lf 1144030866671910996)) (node (node (lf 8191210140627843104910) (lf 6936741460621285212172) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 8120901717) (lf 1148555359906676926) (lf 1008889885857382424)) (node (node (lf 33538661834773) (lf 846766900637040676) (lf 33538661834773) (lf 33538661834773)) (lf 123709622460577) (lf 3318163) (lf 13825064988))) (node (node (node (lf 13221666949) (lf 139646433361964) (lf 13221666949) (lf 13221666949)) (node (lf 1548473) (lf 9002839868166017318962) (lf 1548473) (lf 1548473)) (lf 13429734148749317144620) (lf 123158389325852)) (node (node (lf 810731505810817156) (lf 1062965520469164052) (lf 810731505810817156) (lf 810731505810817156)) (lf 53331750363153) (lf 16712130791) (lf 2953019408)) (node (node (lf 10773348927599370608674) (lf 134149814779916) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 14564270233) (lf 3522833) (lf 83570400264216)) (node (node (lf 103915996995749) (lf 882798996190953514) (lf 103915996995749) (lf 103915996995749)) (lf 1892515) (lf 3342701) (lf 138546787516444))) (node (node (node (lf 13490135177) (lf 9150593965840568942644) (lf 13490135177) (lf 13490135177)) (node (lf 1026930679425286276) (lf 8707908141265799938108) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 131407344877774) (lf 1144021518340046878)) (node (node (lf 10330573028832560988180) (lf 720652915320127496) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 64327135043605) (lf 8523849851) (lf 138546786959376)) (node (node (lf 3020251147) (lf 104463134605326) (lf 3020251147) (lf 3020251147)) (lf 2056403) (lf 3490079) (lf 136349643374616)) (node (node (lf 11437512784544570687510) (lf 936852087324147772) (lf 11437512784544570687510) (lf 11437512784544570687510)) (lf 15906709733) (lf 3506553) (lf 9150395795362336374814))) (node (node (node (lf 1171471) (lf 136353267253326) (lf 1171471) (lf 1171471)) (node (lf 57730333745161) (lf 134156391448686) (lf 57730333745161) (lf 57730333745161)) (lf 2007157) (lf 1135014320561684532)) (node (node (lf 1302683) (lf 747685508469276684) (lf 1302683) (lf 1302683)) (lf 103367511432038938879508502) (lf 14020088513050675216444) (lf 17046683664)) (node (node (lf 7449436175) (lf 9002749779680795328532) (lf 7449436175) (lf 7449436175)) (lf 794719) (lf 3342661) (lf 10603446300)) (node (node (lf 12013887643) (lf 16375873652) (lf 12013887643) (lf 12013887643)) (lf 16577847527) (lf 107212584452112) (lf 1144001175227334686))))) (node (node (node (node (node (lf 1204357) (lf 1008905279020367916) (lf 1204357) (lf 1204357)) (node (lf 1126003272882405530) (lf 6936777502612443775012) (lf 1126003272882405530) (lf 1126003272882405530)) (lf 66528037642343) (lf 1597456)) (node (node (lf 86871016292486) (lf 139652204838996) (lf 86871016292486) (lf 86871016292486)) (lf 8560262142083443769540) (lf 68727329300565) (lf 13826023502)) (node (node (lf 10478164980977407000588) (lf 882793497290637324) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1728711) (lf 1139548161054572732) (lf 1135030259721961488)) (node (node (lf 1466419) (lf 9002839851673342902292) (lf 1466419) (lf 1466419)) (lf 1827023) (lf 3359055) (lf 360476))) (node (node (node (lf 2483101701) (lf 954876376337989676) (lf 2483101701) (lf 2483101701)) (node (lf 8523341855) (lf 134151559610406) (lf 8523341855) (lf 8523341855)) (lf 15906726091) (lf 107212585173016)) (node (node (lf 1220629) (lf 1144050653250650224) (lf 1220629) (lf 1220629)) (lf 8191291231262545068174) (lf 9298276040563618382004) (lf 138546787516483)) (node (node (lf 15100813465) (lf 101164465455116) (lf 15100813465) (lf 15100813465)) (lf 8120901705) (lf 3350935) (lf 86871619387416)) (node (node (lf 33538930286629) (lf 765703206855852070) (lf 33538930286629) (lf 33538930286629)) (lf 843877) (lf 3490145) (lf 17046683676))) (node (node (node (lf 10134610055) (lf 9371846808334429126708) (lf 10134610055) (lf 10134610055)) (node (lf 565315) (lf 9002857885863061717048) (lf 565315) (lf 565315)) (lf 138554371817700) (lf 107212987269150)) (node (node (lf 1237015) (lf 950362886608748582) (lf 1237015) (lf 1237015)) (lf 14027440328) (lf 13872496543863466164312) (lf 810734797835190288)) (node (node (lf 126455045701766) (lf 1071944681774759950) (lf 126455045701766) (lf 126455045701766)) (lf 1007699) (lf 3424537) (lf 98966247473176)) (node (node (lf 101716973625493) (lf 846774597218435122) (lf 101716973625493) (lf 101716973625493)) (lf 8929278100447367282850) (lf 3359091) (lf 900806791724892190))) (node (node (node (lf 11476770955) (lf 9298276004821570879540) (lf 11476770955) (lf 11476770955)) (node (lf 98531217785703672605851654) (lf 130854501072956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129856946257) (lf 116561319460908)) (node (node (lf 6789122479188201341064) (lf 765699906710355976) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8117540287063797563540) (lf 17114833147) (lf 1116991671687872528)) (node (node (lf 33538124898317) (lf 765699907515662356) (lf 33538124898317) (lf 33538124898317)) (lf 1810525) (lf 3277107) (lf 9150539907251877609496)) (node (node (lf 8120639541) (lf 12751994942) (lf 8120639541) (lf 8120639541)) (lf 15906676933) (lf 3391869) (lf 123155906297886)))) (node (node (node (node (lf 1204359) (lf 954873077803057196) (lf 1204359) (lf 1204359)) (node (lf 68723570810925) (lf 8707691955289546227748) (lf 68723570810925) (lf 68723570810925)) (lf 13282196222757368004680) (lf 13087146000)) (node (node (lf 113260302033030) (lf 139653010145376) (lf 113260302033030) (lf 113260302033030)) (lf 8560262142083443769480) (lf 139104933028083) (lf 16644595832)) (node (node (lf 1302559) (lf 10738565132) (lf 1302559) (lf 1302559)) (lf 2023623) (lf 2089087) (lf 1135043453861691408)) (node (node (lf 1089970077883973778) (lf 104463537258516) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 12986944728738600517712) (lf 3391829) (lf 954862082686615580))) (node (node (node (lf 4630683653) (lf 1135023662652096556) (lf 4630683653) (lf 4630683653)) (node (lf 17114325151) (lf 103365502009386) (lf 17114325151) (lf 17114325151)) (lf 16040943787) (lf 107212987154460)) (node (node (lf 46732801155093) (lf 950350790235832332) (lf 46732801155093) (lf 46732801155093)) (lf 1712209) (lf 2023543) (lf 83565836697616)) (node (node (lf 352291) (lf 103363488743436) (lf 352291) (lf 352291)) (lf 14564368585) (lf 3178761) (lf 9150296712871999160344)) (node (node (lf 64325255864357) (lf 1044926383753330726) (lf 64325255864357) (lf 64325255864357)) (lf 1925349) (lf 3260771) (lf 1117009263874179100))) (node (node (node (lf 13745036271623) (lf 136351522422836) (lf 13745036271623) (lf 13745036271623)) (node (lf 1663171) (lf 129754720993336) (lf 1663171) (lf 1663171)) (lf 69826572574823) (lf 13087522846)) (node (node (lf 10671562903) (lf 950367286131720252) (lf 10671562903) (lf 10671562903)) (lf 696403) (lf 13872496542763149099064) (lf 1134993975837704208)) (node (node (lf 1515685) (lf 8707628892800135020558) (lf 1515685) (lf 1515685)) (lf 1007643) (lf 3391773) (lf 9150395792063801491480)) (node (node (lf 6936804533563976614036) (lf 846777895753318456) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7047258181) (lf 3277173) (lf 86868935147550))) (node (node (node (lf 13624500363) (lf 123158724870216) (lf 13624500363) (lf 13624500363)) (node (lf 1646665) (lf 129755526299716) (lf 1646665) (lf 1646665)) (lf 1657386792662171752) (lf 136347495456812)) (node (node (lf 7969822190145161560200) (lf 10738532360) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 729159) (lf 2089211) (lf 1144024264971190288)) (node (node (lf 59927477723173) (lf 1062937482922655764) (lf 59927477723173) (lf 59927477723173)) (lf 8389369941) (lf 3244349) (lf 1116976278525575192)) (node (node (lf 12416622745) (lf 13154648132) (lf 12416622745) (lf 12416622745)) (lf 15369543845) (lf 3359103) (lf 139648580960286)))) (node (node (node (node (lf 1335435) (lf 1144024264971190316) (lf 1335435) (lf 1335435)) (node (lf 1548469) (lf 9002857874867945439268) (lf 1548469) (lf 1548469)) (lf 16712016101) (lf 83565836787736)) (node (node (lf 1224988445433233416) (lf 138555109113976) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 100948774286038799349235726) (lf 139104933028021) (lf 116561319690324)) (node (node (lf 10551960982613777367054) (lf 8707601870102859120652) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1777753) (lf 115457101795695841518534718) (lf 810731499300290584)) (node (node (lf 31339638579221) (lf 134150351650836) (lf 31339638579221) (lf 31339638579221)) (lf 1585320401457315920) (lf 3359063) (lf 1135006070465789980))) (node (node (node (lf 11074117765) (lf 1135030259721961516) (lf 11074117765) (lf 11074117765)) (node (lf 1564857) (lf 129753781469226) (lf 1564857) (lf 1564857)) (lf 68727060930667) (lf 1597468)) (node (node (lf 83418980840616371454885892) (lf 950367282910494732) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 53331750412305) (lf 1040503) (lf 1116976278524854288)) (node (node (lf 1400995) (lf 127552744914956) (lf 1400995) (lf 1400995)) (lf 16711950553) (lf 3375377) (lf 10200907800)) (node (node (lf 64325524299797) (lf 801734202898137130) (lf 64325524299797) (lf 64325524299797)) (lf 1925351) (lf 3309929) (lf 1117015860944044060))) (node (node (node (lf 9740205143286557491204) (lf 954862084565925940) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11953940565910645915652) (lf 8707800054874742849596) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8523735119) (lf 107212987826206)) (node (node (lf 31337759285257) (lf 1099008065611399276) (lf 31337759285257) (lf 31337759285257)) (lf 1728659) (lf 1121531562716496056) (lf 123151745122320)) (node (node (lf 1908921) (lf 8707709957593427836942) (lf 1908921) (lf 1908921)) (lf 2056413) (lf 3408159) (lf 116558433779736)) (node (node (lf 4228325427) (lf 1098979474886524984) (lf 4228325427) (lf 4228325427)) (lf 7315693605) (lf 3424633) (lf 98966650126366))) (node (node (node (lf 1155210) (lf 116562057658446) (lf 1155210) (lf 1155210)) (node (lf 44535120437257) (lf 134155988795496) (lf 44535120437257) (lf 44535120437257)) (lf 7852679219) (lf 1116999922052169780)) (node (node (lf 1946378251) (lf 6936642381429482881036) (lf 1946378251) (lf 1946378251)) (lf 974919) (lf 68727732084797) (lf 917520)) (node (node (lf 2886000655) (lf 6567779561946705330196) (lf 2886000655) (lf 2886000655)) (lf 16980386013) (lf 3195205) (lf 9372062965723380514840)) (node (node (lf 2039993) (lf 1099008062188847212) (lf 2039993) (lf 2039993)) (lf 6912794663) (lf 3473791) (lf 9298113863140357341214)))) (node (node (node (node (lf 7158066364012550996100) (lf 917548) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1564735) (lf 134151425392676) (lf 1564735) (lf 1564735)) (lf 7315742763) (lf 13087473688)) (node (node (lf 3422724115) (lf 9371954912317672259668) (lf 3422724115) (lf 3422724115)) (lf 131405666967751) (lf 139104664461493) (lf 123158389456992)) (node (node (lf 8191210140077751713934) (lf 8707628891700623392780) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 5973385241) (lf 9408965512754617893054) (lf 83570400133144)) (node (node (lf 64325524299827) (lf 882795697656070180) (lf 64325524299827) (lf 64325524299827)) (lf 1013431976714764496) (lf 3375457) (lf 14227767324))) (node (node (node (lf 13221798021) (lf 1135043453861691436) (lf 13221798021) (lf 13221798021)) (node (lf 12685090977) (lf 9002857882564526833714) (lf 12685090977) (lf 12685090977)) (lf 138554371817700) (lf 13087146012)) (node (node (lf 954846693886673028) (lf 14161182740) (lf 954846693886673028) (lf 954846693886673028)) (lf 62127843385361) (lf 17114783987) (lf 229392)) (node (node (lf 10773348923200854310916) (lf 81373390077966) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 16711884953) (lf 3178773) (lf 1116976278525018136)) (node (node (lf 99517816152213) (lf 1044928582776586282) (lf 99517816152213) (lf 99517816152213)) (lf 1990891) (lf 3285391) (lf 139646433361948))) (node (node (node (lf 1006739467) (lf 9298167918430513791028) (lf 1006739467) (lf 1006739467)) (node (lf 8412670170696942895236) (lf 8781695117560772362300) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139654017663182) (lf 109955994976291)) (node (node (lf 84628054252196339615170568) (lf 76974940848136) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 102762974726248130400632900) (lf 8389615731) (lf 139646432804880)) (node (node (lf 128654337392778) (lf 8781587005880947834894) (lf 128654337392778) (lf 128654337392778)) (lf 1728667) (lf 3522847) (lf 138548666662936)) (node (node (lf 11437512781245633052694) (lf 1044938478381236284) (lf 11437512781245633052694) (lf 11437512781245633052694)) (lf 16443580645) (lf 3539321) (lf 9297969747952281223198))) (node (node (node (lf 2080514063) (lf 123159530176596) (lf 2080514063) (lf 2080514063)) (lf 99135754527527676485877828) (lf 68727329415253) (lf 1144013272338382900)) (node (node (lf 1269907) (lf 765699906978791436) (lf 1269907) (lf 1269907)) (lf 1777875) (lf 14020088513050138345532) (lf 113257214492688)) (node (node (lf 4228177935) (lf 6936741465019331723284) (lf 4228177935) (lf 4228177935)) (lf 778319) (lf 3293511) (lf 954849988058529820)) (node (node (lf 855787295240175770) (lf 6936741473815424745508) (lf 855787295240175770) (lf 855787295240175770)) (lf 16040911047) (lf 13086457872) (lf 9298275992726942973982))))))
set_option maxRecDepth 524288 in
private def p16948 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6c40dc8a0c95ab122456a4b5786fa078c5ab4b7b89122dea56ac2cf06e6084456a45ed8b2617b256ac4fd01662b5256dc37d15b52d16195837316892dee1b9821115810e4e1be83928b5303cc59045a786fa0e4c2d385a90bba2de22f4c3230bd12de625a84c896ef089c1004123824603a25bac0f316052ab61c2812315592dce25984dd06e6084424185e98bd213f2584c22316112dc61c180c902252dbe0538afa8b0713ac27483c68ae717642c145538ae6154a5b6c20b0a0d2af61c28abc95972b2c17982f104012c7625a84cc85cb0ccc58e42e1859e0b8212cc2e504b2110a5b5c0ab06e212145664b69815a2b325b3c42316712d960538b0d86622c32560c0b315812d8e25d84d296c30db40798b0b87062c2a58ec4a11639112609b844885d30b441bc82e895030e0c1128a8096bf0b3c05382e296b70db4079838316b62d762cf85558be21554590c38316412d6e19183928b2716a42c9453d8ae614f22c3c5f10b0d2a56276821b092e141a071c1371529036607182f301b12d661a7834302112c361688b0c8b870b3c18e80b3090a0dc417145c18b86170255dc30515752d5e0658b0696ab09641724b0d892a2c32592c31f16492c761688379163917a626485e78bd2179a578c37301562c5457880dc84030e041004b5383d602ac2418b4b86562d2a5a8cb3d09912d3e23e8506968b0b3c0568b44969b13240db80dc95730c8c541848515712c261be836b09ba2c225a5c0dd154a13225a4c0b306e2121456045e98bd21752100c20102252cb61c48b2c968f0d5c1ac8202968b12041714b4386e60cac2408aea967f0e1459f4b418542023259fc33907412cf620885d48ad317c42b44b3b8baa13222cbc5f10b2e0bf259cc4bf09820f1a59bc5070a12108c59ac3e508852cce1a78adc85d30ccc1744b3188fa13222fbc5f70b13170c2c44b2f88fa2bfa596c4e70a352cae02980e0965312841bc8506964f0ddc57f4b2381e60e0c5914b25815a0372581c383044a2c0a591c36d0726167c2f88555164308845404b1f86460db41c94b098a262b9c1c945ef8be217bc5844b1d81720ba258dc3271633102c266438f86420aec1c74b1789ba2b7257fc21915fd2c56055821102112c4e02980da96130e0425b8b0896230c14542c38b15092c0e26e8b0315012c3e1868313150b08a45424b0d86f20ba256dc36d15b52a7e1688a9e96172b6c06485ab0226157e2b9855e9613088c289436386c6141a2b5c5d90ad52c1e1b6832515b60374582c5a30a8f17642a34b0381de2b72580c37715ff13b42834afd871208b408d83630a352ba6574855494ef0b4453b4afb85a20ba257cc2d105c92bde2d485a695eb108c5514af381960372578c54f0a892ac607980c91562044a544ca8901b92bbe1bb850695db0e0c03f811695d702b4560c2cf15812b2e1c08aca95d317c42cf4acb8726167c2f885550bde2b2a56cc38515b12b3618f82cf15992b9e2cf8ae58be217ba571c4dd1506167c570c5f10bde2b7256fc091020d034607e838b150a080c068818e95bb0e0425b82250a252b6e192839295b30cc41ba83a0959f12dc5674ac3870a2b0a147c269051d2b5e2f485e695ab17ac2c882e295a7164c2d485ed09f916462ec859095a30b3c18c82e308262a0a567c38109ba2acc28985e70bd217ca566c2e301ba163e2c785e90a892b2e08982fb0a252b2627784bb158f0e24115851a958b163c2f4855695870cdc55e4ac185c616442ec855102112afe1fc85188abb16a42ae454f8bd2153a55ec37707412aee18984d29573132455bc5a70b52177255ac3890976146a559c4dd09f92ac60848aaf8aaa17c42a64aad819e2a12555c33109a52aa6217845a954f00d403c4aa58bba15262d4854895470f74221407b87ca141a03bc077000a01ea2e8c401085e17440a34aa187f2116a54fc37505d115ee035815e84af091c12b44d98b3a15ea1edc3f5081d04f612382dd04a904ae09583db036a04f2268c4d10606136254ec42308812a6e08080ff003d173e1df845a8a43148400045bd8092057c1db81468a970fa422041198232021a296c133007607240a2450d8a5a152a282c50506ae1432130c24b04c1148e2df85ce891b027c23b85790a4615042e7848d03d202d2293c5270b792a66212842706c92a5e09983ed08f60514003818e952b10a40af45678a46159a549c24b007e0fbc12e425f849600fc1f7825e94ef0cc4175470f8852110a2e8c00d02bd16ee2dd85618ba21582224c42f02bd111622283af08911c0e2f88554811f0f9c281408d811a003404745858dce1c0c244870e8a5729dc53d846514f914a6037836481bf176c2ee85290a5616142a4828105f2037a546c5c30b0913ce1c28337074113c61c38a8c886310bc22e442d8862057a148c4f309e20f1a145c29106020a2a215c42d08560d92548c33d01d9104e2d084118bd2163a1d3c413074e10424cfc14f133d2a3e0a788fa85eb0bec17a8512951b09a41554a8b89de1472230c37506ee1fda22fc461076e117a544c5550be2150a100c51301df15742d485f881cf03bc18280e683ff08041b181fe950f0f7c20d4a8581fa046a52ec32b03d21322233c46908ce2972541c37d06320da41c94a81819a044a034c37d05820c941cb406580ca01a41b24a7f814a063a09fc12b027d) (ReplayFast.packedGroup 6 0x167c1be8371059e02b45a282e305c219b4337847f090e032c36d80db05820144029804f0002042427c84f704a611c423a83510aea10841f88580800303d407b80010afa094a016c02d105620bc5ed8ac917f220c2016cbdb005a1cec3a08ac917f21d0a0ebc4dd15a900b65ed8787005a20dc36b80cb0cd619a40568371059e2f6c56488390702137425b8ad5100e07c432f85ef08fa0b8c2c7858d0b22164c029804f15ca165c2f585130a2213ec0eb844f089a114421c847904cd197e5ed865e8bdf1b5c06585ef0a86163406d80531772204232fc4b709ba032c5cb80dc805b02b41b88adb0b42168c208854705c611f401686dd019616f406d81e300a62ee440a402d95920dc40568adb0b421044171847f0a9e1494083810909f202b41b88adb0b421044170802d05c60f64123847d0b4a17042d185470b3e0df416780cb0b7a036c0f18bb904e60b040298471102e197c129844f089a16042ba452581ee03d41a780ad06e22b6c2d0841105c2091c171847d0b46151c2cf8ae506fa0b3c06585bd01b6078c0148bb904e6014c02788170cbe000425b85110b2e113c228852484e71b7c36884b704e6165a609c10f0251152e214854a907f2c5441f4c1181e62c84381859f15b5303e2a1870317e930360f28acc98170d541c34c0987ca301e23d84a8980b079406e4c0380ce057a600ca8317ff2e7c2cf4bfd806609825f2c24f06c92cde55b8a8295db089c576449389ce08e411f8b370a390fe627384bb156a146411c823516c6135c2848493091e0fe45f24bfb80fe026a5fcc4b716112fde189811e954b014c5524bf584422bb2219cb330e8608ac596406f886601bc0af4bf38ada15ac2ae8bf18bea2cca5f7c22303b92fb601b814497d720c459987ca97d314241f28b2d16ce14725f3c3e509512f9621183c697c72adc52e457f8afe13641294be189ba12cc27d84c708ca14425dec081177a0a625efc08102212ee602680d7177217825eec22114952f6e5ed8739064a20aa5edc31f06321cea5ecc0f315012f5e079811297ab02cc4c64b3d967a131a14bc29702212f4e1bb8a9497a316642644bcf84d20a925e6c5a3179716645bcc1e716f113f62a78ad709f92f260798108978f2bdc1ca40e9862603a25c0cb8105c501260248146978b13144ea450b89da086c2854bc3886a11d220bc417078d2f061f78260957312d455c4bbf862603b214bc2f9052d2ef61a68110977709a41644bb984a20b825dbc4230885173619685cc976b094423e8af89767014c5c54097809a025a58ac0cb16292d465a882e2976311f41714039807209725d7c3130235163e2c782e2975b106420b825c954b102c5524bab845e2ea6277851a96bf11f45af4ba783d6037417d84c8974b175c1464b6d96da04225d1c377070d2e862e1848516a10d2e1a58510973f1c0c5728b3396662a025cec1eb090a02bc5a54b9b865607ac5b94b9989ba12cc2884aa597162a9458e4b978a862b941118512972b02b45c9c1e916752e4600a80bc971f01ac2244b6f886a11c2215c4b30a250a8e23e8b6e852b10ac1518294963b07a458e4b8d819607940704b8b819607a4070406380c601e25c4c337070d2e1e06480f302212e1607e811e88270da42408a8308260b7a5c1c36d072603cc2cf870302212e0620885a107252dfe0f480dc96fb12cc26e851289fb2d6427e45e1867610642f0828c96ef0fac12e44ad86ee0e82253c4ad0762129a59dc31f09020dbc1718acd08220bec59d4b1f88a61452133c2670afd2c560f48b24960f09d42cb4aeb87c209722c7c58f01b52b461ba832d070d2b0625984dd16ed2ac623e8a5c8a7f148429f45f1890229722f4c03f07de05122f1c4e70a31178618784d48bb3078c57945d7861e135a2e8c453044614522e6c375073d17261f3825c84b30b4412c45c786d617a22dfc371158116f61be8b0687070e0c55845b986e22baa246c1990919037e19480de8b630da456841b986e62c520dbc1b7037116be1be8b1e8b5b04dc2de4397826e174208ac38302290dfe1be8396831704c40c54253848e094a12ac24704a90a5e1bf829685c70b3c17142df859e0b7a1cac37d0729144e1c0851282230e0c08841178706045a288c3810a21145e1c08516853b0dfc14e429b86fe0a6a14cc37f053116762f185cc8aef178c2bb42fd8bb20bf22ccc5d90bad15c62f8859886a317c41a845258ae214922cdc5710b7115f62b8857c84cf167413345318b3a14c22a0c5bf0a8116062f085808a43178429044798b9211e22ccc5c708f10eae2d783aa8b0316b41d5457f8b620eaa1a8c59b06a10bf62cc82fc84cf15fc13345258b02099a000c52500010e3e1be838e96ab0334089c38302250e461be83908a2b0e0428a4a5d896a297255fc37916a92a5e1c48abe8af704dc2bd4a8b83822a5a216c13708590e8e1c48a8a828b04cc0a24147826a051a1d0c38507450e7e1c283a0870f0e141cf42ed85a20bb2173c2d105cd0bae16882ea852b093c14a425d84960972153c387054d0e961c283a482bf04dc0af42a9870e0aa2152c38705490aae1c382aa855b0e1c156451f8712147a28cc3890a3114761c4851c831f04e40c74a7f827229fa08dc38b023504761c5811c8a370e2428d4ab589ce2ad208fc38b023d2d56168849d16a92afe2608abe8373)) (q (ReplayFast.packedGroup 6 0x16b41384519815a0c7c23cc0f309ed09c63b3874f04e211f42448b270ee909c6390874f0ece02cc1b886290c5611e41bb8abd02560c1418b8777150a0b8c138872e88f31c843a78767016616ca06fc0df03ea11e43ab447f81660dc418e81e308fd11e628c859301660dc418e81f501be154c0f184788aa711f459384368a3307d438c80df8b26185c32380df08fa120c59387b08997139c2c740df8c2e191c06584b50f5a07b40fb85930656078c06f8645073e10e4182879b0816132c2e985690aa62a143bf865f0f6614644fe465f8c7218ec09545198f5a1e6c20584b5044a077410c819d0a322982322c3770aa5037e30b81ed03ee158432384b50f5a078c322837706560e8421c82af0f36102c26580df00a61b02323c5610b2602bc4b94645894e265a30cc5ef073e0c0c1828afc8c2f17ac2c945ef86b20d5c1168baf0bdb08b428d45eb8ac2176605589728b67129c4b8459383da1e342c985610b5a07d40f687468b5b02b44b9459586e2032c5b4459383da21222c7c50704622cb22b8c32b1765098e05782628adf0efc221456183ea07b4060455d86de2b322a9c4a713f914d656982e28a4b158429a451981ea106c1dc84a88a2b00ec288c3ed0289124e191849289ef03245448b7089c313a428444df8a2a2b9c1c84493863a0cac3b143df8992297418e876281eb0f7c07a448781ba2c141c9447f890a11e625a8b5088df17b4559444f890a1ba2226c4c9156e0e42131c36f04c5112e1a28343040110e619a839e886f1214241876888670b041ca442186d6120c204cbe30725101e5fe828687f302ac2de43f1815630121a8c0cd17e909c6138858c818b088403f895c8183031400380c084e702b42de42718e062f62000c001103d099e24084c884c7032c2448c0c846b032c2de40d981e62b02016c58104e216cc20640018f0e0004016873901b2098a095c4e7043208ac5f48afe81b30ddc09287cb01b220b4095883117b215642cc8ab115fd04ae24981e9046903661bb81250f961b543328667171204ac4188bd9096e08942ac855d0a8e17e428a8a9508a2201441380ab03ca0b0c06c8053101d098e09287cb04c620c40798b03105d098e4178739024a1f2c564882d0656032407981e915e220140f6823584562f72016c001005a1e1a10ac0c901e60c7c05683710b1e0b8c2c685950e06154c56f811081632f642ae85f9044a12dc58f402d805a1cdc18f80ad06ee0dc409280b1046a12dc13187d103d20852131c0ad06ee0dc40658a9515fe1f1423e8c0c846b0c7c056837706e203cc540855708222ec457f40b1863e02b41bb8371024a02c432286470faa04ac3e881e9096a08565978b5082570ddc09540b1816213b40798377063e02b41b881e9162a12d45a8854508fa153c5b640b190420324079831f015a0dc44128ab50162087c23e8113158a0b8a095c33707f100b639b80ad024a00b4095821517261f4a10ac0c9181e2c52095c4c30dba09cc59d402d824a00b43e4804f81e62c0c411402d90422b2441240018f0e0004016804e81ef02ac0f585bc809f2f6c415836d01ee20b41c985a30b321ce406581e914ba16f423e80a70156201410e81ed03aa050c027812881ef20ac1b6873917b60e4c2cf870315ca2b240658beb01b6201405581e50b79036e24b81f101ee1342016c02d00022f6c3c381290e6e0dc427a80ad01b620d406584b5173a07a44038acd043a07b44c48a49042a13b407e8229040615bc0df85610256284a06dc0ad06e20b3c541859f0b42168c208854705c60b8423e82510432099c11a835107e21024282837d019607a425b80db0b2e01340298263045203dc0278813051a0fa4182840702b5102654185a30a8e02b410c83710b421044171847d01ba031c27680fd0452081408f857b08521412203c4ed01fa081408f806b0b590fc658a86da86a32a0c2d185470bb1099e541821906e202b42d0841105c611f42d285c109ce08b428e844b04ce0d44160827286a32dbc282427383d21b6a133c0ad0b46151c5794235962a2102084c49709a103de10c804f01eb0f7428240b1956a08e411a805189a214141ee850509ce12ec5db8518805b00043c38bdb005a20741b88a830b42104402882e3014e02b40598733043a125c0f881d50a0a0fa4027405188fa1cdc0288a830b4210441b880ad05c216942e085a30a8e153c2cf837d059e032c2928b2501b604240f18bb9041613441398505080a0b045e14051845a2ad2027c4ed043203f411482050e1e1412016c81d0f922a0c2d084110b3e0dc402780ad176200b2027cae50e062ccc21984bb0e8500b60798a830b4a17042d0854f0b3e1c0c1b880ad01922d842de8bc90222078c10584d10a0a101421a818508dd00065ed8787182600b400087cb105a20ac36a82c117b620bc1b983930b46166439c80cb096a07a452e8b5308fa201436a80cb0b46151c0f680dd014e16ac29e859f0ad208a410b81d3030e292452581df020605fc04c400180021cec41b8b951069000654185a30a8e000441f874080032a0c2d185990b422b5c208859f15ca0dc416780010c2e1864392873f0902104c5f085c3096a0b8c3a18733098e02c411684ef042e102c204840701fa080c0c3804f09be13842bf404f89f615c421b857e80032a0c2d285c10b46151c2d084110a9e) (ReplayFast.packedGroup 6 0x14f42d5411b8242046a28fc92f02c628ba265c1271579127647f816111f5112e0b889fe88030864596830309ce147455a85530a12023c5b3406580ca2a9a047c379093a023c57c405b93f205ac4e2405980b6016400f410d863a2d22024c40100910416082834502190d2635982c10eb502de0fa81ed016e1d1a078c3230725038614c8341072102de05b81ed0f1902de2d380f115b6168c2a381ed06920c940fb86e71716166458e84b50196090c1be80df016e0cbc07086e0816f169c07881e303da0d2406581f70dce2b6c2d18325096a02dc363824301be04c41bc86e90bde2c24375434983da0d2403888028693090c151c077121d09d625a87dc81c309d4070412d807600fc17340f9828e1304200851e81c3230417e40b783da07d407085a701e202dc1b585c306460e4c2cf8703164203cc38b40e181be0b642d380f106fa170c19184b5019a078c05b836b01c20e4a05bc1ed01f2169c07885c303ea1d44191837d01be078c05b8adb0f2d02de33c80cd096a0b642cf85a30e06151c05b40f9854604b407c812d03da169c07885c303be2b6c3cc41df819a12d41918225089603ea096c0df06f203342e184b50b4e03c419181f503da078c3a98225025a112c1c9412d896a077a07dcbff072503e62d380f101be03342e184b506460df416c81e301c3167c2d187030ad2151c09680b78b660384110802516e2045c1a480f301f603e402082fd016e092429f42a381be0de40fa81ed0546186c30e812a854703342e185a701e20c8c06f82a30ab2168c1c9834516410a8e1bc81e30b3204c452e830308fa132a0efc5a315fe166459841318b32151c151412d825a04c40ef45eb90a210ec40145df8426042a2e1c1ed03ee07d43a785c304422dc4381859f0f2a07dc0f681f50e9e169c56d80f08bb307fc101810102bd170e0f681f701e61e522dec139026e07fa2d3c2430b4d16ce19580dc8b4f173406f456186562a92151c32b14ba0a8c06e4487865a0dd457c8afb007a02f21efc35706b20812078c1ed1095037e07880df03da0f7c0f1848703ee217442a827110be0dbc24080cb16d21e421efc0f103da15840fb83df090d15b619283928ac303c40f68849090e2a0c2d185990be2121c13880f103da078c06582730f2d12be2778ac68927166c2b2448783da07dc13880f101be07d40f1874f0e961d243a88493096a120459b84c888ff03cc5ae8a8284e307b40fa80f104e21d1a188c22901fa080a138c1ed04e2037c078884a860b0c14188828c84e303c40fb81ed04e20f7e065885903c609cc3ca427187be11f40f680f104e21e3c210ca5d156e2b6a1efc1ed01e209c406584b5064a078c210878f15b6167c2d185690b32151c070804d07be216c10c822915fe12bc5a343df83c6133420286710ce6139c11685ed07be1474181830f0846215c59c8b1907ce0a34421442183da03c413887d903da09c40788c110f1d0f7e27385050a0608fc2f74271819603c40f681e304e61e32118cb3714b903c61ef80f104e2078c55c41a5877e12a2078c1f501be09c424983df08fe15840f180f1046208e438d80cb096a087c21087b109da121c4f28973033a0772078c2710b4e12d40fa80df09260f7c23f81e30e36032c07881a50f6613b410c80fd0406061c5f784878ada15a457b85d3072613241b38b4e834b169c59680f104862c3a078c47f03ea037c1ef82710b4e1c6c06586390c7612d424981e30efe13b410c80f10f6604ac1b3848704422942078c0cb044a2fcc0ee8187040603c454084f70ab206945e845a783ea037c138849307be078c2d9848306d6169a2d9c47f0f61121e1c985a30b32151c5a6427188fe07dc3d783df08fe07dc0fa827103ee07d439083690632078c243455d891216c22aac3691701121e06584868a1b067c0ee43df88fe037c0fb83df0f6d0476114811c87bf11fc06f81f50e3a11fc06f81f703da078c1ef87ab090a02bc2aa84ed04321e04065822901fa2b3410183670a1a2bfa2aac1e30aba1ee21efc47f01be07d41ef87aa8a1b302428443df83c602bc06484850926037428685df096a0f7a23fc5d90b7a11fc06f81f503c6124c07985b30ec6170c2aa858c8b6703cc2d945d988fe0db40fa80df0b7a124c0798b5d07250fe606483f88b7b07d40fb85bd04e22d5c2ec45bd83ea07dc23f80df03c61db444e82210a3111fe2f581f503ee11fc13880df03c6032c2de888a8bd711fc2ecc1f503ee1d72257c18717dd11fe0f181f501be11fc25782390bd512be24984b504521cac394836d090a185a23fc4af03c607d42b080df047e11fc2ec4645881a0154315c5310b6d176631585d909260864322462b8432124c277851b161e1fcc39484210fed12be12184af0ac207d42ec8646895f18ac0fa80df0ac207dc0f681e3092612141b880b316a2265c2578b2d094d18ae0fa80df0ac218aa323c739041a2792315c49303c618ac06583f10a8a10442e180cb015616f44c78223113d19163b48b730ed518ae3ab84b50926078c5d040df8486037a314c31d1741185e0598b508b6702ac11084f68abb032c057855c8b270ddc2a9458f81fe063a2a9cb2d09ce12fc2838be70a1109c613887af015e1c82138c0ab01661d9a06fc1f701be1e8c0f681f503ee158406f82710aa6176442c455383da07d40fb856101be))) (q (q (ReplayFast.packedGroup 6 0x3f45d483a306262e3c08f426184c2094a179c32308160e3c55b84c680830104011809100a909ee1e583f504f611ac206406d80da2fda140c2f305f20a021a2c1270001066e0cd8a09147e069c51e419b8336285c0ca8a468337064c0cd8a1085f710a4212820485df0a94154826d010d0a762738aee853702ac1c142978b0e1c0c14b40a3814602f214cc2d105aa12aa08bc29b05320bdc1a54111856e0bbc2cf83450221045608b811505f20bec1a6834f053a17dc28b491580460f2c44fc27904a517e62fc85d0913b26144c381b512f120ae059820d11ed0e561bc849515fd03de06480f686830db41c942ef8b0e1c0c41540e18ab603842c482ef053504461ca837f06820442418c319106104c60f4813090bf0cac5d340d18b7a0342424c1c108f612aa17ac22705e9175e18085d689ef033442442f58e0613dc17a411185e6044227bc07f09ed0d161a2839482230204088829885eb2b94381822705ea2bb242ec4bd09ad216e1a88ae90729216601d814490ab13ec0d584fe8b03160424546e183da1b822c9c3250192089425b80fb0b260d141004849896e0802421c43b09fd17e65e385f8860b017419e830501d520fe1698be4906f12145bc45418a8215e2418c36905bd1c060428700905f15dc2da482b81022ef417c829a904f120426341e183c2167a14bc081052d03862ad87030b12167c070481581e60db45ae839090272cf4171481186062efa407c0ad05c5006e06481eb16d50026004801b01791fce0f481310e51170e19185c28fe32bec176832f15251ee654b81b3150e140a3dbc45108be27ea3d9c103121d1ec611381148f230c8c5ae87908b1700d405f41118b16157c08847af8bba2bdc3cd441b86de106a3d6c36b1615099e18e82668b970d0408545818b02172a3d5c081011a25223cdc3230f230dac1c9444d8646113213fc40b064e166413f82f71635199e19a857385860e1a29ac4810ccd133e20586d4880f0cb454f4269858609a419a8407051d09fe2cc8573099e2ed413f441b815e14d20d9c3dd0835068652381b3142106760ce8a0d147606844c244a587660f142524647877609341e0824f0c8d1e3e18e8b508f0300fc5e0470f87ca1c3a1d5c03b07551dfe1da83c308851db61968a9f16ee17c22bdc4ed040e15ec284476b8ba61da657285d08adf0ec42b7476585062baa3b1c3ef0a591d4e0f48b4a8e970ebc1df84a48e8303240f584b31695199e26e86668e5f1cbc4ea4739863a0cac3b2472f92de035c476472b81922f7a333c66716f91b9e23d86e687ef0f941f382ec87570fa40a240dd844a03720f0c70306a1062e0ee81e103160fdc1d547298ab22fc20e9c1e9096a16642b58a5d03ba11f40c381d2847308e44f2471d84560e8a38dc5e515ca2c5a38bc22b048918e631c8a328dd30a345dd828a8dcf0fb4252452985520ab413482cc828f0e242778529040901160228146834b0ebc0d24259865e0962370c14303a913de1a78114851f0cd4161828e81bb032c06e84f70a860d3c57046dd8faa20a404086de8bcf179c27d465b92ae252c0b0894e8c7328a42628a3481d30c0c07445678c7218ec00f43ab8ace0eaa32cc6590cb6007a2cbc38115ca165c1a3842a87e3032c1f845d1896e174209fc1b1027d104e18c84128dab0cac58e46d186562e2a335c36d1791186610e866a8237033c08d407980ce01e214ac0cf052917c619685f089970ce42654515824a18620e6c1cd0a291b1e1bb8b888d830cbc55f469b89da086c5944679871e0aec339c5a50b8211d2338c1270b990a560908a8480db0d9403682948cdf2dec1a78ad48cd7125c28246638cc61a42334c6690ce6120433e4669890a120c34d4535891214d2331c68d0876198a333c5f315ae13ea332c32d06ea2be232fc24b078a0ecc19982e715f202e4252464788b60ab230ec45508ae1aa230dc305152104ee09d844b02de17b230bc4ed0a110ac634382b10d0517c61ba82e68bb301c43e44417882a105a2dcc31f0b71170e1b680fa893f03cc24f45bb97fe0e522c9c343069e2c2a041c07f01061fc22bdc06701c50ede1db8442887b107421e451d88ee122a24fc4dd1595100619f84d6827f06a40d68a16804f009c09f43eb885215ea142c5bb087909c6015813e84c315f4299419d833a26040d98a04833b06740cd897883fb11ec0c740f986620de424a8af8806700cc1f0828504b9039621483e9088501e601b8078811f08640fe80f9011e139c28483c1003203920fec0f9011e0f041d9844282b70de413040f9826e086409c81fe81eb0f9c1f5850481cb057c1ef408f811e147410c80e507be1002072c4e70432170a047c0f90a3a139c5968303011e086407a83af097e0c4c2ec857b02be07f4095811f002a09c41bb818f048a127c0a1812903aa03940ad451f8a3e280c490816d145d147e28f816702c2246228fc51f1431147610c8b2d09ce14742c98b38889717c4225891d02ca2452225c16b089517c64958a1502c628b22f6c5ed02ce05b450045ed923e058448b40f98432139c28e80f90b27108c21783df0a1103e65968b3909ce2cb4181808f0a3a012410c839701f209c40a58003001e164c2e1c49f07be141a2c9c219048a2cb41898303156a10042c980c306b203ac08f81288b67001400a80be8aa7006400580788a7f) (ReplayFast.packedGroup 6 0xfc1f783c9028909560fe899b04aa14ba1e4c1bf0a3909560fe899b02a626fc0a489a707ea144447383cb029e26e421a825513760f2424689c30a7f070428ec1d9136d12360c882790796131427c891f081e259c2da81bf0b3a14744db43c9886a07f44cd8511029e054c4df83cb0292269c1fa82551376239c13c89b900c2270c0d584c509a2211212ac8e704f200a412889b9027a01844e1853f098a00ec1e4840f11fe16d40e5c57704a904f60e481cb12ce270c246813c8a7f259c47389b901ce035c0d88744891b072c4e182dd037a07144db848d13710956014827904aa0b640618015154d14be54989bc8a2307f40a8899a83fb05944e24061839a0fb42888bed004200fc018853f03fa054c0a4814f0b9627044b789eb0fe21cbc4d8812f00c2091c02180570a5e148404f8a8b1395172e0b58967137a26fc4dc89a704f2245406b80430afa14cc02b453f91ea243448388dd02a605240a783d5121623f448182790086035c130c26100ad071e4cd89a302d2267202dc05b038d07f6476816b11cd016e02d815111dd016e02d81c7938a058c4d24095812a1bb2096c12d133605b44dd412d82ce058c4ce405b83fa059c02d8a11038e07f40b3805b009a25a40a789cf01ce277a02dc1fd00b604b43c083c90a7e053c3b183e90a02072c22383bf877e12aa29fc16b09861e04011804d13d6053c0a9872f13e21fc40a483cf13620fd4021840f0c56015a0fec12d0f0207f429f83c9839a14b41e483e90d8114fe0a789b903fa04b43c089bd00b6130c026896701ce035c29f85cb0e96270a29fc781137a27041ea815302920cc20fec14f1422273c0fe83ab037e08260a489b703b2269a0fec9cf137601344b380e70ecd016e096804d00b607f410489bb0a7e270c0e6814f12ce039c4e787678206035c38c453f83fa14fc0a789b88a7f07f40a989bf098a2822104c781137a054c4df83e9009a14b40a7820912ce039c4dc89c305ba035c262876683fb016c0a983e9025a1e04026816703fa14fc4ed89ed13d214b40a7896b01ce274406b84c50eb908261f482088a7f059c02d83e9025a14fc29681c7875606fc0e38149138e273c0ec89ac8a7f25cc026853f029e039c4eb89df81ae20be35980710e311d2e16e87568d83054c01189df02920cc40b589f113d61fc44d883f5081e16d42bb8252866327044df89bd134e245413c83f5105d04b6360812d00b607f61f681fd0413072c3a541fd938a059c4f2412d87da126c1988145000e04b41ab835903fa2a2c10341fd846607f4104474b8a021d2c22346c1940e1b0450889e314131be403887a293c70cc44f182eb007e2eb44fbc14f09a1278e1d581c70ec7054c26846c1940e1b043b186f88fe327c413c89ea8ec70cc43b1837913c51b0636089e28ec71fc43b18af88d830de43f8852d07de1b0457c80f910e60ccc029875c93c7111402d49df941227dc50883ab038e054c4e789df098a270c0b389e293bf26fc0b389de939f26e40b389ce93ef14b41f183e9029e27da504c16b1412270c29683e3137e053c26289b893ef27dc5e289f0942328244e0816713c128260b9816b1375281e0a78153140b27f44fa84c513b1172e28084448b130efc223453f85ba1bcc038879e8a73072c2884297810203cc03880990a6e14e414b854f0b950a06140853e8ab7032c09841178abe17ec2ad85890102114408b4a01866a0b0c6058bce86770cec5d249ff85ea14dc5fd49d596b2144a170c0ad05c1263e2408554897712ec5d4498183e22d8a407c371101d15ce1ba832d0ae525e619b8125074925c60928abc92bb0de41b24957867e07cc07547b180fe1ec24a7c1ff040a03fc0fe4717824e07bc10b87168bbf01c42ef409d80e202724a5c2fb0885227e150845e8f1f0f3c44f477b81fa13bc117820482f3299c5178179144509ce259877b0e4a13ac3e58371015a1fdc3e280cb03d209cc3c787cd08fa086a3fbc48503d61e3a275c7250ef613ac3e6869b0fed13ae4a585cc843b087425083790cca141428383e709d6110a4a5c21909da1dec49587d5096e1c94065800106f22ca428387c508fa125405581e516961f4244ec47d06f22bfa3fbc7c50feb0c9456d85a30a8e0fc210dc21b1601161634c85848fb3122444146778d321f722c2c5850fbd19a633486768d5713e423a46998d321ffc24487f48d33120c24287f68b0b12043ec444f8b0a113c37946778d3219dc24486aa889f12042274467913a119c52a846514ad227652c8a5f08d6298a1fdc33106f20fea0dbca69098a29820d0c89d036e06820dac1b51409067e0cf819a8347068c0cc81af140d068e50681a3147524ae115808e923f00941e6827905ba0954417c82f081d24761eb817104e10476092811c922f12cc17949118446292a421c3730426210a24cc33703e20ddc10e8619092e12641fd46e9846608f452544d395b61da42cf43fb8a0e134426983fb0b0517de0658b7e8bdb299450c8165145d161e57b85ae893312642bfc3dd09a10fde123857e80730fdc1768afb065e00e22a0c3390749112e22585ed02e605a4488453f86522caa116c22d011d095e0938b3e816b02d42a08256871f0e3c37482cc8a2f23c413c8a52884b070c53f438f86760cdc166429385260ab21c1c37311190d361918b82869714fc04c411f845e)) (q (ReplayFast.packedGroup 6 0xcf600c801301160472140c68b0d1e0e343438607056e2b2434682810d25045603888f881c3021422b822701c20452144c5a10ad9047607e811c80bb0cf4125824d00ba0a221d0c481024e27f21adcb150d110cce197831586f2092c005801d062a0b9a198c2b7056a183a18ac31515f10ca6125800b003a17c43328315894202f2186c0810c250b860408962853f02b449f429b8be2073433242818d0e0f041dd845108b20b24539427f92b608dc4a9895503b2253209dc13b089506d60cd827f036a068a13fc19b0356068a13dc27b0c7a0dcc1b8827e84f70dac1b6836904f509fe12586a101f21a5213dc24b0016007400c80130ace03e432042738496002c00e85f10cca126c05e426589da09920e2c49b038909961c580fd107d0966191898e84a70dd432f41c586660712123c32517f108fe18d84890b7d0826113849e84030d741ad831483130d2c1c8417784321112098c0710df904ae1f6884882270c6c20588268133032c25b8752805f04940c4400990460024087802f031100f60928ac28013208c10087c9099600041968377007a1abc04c80090db502660de892b0dbd00f62658001065a0ddc01e873d001220ec0de892b107900f62658001065a09641bb82530012044c31987150c621e240de812b0f150026265825906ee00041c2817701f21254004803d047e02642e4850482270abc19684cb06ee200c09882c3022620840f382090e6a24ac13f87290e8508262b081bd041104c6410832d09960ddc09842098cc204ac40b41318e6e03cc06681310ab22f7c40c402f9046132c01742019046080419c8abc8403208c55e830306ee0e842e680c704de2b0c139827b0412208c2e68ac3018e2e7c2a1828104021b6c3578b150de508065ec855f0bf6033411284b701e6080427284e30686031c41188c511822af418b872905fa09941248b9f0b1a150c2e68ac3048e174439e424780a61b445c6866d048e20b2140c7150f1215c435e427384e6178c4fa8b41027a252406f807f13b21b6c0f486ae84f7210436f87430ac220f2139c4e70f71096e029840b057e2c6c2ed85dd151a15241404259843a000212ac0ab06e21fda129c3a115a20002077c0ef0f61091e40782e107b21602104c2730fa107f614f845e8397227c4fd41c9824a17320e3c0cb096a1b5458386d0838b02e417541bd81921fca0d8c2bf13fd066624d8406818f031c406878703321b4c41285150a821f2416187ab1031066636981b1052a06620d8c4cb009d031e406881f0f0e06c428a8737104a031c410897905861edc40c40c78a2a209419a8abd1046031c2298b98818f0cd455e88230be617d42088b4510360dd40638a8483631e1c39b81b1037a066436941bd8da606f40798335157a173422289f9104a207c40d831f042a2dec23e84810bd6260441041bd866a2af441141b18da60cd455e804f033301dc2ec890e818f031c098418996222af2017c125005e1f4a0bbcac3161a00020aec329162504f63e787d108161f1a05dc4d101761d92097c0f30b71044e00e800b017a1db205ac0f30cd62abc089402588f61092004c37905a203e424a8b0d09a22aac12583e1007a002418684bd0972028c1e385830049027e014878e81330b4407c8495161a096c28280a315320962030c32507e1015e1b98211053500fe0798b7a805f000409284ea804b2a64281402183fa269401089ef00c200bc012803f07de05140de816b029201dc481890103b223f2017c021004a05ac0fe8435005e053c0e3402f934a2a3c0e28bed07de267a010c1fd0042053c4d2402183fa269402b802100c200940b581531216274c017852d03920ec40a489af14fe07644e4402f806e14e44f989d300520134128896d01ce035c0d882dd013227240de8a05005d026616e83d5013e02d202bc021004a05ac0ae805702a623aa02bc15500ee242a02ac33315f100860fe89a5004209e4012816b02a201dc46e402f8e9e29dc3a44021804a05ac0fe802f004200a4097805511f6018c0bb894080ab04bc0b5815102ee0262017c05507ea0ea4030802502d607f4097815d029e05244d588fd006e14e44d9802f032206c40cc8bed12ca26a41d88a7e80ab04f402a802502d605740a488fd00ae250a0aec1fd134904f6012816b03fa05dc09e814900ee23ea09ec07711f904be09788e50292238a097c14b02a2266202ac02502d6107c09781fd02ba05dc0ba8055013205444d2409991c623744708057806e018a02ac0550b6a15dc3c7405580860f54123840f04f61e3c1fb85750afa12c4290853300ae0154065818903d202640ee856b0a750186012816913c900be26283d50052094c2bc84d90a4616dc245843b074d009601283c9137100960fe899b086a05244d380250a7e0182012c1fd133600bc4dd8153137e05244d383f5004a26f40a888e704aa078c21a89c30bc206ac24684f9098a1414433402f804a26f41ea825504de07f44cd8435005e01840a981510292270c4df88e7134e13141fa8331081e247c47f85b512ce00dc0e5402f827a07240178966804b07f44cd802502a2239a012c3c9137207f44cd803f07de051401289c3038208221e4c1fd029e266a012c1fd133600940a489a6804b0f4c0fe899b04aa09bc02183c912ce009406b80570a66166c0a989bf098a0f6a1e4c1fd1336) (ReplayFast.packedGroup 6 0xd8e261858483e702bc3fb409386e6024a074c5e9053502e60f9833f093602e40e280e701d20d8a019c1f3093600ca231c1ff0b1e0812019cabb093602e40e281f312ae00cc2684363806613521acc35906c5073e0e781d088bb2dd43af445982e22412228c31b03ad112e14982c6839f2d7c0e7443d96ea1b2a171c46f05c508c6059855c80c32b6c2d185470b32167c572856909660cac11180cb03d2108403086d5058a10ac0ee823108ee0f3405484e5031503be079822701dd10ce0938244859314a4164437b86aa0d842834185830a11c21a7c4d1097212aa1a5c71b156503be0778b1e866b01c4487425b84762942117c2c110b508261b6843283970db410441b18bbe0d3c421411f8ed2179208ec2c10bf1046e08f877a80a701c4106810a807b1e7c0d887e501fa08a408d8757007a21fc029888715b6167c572811c83631e7c029888717b2157c2fd8053110e04762e8888080db08841a54053807a21fc02987e51256221456488830f36167c38185a90f3d014e01e822d06f613bc036403d807a1f94092805316220e92029c03d0fca047401e87e5024a220428a888708a6072a01ec0530eae049c01e88851102206c222843b13f1045e1f089e080a7014c37940dd83d20372029c79f007a22141b9807f170e155c2a78093103500f644086f3007a1f9426587571256221c08b886d00a606c208bc4cb0eae00f43f280c91256221c1bb83350cce2e8c3cf8877055e03cc08b8bde807b08bc01e8882845f096c117888084b7132c0f48756845f1bcc49588870966132c3ab825b10da0cd44b8406d81fa0e2c1178bab00da0e8a152c4dd096e03341128add0be617d456b856b09f613fc42a850c84ef114c22a889a836b09dc0da416b925e29940b58a2e849b13b41268afe849f010c1fa8644849b0d641034089849a093c1528088821307c4084442586f213a424885068837086430b441785a22572206c0c10b590bb61bc82ec8817108c5504409832a290a203c015000e01d21fbc077124d0fbe1f68bec87c309044fc43db896a0bca1a5c22b13cd03860708abc80d30b041a5806887b307843cd43d3858211d21e4c0fd040909a622f81ab04d1070e3b581c2878f173406141f58772173a02cc1f500b2039a190c5a30b3216842088321106209e426341d38a8e074c05382c48203057c037810106c90436079810c805705c4015406d861201b21dfc229042e09121dbc1f7082e13421d4c37309f90e9e232843c87070eb41db437f83562eda08cc021121a27040b189a2808f011c08c435b87d214b21a6c005172104be244812e867b0c8c24187af16f10cc618f841a865307ac0578485130d0c360608bd485f322f446b82dd11a50b4e09b82d505a610a41f483c685d70b443c0429987a20fd420642778912120c41641b59012120440241af8a020f9414c41ab875a0ebc22d41a3857a0b0443841a180260064043419f8dda0b04437409584ee025209fc1a1035604fc4bd81af1315066e0cf81a30335003e0078015010d067e0cf81b48357068409f81a7035625f2173c07f0e010b8618c83a6858b0cac2fb42b186da0e0a140c6470111062e17c818a83a7032c0e94257863a204a129c2190af508c62598596828f04040a341c3863a20da049c0f30bbd01ce06680b4805700ac292891c805700ac049807282230ebc1df409986921d62045c4830fb1009e1eb802681130a04044808b0c6e03cc04c82570d0e033408881df061a0d32088c6a116061a8a044c3c501320ecc12b84c30112128c12982810c6e022c079809904ae1a1c30f80c90c0e2f7c2af86910c3a1a4c2fd8b9881130264348868704ae022c0888013021e0064044848105c2181a088c24b0cca1a22070c3030bc50266070808b1256026434340e187820eec4958459043213b4045811101c21a8c1bb84cb0c86141c194862d0c2611f410a869c82231a7c1bb84cb0a0e0ca4313863f0c1e11f410a869681c3022c08786870016007400c801308a21a2c2658329011202fc4b08995010217f42ff80ad0de5026604c86130c3a044204cc33101c1022e045868b067a193a045c64f052a08a404c838d0d0e0f0400c83bb0026022c5c283131756118c15882c50c3a29ca04cc61f013211f412b83230d0e092c0e1832f05d62be4053836706620e442d18547064617da0e1c6870662187c04c800b003a006400981c30ace095c191837f0b46151c12581e90bee0b7406f8a4c8387187c56d85a30a8e0d6c12b409984ae130c11882b3065e0ea430f8257065e08a407e832304960f4c04c83c905cd026610b80a70386080c27784210132190a1e9c32f0646092c57c83c986ce10221d4c24b0016007405e84a505d508c612b861f075208c412b43a9884218ea1d3c0ad0aa90ace1bc8264853f0864282428789960ca2140c3c10776117438e4257874e193c3478ac90d260a041d3868f0d0e0f0400c83bb0026143c12b828701120a7c1cd845908ae02144af429f8032004c1d380890a1e1a1c22b8687053e02144a3429f87820eec2314287866e092c12682af053e1064143429f8c0e0acc34142578d1e0a0412b82730d1218dc140868f00260e9c00c80890d0e0a7c12b85fd015a002c00e8273017e021449f429f80160a043478257003a09cc05f8013074e0064044868701020a7c30f43a78502)))) (q (q (q (ReplayFast.packedGroup 6 0x25403b892f02c609c42b18531008105d6511802302ea05e45334175804605fc1f58175145d05fe4ac802302fe2944115837e812b296c4788023176e01dc1f3892f14a60a2c04a407b80f61112129c42909da04020dcc8f712520b74496407b859206e41aa836100f5093e247846e8373110c21382c880570f942bf4027825a2412011c023029228640158023072e008c0a68a6114ca299c20e8465004e01dc0b2c171125d00ae0158149004500ae50c816514ca008c0a6814b14c223c42328a6700ee24bc01581b882cb008c0a48a65145e107c0118a1902ca009a0dcc04912b1009e0a5802711e1060e0bd825a82af1024474405f8dfe115c3864023944629940ab8a6104fa28bc011846508d6299c52d81b912b205fc252402380ee24bc1e5805f143205440118b8f14ce06042524023925e23c40118959030605fc533824f14a1017e0b8891d053220cc36c856504de0af42938a5b13ca017c165825b14ce0a84129427d82ea288a0abca2314ca054c0ac8157143223c45248175145e01dc497802b12b22e3c5338181061900ae48e85630a6200ac0208a5a849f08ec114822b08120a9c38286c3049e1b34157827d102901061ff804088132414048894487ff09bc16642a780de117c5548b8f054d0d3606b831e857f0d3438e42a787fe0a9a0cfc2bf033d06b60ca81ad13050f5e0578968850b234446782dd1175009e1eb8285004d0ea6211810109da13bc0d5844083732d040dc889f07fa2eaa0bac9e5047605d4528434d885e300a0bcc18312b20fac0bc430d94a207ec0ec8a4085eb1e0459485e88577068c15d42998532124c48e42bb8dee0aec37640818efa02043ce425382fe25620dcc2a10861057628b8a608247114c3df84550f51033e0b1892e817b1e843d2843b0f0d028e03886fa80af0ce40678122806b00d4158830d00ad00d617882b10372035402b80ab131a03041a6837902ba00d405e80a3014a094a0aec92f05ea2994282817102b90bd61d58a1902c60bd21cfc9e108b22672198c923141a05c452242f18562015c178830d874e01c437142f180ae06e406a82b101562634178834d154e122c49742f581c628ba178c34d018203a450c8aa7125e05c42228a64823f137408f42b184320ac40dc803d015a0354060824112e50ac6158884b0b9a04943eb885316ea214208fc11f10850b8e26e8330856306e40f2823d08a10a9611e89d884ab0dd41968241073d08e61d88588844f089c49841b9837208e402b807709160bd20dcc2390372015c245825505620a9438342b189160a94158425584aa08e414a87e68563043c21e42a5856203cc15242558eb208e60dc805707520bc411c812705c61234371812709e60d9c24686f704aa1bea171c2e3024e123437142e3824e19c401e80b300ee11dc253848d089e24f450482e30df508e611c8b750ea108e61868077105e24bc204803d018202cc11c440984822b62186c747061a01dc41785cd048224ba178c2f10753132c417807705eb08644974239905e08e2178c2f505e20a543eb42f18ce20bc41d48445007a02cc1b8848908760b8c21281f9132629ec52781cd004a102450e4425852a1faa178c2f107530a543f642f18ce200f426e81d709aa0bc42f28ae50a26087c55687e885eb111417a89f9063f1d6c21d875e861b00f425380c10166265c24484370ee90bd60928726854b0bd4085425588760a9211cc07711f106e602b888f0ec2049c24686fc82bb073450c4057861a08e40ae8057100e03cc581800880af06e406a8255106a015c4118219092909560558b9b04aa1d04411889d007906e602b800882bb0324079810f1072202c00480ab063e06e401e854d0aa20dd438185470dbe2e1c0ae86dd0cce205a02bc22700ad08e611c83a9100e20e41868b75084a208c0598395007911765ba88a084730ea41868839106a201c11281e7093e208c10c8a4904722942212c0f3081a2e7c2a68b58875312e41d4440d844a13da1d4c30d07521174093840d15b200f441180c70636075c401440d861a19c441181b50e3612f21d4c80b061a1d84338803d024e03cc4118471018d0c9e25a84b085eb0bd42a6430d875212e440383a909721f3419383a9015603542768219045203f4101830d131a109453f43a9864e103440383a9064e10343e6888f045207dc0f2891088a309044ec43a9864e103444683a91115103622887c901aa049456c840c88a313643eb84d909ce20043ff8255007a0cb423084b30156156c111845089cf13641d487ea89b3049406a81c9081b103401e42558966095218fc31f0cdd0ea624180ab075217542a2885e88a315442fa89d4864f0c9c25c8451064e1cec25cc4f5001112561ca830c864f0c9c39d8451852a1f32193c823064e12540938671018e0a543e287d508a21f2a24ac7430e4a1ccc0928ad9018e114401e4327904612540938295018e1f443e287d5064e075c25c44958e7e1d0c24a873289ab122425ec373156512e6338803c861b0c3401e44b183ce18a2252c25b13c9127e1b98483159d12561b984830923088c567448d80ee0cd2245c0710de911ee26e884288ef0dc401e43a780ee24ba171c31d09020b8a1b1c3630ced017e1e583a68057017c01542f783821b9a0c5c2f70315071e19581c687f712541fd4471842208fa237c56f0a09) (ReplayFast.packedGroup 6 0x5d411885b100021a645648182807f00f418c836d02ea0e4c2cf8703007e000402283510fbd011601e831906da05d41c981e1007a0c641b683930b46166401f808b000201ec3f0822b1592129c3ee836304ea12bc12c826714da0c0c18984c1014e078c0ed80eb008a289a01fc03d063205d401f800106da04743f6403f823600f418c836d02ea00040828ac9072616ac29e85a30b32022c0f7803f0ff209642408413096a029c12884c7080a0c143f187cf057a0c8404e403f807a05d40828ac9011607bc0be803f06320db41c985a30b3200043e882590902104c25a80a704a204520bec175007e00f418c836d00022b241c985a30b321f4407387c6820b046c082411d83c20e4a082c36d000200f418c8175031202b608e87ee8117046c01e817f011600f40ba831906da0e4c2d084110a9e00040be80ad168a04143e8417f959205fa0c4cbf90ff905fe000817506da05fc0c1c7fb023a20020bfc03d06320db40ba83930b42153c000817d015a04143e7811d0fa905f6000872d007e1c920bac03d08fe05d2045c001011505d600086c8823711fc01e4115898e1014182408b81161cc43ff811383d208d2044c3bb0782116c04440e7896a044a04dc1390266026a068c01d049603e40614097812e039a034c9d9139a07644da40418f6625ca000c29502361fd40208001045a2144020884d008201a401f880280d30104371400182360c9456d85a30a8e0fc40be811b045203f40ba821909da0814020838b000201a456d85a30a8e167c5728b1510c2174443440018452086407e84ed04060e54127803d018203440c780ad0002101c08a417d82362b6c2cf8ae500821bac2e886e482eb05d408d8adb0b46151c19283f1008221420bac11b15b6168c2a3832507e205d4020885282eb091c08dc17d045a046c0ba817f067a1dc20bfc17d045212ec3ae411b82fa08a425d822d02fe060c08d8185007e1d7a0c2c33d1045060e0bf804102fa08b43a8803f0e6505fe114804102fa12ec11686b90d620cf435b417d8d661d6c104859f15ca17443b04179864616bc23e8bcc82eb01043a3414d83b6246a0a5c937124e131449e412f836e2922082c0710426041208dc73f007e1dd2020c041042e046a020c38d0081047e0d381ac821b006c21940db842e1b8205ec21703a9026e10b81d08133085c0d7409580360a7203ec2490315017e10b81ce809b086412640418082013402f80db15b6168c2a3869b007a2c54448405f809a1dcc11186b50e7a01c4114807712610136020804d00be1a6c03e405f89a6226456d85a50b820db40848619080a10d41e9867908321bba026c05f0ec20c8c259836d0099017e020805f0eee1aec08486190582082420284350ce5017e1b6805f08a6125c0848619080a102c21a8a7d013229cc23682cd0506171407c8a7115ee00f416d839080fb2b6c2d18547162a00f2034c06f082e00f202fc36d023a1ada026c45304460d2426f4041812a208c02080950eb6091c41e4041812a208c04a8217017a2b6c2d185a50a8e1704020824703da1b7c160805f01aa108416281d309f2040c0c2806880832b6c2d285c10b5614f410b81f10082134455d84050452091c5c2807d029a1b7c160809b08e611d40268023021a13e40c08a6c817b025405e8742821b134451384050d5502f61b683490bf1025610b80bd012a035410988a50ee222a435386a500c103564f2824301a9025605e811f012a2b6c2cf8ae5021a01c40f685d1115607a41fb411f842e084c4f281ed01a902f610b81f1077e02f406a8213112503560118a4904b6052c0ed8a22817b035404a8325045207c456d80410b3e2aec5728b85021a01f405e404188fa126c020410d8ba21c4a04ac36d0129035601f80d515b6168456b847b0df9035601f811f0d7502f61b680710582062204ac6b9023a1de2048c1f1077d022e3c280ad0e6101ee01e831917f1017e3e18841007e1c42020c2e1007900fe1b982090b42153c56b81b08037017c5648219042e006c0938339074a0abc02f807b0ce200f428a820b00821fac04582c3007d010610b805f0036049c03d8671007a145410584a700821fb40868850808301044fe403f807e1faa00dc255003500fe37c887d052e208200dc05f0a2a01ec105803d042e006c01f884f112e04bc3ae408b81e6213c44b823f10e500fe3eb872704c61fb200dc31d0116006c3a3803f0ebd022e26187d701161c9a00dc0f300362d0c428408b81aa0b6425380c101be0ca2020c03d0902010203dc05f00f62b243d1407b842e1e3402f81e7125605dc05e823d149d017e02f87a700be01ec12084f306ce173401e8ac30116082c3be87a5042e1e34244834a8117022c09287a700ee2094098890e8117017c10b812500f613cc1b385cd007a0cdc4b8820b0f4a1e34244849080f7017c35f825500be1e8c03d84cb042e129c01e83a100f60244093808a812301ec26587a480f7017c03d408b80ee0cd4004407b84321e9c01e820b0e321e9417182170f19013e027881680bf0e34105821705610126196855a8083022c427402382ea008c02083eb145e0124533818313c901064788959008202441d3404192b205d40a68a610082299c0be8a2f00de1c7403d8a5b055211a402f407b80f6008a020c95902ea0534530814914320f444788397145e)) (q (ReplayFast.packedGroup 6 0x222005c05f009e0de44958089049602b4191803f05ca015423e800b068202e42d18bcb0d01002e02f804f06f2092c01f805508fa0b94056836d000224ac044800b003a0064009865d0cae06a425981e7122e113432682af00b900fe0568001009e022402f824b0176029c176847d007e108430a403f8172013c02f824b0176029c17684a108fa0ccc056836d000224ac044803f0cba03dc0d140bb80be013c19980ad01120c8c49580bb068202e42d186a90d0a18b42cc84ce817702b400080890226185205cc0ad0b860222056c05f009e24ac03a808904961a8c056865101720b9425083150c420bb418b80a701b902e6027892b00ea002433a8035841a00d2056c05f0566013a04ec2650c5d013e04e83c10766111c2a9868b00be092c00d829b009d027604483230016007400c8013013a19040008b230cb1027631b85530002002c1e083b3088e02740a2806d0c9d02760278091801209040b84075850e017e02f83c107661104331855300e9022601f868e80eb00241e2803f0766017c25183c1003224e453d8669042e29940b3815f146d017e495809d00320f0410c84ed02be011611483c8807f00fc12583c100320ecc564815f0112011413980f9087e0b3420c838f02a2017a022c03f001600741d980bf00ea051402283b3001601d40a281f1007e007405f8ac9013a0f04220815101220494331872f0c3d024603a815102a62b24044824b071d01d61e0801902be0ecc221805f8016006403a8009009e090408c403f8aa6017c01f81f907820ecc00d8ac3088e013c0a881531022100201fc295007e24ac04e408b80f600d201fc1f90012017c2a9800b078a007400c8013011619043508611007e00045648071017219643568903031e19f40668225120208340cb80b481170024045821300be2794004805f0aa6002c1e080190766085c0a2815f088e0462045c00900be0f041d9808b0c7e110421d8116811700241078635052a2b24045405f8242049c13d80090aa6092c0058ac900be03e410c803d031602b406880910c1218f433a8071105502b61e083b30886186202fc1270aa6017c045c27b0496071401e818b0116024603d831901f618ba045c6510c7a2dd4350405f87660f04223800b028a0904027c3c10032057c024c13b001100960f584830b8d002600480251039010612580f507f500963c3802500f60e544118ac9011603bc3c34009804a012456c8009009e046c020404f95a207c40cc849b017500260048787004a0124332849b09ea0e344018ac9015901260128787068a0124279803d018e0c6c00487c90bde20940eb8091100501260128ac90f0e022c00440418f0e002427a838d015a200a012c787004a017c027804110460124056880901b2202a024c041009e009407380eb05b2012406286da81d7208c1a284a7036a27f2073c05f009e01043c380251046201c108822b044229441108807106a079c37440419256017c27a8009106a013c0878787107212cc020404f80be00943c380eb01ce013c0db8834809f03ac3c3802500be039c09e83270092013a09ec8070a2a1f12073c823015a201c40487c5052a039a075c05f09ea0024027c04f0f99017e0128787000201ec410805f0f8a06141bc84ed04322d3c075405f8f0e2d6c410405783ca0fe2012c025103a1e1c02f805701df00043e4405f8d3601ea02bc06d104501063e686d701de20ca012c7871042039c0f780570f0e208402482d9068a039c004848100be2cfc1ab8787042e04f403b89fd0082243c01283110bb1017e10b878700920b641a281ef048a087c0048481063a0dcc079807716aa27f40208557039a0094208805e827b1c5c36f4057896a012416c8345018e0024240837301b204f412b80a700ae1f2209ec26f052a04f206cc0cd01b1039e02482d9068a031c0048481037a2974073873c837b012400485d508222d1439b41b78a2a1f42027c78700022072024c03d039200f42e6803d009e1b1401e804f024e1abc02786bd06ea0122027c1c90f9219c40db80c500122dd43a1883d06ea0cb42ad8559018a00245ba80f30e5620a427a85610ae6013a0dbc0c5065a0dd438a81bd0f1501261108048818b08ac38e832d06ea0e1c0878b41018906c62f681b1143a05a450141b182c205bc51b41af835e05bc0b6890c835f23ec0b989a2835b26e44b380d711cd04b60b681671405009e096849d004d05c64d289f902e2243a0d4c6490c96007a0d1c86910ca0f6c42340f786da03dc25a877305e61d520d0c1df0f0506763d3877d0b261c620bfc17f05761bd208fc19d023e06a40c98976812f029c0818096833f0ddc2568439058d062e321807b0d4501260f480cd17ae14642ac80490079062610f824483071efc3da81df0f7505fe0d1819f111105f620a885c82eb0d3c26b411d91b6235416e88be823708ec25d411589de2a6c10240eb864603ac5bc410585821e82075c5870bb9035649c84f9127902ce25984dd0902179c13340ad84220bc204ec1a1050101b6036807b042e03cc1b6838d006603541098791107608bc36d406d871a0004094809d00da02b204ec0f3013902b61b681cb0d7608bc3b940418082279204ec2210f59022e5ba882480f7046c01f892b02ea00041b680ad0fd1011624b810903e2054c05e403f823600f41b6803f0166) (ReplayFast.packedGroup 6 0x13c40bf401f86160c1c16b801e803301dc00c8009003601cc02a8243007d015602a8330805f1114047823b005d01ce00480510036147a028c44506ee1c3c57f402f812a038200cc4c30012006c017844507060064092823b011e01cc0d98af515462804214808d00ee01e403b808100e21bc43648051010a2542040c0450d7e02044b04073805e01dc00d80a70e1e01ca053c51f001101ce017844503c601dc1bb801b070a04bc0a5850706ba094c03940a5888a109c052401983c600bc03b84450036091455e819f012a0c0400c82ad0526029659a837a80330fac00c4095888a2edc1f28095035500be004801b005d026e1d1851b08920c240a34097825e025c0b981670c71015602a892502da283a04bc92100ff05a449c407980a22482039c12d001101b6276894f002d010602080f880c3082c08f405786de02ca029c09b00210116091800080730244284401f8096007a01ac01b027e066c06080a5090d00ce037844905dd00be03b804c804f0aac1548301181500964ee890902da2682009c1510045000601680010f7e009401e8013052a30043c140138002009401e87bf005a004c3de8ae300721e0a009c02d00021c7c0658025007a0da43df80270f26086400987bb03d20684111802f0b3e03c2017c4b70ad22b940ee842b030e136c1884027805a0004012803d0f7e0644060871f015e07941b484b703e61eec0fb8988804b00043df802d001200bc01380330f060e2c14a871f006a1eec01287bd045203f42768219082e01bc1024035872a00b40008033006a1e0a019c02d00021efc1c681830d860e543de836b020a16ea017c0010f7e00b41c6802f0f06060c01985930e3d00be0178039800200b401ac7bd0f7e0a54123871e805f12841bc838b042e0b4402282530a150006016800900f60004017820d0426213401a86530caa1ff43fd839505ca1fe4030872c806b0024017820d109a084c016807b006a0b94454803300a500d60168009005e084c03d80350b26077c3b883950edd00d60168009005e0834426821306da01ec1be8773115215b41bc83950942142c2cf85a3114e16642a381e90ab60b1419780a7020621d401c81c7016e22ca017c02d00f600d4017805718221dca02bc2250b262dd40ef80730ee22d943b7402f806a00bc426802d00f60e34172806d015222a4029c1df114900d601680010fd100be01680010fd200b4017889501e60db40048b9f16ea1534029870a805f00b4079802f06da01ec0048b0d006a2e7c0ef854d00a61be201ac02d00f62c3402b8773114e05e4174402f805a029c00087e9005a02b4004402d8f4200244448035109a01e405a8071005a07bc2658127052a22a43fd80f3081a2e7c1a185370a9a042c083807f012d00b600480b500e2213401688a9005e1fec15180770476089a017c125054500b65e9821d005e086c01e847d059e0dc405c86250c461dcc396876f096e0e04079840d019a1ca439c84e509c616642c882fd05be131c1f983cf005902e610a859503d21fe205ac84d0c161c2c306870d0996027401786b50e1201f436640799112225403c8b750fd101e60928009042601e2056c0cd041a02d41128894815300cc01e80a900f60c641b480fb0f7d02a63da845d11450116276804480fb03cc064832b09660e040f48225081a2e7c3948bf308f20d1c27284e30ba602a417e84c9099a0f3403e400b80160eda02cc00b00b1027600584988127002c54d40918016160a045c00b167102260058290803f002c00f402589661374107802480f3006c4f2407586de14d2034cc030361017e005811480bb0024109808a806b064401a405582de05cc489401984660064004405180a2058406740519432059c48c404d809a286448c817314390136026816514c901360b7804c809f00fc004404d82da24e201fc1af073d00860288241009e00fc004823d02a6008403c804d03ca13445028a091205013601f8021042e01e410c8051047a054c2688151009a09042f4801b00120c7c502861b141205fc1668908804309040048021009901460058241007e073429c8005042e00440038059009a013c0048219063e0794152404f842e086442685eb009b05dc1f0403f80ee05dc048401d803a21ec01f82b7111100fe37b801d803a0ad415c86f4803b1bc41608878802f006c5774011802208f41208135027201a2008c5bd002204dc0998139046e005c00e81a70326282a00bc133027228645208195046e2922008c011045216f2008c601002e0044324808700fe16f401f884d00120f0c09b8133076a19ec220843b0cb500fe10f884d078604d41de8139125619fc22d845304fd009e3c980010fb61b94004803f10c60dac3c980930a9e0a24013403f925621942c980278e9a009c431892b052a21943ed81df10c20e546008856804f1d3414a87db004e21945ba8792804f0a543ed8ac907b2218200ec009142629240b08a2a8027186408483dd042e07c424b8abb06b2110c17d8013067e08ec0ac80ec8027002c24b81f1002602f430c810907ba110c214804d031a085c1ac82fb01360fec004858b003308ec01340138016125c30c810907ba110c214804d042e0d640f880510026026c1fd807b157605540df89570339004e114894a8017017c027837900160274005804f00ea18f4495864303be))) (q (q (ReplayFast.packedGroup 6 0x1600481530292053c00b802f004600a40b98a25000a07645458a42805324cc49c893711be246c1ea82790052010c13040238012008c0b9891b121e076c11d8930804723cc00280d7039a264a00fc0210045006e01088f080330084532400b80ee002a008c91b02e62892005c0210099001e0038a3702e62482003c16700fd00164798a6f14ea289400f802a8007264c4ca84651321000600d8037000201dc00b804e800300dc0008ac3066e173400580df02a605d2000c001002e00e414f4001806e173401e8001004a006c025800300ba21ac00280df04890016426822901621f7a001c84d00121e5c3cc843b00ae01d40f1818880030024001820f041a000400284cb00321f02002c0370b9a037c0008003006e173400580c1006a301c03040018012000c10680370b9a002c0128011071a21640a28bed000a001c01880df007a000402c802d007602bc0d6816711e900ee39081c30e45000e01b85cd0016004400d8077007621640a281510006001400380df007a016412283d70d66055c0438047150900ee00b801b006e002403b803e807300dc2e6800b0022129c25483b9007100de004803701d2006c03b803a802b0054037842d01fe0d9201bc127004a006c1c680c1009217a4000802d02a6014c020803700a2005c02d852a80a7002c024815301be00dc253833702e90006000803700160514002811102bd0006012838d005a002c0a280050bd2006c0a9844901c60004020805a806f0ddc06f800b0022006c00b8505007200dc19b817c80a30094005800901be2fb42f4803d00362a740a981f50956010404b80510095012603b8009003600ee00b804c8073006c1bb803880170124074800b0076049c060403b809203a400580df00760f1c050815101820ce4076400b804a0e34016800b003601241f683e907c600242f480e9075a00f403b80df00a5016e0048077007a141402d848500a1016e0048077007a17ac0258481010a24e2029c50500a6213c0a5812f010a084c3c640538a0a01442428097155214aa028ca09037220ac10787c0801701241f683b1075e00440054049802e0122025c86700ba1e52024c3af0012006c034800900360132020c15313ed00ae1e7802a80031c742958000805709e41fa802b081d00de0d284a908861382017ca4f02e6249a015c5b50aee027a012c5a7002e00bc0048ac9003613bc115892b004a0afc04d8b4705ee0132012c01b045616f40158024805f12bc25f830900360e2401784ef04561c74086803700920f7c2318065017900de277801b013611241ba8b47002a16cc05e818e805f014c25784bf003613bc115871d021a00ac217815f0136022c002801506ea2d1c05f80db031d00ae00d822b0e3a13bc25784bf061e0c4c181851508c60f7c1c38b41029205440a0804b00bd0096004801b0361007e53d84c514e90076015802f003e009404c82d1003a097c08e402f9186007c1f48bb7003e0d7c1ae83070612054c0a4840305a608ec1024025803e0eac0df81cd06b60d7c1ae8353040e141c2a5401f85a20b5c00f802f003e0b4400e825f004a070408e4025808200dc168801d04be009400483ef17da0a141d7816918062322012c2d1003a097c0208353004a0d7400f85090255009601280088083007c16a82d7042e063a01bc01f05a2007412f82d505ae00dc17c81c1031d00de16882d7005f00ec0df80c2803f23640a4801f0012053c010802f006e076445a8173119900de4658173116100be4638173115d007e099835f06ba00dc0a88021040e05240338063003d0076175801c804b00ac14282f9004a05cc45c402b85a200f2012c28505f205cc45682dd116d007618382ff02a605441464017804a00740158241048608ec017805b024e11143bf838300820fa40a88bb7088602440a982f5002e01440e081fe80a30a6c0a281a5000600142eb833b00a10106004882f00322824020809d007a1e3406080af00da058c0b3897a80db25fc0b6897480b7009411d802b001201dc00e824100b6059c28f8a3107d22edc0a48a3903022882017c025048200ac00e8077001201b4017805b0426002403886e300f61a6c042402f80da00ac00480710c0a1b8c0178a09013a1112017c009004a00ac093882f00e20494364860300da00bc03e813080db00ac0128077003a0904004820d00b6049c41780ab032208ec12181e5130a07fc036823914fd016e004802302a2147a028c1250d8e021c225402b804a08ec0158bb7003a01dc490893b02f624c2015c00907d200740128077048201e200ec445004a0864387837b125600ac028812500ee0fac1c1801c8057009412184290012016c22383e507ba0fa4012807700562824120808280b7009421480770012086402d8a0901ca110c1ee83e50486020a02dc4290102110a028c05100b5021605187a480b70094120805a80f7002403d848a80b70094094842900121114495844307ca0f740728383004a01dc12183eb014a016c0418a09003b2aa4164801d1269020e097814b02da284c50f84c514350206121802a80b707e40154025888a016c04080210012029402d892b01ca01dc1f5837f004902061f58021014a0e142568abd0732067c17f830107520ab2012c01d0592009202dc00900ee016c487407381260d9202ac08305ce1b3a00ec2af003a) (ReplayFast.packedGroup 4 0x4115800900060a9c003400382a60004115823b0b9a09a43c08151113e001401d803d0dd900060008077004200240f68013029200fc01180350a960044017400180ee00040f68031024a0024006808d002e000c003806b0065000e00081ed0062049c092800d001e05040a1808d02a60544147825d053602fc00b839b1682106c00b815102a600040f68025071a00b400480050006006400d834d0051003600b800103da05440a9801d006204940938141028600941c6802d070a04cc0048027073a0e6c003806f002a00e40fe8aa9089210bc1fe800d0202034c1004039883600e4156826b04da022403940398012010421d801914f2084c0224027804a002400382a7004e2b443c08025071a00b422f80050071010602a827712c100fe01081410286054400f80170836056c00240238042070401f8017053d004601181db002100be0178028807f054400b8009000e07ec0a4803f004206ec00f8023005e02140a6403f807e010401081bb038200240a4854b02a2007c011802f01aa05cc0ed8a24807f00fc0044041801207ec01fc017000d00860a8801f0bd20012009c021002500f6010815c807700840ab40398042119a01bc02114cd00d601081fe80630084122402b80422982014c0211491001e010800702d5008e53581731261)) (q (ReplayFast.packedGroup 1 0x40018151003e00fc11d8009121e05cc0b389f90a962712001c001047617343c0822b071a00b40a88153002e000c00280190056119401b4003802e) (ReplayFast.packedGroup 0 0x170002002c004400180ee)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16948 : (runProg 6 (evenMask 217) (s16948,get4 s16948 0) p16948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4017 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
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
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h27 h38 h64 h78 h84 h87 h88 h93 h96 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u96 (R u88 (R u84 Z1238 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1244 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1245 84) 88) 96)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s16948 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5312,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1514 93),Z7419,(R u93 Z1514 93),(R u93 Z1514 93)⟩,(R u113 Z2614 113),(R Z3998 u72 72)⟩,⟨⟨Z309,(R (R (R Z5824 u38 38) u102 102) u120 120),Z309,Z309⟩,Z1862,Z2958,Z4468⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6921 u16 16),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u107 Z2228 107),Z3202,(R Z4887 u72 72)⟩,⟨⟨(R u23 Z1166 23),Z7238,(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R u45 (R u43 Z2394 43) 45),Z3651,(R Z5068 u78 78)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5485 u38 38) u86 86) u102 102),Z35,Z35⟩,⟨(R u27 (R u23 Z1589 23) 27),(R (R Z7500 u64 64) u128 128),(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,(R u49 Z2693 49),Z4104⟩,⟨⟨(R u65 Z434 65),(R Z5864 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,Z2032,Z2991,Z4704⟩,⟨⟨(R u96 Z809 96),(R (R Z6970 u64 64) u128 128),(R u96 Z809 96),(R u96 Z809 96)⟩,(R u43 Z2247 43),Z3317,(R Z4918 u78 78)⟩,⟨⟨Z1315,(R Z7301 u16 16),Z1315,Z1315⟩,(R Z2484 u128 128),Z3759,(R (R (R (R Z5168 u38 38) u78 78) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5507 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 (R u88 Z1665 88) 96),(R (R Z7704 u64 64) u128 128),(R u96 (R u88 Z1665 88) 96),(R u96 (R u88 Z1665 88) 96)⟩,(R (R Z2782 u86 86) u120 120),(R Z4184 u78 78)⟩,⟨⟨(R Z508 u78 78),(R (R (R Z6289 u16 16) u64 64) u128 128),(R Z508 u78 78),(R Z508 u78 78)⟩,Z2069,(R u107 Z3042 107),(R (R Z4762 u72 72) u78 78)⟩,⟨⟨(R u84 Z923 84),(R Z7053 u16 16),(R u84 Z923 84),(R u84 Z923 84)⟩,(R u45 Z2299 45),Z3417,(R Z4964 u86 86)⟩,⟨⟨Z1342,(R Z7328 u16 16),Z1342,Z1342⟩,(R u113 Z2516 113),Z3829,(R Z5190 u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5647 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1782 u102 102),(R (R Z7790 u64 64) u128 128),(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R (R Z2838 u87 87) u120 120),(R Z4334 u86 86)⟩,⟨⟨(R Z590 u16 16),(R Z6732 u16 16),(R Z590 u16 16),(R Z590 u16 16)⟩,Z2177,(R u45 Z3113 45),(R Z4829 u72 72)⟩,⟨⟨Z1100,(R (R Z7171 u64 64) u128 128),Z1100,Z1100⟩,(R u109 Z2325 109),Z3491,(R (R Z5035 u38 38) u102 102)⟩,⟨⟨(R u27 Z1385 27),(R Z7366 u16 16),(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u113 Z2551 113),Z3866,Z5246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5440 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1518 93),Z7442,(R u93 Z1518 93),(R u93 Z1518 93)⟩,Z2639,(R Z4032 u72 72)⟩,⟨⟨(R Z348 u72 72),(R (R (R Z5828 u38 38) u102 102) u120 120),(R Z348 u72 72),(R Z348 u72 72)⟩,Z1885,Z2965,(R (R Z4628 u38 38) u102 102)⟩,⟨⟨(R Z694 u16 16),(R Z6926 u16 16),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u107 Z2233 107),(R Z3208 u128 128),(R (R Z4898 u72 72) u120 120)⟩,⟨⟨(R u27 Z1270 27),(R (R Z7256 u64 64) u128 128),(R u27 Z1270 27),(R u27 Z1270 27)⟩,(R u109 (R u107 Z2420 107) 109),Z3684,(R (R Z5099 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5493 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 (R u93 Z1601 93) 96),Z7593,(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,(R u113 Z2714 113),Z4110⟩,⟨⟨Z460,(R Z5871 u120 120),Z460,Z460⟩,Z2046,Z2996,(R Z4720 u120 120)⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z7002,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,(R u43 Z2251 43),Z3335,Z4931⟩,⟨⟨Z1319,(R Z7309 u16 16),Z1319,Z1319⟩,(R u49 Z2496 49),Z3763,(R Z5177 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5626 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z7740 u64 64) u128 128),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R (R (R Z2786 u86 86) u102 102) u120 120),Z4202⟩,⟨⟨(R u43 Z519 43),(R (R Z6446 u64 64) u128 128),(R u43 Z519 43),(R u43 Z519 43)⟩,(R (R (R Z2099 u72 72) u102 102) u120 120),(R Z3075 u64 64),(R (R (R Z4776 u38 38) u72 72) u102 102)⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,(R u45 Z2308 45),Z3437,Z4985⟩,⟨⟨Z1350,(R Z7348 u16 16),Z1350,Z1350⟩,Z2522,Z3840,(R (R (R Z5214 u38 38) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5651,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u107 Z1815 107),(R (R Z7796 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2846,(R Z4349 u86 86)⟩,⟨⟨Z614,(R Z6770 u16 16),Z614,Z614⟩,Z2204,(R u109 Z3137 109),(R Z4836 u72 72)⟩,⟨⟨Z1104,(R Z7179 u16 16),Z1104,Z1104⟩,(R u45 Z2330 45),Z3572,Z5045⟩,⟨⟨(R u27 Z1423 27),(R Z7378 u16 16),(R u27 Z1423 27),(R u27 Z1423 27)⟩,(R u113 Z2555 113),Z3875,(R (R (R Z5288 u38 38) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5476 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1538,Z7451,Z1538,Z1538⟩,(R Z2653 u20 20),(R Z4044 u72 72)⟩,⟨⟨Z354,(R (R (R Z5832 u38 38) u102 102) u120 120),Z354,Z354⟩,Z1889,Z2978,(R (R Z4644 u38 38) u102 102)⟩,⟨⟨(R Z746 u16 16),Z6933,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u107 Z2239 107),(R Z3232 u64 64),(R Z4902 u72 72)⟩,⟨⟨Z1307,(R (R Z7286 u64 64) u128 128),Z1307,Z1307⟩,(R Z2457 u16 16),Z3710,(R Z5122 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5498 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1652 96),(R (R Z7611 u64 64) u128 128),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2725 113),(R (R Z4130 u78 78) u86 86)⟩,⟨⟨Z477,Z6058,Z477,Z477⟩,Z2054,(R u43 Z3002 43),(R Z4738 u72 72)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7015 u64 64) u128 128),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u107 Z2271 107),Z3357,Z4935⟩,⟨⟨Z1323,(R Z7316 u16 16),Z1323,Z1323⟩,(R u113 Z2508 113),Z3773,(R Z5181 u78 78)⟩⟩,⟨⟨⟨Z152,(R (R Z5630 u38 38) u102 102),Z152,Z152⟩,⟨Z1731,(R (R Z7775 u64 64) u128 128),Z1731,Z1731⟩,Z2795,Z4236⟩,⟨⟨(R u107 Z551 107),Z6594,(R u107 Z551 107),(R u107 Z551 107)⟩,(R u109 (R u107 Z2129 107) 109),(R Z3100 u128 128),(R (R Z4804 u72 72) u86 86)⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R (R Z7106 u64 64) u128 128),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,(R u45 Z2312 45),Z3454,Z4989⟩,⟨⟨Z1355,(R Z7355 u16 16),Z1355,Z1355⟩,(R u49 Z2526 49),Z3854,(R Z5219 u86 86)⟩⟩,⟨⟨⟨Z261,(R (R (R Z5792 u38 38) u102 102) u120 120),Z261,Z261⟩,⟨Z1840,(R (R Z7831 u64 64) u128 128),Z1840,Z1840⟩,(R (R Z2864 u24 24) u64 64),Z4446⟩,⟨⟨Z618,(R (R Z6855 u64 64) u128 128),Z618,Z618⟩,(R u43 Z2213 43),(R u109 (R u93 Z3150 93) 109),(R (R (R Z4876 u38 38) u72 72) u102 102)⟩,⟨⟨Z1114,(R Z7186 u16 16),Z1114,Z1114⟩,(R u45 Z2336 45),Z3613,(R Z5052 u120 120)⟩,⟨⟨(R u96 Z1452 96),(R Z7388 u16 16),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u49 Z2576 49),Z3881,Z5296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5481 u38 38) u86 86) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 (R u93 Z1549 93) 96),(R (R Z7460 u64 64) u128 128),(R u96 (R u93 Z1549 93) 96),(R u96 (R u93 Z1549 93) 96)⟩,(R u84 Z2674 84),(R Z4063 u86 86)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5836 u38 38) u102 102),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,Z2020,Z2987,Z4684⟩,⟨⟨Z767,(R (R Z6945 u64 64) u128 128),Z767,Z767⟩,(R u43 Z2243 43),(R Z3258 u128 128),(R (R (R Z4913 u38 38) u78 78) u102 102)⟩,⟨⟨Z1311,(R Z7293 u16 16),Z1311,Z1311⟩,Z2472,Z3719,(R Z5126 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5502 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1657 96),(R (R Z7631 u64 64) u128 128),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2745,(R Z4166 u78 78)⟩,⟨⟨Z501,Z6094,Z501,Z501⟩,Z2059,(R u107 Z3028 107),(R Z4749 u72 72)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7033 u64 64) u128 128),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u107 Z2275 107),Z3393,(R Z4960 u86 86)⟩,⟨⟨Z1327,(R Z7322 u16 16),Z1327,Z1327⟩,(R u113 Z2512 113),Z3800,(R Z5185 u78 78)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z5640,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1771,Z7784,Z1771,Z1771⟩,(R Z2834 u120 120),Z4246⟩,⟨⟨(R Z586 u16 16),(R (R Z6698 u64 64) u128 128),(R Z586 u16 16),(R Z586 u16 16)⟩,Z2155,(R Z3104 u128 128),(R (R (R Z4809 u72 72) u86 86) u120 120)⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R (R Z7144 u64 64) u128 128),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,(R u109 Z2317 109),Z3463,(R (R Z5031 u38 38) u102 102)⟩,⟨⟨(R u27 Z1362 27),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u49 Z2530 49),Z3861,Z5241⟩⟩,⟨⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R (R Z5818 u38 38) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1853,(R (R Z7850 u64 64) u128 128),Z1853,Z1853⟩,Z2916,Z4461⟩,⟨⟨(R u45 Z631 45),(R (R Z6916 u64 64) u128 128),(R u45 Z631 45),(R u45 Z631 45)⟩,(R u43 Z2223 43),Z3176,(R (R (R Z4880 u38 38) u72 72) u102 102)⟩,⟨⟨(R u23 Z1161 23),Z7192,(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u109 Z2361 109),Z3637,Z5056⟩,⟨⟨(R u96 Z1458 96),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u113 Z2602 113),Z3885,(R Z5307 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5435 u38 38) u86 86) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1515 93),(R (R Z7422 u64 64) u128 128),(R u93 Z1515 93),(R u93 Z1515 93)⟩,Z2626,(R (R (R Z4017 u38 38) u72 72) u102 102)⟩,⟨⟨(R u23 Z310 23),(R (R Z5825 u38 38) u102 102),(R u23 Z310 23),(R u23 Z310 23)⟩,Z1875,Z2959,(R (R Z4592 u38 38) u102 102)⟩,⟨⟨Z688,(R Z6922 u16 16),Z688,Z688⟩,(R u107 Z2229 107),(R Z3205 u128 128),(R Z4891 u72 72)⟩,⟨⟨(R u23 Z1167 23),Z7239,(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u45 (R u43 Z2395 43) 45),Z3654,(R (R Z5069 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5486 u38 38) u86 86) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 (R u23 Z1590 23) 27),(R (R Z7538 u64 64) u128 128),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,(R u113 Z2708 113),(R Z4105 u120 120)⟩,⟨⟨(R u65 Z437 65),(R Z5865 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,Z2038,Z2993,Z4708⟩,⟨⟨Z810,Z6992,Z810,Z810⟩,(R u43 Z2248 43),Z3324,(R Z4920 u78 78)⟩,⟨⟨Z1316,(R Z7303 u16 16),Z1316,Z1316⟩,(R Z2485 u128 128),Z3760,(R (R (R Z5169 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5619,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 (R u88 Z1668 88) 96),(R (R Z7729 u64 64) u128 128),(R u96 (R u88 Z1668 88) 96),(R u96 (R u88 Z1668 88) 96)⟩,(R (R (R Z2783 u86 86) u102 102) u120 120),(R Z4188 u78 78)⟩,⟨⟨(R Z510 u78 78),(R (R (R Z6290 u16 16) u64 64) u128 128),(R Z510 u78 78),(R Z510 u78 78)⟩,Z2080,Z3052,(R (R (R Z4764 u72 72) u78 78) u120 120)⟩,⟨⟨(R u84 Z924 84),(R Z7054 u16 16),(R u84 Z924 84),(R u84 Z924 84)⟩,(R u45 Z2300 45),Z3432,(R Z4965 u86 86)⟩,⟨⟨Z1343,(R Z7330 u16 16),Z1343,Z1343⟩,(R u113 Z2517 113),Z3830,(R Z5191 u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5648 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1784,Z7791,Z1784,Z1784⟩,(R Z2839 u87 87),(R (R (R Z4340 u38 38) u86 86) u102 102)⟩,⟨⟨(R Z591 u16 16),(R Z6764 u16 16),(R Z591 u16 16),(R Z591 u16 16)⟩,Z2178,(R u45 Z3117 45),(R (R (R Z4830 u38 38) u72 72) u102 102)⟩,⟨⟨Z1101,(R (R Z7172 u64 64) u128 128),Z1101,Z1101⟩,(R u109 Z2327 109),Z3495,Z5042⟩,⟨⟨Z1413,(R Z7368 u16 16),Z1413,Z1413⟩,(R u113 Z2552 113),Z3868,(R Z5281 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5442 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1519,(R (R Z7443 u64 64) u128 128),Z1519,Z1519⟩,Z2645,(R (R Z4033 u72 72) u120 120)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z5829 u38 38) u102 102),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,Z1886,Z2968,(R (R Z4632 u38 38) u102 102)⟩,⟨⟨(R Z695 u16 16),(R Z6927 u16 16),(R Z695 u16 16),(R Z695 u16 16)⟩,(R u107 Z2234 107),Z3209,(R (R Z4899 u72 72) u120 120)⟩,⟨⟨(R Z1279 u29 29),Z7263,(R Z1279 u29 29),(R Z1279 u29 29)⟩,(R u109 (R u107 Z2421 107) 109),Z3688,(R (R Z5101 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5494 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 (R u93 Z1602 93) 96),(R (R Z7596 u64 64) u128 128),(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,(R u113 Z2718 113),Z4112⟩,⟨⟨Z471,Z5872,Z471,Z471⟩,Z2047,Z2997,Z4724⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7005,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u43 Z2252 43),Z3337,Z4932⟩,⟨⟨Z1320,(R Z7310 u16 16),Z1320,Z1320⟩,(R u49 Z2505 49),Z3764,(R Z5178 u78 78)⟩⟩,⟨⟨⟨Z139,(R (R Z5627 u38 38) u102 102),Z139,Z139⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7747 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2787,Z4204⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z6498,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,(R (R Z2100 u72 72) u120 120),Z3076,(R Z4779 u72 72)⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z7078,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,(R u45 Z2309 45),Z3439,Z4986⟩,⟨⟨Z1351,(R Z7349 u16 16),Z1351,Z1351⟩,(R u49 Z2523 49),Z3842,(R Z5216 u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5652,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u107 Z1827 107),(R (R Z7814 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2852,(R Z4351 u86 86)⟩,⟨⟨Z615,(R Z6774 u16 16),Z615,Z615⟩,Z2205,(R u109 Z3139 109),(R Z4837 u72 72)⟩,⟨⟨Z1105,(R Z7181 u16 16),Z1105,Z1105⟩,(R u45 Z2332 45),Z3575,Z5046⟩,⟨⟨Z1429,(R Z7379 u16 16),Z1429,Z1429⟩,(R u113 Z2556 113),Z3876,(R (R Z5289 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5478 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1539,(R (R Z7452 u64 64) u128 128),Z1539,Z1539⟩,(R Z2654 u20 20),(R Z4048 u72 72)⟩,⟨⟨Z357,(R (R (R Z5833 u38 38) u102 102) u120 120),Z357,Z357⟩,(R u109 Z1930 109),Z2983,(R (R Z4648 u38 38) u102 102)⟩,⟨⟨(R Z747 u16 16),Z6936,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u107 Z2240 107),(R Z3234 u64 64),(R Z4903 u72 72)⟩,⟨⟨Z1308,(R (R Z7289 u64 64) u128 128),Z1308,Z1308⟩,(R (R Z2458 u16 16) u64 64),Z3713,(R (R Z5123 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5499 u86 86) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 (R u88 Z1653 88) 96),Z7623,(R u96 (R u88 Z1653 88) 96),(R u96 (R u88 Z1653 88) 96)⟩,(R u113 Z2726 113),(R (R Z4132 u78 78) u86 86)⟩,⟨⟨Z478,Z6061,Z478,Z478⟩,Z2056,(R u43 Z3005 43),(R (R (R Z4743 u38 38) u72 72) u102 102)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7021 u64 64) u128 128),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u107 Z2272 107),Z3359,(R Z4953 u86 86)⟩,⟨⟨Z1324,(R Z7318 u16 16),Z1324,Z1324⟩,(R u113 Z2509 113),Z3793,(R Z5182 u78 78)⟩⟩,⟨⟨⟨Z159,(R (R Z5631 u38 38) u102 102),Z159,Z159⟩,⟨(R Z1754 u38 38),(R (R Z7781 u64 64) u128 128),(R Z1754 u38 38),(R Z1754 u38 38)⟩,(R u23 Z2796 23),(R Z4237 u120 120)⟩,⟨⟨(R Z559 u91 91),Z6638,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u109 (R u107 Z2139 107) 109),(R Z3101 u128 128),(R (R (R (R Z4805 u38 38) u72 72) u86 86) u102 102)⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z7125,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,(R u109 Z2314 109),Z3458,Z4990⟩,⟨⟨Z1356,(R Z7357 u16 16),Z1356,Z1356⟩,(R u49 Z2527 49),Z3858,(R Z5220 u86 86)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z5793 u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1841,(R (R Z7841 u64 64) u128 128),Z1841,Z1841⟩,(R (R Z2865 u24 24) u64 64),Z4448⟩,⟨⟨(R u45 Z622 45),(R (R Z6880 u64 64) u128 128),(R u45 Z622 45),(R u45 Z622 45)⟩,(R u43 Z2214 43),(R u109 (R u93 Z3151 93) 109),(R (R (R Z4877 u38 38) u72 72) u102 102)⟩,⟨⟨Z1115,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1115,Z1115⟩,(R u45 Z2339 45),Z3620,(R Z5053 u120 120)⟩,⟨⟨Z1455,(R Z7390 u16 16),Z1455,Z1455⟩,(R u49 Z2578 49),Z3882,Z5298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5482 u38 38) u86 86) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1552 93),(R (R Z7482 u64 64) u128 128),(R u93 Z1552 93),(R u93 Z1552 93)⟩,(R Z2675 u120 120),Z4070⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z5852,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,Z2021,Z2988,Z4688⟩,⟨⟨Z773,(R (R Z6958 u64 64) u128 128),Z773,Z773⟩,(R u43 Z2244 43),(R Z3260 u128 128),(R Z4915 u78 78)⟩,⟨⟨Z1312,(R Z7294 u16 16),Z1312,Z1312⟩,Z2476,Z3733,(R Z5159 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5503 u86 86) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 (R u88 Z1659 88) 96),Z7688,(R u96 (R u88 Z1659 88) 96),(R u96 (R u88 Z1659 88) 96)⟩,Z2749,(R Z4168 u78 78)⟩,⟨⟨Z505,Z6198,Z505,Z505⟩,Z2066,(R u107 Z3031 107),(R Z4750 u72 72)⟩,⟨⟨Z883,(R (R Z7035 u64 64) u128 128),Z883,Z883⟩,(R u107 Z2276 107),Z3394,(R Z4961 u86 86)⟩,⟨⟨Z1335,(R Z7323 u16 16),Z1335,Z1335⟩,(R u113 Z2513 113),Z3813,(R (R Z5187 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5642,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1772,(R (R Z7786 u64 64) u128 128),Z1772,Z1772⟩,(R (R Z2835 u87 87) u120 120),Z4248⟩,⟨⟨(R Z587 u16 16),(R (R Z6710 u64 64) u128 128),(R Z587 u16 16),(R Z587 u16 16)⟩,Z2169,Z3105,(R (R Z4810 u72 72) u86 86)⟩,⟨⟨(R u84 Z1039 84),Z7149,(R u84 Z1039 84),(R u84 Z1039 84)⟩,(R u109 Z2320 109),Z3464,(R (R (R Z5032 u38 38) u102 102) u120 120)⟩,⟨⟨(R u27 Z1365 27),(R Z7363 u16 16),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u49 Z2531 49),Z3862,(R Z5243 u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),(R (R (R Z5819 u38 38) u102 102) u120 120),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1856,(R (R Z7851 u64 64) u128 128),Z1856,Z1856⟩,(R u113 Z2928 113),Z4462⟩,⟨⟨(R u45 Z633 45),(R Z6917 u16 16),(R u45 Z633 45),(R u45 Z633 45)⟩,(R u43 Z2224 43),(R Z3179 u64 64),(R (R (R Z4881 u38 38) u72 72) u102 102)⟩,⟨⟨(R u23 Z1163 23),Z7193,(R u23 Z1163 23),(R u23 Z1163 23)⟩,(R (R Z2381 u78 78) u102 102),Z3639,(R (R Z5058 u78 78) u86 86)⟩,⟨⟨(R u93 Z1503 93),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u113 Z2603 113),Z3886,(R Z5308 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5437 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1516 93),Z7434,(R u93 Z1516 93),(R u93 Z1516 93)⟩,Z2628,(R (R (R Z4018 u38 38) u72 72) u102 102)⟩,⟨⟨(R u23 Z320 23),(R (R Z5826 u38 38) u102 102),(R u23 Z320 23),(R u23 Z320 23)⟩,Z1879,Z2962,Z4620⟩,⟨⟨(R Z692 u16 16),(R Z6923 u16 16),(R Z692 u16 16),(R Z692 u16 16)⟩,(R u107 Z2230 107),(R Z3206 u128 128),(R (R Z4894 u72 72) u120 120)⟩,⟨⟨(R u23 Z1168 23),Z7248,(R u23 Z1168 23),(R u23 Z1168 23)⟩,(R u109 (R u107 Z2409 107) 109),Z3656,(R Z5071 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5487 u38 38) u86 86) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 Z1591 27),(R (R Z7563 u64 64) u128 128),(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u113 Z2712 113),(R Z4107 u120 120)⟩,⟨⟨(R u65 Z440 65),(R Z5869 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,Z2043,Z2994,(R Z4713 u120 120)⟩,⟨⟨(R u96 Z813 96),Z6997,(R u96 Z813 96),(R u96 Z813 96)⟩,(R u43 Z2249 43),Z3327,(R Z4922 u86 86)⟩,⟨⟨Z1317,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1317,Z1317⟩,(R Z2486 u128 128),Z3761,(R (R (R Z5170 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5622,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u96 Z1674 96) u128 128),Z7737,(R (R u96 Z1674 96) u128 128),(R (R u96 Z1674 96) u128 128)⟩,(R (R (R Z2784 u86 86) u102 102) u120 120),(R Z4194 u86 86)⟩,⟨⟨(R Z511 u78 78),(R (R (R Z6291 u16 16) u64 64) u128 128),(R Z511 u78 78),(R Z511 u78 78)⟩,(R (R Z2097 u72 72) u102 102),Z3067,(R (R Z4769 u72 72) u86 86)⟩,⟨⟨(R Z934 u86 86),(R Z7059 u16 16),(R Z934 u86 86),(R Z934 u86 86)⟩,(R u45 Z2301 45),Z3433,Z4982⟩,⟨⟨Z1344,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1344,Z1344⟩,(R u113 Z2518 113),Z3831,(R Z5209 u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5649 u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u43 Z1792 43),(R (R Z7793 u64 64) u128 128),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2841,(R Z4346 u86 86)⟩,⟨⟨Z602,(R Z6765 u16 16),Z602,Z602⟩,Z2202,(R u45 Z3119 45),(R (R Z4834 u72 72) u120 120)⟩,⟨⟨Z1102,(R Z7174 u16 16),Z1102,Z1102⟩,(R u109 Z2328 109),Z3496,(R Z5043 u120 120)⟩,⟨⟨(R u27 Z1416 27),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u27 Z1416 27),(R u27 Z1416 27)⟩,(R u113 Z2553 113),Z3873,(R (R Z5286 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5473 u38 38) u86 86) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1536,Z7444,Z1536,Z1536⟩,(R Z2651 u20 20),(R (R Z4034 u72 72) u120 120)⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z5830 u38 38) u102 102),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,Z1887,Z2970,(R (R (R Z4636 u38 38) u102 102) u120 120)⟩,⟨⟨(R Z697 u16 16),(R Z6928 u16 16),(R Z697 u16 16),(R Z697 u16 16)⟩,(R u107 Z2236 107),(R Z3210 u128 128),(R (R Z4900 u72 72) u120 120)⟩,⟨⟨(R u93 Z1286 93),(R (R Z7264 u64 64) u128 128),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2435,Z3707,(R (R (R Z5119 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5496 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1608 96),Z7601,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u113 Z2719 113),Z4120⟩,⟨⟨Z472,Z6034,Z472,Z472⟩,Z2048,Z2998,Z4732⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7007,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u107 Z2269 107),Z3339,(R Z4933 u120 120)⟩,⟨⟨Z1321,(R Z7311 u16 16),Z1321,Z1321⟩,(R u113 Z2506 113),Z3765,(R (R Z5179 u78 78) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5628 u38 38) u102 102) u120 120),Z141,Z141⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7753 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2789,Z4220⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z6534,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,(R (R (R Z2101 u72 72) u102 102) u120 120),(R Z3077 u64 64),(R (R Z4780 u72 72) u120 120)⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z7092,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,(R u45 Z2310 45),Z3451,(R Z4987 u120 120)⟩,⟨⟨Z1353,(R (R (R Z7352 u16 16) u64 64) u128 128),Z1353,Z1353⟩,(R u49 Z2524 49),Z3843,(R Z5217 u86 86)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5790 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u107 Z1828 107),(R (R Z7817 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2861 u64 64),(R Z4357 u86 86)⟩,⟨⟨Z616,(R Z6775 u16 16),Z616,Z616⟩,Z2206,(R u109 (R u93 Z3141 93) 109),(R (R (R Z4868 u38 38) u72 72) u102 102)⟩,⟨⟨Z1112,(R Z7183 u16 16),Z1112,Z1112⟩,(R u45 Z2333 45),Z3578,Z5048⟩,⟨⟨(R u96 (R u84 Z1450 84) 96),(R Z7381 u16 16),(R u96 (R u84 Z1450 84) 96),(R u96 (R u84 Z1450 84) 96)⟩,(R u113 Z2557 113),Z3878,(R (R Z5290 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5479 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1541 u29 29) u32 32),Z7457,(R (R Z1541 u29 29) u32 32),(R (R Z1541 u29 29) u32 32)⟩,(R u84 Z2663 84),Z4056⟩,⟨⟨Z366,(R (R (R Z5834 u38 38) u102 102) u120 120),Z366,Z366⟩,(R Z1939 u102 102),Z2984,Z4676⟩,⟨⟨(R Z748 u16 16),Z6937,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u107 Z2241 107),(R Z3236 u64 64),(R (R Z4906 u78 78) u86 86)⟩,⟨⟨Z1309,(R (R Z7291 u64 64) u128 128),Z1309,Z1309⟩,(R (R Z2459 u16 16) u64 64),Z3715,(R Z5124 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5500 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1654 96),Z7628,(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2734,(R Z4140 u78 78)⟩,⟨⟨Z483,Z6062,Z483,Z483⟩,Z2057,(R u43 (R u27 Z3009 27) 43),(R (R Z4747 u72 72) u120 120)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7026 u64 64) u128 128),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u107 Z2273 107),Z3375,(R Z4957 u86 86)⟩,⟨⟨Z1325,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1325,Z1325⟩,(R u113 Z2510 113),Z3794,(R (R Z5183 u78 78) u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5638,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1755,Z7782,Z1755,Z1755⟩,(R u23 Z2797 23),(R Z4239 u120 120)⟩,⟨⟨Z565,(R (R Z6650 u64 64) u128 128),Z565,Z565⟩,(R u109 (R u107 Z2140 107) 109),Z3102,(R (R Z4807 u72 72) u86 86)⟩,⟨⟨(R u84 Z1031 84),Z7134,(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u109 Z2315 109),Z3460,Z5028⟩,⟨⟨Z1359,(R Z7358 u16 16),Z1359,Z1359⟩,(R u49 Z2528 49),Z3859,(R Z5221 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z5813 u120 120),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1847,(R (R Z7845 u64 64) u128 128),Z1847,Z1847⟩,(R (R Z2866 u24 24) u64 64),Z4452⟩,⟨⟨(R u45 Z625 45),(R Z6901 u16 16),(R u45 Z625 45),(R u45 Z625 45)⟩,(R u43 Z2221 43),Z3158,(R (R (R Z4878 u38 38) u72 72) u102 102)⟩,⟨⟨(R u23 Z1159 23),Z7189,(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u109 Z2356 109),Z3632,Z5054⟩,⟨⟨(R u96 (R u84 Z1456 84) 96),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u96 (R u84 Z1456 84) 96),(R u96 (R u84 Z1456 84) 96)⟩,(R u49 Z2579 49),Z3883,Z5300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5483 u38 38) u86 86) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1558 96),(R (R Z7485 u64 64) u128 128),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u49 Z2682 49),Z4072⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5854,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,Z2022,Z2989,Z4692⟩,⟨⟨Z774,Z6962,Z774,Z774⟩,(R u43 Z2245 43),(R Z3261 u128 128),(R Z4916 u78 78)⟩,⟨⟨Z1313,(R Z7298 u16 16),Z1313,Z1313⟩,Z2479,Z3756,(R (R (R Z5165 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5505 u86 86) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 (R u88 Z1662 88) 96),Z7695,(R u96 (R u88 Z1662 88) 96),(R u96 (R u88 Z1662 88) 96)⟩,(R Z2757 u38 38),(R Z4172 u78 78)⟩,⟨⟨(R Z506 u78 78),Z6218,(R Z506 u78 78),(R Z506 u78 78)⟩,Z2067,(R u107 Z3033 107),(R (R (R Z4753 u72 72) u78 78) u86 86)⟩,⟨⟨(R Z905 u20 20),(R (R Z7036 u64 64) u128 128),(R Z905 u20 20),(R Z905 u20 20)⟩,(R u107 Z2277 107),Z3399,(R (R Z4962 u86 86) u120 120)⟩,⟨⟨Z1338,(R Z7325 u16 16),Z1338,Z1338⟩,(R u113 Z2514 113),Z3817,(R (R Z5188 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5644,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1780 u102 102),Z7787,(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R (R Z2836 u87 87) u120 120),Z4252⟩,⟨⟨(R Z588 u16 16),(R Z6715 u16 16),(R Z588 u16 16),(R Z588 u16 16)⟩,Z2175,(R u45 Z3108 45),(R (R Z4811 u72 72) u86 86)⟩,⟨⟨(R u23 Z1045 23),(R (R Z7151 u64 64) u128 128),(R u23 Z1045 23),(R u23 Z1045 23)⟩,(R u109 Z2323 109),Z3465,(R (R Z5033 u38 38) u102 102)⟩,⟨⟨(R u27 Z1383 27),(R Z7364 u16 16),(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u113 Z2549 113),Z3863,Z5244⟩⟩,⟨⟨⟨Z300,(R (R Z5820 u38 38) u102 102),Z300,Z300⟩,⟨Z1857,(R (R Z7852 u64 64) u128 128),Z1857,Z1857⟩,Z2946,Z4464⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6918 u16 16),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u43 Z2225 43),(R Z3181 u64 64),(R (R (R Z4882 u38 38) u72 72) u102 102)⟩,⟨⟨(R u23 Z1164 23),Z7200,(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u45 (R u43 Z2383 43) 45),Z3641,(R (R (R Z5065 u38 38) u78 78) u102 102)⟩,⟨⟨(R u93 Z1509 93),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u93 Z1509 93),(R u93 Z1509 93)⟩,(R u113 Z2612 113),(R Z3976 u72 72),(R Z5309 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5438 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1517 93),Z7435,(R u93 Z1517 93),(R u93 Z1517 93)⟩,Z2633,(R (R (R Z4020 u38 38) u72 72) u102 102)⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z5827 u38 38) u102 102),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,Z1884,Z2963,(R (R Z4624 u38 38) u102 102)⟩,⟨⟨(R Z693 u16 16),(R Z6925 u16 16),(R Z693 u16 16),(R Z693 u16 16)⟩,(R u107 Z2232 107),(R Z3207 u128 128),(R Z4896 u72 72)⟩,⟨⟨Z1254,Z7255,Z1254,Z1254⟩,(R u109 (R u107 Z2419 107) 109),Z3680,(R (R (R (R Z5094 u38 38) u78 78) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5488 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1592 23),(R (R Z7566 u64 64) u128 128),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u113 Z2713 113),(R Z4108 u120 120)⟩,⟨⟨Z459,(R Z5870 u120 120),Z459,Z459⟩,Z2044,Z2995,(R Z4715 u120 120)⟩,⟨⟨(R u96 Z822 96),(R (R Z7000 u64 64) u128 128),(R u96 Z822 96),(R u96 Z822 96)⟩,(R u43 Z2250 43),Z3328,(R (R Z4929 u38 38) u102 102)⟩,⟨⟨Z1318,(R Z7307 u16 16),Z1318,Z1318⟩,(R u49 Z2490 49),Z3762,(R (R (R Z5171 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5624,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7739,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R (R Z2785 u86 86) u102 102),(R Z4196 u86 86)⟩,⟨⟨Z512,Z6366,Z512,Z512⟩,(R (R (R Z2098 u72 72) u102 102) u120 120),(R Z3073 u64 64),(R Z4771 u72 72)⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R Z7065 u16 16),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,(R u45 Z2307 45),Z3434,(R (R Z4983 u38 38) u102 102)⟩,⟨⟨Z1347,(R Z7344 u16 16),Z1347,Z1347⟩,(R u113 Z2521 113),Z3833,(R Z5213 u86 86)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5650,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1807,(R (R Z7795 u64 64) u128 128),Z1807,Z1807⟩,Z2843,(R Z4348 u86 86)⟩,⟨⟨Z612,(R Z6766 u16 16),Z612,Z612⟩,Z2203,(R u109 Z3134 109),(R Z4835 u72 72)⟩,⟨⟨Z1103,(R Z7175 u16 16),Z1103,Z1103⟩,Z2329,Z3559,Z5044⟩,⟨⟨(R u27 Z1417 27),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u27 Z1417 27),(R u27 Z1417 27)⟩,(R u113 Z2554 113),Z3874,(R (R Z5287 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5475 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1537,Z7449,Z1537,Z1537⟩,(R Z2652 u20 20),(R (R Z4036 u72 72) u120 120)⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z5831 u38 38) u102 102),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,Z1888,Z2973,(R (R Z4640 u38 38) u102 102)⟩,⟨⟨Z724,(R (R (R Z6931 u16 16) u64 64) u128 128),Z724,Z724⟩,(R u107 Z2238 107),Z3211,(R Z4901 u72 72)⟩,⟨⟨(R Z1304 u91 91),(R (R Z7271 u64 64) u128 128),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R Z2456 u64 64),Z3708,(R Z5121 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5497 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1614 93),(R (R Z7604 u64 64) u128 128),(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u113 Z2720 113),(R Z4124 u78 78)⟩,⟨⟨Z475,Z6046,Z475,Z475⟩,Z2049,Z2999,(R (R Z4736 u72 72) u86 86)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7008 u64 64) u128 128),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u107 Z2270 107),Z3351,Z4934⟩,⟨⟨Z1322,(R Z7315 u16 16),Z1322,Z1322⟩,(R u113 Z2507 113),Z3771,(R Z5180 u78 78)⟩⟩,⟨⟨⟨Z146,(R (R Z5629 u38 38) u102 102),Z146,Z146⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7765 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2792,(R (R Z4224 u38 38) u102 102)⟩,⟨⟨(R u107 Z545 107),Z6574,(R u107 Z545 107),(R u107 Z545 107)⟩,(R u45 (R u43 Z2103 43) 45),(R Z3078 u64 64),(R Z4782 u72 72)⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z7103,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,(R u45 Z2311 45),Z3452,Z4988⟩,⟨⟨Z1354,(R Z7353 u16 16),Z1354,Z1354⟩,(R u49 Z2525 49),Z3847,(R (R Z5218 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5791 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1837,(R (R Z7829 u64 64) u128 128),Z1837,Z1837⟩,(R (R Z2862 u24 24) u64 64),(R Z4359 u86 86)⟩,⟨⟨Z617,(R (R (R Z6778 u16 16) u64 64) u128 128),Z617,Z617⟩,(R u43 Z2212 43),(R u109 (R u93 Z3147 93) 109),(R Z4875 u72 72)⟩,⟨⟨Z1113,(R Z7184 u16 16),Z1113,Z1113⟩,(R u45 Z2335 45),Z3601,(R Z5051 u120 120)⟩,⟨⟨(R u96 Z1451 96),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u113 Z2558 113),Z3880,(R (R Z5291 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5480 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 (R u93 Z1546 93) 96),Z7459,(R u96 (R u93 Z1546 93) 96),(R u96 (R u93 Z1546 93) 96)⟩,(R u84 Z2669 84),(R Z4061 u86 86)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z5835 u38 38) u102 102),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,Z2018,Z2985,(R Z4680 u120 120)⟩,⟨⟨(R Z749 u16 16),Z6942,(R Z749 u16 16),(R Z749 u16 16)⟩,Z2242,Z3237,(R Z4908 u78 78)⟩,⟨⟨Z1310,(R (R Z7292 u64 64) u128 128),Z1310,Z1310⟩,(R (R Z2460 u16 16) u64 64),Z3716,(R Z5125 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5501 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 (R u88 Z1656 88) 96),(R (R Z7629 u64 64) u128 128),(R u96 (R u88 Z1656 88) 96),(R u96 (R u88 Z1656 88) 96)⟩,Z2736,(R (R (R Z4160 u38 38) u78 78) u102 102)⟩,⟨⟨Z484,Z6074,Z484,Z484⟩,Z2058,(R u43 (R u27 Z3018 27) 43),(R Z4748 u72 72)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7030 u64 64) u128 128),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u107 Z2274 107),Z3392,(R (R (R Z4958 u38 38) u86 86) u102 102)⟩,⟨⟨Z1326,(R Z7321 u16 16),Z1326,Z1326⟩,(R u113 Z2511 113),Z3799,(R Z5184 u78 78)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5639 u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1756 u38 38),Z7783,(R Z1756 u38 38),(R Z1756 u38 38)⟩,(R u23 Z2807 23),(R Z4240 u120 120)⟩,⟨⟨Z579,Z6694,Z579,Z579⟩,(R u109 (R u107 Z2141 107) 109),(R Z3103 u128 128),(R (R Z4808 u72 72) u86 86)⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z7141,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,(R u109 Z2316 109),Z3462,(R (R Z5030 u38 38) u102 102)⟩,⟨⟨(R u27 Z1361 27),(R Z7360 u16 16),(R u27 Z1361 27),(R u27 Z1361 27)⟩,(R u49 Z2529 49),Z3860,(R (R Z5239 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),(R (R Z5817 u38 38) u102 102),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1850,(R (R Z7848 u64 64) u128 128),Z1850,Z1850⟩,(R u49 Z2902 49),Z4460⟩,⟨⟨(R u45 Z627 45),Z6908,(R u45 Z627 45),(R u45 Z627 45)⟩,(R u43 Z2222 43),Z3165,(R (R (R (R Z4879 u38 38) u72 72) u102 102) u120 120)⟩,⟨⟨(R u23 Z1160 23),Z7191,(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u109 Z2358 109),Z3633,Z5055⟩,⟨⟨(R u96 (R u84 Z1457 84) 96),(R Z7393 u16 16),(R u96 (R u84 Z1457 84) 96),(R u96 (R u84 Z1457 84) 96)⟩,(R u49 Z2591 49),Z3884,Z5301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z5484 u38 38) u86 86) u102 102) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1572,(R (R Z7488 u64 64) u128 128),Z1572,Z1572⟩,(R u49 Z2688 49),(R (R Z4092 u38 38) u102 102)⟩,⟨⟨(R u1 Z414 1),Z5856,(R u1 Z414 1),(R u1 Z414 1)⟩,Z2028,Z2990,(R Z4696 u120 120)⟩,⟨⟨Z776,Z6967,Z776,Z776⟩,(R u43 Z2246 43),Z3263,(R (R Z4917 u78 78) u120 120)⟩,⟨⟨Z1314,(R Z7300 u16 16),Z1314,Z1314⟩,(R Z2482 u128 128),Z3758,(R (R (R Z5166 u38 38) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5506 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1663 96),Z7703,(R u96 Z1663 96),(R u96 Z1663 96)⟩,(R (R Z2781 u102 102) u120 120),(R (R Z4176 u78 78) u120 120)⟩,⟨⟨(R Z507 u78 78),(R (R Z6230 u64 64) u128 128),(R Z507 u78 78),(R Z507 u78 78)⟩,Z2068,(R u107 Z3037 107),(R (R (R (R Z4760 u38 38) u72 72) u78 78) u102 102)⟩,⟨⟨(R Z906 u20 20),(R (R Z7052 u64 64) u128 128),(R Z906 u20 20),(R Z906 u20 20)⟩,(R u107 Z2278 107),Z3412,(R Z4963 u86 86)⟩,⟨⟨Z1341,(R Z7327 u16 16),Z1341,Z1341⟩,(R u113 Z2515 113),Z3823,(R (R Z5189 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5645,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1781,Z7788,Z1781,Z1781⟩,(R (R Z2837 u87 87) u120 120),(R Z4333 u86 86)⟩,⟨⟨Z589,(R (R Z6730 u64 64) u128 128),Z589,Z589⟩,Z2176,(R u45 Z3111 45),(R (R Z4812 u72 72) u86 86)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z7160,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,(R u109 Z2324 109),Z3467,(R (R Z5034 u38 38) u102 102)⟩,⟨⟨(R u27 Z1384 27),(R Z7365 u16 16),(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u113 Z2550 113),Z3864,Z5245⟩⟩,⟨⟨⟨(R u23 Z308 23),(R (R Z5823 u38 38) u102 102),(R u23 Z308 23),(R u23 Z308 23)⟩,Z1858,Z2952,Z4466⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6919 u16 16),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u107 Z2226 107),(R Z3182 u64 64),(R (R Z4885 u72 72) u120 120)⟩,⟨⟨(R u23 Z1165 23),Z7218,(R u23 Z1165 23),(R u23 Z1165 23)⟩,(R u45 (R u43 Z2393 43) 45),Z3649,(R Z5067 u78 78)⟩,⟨⟨(R u93 Z1513 93),Z7414,(R u93 Z1513 93),(R u93 Z1513 93)⟩,(R u113 Z2613 113),(R (R Z3980 u72 72) u78 78),Z5310⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16948 ok16948)
