import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s43129 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490077) (lf 90117) (lf 90117)) (node (lf 720660063086346376) (lf 6863008537417445982238) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015642841239) (lf 116010288840752) (lf 105015642841239) (lf 105015642841239)) (node (lf 1827019) (lf 882808890990297108) (lf 1827019) (lf 1827019))) (node (node (lf 79791760605864921497911300) (lf 3359055) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88255274378863047984037892) (lf 123157516910646) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1144019321196298398) (lf 114359947821064) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1990851) (lf 1062953976402378814) (lf 1990851) (lf 1990851))) (node (node (lf 918828891648401546) (lf 3539327) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941055131661) (lf 116011094343692) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291179273090748661770) (lf 738678309214519308) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1135037413527748780) (lf 792724800862027814) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12013723795) (lf 17047249022) (lf 12013723795) (lf 12013723795)) (node (lf 3288702993) (lf 130856044986478) (lf 3288702993) (lf 3288702993)) (node (lf 114912724066449) (lf 1071944681774759950) (lf 114912724066449) (lf 114912724066449)) (node (lf 1711436586065690716) (lf 8781713125362212110384) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1335443) (lf 3375401) (lf 1335443) (lf 1335443)) (node (lf 10478164980977407000588) (lf 7822230227550390878248) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11585104751532957843482) (lf 14161510504) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8389369941) (lf 882795697656070180) (lf 8389369941) (lf 8389369941))) (node (node (lf 6198790635083801870468) (lf 3359067) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3691323431) (lf 138551887888456) (lf 3691323431) (lf 3691323431)) (node (lf 117111747322053) (lf 7010510420318724866056) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 846768000416923684) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124972175) (lf 116559171977244) (lf 113810124972175) (lf 113810124972175)) (node (lf 95119232770189) (lf 950356287928270862) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 936838891842076684) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976937) (lf 114360350212134) (lf 7449976937) (lf 7449976937))) (node (node (lf 83418980840616371454885892) (lf 113259361976336) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 32439284424723) (lf 116012436717604) (lf 32439284424723) (lf 32439284424723)) (node (lf 102762974726248130400632900) (lf 882808890587643918) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114816703) (lf 104466222055486) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 11074084997) (lf 3309875) (lf 11074084997) (lf 11074084997)) (node (lf 105014166282391) (lf 102266124582956) (lf 105014166282391) (lf 105014166282391)) (node (lf 7010609527555859234970) (lf 14161674344) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843423) (lf 103365502828586) (lf 1843423) (lf 1843423))) (node (node (lf 11476787339) (lf 3211625) (lf 11476787339) (lf 11476787339)) (node (lf 26940786647049) (lf 139654889193596) (lf 26940786647049) (lf 26940786647049)) (node (lf 4899528711) (lf 855787292420718600) (lf 4899528711) (lf 4899528711)) (node (lf 13282128667113555558440) (lf 792723701350400036) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1225005488064790536) (lf 12215148598) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 8707709976289488486564) (lf 950350790772703252) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132676) (lf 7231916387398939181068) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727329300565) (lf 103365502369834) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 3691192343) (lf 112160387203096) (lf 3691192343) (lf 3691192343)) (node (lf 8929043885775664726162) (lf 950363986120392742) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778263) (lf 801728704534691860) (lf 778263) (lf 778263)) (node (lf 3318163) (lf 8707746012778725933118) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134610055) (lf 3227973) (lf 10134610055) (lf 10134610055)) (node (lf 123156108132504) (lf 116560312827956) (lf 123156108132504) (lf 123156108132504)) (node (lf 4228341815) (lf 936825697433911304) (lf 4228341815) (lf 4228341815)) (node (lf 942187) (lf 96767761612848) (lf 942187) (lf 942187))) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792726454291169416) (lf 122604674154504) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12101532526851584983048) (lf 720654015100207116) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 8389500973) (lf 8707745998485074772004) (lf 8389500973) (lf 8389500973))) (node (node (lf 114910844559501) (lf 13691805772) (lf 114910844559501) (lf 114910844559501)) (node (lf 2886000655) (lf 122606687879206) (lf 2886000655) (lf 2886000655)) (node (lf 131405532717255) (lf 1062963870664851468) (lf 131405532717255) (lf 131405532717255)) (node (lf 8523833451) (lf 114361827196976) (lf 8523833451) (lf 8523833451))) (node (node (lf 1253401) (lf 12482723868) (lf 1253401) (lf 1253401)) (node (lf 12148056213) (lf 1062965521945559082) (lf 12148056213) (lf 12148056213)) (node (lf 5973286937) (lf 846767999343181844) (lf 5973286937) (lf 5973286937)) (lf 3457297)))) (node (node (node (node (lf 1106053) (lf 3440927) (lf 1106053) (lf 1106053)) (node (lf 1946378251) (lf 9371783745845017919518) (lf 1946378251) (lf 1946378251)) (node (lf 1499317) (lf 950367285460631602) (lf 1499317) (lf 1499317)) (node (lf 2056403) (lf 1071960075340202004) (lf 2056403) (lf 2056403))) (node (node (lf 110510650499207) (lf 3490127) (lf 110510650499207) (lf 110510650499207)) (node (lf 95119098552453) (lf 109963645616186) (lf 95119098552453) (lf 95119098552453)) (node (lf 565315) (lf 6125057697579801018376) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 13959954536) (lf 7315726437) (lf 7315726437))) (node (node (lf 43431850270731) (lf 10939990040) (lf 43431850270731) (lf 43431850270731)) (node (lf 59926403964941) (lf 122604942589964) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772278987) (lf 801728703997820940) (lf 15772278987) (lf 15772278987)) (node (lf 8523735119) (lf 846774597621006374) (lf 8523735119) (lf 8523735119))) (node (node (lf 15944596496403) (lf 83572547584016) (lf 15944596496403) (lf 15944596496403)) (node (lf 401425) (lf 950350791846445092) (lf 401425) (lf 401425)) (node (lf 941365585509941392) (lf 7010501416418004992014) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16980484317) (lf 114361827213362) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 872488965) (lf 3522857) (lf 872488965) (lf 872488965)) (node (lf 1279072873654419468) (lf 112161460944936) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 105016045559979) (lf 129757338894444) (lf 105016045559979) (lf 105016045559979)) (node (lf 8389369885) (lf 1071946882005975076) (lf 8389369885) (lf 8389369885))) (node (node (lf 7379454317793767399558) (lf 3318163) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 819747502366670982) (lf 123158993305676) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 117111478853765) (lf 8781397851398063046664) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 8781397866791225835556) (lf 7047274535) (lf 7047274535))) (node (node (lf 7600770206283894702214) (lf 139651063988252) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 130303739125901) (lf 122608164126734) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 6494001588452941152268) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317522370664) (lf 1062940779310055462) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 117110136283283) (lf 139647641436176) (lf 117110136283283) (lf 117110136283283)) (node (lf 92487031301390908245950482) (lf 1062965521542905892) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510330671253) (lf 1071960074937548814) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114833121) (lf 1071964476071067716) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 13221601413) (lf 13221601413)) (node (lf 105014031999119) (lf 116559775957036) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224218816401005428890) (lf 130856850686062) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843297) (lf 93469226631210) (lf 1843297) (lf 1843297))) (node (node (lf 7453250302387237781643) (lf 3244397) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10920940892388331929636) (lf 950349690455752712) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 98531217785703672605851654) (lf 1071960074534895624) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846266603) (lf 936846590034198564) (lf 16846266603) (lf 16846266603))) (node (node (lf 114908697059469) (lf 918841538581725238) (lf 114908697059469) (lf 114908697059469)) (node (lf 8707709976289488437388) (lf 950357387842568212) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 792710508016173068) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13724904574675183108148) (lf 936853187506716714) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3691241495) (lf 138548666662936) (lf 3691241495) (lf 3691241495)) (node (lf 29140480991253) (lf 116009617653798) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038938879508502) (lf 114359947919380) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3547567) (lf 1062953973449588798) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 13356032135) (lf 13356032135)) (node (lf 303139) (lf 7527172400960118521908) (lf 303139) (lf 303139)) (node (lf 8523341883) (lf 7010402333927667777544) (lf 8523341883) (lf 8523341883)) (node (lf 1892581) (lf 97867273142322) (lf 1892581) (lf 1892581))) (node (node (lf 81000834017453136196747268) (lf 3391869) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7181131819) (lf 87970326142988) (lf 7181131819) (lf 7181131819)) (node (lf 114912455614661) (lf 846754804666581004) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127639757) (lf 1071971071530221604) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 114910844690577) (lf 13826023502) (lf 114910844690577) (lf 114910844690577)) (node (lf 7449436175) (lf 122607358967856) (lf 7449436175) (lf 7449436175)) (node (lf 8781650092566125297862) (lf 1062926485658894348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980599027) (lf 103365905121328) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330573011789929414664) (lf 14227767324) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638307680295) (lf 950357389721616432) (lf 34638307680295) (lf 34638307680295)) (node (lf 680011) (lf 846770198366470164) (lf 680011) (lf 680011)) (lf 3277077)))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 1597573) (lf 1597573)) (node (lf 3959644171) (lf 116558836432926) (lf 3959644171) (lf 3959644171)) (node (lf 12148088985) (lf 116010423058482) (lf 12148088985) (lf 12148088985)) (node (lf 2056347) (lf 114359142350868) (lf 2056347) (lf 2056347))) (node (node (lf 92918464454789) (lf 3424597) (lf 92918464454789) (lf 92918464454789)) (node (lf 125906229502117) (lf 123157785346106) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 7010501413119470108680) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 129753110380648) (lf 7852630117) (lf 7852630117))) (node (node (lf 5301739535) (lf 100066497314844) (lf 5301739535) (lf 5301739535)) (node (lf 59926403915789) (lf 950340894765252622) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 87970326315020) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773485263) (lf 855787294433984550) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 29139004497941) (lf 86871082516496) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390276241) (lf 950356289404665892) (lf 97318390276241) (lf 97318390276241)) (node (lf 696403) (lf 846767998940528654) (lf 696403) (lf 696403)) (node (lf 1139548160517701820) (lf 8707718984583891894322) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1409392645) (lf 3391789) (lf 1409392645) (lf 1409392645)) (node (lf 10551960982613777399830) (lf 138549740404776) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 103916399648923) (lf 14966816884) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832804045) (lf 103365234393126) (lf 14832804045) (lf 14832804045))) (node (node (lf 2885787659) (lf 3473761) (lf 2885787659) (lf 2885787659)) (node (lf 1035927981061849222) (lf 123159127523406) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377182341) (lf 8707628889501600137224) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911047) (lf 7231889378995314442276) (lf 16040911047) (lf 16040911047))) (node (node (lf 927828394254614662) (lf 13087604776) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103915728511117) (lf 122609506304014) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724033677) (lf 846770197829599244) (lf 114912724033677) (lf 114912724033677)) (node (lf 202317388120112) (lf 7231916403891613597738) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 810731505810817156) (lf 954846689523630104) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 102816485367955) (lf 116009483534372) (lf 102816485367955) (lf 102816485367955)) (node (lf 117112082825364) (lf 114358739599374) (lf 117112082825364) (lf 117112082825364)) (node (lf 3162371) (lf 13960183924) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7231862348606289805445) (lf 3391803) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8191210140627843072142) (lf 7527172396562072010796) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100906021037) (lf 14160920680) (lf 139100906021037) (lf 139100906021037)) (node (lf 193520556818524) (lf 801737501433020464) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 42333143932939) (lf 3441009) (lf 42333143932939) (lf 42333143932939)) (node (lf 92919941079177) (lf 950356287525617672) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503843527) (lf 8707718961494147710984) (lf 15503843527) (lf 15503843527)) (node (lf 16040943819) (lf 103365099716644) (lf 16040943819) (lf 16040943819))) (node (node (lf 97317584773263) (lf 12482797626) (lf 97317584773263) (lf 97317584773263)) (node (lf 7449485355) (lf 116012436586516) (lf 7449485355) (lf 7449485355)) (node (lf 12322848423038629232654) (lf 882808890453426188) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8523800679) (lf 1062942977796407338) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893319) (lf 837761893560287260) (lf 10268893319) (lf 10268893319)) (node (lf 1387137825643986964) (lf 1004399485335765034) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1826967) (lf 87970863284244) (lf 1826967) (lf 1826967)) (node (lf 3178765) (lf 13959594088) (lf 3178765) (lf 3178765)))) (node (node (node (lf 22541666164743) (lf 3457353) (lf 22541666164743) (lf 22541666164743)) (node (lf 1351843) (lf 9371900851529957670964) (lf 1351843) (lf 1351843)) (node (lf 69823216672799) (lf 7231790284410349322248) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876131) (lf 107764757299268) (lf 1876131) (lf 1876131))) (node (node (lf 112711552835723) (lf 3506557) (lf 112711552835723) (lf 112711552835723)) (node (lf 129204227498123) (lf 1004392886252634124) (lf 129204227498123) (lf 129204227498123)) (node (lf 114362699792580) (lf 720657313635139596) (lf 114362699792580) (lf 114362699792580)) (node (lf 139104127590573) (lf 6494019617145101828134) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7674638256168252850316) (lf 14228676692) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7449600015) (lf 14966816928) (lf 7449600015) (lf 7449600015)) (node (lf 8781650092016033906830) (lf 747685508603494414) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114816747) (lf 855780694008774704) (lf 17114816747) (lf 17114816747))) (node (node (lf 10268893333) (lf 954873077803057180) (lf 10268893333) (lf 10268893333)) (node (lf 11437512780695877238806) (lf 950363986791481392) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 614427) (lf 936845489448812564) (lf 614427) (lf 614427)) (lf 3424537)))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 1597575) (lf 1597575)) (node (lf 12550627475) (lf 9371900839435329765406) (lf 12550627475) (lf 12550627475)) (node (lf 100067639099544) (lf 122608701374532) (lf 100067639099544) (lf 100067639099544)) (node (lf 6510321741) (lf 792723705108496420) (lf 6510321741) (lf 6510321741))) (node (node (lf 92919001391241) (lf 3359063) (lf 92919001391241) (lf 92919001391241)) (node (lf 8412526040113757855906) (lf 112163608428616) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 46734143692805) (lf 8781388844198808289288) (lf 46734143692805) (lf 46734143692805)) (node (lf 7852564517) (lf 129753110446188) (lf 7852564517) (lf 7852564517))) (node (node (lf 87420906365067) (lf 548892) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915728511147) (lf 1004392886386851854) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124496039062568972) (lf 6272631652368769122316) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 131407344877774) (lf 1062952877293404198) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 46731190509573) (lf 100065222246416) (lf 46731190509573) (lf 46731190509573)) (node (lf 11879645328) (lf 116011094540324) (lf 11879645328) (lf 11879645328)) (node (lf 1990867) (lf 936845489046159374) (lf 1990867) (lf 1990867)) (node (lf 14093884496544365527102) (lf 114361961513022) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630683653) (lf 3522863) (lf 4630683653) (lf 4630683653)) (node (lf 88521357615255) (lf 9371873823335123632168) (lf 88521357615255) (lf 88521357615255)) (node (lf 105015911211163) (lf 1071979319612260414) (lf 105015911211163) (lf 105015911211163)) (node (lf 794719) (lf 1062940782262845478) (lf 794719) (lf 794719))) (node (node (lf 10403029131) (lf 3162467) (lf 10403029131) (lf 10403029131)) (node (lf 57727112241189) (lf 138552693194836) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670170696942895236) (lf 792708308187611144) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274569) (lf 6567833613938326896676) (lf 7047274569) (lf 7047274569))) (node (node (lf 26939175854089) (lf 12080930868) (lf 26939175854089) (lf 26939175854089)) (node (lf 130304812884133) (lf 116009215361044) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629957) (lf 765688910251900940) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846315699) (lf 8707664936990316838954) (lf 16846315699) (lf 16846315699))) (node (node (lf 954862087049461892) (lf 98966247473176) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 133602945163411) (lf 1004399485067329574) (lf 133602945163411) (lf 133602945163411)) (node (lf 729111) (lf 738678309751390228) (lf 729111) (lf 729111)) (node (lf 3252619) (lf 1071986466303623276) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9597689991) (lf 9597689991)) (node (lf 123705863954577) (lf 9371783757939645825076) (lf 123705863954577) (lf 123705863954577)) (node (lf 138551150198956) (lf 6493884492663606050824) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101206689) (lf 114361021759536) (lf 15101206689) (lf 15101206689))) (node (node (lf 42333143965709) (lf 3178869) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879653541) (lf 122608164077576) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 1071971069651173384) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 7231979450987862016036) (lf 1941613) (lf 1941613))) (node (node (lf 97316510998665) (lf 13423370312) (lf 97316510998665) (lf 97316510998665)) (node (lf 4228259855) (lf 116009483894820) (lf 4228259855) (lf 4228259855)) (node (lf 131405666967755) (lf 1071960074803331084) (lf 131405666967755) (lf 131405666967755)) (node (lf 8523849851) (lf 8707664940288851722288) (lf 8523849851) (lf 8523849851))) (node (node (lf 10671546503) (lf 1134999473395925020) (lf 10671546503) (lf 10671546503)) (node (lf 103915996995749) (lf 1004407181917274154) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973385289) (lf 7231862348601457147924) (lf 5973385289) (lf 5973385289)) (lf 3326221))) (node (node (node (lf 40133852274697) (lf 3375437) (lf 40133852274697) (lf 40133852274697)) (node (lf 1351717) (lf 109963377180726) (lf 1351717) (lf 1351717)) (node (lf 140200551866527) (lf 765699906710355976) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892515) (lf 130854501482606) (lf 1892515) (lf 1892515))) (node (node (lf 112711552835717) (lf 3408255) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633913990596238000266) (lf 1004396184787566604) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114362699776136) (lf 846758103201513484) (lf 114362699776136) (lf 114362699776136)) (node (lf 1135037413930598572) (lf 846773498109362214) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3422724115) (lf 15033983072) (lf 3422724115) (lf 3422724115)) (node (lf 11142328850567661928462) (lf 14966980768) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 123709085573321) (lf 855771899660582926) (lf 123709085573321) (lf 123709085573321)) (node (lf 9372081034555501134010) (lf 1062963873080770608) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 88520954912905) (lf 92369580261406) (lf 88520954912905) (lf 88520954912905)) (node (lf 12282388631) (lf 116010288742448) (lf 12282388631) (lf 12282388631)) (node (lf 1810643) (lf 846774596413046804) (lf 1810643) (lf 1810643)) (lf 3375389))))) (node (node (node (node (node (lf 90119) (lf 3522845) (lf 90119) (lf 90119)) (node (lf 1269787) (lf 100066161770526) (lf 1269787) (lf 1269787)) (node (lf 855784546461073558) (lf 122607358607408) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056415) (lf 114361826967572) (lf 2056415) (lf 2056415))) (node (node (lf 79791760605869319544422404) (lf 3408207) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88255274414891845003001860) (lf 138550679928886) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139650796044446) (lf 87970057879560) (lf 139650796044446) (lf 139650796044446)) (node (lf 1990819) (lf 1071961175657136190) (lf 1990819) (lf 1990819))) (node (node (lf 918828891447050372) (lf 10939924496) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 59926672416811) (lf 122608164110348) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893214411) (lf 747685508469276684) (lf 13893214411) (lf 13893214411)) (node (lf 1957999) (lf 8707655927592038826022) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 1144026468625399884) (lf 12013756563) (lf 12013756563)) (node (lf 401453) (lf 130856850292846) (lf 401453) (lf 401453)) (node (lf 123709085556881) (lf 6125057700878335901710) (lf 123709085556881) (lf 123709085556881)) (node (lf 1711436585663037532) (lf 1062946276868194352) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 1597587) (lf 3424553) (lf 1597587) (lf 1597587)) (node (lf 1279072873654468628) (lf 100066832859176) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 11585104749883086422042) (lf 14966816872) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241820701) (lf 114360216453156) (lf 6241820701) (lf 6241820701))) (node (node (lf 7379382255801213173892) (lf 3391835) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3691307015) (lf 139651399532616) (lf 3691307015) (lf 3691307015)) (node (lf 125907840344261) (lf 936839991085285384) (lf 125907840344261) (lf 125907840344261)) (node (lf 129757741613220) (lf 7010510435711887654948) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 113810124955787) (lf 116561319460892) (lf 113810124955787) (lf 113810124955787)) (node (lf 130303739125925) (lf 1004399483456716814) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323595) (lf 8707601870102859120652) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449976881) (lf 1062963872409681958) (lf 7449976881) (lf 7449976881))) (node (node (lf 83418980840616371656237060) (lf 116557896908816) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 63225878470707) (lf 122609506484260) (lf 63225878470707) (lf 63225878470707)) (node (lf 102762089264516544363790356) (lf 114361826918414) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114718399) (lf 114362364166212) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 13221568645) (lf 3391797) (lf 13221568645) (lf 13221568645)) (node (lf 105014166282383) (lf 109962706092076) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224227824150620029098) (lf 14966980712) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 855777398426681386) (lf 1827023) (lf 1827023))) (node (node (lf 13624270987) (lf 3309929) (lf 13624270987) (lf 13624270987)) (node (lf 57727649128485) (lf 9371900865823608832078) (lf 57727649128485) (lf 57727649128485)) (node (lf 6912860231) (lf 114361826869256) (lf 6912860231) (lf 6912860231)) (node (lf 7315742763) (lf 8707655926492527198244) (lf 7315742763) (lf 7315742763))) (node (node (lf 79724190736521) (lf 12214362166) (lf 79724190736521) (lf 79724190736521)) (node (lf 8707655931444491223180) (lf 950352989795991572) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117504253868195217548) (lf 936845488911941644) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727329300533) (lf 1062952877561839658) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 2080563219) (lf 113259898847256) (lf 2080563219) (lf 2080563219)) (node (lf 8929061900174174208146) (lf 1004407181648838694) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 974919) (lf 103364831641620) (lf 974919) (lf 974919)) (node (lf 3326211) (lf 114361960824894) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 11208351879) (lf 11208351879)) (node (lf 123156108132496) (lf 123157382692916) (lf 123156108132496) (lf 123156108132496)) (node (lf 34638576148511) (lf 720654014831771656) (lf 34638576148511) (lf 34638576148511)) (node (lf 876611) (lf 103366039699506) (lf 876611) (lf 876611))) (node (node (lf 81000833945388945089052676) (lf 3187075) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 1062965519663857672) (lf 1400875) (lf 1400875)) (node (lf 99135754527523827993837576) (lf 6051171644292049518604) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315497005) (lf 8781532974780047196196) (lf 7315497005) (lf 7315497005))) (node (node (lf 97317584773257) (lf 13825064995) (lf 97317584773257) (lf 97317584773257)) (node (lf 7449436199) (lf 116009886548010) (lf 7449436199) (lf 7449436199)) (node (lf 113813078204559) (lf 1071971069919608844) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523833403) (lf 103365905023024) (lf 8523833403) (lf 8523833403))) (node (node (lf 1261021641035644936) (lf 13422362652) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 103915996881045) (lf 1071972721200316458) (lf 103915996881045) (lf 103915996881045)) (node (lf 761931) (lf 936839991890591764) (lf 761931) (lf 761931)) (lf 3490065)))) (node (node (node (node (lf 1138821) (lf 3473695) (lf 1138821) (lf 1138821)) (node (lf 3959660571) (lf 109961766567966) (lf 3959660571) (lf 3959660571)) (node (lf 12282306713) (lf 116012436832306) (lf 12282306713) (lf 12282306713)) (node (lf 1728667) (lf 103364026073108) (lf 1728667) (lf 1728667))) (node (node (lf 110511187370119) (lf 3539279) (lf 110511187370119) (lf 110511187370119)) (node (lf 125905692598437) (lf 112162668904506) (lf 125905692598437) (lf 125905692598437)) (node (lf 581699) (lf 6493992579054663139336) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 129756332032108) (lf 7852597349) (lf 7852597349))) (node (node (lf 43431850270727) (lf 10201096216) (lf 43431850270727) (lf 43431850270727)) (node (lf 26941055082509) (lf 1062965519932293132) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197963) (lf 103364831576076) (lf 13893197963) (lf 13893197963)) (node (lf 1040495) (lf 7010564480006927826982) (lf 1040495) (lf 1040495))) (node (node (lf 29139004465171) (lf 9663905808) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288703017) (lf 1004393987374891044) (lf 3288703017) (lf 3288703017)) (node (lf 1008921229322190992) (lf 7231862345302922264590) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16980484285) (lf 103366039240754) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 1409359877) (lf 1409359877)) (node (lf 1302559) (lf 113260972589096) (lf 1302559) (lf 1302559)) (node (lf 105016045559963) (lf 130856045215854) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305045) (lf 90170691846180) (lf 15101305045) (lf 15101305045))) (node (node (lf 7379454317793767399556) (lf 3375457) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1035927981128999074) (lf 138552156323916) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 125908377247941) (lf 6494019600652427411464) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927751) (lf 6494019616045590200356) (lf 7449927751) (lf 7449927751))) (node (node (lf 927820697673220230) (lf 10940039198) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103915728511141) (lf 950363984509779982) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886871693) (lf 846767998806310924) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657385143260479536) (lf 1071947978564812838) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 117108257235077) (lf 10200776728) (lf 117108257235077) (lf 117108257235077)) (node (lf 92487031319405306755432466) (lf 1062972118612672548) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 120960574963908) (lf 103363623419918) (lf 120960574963908) (lf 120960574963908)) (node (lf 2089185) (lf 13960183912) (lf 2089185) (lf 2089185)))) (node (node (node (lf 11074183301) (lf 3506487) (lf 11074183301) (lf 11074183301)) (node (lf 8191075032088930599054) (lf 123156845821996) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9224227823600260169882) (lf 129756532932712) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457348696) (lf 1062942981286101034) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 10920940892388331929608) (lf 1004392885984198664) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 13893181639) (lf 103363220766728) (lf 13893181639) (lf 13893181639)) (node (lf 15906726091) (lf 801730900605157412) (lf 15906726091) (lf 15906726091))) (node (node (lf 88520417992841) (lf 1135014320695902262) (lf 88520417992841) (lf 88520417992841)) (node (lf 3288686631) (lf 116011094409236) (lf 3288686631) (lf 3288686631)) (node (lf 8707854109071898083468) (lf 801717706465624076) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 112434676543674628493180980) (lf 855777395473891370) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3691175943) (lf 139648178307096) (lf 3691175943) (lf 3691175943)) (node (lf 64324987412517) (lf 1062965521677123622) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728711) (lf 87970863185940) (lf 1728711) (lf 1728711)) (node (lf 3211529) (lf 1071961172704346174) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3375433) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 319523) (lf 7822320306140008218676) (lf 319523) (lf 319523)) (node (lf 69823216705567) (lf 936826796945555464) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925349) (lf 1062947379332612146) (lf 1925349) (lf 1925349))) (node (node (lf 81000834017453136398098436) (lf 3416479) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 90068884532266470469812234) (lf 116009215295500) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 110514274869385) (lf 7010402336126691033100) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127639725) (lf 114360216092708) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 6493974569610265067656) (lf 14227767331) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4228177935) (lf 116010423418930) (lf 4228177935) (lf 4228177935)) (node (lf 8191291231262545068174) (lf 720657313769357326) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980599019) (lf 936853187909369904) (lf 16980599019) (lf 16980599019))) (node (node (lf 1261056275853262856) (lf 15033171996) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 11437260579116744491030) (lf 1004400585250062384) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1007699) (lf 8707628896098669903892) (lf 1007699) (lf 1007699)) (lf 3293461)))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 1138823) (lf 1138823)) (node (lf 10671579283) (lf 123155906297886) (lf 10671579283) (lf 10671579283)) (node (lf 1482921) (lf 116011228954686) (lf 1482921) (lf 1482921)) (node (lf 9224371956932425629850) (lf 1062930883705405460) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110510650499205) (lf 3473749) (lf 110510650499205) (lf 110510650499205)) (node (lf 125905692565637) (lf 138550948364346) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663171) (lf 7231862342004387381256) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 130852622024808) (lf 7315693637) (lf 7315693637))) (node (node (lf 43432789794823) (lf 107214597963804) (lf 43432789794823) (lf 43432789794823)) (node (lf 11068532859376786292772) (lf 116009215311886) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 59928551661581) (lf 1062937482385784844) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773452495) (lf 882808892198256678) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46731190542357) (lf 92368640737296) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318323159184) (lf 1004399484933111844) (lf 97318323159184) (lf 97318323159184)) (node (lf 680003) (lf 846770197963816974) (lf 680003) (lf 680003)) (node (lf 2089087) (lf 114361155616818) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483134469) (lf 3457325) (lf 2483134469) (lf 2483134469)) (node (lf 10551960982613777399822) (lf 139649252048936) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 138001394393267) (lf 116012436930622) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353237) (lf 855775199403425830) (lf 16980353237) (lf 16980353237))) (node (node (lf 2885804043) (lf 3490145) (lf 2885804043) (lf 2885804043)) (node (lf 1384489) (lf 138552290541646) (lf 1384489) (lf 1384489)) (node (lf 8412670172896167502018) (lf 846773496096096264) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 936842191987621924) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 11544059948) (lf 1187857) (lf 1187857)) (node (lf 130304812916909) (lf 1071972719321268238) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306960662733) (lf 7010528436916257636364) (lf 130306960662733) (lf 130306960662733)) (node (lf 1990771) (lf 792726999885283370) (lf 1990771) (lf 1990771))) (node (node (lf 954846693886673028) (lf 86871619387416) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 133603213615283) (lf 122606553301028) (lf 133603213615283) (lf 133603213615283)) (node (lf 729171) (lf 1062963870799069198) (lf 729171) (lf 729171)) (node (lf 3187075) (lf 129754989428840) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3473723) (lf 1105927) (lf 1105927)) (node (lf 8191210140077751713934) (lf 6863008549512073887796) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100905971885) (lf 1071986467847127148) (lf 139100905971885) (lf 139100905971885)) (node (lf 193520556818520) (lf 103365905481776) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 42334217674763) (lf 3457393) (lf 42334217674763) (lf 42334217674763)) (node (lf 11879653543) (lf 1004399483054063624) (lf 11879653543) (lf 11879653543)) (node (lf 13893165191) (lf 936856483759947784) (lf 13893165191) (lf 13893165191)) (node (lf 16040943787) (lf 1062952877159186468) (lf 16040943787) (lf 16040943787))) (node (node (lf 114909770817679) (lf 13087752250) (lf 114909770817679) (lf 114909770817679)) (node (lf 4228259879) (lf 1062965520469164052) (lf 4228259879) (lf 4228259879)) (node (lf 12322920488879339945998) (lf 114361826902028) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8523800631) (lf 1062942978333311018) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282175639) (lf 11274616860) (lf 12282175639) (lf 12282175639)) (node (lf 12685058227) (lf 950357389318963242) (lf 12685058227) (lf 12685058227)) (node (lf 1630359) (lf 6272631656766815633428) (lf 1630359) (lf 1630359)) (node (lf 3195149) (lf 1071986467645800556) (lf 3195149) (lf 3195149)))) (node (node (node (lf 40134925950983) (lf 3490121) (lf 40134925950983) (lf 40134925950983)) (node (lf 1368227) (lf 102266795671606) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 936830095480487944) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 13960183968) (lf 1925351) (lf 1925351))) (node (node (lf 95117487743109) (lf 3539325) (lf 95117487743109) (lf 95117487743109)) (node (lf 837764100167843978) (lf 950350790235832332) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 936859236700815496) (lf 6051198665889813790732) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307497500845) (lf 846770199574429734) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7674638256168252850312) (lf 15033172003) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11142328850567661961254) (lf 122608298491966) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 114912858317001) (lf 765699907113009166) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114816699) (lf 882802290967740464) (lf 17114816699) (lf 17114816699))) (node (node (lf 88520954929289) (lf 954875276826345500) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437512784544503480342) (lf 1004407182319927344) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1007643) (lf 8707655917696434176020) (lf 1007643) (lf 1007643)) (lf 3473689)))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 1204363) (lf 1204363)) (node (lf 12550627467) (lf 94569274638376) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 14161674428) (lf 1531963) (lf 1531963)) (node (lf 8389402717) (lf 801730904363253796) (lf 8389402717) (lf 8389402717))) (node (node (lf 110511187435657) (lf 3424599) (lf 110511187435657) (lf 110511187435657)) (node (lf 8412490009117514285188) (lf 113263120072776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 6494001586253917896712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 6272640672762163413028) (lf 6778560549) (lf 6778560549))) (node (node (lf 113809185431691) (lf 1597468) (lf 113809185431691) (lf 113809185431691)) (node (lf 97318390292621) (lf 950350790370050062) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124504285601153036) (lf 6493992581253686394892) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139654017663182) (lf 1071960076548161574) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 46732801187861) (lf 102264245534736) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318323159184) (lf 122608164306980) (lf 97318323159184) (lf 97318323159184)) (node (lf 1728659) (lf 792711606722494478) (lf 1728659) (lf 1728659)) (node (lf 14093884494345342271550) (lf 104466221957182) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630814725) (lf 3162419) (lf 4630814725) (lf 4630814725)) (node (lf 88521357615247) (lf 98967589650476) (lf 88521357615247) (lf 88521357615247)) (node (lf 138001528610987) (lf 116011228364862) (lf 138001528610987) (lf 138001528610987)) (node (lf 778319) (lf 1071947981517602854) (lf 778319) (lf 778319))) (node (node (lf 11476770955) (lf 3195235) (lf 11476770955) (lf 11476770955)) (node (lf 26940786663433) (lf 139652204838996) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172895966150788) (lf 846774595607740424) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274537) (lf 846773497975144484) (lf 7047274537) (lf 7047274537))) (node (node (lf 26939175837705) (lf 12080144436) (lf 26939175837705) (lf 26939175837705)) (node (lf 130303739076749) (lf 122606285127700) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 6567833600744187363340) (lf 121509793800333) (lf 121509793800333)) (node (lf 137455262646450) (lf 855787294702420010) (lf 137455262646450) (lf 137455262646450))) (node (node (lf 954862087250813060) (lf 100065759117336) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 133603213598867) (lf 950357389050527782) (lf 133603213598867) (lf 133603213598867)) (node (lf 680007) (lf 747685509006147604) (lf 680007) (lf 680007)) (node (lf 3260675) (lf 129754989494380) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 10134560903) (lf 10134560903)) (node (lf 123705863905425) (lf 109963242962996) (lf 123705863905425) (lf 123705863905425)) (node (lf 1135011022429913260) (lf 846753704886501384) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1013431976714698912) (lf 96767761514544) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 42334217707533) (lf 3277173) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318121808009) (lf 1004407179635572744) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259970569) (lf 114358337044488) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389501035) (lf 936853187104063524) (lf 8389501035) (lf 8389501035))) (node (node (lf 114908697043081) (lf 13690830883) (lf 114908697043081) (lf 114908697043081)) (node (lf 7449600049) (lf 122606553661476) (lf 7449600049) (lf 7449600049)) (node (lf 131405666967751) (lf 103363489202188) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389615731) (lf 801737498480230448) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282224791) (lf 11543085084) (lf 12282224791) (lf 12282224791)) (node (lf 99517816152213) (lf 950367284923760682) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385241) (lf 936838892378947604) (lf 5973385241) (lf 5973385241)) (lf 3375377))) (node (node (node (lf 40134926016521) (lf 3391821) (lf 40134926016521) (lf 40134926016521)) (node (lf 29140078370853) (lf 112162400469046) (lf 29140078370853) (lf 29140078370853)) (node (lf 140200551833759) (lf 792721504474628104) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990891) (lf 12617777268) (lf 1990891) (lf 1990891))) (node (node (lf 774698310208405636) (lf 3441023) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1053944578863022218) (lf 950356287794053132) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1663051) (lf 7231790286609372577804) (lf 1663051) (lf 1663051)) (node (lf 1067481769849749676) (lf 7010555472807673069606) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10134659219) (lf 16912769148) (lf 10134659219) (lf 10134659219)) (node (lf 11142328850567259275278) (lf 14161281128) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 114912858284177) (lf 882793497424855054) (lf 114912858284177) (lf 114912858284177)) (node (lf 2072701) (lf 1071971072335527984) (lf 2072701) (lf 2072701))) (node (node (lf 10805780629) (lf 9371702681051725103134) (lf 10805780629) (lf 10805780629)) (node (lf 12819292327) (lf 122607358509104) (lf 12819292327) (lf 12819292327)) (node (lf 1810635) (lf 936846588960456724) (lf 1810635) (lf 1810635)) (lf 3391773))))) (node (node (node (node (node (lf 155655) (lf 3359007) (lf 155655) (lf 155655)) (node (lf 2080612379) (lf 9371765731446508404766) (lf 2080612379) (lf 2080612379)) (node (lf 12282405033) (lf 116011094655026) (lf 12282405033) (lf 12282405033)) (node (lf 1826971) (lf 103364025974804) (lf 1826971) (lf 1826971))) (node (node (lf 84122371432583) (lf 3440975) (lf 84122371432583) (lf 84122371432583)) (node (lf 88255274414894044026257412) (lf 139650191573046) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139650796011678) (lf 1062937482117349384) (lf 139650796011678) (lf 139650796011678)) (node (lf 8929278100447367282850) (lf 104464343007294) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918828891648401540) (lf 13087408144) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 24741897609229) (lf 950363984375562252) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772262603) (lf 765699906978791436) (lf 15772262603) (lf 15772262603)) (node (lf 8523735147) (lf 8781442903887011250214) (lf 8523735147) (lf 8523735147))) (node (node (lf 7748434236364146507923) (lf 1008922877850550356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288670225) (lf 14161281140) (lf 3288670225) (lf 3288670225)) (node (lf 123709085524113) (lf 6272631653468280750094) (lf 123709085524113) (lf 123709085524113)) (node (lf 16980599021) (lf 1071953476122951728) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 7158066364012550996100) (lf 3457321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1279072873654468620) (lf 102265856147496) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 94905178124557991190806554) (lf 129754989428819) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389369933) (lf 90170691747876) (lf 8389369933) (lf 8389369933))) (node (node (lf 7379454313395251101828) (lf 3490139) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6912663591) (lf 113263388508236) (lf 6912663591) (lf 6912663591)) (node (lf 112713432342661) (lf 747672311913824264) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 936839992964333604) (lf 1892455) (lf 1892455))) (node (node (lf 113810124955783) (lf 123158389325852) (lf 113810124955783) (lf 113810124955783)) (node (lf 103915460059277) (lf 950357387439915022) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082829) (lf 8781388846397831544844) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449944113) (lf 1071971071664439334) (lf 7449944113) (lf 7449944113))) (node (node (lf 99516071190675) (lf 123154966773776) (lf 99516071190675) (lf 99516071190675)) (node (lf 92484965266054652776169490) (lf 116009483436068) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102762974726248130400632852) (lf 103363623321614) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1148555359906676926) (lf 107764756840516) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 10000375941) (lf 10000375941)) (node (lf 105014032031895) (lf 112161729380396) (lf 105014032031895) (lf 105014032031895)) (node (lf 9224227824150620029082) (lf 129756533751916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2089183) (lf 882798996190953514) (lf 2089183) (lf 2089183))) (node (node (lf 11476885643) (lf 3342697) (lf 11476885643) (lf 11476885643)) (node (lf 57727112224777) (lf 14966587475) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302181895) (lf 103363220668424) (lf 5302181895) (lf 5302181895)) (node (lf 7449960523) (lf 792723702155706404) (lf 7449960523) (lf 7449960523))) (node (node (lf 88520417992845) (lf 13087719478) (lf 88520417992845) (lf 88520417992845)) (node (lf 8707709976289488486540) (lf 950356288330924052) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707800064226900869260) (lf 792710507210866700) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727329169461) (lf 1071960076816597034) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3691175955) (lf 116558433779736) (lf 3691175955) (lf 3691175955)) (node (lf 8929061901273685835922) (lf 950367284655325222) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 581655) (lf 855771900063236116) (lf 581655) (lf 581655)) (node (lf 3350935) (lf 1062963874020294718) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 13355835527) (lf 13355835527)) (node (lf 1008894837821472912) (lf 138550545711156) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 69823216705591) (lf 6051171642093026263048) (lf 69823216705591) (lf 69823216705591)) (node (lf 942147) (lf 855781796473192498) (lf 942147) (lf 942147))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959791659) (lf 1004380791624548364) (lf 3959791659) (lf 3959791659)) (node (lf 12101532535098123534344) (lf 6124958620587021942796) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 68726792233005) (lf 114360215994404) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114909770817673) (lf 13825761358) (lf 114909770817673) (lf 114909770817673)) (node (lf 4228210703) (lf 122606956314666) (lf 4228210703) (lf 4228210703)) (node (lf 131405532717199) (lf 76973599424524) (lf 131405532717199) (lf 131405532717199)) (node (lf 8255266875) (lf 1062952877964492848) (lf 8255266875) (lf 8255266875))) (node (node (lf 10330573011789929414664) (lf 13690830876) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 846776247694688404) (lf 1071979318270083114) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1007709) (lf 8707610881700160389140) (lf 1007709) (lf 1007709)) (lf 3522833)))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 1204357) (lf 1204357)) (node (lf 3959676955) (lf 112160789856286) (lf 3959676955) (lf 3959676955)) (node (lf 1499305) (lf 1062965522482430002) (lf 1499305) (lf 1499305)) (node (lf 2056395) (lf 8707718968091217477652) (lf 2056395) (lf 2056395))) (node (node (lf 110512261111943) (lf 3375445) (lf 110512261111943) (lf 110512261111943)) (node (lf 99517145063557) (lf 113262180548666) (lf 99517145063557) (lf 99517145063557)) (node (lf 614467) (lf 6567779555349635563528) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 130855843659886) (lf 7047258181) (lf 7047258181))) (node (node (lf 2080514063) (lf 13087473688) (lf 2080514063) (lf 2080514063)) (node (lf 59926672416805) (lf 1071979316256817164) (lf 59926672416805) (lf 59926672416805)) (node (lf 8634004080183119200394) (lf 882793497290637324) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 909391) (lf 801732000116785190) (lf 909391) (lf 909391))) (node (node (lf 46731190509587) (lf 1008885487810871312) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288702993) (lf 950352990869733412) (lf 3288702993) (lf 3288702993)) (node (lf 1008921229322158224) (lf 8781388847497343172622) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16980353213) (lf 1071960077353467954) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 2483101701) (lf 3244331) (lf 2483101701) (lf 2483101701)) (node (lf 34636696870927) (lf 116559507521576) (lf 34636696870927) (lf 34636696870927)) (node (lf 138001528627387) (lf 130856850522222) (lf 138001528627387) (lf 138001528627387)) (node (lf 15101305037) (lf 765703206855852070) (lf 15101305037) (lf 15101305037))) (node (node (lf 1138699) (lf 3408225) (lf 1138699) (lf 1138699)) (node (lf 1035920284480454790) (lf 139651667968076) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 117111747289221) (lf 846770197561163784) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 6567806592340562624548) (lf 7449927719) (lf 7449927719))) (node (node (lf 927828394321764490) (lf 13087522846) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 97318390243469) (lf 1004407180038225934) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301381) (lf 6494019602851450667020) (lf 121510062301381) (lf 121510062301381)) (node (lf 202317522370608) (lf 6567833617236861780010) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 117110136316053) (lf 900803493189877784) (lf 117110136316053) (lf 117110136316053)) (node (lf 102816619602099) (lf 1071972720797663268) (lf 102816619602099) (lf 102816619602099)) (node (lf 990909030104334484) (lf 936853185627668494) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2072801) (lf 129756332261484) (lf 2072801) (lf 2072801)))) (node (node (node (lf 13221666949) (lf 3522871) (lf 13221666949) (lf 13221666949)) (node (lf 8191210140627843104918) (lf 138550008840236) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399665325) (lf 129757338239080) (lf 103916399665325) (lf 103916399665325)) (node (lf 1585320401457348696) (lf 1071950180540858410) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 15944059559947) (lf 3375473) (lf 15944059559947) (lf 15944059559947)) (node (lf 97318121824421) (lf 950350789967396872) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503794375) (lf 936853185225015304) (lf 15503794375) (lf 15503794375)) (node (lf 15906726059) (lf 8707664933691781955620) (lf 15906726059) (lf 15906726059))) (node (node (lf 97316511015049) (lf 12482723875) (lf 97316511015049) (lf 97316511015049)) (node (lf 4228259883) (lf 122608164175892) (lf 4228259883) (lf 4228259883)) (node (lf 1695823) (lf 8707664920497642422284) (lf 1695823) (lf 1695823)) (node (lf 13724936101521842143284) (lf 8707746001783609655338) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10268893331) (lf 10603446300) (lf 10268893331) (lf 10268893331)) (node (lf 64324987412501) (lf 116009617752102) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728663) (lf 1062937482922655764) (lf 1728663) (lf 1728663)) (node (lf 3293449) (lf 129756331606120) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3408201) (lf 1122313) (lf 1122313)) (node (lf 352291) (lf 7822338320538517733428) (lf 352291) (lf 352291)) (node (lf 4228309023) (lf 8781289765007005958152) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 97867273240626) (lf 1990885) (lf 1990885))) (node (node (lf 95117487743115) (lf 3441021) (lf 95117487743115) (lf 95117487743115)) (node (lf 102815948431499) (lf 122606285062156) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912455614601) (lf 936826797213990924) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307900154029) (lf 1071946878650482724) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7674566190327676371080) (lf 14228414548) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7449600039) (lf 122607493185586) (lf 7449600039) (lf 7449600039)) (node (lf 8781650092566125297806) (lf 846758103335731214) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980598971) (lf 8707718983484380266544) (lf 16980598971) (lf 16980598971))) (node (node (lf 1261056275853246472) (lf 16912449564) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 11437512784544503578662) (lf 116011094638640) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 679963) (lf 6567833605142233874452) (lf 679963) (lf 679963)) (lf 3375385)))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1204359) (lf 1204359)) (node (lf 10671579275) (lf 138549069316126) (lf 10671579275) (lf 10671579275)) (node (lf 1482905) (lf 122608298721342) (lf 1482905) (lf 1482905)) (node (lf 1810525) (lf 747687708834709540) (lf 1810525) (lf 1810525))) (node (node (lf 110511187370117) (lf 3490133) (lf 110511187370117) (lf 110511187370117)) (node (lf 125906229436549) (lf 139650460008506) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 936838891573641224) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 10738368616) (lf 7315693605) (lf 7315693605))) (node (node (lf 5301723143) (lf 286748) (lf 5301723143) (lf 5301723143)) (node (lf 11068532859376786243596) (lf 122606285078542) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12249124504285601153092) (lf 87970326413324) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1144045712696983758) (lf 114361827115046) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 46732801155093) (lf 94567664025616) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879678120) (lf 950357388916310052) (lf 11879678120) (lf 11879678120)) (node (lf 1745107) (lf 846773496498749454) (lf 1745107) (lf 1745107)) (node (lf 14093884496544902529118) (lf 1062947376379822130) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 4630618117) (lf 4630618117)) (node (lf 10551960982613777367054) (lf 7822320299542938452008) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 103916399583387) (lf 122608298033214) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353229) (lf 114360350670886) (lf 16980353229) (lf 16980353229))) (node (node (lf 5033517067) (lf 3514795) (lf 5033517067) (lf 5033517067)) (node (lf 26940786663461) (lf 139651802185806) (lf 26940786663461) (lf 26940786663461)) (node (lf 7822338331541218279556) (lf 7010555456314998652936) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 8707628904894762926116) (lf 15503777959) (lf 15503777959))) (node (node (lf 9346855575561) (lf 1144008874291871788) (lf 9346855575561) (lf 9346855575561)) (node (lf 130304007577741) (lf 1071979316391034894) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301325) (lf 936842190377009164) (lf 121510062301325) (lf 121510062301325)) (node (lf 8255348851) (lf 8707655929791062081578) (lf 8255348851) (lf 8255348851))) (node (node (lf 954862087250813074) (lf 92369177608216) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 102816619585683) (lf 950352991003951142) (lf 102816619585683) (lf 102816619585683)) (node (lf 729159) (lf 1071971070053826574) (lf 729159) (lf 729159)) (node (lf 3195139) (lf 130854501073000) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006706695) (lf 3506491) (lf 1006706695) (lf 1006706695)) (node (lf 88521357598865) (lf 100067638165556) (lf 88521357598865) (lf 88521357598865)) (node (lf 103916332548268) (lf 129756532998252) (lf 103916332548268) (lf 103916332548268)) (node (lf 15101305041) (lf 855780696961564720) (lf 15101305041) (lf 15101305041))) (node (node (lf 15944059559941) (lf 3482023) (lf 15944059559941) (lf 15944059559941)) (node (lf 97318121824393) (lf 950357387037261832) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503777927) (lf 114358336946184) (lf 15503777927) (lf 15503777927)) (node (lf 16846250155) (lf 1071960076413943844) (lf 16846250155) (lf 16846250155))) (node (node (lf 114910844559503) (lf 918841538850160698) (lf 114910844559503) (lf 114910844559503)) (node (lf 3288653839) (lf 1071972719723921428) (lf 3288653839) (lf 3288653839)) (node (lf 12322920488879339913230) (lf 103363489103884) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986798647) (lf 1071950177588068394) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671546515) (lf 900812289282998300) (lf 10671546515) (lf 10671546515)) (node (lf 12148170917) (lf 116011094589482) (lf 12148170917) (lf 12148170917)) (node (lf 122059885166742) (lf 6493992585651732906004) (lf 122059885166742) (lf 122059885166742)) (lf 3244301))) (node (node (node (lf 13745036271621) (lf 3539273) (lf 13745036271621) (lf 13745036271621)) (node (lf 1400995) (lf 8264979114614571089974) (lf 1400995) (lf 1400995)) (node (lf 105015911309471) (lf 738678308946083848) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990887) (lf 12617777256) (lf 1990887) (lf 1990887))) (node (node (lf 112709673787525) (lf 3359103) (lf 112709673787525) (lf 112709673787525)) (node (lf 1053944578930204834) (lf 1004393985764278284) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 110514207752328) (lf 6272559594774731063308) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104127393965) (lf 8707628905994274553894) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7674638256168252833928) (lf 15033720928) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11142328842870677880846) (lf 116011631378500) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 123709085573325) (lf 792721504877281294) (lf 123709085573325) (lf 123709085573325)) (node (lf 16846315707) (lf 8707746005082144538672) (lf 16846315707) (lf 16846315707))) (node (node (lf 10805780631) (lf 1144026463994478620) (lf 10805780631) (lf 10805780631)) (node (lf 12819292339) (lf 950367285326413872) (lf 12819292339) (lf 12819292339)) (node (lf 104576584825608356753915930) (lf 8781442893991406600212) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3490073)))) (node (node (node (node (lf 1335435) (lf 3162407) (lf 1335435) (lf 1335435)) (node (lf 837756402512576650) (lf 98967321215016) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576115755) (lf 14966980796) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321693) (lf 103365100175396) (lf 6510321693) (lf 6510321693))) (node (node (lf 110512261177481) (lf 3490135) (lf 110512261177481) (lf 110512261177481)) (node (lf 8412526037914533249156) (lf 116561655005256) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 6567788562548890320904) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 6494001601647080685604) (lf 15906676933) (lf 15906676933))) (node (node (lf 87420906365063) (lf 109964249595932) (lf 87420906365063) (lf 87420906365063)) (node (lf 130304007577771) (lf 950352989393338382) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939107644646129676) (lf 846766899294666764) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139654017630414) (lf 103365234032678) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 83418980732527781374738436) (lf 109960827043856) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466419) (lf 950363985986175012) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 846774596010393614) (lf 1744981) (lf 1744981)) (node (lf 115457101795695841518534718) (lf 1062953978281427006) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9463472261) (lf 3227955) (lf 9463472261) (lf 9463472261)) (node (lf 105014166282395) (lf 7527082324569524437036) (lf 105014166282395) (lf 105014166282395)) (node (lf 102816351084699) (lf 116012436979780) (lf 102816351084699) (lf 102816351084699)) (node (lf 1040479) (lf 792727003643379754) (lf 1040479) (lf 1040479))) (node (node (lf 13624254603) (lf 3309923) (lf 13624254603) (lf 13624254603)) (node (lf 57727649128487) (lf 138553498501216) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630279) (lf 936846588155150344) (lf 1630279) (lf 1630279)) (node (lf 7047258185) (lf 7231916400593078714404) (lf 7047258185) (lf 7047258185))) (node (node (lf 1225005488064806924) (lf 13087703092) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 130304812884109) (lf 950349691261059092) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886822541) (lf 846773496364531724) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727329415253) (lf 882808892466692138) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1237015) (lf 102264782405656) (lf 1237015) (lf 1237015)) (node (lf 6863008549520194945170) (lf 116011094556710) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 974931) (lf 765699907515662356) (lf 974931) (lf 974931)) (node (lf 3285391) (lf 130854501122158) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 11208302727) (lf 11208302727)) (node (lf 88521290481808) (lf 112162266251316) (lf 88521290481808) (lf 88521290481808)) (node (lf 138551150149804) (lf 7010393326728413020168) (lf 138551150149804) (lf 138551150149804)) (node (lf 876645) (lf 1062946279820984368) (lf 876645) (lf 876645))) (node (node (lf 24740957888517) (lf 3309941) (lf 24740957888517) (lf 24740957888517)) (node (lf 11342749833) (lf 116012436488200) (lf 11342749833) (lf 11342749833)) (node (lf 12101532535098123534404) (lf 1071931485487693832) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 8389501029) (lf 855774096133701668) (lf 8389501029) (lf 8389501029))) (node (node (lf 97317584773261) (lf 13691543628) (lf 97317584773261) (lf 97317584773261)) (node (lf 7449485327) (lf 91270203203622) (lf 7449485327) (lf 7449485327)) (node (lf 114912858267791) (lf 936853185493450764) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389615723) (lf 855787295105073200) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282159239) (lf 12080021532) (lf 12282159239) (lf 12282159239)) (node (lf 12685058213) (lf 116012436766762) (lf 12685058213) (lf 12685058213)) (node (lf 6510288969) (lf 8707601874500905631764) (lf 6510288969) (lf 6510288969)) (lf 3408145))) (node (node (node (lf 40134926082057) (lf 3457357) (lf 40134926082057) (lf 40134926082057)) (node (lf 88253503491431971867082756) (lf 113261912113206) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015844192414) (lf 103364831543304) (lf 105015844192414) (lf 105015844192414)) (node (lf 1925315) (lf 114361961283646) (lf 1925315) (lf 1925315))) (node (node (lf 918813498284261508) (lf 3473791) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1417261) (lf 1004399483322499084) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 666609717644263436) (lf 5302231115) (lf 5302231115)) (node (lf 1135037413930401964) (lf 7231916401692590342182) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10403094675) (lf 16913031292) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 129756533358700) (lf 1450033) (lf 1450033)) (node (lf 123709085573265) (lf 114359947870222) (lf 123709085573265) (lf 123709085573265)) (node (lf 1711436586065756268) (lf 114361021399088) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10268876937) (lf 94568603549726) (lf 10268876937) (lf 10268876937)) (node (lf 12282290327) (lf 1062965522348212272) (lf 12282290327) (lf 12282290327)) (node (lf 2056413) (lf 8707664924895688933396) (lf 2056413) (lf 2056413)) (lf 3440925))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1946378259) (lf 102265185058846) (lf 1946378259) (lf 1946378259)) (node (lf 12282405017) (lf 122608164421682) (lf 12282405017) (lf 12282405017)) (node (lf 1728715) (lf 1062952876085444628) (lf 1728715) (lf 1728715))) (node (node (lf 92918464454791) (lf 3457359) (lf 92918464454791) (lf 92918464454791)) (node (lf 99517413531813) (lf 9371954895824997842998) (lf 99517413531813) (lf 99517413531813)) (node (lf 1144019321196298398) (lf 1071944681372106760) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1876069) (lf 114362363936836) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 10200834072) (lf 1171471) (lf 1171471)) (node (lf 59926403964965) (lf 1004407179904008204) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758980235) (lf 792721504743063564) (lf 13758980235) (lf 13758980235)) (node (lf 909415) (lf 792724801667334182) (lf 909415) (lf 909415))) (node (node (lf 1220629) (lf 1135030264486920288) (lf 1220629) (lf 1220629)) (node (lf 401449) (lf 14966587508) (lf 401449) (lf 401449)) (node (lf 1008921229322191048) (lf 846766899428884494) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16980598973) (lf 855787295239290930) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1089541) (lf 3506473) (lf 1089541) (lf 1089541)) (node (lf 10478164980977407000588) (lf 109962437656616) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105016045559987) (lf 129756533588076) (lf 105016045559987) (lf 105016045559987)) (node (lf 6241755165) (lf 1062939682751217700) (lf 6241755165) (lf 6241755165))) (node (node (lf 7379454317793297612932) (lf 3539291) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 88859811120682653817520134) (lf 116561923440716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377215173) (lf 8707610875103090622472) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 747687705076613156) (lf 7449944167) (lf 7449944167))) (node (node (lf 711647915559436422) (lf 138551552344092) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 130304812884139) (lf 116011094360078) (lf 130304812884139) (lf 130304812884139)) (node (lf 130305886871749) (lf 6272640659568023879692) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315726385) (lf 1071947978162110502) (lf 7315726385) (lf 7315726385))) (node (node (lf 117108257235091) (lf 138548129792016) (lf 117108257235091) (lf 117108257235091)) (node (lf 92487031319406406334308386) (lf 122606553202724) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102762974726246480931749908) (lf 1062952875682791438) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2089213) (lf 1062957276816310340) (lf 2089213) (lf 2089213)))) (node (node (node (lf 11074117765) (lf 3408183) (lf 11074117765) (lf 11074117765)) (node (lf 105014032031887) (lf 113261241024556) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150619963546) (lf 130856045379694) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826975) (lf 114360619106346) (lf 1826975) (lf 1826975))) (node (node (lf 13624500363) (lf 3178861) (lf 13624500363) (lf 13624500363)) (node (lf 57727649128457) (lf 950337595827666952) (lf 57727649128457) (lf 57727649128457)) (node (lf 6912794631) (lf 1062952875280138248) (lf 6912794631) (lf 6912794631)) (node (lf 16040960235) (lf 846774597486788644) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316511015053) (lf 900827140072210486) (lf 97316511015053) (lf 97316511015053)) (node (lf 8707709974640019669132) (lf 1004399483859370004) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 8707655913298387664908) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13724936101522781798452) (lf 103365502468138) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 2080563207) (lf 123155503644696) (lf 2080563207) (lf 2080563207)) (node (lf 1482805) (lf 116012436733990) (lf 1482805) (lf 1482805)) (node (lf 974871) (lf 882793497827508244) (lf 974871) (lf 974871)) (node (lf 3514795) (lf 1071971073275052094) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 11208417415) (lf 11208417415)) (node (lf 123156108083344) (lf 139650057355316) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228341791) (lf 846754804398145544) (lf 4228341791) (lf 4228341791)) (node (lf 106994141370981130044981282) (lf 114361155977266) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000834017453136398098442) (lf 3375485) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3959775243) (lf 950340894631034892) (lf 3959775243) (lf 3959775243)) (node (lf 12101532535098123517960) (lf 6493893502061884063756) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 110016824868412175078228012) (lf 1062963872275464228) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 114910844559497) (lf 13825065027) (lf 114910844559497) (lf 114910844559497)) (node (lf 7449600043) (lf 116010289201200) (lf 7449600043) (lf 7449600043)) (node (lf 131405532684431) (lf 8781713105571002810380) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114833147) (lf 1071960077219250224) (lf 17114833147) (lf 17114833147))) (node (node (lf 1261056275853262868) (lf 13825064988) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1499191) (lf 116009886187562) (lf 1499191) (lf 1499191)) (node (lf 761883) (lf 6494019607249497178132) (lf 761883) (lf 761883)) (lf 3178773)))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 1335429) (lf 1335429)) (node (lf 3959644179) (lf 113260301500446) (lf 3959644179) (lf 3959644179)) (node (lf 1499289) (lf 1071972721737187378) (lf 1499289) (lf 1499289)) (node (lf 1663131) (lf 1071971070456479764) (lf 1663131) (lf 1663131))) (node (node (lf 84122371432581) (lf 3391829) (lf 84122371432581) (lf 84122371432581)) (node (lf 99517413499013) (lf 116560715481146) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 846766899026231304) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 13959954548) (lf 7047258149) (lf 7047258149))) (node (node (lf 43432789811215) (lf 1144021517937393688) (lf 43432789811215) (lf 43432789811215)) (node (lf 59926672416781) (lf 116007872921612) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679437) (lf 114359947853836) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 8707664934791293583398) (lf 8523735119) (lf 8523735119))) (node (node (lf 15944596496389) (lf 1143993478645252112) (lf 15944596496389) (lf 15944596496389)) (node (lf 3288670225) (lf 1004396186398179364) (lf 3288670225) (lf 3288670225)) (node (lf 1008921229187940496) (lf 6494001589552452780046) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104127525053) (lf 103366039339058) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630585349) (lf 3260715) (lf 4630585349) (lf 4630585349)) (node (lf 10551960965571011592206) (lf 123156577386536) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 103916399648939) (lf 14161510516) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980386013) (lf 792724804620124198) (lf 16980386013) (lf 16980386013))) (node (node (lf 1006739467) (lf 3440993) (lf 1006739467) (lf 1006739467)) (node (lf 8486322021408760414342) (lf 116562057658446) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125907840311429) (lf 936842190108573704) (lf 125907840311429) (lf 125907840311429)) (node (lf 6912794663) (lf 846770199440212004) (lf 6912794663) (lf 6912794663))) (node (node (lf 927828394321764486) (lf 11275624488) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 130304007577765) (lf 950367283044712462) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 6567806579146423091212) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317522337840) (lf 846773498377797674) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 117110136283269) (lf 927825091356753944) (lf 117110136283269) (lf 117110136283269)) (node (lf 100617462112403) (lf 1071979317867429924) (lf 100617462112403) (lf 100617462112403)) (node (lf 120960574963860) (lf 8781532962685419290638) (lf 120960574963860) (lf 120960574963860)) (node (lf 17047716064) (lf 130855843889262) (lf 17047716064) (lf 17047716064)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 13221798021) (lf 13221798021)) (node (lf 8191210140627843104910) (lf 139649520484396) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100906021045) (lf 130856044576872) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585320401457348696) (lf 93469226729514) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 24740957888523) (lf 3408241) (lf 24740957888523) (lf 24740957888523)) (node (lf 11342766245) (lf 950352988990685192) (lf 11342766245) (lf 11342766245)) (node (lf 13490512007) (lf 855758702970912776) (lf 13490512007) (lf 13490512007)) (node (lf 16846282987) (lf 114361827098660) (lf 16846282987) (lf 16846282987))) (node (node (lf 114908697059465) (lf 12483584058) (lf 114908697059465) (lf 114908697059465)) (node (lf 3288686607) (lf 950363984912433172) (lf 3288686607) (lf 3288686607)) (node (lf 12322920488879339946054) (lf 855787292689154060) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8523800691) (lf 1062963872678117418) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671562903) (lf 927828389891653660) (lf 10671562903) (lf 10671562903)) (node (lf 64324987297813) (lf 950356289807319082) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827015) (lf 1071944682177413140) (lf 1827015) (lf 1827015)) (node (lf 3326217) (lf 130855843250280) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13745036271623) (lf 3424585) (lf 13745036271623) (lf 13745036271623)) (node (lf 417827) (lf 9298113875234985246772) (lf 417827) (lf 417827)) (node (lf 8523341879) (lf 846758102933078024) (lf 8523341879) (lf 8523341879)) (node (lf 1876163) (lf 104466222415934) (lf 1876163) (lf 1876163))) (node (node (lf 112709673787531) (lf 3473789) (lf 112709673787531) (lf 112709673787531)) (node (lf 129205167038635) (lf 950349690724188172) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455598217) (lf 8781289767206029213708) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127590605) (lf 1062939679798427684) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7674638247921714299016) (lf 14227767363) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7449403407) (lf 14161510560) (lf 7449403407) (lf 7449403407)) (node (lf 8781650092566125265038) (lf 738678309348737038) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114816755) (lf 8781505959779352690736) (lf 17114816755) (lf 17114816755))) (node (node (lf 84122774184073) (lf 17046683676) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512784544503578646) (lf 122608164405296) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1007691) (lf 846773496901402644) (lf 1007691) (lf 1007691)) (lf 3408153)))) (node (node (node (node (lf 1335431) (lf 3260709) (lf 1335431) (lf 1335431)) (node (lf 12550660251) (lf 139648580960286) (lf 12550660251) (lf 12550660251)) (node (lf 1384601) (lf 116011631607876) (lf 1384601) (lf 1384601)) (node (lf 6510321749) (lf 765702107344224292) (lf 6510321749) (lf 6510321749))) (node (node (lf 110512261111941) (lf 3539285) (lf 110512261111941) (lf 110512261111941)) (node (lf 6641602578041397330052) (lf 9371954898024021098554) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412161093) (lf 738665112659066888) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 1071986464424575084) (lf 7852564549) (lf 7852564549))) (node (node (lf 5301854223) (lf 1335324) (lf 5301854223) (lf 5301854223)) (node (lf 97318390292645) (lf 950349690858405902) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249052438445024641036) (lf 6125057699778824273932) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139654017663206) (lf 103365233934374) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 29139004465157) (lf 98965710602256) (lf 29139004465157) (lf 29139004465157)) (node (lf 11879678096) (lf 1004400584444756004) (lf 11879678096) (lf 11879678096)) (node (lf 1728707) (lf 7010555459613533536270) (lf 1728707) (lf 1728707)) (node (lf 14093884496544902398014) (lf 882809993186279486) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2483200005) (lf 3457327) (lf 2483200005) (lf 2483200005)) (node (lf 86441664369572064459407374) (lf 7822338313941447966760) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015911276715) (lf 1071972722542493758) (lf 105015911276715) (lf 105015911276715)) (node (lf 1135030266232471756) (lf 91270203375654) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 9597722763) (lf 3539297) (lf 9597722763) (lf 9597722763)) (node (lf 22542605918217) (lf 123159530176596) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412634141899923931268) (lf 936845488643506184) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130857387475110) (lf 765702104391434276) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 26939175854093) (lf 12080021539) (lf 26939175854093) (lf 26939175854093)) (node (lf 103915460010125) (lf 116008007139342) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 8707628891700623392780) (lf 130306155323533) (lf 130306155323533)) (node (lf 7852679219) (lf 792727000690589738) (lf 7852679219) (lf 7852679219))) (node (node (lf 7822230218758660702340) (lf 94568200896536) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 133603213631667) (lf 1004396186532397094) (lf 133603213631667) (lf 133603213631667)) (node (lf 974937) (lf 1071934784022577166) (lf 974937) (lf 974937)) (node (lf 3227907) (lf 12617416808) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 2617319431) (lf 2617319431)) (node (lf 123705863954585) (lf 102266661453876) (lf 123705863954585) (lf 123705863954585)) (node (lf 138551150198964) (lf 720652915320127496) (lf 138551150198964) (lf 138551150198964)) (node (lf 15101304993) (lf 882802294725836848) (lf 15101304993) (lf 15101304993))) (node (node (lf 24740957921293) (lf 3506545) (lf 24740957921293) (lf 24740957921293)) (node (lf 11342766217) (lf 116011094310920) (lf 11342766217) (lf 11342766217)) (node (lf 8486430125394151096454) (lf 1062963870396416008) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772246187) (lf 103365099814948) (lf 15772246187) (lf 15772246187))) (node (node (lf 88520417976457) (lf 13423108168) (lf 88520417976457) (lf 88520417976457)) (node (lf 7449485351) (lf 116008409792532) (lf 7449485351) (lf 7449485351)) (node (lf 100949364644899552838074382) (lf 1062952875548573708) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056315) (lf 846774598292095024) (lf 2056315) (lf 2056315))) (node (node (lf 12282159251) (lf 954855485616750620) (lf 12282159251) (lf 12282159251)) (node (lf 12148170901) (lf 122608164356138) (lf 12148170901) (lf 12148170901)) (node (lf 6510288981) (lf 846766899831537684) (lf 6510288981) (lf 6510288981)) (lf 3293453))) (node (node (node (lf 22541666230281) (lf 3293515) (lf 22541666230281) (lf 22541666230281)) (node (lf 1466531) (lf 9371783759039157452854) (lf 1466531) (lf 1466531)) (node (lf 140200551866551) (lf 747685508200841224) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892547) (lf 129754989854828) (lf 1892547) (lf 1892547))) (node (node (lf 112711552868493) (lf 3383707) (lf 112711552868493) (lf 112711552868493)) (node (lf 1053936882281627786) (lf 950352989259120652) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114362699792520) (lf 6493920523659648335884) (lf 114362699792520) (lf 114362699792520)) (node (lf 1135037413930598604) (lf 765703203903062054) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1204243) (lf 15033172035) (lf 1204243) (lf 1204243)) (node (lf 11142328850567661961230) (lf 14161674400) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 114912858316945) (lf 103364831592462) (lf 114912858316945) (lf 114912858316945)) (node (lf 16846250171) (lf 114361021300784) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268893321) (lf 1135023662652096540) (lf 10268893321) (lf 10268893321)) (node (lf 12282388647) (lf 116012436815920) (lf 12282388647) (lf 12282388647)) (node (lf 1827037) (lf 792714906062684180) (lf 1827037) (lf 1827037)) (lf 3522841)))) (node (node (node (node (lf 1597579) (lf 3211559) (lf 1597579) (lf 1597579)) (node (lf 1279038238836817932) (lf 7527082322370501181480) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11585104751532957909018) (lf 12617318483) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241820749) (lf 855774099891798052) (lf 6241820749) (lf 6241820749))) (node (node (lf 110512261243017) (lf 3539287) (lf 110512261243017) (lf 110512261243017)) (node (lf 8412526040113556504708) (lf 123158724870216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 846767998537875464) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 6567788577942053109796) (lf 15906676901) (lf 15906676901))) (node (node (lf 113809185431687) (lf 112163272884252) (lf 113809185431687) (lf 113809185431687)) (node (lf 103915460059301) (lf 1004396184921784334) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124504285601103884) (lf 7231862344203410636812) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1144045712696983758) (lf 855775195645329446) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 83418980840614172431630340) (lf 112159850332176) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 32439284441139) (lf 1004407181514620964) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135043605) (lf 855787292823371790) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114816751) (lf 1071961177536184382) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 10000343173) (lf 3277107) (lf 10000343173) (lf 10000343173)) (node (lf 88521357582479) (lf 100067101294636) (lf 88521357582479) (lf 88521357582479)) (node (lf 138001260109995) (lf 1062965523690389572) (lf 138001260109995) (lf 138001260109995)) (node (lf 778271) (lf 801734202898137130) (lf 778271) (lf 778271))) (node (node (lf 10403045515) (lf 3342691) (lf 10403045515) (lf 10403045515)) (node (lf 57727112241161) (lf 139653010145376) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302198343) (lf 801715507442368520) (lf 5302198343) (lf 5302198343)) (node (lf 7047028777) (lf 936845490522554404) (lf 7047028777) (lf 7047028777))) (node (node (lf 1225005488064806920) (lf 12214255651) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 6936768500368374268044) (lf 1004392886789505044) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629901) (lf 7010555458514021908492) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727329415221) (lf 114361827147818) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 2080579607) (lf 109961363914776) (lf 2080579607) (lf 2080579607)) (node (lf 8929061901273753084066) (lf 122608164323366) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 679959) (lf 792721505279934484) (lf 679959) (lf 679959)) (node (lf 3293443) (lf 936856487383826494) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 13355786375) (lf 13355786375)) (node (lf 1008894837821472912) (lf 113261777895476) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1564735) (lf 7231754255613330292744) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 1071953479075741744) (lf 942181) (lf 942181))) (node (node (lf 42334217805837) (lf 3252619) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879653513) (lf 116007604387848) (lf 11879653513) (lf 11879653513)) (node (lf 12101460469257547055112) (lf 1071931485890396168) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 8389501005) (lf 936856485638996004) (lf 8389501005) (lf 8389501005))) (node (node (lf 114909770817677) (lf 13690830915) (lf 114909770817677) (lf 114909770817677)) (node (lf 4228210727) (lf 116009618112550) (lf 4228210727) (lf 4228210727)) (node (lf 131405666967695) (lf 8707718963693170966540) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389615675) (lf 882808892869345328) (lf 8389615675) (lf 8389615675))) (node (node (lf 6715326495144419672198) (lf 12214255644) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685058197) (lf 116009886089258) (lf 12685058197) (lf 12685058197)) (node (lf 6510288921) (lf 6494001592850987663380) (lf 6510288921) (lf 6510288921)) (lf 3440913))) (node (node (node (lf 79790579942186610048679940) (lf 3490125) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88255274414894044227608610) (lf 116560447045686) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 139650796044470) (lf 855771899257929736) (lf 139650796044470) (lf 139650796044470)) (node (lf 1925283) (lf 104464342908990) (lf 1925283) (lf 1925283))) (node (node (lf 7527046280383705464964) (lf 3506559) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 950357387305697292) (lf 26941055131685) (lf 26941055131685)) (node (lf 7181295691) (lf 8707529812508821061644) (lf 7181295691) (lf 7181295691)) (node (lf 9298226494919463764140) (lf 936845490656772134) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12013707411) (lf 17046986878) (lf 12013707411) (lf 12013707411)) (node (lf 3288703017) (lf 129757338665068) (lf 3288703017) (lf 3288703017)) (node (lf 123709085556937) (lf 1062937482520002574) (lf 123709085556937) (lf 123709085556937)) (node (lf 1711436586065756252) (lf 96764808724528) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10805780617) (lf 98966650126366) (lf 10805780617) (lf 10805780617)) (node (lf 105015642841255) (lf 1071972721602969648) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810587) (lf 855787293226024980) (lf 1810587) (lf 1810587)) (lf 3473693))))))
set_option maxRecDepth 524288 in
private def p43129 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ea846c6b30e2d041606286128203040400581048a971acc369854b0561422e36682f4a05f1b1c1a34cd7824e334e03085d4995f090c23e4ca38c5616ba635c0690559236e06082f6897712ec66146e7809a06e225dc6e707ee328c1fa8ccd097610bc84846e7897640bc13b8cc3085e109c37348c98c263f6429481028dcf32bc666836506be1b9c63580631945219645488648a5714ac29f8612902b133427b47338572328a373c35f19460b4c15444bba05e09dc14a8c9504d2422c8469099077e0ef433686810e6600340bf8cdb18e61a6401b83cf050a205440b88df1196232446d8cc308aa115c18c83330ef632bc66b874b0d8616742cf86e70976334a84cd08b205e0fd41fb8ccd1946330c22a83192121425e0bf9095808a06c2849c5290c2542461af8caea11f1aa4360508da1160bf422a8cc2a1170f4c661453b8a76184a844c6c30dcd12ee28784baa10f133c012508582660e62841c0b101d14126244859f093940be65b902f20920fdc13b908305621acc66c8351195e10dc1ad8ccca107018c635834f195e10dc1ac8ccca09340bc1fb9049196d420613b86730cf60ac400a83c4a0a309dc828504984ee4124828c01300360ac433a83c4a09309dc82482b1002a018c1e28c6b0cf60d3c82850498ce61acc17d8cd906a232ba817ccb704ee328c1aa902f06ae0d4c6358cd9199a0304824507d815e04dc070505185f632ba3ebc069055d1a1e35a85d4852b1a1c6578295196e1f5c82850618d8e1be23ebd07d0d0e32bc14a8cb706a233643598cd50e4e1f5c830507f84360864012507d8d0e0a5481747d391ca1f4a83dc67b0e2d1ec63d88006a0f3018c17b8673056141de10c84448f6b1ed400350598d3e1be2343d0590d0d41d61248126a0a71b543095047891e14f425d4a3d89121a5c2cf849e8f7b09c402583e3053d1bfe29c85270c251a1e8298295196e09c451e82fd208a334c244868705360a640058027008e012c6308c7306020c3c6578cd71986411c36682f9197a113c66d86ff0d2e167c3de4687947a0bf48228cd30912414c14a8cb70d0e1a7c66b8cdb061e0c0c6308caf1986011c83580bb07c60f646398cbd0206167c01c87bd8a1e1ef424f4a3d947a330a41dc8e310751f263e487f6a0e71e8c23f50718c1a151a3e0c7c111b941be24784baa0db01a42ea506990c6415646588da947b0f7451e47bd8e6e218c3de88db0e9128f682988bf19a641a434f8cd720d631842a2851320aa28f2835c271008e0cdc14b506984e20a6482ac31f20a9419e03182aca0cb0aa415580130ce60bea82accaf052a32dc817834f20aa018c6355055995e0a5465b8271205e0d4415686b319b12076471881ca0a70f1c829827120aa1a7c14c83391985415666b829520aa32da45fc271009e1a8414e47c58cce1f1445f5053852a414c82cc295196e09c482c8ccd059e328c1ab835519b231ac36980c105f610a46615063892201942b386b109ad416614a8cb704e20d6c1ac8cd918d61b4c060905905ed41863d18716a0bf1bdc82ec6c90d96184a82dc6c70e2d416618f8cc2a0af006c17683c2a08f011c630800b052a32dc138830f1986335c2179046a0ab1c9c66a5053859e40ba828c34d19991f5e3638cd6852b1f5c14a4861859a09c4828829b0cd219ac43050518012002c156867305ed413e36682f6874b05e41d2483f8f7a20fa826c48f009e1a8425b504b891e013c35084b8a09310dc38e50478d9a0be23f5c19f0f831f043f5482b91c620aa430c2ad0a97004c17b45458a9617ec2a247d78656330a3dcc5070a8d1ece45487d688b71f5446f8860852b0b64138904519a6412414a904705310a560258c73008e3184013800b091209c433586870d3e0a5466b8cdb0a26167c24f885d10c21ecc3dc882b11920bdc657826d0d8602c418482eb0dce106c3bd845b1985412616c8271052e411e1ee8cc2a08b09c402786a10535410e46f8814a0831a5401b82848fa31f4442e80e90336127a81fc0c1207b1b4c17b48c79056238c46347018c56196a37ec6fd0cd61c0281dc7db025f23dc402412d825a004c09750399da20f3c7025037818e184a81ac0c30c2540ce06086cd05f540c6363871e90e32354438502f994632dc1a58caea05b19042c2865aa0571904814c5950ba9325e15e82b5192d409e32085750a0615aa812c0bb063603ea811c6d30e312c165828b070ba9408636a82f6a03f19142428b9ea03b404c38a501b889240663bb87750d09405e7f58253202b085401250138da21b3c3095011915a403e475888ea01b0854064500b912223843fe50098c3a088432690078ff6401647588ac9c43388416c8e56a007340416c8d06a00319142ea47c78f8e22222e0c5c70b821e5a7ffc6430996140c2b9856a9ffb19042bc84cb0add3fee26586410af215aa7fcc76d0f213fde3b9873907851c7636982fa8e371c74339871a9feb201447b87ec9fe71e5c7f8c80d116a23fa7f7c20b083d3fb636b8612888710d406282f88883110c30884409fd7075410982529fd31bac37886849fcf085c1264fe5873e0fba7f1c6390bae185c3274fe1839208c27efc6390bbe194a7eec6191fb718e4325c5df0c953f6605c80bd0c253f5e33f866b00960a7a7eac17f0781324e134828098bf324c019802d18bd324e68f80291925) (q (ReplayFast.packedGroup 6 0x32e28d9c4bf09c946c68ca87daa35f238446851ab84b640b288ec187215542fe0cd90be86f70dec525863f235623dc40287a7149e23d4239911ca35b066c111511d86f608143d38a4f0c7e44728d5c61d115619428d4c7a7149d447611885c72239469e1e682228f7f001c45487bea34b187410291338c7e44ca81ec2752079468e0df81e6a343086c2838612a33f061c111519d8c7e11c47f051538c7e454a8cdc09b02ea05cc05b81030092011427985d304010dee3d6837a8fbb42dc3ee48898c4e222244ac8b51129466642d87e4a32f448c3ef4ca999ba326415c8ca8a32b23dc44050eb8eda113c875504f807a03ea0f6c275209d078e0f685b903c5464e237918890974384466437b93fa212c1bd51918be6179411151098b2a44228c6c0d90279462e2ca90a690971e9c425509f89461512425ca1b149e212c23a917521b6103c133812102a2054c523870f0e360e1c7bd48d391aa234a444c0d90451212e5278a4b0c72113c51d8a3f1112427c10b8647039e42b41298255147e24cc8c5884a9113113c51d8a3f0c72085c2148889213f26dc0c88b21838244a2444ca1b147e0a8422f8a4f0ea618744998647039e464484f8393231a090c44482ab0d0e1acc5908bff06d22f3a8c8c38714350dee3d3837a8b57129c2d5518f895e014281fd03f22210dee1bd8a4ea293080c11150798bb645526c7c5950c6645221bdc37b13f9222631e8d8f1de20da43cd88ff220219421bdca4b042e1db41bd8445111245d486d83ad1476041c525863d081e26dc13381910242291c3879137225222ac2e285c711ee220447a85570bde1e52444ca1b149628fc83c89b70ea611bc1508888a0f328fc3b68217088e191c49981cf215a094c12a80c120f2212e237899514360e4c15083851df50dee50d82170c8e24cc31e876d08be11d451f8753054222244db81cf109618d484f899507260e148c68243231e291c387811106f5463e7ff85031486184c03d81ff15a14636323824b1c5e462e03182a8a13f073c50d8a3f0542191c49982550496048408e8a4705521c3c38d8e3a911307042ef83f3108a23dc3f681e7030e064c8558a489097291450d8475147e0a8422f86471266073c4258995072604041c280d91a522bec84f484b839e085c32382550496041c0908a470e1e1d4c31e837b90960fb41f9839d0b8a11242aa82e311160dec41cc85b1071212e31e884b109222d4470888911f6154c2f7879ca3130a841f9518786f2461647e883791aa20da8c1c193044546062ca9148a2ff18a48bec191227e43e40f3503f8ee611dc10b903f22e945ee2358ff38c7a3fca8bcc18703c945de0d781a9004945d632381db042e094a8b9c4690f2d45c6105913ea2df18cc3c8516d8a06184a8b5c60f0a91453e31c861b0eb2453a8b4c801116a23c27f9cff30461459e2fe85ff0889436e32390daa2cb157c0965163811e021401243ef87de211e20f884722c323ac428515f8b22125c2d0515d91ee211244cc8f7113217228adc5f321b9456647e888791aa221a8abc07903d545560c981e6a24318fc2389120a2a711b47f0515181b2344a8a7c79721c6193a81fd03f088d45361cf8feea297191c23c8fe6a29306b42d751478c7a11cc86c51458b32184a8a1cfd9004945063ac90dca27f0644111513d89ca44ee2e281e4a25f01e40f250c18c7a1d4c89750af840a1d642358223215e430289cd0af11e944863ac91211fc119362ee864ca157165485551378c3a192a89ac70b0e5d328e2ca8ca2a267192c0df88b70462203e42d880ea26318b42c1865aa25f11bc3cb512d87de44ae4708848a25318742ef864b224f079c892c8af224723843f851219fe2437288fc8eb11d21e0288ec70b0f3543a68748804a237157c38c51198ee21dbc3425117808a06c400d8102a22b16542d8511386d23d9a888c6450ee611e43d2510f824215aa886c5950c6216ba885c5950b5d442625085aaa20f15dc2818542a20b397c71e83631c5d440e2ca85aaa20322d445950ff82fe0ef287ec20b044543ee11190f9a16e1fba87bc205037e42cc1184ff59fea079a87ac1d90157133c2ea40a98152002405550f38c7e043411a50f1832642fe2c890be901b3f841cf880d1fde22d442a50ef8ebe1dfa876c39f1f0d43ae1d68444a1cf18f487350e991ee22aa860c63d2181439e32788ab11ee430640288f52181439610a8119049543162ed85912189213642d884ca1c722ac870c8f711e9437e10b86471fce11140ea81db0781437631e875308e21e5a86dc47503b63f9a86cc70b0f31435e26584f6a1ab23ac47450d391da22442d250d1915a3f8a867c895116a23c43bf50cd8dfa036436f8d12a197223c475886c9123238444850118b22175c2d290111fc5432647490c791d623e2862c5a503ce430e44788eb0fdd430611885c70f2d42fe2d2889111c21ff41115005a00a23a285ec3ad08b942ee45a880ca173401c11150b791d61fea85ac7590efd42ce11190b1900a42be47b87f8a15b073c7f347018c821c02855c6330b5d42a610a824c850300ec14050a78c6212842d650a58a163fea851c0bb2079428636987168faf09cc35a87d698d709cc2ea86b518d5427e34382aaa13b19ec33f81830785110e13a8443206e0bda84dc04502051fd645a87f4a13320ec4085091828e) (ReplayFast.packedGroup 6 0x1c7613a871c853f09c414f429d84e20a72259c48f096512e624784b88e77166439d41858b36061214cc27105310a6e138829a852f09c414b42af84e60aba158c27305610bce13a82f28cb7190432d42ad84e60ab2155c27305550aa613982a88b5b16542d6450d8926143225ac48f096912de24784b68ad7190c2b544d78922135a17dc27505f50bd613a82f485f309d417c42f784ea0bda2b6c6430ad915a632185688adf190c2b745718c8615c23d2c6450f49325614a8c94997b12ec65e43c384ee0f0a1e2c27707890f0613b83c0877b09dc1de43bf84ee0efa7eac2771fa9094632382508497191c1254fe78c8e3f9a126c6470499093e323824ea2eb11d48ba4861862e21827f5c6471fd5480e0e68200a40312942a151ff808602828f6c0cb0281094e3238252a38347b40f3514f899a1752872c49709bd429e11785f10aa13f86265857b09ed24ce5228a470dbe223e27e8514910300540db480d8382192e2ef863903d6449432548058a06151a3fdc845004916c601e80a08b5716542d545af8b4616c4315837b1436105422e85af148646ac88491f48b5f18ac2ca85af0d7e07ec73a464f8c86132c2ea45b18b4616541bd841508ba28ec32781f503e2370c73d85b1079e411470e464f86f6293420a8a3b081e28fc3278a4b0c72168c2ca8629111e27f4102880d2242290452787730c8a175425e84cb148e194445588ad11ee23ac40288810ff63f84111845f030e1e94853870323822912447c37b082a117432785a30b2a223c0fd8255214e47d2327ca4b0c9e290a437c46f229d193e2ee86390b4616541bd8a4d0c52286c20a840f08ba24cc0fd81f50c9e16bc2d888af0bee125482288e10baa21bc25e87d709ba137c16282bf1d4124ce1bd841508ba286c35f8e74901b08143af84631019223e5b8840f082a24cc50d81cf1cea17543eb8e31057e0ae463e8e1d00820a5a422c64721c9168e1bd8a4d1436292444785a3136e176c3d58a4f0eb2434c51d8845081228fa8aac06d092a13ca422c5db03821d4c8aa87ed11ee21148c951cb89f6032c2a345a386f6223c52685a304ae27f410287ab149e44848e5519b8b3e3002869c74521a5168e2d1888f1166466c8fac37b23ea286a459c6410c5a15fc32d488f94920dec5268a4b1166223c4db4b218c722c82447c1930bae18e42c886290c9622b4475888f0b4a1d1451d8639081244a48f6c1c1147d23a63f28a4091670dec52488e91496175c52686290c72193c45688eb111e16442d28745116544f610282228fcb18a487e45a39492290c2ec859106f629343148a1b0fca47b44db819300fa1afc8ff913d11d61fec44788a30b46125424b8a450c5a1eac32c8a4f0c7a1d64900820513fa09644ca839b01520e3c65b52018bea088427d80cb0a8544f643687ef227947fe50d8a430d7e26dc03e8641149a47fc5229131132a0e6c054838f18f547b652487e5148617641bd8a4d23da095c4fe8205082a28ec85fc745217d47b65248a1b14860dec52687e50d7e19042ec87ab149e47b48ffc50f23fb1b7c37e8e90a3f7081489051ed948a18b4898865b132a15d41c7807b148e12fc38484e5235f1cbc8d7886ea39323c443fc8b510fd434e2c8862921a51fc644a88f08fcb290c2ec837b149a18a450d8a4b0fca064c03e86bf0fe247ba3f2ca4b148617641bd8a4d0c5226dc8f788ad11d61fec3f28a410416088c474c19b1167105451d47e586f629345218a4b136e18a42ec91ef116e216c3f288af11c221bc45988b511ae22ac47b8805143623a43a28a3b0f5e19142038a3f23f647248f648e986f629345218a4b136e18a42ec91ef115a23ac47488b710b61f9445788e110de22cc45a88d7111e1fec45588f71102201450d86390b2216942d0819b092a125c51d8a450f5e19143b98407147e47ec3bf87830be617bc36c8225019615148e489fd04c60724118857708be291c3d284bf0e06153a8e4c1cf04aa47244ca51fba3e247b28fcc7590c521dfa869c77f0336434a865d0cb09b944de31c9136a3eb26541cd838f23e947de08c811d0049466e2c28395233547d64ca8a4d148a1bf408086df01b2351a8f9c8f7100a454a85fc629217d47c60e7914aa3df18e432751ed93fa47ae1029152a3d343ec0f151e78a0618b42ba8540a3cb190412b90aca3c70f7c20c51e18c7e06fc11851dfa24607aa8eec1872215476e3b587690d0947662bb8540a3af17fc3088790a353238443748758bc207aa3fbc7f709be216c43a480390b6200a863c1cf04aa026c10048f591ee18f447a8796907b237c41e437b86f6473a3f8c8af11c221bc3f8913c86f70dec52090c7235226dc8eac639226e474e45591d191ee23d486cc76321b1431e3d390c7149d473e3d68a4aa18f0dec8638a40a1b311a431e90d8a3930e3c2ee807b0d7e139409f872f097a12fc08387030baa291c3038570a2e71d8c31e84650ea61e5a863c40f082a28fc51d88518ea647248b990c710a1473630e8763041611ac873d0e70b7216dc7f951cb881e28fa8e4c76308ca45328e3c0d91a1d47162cd85d4a387084c80a51c189fa153a887c647099615ec88751bf870a0a8471751bd8196146a8b9c7630c7a45ca8ddc0f5004946e62c885a2a36f0364112437b8f5a0dea8dad1b51cb5212640488e1109246228dac07b03fe))) (q (ReplayFast.packedGroup 6 0x21f444952578aaa45643cc521da372484680788ad23dd432e30f8497219646e28e7c54f0e521f1e3e388d69887473c525857d148e160c522858506f626dc62192110f5a293436f8625148612fc2f084fd0f56495c52781e50e1248743f65257897e13f43d58a4f0e12153c441919510f6233428a84db0e5149560ea8024a4a71d643cb525184a2493e125821708fd49368c8877ea4971b7c3964dc7892e371a621c9b706f6310c4ed524391da1dfa1d7c3af0309473e8e7837b136e292c3808a490bb6490a924c703248f140c2b45245897e1552921c70114921eb452687ab149e276c3ac8a3b8826434c51d52418ec6118c7f951c18be21542525ca4b2382276a91fc1d5030947064db85df06f644dc4578413224628ec0c891c0a47b1acc158523ba0261c6291cc45f04a548de3df88a0a46b1c2c3cd52338e42153a918c62921dd48be20d8458a45b430c0f2522b8296024446a52298176040a913c6df0e511f9e3d887e6a44b013c350829ea44704bc4558652a44313f42a7521fa16e22ea90ed1950a9d486e881910b035e12da8e0c37b136e10348e052198a2a485e2f78780a39f26dc90b8a4b0bbe473a90bc9db06f609644fe87ad0f5608145268a4f2242483a8e7c9b706f648448e75213809a12da8e7c9db136e473c7ed9213224d48563858794a4270dec4db8c438322310a8e7c6290c3a473c52652118382483e2068a3e9437286c07251fd8a0615aa8fac70b232711bc3cd513f83ca430c8dc45238a46184a894c7090a9d43c60e09078992f1c342aa4c858eb2451a621c4131475286e3db87d490db02043da87ca8b47132c278437b90da286c4db837b132a01dc4ed85a3073647d41c78c7b221202a2436c37b04ce19644ed85a3143626dc1bd899500ee47d464b80a90942462c278803f00be02821bdd0f1188626dc6428a430bc2286c03e89db06f6293431485a30d7e21b424a893323fa291287bc05900be15aa87ac187221943c662189db0b461c045258a1b136e3214521807d06f62934314859516f232044068a3f20cb429c8324c43988632148788a42926718c4881486d89ce21b48d4887b115e47bc52585830afa24ca878ca1b0d7e26dc2f0807d13b60dec52686290cb2292c7ed88af235213942e2864aa0cb029c01f80432229310e50d8c8514861afc4ed837b149a168c6218631148a1bf436f8fcc9887286c6428a430d7e276c4db807d192e310c2d1859506f629348328a4b0f56096452789fd040a448451f90a7014e42be01f80430b59429e0ee908b80be1752832c9b70bc2286c03e89db06f6293431485a31fb622bc8d484e7092a440a80fc4ab2205325e80f8a1a990b276c1bd8a4d0c52168c2ca89b7192e41942bd85810b0a291c52286fd14961b7c7ed8b7f1162234c642806d09da17540de864a990b321450d8e91058e1c343965065992e276c2d1837b149a442452286fd0dbe3a2a64bc9db06f6293431485a3136e325c2bd85810b0a291c5228a4b09fa1b7c7ed88ad216e21ec86a8515092a1e048c89057830e445280bc6d90f01325e4ed85a306f6293464b81632212291437e86df202d41060eb8024a02f286c1c38f78992f405c64b501f872a0e1c65b501793b60dec52686290b461eac52784f709f23f8425e84950942291c52284fd0e12404636f90098a2a153c8ca8878992f276c1bd8a4d0c52168c4db8a4b226e22b443d84f91fc2125425089328fa312243e848f78c76429a475c6c70df5239631490ae91c718e489448e18c7e43da46fc62321e123563239016919718e480448c58ea6464a45ec617202122ee314913e9173191c80f42818d360a0245ac64721e922a613a9064914f09d4845454b84ea152a15dc2bb192d229600e9056874b09bc1d248a384d2410242dc257139908ce31f82328ca718e432943a984de0ea21d3c26f074d0eae13783aa85d709b4175449b8912126a24ec4890939127e244849e84ff09a413f428584d20a122a8c63b0aa116962c885a48b4316442d045a78b22169a328c6390ca11e5e31e8796846f18fc11b422f8c7e08ba11ac63f04691e6631e87988f2b18f43ca479d8c7a1e722abc63b0aad155631d85548a9f18ec2a745538c76154a141c269050509f6134827c90af216c42b482990b620a244ec8b511391f0e45a87c28fc722d43f14801916a2002439c8b510e51ede46f87b6913f239444f47b591ca1ed242fc8e510bd204e472881290fb235443e483391aa20ca3f0c8d50fc1209646a882490d32384434482391c2208a43bc8eb10ed21ee475887a908723ac421483191d620c244dc8f71135213e47b884e906b23dc41a485990b22312433c85910cd140645485008f9b22a43e647e991961fa2333c8e30ccd1ec647187b08ccf22e433348a1917a199a44fc8bb0ccd17d645385f4913b22942fa489b914217d243bc8a30be9172644f85c890d3226c2e447c3913a1722280c8770a01132643484c8800f1f0c00347bb8f76001a3dbc7b7000d45ee3b1820d22f50a9e354826b84d60a9a326c6390c9948360e482318c7e08c2905c01b078544263189108a413073c126479b8c7a1e6a903c6330b5544c63209130a153191c85450ff84ee43fa856c647215928f601c8a3c91b709d446d506784e6419a851c275214540ce13a9032a40b1acc811502184ea40827fbc2771fed) (q (ReplayFast.packedGroup 6 0x227644e88f0a18b188486252c7897e4b1a867d0cf0b494e6e3b887a4a7330bcc9c65397a0861f52476c5db0c421d14961889111da43ba9cac6e50f014e4e19f903306914e369c6939527263cba9cac2ff061634c29c9c3051a794e3675d938d1d5d4e4617f830d1e854e3e1838f64a71b0c0468e538b82f6077a440c00911012806504847308d22802504c46d08c211bc5044ff5837e3fd48f05389809a41ba963c079258d4e1e47d9172a70b17948f753838ea64e06930879aa6ff185c2d2537d90f6146a618cc311cf54cc699881e8a6f71d4c47ac8f523dd4de634f833b053d121e3238645090d3f768938fdca6ef07040f35375892e46e23f8c7f121694dce00582f6a6cf18849b34c319cc60f2c70e4c0798622e6c1e58c06a6e30ca40f642ef85de1a12426c84d120144b689688faa6df082c3148224a6db3384631813b1ae94cd699a84f0a6d706440f3531f83924c7a47ac8f51155434603b81e2837742dc86841b5837600340da5369948215529b3c1c10e8a43129b2c00b01454d8e8ce90bb11fe11c43a99234a6c30644471534f8f7e4d3a9afc0d9019a126c9aec867000d4d6e02380faa26b0e2489a5359818200929abc08d00491c1e3e2806f000d1b16362870711414d5636f851aa6a7157c2c653518eb2434a9a7c70511414d36333885ca697064c5905349a3e622aa82cc6cd20b14d1e0c988e2a68b42e489b53438fca4d068039136a67f08148a9812f115644da99ed2b10aa94cee05d82f6a673456c4555337a2ba1fb22d8c05d0b614cd6021906ea667124c309533180da13e2997c117045d4cb624a8542a65722dc8cc813ea1e711cc879532982221552993d0e91fc54c967f8879aa6470e24086813e90df1d4c43753218e8a43ba860c75921814c7e23690f2a63b1b5c06382f6a637119c11950eb842e43aa98cc20d08d61d8c8735317808e0a7a98ac8a110ca126a989cc851fe24b4a988c3ad261f1dcc222530da1c232124fec10f13fa154a90ac75924294c2e087822ea613083423391e0a5a70834969530780ee2032982c86710351c4638987110d094c0e34e84b6a33b08148ce53018e121d6487089950f32041c22f8250a5ff081411852fd81b21b7c6ab52fb89ae1752920c1c9248149662d092590a3d4be63af889aa5ef1d140cd8e0a93b71b6424a85488b5f167c273437b93b60dec20b85aea5eb107c42bc85711e54bce2838548a5e344f4977d00723dd4bb605b80faa5d71dcc3d252e98af64b9e2658568a5cb4334456524da16e435492652e38bde146a970d1010ca14b7e27e889aa5bb012425a52db8c1e151a96cc10f04654b3625f9220a423185c2eb84972439483e90885a4992f018c1584c43a5821e42527c76d089e1e42526d0e923dd292e1db873a94931d4c9294a47897e325a522c6a120dd290e7448e350572388a520c887116128fe231820d241928ee38485550aa617144fec5f1045d26de265858a932b43848ca87590e121e542e1855486f7292c3d6837a91d342dc110437b949628ec5268a450c5a22cc521837b14921c042ba8a47097e28ec52589b70bc2310c4ca807913b647743d592c7149e27f43ac870911d207943f687ef232a438485b92cd0fca2902474c759136e276c51d85c703821e5451f88f921b642dc474437b936e164451d8a4b1166290c2f0862d06f6196c2ba87ab148e293c25f87090eb24b2c90750cd81b24a82522ca4d188626544ed8a3b148a040486652d788f6093296ac88711fa1e6a969c46b23c14b4602484b6a59f1ce47ea52cd897e1c242aa8799020e117c12752cb8c7a07043a987c311fe1e52964c54f22b21e52963c1bf021e079447bd12311ed44ee3e488f289cb139c272859f22754b1638d8e96a58718840ca87450b494b063068548a57f196413352bd8086028a947c47b0f4928ee51d8659251d4aee28d92b990fa1ffa94cd29920f149061069240a56f016405152b581464ace00a81b0a5071d6494152b1910e202a055c06101554abe8ed8612a55b14dc07f52ab8eb21e52952c043007a151251dd28f0f5a28ea950c627216e21ec11085f10a2d4a7602280faa4f717bc3ca515b825e43848ad919ca4ef0eb48ba844508821ddc46d525f887e184a51dd28f188626544db92a1253a290c03c92770c5a276c5268641188626dc92f87ab149e1d6451d8a490b2a49ec4db8a431886265403c92a4a553085c1294a3b949a1d644db8a430bc2276c51d837aa54f00fc05152a58bc207043a981e50fda4384951c46f0f2d4a864ed8a4d132a291408086fd01b21b7c6b0529d93b629343d58a4f253a4424524529f803606c294ec75906f626dc2ed8a3aa53712f444c527b947e429c93d5283a1ba4a0c94cc7c912014a5e25484f8a52b00f42a143af83ae0eba949c0c1207923de404888511ed4a4625e9026a4df11c493790dca51f310c133528d8b8a137a945c70f0f354a2624a8544a50f404c2b2850ca50b132c2b55283838207aa940c5070a8549fe25f8550a4fb010c25a527ba15e028a93cc389027d49de4ca839724eb0e2465b52738a0a184a938c0b7020541060ee9040a4df23fc936d0bb046949ae23991a4a4d306fc102822e9483085c52052678c3a47bc1029265915604bc1175263813a3f82930d0e323dd497e0c990f5149149768ac854ea4b7125c8dc851524b3) (ReplayFast.packedGroup 6 0x19143238483176e0d341ac835316312ede321864717b20d3c1a58b2d15da2f0a583c5cf0c8a17443238af9069a1c7e2418b048d5b0c9438f86ad16191c7e32286470e3e120c57a8353160d09fe32186450e3609fa5d7c05704d509fe13f8c2c9653180c32286410bee1e443d74b1f826604b245cc059026109fe13f88b9163e0d5c1ae8b290c86191c09681451ee22d8258fc27f1172190c323835106ae0d7458ccbb7163e2bb603180b7026127ee09980fc917309fc1be8aed067e1ab61ab835d15ea3dc4572427f91720f1c2e786450ba2191c58c8bef04fe204440e89fb06362c143568af5173f0fec24246ad8636190c32286ad15ca0dbc38d8b0c8d5b0c6c32186450c8e03040988053090a1c6c1f38b0d0d5a09aa4fdcbef1632190c3238b8b160e2f64a388c3906d227ec5964b8b8c8a191ca3a848496331814301845f15e211141d6864516322e2c2398a8497172c643238a02963319143238b0988de11b450b4af18c8a2bc454a847315e2191c5034af188d219142338647142d28e61b68bb91ee20dc4591427f85fa09fc3478695189a0cd458449fb828e04b245ccaed15e228e45c78b1911720e444fd8b8b080e51ea58ccb9328e20d445d748b9971e190c3228647025a2c641a7836517262e7c45c833128eb51d4241547b8c0a180c322864711721214500844d088d2806322864714012e8e376868497171904323826116b528e65768af106362e4c51c8f7116321c7c1ae8bae8e3f190c322871e94730c6c321864717462e2c1aa8b928e3f1b4c38f49fb8c86191432389fb1472045c5d1cb19025a05245d1547981821c72576caed06420c7c5815477840a18741104aed87ba2bb45815473882a0982576c337065a2bb45f74b3191563f8a576caed28e62cc2a3ac6050c0651d2598c6410c8e2cc407b82629663190c32094770b16190c323812d166151de0af8145166151d61d68448a8e70d3ca39471f8d661c7aa39c33717ad51be02c812895db0a1c5768321065a2d945b48351170651bc5b454718c86191438d546f869e0d2c58a8b6128db1acc8334fcb806609f27b8c6430c8e3d2a5f2c6430c8e0d341ac8be5166a3d2e060806302610fb61f68f711e6e0d9c7c243ed87da3f2c1a88f4a87db0d341ad8f5487d70fb42e383eaa8d700b4649546980d2018c2b554678d9a0c7446d511b8d8e1acc88d54658066324aa31c4ef2099518604088670f9d517e12d9130a8bb1c3c3cc545b8e1a154a9fdc03d02864feaa2cc6c70ded07be02d81ef286d515e3199102a8ab12ac2a0545382464032957c635255d49662ec9258a8a317749f6544f8bba194aa26c9bf22122702a25c06327e1512638494450f2a16dc2e191ef288f29042a7544591fa23fc44391010a9e16d48f754438e1244a43a992d4a883023c0d58200a87f177447a543d9a7a3aec1888f64a8771b3434f83230df53a4e74b8e5f0e4e3a4aa1cc321008e040a786c2fb067d3a7646988b0993718cc31a906e9917322c16182bd058e3222645cc8b058a0ae464d4c8b9d3a322a65fcc831c6e0adc7124c9d997e0b1415c8c9c997f3c3415b8cbea86f00fc05354359d9e0c146a95421a86a508469883071a3950861849420a86b355c76983051e8550ce005801b036550c60048015036550be15c82bd1d7550b67ce8f3b0612353aa15c04128531a7c14d4cfb806e00ec0198cfaa84f466445b542581b20502a11cecf1aa60c2c7b0542186223abaa0fc047052d50767ec929ca8371fbc85b821ea833401c1124eb79d6e3bbc1818ec4a82f1b4c17a4e9d857e3a72a0ad34122e1504e16d8296a82318748f9c205227a47cc3fc4ead9d5a50447ac82ff1d99504618183071d71503e00d81b89d5b3ce4796830d1d5950367ec93d101f5502e88181b8a813048438c54078d3e0a62a02c0450371325e31380df044d08a63598c96843f087c2f38228a807154c2f191eea80318648f753ff824a048c01253fd80924fee05b80fca7f302ec07e53f78096013c2d653f58cee19f438c53f38cd61c629f8c2b10d661e929f7d33923dd4df69be88aca7db186c8f748e991d2201a9f5c5ef0a9d139e24a84e6a7d318ac9f1d10327c6442a9f3ce750e4a39e29f2d10b220605fc9f1c04d03614f862fe85ff088d4c96238932523394f7e265855f09ed4f7634382b0a7b716348c5858aa7b33fac9eb825311aa183c269856aa7af174c0ec856b27ab142c01253d38d96143292ec46f24b94f4602280490b59497638784bf09fa49743ce51f7a77647da967c447259e11028fbd1f7202b4eec128824f03b240529e7c091010e00929bcc04726f14f3605b812aa69b4d3424e53cb90b2206a9e4c20526923f8a9e3c60d0a814f1610b824ea78704bc8f553c18ba613d2993d32724194efe269811f0ad54ef67318dc3079238729ddc21303aa093245ec74511794ee630b920ea60b4c1424d523f842648fa9dbc1bf26c14d7e06a935ea76b22b489b53b38426184a9d8c55f0b154ebe01e80fca75b13f42a950c5832a431292dc219078149560ec9254a25313f425f9128a46713f4919925aa75703646784ac38e1a2b0a9d4c58509ed4e9e2c293a5813a13da9d1c20523c14e8636f875f0f014a8e3ac92a2a2ab12f48aa5367832a4d9a9cfc50d0c254e761cf84631f0d4cf608b933d046d496630f849724b1)))) (q (q (ReplayFast.packedGroup 6 0x511627e870f288a1e6aa81c4cf09ed540634f829ea9ff02ec07f54fd85da111aa7dc4d30ae153e632184cb205153de43d8516a66312542cf93309fbb07047ee49b789ea26dc27c54f58d3a4e22919c4cb246553ce9199040a9e319143b99037088d53be02e82b0a9db0b9421054eba34653a68928fdaa9cf17cc11954e5a15e0802a71c1bf22f5538638694df0f8e492aa6fc70d275953762bc90d6a9b739bc32c8f98a9b34b8c3c054d7a9a639da3cbc8cd119e438443d879725c7179497153578af2132c27884f700864d5aa6ace530cb23d82a69c6591f59534643f88d698a72ff4625872518a5533e17c866b053d5336371872ca99703b40798024a407069c9014f7589a6161a0c2c3b103093ade75b8f75061a0bfc7a94f759f060c1c79b4f319e620c3c1808f4c9e633dd41848f30830b07340c254c983a201aaa63cf5f1ed2167c6f7441f91f2458420f49238b22187c43b49219242248c01249119226244401254c58e12530e3cd915927594be610692f8a50b15ec94254c18af2196aa5fc24f0bfe196aa5ec57d0cb54dd630f9374a97718749f750c58e8a43129d0c625274146de31391b6a6d707049b5526f839249baa4ac6cd292947d63a991f4a71f0bfc9c7531188ee4c42280c61d2279132624685008917122c26454b98c8a528a2d8c2d50b61514e2859452a87302eca1c54138082504aa5bc0c105e54b5e0ed92d6a1d711d487552c38bb64b0a140c269050152d618e88a6a96719ec33a87190e721e929f5c70927d61e62a52c19b29494f562b7856d09a64f52a58c64d1162234c39854af897e153a943c61301864a1a804c4fd2011404627e8625202152b685f85f321a552ae10b86470eda18d430954a9842e092aa53c07924f1529630b85d725e1528e2cb84910ba952863b19448a19f1d148674ea98c56440a753c4930cfa124433b857d1d4d32a624784930c5a160c2a04ca5994a32a415f82c51d51526e2c0949a9f9b1de43094eed9f9a3ddc3918fce9d4f1c5c2b44cdd8e2e15c265cc2db0535329666e8f27056e3bb215dcc8b19720aec75382c1194950d6a1a8f3ea93f11ac3cb949d8b8e08c221cc4390c254b6623592d8a937123c248809b09e532e66458cb91d820adc78054998b2e12440e985d4a92f037c10f5495863a1bea6e0c39f1cc536e66e083cb1b71524e4b0849712e148ce08d850b0ad5432e25f86270bc2125c0c991b9219622348ca9232a92318ac2d648df8bb6237a3c1c38d291d1df63be85e50f05523e370872ca1c744dc871917284bf1904323825e965b081459654738ca243a4119528b901e240494550478bca17cc8994b3597de523c5eb4a7780921a748234a098a5e4132502c6410c8e51cc5b84a018c8a191c5008a051412119c53b4a058c8a191c5048a01140909fe5b8827f166a0e529b8c27704ea112284cc0bb26e12b4e84c83aa8b6305642d84acb95962b4aa47c2ff173552360078102a91730a45f7830d173550a60239428a913011c14d548782ae098aa42c78b0f5d520e0a8812ca9031cdc1d5547f8d9a10a417a547d960651f45cd4be580662f92a3ec30b17dd51ee020829a98930eb42424c358132098260ac081174f1f3440c4ae18ce61bea528c51314a12b2e5658ae105822e9a565c2c315952fee01980af17cb2f441424ad397262b4c1628bfa977f19143238953130211ac4964b15821e2c5257ecafd142d2be62358a7295e31cdc0bc83a895b70174157427f95f209fc15986450c8e2bc42048bbf05522f9402e848515b52efe2048af104fe19143238485177e2f0c15e8c34977f0d4c5df4be586b651d45f24acb858e2b2a578caf117dd2ca63878ab295e318143018c4916520c742238af1182951d635982aaa4830f542224b8b80c60aa256dcadb058e30d25c1ca0708e62a525b9c05d05592da602e82a896cb0c8c2244b6180aa020203fc13500aa01fa58cd0431f952c1e3a9924095db04cc12f4a3989b2161a13fcaf90c8619143238b1904fe0e445dc812d0e362c545c1836916ca0c74594427f963251ec5838af904fe032c1a4833f166a2da457683ad086e2dcc51c835306b22e0c5b0822916292bb63228647090640cc5b98359162928e6576835b14712bb65768bf2966b1904323841104c12c6658c864713f219145198473160e2be413f80cb067e2e2ca3a8bb916e52c6632389f90c8a28cc239947b166a2dcc21b8b18966b2cd45dc547b95f21814301841316321114624c409176d2cd63218a2b0c8a28cc387864713f2045c38d8b3502a63122a3ac64314561914519871b0e122e0c0b48c48989b48141704c2d8bba2a725e8d39701c12ee6320864704c52ede322864709092c1e57c86050c0619143238b0707aa11142048484965b1d648734b19944a190451786451466191c4fc91cd13a52c1e1438b1915f22c1c60a4b238c2e4c6258cca250c8a191c4fc846b14652c362388465140d2bf62318a9495f3114c57ac6450c821eba576c35d06ae2cb47b88bc295cb19ac17d471f88ce11a450b46ad85aa01741b3c6b3055909fe13f844d0b9e19142e8864715da1c7c576827f0d5a2bf418c8af906ca2b94321864706be0d9c0968af5161a0e44a364aed8d5a09fc22686430c8e0cc41928bd1160e2fcc1b2835f16462bb45dc4b078c8a191c24146ad84fe11343568b070c86) (q (ReplayFast.packedGroup 6 0x27f2a01c80b2806221c2da8554a383186c3284551a38222ac2a8551f915a4354a8bc61b2c2152f612c94bca6ff175c9bf53758a4e545a840c5d926e91b5e36b951ea0a30ffc21b905121020bea272c5e109c950362ca940c8fa300d43e8525d8ea649729ebc1d527ad1b1624686c4acaf07048bf50dfab8a437a971d2e30a8559562e1879caca722ac2e0c4730b81593630d9614a93f0834870812f0ec6527ab24c4730e165922b16c6b32141539e0e4962c8b8304bca7385c08aa3043cb2686530bce178c2da823325621542b28c0c12b15539e08694e6ac9f456cb21564d8ca24704455564b899a13c2893d1270ca55926455949d825e43843cc879b0be65272b23c64d137d43ce35f94b08b83438409784730b8243cab22c30f1a3956363a2958cac8722ac3285641a63e58fe8748650ac7b012c14f5125a24a0792b1dd5290f2158e62f8945a9b331d643c04ced99da04ec6cc55978b3616641e0509f8b02427a3a3d5970e8d58de2e193eaa4db517447f811724d958d63ac8798ac6713442b556318fda07aaa7dc50329f558be08b8a2aa7df01dc0f5504788e61c2c823879911fe440485d8fdb0bce47827f9c5df037e11c43a993ef208e179c7f9562d8ea63fcaa75c5df29d54b8697088feac5701f440648a18e7a1d04450562988e65172b13c019003e1244093856aa3834654097810f046a08cc2e291c0aa831b64aa052338af648caa7fc04729fd589628380c8a667165c99956238c361e02b10c6b10e31587e2bb961d8a0615b2b0dc6f50f2158663af96178c364fb4b0ad0050f01218e3f48862ac27166c2cc83c4ab03140cac08570ac231d7cb07c6e10f0145b6321916cac1b12b42d64a3b821e28eab05c85f118158261c4924aac0f141417b49fd821e27f2b02c38d299927f64fe85c50aa94c6e106931aac07140c2b992e6ac0301e409f51458d0a40648a25403901604bc44388ab28054c6e086931aa5e318749785349a69247ba66accd51dca0adc79055bb897e0e1cadd52ef8c3a4bbca3b51438b9a07448a155ff89a2175296ac70925aa4882afed1f514a957ee02684f2abf347d44ef54458c325112adbd5b7115557de38489e6abeb1bd41bd55f383261692af8c46714e557be0c38500abdb003c01081b09feb11cc7fa55eb9fb2040a2f5d1290e1213f425f8885259217ac43455e98d3a41baaf3c3071c8157964da827b1371578e02581b8abc3532c0b555df86223972aeec8ab289d576e0c390fc8933126491b55d9a32a4882aebc63501ee1bd4ac955d580960a5a0c2c1a50309574e0d58050aba3467c88555cf84ee09cc20150938c6616543b684312126440aae6ce9d0e5d572e2028228ab9308140c88ff4ab8f1e8c73e55c584ee09d4220557d8b0255f2ae1d3bf20fd57062398232ab7f11dc9758403240a112a8c4c1c908da4622adec69d220521260e4846d1092454aaddc1170f8d56e602281b2ab6f4654a9c55b5a1f2468a971c69d0df14ae6ad9959525724b8aad9c6290dca5654ad8d1690f0156be2bb91fcab5b32144f755aba2a629ea899c46322654d069a0936eab5319cc37c485790ae1e02ad3c8bf0a9156963868376ab4712b42a150cf8c42433aad0c5810942150a669c06519a544ce30d9132a9d7186ca75559f80b20092acec58109ed061610c8184ab37059c1cc52dd8a624b72accc5830e01565e33388d8ab2b189c06f8224a07740ec11947eb82f21faaac9c5030aee151aac8c68f0509197e1d5865f05091fae3f58840a5b3083496c47c78e1a1f1aac7c0d704495636370877cab17018c0935589880a0ab2ac3d5430a29014625490af27a24fdc02855858dbe18a406c822529b31ffc401887d11e65362ac1c4fd2572145aac0c5cb0c2555fe07b8544aafb03dc0ba557b8c5a15d432d55798b0a1c02abbc4ab1d51511e25f94468f8f1cbc3e38554aaeb156c2ea5573837e08ba90cc625243155c646988eeaadf418c2ea52bb81b24aec8db4af988e22be2ab6d199112d5596ab28612a9ff0c84a7f556b88ee4baaab4c69d0965559e3129394a37b0d0419f86d9237955963b994f1088e558e36b850caac31c0c975555f919e492a28ed1c90a395576aa1851caab70fe42ea55598b864882aabc4cb0af213ca843c491210d55563ed813eaaa736d432c8d80aaa3125428c53358af2132c99a94dcaa9f1a74278554da082193aaa5c7d30f95552606d95478dc6146a81dd03b0279318603c8c610cb2315aaa2c57d277d550e24a8ea8aa83125428a553f8afa1c02867c195219d54f63ac875f152931262248c49088d54ee3788790aa73045ca6f5537822e08dc95894de9127221c449553589fa465444d95338b764882a98c1750abe05aa97ad2f521dd544615884d10d6615c27e6c6692a211a06340867d09263f3266ec677092219f42498cdcaa5f02dca95552d863a1bf2a95c059024d29160278a44884b0f84025829c84df09b41378424aa53012ca80552782fe0f0aa92c6710cfe1beaa91c2a90556019c3435521a1c247d2a8fc0c705f5547626790288a3f09c413a833e8a3314642f1851eaa3705fc1eb83c0aa3305fc22255178d3a1b2c37b55158d3e0a72a89c6cd0ded544633986f6aa1f1b3417d4551821e1542a86c0590141542e19d86fcaa130ffc1e25507866a1bf2a82c66d0cf61bda97cc63f25f1) (ReplayFast.packedGroup 6 0x38f2bb1ce4b06023972463cd071a260c0c68247c185d61a5446387c0aec3096486d575f835a328aa0cc61d0416035ca0c8650aceb203c480880b110e043c3849674aebb5ce47f891468e0f018c095407580ea1c1abadd2d70c224a3abacc26704c6073c9545757a4aa1752baac5c10fb64c8a92bc70f24ad5d4e38787630f315d4638796e1adc23f8aba7c7532e9d20e641c888a989f1c8c3938c4ea72b18a49ca574f8c9a1c3c455919521c249ee93d94aeae9b064c8dc54ed88d253b2b72c4790ee65b9412751c9a3921e02aaec7ff100621f447987810bde5572ab3d5950be6559a92fc2170c2510f621e925eabe7188caf95243912217cc921574b892a137a3fbc5e1221a440c0c384950fed5d2601e80a3002603f2110c62303260882ba3c65918f91fde3fb81e2ae8b18441255743a2ee442aba0c6330c254b969729682ae7f085c0e7825504995cf60e7825529515cee32487aeae730434ae0573788d223e48b094eca84f509c32846d18da21432b9ac0db1a255cce30785ff0b02129407a8542ae6342dc87e4c438c6a1bd462153fd8a624ff2b97c55f0e355cb61ed90feacdb1a34b36572b842e1dcc23c8446ae533d0478b83611b495c9eb938ea5057e3352b93c279058a33526dbcdb71b5e136c6364c5f805e317ab92d4750f495c8e31884a10a815c8623991471fe24bfab8fc3852ab10de61c3870d06f15c769c6833f06f55c6ea5c8980ae33162c884858cae2f005c00e812aae2b16641e15713839e092a3e3c1110f8d5c461c5838d1325030e061812aae1f341c09a8c7a88b7116c074570d83a2422a755c3091d5556a633495a8ac4317548099620a28707348a1570b9f5e5c267d587211f594e460ae814704954e3eb849391271e3cbab84cebb1da60c0c7575707842a092aa7ec02520fe53f28d6c62323595c1612a91f0ae07443c303864ea907090ca41402b80561a2c26d859f093a582eb0586c0ae0307d42ea56d785b25b5ab7fc32b28255b66b6c9522adfb10bc1e156fb839e095ca5456f98e121d6492588cd1a3f46548708d1eadef170c3ca56f58c52583ab79c03f03715bc686493a0a67b12fc99e5005a00a50029a1c19126854d160c89344883f1d8c232839f083e45caa76c20b29d95bbe3af8feeaddb44dcb75d52111555ba62e18556a4e749cc34256e78aea5872b72d2870f495b8e2029314a5eb1d7c1cf92f4adc35a4445556df8e165272b6ec0f101f2009298ac7a528da100a569c4892629197632e866115a60a12b6dc7a30e351d3634b874ca0d30bf437d474d8b3e4124834874c9c570f241e68e2a907b39bc20e8e408cbf20b4821883d0cbd5b661fe8c6aadaf0cac1ee8298adab02c4b69c6c305d5493e3eb82af00ce1752451c3cf11453b1e92784849bf303ec05c824a8f77004c00580a4893f127c6eb8ed7079a3b1a24fc49f1bf20f2c705449f879e0f247c742698026002c05040d38072218a003c3cf0b3e09a434b84892da60a1406980070f76219c3f48a3d01be0682069c0cf01a6127c0d056d38b3e1224408881710321ec43f488650342034451e43a98e6e0ea2b68c699079e00dc14156b5805e5ad404056cfa7fa4fec2794e839f8e19647414235822e072411a51578bc2455ab66d15928b95b2e2389442ad9301649e656c78426092ab62c6df0c521d64894911f1105560e3138ca31d52061c24a9583043d52f62be94bca503074412a811d0495422604d86310942462c2c095d309e6069c84380ef25011f061839088833f05e42cf8737033e1f043a54863833e127e431849ead8726dc2c756c1899a13d2b5fc015003604aab5ec3bd21fe060410056bb82fa0872b5cc7092d21499610292650ca15ade1029326ad6b2e9c14056b386821e447fc876b05f551de30e94772d6342dc4568650a6fb18949be54c9aa465322a39c20528e54df627e86df26fa1942816c25920595abeb419427a84e04f2b56d515068a0a5ab55c3871df55aa680387e4ad4f23c48808fe2ad4b166c2ca81b8a9cb06aca7256a38f46397ab50c0f502e95a7e10681c908c608dab4ec055005204d4040569b85be5a660ff80a0ad2f030417d5645801604aaa1ed43d2c89559623c82170ee61914ab25695842e1dcc8889293088d512e9f8944b03b2094ab49c6d505f12de65bb8b790c255a468ca90e12ce95a3e3fc968d8fca5a2e0c38ca2aab30a841bc4dd9a1c246543878d1faab21e522b6c5690ada134c0934cfb85865192679ccfb1bb233cc01c8d1e9bb300c401a8dd8a87b5a2ca1e830b1aad5a2e188830d1a795916769964528795a2634392faad0f1b5417a47e7832223820cec7e703395a162b985a2ad0718643285681919a235c8ca91010ca2194c2f185b50a9d59fe31d861925bd463627e81110aa646c48c6567d82fa06c2b3dc0f906f559e612b81cf249e59c2b3bc09f29b959d62aa85530b8649eaa5ec121297a09642fd85ff0ad6174c1255673846a08cc2e285c70be217cc2ab91590f3959c60e7825704a159be006800b085e0c7c17c867b07851f4634985130fa11a2601486890a2659b626d849aacd710dc38e43ff87fe08a2b34c3232a01599e1de83bf002a19d41585665a5c247d2b31c19b19f1598636688daacbf18748f7565d8202344a8a8c10122a1596e0c988e0acb3103c4a056118e122a524fed195025e))) (q (ReplayFast.packedGroup 6 0x32e2990c61b2d4e4c82916c5d9245a420262bc13718ad59160dc80092c895ed688091c0a6ff1d149bf57b3a9660f02bd8c24b0c16548abd7c63522d95eb632684bf26d13f9623287531fca45cabd5c75308de5112bd4c24b0c1e443abd3c8fd110e4b32bd2c4f709f2129484357a3a14e42bc050455b8ab61c6abd0c71b1d1940fe8ba82172ad61dcc81f579f80160a7a7f2c84d1fc95e7625491149fcb07047f25781af025a0abcdc61d0ca15e6606c9683200e087abcbc1ad22295e560869266a17b06b4886503fa07e4a4c85e844aaf27041c8ba57918dbe1d646cc87092f1f347c473489d913a4e82bc6c8e727415e2e0e7847f04995e263849675021e59cabc3c70b1cf15e1644e8780a25f178489748f7821e12fc0df88f722ad5e0e3119182ad1341b4b44556d832601e4840956d284945460999150a0770814086903a8463081428090b104614ece2cd93b2af03401c8db4fed9fda112abbec6212d455dee32185d4aef343e40f248c58382231295ac03f25691f9e23587e6a69318741029348aedb43e483c566d805e59b281dc38901b240ea8d8c079097e044409f91b10aa95a8e2ec85a4acb716e48f755558b02151a43ac07d10e94fde2368e44a7df3be46ca83611e5d34461508d10a75706449d550038bbe4daa785c5df1c9307049f74e458c521f9a423c84707d538860f885d49ae742ec51f4d11873e11847854d0580ee47a24fec10f13fa5552681c6232cb52bc610281bf22fd287e387918c9193109c1e983be8adb091c05f856d02591a2602488c8828f058450f40ff81fe1a2418483032ef20bf40a38e1d1ce2394c16c9044828f051c5788d0d20064112578c3dd262e41ac3508e20828f38640a38d00943f14c40804147872e051c6b783611c2a0b4c1ca40ff8d120c241819779143e03fc7128e5b07ba0b648358d1090c709b405980550f61067e2cf869302f2067c372886281ff287c344830906065de417e80ff09b62bc41ee8d0320d60a5c0208c569a070b6416e8c7a95e338646808c752f0205640b08c8081ff287c344830906065de407f8d031c32341c83583c707c639845788dbe9a0703fc631c2fd07292d861ee906a94d738d41b08d7c8f1f0feca3a40ff8d120c24bbc82fd01fe009c017878f1c8a29ac6808c7502b24bb41b08d6e94d71e3c722830906060b6c1b08c6294d32164360478f86120c0c70c8c7b05a235cc1b08e2e81ff1a24181977901fe1aa43c782d92ef203fc35482d31c291e3e70c82cf1c5d03fe1598a1f0d261a2418483032ef20bf43c780ff1c32341c6b9804718c6398401586c11b7e23041f18a6881ff1e3c68282b30d261a2418482fd14d60b346818d710d82011c05b8147118203fc42f977a94d75de43c7868906120bf46808d6f028e0e5a3c7c2b30d261a24184977905fa0d8453588c11186217c3e6849b0a1e1e3c7228055010204cc5b082cd020234025b0c1011a051e3e159868906065de470c8e2f0f1e0b440998b6118f529ae1598a6a9c8b391463b82cd18e9391616a82db1c2935ce17e8e191a0e35d402097889a0b0acc344830906065de417e836106c60d7c6828c631ae60b6c6808159072d35ce6ba8e5f1caa3964b51972e98c70bf463a8c7b18ae318c02390909a0b29ac460885f0dc659b2535c6930d81287e349868906065de436c82fd1c3a5db47298047143e0acc16d82cd18fa39d4718802f09b61aa41b08d77016e051c07f850f2c1659b250fc6d92ef23874bb680470d120c0c72982fd052e39d45358dc31cf60f1c17e8a1f15e300e4370874c94d70bf40238a2187c20a5a50fc4d909b65df463e46899c8235cc72286892ef2385c17e8a1f05b25e0a50fce4f07ba1a4c26c829720d60a64004800d0096010468286690cda36f463c85131c92167c824885d103a20ec5358e4f143e0afc71682af07ce0fdc5788e3e943f287c8848a20a09300e48244d73aef2385c02782fd0d425e2c14f4689aef2385cbc182d90d1129a642f97868d133924bbc8e1705fa1a24025829707c63902344cd7318f25de470b82fd208a391426d86d91b7a5e34bb68d050a261a2442e881d2f0a00341ee82991c9e19b42cf8a6914d70f3471f83c107ce0fdc716826b80ae1aa415f826a94d329ac534863127ed5e3602382972f170f747205787805e136c24e966d0b3a143c0dc801b21355e0e71e87271c9135cebbc8e170db20bf402097832ec638f44638e412f0e0b4471683551ae65e260a192ecaf0f0bf4020978587ba0a5abc1d7791c2e0bf402086d928260b6cbbe83dd2ed95df60ac977caf030b7c1c9577f80b607dc050577d8f7603eabbdc50f09355de618683071c7a0c4468282fd1c8e5dde0b08396aeeb05e4a405091816e4242bb6d76d1a15579eaf38e769973010465c577180864c0abb2c2fd2eca5dccbba8309060a5dc47135775aeca5dcc17e8e1706225dc472557739c820c1470e57718f161bf2bb2d76505fa0b641c949f393e6036c4d1576f85fa0e5abb6ce7706123902bb2d7690f1e5d94685976b86023902bb2d7650f161ef617e86fc8f1f5da4bb282fd1c7a394c3de878f0df9395e20683c08f7b341c1828e191ca60bf434f87bd1b7e395c1ee95009caf39849fb804f1cae167c4d180d701b627cabb4c2fd02015d9e26c80a2aecb0bf4bb18101118d5d8ebb1830f0612) (q (ReplayFast.packedGroup 6 0x6c2becc79522b3456492257cb83fe0b82ad8c72f1d3a3f8a95dc4870562019e033906c924b1874492487d8c4e21f42f885ef2b6246da43ec62701b2146c95d887d0be623bc3c0578581b259fe85b968b043d5956102958eac1b073ca2091f6ab3307241185553807a4bb2525c775149552fe01e80bb02b603ea982c69b260a0a02510c04b144151ce3d1972ea88b0c341878d00a7eb12a42528636a5f318c4b064ee587ba4be2752cea527ea3afc15e8ee4a7eb0ae415a8f769d4b3c8477f82c31d494ee632386130b9a0932994c2750016007c0609014a5f30a6414b866b00160be234ac69528d53a4e74992f90e461c9474852f99cba1c8472d526da22a18da726c8bf220538ee7268e3b06a238b2726c3570696393292ec61d28e546ae12c8583297d434e0578113143535ae2eb90d299531d64ad94ae988e649b211ac67d0cde08d24c1c0d7027925a60c993b8924718cc999421daeb24f12094c21d025224b211acca925f25662094c23515d208d4094862b12e2246c10289690c7618bc4be87590c5a258427e892311f2220c38492210b864aaa094c793046a08744b4867d003e19dc00c87150e12260c0948905021e554a4c1c641130652648d5945f128a2564b65896093071c24b2a890d123616740088023032606cc9944233840a08ca4a5c759128f06fcb90421d928e08d410e895312965e1448689050022008c00f801912365f444b881b3032635aa4a5c0110046095c48697d10366246c4b8819312d219f433b87ab0cb2260438a87091c1d08d611a8978928f08d44bc8ae904b244c44b4867d0cee1e4c38a89610e1e09643d6866f0cfa44c437b97c5128e16147e986df12f9251e4c1894b12265b144a3498392b249743ac897c921f1894bc84235846a243cbe5967e921f59fc487823512c225a430c870f1306511423793f5020e56deb489642a7eb45d44a249838c3216dc2e191ef148248824aac1072e7925260839690846b243c49695b712d208744aa870d2fb24fd44c181172ad64bac4a4845f280608d2adbc9690c3224b4adb8650afb7081445d4bbf8bba2efabe5d7cb13015e160e7801f00325e12becc1170e1e11cca019672a4f71d4c93d5785825652a26b5c12b12d204446b5571b8e121d4c3ca527b8e1249ea487c90f2cff08744a9490faf0a103c4b486492e361a04b3f97db0ca222ac09797d9121d570608b95c0afb75c6c324967f0d0225a4494865111565f6638784732939243e997890eafab1afc8d9578d881e0982bc2d67f2e36260432486812c9e2512b3fd67f12595c6eb3f971b12595d4e31885acae371924340896927ea4bac22f811728e6246ab3fc67d0cee59fc38c9110acff1924249859729561ebaaccc48f0926160c3168542a937487c456532f837e0814997537b8c3a460a994cdcf2633196470752f981ee1be296cd0c90f012efea008a4125992cc67e886591d2922763af863b09fa227258ac2592b312b16247849100da01e427a8958949b465492249858c3213f4a5048f5a5b2154640789010b7d087647a89810aa2243410e8979123644dc45690b7130a1e9c4be4985891e1f940c38927832644544b848f58aa208743b18979121a177c493892d2f8a25143a984650d0223d2493c551121a11ac10691e1101e2404ba989688b7f11acba9455192d2087449385bf120a154449681cf2e3625e434092e122e515464bc84630aa1249e2df821d12d2007c00c8905128a5264be2892d0252098c58a4925949a4bfa340c681124a18a431189848d03186c49345bf843a25a44bc848f0b7e25f4a2b89710c2e2b1409790e116621a044964b31af8a073c4a291732e352b164bc8b3112e11a0651f9319128a074cb8d45bf92f216fc4b0949b12b21774562892d0c3629343404ac58c361d7c5624681947e103c4a245bf92f2186c20d84fd1236082c994868104aa500449688ab025e4be451f85bf128a4bfc5df9498a6531d7c4bc85b32cfe5e32340c61b0ebe1a044968ac5af8a073c4a2971b08ca4dea340c4fd0c365004455812f25f228fc5629499128908764b4863b043a1a04482945f0f5a25844be84fd0dbe246c3af848f04164ca47548970ad3f24f44288980a65318942c897848d03004400f8681125a073c12b891b2e36082c3b19329130e2582994c681125a095c3209499128a073cb8d84651166256438484bf2ea623f444393288d031a043d6897c8d031d7c3209499128a043c340969e843b0874496890d2f8a5f4448d89452faa25c2bebc25922615f560e081930f5a25f4be9d76d0fc908764b4821d0f5a25f431d820d09fa2434be9880726115f4e3af89232cab5f444b8421d8f5a0872340c68115d31eac4c0421d92c208ac320841b0b2e008c00f821c8d03203c480880b110e1c2423596550aa90876316821d0d01261e099863b0a1e13f431391b701b203f43fc8ae911351a063d58680924f187430b8926930b123c4c394571309249e24780110046007c00c892128ae249abe8c48f1d515f3e10290fba1f6468a999c76d26655f362ed90ceaf974fd488857c9839e52e2be3d6eb1fc54cce32382172665579eaf38e1caf8b191c0ed94a2af87176485f4b2d88e62cb2be0c6090c061752bdfc70d15695ef603e91e8af77012c1f18296af731a2c26d9048af6f12fc24b9010aa57090ca9556a7862e) (ReplayFast.packedGroup 6 0x51b4593465f874e0bac20e8b9d07f60d441a78bad04522c5a1d5c2bd17490bae1d582eb074f0e9c1ee834b17790e9e1a58b8885d70c0405883c704f200cc1758179074d0eae1d5830101620f1c1d3803102f20bac1a78b170cba0d445d6465d8d66572c83342eb8cba197c17543a7860202c41e38b3d00662d5c34c828510220e9c40b43ab87560f745a543ab860202c4136803102f20eac420883f105e0bac331834d0f7e014c33083dd07f6304a330c2cf05510eae0bc8031060202c413683c707560e94332866105d620b43db82cf07ce014c1544a6d87ba2b5a528c7a3090928de1a78b10874f20ac41d82eb069e19841a583a707560f9c0bc8b1104522d0240bc35116a91eee1a88c0e83430d446154005800a2e343dd804117aa06845e786070b3216542cd85f917be205c5ed8a5115ee2f9c82a83dd05ba2d0ca8a859f17c215242898a3714da0af41e68bb517a60fdc1e04acf80820b74b4c4a51800a2e345ea83dd000a2e343dd8bd505ba41aa40bc005171a2f543508817066e0f7498b48178b2a00145c6904b0f7613bc5228bd50c0e17e42a3833907ba48923f4c417117d1eee0028b8d17aa06845e78bdf0f762f7c3f48005171a2f541ee8acf0b9648945ed84f509b62944a948be7102e2d0a528cbdb15ee06845e786070bf22f842a4830f14a1205e5678005171a2f541ee922517b6136c2ca859f15391fa60d08bcf000a2e345ea83dd26f25fca3ddc3392fe51d2e0a5950c867f16542cd95e2834300145c681a1245d068e26c904a83430cac5ea4005800a55a45a14005800a2f9a01dc659276100de02195e8800b00145f18bdd02ca2d8a002cbe3000a2f6c01b8bb500760b7c0d0403b97c6010c01d82790b2a2f3c1aa8b1d03465fdc25c41a38ce21a74acf83428343068458e835507322f3a0d0cbe300864d4a01bcbe300860b5c02e874b0141001601d82fd006e2f7c34783cf050a206443288170fd2204440e8be304f216642ca859b0b3e28f482489a309b2068c15982df05ae2f3c5da8355163a1eec95b803d15ee03640d0800502f20a9c5e983e707820f4c19f47bb97c60b5c16f82792f962d8a0d1c50f0b2a268c05487bb03c2068c06c93af15ed55a6b798be2a6a71d2ca8652dd89b202a25f1d7ef159e00b45ef82c52ffa20643e6935302665fc426c92dd00f22f7457b807f2ad22c745f087210b1a157c5f157f1afea2f3c5ef935302662b3c01682c52ffa206c42c868f07320b4c8478bb4a6a72b3c01682c52ffa20643e687b32fea2f3cbf7803b05fa2f74bf88be326a6020402a8057163a2ed4169946ca6a72b3c26c92dd15ee5fec28780e5015e2c740aa9352aff71364bfd858eafe32b3c01697f5179e0b14bfe88190f9a2f74c0295692fe160165ee808100aa015c58e8bb502aa600e1698398afeb2f74567837d2fea600c5ef57f5959e00b416097fd10321f341be97f9163a601457b813b0102015c5da97f517bd60165678bdf058200b4bfe88190f9a5fe458e872517c61c1c5da805707120202bfacbcf007609e4bfa8342b00700ec13c92dd068655a62ca84d909b62f6c2979568affb00ec17e8c930d322f9abf7cbdd0cb22d8ab79d05517a94b762ca92dc807700ec917d7fd072d16c62cb859b04e60174012860b0c0e16c4050814d019141562ca859b07be5bca537c3df2fdd1d2e0ff8b6280772f9c5e7837b06160c3457b8be100760b0c5ef403b80760f1c1e797ef168500ee01d869917aa0a0c4088817107641543a5877b08ba0f4c1ef8bd3245e2d0a3a5c59514ee2f6c53783d307be2f4c5a187370b3e1d2a537c59514ee2f6cbf78b430b3e1e2c5375801880a0ac2917d22f2ee900ee2ca803b00662f6c53b8af6afff1b1c38c57fd97ba5fee0b48b62a5bb136426d8bdb25ba2f72bfcc05502720202bfbc4ef17b95fd688d872517c55fce3938be0afe31c845f057ef808a5a92acfc03d0b2e166c05b959eafdb18c42a34eb59eca34f41848f2e9a333464185830f06023ad268ccd191a460bfc69b4d1986060c3468c57eb8cae098aa41c30b061e2ea22b6d04d2205142e121850b02a20974242840b0731142e0a8824304c6196432b94830a1615b2bf4c2050eb25d7261ec513187915b60a887a30ada520c3d085630f46054412186590ad2142e303850aafcf19a43358716aef7006400f8126a2bf17648af45638c86172c2b18612a1430304093502f9542125c55c450ba05e142c093502f80c20194bbd4ba78e2e42848174083974e020a21dc4d9260510e621d8438afcb05fc0d957e3882610341df530f842e4c3a4c1c38d13055f861c48904893b136c24e4707816e05242af87068e9b00e43a64007806e001ab4ac4792d29499630e9264a9c30e24a70530580764c1203fc02900fd3b9618f8ee492d3175c4b4552b818254aa963c5e1258d5f7e30c9306ae9b176cba6569b82c65a6a67dc30b19f541661919058aeeb0f34bba48c987ea232262fc06d18bd54be0a1952eabe7176caf950498d2e4122b37c3d92cdd589e249962699bb33740944ea79d4e04a2a14c33b2851558e0639562a03f18c480f57dd87020dea998c5db266117ae31e85eaa6bf12249af55bf8ee656faa9ac63b2a693f762ef8fdca9c30444a7055818c865602a78c21b29e1589eb138128a347177c8d155a18c6256821f1c3e30096))))) (q (q (q (ReplayFast.packedGroup 6 0x6ec9bd4b37833606444e24b3380164a7a3fdd2810ff52cbe343840295931dcc52b87710cbe2b243b982050f562a44a528a8f165720bc592c8ad23812b26564877316231eac5484ac98cbe1dc431487730eae17f45038ac91622194445690d50efe1d1441f8a8e962319243b88773137a44dc4579123200629cc34cc40d0d312b263b986110f42482412689bd037a4d823c7c8b313c51dc63b889ab13ba197c3b989e10ece115c30885fd0f421e3c20789df073e4e744e692091f1e20fc3a289e88f1f1dcc3b7878e8ee3197c3b787670ee61d5c4ee845713c22c444ef83bf073e3e2c3d589eb0bbe1e7c5648f8c8d331d9c3b984570ee21844130826708f6076c34c82531fee0514b4b8151001a5ab4b8e4b11881a2c444ee865f03c21d5c2fe87a10f5627ac13085df0d32433c9f289e89623277432f87730ece115c3b786110bfa1eac4f58b1125ae27340df90c513d24774a754b1193c2277c1df8dc0832b06544f44acd841a44ca32fc65f0ece27b232fcb110cbe073c56687670ee618442fe8a9304161e841268257157a187432888ad216e088c8d6818722162ae232fc7670cbe285258ec5dd26912c6e09788ab2cbd197e3b38757159a1dcc549865f1506103c588cb11159a1d9c58d87ab15792c6e3b387730c3a4ed485b917115252c5e230914c96231d9c4e4465f88c6197c8a64af78416189ca9a8adf8ff245c256ac61d28292b363b38a648fd7187432643a982f200c43f583a895931c84b0b4ac78d0e4aea32ec65d1e2d29b68b18200946f1ac426b46998c12076c322869890cb073c12b824c9083210400a82b0908306c400482b0907f07ec885482f8c5217f485b95d08f7f0d841b48f1a8f1f103c1df4699adb2100a330d2e30df9197e6b988548cbb0b14750454b8b365c5220ecc3d18890e961d28ba1171213bc15f8ac8874b0ae41628bc709de2b320d1c24302a6098a01dc1a300760df462981a3189d00ee1d2803b000a1b3419388db007600141d2841d0346152c1ac835d186d152e599835b16551076193947e87ff144c60b43e9883640ca1ecc1ff01510eae277927c874b068c615872518410bae1878c2685232d4c62a859f187d0a16a158a6c84fb09f416182c115bd09f656482c71749068e01d8005034609f41428b110196182c30385cb0b9a0d545a086b3083a0f6422682ed240a2e9c1f28b390ad64c44b35947504a6104432c8260850b09f432e8b4106a6068c13e803b000a4a4ca3c844d05222d3a13ec1a305d600ec00283c7050a4a4ca3c82fd089a19745de8b99075609f4408883b252651e42268bbd16de4a4ca3c844d078e0ffca3c841b086e090c60283a507ce2942148c43707c90a160d182eb050a0a441f48355162d0fa617e83c7056a09f4408883b06aa2c9c22683d3164a2cdc0bc83a907ce0fa48398b2a85230a1417e81a305d600ec002837d01960a44193844d0da60f645c48bcd16362f2c0578137114620643d987cd01ca143c2898bc7178a152c00582fa8a97165425a8bc909b213bc16197f915990f66359871d00266004156429185fa1b4c13a83c70b32165c5cc8bbd06921acc3428c210cc21a741f28c2f1032305c1fb88652f720aac16b8ad6850b068c175803b000a0f64142841d17790a161e383d3083a2f345dd8b8906161a641488284883b1acc81e854b002656221ecc1a305d600ec00283d907570ad41d543d9878e10741e98355162e2c9459b830b04fa0a46408883b2eea106ca0b41a3807600141ea83dd05220f646028c2f169630845de82bd083a00c413a8c210b2e16542cd80c1252651e4147841b004a5dd40298059108229b443287cd02765ee404081a3182d0f66167878e85230f741ea803b000a182c304844528f20f6436982750b32165c35986850522505a20ec355164d0ffe1a98c1287b32c9c1aa8bbc834311341bd403b883a00ec0d083ff07b20d2c1a7834d0cbe2f04a398b1a8cbf446c32f8b2a87b300ec1ff83d906020b8c1be80cb0f751986ac882850d3231421ffc34d007606841a5834f18262ef41ff8b26883b00ec1e98c1a85d700cc0188b3c81c30d34619403b83420bac5a48c0500620c04058841d10321ecc330907d01d203845b58b250a1e04cc01d8c0a8cc3302c330830107ba032c3df882f0d8e1a74a2c84530df520be171837d0f751efe18082e306fa032c29787bb86860dea330c30107ba2e5401883c718121a6c1428811103221943e68c1109122dac01885950b3e28f406c89a3181605940a98ad5164a0b04431818900fd068617587bb07a6068232fc5990b36109ca84441d878e0f745ca8c110d320a121d3c2430cbd0bae175835116aa0e9c1a58b40874f197451b42eb86a20e9c17586610839197e0a5825c883b107420d834f0f7e197c1a58bcc8cbf0c041e38fcb102220ec0bc83a907ce0d2c32f47bf85860ad45e4466182f20e9c01982eb083a0c041e387bf18761a64142881110760ea41f3834f0cc11efe0bc83a700660bac18083c7105e20fc7e5834f10321f343d98301016209b42ca83fb0f1e197416b923d158e0024029813b0f7e0204072848909b2143c25a8b2e907f0acc3c7482f88360fec5c08caf069e2cca40bc2d116e5199612182608cc730843938c268cc32cac1148c368cbf2f0458d8caf16bd0e9e1d3865f06a20d3c1ee82cf1856) (q (ReplayFast.packedGroup 6 0x1cbc396806d082e268c1c48a61145a0e641508c8b06ea22fc0fd96d31dfa377c41587d0ac7318743d39638a0e71144839566f9432103cb37969908da29fab4cc20514fe2ae4906812f11564702b37c7a714fe4d8c55d563994fe599455d517d81ae509a77fd7b511e128664f48a19151d29c61d687732dc528664e28eff0c92286453890db22ea10241338107024244dc45690b71156465455c8a61155e58e445d4a719dfe102477f89c5143244dc45690b715722984bed8a10943319243d38a1921b645d4133810702422aec89b88ab2d722aba50cc4090f4e177c30e966f143229c40df820522f959be9358a10ac3722b4b2f55f187120dd25cecb9d1bfd2cb630e8b2c9dff57c4b0d89c5151e2a9c53f8eff13d146ee07791ba9dff59bc55c85df10de5a6410b8abb0ee6512c209877312e225b489b88af224622ac41a82170382177c5168f0b05420e1c0f589a300fa2a7488885810e063bfc1ca844d01ee111c17182ed063a0dd42a28107094a4954954524185c20f74920569988f22aeab37c9e9226e22ac09791eb142159ae2e992a8acb7563c2f996f4ac8b14c41a4561b93d2271453f9137115e448c8018a60ac1f4f0c45555f193d2271453f96ed0f4e2aeaaefc0d7043d572e8e98fdeab4f11ccb6f559181363f821d4c20b2dde18a491887e526de469c1d45589aac610e286ec75925b24372ab4c4bf24af11cc08b92568bd34b242f492caaaa71c243ac86250dbe13f468f88792b0d54262f0807d2fa953c6ade8c0aa9d7095c0e78200a4bf18b48b640c380ca172c309856301852cde32383c1077a565c39c925e832b2cdc0ca89aaa81f33e470383091bd13d6e9a19404976707f48854bb18b2a4f44af54b97a81e3b3a5cac3cf1eb52cf659e8b95079a2ec259fcb97167e0f345d9548d9ad20f346a6547f9e8a0d746c954558eda1122a22c18103bd50ae2fd85ff019150561808f40a81f3cfc17f8f60a76b387472082ff1ca515a624884930ad204a29cfc3b120ed4dce3b6968685f302ec17c515fa6e60a6a30fc61f22bd4e7600d863327c54d8688b910aa6a708140df976d04413ad600e948c97af3da46ad83011e8d2c0e5f78bd706022c0a698ceb51a624d4c1808d56a6a73d0c698c30f060634c29a1c01b001a040a95bd2b71ba94cae1aa8ef28d071654ba043b98d0600941dc873aa62311a4543c461150d4c3e24b8518a61303fc7254df99bf25114713830b1a2537e670c95df1a0d346601e95531bf130ee68c8c3aa5c7031412552bba44a515a905c6330b5934e679b8d39061e3d4a67bccf706020c246f94cf799ee0c0c67f42f585ea0bcc335979e9d57482cb37829e9a3711ac6814c3b9876346c1888eaa9a37346c1838d2ca56f374c1818ddca53f006c00680faa49b4a94050522f8016503a909c03f0361482e335866d24160be2904c041052d47761838df29ba737ac6f3830d1ba547661be813919d9472638a8e92a31b2cccb3e939e9b7736f41af8dbaa2674cac7ef4c798c5a196a63bcc7f18f20d7c63b50cf8d0e2dca862c71b2fce4cd285fc70d231941ee06c8d62a0eb19d483d50738eda41ae31a961aa0ab183c2ff832d2b4d402e2ec94aca00b23c4400821e9fef212c9254fcb87661cea7c7c5810dea15127c6d6f122e53e1e8b096ee9e9f12dc88a4ec3ad7e59126e0c6df176935ce30785ff01ea15dc0908543008605b2682c50323b132be30d960e993f1f6c3f0812f1162596c1174c53a556313e4258728987b1dcc2254c3b9a323b0c79a83051a8d30de17b931d05ea086c30948c7aec6231a619cc3308c211b45034c33abe2280a615c2f529e20bda608c6ef0a91303e314924c98173aa49098ca29813402c8404be788f24c3a349c693006a126a5f1c0c102552f8672c8c810276343a5efc69f065e32e429784f720952f7634782c5192526be38689ae97b70c145cc4bd5801241ba570c66915c12f4e31a8546979f03fc6898e4b060a389a5e6c7a30f5d2f26318916c978f18c44024bc580c241d25e0cf4f1ac20c147734bbb8c3a5ac410f4bb58be217cc8e4851a975b082cac24ba5a7c606d25d0c60d0bfa51525cecdef06b6382241ec83d1cc52e26976800927992d8e1cf8846968700249594b2b83223412423c4610542211a58bc0f70a8d2b264278b168ee315dc2b4476f88c25bba34cd0052741197e564876f0ece1dcc22b8b430f42197c1f3839f077e2d8a32fc7ab16861a643b8865f1592082c2078757150235ac5958a7e96871eac34c87670ee6115c3b8865f15922d0c5c48b9d14a9197632e8c9e973b298c10586450f422e744ff8a3f08c64c9c403882f14c12e7653186290c2218343ab86090bfa09540e78253132e1754ac291c114ba22b485b90d5044a1e0406586d90a92151c274855d0b192e26207869896872d0c5a4c40f14a92d0e30887a1241239bc23189fe8d331eac5a48b8914aa26e43b3877308ae1dc45a181b514c2064c34c8dc296872e2453189b90ee2197c564820b16852e263b8865f1592082c3d58b89138e2e3459589c4971b175c85f4b898ee22b2432f8b490f562e245408699041622ec3fc812f0c224b5c9848a129713197c3b8934315912d265648b49073e1dcc3b783e7077e1d9c22b87a116c711847c34b498ee2197c564820b13721eac5318b4114c22d0e41793b49683) (ReplayFast.packedGroup 6 0x5ba6b748794ab47160c31585950a06497caa282192376568c83f57758e1e5dd2c36d23f14d957fe32195feb0d71c3cadb527f89fa49fa536c1cf04aa211453658698be222eab58d6b12b29619e2298fe922dd10b675487010c56165432085210872184c2168345068e0b641cc5865a856442aaf0c3912bc1618e20a83bf2d7a43fc336809b1e9f44347a75861853a0d1a8a3c757228d617e80c8fed0d0954fe12d953e89c312fc93f854f026a1c84270585d813a13e2732ce851c3e0f2c7324e519ca239841e58e18b0b7268cbc080e4b0b304a432194a2a0cb1654832451d8dca037cad993950be21472c2bc1ab25f1615683f802505da30f292dc44124b6111ac29c70d0e5d447e39491cf119e17bc88f58518c624434c27d3e327ca05eca2e561b8a0208c485b85b92c3561360c88500af471654bd156898c561654b44902ab0974f94a2e56bfad7e3faab48c7590aaa5a4444187ed105e079c2e392c8ad135a2403280c317c610b47188e4106c639e2c24c5f32fa94cbe10b8647265d6036387980c868741341a1584780ca159c5f158458b2a407c3189273a03249cac21c4952229290652093ac905f16542f884fb105e184ac20d16d2bfe4062c1fd3690ca1561606c8dc12b095e9e38d84572f0d574612a847f2c1951762ca9840a6e317fc10195d0a407248c2279202888716543b686330c264f94b37844b1fda11442215203842e1654323876d26e218cca2b86ff1ff124d638797a728b915b632387ad0c56085c28682590e0255e42ca94bd0252073c8f296fb25022114a20856d2b1205240a781551bf20d0c9018935004914362ca95bd20bd131e0e78255108a191c10b876d304e4a0430984c70a194dc63b68217089e4dc4c1f584188061034b6c583f8c8e18cc10b85950eda184c8559457009a113c52781a9260622d401280c707ae5152520ca410ca160f62ff93e2b07715ac0945057892a415a253c4a722293c363768f0cac971604b255839a0ba1be2c1bc63127c560d607b81190a0e0bb4806566b824259acad75833892a60cac00d8010cb54b7e2e3912e8c7718ec96f583389f61502c18c0d71a7960be1888d0ab05b17e43038548b057182c129582980f65092604cc09043d4cbe9979174b04f0484b9e53258ea64c92c12c0f71885608e358901ca20f18d488355f38aea491a46fc62311bd490e63e86591985401606b90052de9237e46f92432be5607e0cd981eaaff01b427b47f18b0655fa2d2c7f10b49608610286230326176c87d581f8e8a303a5d1c6f31745607612b91f094e311ec538581b8c5a20162ba880494e3076c5389174b033188c83c90c32e99605e7f583c0b02b11ec0ed8250b0271134b9551139b2a444c797581188f2085c225580f9c5e396c15f8c7aa5c71c74a3c92e2b01b0444b8f52fb8a4a14d430941cd802a073497d580ba14650f2bfac6752fe9602620b8398b00f548c71758058d0e419ac00c5ff04955ff624a84f88d8b066c45e44c989921b12bfdc41307315fde088945aafeb19ec38c55af824256babf9c6bf0e5d5fc60a98544afdf1ac42ea52878c6e4a1abedc70d295d5f5689d8780af97239c3c045a38af6168abdac753298954ce27e86270e1618f410590d90ec654cabcfc70d2eeb0444922406b823a01aabb6c479043954d6a9a93a0ac0b36fc32c8df0aa93062c91b54d1ac0a5344aa450bf871242fabb1d1f515755d6638d9318827b1c34088872d0aa604f48e5c6d92395485e39688cd119e465486a92170aa55d062c28a9ca65f030c2ea52b1aa724ac4997560991fa234cb0457378ea61e0447390e124294fe69fc8340ae2b23fc88096829f0f3e1c47c47978f2e492ab79d4d9044d594eb299682ade31d8c31392d8addb1e04986d30d11cd4b6664286df25b132a61028ca8adc70e24385846f0f2e1cb2b6fce591d161c9c744503b88e640ea561c70b15855b4e236903aaa6723e447e8877110e54caa9ac8e70e1a54d2b57c0d92d5d430687090c090fb1b7c43e56098e165822b56caa72d3303641c496aeacdf18343078444aacf435485b9566a66f1b7cac74e499c924cdc462554781be551ab1cc20b2b29563e1ac83710e5953b642794eca2b31c3c0889158aae31d4c2f455178eb25c823c1d6f52ae21e0a3eec21f0fba0502911c8e72de945ee38497d896bb18a4b7a91692b1d23763b1973721b11f468b496f48f8f12fc1c487c68ca7527c45586530b7216dc8bd47b1813655f2072c0e5081e1f443d880e491b31e8c73c47b194fe1ec410587a715721d7c20a841714c22d8c51647b1957645cc3bfc8ff0e934404bcd467f8bfa18342a14667a39a2aea263c67f00490ea62bb854481cb1f4407289c515aa102453042a5915622b442790b721aa0ea2072c7d114fe271489b88ad21aa42dc455884f115e438c0e085df24460f1c105861d0c9218e4230896b12de2aec3d38ab90ebe1f949b7877f2a2e1e04b778421031e062434886db07460b9c3a488d911ba199c3d887b30d4a0a943aa8053098e039415888690266099c5ae5223938a2b5453047d18fa227a277ed223263d286612a90da8fa31f44547482b822e291a3e8ca192cde103c20a96390c3a192453f8a111572085cb9d877323e25c1423c944b2eb2268c888810707121c0c8e09427115622dc45880cd01ae20d48cc88d3027e))) (q (ReplayFast.packedGroup 6 0x17b4b2b4743962a2664884899d0bc21d0a2f4c709097e17a23a1c7590c5218ac9b587ed0fde438486a967f2e361e04065988513411cfe1a187590c5218ac0c886410e86561453d895b12be1d4c4288a8b042e1cfc54c882f154a15e4265870b0f2a23ec891957f03c520be3a98759105d1cfe3a981c10eb218f40c885e10e7d1d0e1a1874308ae44244b38a7910a22a224b3c1330322078403c877519464ad4ba34963a6d629ca3bace03256a330a3a1d01f03c25f4431585950322190410b91090e86497cabd87770eea1c2c4b198450e2e57b498c4963aaf6140c2ba82170c8219e42689841047e15aa3a1c2170eb218ac320874314f22a6c3a9882fae361c2447c88fb105e448c96485b526d51d0e3ac863d032217846438a7d12c6259c0e087530e7f4dacb2b87ed0fde17b4103820921c22264607967f0f2a130635584c10e7e1d0c06a934e990f01e409981e10e122cbc32c871b1b9e4ad46434b2f8e36383c95a8cd886872b041a18abb15ef176ca56434395820d0c59789a9297a09648989761156a2ab454a953d0e1a2bda597c1db205612f4314898112fe561455691091546178403c84e1152a45c43fe91a92e963aa2270c1e108ea2cba1a1cac1150a06440e0862b0c520d0c4d48259226240b45568aa30dbe17840f3984922fd0d0e0c881c10c5618a4ac28aad22122a8c2f0912f22fe1fb43f787f30be217cc8ca90d52cfe21c43c080cb0db23aa4402849509c22ad20d5c3430f5a271c1bd8a13035653de2078a80a1db43b454841ab839e2afc5318851152211bc0d58ab70e1647d447c88fd216e20dca7b94a9020e5a26b389559870e5562b38c417145d53de0cd8255043e269406c9073155106ae10b876d0c8e25e42ca86332156515c34181a70356125483984fb23ea131c55488f9134a189c06c94f6a9871c3c08894c286870d0c1bd528981964a226e0cdc12de555463a291f8a9b32a4c5328851150547965018851142d469e3ac86292e36283ca9f957b1322283406c86df1b821e04a6c822711e2061c43f955129214326864971a86870d0c8d3840f138d469e20789b923ca26f44e489cb041618a423490d911f242dc8b090d52dde469c85a51e5881e26e432089c9139626cc31487592ec211d44c4870b2b0a27048f287950b6e4d44c2889c4a3cb23e447e981f110e5e144e250eda1b25cc447c43438f5e0d0c2b6c56d21da280c5038a1710a227fa876c45708fe59c443282570bfe183c109865b166e5cbc876870b1f3e11a42378a72a1db11fc5338a85152a1184876456d937a26e44dd8851139510b63a986df01b25b8a1a1c6410686280c4d98a15142e27fc3a9862908de1d6492988f911f623f485b90d5303e46a4443878114221b64315967f22064dc40658495105e1b7c506945f221220144c88a0b09c2283a1a1d89923ca5bec12b845f020e10b4a5e91310ada0d0c52a8a6714be5ed452e456d95822a0c55997b515550d0e12b9131297a5bec08391e508be15b43ac834314fa29ec805d6cd29bd0d0e3ac86292262041c22f8a490ea623e486a981f0f021b641a18aa7298a2aba1a1d1310c8216543158701220655e4ac4815502920d0a2b6c257226252f4b7d81070ada2ad45568abb29be607c441442da3ca117c12b842d14aa29944cb8a670c522924ac288fd14ba221c459957b14b65dd452f442da3ca117c12b81cf2df6085c805842d13322a0c31487590e1656143cc8a7b11fa22ccabd888714f25dd453e442d842e4794b7d81cf04ae402c22f9689134e18a43ac8a4911f24354c0f878113461b6436f967f133e032c2165689842e4794b7d81cf04ae402c083845f2d12626c38591f511fa20dcb8f84171461626e3a986290eb2292447c90d5303e1e0436f870b154e22ccabd8a9d2fb22abab44c2572df61c04b97870b0712602472f500b8c822b044d486292b0a2ab4459957b15461c6cb44900b157562664e489b91376272c31487590ea611bc92988f911fa4354c0f88870f022714bc289892fae625e36f89c0af0b1d64b3f80cb0c5618a486a87810db25e144e0944d100a5dd44e14bb5a9b22ed4aca4dff832637fac4ad04129f1624e38e8344b0e3140c2bb93bf30e16246094812119b9623e65981351b29547627485d4833f00e40cf540d820218c4a065087a18e069c84354a3a6060d227bac64729451d962ca951d1eea1752174c76505d21082151c7592de9072e15181cab11b157c73941cb83960fcac45c6230c4e2a9ac44c39918f5621e5d18544b10b1b64402535f840e4d7ac33d1db30cd620e1778446b1034a2426e55ff8a0657fc957585fa56a328a9e8c62b27a203f45998ca2ac1b0954b0653d58ad24f52608c63518213e3e07b8f8eb0230514976449d8d1a1272ba6c15527615c9e3b9981097bb00b45ee46938a261a4a7e5c7751f9554ae0a5952aae1f188cba64cfb8d1e33ea8b2c15522c91fde31887f6a07f11d481f51518a1e4542aaec6252ab9536631294d8a28717448a1565580da5c9a9b6c6292ca9315e9b6970f0272315aabbc6e530dd2cbe31586410b2a4f949f18a4b2aee08640eb8b2f30bd451610d8507228961fe9128ea8a32f61f40e0919722ad61f603c8140b0f745ccc3cd0e12d1d5b9610b96e4b0ef0ec491f587587be328ac39c1af25f161c68dd816eb0df18a406f955d2b29) (q (ReplayFast.packedGroup 6 0x284c1bd85ed03b6436c548820b0ec61ffc54f90ab28ae4424a7c8b33009a2aa44c38ab08fff0dec2f681e104ce18cc4d2864700f21034bd18a2f0eeb1afc64145ed8c6607841338a8110a22a443b6821708a23fe49f28b65186117ae2f4899300fa26722f4c07900ee289a2e4cc9519b60f2c65e45abac222a322b1c5032e45138680c988288671c6c5ce4207a51a44ba0f3c1ab0f5e0dec10389ff142a285c31487592f9a28440f38a0d0dbe1e04478880110fe22ec2f88432898305ec9f144338dbe18a4ac341e793fe1d64be68a1103ce442450541e78eb25f3450884331322407c2c180f70c561654314892b125a19042f084c11406079c5078503100a150c36c84ad0f0223c440091711176281c10198410ba653ca0f3c5e103221c2425f895f0b8e321c0f344c18c7a1d640e087532cae4dac2f687ed21c22264955971b097a1c0caf98a0e886718a40f0813304ba561450688b32af6282c2608a0e840f0dec1038a6514ce18a43ac8433132e52f412c913114be297438486df1a3e5f2a219ca650c5210ccac28a5c886704cc53381e10866295427081b514c2064c2b1840d143a0e3c03b857f1c062d44b028c73116a0ccc926456394ca1384530819303c206d40ed862d026624e449e864114b601e43ba8457042e45d4083856314be15d40928c7316a2028c95286f33081158e3ac8709132a5f643f692de89c3442409981e114b601e4651818709c2115c3ba443394ce29943ac8629126e19040f08433036a29840c988df0e82158c26c88b30b56297c2658fff048608fc2378b4f0ba916ae0c985db0b221c24b8d92cb11f2131485b900f043e088c9af970e8ac707042b18a5a886744240e08a5b1946061c2b142098bc21d4c2f4420786f607840c88343086606d41038ab90412269ca5e825922622acc555870921962a842c2871b1c1d0826219837b040e2ae42ed8591068606441048a830b562aac06c821f0ffe1f842068a31071e01dca1245ab86f610cc1038343157216442ed82091506076c4bd897d03c206d40c8862d0b9215d428185ab0c9e3ffc2cd8123024a0094b3d92008b5715d431681db026625ec4be864103c22a8403c877518e62d4422b90a70b55172631681db0c822acc38485c90afe380c5a885eb1c1d172655987090266078455080790eea115cbac90da841318f40c881c10ea64dac3f687ef21c2226485b84bd2322087c3ca80d90e062aacaf98b28840f07840da834303221d64be682070412268ca5e976108ae1c6c5618e0884130d0c3ac97cd0c5208240998343040e076c3ac97cd03c206d40c8862d0b9215fc4598b2b0c9e0e24206839916892cae0ed8641155e1c247018b51263217ae22b914f042e40722e4c7592f9a18b409981db12da25c40f081b503222a7403c877508ae45d42608aaf0aea04946398b510b57028caf686f32549130625f8dce840f1d64be681e1036a064410389a3297a09648988aaf154e1c6c56196c52e82383a103c7592f9a29fc31481e1036a081c104d585154d081e3ac97cd10a22a3c10b896d12e225bc4b581910c8218b41038a9d1166082455796031ffe5f9c121823f308211bc5a742098ea61d64384971b12be23ec2da912326d5081e3a981c10c7a06442f0912f2cae1fb43f787c90bda081c10490e1216e303c2e492ab0982087a219c343086616ac2f589a7297a0964898976115662aaca998a928bd7076c81584bd068606442f58aab01b2087c3fc9195165653e4559870924412cae55580d902660784550985f27a231822f5d109203e04cc0ed897b03c25f4431585950686064455080790eea115caf68b290bd51dd63ba86590e7f31f495a8dc28bd7436c32c8b2e8b572a0c0e087530b56269ca5e8259226255e45598aab154217842f545ab838206442d58aab01b2087c3fe9123225e078c550806d29ba560c55945ab838244245508563a25e54843f644338c560d0c39f81db0b5645fc219902d29f2267caa989a088670d0c3ac8b2b086652f412c97612f4d10ce0ed902b0c5218ac320899f13421b7c3c088f1100245c445d899b040645d486d84750a1a158ca2e843329a52cae2a6870916560964bb084570e3639e28bfd109162a240c80f81db2fa218ac2ca8b2b134257b4b3f899a965726742f081db205612f431581910c821c244af95710b8e45fc4cd45ab83b640ac31497d10c5616543208133269e561492185ab229e55fc545820b16561034514557f92ba085c8ba90190185490e31495850266076c81584bd0c820784c2f8a9900f2373c552957f08ae490aabfc1db22ea11d42ae84bb28b94d3e884901f03b65f443158595269e255cabf8a9b2bda2a24b3fd1d12d1d57b63208217308155fe0ed902b097a18ac0c886410e12257c2e385b72ae22a248bfc20b22fd55c610b9175020e5a429a7c13303b640ac25e86290322078403c84e108ae1dd46e78575151a082c8f44dcf83221c244af85c7225e321e3f687ef232a42dcc34854e92bf1d6496487950be2487c47c44e183b65f4423a95cf09c11cfe1a187590c5218ac39f8743105e40b44cc899f0dbe5cda417c82f133a2a64a5e9553153520be3ac86290bc220bca5e899912be267a4b3c5e10eb21c24b6284bf2ae229ea417c5e10eb218a44178a7d154a257e9b586df2fa920be2f087590e125b1425f8a7b2596) (ReplayFast.packedGroup 6 0x21fe17e845d081e21fc55c8aab0336037c7038f5b1aad21fec4582050eb21e0486e88f1100229fc53d819b192d18ee4dc81b5032a381a219c2fd08ba3a447c786fd184a10cca9f840f0c7621fc541463b840a18a43ac878121ba239c53e863b14f510ce17e845d0dfa3e3cc3f8ed308661034af24e9185fa45c237dc6fb28be2724561c7592dea1e0ead388e68df71e0c37d47ff82fe50123c1c783134e18a437090dd081e26623c1c40f0ffd1bee4e48ac31311169e0f381ab0df61eb474882fd08ba1e0c4ff8a15142218a43ac93510e8a55440cd85b70bb2239c4788a0b21c222543ca85a70e0612543848a0f2aae59dc7fe9603012a026c904839b24e2373e37e943c8f070bf422e8783081e517c75394bd0dfa3e3c86480df1b9e355a864caab14ba2a9c5528a7b0eb24324aa8478385fa11743c19171820232f437e8d571f1f1b843718aaa8f07095cabd840f0f053a463d682fd08ba3a4450a87591f1e5bd447390e1234e103c5014f8f942a18a412d89911f1e56145064f8f9f1e2852748c2fd08ba61fc31581cf04ae103ca7287011d22517c20b88450dfa040c859c39528793a4617e845d0f0615d437e810117130e5ca1e478384ae073c17e845d2166035c5c494d92a7a1e0c38485ab14be214453e4b89adf62e2474850b3934e26843ac930124451bee17e89b3137242cc4e281b5032a1bec3d689c908ba4d442ec89bf11661b84865c6fd1c0d1bee4dc86fb100623ccaa887ad139142ce3d689c921661c0486589892fae15f48adc9c12aa6270a865c7590e161e0a859c25913120bf44e4845d0c521d648599585138142ce4e48f8f8c56165432082fd203e1b845ae82033072534a748c70b0e363562704c3971a79373e75a93431eb629b265ec0d701be267a643ced51ab20c147a24b4985fa11543c590ad085230ea37dc259043e035c4c4456da0ba1bea0f3c1ab03ce2afc4e587ad1692299c10282fd15821174314856d1576066c113880311e656322b6cac10c522d24102856d0e021b8464389a928be2ab4aae968b044d321e31495851cee342c29b8aac9693035c06f89a928be2ab22b6c1fb1945079e53381ab157e285c4e581e7081e1eb42b641e784ae073c17e96fb0f5a2b0422e86e10706079c55d958d0e8a066c47888952efa2a8c45984170dfa0e547b241e78c52041c17e862b29ca079c9768397306226a24afd0b324d106ae0d5895f169232f46438a62997b321c4a587ad14c9321e0c88c608bcb06fc2f24c61837e11cc2f2d7210bca23825a4cb4912be06ac55f8c6114ce078457b8abb0c56391422f864127c64f940eb945c969306ac4af8c87197a298c5408191169132f665e8cdb030e06440c98a652156298266dcb490f5a2a0a65ec205224229542398e44990f257c0d58abf14ce2a149fb8c618f5a2b02607c6312b252d3e1af8f2e92bf257c0d589c7169e2afc55b8a63040a46b45ced5a70ff12d3e5a787ae96cb1d4c8fa884d23112d3e8558187157e53dc5a4c2051692456c3fc919092bf1eb44af4b4988e2539a47aca8f11ea2aba597c6bf2b75257e0d5895f137229945338995a3f62d224afc37b12be103c4ca4b2b871e60a2594d58515152b7e10284d6932b26544e48adf138a1d1498691f895bf272456f898713792b7e4e48ac313121d643148adf25b2270256fc909121a03dc25689c315be44244df44ada03e160c31585950c82568c28186112032150cc2084d1095a53ca56fc9c90eb255a2561c629040a08ac09984d72b0a09744e1957b138128eea4f8a8e8b8317044734995881e272a4c3d49f2d1d257e4af84330ffe105c4c38a83134e28c4238875328be2aac4ca8aa1013656449d48ab3097a4b524caca8308e208acb6586bf156615f42428fc290ff517c555825b2a7e55e443f4987840a18a43ac91fb1332517c53d86df0f0223c44008223235a061c6518a7e92bf272c5608205082e257c4d4945f04b628cc4c3809b0b0a4ea4abc84f90fae29145214987955a1b7c55197c30d7e2aec748862b29e1257e51986292b0a0e3c556908512be2a8c459910903f62aec0cd87451bed257e1c786bf236921fe55096cb15651ffebf4936315051bd638493ac8bdb18b419983311009135eb3a8709261628ec2e3888711fa4aaa219c9c923f626ea0f3d45f155a096ca9f9579156a2a8c27e927f110621ecac341ab83ce06ac1dcc7ad14c506ae1bd81e7035607840c887ad14262afc2f6887f03b6135c0da8ab707722aa42198a910dea2ac43ff9703153d1ffe31181912102225c40191708deb1d8c10586230b2218ec56f443388a211d486d917502a2048421943b9881a28bc0ed864712f225d437a863501ee41cc548820b0ffe2a7caaa8f8f213e181c30685050a0e12948a788b507721a123ffcab70c465ef226bc1e1032221fc0ed8647157e165420687ff145e1754548820b2db2135c55486272a662ac4a7c97bd153d135e2069457117e42ac5a18a2f2212575c8328ab109ae1c3c3588ca490ff2afc540841910a22a4422887ff036a2adc38591f520e6382447c8aa90e36403c9319081153d1ffe22882170eda191c2ca86332156515c22193e327ca01348398ff903aa112498194f92b1117b60d581e70f5a2afc0c8837b03c2099c2f681b5156e370c311845121d917b60d581e70f5a078413389a5157e)))) (q (q (ReplayFast.packedGroup 6 0x21dc44188f92dee153a0e5ca0713362a4c56f8a8c8357264406c8a0c808b01141dc834281bb0bf47fc87912d264e3a022c1ab03ce033c1a181cb01ba14740f081b50c660bf4022844326c214f4a2b444381ba06ac17e81cb03ce033c1a1851d008a54a40f08b33088515b60d8967d2a3101161a181e703c206d43198b33019e06ac17e873f222e0114b3e856d2c7658f43b68ba1299e057c2d3c0ff1ced15b617e948b271e581c37d86828a3b07840da86330b2a2ccc17e9457244a01349f2967d180e14742d387850d3a15b22d3c2fd1ff21e44b4994208a3b057461840dd8356079c06781910a3a06ac0f380cf068606440e587ad21560bf455f8ab701ba382c2d38dd704f60f2c517840d150207043a991f508de44b22d3c2d9280d0376099819101ba05746e140dd85fa598c2d3940f01ba037c912941310c238047028c6f1bc2136cb368057057e51820e5c1e703220d0c06781e103561eb40e547438616387239fc2fd1a6250f4b1d86fb8eda5a4a2f2ce77305e38722b6c6ff0ad914761c18dee8687079c0d580cf06861eba221c1ed2719072e17e89a504ce035c6e181cb1a150d0e1a181e114ce29943148759088614740da8a6103261f44b7a91690bc91476221834314ce29943ac862903c20bf437096f511e2200428e85e514ba1bf43e8911701be355a2f2d7d7227a27fa28eca650eb218a40c39491092a179428e8a5c8bcb1d64beb894713fd110e1a18a6714ca1d644cb844314c2064c80244438686265c5338a650eb2190417e85950c563a4480f86e116ba080cc1c94d6868706440f08343036a370c0c8834303c206d432c8e0286870bf40c881e10686110c7c786fd0fa2445c6ab80df155a3184506444388860d0c2f281e119462ccc898901f05fa61fc31585950c823aa49f1817d3072103437d815d0d1240849c746fb85fa42ca2f2c1e11d220974459819103c21cfc20685ea8687110c17e83430bca07846518b3305fa3a4494e86fb134e0e3406b8e088df71d648bf81912009110e0f08443036a06443e887430df62aec57b8ac08e870d0cbeb87428fa30bf47c790ca8e8706443a180d7043e1ff4401912311e60a8c54190f115711d0e4d38af71345169e6eb8e07062233e2221c62b0322110c3e885a729b21d6480287431d2240b441747d188861bee37d8a150726280a37dc191040a336c45d87590fa1169e221819103c20bf42d385e5962a52f47c786fd0e161c6c7dc45a7842e0bf4c3f862b0b2a1904748901f3072169c599929d1711169e6eb8e0725f20c3418883071bde33e48128de888872b041a18a1715e208142f086e1154661bc8848aac819f033c1dc81ab05fa11720f1c7592f99072e599929c819f079c0f081ab019e17940c882fd08aa117455f81cb18c2284a0e5c64721b645d423a821704ce05440908443036a2afc558870f0e360e0c6fa40cf8356079c2f28abf150206442d38a130df60bf422e81e10f1a106415980cf156e176c2c885a7142607043a9863d20f21fb43f790e1113242dc25e9191043e5c6c06f8ab12b5e2aa2067c1330ea625cc4bb81e127c605dc23791f511f223ec85b91232256072c0c8936b043e078c2f080dd019e21b237dc64703820bf422a845d0eda06440f089a504ce035c10f87fd224641e455b92bb281a1bea2f2c2fd0f5a11722d3c4710bc910ce3ac86e12dd90e4e3a982a311ce4384951437fa44a440a0f3c43303ce06ac4e38a63132a2aa41c985a714260dfc55b819b040a20ca1bfcaa906fe2af455482052156061c419cb9d192d169e5318417145e103c540875310a22a44b9f98271a025cf21bfc0df0eb21b949ca88ef1066105c517827b06fe0c521c9c1ab0866265455480df05fa2694080839304c6342c22e878b0dc645421c9c1ab05fa265408084331552037c53189c703ce169c5b28ab7143e0e4c22a8d092cc654a43718d568727073c4d280df05fa42b486d94a908be2a041c0875329862ac40928417145e0e4c15482a11a51287e531819b05fa040455480df1812087c54f87f921c2287c22a81fb2cc5287e0e78647134a037c17e876d0702287c55884cb0baa17e457d4b658b4e10cc4e3899503ce06ac17e92bb16ca342617e81011552037c5318a9108aa082c20f8d1d150209ec2058a2e96cb169c3238433134a2654554862703ce06ac3b682170d0613ec38594d0932b10cc0f389c7132a284c2078a8116ca59c2612c5770a06570c8b64b4988e64a2cae049958b4e10cc53189c703ce06ac0e78995169230942078417150228bc3a98851152242b4a5498271a03117c0838ab106fe0a8438791870f3530965318ab71692269406b819b0c4618d417e838d184a43b4323876d072e2fb469e941d1bdd30960e78455215a436ca54845f1502041c38591f511fa20dcb444b4994c62adc0cd8255134a035c10f87f921c247d4a7b4afb872e47d457d932f1501265621989c7039e169c531897912ea079cc2b8c25132a2114855840f034e2a0401288512502085c5484995984a10cc4e3985703560bf42d392bb039e26544d280d705fa0e3470482fd072e2d22612c433138e169c0fd90aa932b191ca0692ed2e89169e3d7843383ce06ac2d387ad086521fe69183cb1a991bee3c5863b9a0234545e783cb085e3422219c2fd08ba1bec37e8f8f086618ec43f899514c9) (q (ReplayFast.packedGroup 6 0x1e0447388f110021fd41119079030e328c51d8aba9acf27bc44fd30d2839040608087ab113e359c20a89b29acf4e54a5e89cb1382243c4e1489fa92218a444f8a0d2b0a264244fc629272a2704ac2898882031eac080839b113e285c506941d11ce438420491f51405259e506941d11e220043ac863d09165a34508489f8ef652f444f844d0e360dec37e86e10f2a2ad438683831f022ab406f8fd302c2359a3cac44d0dfa09643ca489f88120964a5e86292a7a227c556895b151629ec55283b9074645cc38488f921aa366436e82270df655e44b38a98913f61d42d5d53d297a18a436f878111ce227c2d58a94913f52f4314820b113e2ad455d94c38b22227244fc63d09161bea1cdc9cd13ca27bca5e86df113e1d644f38c092f1d04063d594910202113420486aa82031dec1bd86fd02021b8465e84132e220e6c6a346ab8c52530cac28aad151629ec0e0917311f64384891968f20f21aaaa61c9a9133e266c7c68998a9231eac4f289ef283a239c87084092bf1522e86c89e0a8ff129427954698dfa0404b9a53f78eb20822330c6410a06201433086c727ee41721cbc079072e32daa32c49528c321ec86a9218a83b1b7c44f540f8dbe503c47c47798ce619d43bc540fa1aa227aa06c6e31ac14fde2e59246a02f497c098451d832618a410282230ffa200c44888f3202e14728bcd17919454fbe4de987b13754f463fe88031122147287dc18721f54e5e50a94e315254e561ef94eaa6cb358c6da5361ad1e268a6b1c1351ac54d7e1919044a4cf06fc2ef92669a2b14dc68a53518c3258aa846c6c721194d3e1fe85d4a68714dc2c7532b8d9a0c8c34f915ea60306a48554d879b260c146c350dda602316a24ec23d04c100be017849c8287050cb644ec784ea405476390dd08fd4c660c083bc9f473eac66184db1f454c2e8ed873b1fd14c0e054950d008613c2980ccad060a323a96fc04105394b6e1808d52a5b30754b6352d58922124cc1d52c58d9a4b1445352b380264d92691c03f2566348a968cb9917da0c2c58052c58eda30da956c33b016e4ab284ed09d17d94b0667c8d510b3e356a5edc00517b62c0295bced11aaa0c147a052b5aee6342a889c15f0495408681091129eb73d6c75d8cb3058a3d8a951c2432ca110fe21f8f60a4e349c463e529f8a623e9a896c2fd05ed420e841912ca53b055c9d746958d2a015c60a528d81760c849ad528b80f231f2940c4d90b1d49fe0b48e76a4e3342c09a8d76a117016c8454e099c124fba07dc2fd01f5493602f90c8a487269c03d8aa0a447015c01450718bfa41c2900c5fd258147760ca89b8a36b17fc96d51a7839e094a8c3c267049d45fe13185a68a7714a429d46cf8d9e1c5a8b8cf151e7e0d8c7d74cd7a192335a8a8c50328d13bce7799150a2d305640544ef39de636441af8d929de70dac1b28ef2a2af05ec0f881b6a2a3367c78883611e7544f67da8f4106d2369232ec65d227a0ae415f8c8ea27b3b4466282b71e2d44ee7d68ecf0622354a896d88f1a79445e0f985d4a1e31b4c811923305f543b6009800b014d276eab1958913b543761769254a1972af45408a6326ce2ada864c6472ead42ce92a82529c1338246c9834b1b2138261a7932a887f382466140eb887e1ce41e240e7808e013c2a4400181ce000407540298052020284ec03b16012f160608bc4a107420c62d813718cd420e09c813b19d1414e052970d015140b66178c170b3e2d2a810d47f06a20d3c6d44f87861a3eca684c05d007a056c6844f5b9eb6323c1638ed09eb70b0c1608cc48b1313642c44e919f3a54ac73b4e0b89b212da704c1391b45381609981269c0300f40ac977e9beb1b4c6e94de19bc24e5ca324de18066420a6e9c31b2675370619090a29a4707f4a1b40e3805202bcb4e954b01c5347e0ff82669a3b00b45e88bdc9a2b058419a81009a1b3a74a004d09aefe029427685d49973000c040449b8d3e0cbc65c445b806a116c24d4d018d3a4b42678c3891321336e54082a1145d32a62af9022992f0e1c5174c6f934a0e3c5174c09abee27ba5d0c2fd07352e264f089ef08ca277a5b2c11113cd2d764f0846113bd2bee1c4898a952f1b54b4b4a87950e2a5a56fc989137e01ec4da4ad395a6043408b89a095a726440888a0e943f44ec8ab423786d208da4fac6cd0dae276e08282fa932b4274309498f931e036c4fa497793c211a44f749739316043c4f348ef905e2af244fc6251b31225e50686df142922564468ac090c32184556488d88d62a4a436cf8f06f521862358a8a90671b5c829482f8dbe2aa23e8ccf11a1a167c68a47c98cda19ec37c46278c4e18a45554795a97a1c2c962473f95722a9c6548a108e0b4adc6e982ff23b913fe75484a1092a081c55041e7a97a5f5c5598aab09fa1c240f342278bb6064c2c8820b0c7a45cc96588f9097e130c85b900f10ee089cb8784ff006a2b4a37dd4bd154e54cc55745ab951a16ac68f46ab954e3e3453f45f5a53e56e2103c0790bc246a489182068a3b1644b8798330be9144631486df01b23702245c1930b22082c31493a111ce23c444d8801112a089c288970e8887164431487f90ffa200c44d889111e613ecb8789db0f0101be3a981c10c7a223444b90e111321f24b8d87950d5607948978705113e01bc24543b9a2e611947c341e78c7a) (ReplayFast.packedGroup 6 0x1bc4ee89ef0f1e19643d6845d08ae27b43ac97cd13d220fc12c89cd0eb217b444fc89f13c917b648b891b01ee23dc4f384ad0bda277c0b7810724dd23de0df8ae8907f1eb44f686591356262c41f89e322122794aa994dd13cd20fe03c85c88f1f21dc4f785c1135601bc4ee87ad08ae27b43ac97cd13d21c043c791310afa2794aa989e68f1f26ac4ee87ad13da1d64be689e90c56262c41f89cd21b6277c0e0878f13ce55eca6089e513c650742f0807911e21fd48bc478f8eb2554c104878f13c920fe4c5862b135606fc41f89e72af653044f289e3143e507241fc8f72aa6278c88489e48b8301bc43b89dd0f561eb44f7845713da25cc32b825b10b6262c2e0883f13d1170631087450b8242d24b9c759081e277c3a98a3b11f24354a0e89e528be22ccabd89e313ce45ec08389732df6273251dc75324a6450422f90ad139921de037864910db1eac0674795a5264f122ded233312915468db8aaa80df01bc3d587ad13da2b0443b84150aa22854beb94bd15562acc38484fd0f2a2a4c3b181e70b7716ec2de92c88f2b5f5c226886d0f29079ebeb862704161d8c0f34551939260842a8487780de1eb43d58ac113da269c20a89c910ee113454988690416188c0c9822323d21fe403b90e1146245cc46fc40d150521de4d389ed06f6035c2048a830382359c434d87515712016b458ab88aa32ae4080cca3030e318205ac5832d4101be05a81010f5601bca2f97d70aa2272c4d98869031b517c09986290c5a143c3bd8459137a03dca4f898711ce27146cc818d0db220144e14869889a16fe561837a831b242c483877b08b226f417e88e508d6527c2df8199031a1fe447f936f2176434c1194551afae160c75386290c5a2544204855110d208148fd88df14f229fc2f090fb221921a6beb862d0b0625442a887591406282c1048a0f0fee21a22a8c5830c5a4424a6e8551089a0dec15188e711e243843fa887723f6237c53f49518c52285c10288df1576443488481871546088c2f095b491bf06fc31f851d032641e487c919090d3140caa297d70b0618a4316877b08b203dc2f6959302de1b6408d8a3b12565d0c4344877941e284438490790b8e4aaa2a8c7590c7a160c316877b08b25374434851d151e2abc2a892d290d31d6431e8a07046e2842037c7ab016a04040378869116655ec204887726a6105446f494d961a280a46fc9bb23f626ca43bd395139626244dd89bf13861d643a9870902225f62434c7ab0cb21024434841504b921a63169395139626ec3fb89bd27de1e0c2c889c48fef11341c9837a8f071d6431e8629041645cc47c90b721aa21dc9b791cb1b311abe03c8aa309ae2a6a037c7ab016a040403788b32af61abc1bd84090f0626a44cc899d27ee26823c1c409071a035c2218a85232e2a8a357c7ab2af622cc226953d08121abc4d489990eeb267410489a08d5f55ec45987ab0eea2a545518ab50d5e01e425f87f715751dd63d5953d0c521e0c10586af086601e48f481870826328c3ba8a2c8f0729cc544820915191abe0c9862904160fbc8f481c100f229e2037c7ab016a040432c806f06f6102435789a907262662357c40906f60e3406b839708862a1455181c12212359c55d444388121d64151900511ce061c0c990e1194647d453f406f8cb21eac05a81010c5a1134a9e840900de26a44cd89990c7a45cc11b90e126c101be22686590f5601bc54a8a8503820fbc55d844322122a8a1f7c1932fa501be3d5844d2a7a1964316863d00de0fbc22184331511110e320807915ba0a5420983df0732548c65182bb145910ce53c987b15390fbe2268193046e2a2403c83df18e501be22686290c5a44240378a8f14fe082c3a981c122e6119447c88fb11fa42dc8b090d52256221c11284211b320fcc06586d9100a151c55784fb0e120d842a9406f8c7a16442ed819311be08dc39e8741129a2544539806f0ea60704b879079092a1fb494d84f2846f082c31481930fca08dc19e8442816b04043d589ef016a517cbeb89ab139a083c226837b0dc20fbc4f185e10f0636642f3862113d244340c38ff487df11341bd86e1221227a4108c6210421083e4f7931313c102d63d589ef0eb2262c05a89ab272a42f44e689e90c42083c226843306f508469868d98841f278410687ab2eba27ba05ac98b0f5627bc3ac863d041e196405a837b0dc20e34204839713be278c3a981c1221227a42c886210bb636644738899097a13da107c9ef116655ec4f189e7041210244ef40b58f5602d44f483df221902d6226840900eb083c2ed86210b2227844f787590c7a245448c89df17121d4c0e0917307de23e447d83a30742458486a8877224644ac43484211b3207ac1f986af0d8602d436e8074841f2784108820f0bb618842c889ef0c7a245448c89df17121d4c0e0917311f223ec86a9123225621a46cc90ef03d60fcc35786dd0db61cf403a4d678326506c83c4237a7a2460a080c1010f563e0411b8415138108de7c08d67046e4d4e20a89ca846f08143ac941d11ce04bc42790e1046e56cc1bd4237a282113411b89bd080e29ca11bc759040a11ac92987990842171c11b4d679ace27927c0c1bf1f022794a8b8aac90c32ab44308a8b1a06261c5534f818c4a1b7c6b38205147611341bd80df2b6655dc9a98759157528ee10281bf2a7a))) (q (q (ReplayFast.packedGroup 6 0x78c4f4821113ca617ca0e955311ce279c87095f903b653e2108c62b215e165488492b3249a028a0e5c9cd2fae0e6a03ac1090f5627bc3ac8101139a07144d5891b122e01bca48862d00ea1134204837b13be1b843fe8659039627a42ca90af1946442495392b32499072e3a981c10eb218f42c886210bb6366447390e111325c6c95584bd2492279a03ac40902122784a48898b0f5627bc0e289ab13be07048b988fb224601d44f48ca32212061c89789e28213192443681010396113408487ab08120dec370877b04220964a5e97d70dfa1692108ca030726285a084c1cb02121eac226837b00de01b410889a9071a035c3ee81870326328c55d4211889a0dec3bd84430545072e0e5877b08b2042408084090421089e86c91392f0508463d586290ef601bc1088967044e0964a5e862b2af21c0490d81670cd219acade91c8842354f4037806d0c5a5f5c2c18a070b82280c50b821130f22922116d57b0ee9072e20481090f561aac03781c5082602a43bd81cb2a7a1164036862d0afe4424108899b14e6289454785db1c91084631e823714fe07048b9878311f616cc8ef41cb80de01b44d48a95150a082c0e0851d03962aea107c5db032607920e5cca3030e10ca084c1c50f56272c08484090fed04260e287ab139604044d98629137a082c08494bd2fae270c8ad89c129861bea084c9890f56272c037806d081218a4ac289c10c5a26f43ac890b107e2be44dd93ef11f20ee44e290d5074616448fc8d990f061d0436d85750afe270c08489be831b1b643dc41018f5a0714037818d02021f0c22e849913ba26ac3d589ef03c627a40e5889f0eb226ac03680f72212278c2f0820f2506277a107c91b122e26ac0df84ac83971eac4f7806f00da5d544c54101831a0714037844d020223d43d589ef113e01b41bd86e1039627bc3ac862d0b0644c40ab820f0406179c2f886611b3230244f388e7293a4654870822d2dd1083e31686412242277c10889e90b2a442485790a7081a029a0e5c37b0456262c12e838d039651a44f241cbaaf630244fe89e6820306343d58205089a0dec0e2806f00da072c107810109ae2aac2f68ac089af081426b89cb155a06fcabb851d1575135e7c7820504561d642dd95b313810406102806f00da135c4e48ac1037e040455c851d8bb61472080c10113911476bc181932ef1135e2c1862d089a08ac2df89511395083e4d389a9129626220e5c37b045604cc06b825d03961bf47c7965c839708ac099825d06f6035c459957b256651bc8278ce1021e1abc559418d838a06344d588f50f56083a0c6c1c503961eac11581c500de01b40c68ac113962a5431481bf0b564e845618861157644246518aa3030e178450f418d838a135c0c6851d13922704b7889bc8a3b189c115878f045621842d5941c831b116422b822b038a01bc03680f7031a272454981bf272e346ca4f85b715721fb48bc418d8b0618b4753863f0456071403786410c520634a9e91fb0b5614743c086d90a8e181c2838551130e328c4a78a73214e45da2a8c40914fd135e4cd89a7135223cc4c441cb845604cc12e81cb11ea1eac44a41cb845604cc12e87ab09ae04cc1158ac10396272a26bc205026608ac3c9855109ae072c4e1957b1001071620a8649038a1dec3d480cf11e9071635c825b28be105422b849913da1eac4f7840f03891ae63d686b8900b465441546b9882a115c32487c30d721eac06789ef13ca507447390e12b5a216c4e690db03891ae620a84570c921ae412b981d21b655ec45980cf13be279c4f1898b13de45648fa47c38c9209bc4f646b9882a01bc0368499131627343d5975513dd1266324826f8f5601120e2c9df13ca503c51d410b8c522ca2084d17311f646a447c916111fe1d4c38484bf02124b242f8826e821317643a985910c7a12fc8bd91b30f86137c08581090d72071424c4801937a272c4e48b0d136512b62568ae913cd1cfe8dd85448bdb2e74aca45bb8c4e366447888010446061c0c98ca30e7d16ae10288e711e204bc40093a30446061c0c98ca30bda2aea2d2c71b11ee3a5a0f3c1e70ec61c2427e85ba844f54f4a5e85ab155a2a2c4ad8a7b154a2a9c1dc87090bb6064c1d185a50e82089a3c7ca930f1e346c40288e092cf285c50a8967140d06364de818d161b527c4e08afd91ce50723fec8b32af6278c10489e68547269c1bd82a30812239ca9089988fef1fdc4dd44ffa65a5c3a219c20b09fe3aa424a910908662b0455187fd0fc913fe31382230ff2438457e8ac12b0a2ab2219cea9092a16742198a8309fe4e1a219c7e508661ff610387fc95fb45cc5418bad14f52be64de917313752b764e588dd137903e607c918e91eb1eb44f6489593de27844bb949f2f12239c4f3941d2af627922a8c205158222545499789293e2acc3fc957b0aa123ce4c38d1b1345200e35f91af2a111abe9b6880311e621f41518aad2af62ad20e5c77b10fa2184459957b0d5e072c54a46af840a1abc0df8ac311ea328c4c3818715464b1c55a48f591ea2aea561c5db0326287ebbc87e492e7081450345f5871a035c6df85f51a0d25367158e6d079e386a47bc70b2f7d223663d8e5b058a386243bd897139120fe4de8465137517062e08afd15091e3e560888d142917b6508846b151d170657c894c80df1eac43b85c11356) (ReplayFast.packedGroup 6 0x525c54543ef822a113c1f784e30aa31e9c54a44e387de04543d3820b0c3a272c89b88ad216e1544111911d15750fbe08a845306f6113c1f789bd226e22ac87084090c410fbe271876307dd188646e91f514e514761bb88390aa913963d3811489c723744d544a7a4c245ca246d4611159118e2ef886f13bd116643789ba889b0bf422c43efa26e53b445543df8bfe45aa1eec9c9081244dcb758a8287a7474c32643a1a3a63f8a189d6a927d9045608a82e980de1eba165c6bf00fa0b2a173c169236a094a118c5d71859045620a811483d334b469f835f1a51066613b82752e4e253a08ac4090229063e03e86bf09c90456209806f022a2af40c7806f1426271c517864513d60984c108ab70b2a0664548844d06f60e2c66d8395300d0666314806f14262a042318a3f11c2201c0c390d5221a4e84554418f882601bc08a8a2f138e2af40c78a91089a1dcc23c821722220dec4f587030dc20e2c0cc8a9f00de336c1ca944b04623c0c0c381930d8e1be42538ab6833328bc03e86bf0e5623444118cdb0595063e03781151502271c2098a2f03822af44f586290416063c0cc89a504ce31bc03b8ac323d22adc0c385952f3a22d40509888833301bc0c789eb1502271c0e081e9033108c61ef8dde83d301bc4bc89750b2a442445a8aa90342042455841a1a21e48cc2fd974283330fbc55b418f93d6271c54f8a2f0d7e01f42f08a810382336c64b846105962084413915d0fea21cc1f981e90b86061c0c984e330862ada08ac413022a063c4e489bb135626cc4da82050c3606644de844d06f61b841c590f3034251340728fe3264e22c422f88d325d61c0ca4741a18dc2037c95c4199840a072451f8463100e08c499390d5030e27149d0910d1381063e08a818f150627b450a9137234a22b423190b7152614740d0418f822a177c9f688ad21aa22ac097861b082606644ef89cd159a063c226837b0dc21e042f99152833304542ef93ed115a435485b88ab025e104c0cc818f0c4211341bd95672dea17cc8c88187221a56ac50641998bbe4fb445690d5216e186c3af87e50b561e040c3910d0bbe225c34c8acd14f504562098115033226f44e489ab136a1134888837b0e060e2c17489c505ce3f8a174c44d06f61b8430d91e3221a270406f8bb483330454209819914622a0c54989ed164211348889137030e064c1bd870311622ae41c588d3221a533455541998bbe0454209818f089a44441bd87030332274c9f6838b05cf22c4469948e83334444381844d06f6177c20991370c4222b445788b11062559c89188d323c60f4c88697271f1e28a453d82e307160704189872b058a07aa0c7c61b13c229cc89b85ed164216fc45681872212445454584950dbe518208ac18f1356082c4e4875f0c36104c4da89bb0836116424689c50bae18fc8f788ad21aa43bc39e83dd23c60a8423088470742175c34c89c10b22082c3af861b136a18e445588ad106a213c44d900f21aa108417484fb21de1e041738691022a270c7ff85730996443c98190d6822b0e1c2eb890712160de42dd811502221aec91b8989033203dc8dc849519e518fe2eb86990b2226d448389bf0d7e11841c384c8891b27243af861b23c6443443b87810e9223c20c7c41b08b2104c0c785df083611644be897b14622a0c4f68b21038218741059137030e064c45688af157242dc89185952216089478581eb0196269c036807d07ba0f4c550923f2f3a22d40128119285622a418c82ba831f0bf40c785ab13a6177c4ef89e90c36106c1ee8b5d05420e1c24689e323de177c34c89e50382246448a875f0c360bf445588ad115e457480790d522460fac1f990ef0f023c2c39b87550d221b6c4c588a10f8a03dc2c087b310364cc400091b911463482246c07d0c9a1afc1658829116d063e2ef91e307a6443491f80710d322792038c61b0bbe18e489b9341115622b4457848d216e448c3f2818f03121a6488a848f0b2a177c4ae8a2914f6256c78581c103d601c403e8a99116a5e7401280ad1435188689b88ad216e43542f6844d06f6559c072819323225bd22f6ca7326962a3a2dfca73144a58ac54445bb8e1a56c2264c20b0ebe186c31c864d296222ac45688b10dba1b6c42783a321aa234cb77842121de614c397873705ce13222d5c5df226e22b485b86990b25169646a80250232099c854459381ca1546105937a8a3b0814280937b2b2a061c55c910d1555123624685930745135e83c90f926f512663148498895b189444e4499af3622b485b90d52cb5110ea8f9136886729f40888998877308144af43a38ebe082c44d439ba16246721c9d175302d0a8e0c390ab032908de2ce819323b9083610689e0844f0e2438691b08423137c43581110e1a29320f3d2bd2529078e86c89bc8397017c81341c5955a45cc53d4075968a2fa41e68c0080df01d447a864900de21b2080c5830a8901be3d6807500de04040e594bd04b21eac5608ab32fae1c240e28a93089a0dec37e871b1f1e3a5a0e2d4bd15665f5c0f38aaa80df01d40e2806f00da1eac3d689c9134e078c549844d08120dec541838d01ae07041088ab91946061c3ee42118bb6064cbbc821e83c71eb456088690416089c4e441cb8f5a2852084c6290ebe082ca9a4075820207140378109122e246c4d589cd0f5627bc0e5807513ba)) (q (ReplayFast.packedGroup 6 0x5cec20d819914e204545f383b322221c0c0c791371162234c31f934b01ca104c92583871459198632492870a1e03920c7d1371162234c4579123235222b480789451506104c5118387249629ec07b845314fe25a4b87818f092a29e4b258581310d138eb5c8a7c88b307049a38aba86e301c420489bb09c627241b8866113961d4c22c89c510de11bc2ee92532e2a5132330c9890c92099c08a972b2eda44448a5806117c60e242af97fb1cb1116627185d71392102422c44e389c601c21b8c071121a242417b861d13920dc422989c10cc2444438184130ca226d4458838711a6492a330c61d139610242dfd6651375114e2ca82170c8e60d4886987308a645dc26a90c886e327244e28fe31162234c038840913760bdc08a837108f25cac88882e305da1c0c20989b5070e492c4e088b111a622ac41a890d1212085c150838706ea1cbc08386bf255242cc4df85d30b02024ca3f41a18296099a038c071081216fc0d08a73226e22ac87091f50aa117b682694a28343068485587a7030e47545908a84834347543d381a126962a122dfc40900e2187432888ab21c22be433043a3a4222a2a0d0ca7f21c62aea038c3a3081201c454991371162234c2f684130b2a29cc4a789530c3a16fc5129109116a0e1c9838a8b1336492c0d086fd8e1a2a32038c3a3081201c431f8647226e22b485b820b0b2a045430e8223030e443455591b7134e104c5418a312a460e1c1508e311e2a05a477c463f950607049a38ab880e3082c89b88ad21aa22ac42782f705fa045430e875f26821e0406586d900e20e7421182e307aa0d1a038c5ab0bbe0c4c0c3910d247e104c0384639849a094c3d2811902a2624a310c5812c962e8c44a43a3822a19241d1826713120e24bfd8e52874710244e489bd0ebe187431c862110ee27043c086990212239c2d985dd13860e8c4df84fb221d18864de89bb08c21d7c10582f70c3a03dc31082e30dae108442a91010c9a3f8c4df95a11389188617b80f70a1e1d7c08a861d0c422714886944d0c9a22b486a87810db20f841a3462185ee03dc4dd875f022a191c30e8fe3115a43543c086d9068a0e444da863f0542160478a8c1b2a4517d64e488771dfe1e0226bd8911209114e2ca8631203e3f2c939439587062a1453d870b29990dc630e84d713750bde2098621226e22ac870837105ee1e9c87586fd0c4244dc4579123115643841b882f70f4e480c1ca81c120f25d8a1cac37b0716188489b88af224646a4456900f115643841b882f70f4e480c1ca876d21d61dec08a83c70c9224fc4a18a8514fe1c2c4b481932e1e063c34b8a790bea114c22f92350f321d3c3a887610e8d114e1ca821708a6111c44c931d221d17d61bd82670bea266244cca850e161c6c53e8f6f1e0a0dacb5c46fd944647d4519462185ee0dc4271d0eb0c3a26ec90187a709af27144e585d7088711bc3a983dd8e164e021b8c40905ee0dc41bd9137115a42dc30e86210bda138c2df437186f61e9c56e42f785ee0dec1ca889906e2135c5418443152611e41ee8ac089af11ec23a8ac111ba2a4a1b8c39511320bdc32487af08f211ec1b844438382082c26b8b21226e2ae40c388ad221a42dcb1c8aaa86e3045489b88af22460dec45695670bbe110c44d81c1164207ac0c3806d221a445451490451eb50bde1bd81150c3a0e5444c889d14620e0c1b8889f1506114c98382a1134e3bec2378ac10ee62f9cb9582f70f4a0f5437e980a913f085c08a9276913b0e5444c837b022a191c32487af08122274888969517ce5cac851976d07aa0bdc6e7489d822a0dec2ef93ed115a559c221889b164216540c39523221a3e3c51486fd05423c621b8c37b15260b947978371282e3d9a17bd1112d2a5cac36992a921460bdc2e9800b2b5e408c33495a9053650f244dc5ab0bd9110e2218a7291330dec08a861d139226d424c86e1071626248798f65137e1bf42c08f60912b403c85b822125125c3a1b8c371296e3cba1b8cf5d06e236523cad1110f2a5caa1f7c38907dd0e8e31483a281c704d4071486d85ae34220cfc3cd033d21ae03794d690d301bca694861a5aa4f5a42dd2d527b120fe0a492ac819f0454067483985be3802414cd8f2575209e08a916e90430454b7e43e5822a0f9222ec11508b9115608a845488af045422b48018a7a34023fec7690e751fde08a96fe8feb0454502427f822a09fa3eec643308104f61c4813c8f8b5a948c647c383b64cba263d333098d043e08790d28f7300748a2478f810e48aa243c487158d1e0e08a8c48839b166c0e647778eee3fb2142c285280d1dd632396e48eab01bca6d474988de60323a0c61914811cf603794d48187173c061473797be2912395c32f20a916c616a85b08df75e7485946ddac2a193235cd1852ab1114e5c582a903b24aa21d0c0df2819045608a806f074227aa227c5030aee4efc8b68215042635cc0124115822a1e9c03781150742113c548845306f6237455f44e58bae177c4d843ef822256921d0c41507de04541d089e5089e1394357c7a713dd139630c89ab0bbe47bc45590e129150e8627283ef13de045422783ef13c20e844f4910913c6474ca2743a1822a0fbc22783a113c11aae07f8e808cc31e9c4e54621a26e401c31043ef882a0fba310c20b0c3a58e4111911d0b25138e8559109030e) (ReplayFast.packedGroup 6 0x1ebc24a907314f6163c2c58389275626dc32788391b7d0bde324818f04ce436c11081e3032244dc56a88af1336448c868840d1449078e4e5979b1156078c87091f51375078e0c7979b11564384324826721b6078a110c0710c92063c13384ad14aa088417b976d0962041c8a585d3132e26e489b88b72332529c1c48a5b2d5e44cc52e806d094213d2258c9b903824d1c53044ad8c92063c13390db05ef088403882f71371088603889b9226e22ac533822121c257f2110c071137244dc455818f0c92099c86d90e1044111662ca8bc886e35afcbd9421f833618740dd90fc831f087c1b88071031e197c30e84590bbe064489b8ad5115622b44579195216e4354891936b14e6085c3d3911115061c0c57b88bb232229fc2f887810b2a1b7c53d8631221245b453c94af14f911660c7821f06e218744dd84ad024211643d389c9096226f423c92a90ba656bc4e088770bea17cc8e088ad216e518482b822289631874105875f08c22d8c8a689b510aa498c8809646895b242c483818f06e201c432f861d138611643d389c9095a085c88887032d02470445588ad232a42dc86a84b1138221dc2fa937d244e4884a30877d0eba1d6c8c8803501a21a2c26284c32a9112c62ca86470a1e18c430984fb295e5132256c21f031e1e9c4e489bd0ebe0dc44dd91c1159222aa22cc371031e18740ca89c50bae1e9c4e48745241d087e10f9175024204a486d814b028a04740a981070c92085c038818f0cbe4a3c381847b03b6573c1b886470f4e56fc81f83b5076e16941ba845920524a5c8314459a26e22b4807819102521c0c0da84590e82039457b970f155612542a28b512fde2e8a22ccab315ee2aba1bac9c31392470445588ad232a607c2aa89c5097a40a210fc18f08f601c432f81db06e218743d3845706ea064489b8ad5115a2a4c85b90d5232222ec10f8caf0f02080c065837b0db218e21bac18f0f4e11ec0ed837100e2191c4e489bd0ebe35ac4e283750242094ca2e85ff27c90dd632381db031e0dc43d389c90ebe35ac4e29029041601c432f928f08f618744e181991382470488488ad20c642dc9b8825286e3063c03889b90c3a44dc45688b110f6435446983710f4e4444532870306ea29540e0845914ba1b7c913924b095a297c1c38a1d24c6296c32584db243112b6038818f06e2444438187a714ca26e489b845914ba1b7c23c88ad10f622ac8ca861d0e822efc27e9221020e296c28a84bd278a4aa424a93c108eb0594278445980e20dd452a818f06e244443818479042e197c32384592cd6297a22cc9b9226e22ac8ca845914c21654318861309f652bc8848a5a88b34d2c4dc4375831e0dc4888870300e21e9c23c8217137244dc4559195115a24e449e86470c92076c81f9175020e04740908a5f2b7e1d04a2d83b5076e29742aa85f10b4a12f425f902914b62984252862086e301c44dc818f05ef1e9c52b9137115a435485b8a650fca4e842d58187221a29720ccc4ad0b661a620c7c1990bbe01c489b88af22460bdc0c78a6726d62a120c7c2f7033244dc4579123115643842ef807123aa063cafe819126d60dd41b88a82872b3f8438d43718eda085c89b88b111a622b4807887b0c8e18741b88a7d08a629ec1ca837b08a2116453f86330d06515c7fc84fb2a811166b879081092a168c53c44538c6a56bc2e5916c86e344dc45590e1232a5ae41b8810708be4aa40de88e286eb44dc45791230bbe4dac0c888ad21aa403c85b861d11764b0c3ac941d0be229fc10f8d9914f6512406586d90c62564c53e418fa26e22bc89185df12c6063a17bc07103325cec0ed91371156465432382f722ea11d486d810702a6048438d88f706ea4eb4b5c8553188e2ab427d94aa86eb23dc38d8a5f0322383c0da863330950bde0cc807105ee01c40cc913711564384110870b15aa06440ed9137115a42dc45590e1232a18741ba8a8d0242088c8c8820324721e621bac70b03b61874adb810706e2117c8a4825286e358dc91a42f794ce2b5454a4221a1b2295a0ccc9cb0c3a16fc4e5870b0c3a06644de9175020e0484adb89c28333076c4e5861d21b223fc88091ef0c9a175c4df89c5221253e44e095331385063e89b88ab21c20664871818e83334364529418fa3ea2962038c18f0f4e01c40c7837105ee066487591371156438490190730442266453f8a7b03265e620ccc07105ee063c1b89137115643849019073033208868fa84588333480c87591371162234c456900f216e22ac5428a7f14f61c2c0c9970f242229e42098a23070e1cb436c8513149e08842fd85f3221e376453e418f85ee01c408a973b2e560bb45f383b30ee6085c23c841b03320dc489b88b111a6191c324818f04ce5db4888914b00c22f8c2b28703037a17349dc93470cc218c41ba911522ee2584bf0924b12f90dd6247925509621c420c7c07105ee0454b9d972b05da0b8c5f383b314e2085c23c841b03320dc489b88af104622ac41a91110e06063c31f841308a625f4518838705422c841ba82cb030e041c37d8aa088a7085c20d819908f204545f3972b05c60bb488887030e8e44dc45690d510f624c42298a290dbe0f5c88a849524311d1e0e091371162234c4579123115620d42ef8b21030e07ac886911500fa123c150838724960dd454c81070df518fe17b807106e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x87c03885a30c6a1db410b861d0462073c219958122ea4aa4381845f27021d4c20b84c48867041c839861d06f65f748be43dd843e110c09985a30eda187432888ab232a085c3c986470c9216341ee868309f610cc4b2895711ee52ba219c21f042e168c3b686470d06187432888ad02521e4c03881cf0e361c2c7469457215612540c3804d034e07e48668cd90866073455244338a0e14a4012936500ca40a21eec071081e08c42218133043e01c40e7861d09ae041c21992a90ea6117c1ee44d78c3a1944455966509c5110e10f807109ce087c3c980710c3a110c4b2895712061934b9e88f7129222aa221c4430b4618cc10f876d00e21654a2b90ab0b4a01340d384c7133a1f0c26b45a5888601c4c2b85a30252087c10b90ab081e069c2b284d71339168e3c9973a8887087c3c98071074625944b6890312aa5d42211d0ab28ae061c24a92a0843f06643c9973b043e110c5479457215612540c38423151244249728a8a88470664038861d08461932221c07103323f8c211c8ab21c247d42078a72843f06644a7879300e20e8c2ce821e874701c430e83a30846609c4d185d7081e110c4cc4553899618d42b98fff22da0494091859b004a0254a3f44e7b04e26742a984d789ae2662211d73b0746078c21189a113461c3c273899f2f565b84bc9899889cf268438789a3132e066c30e86350a2a26643a984e68a2b1db48ba87c31d861c6c5aa4423874601c420b840f2e7a5cfc083845f08465d4453e8a2b089f1c2c35c91f4874701c40f18199039e18744a9899b151e295c12a840f0336168c53985ff0c1618441098a6d0372169428a844f07462a222d2ca8d2e9e2a24b9997ab151515960e782550ff5139e2eb86492ea21c24083938108be087226bc61d2dd61932211c0711346286421144ad952a609c4d444a794be1b14559442394fe0394bd58aae843f135c4cd8a8f081e57420e6c11130d506ee3a491852e3506660e6820b0c3a06ec3d38199038b061c2564199838a078c2a9820b083601c40e7861d0c92115c0cc9781043e616c8c594f927b629745558a7b0ebe0e7ca0c979b06f622ac4568f89109e42dc1df8423044a19b4a8284172f3a0b8c0659860843f078c0e281990836115c03881cf0c8e087c20b8a1d071e0e645f694c72a3a3d820ccc20b00e2073c4cb89a7043e616c88494f9133e06644d041c583c6154c105861d0ca222b485b87a7233e187432888ab109e01c40e2841704165e0430e8651115a42dc111841b08ae22bc8d490d50c92129c2b2923115422aac51885dd2ea61afc92184e68acb443488a8a5d0b1e41341e78ece894f187432888ad216e082c11188af23524354118985b0336299452d8a1d21de1afc03d85ae838b265c4cc89a7073e1dba0ddc1cd041618740f1973b0aa615940dd90ab2212061c0e282228377082c30e81bb30b6175c0cd84a68acb187432888ad216e1594aed90aa8acb082c30e8231094e087cc2d44a794ce129c52a4553881e01c20e2c7f9216e43844569683038913269fc83488377187411181bb30b5078e20a8070839b07343d381e2898b288c53c83870987193435f95cc83c701c40f1897f2cb2214426241e3839a01c40e78255108a106c323861d082e105420784c30992168c2ff860b0c1e084c59b916314da078c2a98851073e28cc2ea87d7193a3b2c74f82bf1919154e30e8071082a106c20785a30426130c0e78255108a458c54285530aca29e22d1c2552f1515963238fe114fa528427d84fd14f6160427b97a509f2172c266821309464aba2a9ca850c3a0f4a264ca5514ce45cc3a984650ec623fca1f910114b6132452f851582425ea2264d4a109fa3f8c52e910914c1130eb4f8944839b01c412a841b039e115c20784170442130c5418a31082a0a84532839f1e1243fc1de90c70399130e038841704161d7c261892f2cb22d8c262c4151271130e3af8071039e095432487af081e105c1108f750836115c105861d082a130c6b584c508be1e8c264839f229a2154427910111ce1e0436c88470c9a4e84b858a270b0228a2264c07104aa073c20b88450c8e24fc5118a7f070e5104814908714f2177435f8699183e1322262c25508364eecb0683bd14fe344451644c394aa287423082a1177a3c4478b87a30d7e3c6c52d870d0c9e297a258ce3b220912b685c979a86eb1c847bd42218c8e2e2cbd841e3917e012ca0541cd839e191c109923f04960efc0908675039901c603885df06ea078c110818f226e22bc891936b0f4e26645418af7096229fa038c18f13120dd403881e30cbe088432482670c8e12b410b911122965db43d387030b9a041c4e4979b0d8a21f445589c51382465431884590c26270c27d8552895b26ec4de820b043e0e7cbc089c513821e9c318845727ca398a1bac1e300e2197c1108649031e099c32381db08f64a3c86d92d70f4e09441018375226e2b54456921f15250dd608384570e061924133988d06e90bdeaef837a83c70bdc11081e30322177c0c7913715aa22b445790b722464dac4cc8a732bbe0dec25684b115061db4228945720d612548668a7a8963177c89b88af22464dac0c8887d14f624cc8848495040e29e2256c22103c644dc45690b70c92063c0c882f70bbe22bc891936b1332577c1bd807115aa29cc8078267036a29fc59c8dc92e1e) (q (ReplayFast.packedGroup 6 0x44011801f003213ccbe8957b2aae06cc490891f1b8e2472279c129091e12444bc86810ca222bc89188f5123a23cc27948f5a25e06f4c2c48f38ae626da07ec90b11ea03f40948643293219f43378905123625f4479806f2af6258437b92fc91e7246c314897900e223ca485c7ad0252190ca4c868111e61eb44bc890780e2246a47ac1290c86165c24888f51207073c2ea48f584c61964b1348e99a620d161a2837a895b3ae476283cd1ba903f647a81290c865264008867d0922007c33b80fd095a1c5caf9897900e223a247ac1290c8652640088491003e0064be4812701fa409c34088f3920a25e44969641128923a60088023003e006434089292cca2442471c32924510d1e1a3942106f5238695297a491bb58a47f8967290df0df44378eec91471b8c554489f9522119c509489d89561a8a44dc6332a7522664ba8071122d0bbe13a82ee912b436c1e1488d911a3a6c1b48d82911b0dbc1b18d84911303bc2838bd2864b0c9499d43759eee0dd47bc486f8e4a3f4a399d65519aa1ccc64a485580e20112428c9ef08e6273223ac47509e90f8e0bf83e2909b177c2ee89ac9097086c1769454908f0e1cbf94845840a23a49d14839ab4e5772419c4a10b026172412cf0d06911fee1c390f28ee3140c3b847f9821a04444e745638ae6158a3e1d60921b11e5e36f846f07121c2c3a987968edf041c227476190660bea3add66f084611023a8c491091e13c2046c08d2a051d3e80c907f004a11141dd84e08e8f4f9c729472f8c52066c3a296a28dfb0d2c6b846fba18644ba35ccfff28f2580a330c70b226a212c955444f88de113a325d0a5275d18fe41287f28c7311bc54346218c1e17fc2a1833b0a810b0644682c118ea0b1c71245f587c2442a2dfc52f2c8916ce13e8b448b5f19b41e045ad85560aa433a8015078116ae74e924a8b4b53a48d145a3918a11bc4268a488aa708142a8c84923d616dc58d451788e6572228ac03f0ad9138e0498089208200941da840289af007c009800b0036110a1f8c2a107e10b0644682c30582320a263c46d05425aaa262d3e520ee4f8a256d77b19b9129e7448e35057a3962221d5c529f910ce2ef81bf224a3f6a211c5412132150a1eed60f23810e960c3946522290c4e2ef81bf2f290bde1878f60843f43d418941e3a93644da0e6d5cd23dd069e1c784c283335f043d2410b822a4e7a038c10b034e04cc03881cf0c8e19240cc81cd0f4e5db48889029020e1c0c25e90630ace4424bcd88ab232a1554559887d154907360cc810b034e0734b9d90ab030e5e6c21188ad155a42dc83982f6833301c40d3813302160664324976d2222073c323821f0ace157c0f1421f821619240d3813303325db4083979b116e46644c1837b1162234c45690b711564654038841522221c0c23c87a7039e191c10f8389027e5abc397806d01ca105c253946d081e5fdc2aa83710be212f45f397270baa13d418f91ad074a287210fc1a70216066403881330c925db488881cf0c8e418c2c681e38baa0e24c048bf68333042c0d381cd0c3a2aecb9d85d70eda47bc45690b703c6299c0cd843306f6114483588891559042e0e68199152a1e9c0cc81cd152a01c41ee8a8f082a197c0d38a932f36042c45591952212253c4a98647039e40a4c2b821f08b2134c8e143dd8332073454a87a703322a4c03886c5082a295a10fca892f3e2a320d3c1cd033201c410f83dd042e110ca2b90ab12461e9c02681a712fe15944d444438c9201c40cc81cd043e0f740e786470c3a5cecb82976d222240a408387030ace12f4c1f89a087bb16540e7894f12a6266c54a8255108a5104b06840f082e0884c3190c914e61e9c512986d08ae0a840d380250f46134c37e8f1a843f01c40e681cf0332087c1ee87a7135212b4b9e82551432105c1108a8514660a8438d88f7070e3c940aa8f0487bb087c0e681990aa1087e0388199043e5cecb8289a3134e1b141d1c415132d03e637992a501f1087e0e78a93151e266c22b8255081e105420b822114e6295c512874505423c720e6c1cd07ba087c30e83a30b46108c319876d0266165488487c30989108eb4180d9084622b21d1c1cd00e20f7410f861d0b4618ccae983a30a1e18cc3b685952156069c26387c32cca26621d1c6332ba616548559109034e131c4cf41cd843e1e4c1d181cd08860394b4188ab21c25ab4bc985a48887078c1d184431fc622dc8cc88ad201e175c0e6813307ba087c30e86492cca0e24b579425020e01b48ba89b714aa12540cd91b88887073426b8070839b0f7410f821700e2143c0728fe3115643842d1876d0c6a4ccc0e696030e06154cb2c87532325073630e83a3039a143c07285a30c6a04cc10f87930e16599453e90eb0a2a066c52f44338336577a1d1c3dd0f2601c41d1800f0042240c863841503710f7610f82170c8e187422184330ca222b443d85a30eda18cc34184fb07ba036428b84950b5a061cbcc43dd886601c410f83dd09c6135e30e84d689c716543c9850329565cea262d66514f510ce3c9821f00e2187411891ef1156438426291750b4a10cc27181e32bfa139c26b45a5aec629fa273c19b2421138eb328a78898b110c0388433020e131430e823123de22dc8cc84152d5a135c9088b2b0336105c50e44d7acca103c53d44c5ad322a62219c44307ba) (ReplayFast.packedGroup 6 0x17b62f6837a8f2b0bf43ca4c3785fa56a2616c2fd209d0e5e17e8396932b26541bd4c2b85fa4b12612c2fd28f5307e17e94889307260c1bd47c985fa1f2260ac2fd2ba920a617e882897630bf45d844e189c20dea4b4c96906f5259e4b3837a92c7258c1bd4bdfb06a0dea4aec95d06f52f26c12837a977b0bf4c1c41ed85fa07b25dac2fd22bd2eb6c09837a97570bf4af54ba785fa48225d1c2fd1d692b8617e8ae0973b0bf49ad472b8e560dea17ac2fd05e92e4e17e8c36971f575c1bd4b8b85fa4aea5c4c2fd18552d8e17e8d18850b0bf41424b51974e0dea59bc2fd3021288617e8a2096530bf4a5f4b2185fa5eea58dc2fd2cc12c3617e9090828f0bf40a3468985fa1a2257cc2fd24492bc68de837a95df310c1bd4ae985fa4c5a56ec2fd2d292b3617e969295930bf4b434ac7ad660dea562c2fd26392b0eabe837a951b0bf4a8048a785fa229a545c2fd2a4925264a4837a950f0bf4a0b4a7185fa4a4a536c2fd2079296617e92ec94a70bf4a094a4f85fa501a526c2fd296d236e17e88da94930bf484d4a4185fa428a51fc2fd20892296452837a91d70bf4475492192420dea376c6ed06f51bae375837a94770bf47eb433986720dea19dc33b06f50cbe197837a85130a241bd428f851e0dea14fc2fd053d0cce199837a86570cac1bd433d867a0dea19bc33706f51146228837a86430c841bd432d865a0dea198c33106f50cd619a837a86530ca41bd4327864e0dea191c32306f50c7e18f837a862f0c5c1bd431d863a0dea18dc31b06f50c6618c837a85e30bc41bd40f181e20dea143c28706f50a6617e829885370bf414d429785fa0a5a179c2fd05e5040e17e810286930d241bd46f38de60dea378c6f106f50a2e145837a85270a4c1bd46f985fa1be222ec2fd08b9115617e845487230e441bd40ed81da0dea079c0f306f50bb6176837a944b41ac1bd4a1f83b6453a27fd00f09fd03de07b837a94371e8c6cf4a199efa37c41e78ebe940b5c1c01242ff800a2fb417f8b9893fb18bc3c840f581ea24c24e7d4c725820c3c7038fa70b3e3eea2a9cfad1d9e0c347b04283982a0a0a185ce771c3a0c3472942ef8616154a008c01105dd1d3e008874e8acb00442b249b180225b724d6c01127fd138e00884e28887004422145bd802216f24cac0112615261e0088cd6930700447634981802230924bec011219125e600890b289c300442704971802261c24b6c01124e525a600898548f7300443dc49678022619a4b2c01114d9258e00895e092c30044aff495f8022568a4aec0111745256e00897428fbb00443ee4959802246ea3c7c0110f1d255600893ce92a7004492a49518022450a4a7c0112a99252e008935692930044a6549458022410249ec011255d24e6008907e926300448fb492f80224052388c0110e2124b600891da925300448bb492780224462492c0112031235600888d49247004480d492180223fa2342c0110d0900960088024923f3b447c38f628e7f004439f491d8f465f9a48dc7732e49245e0d881b5009a515a488c47d1221244e0379484922330cc732490d8c6254122acc7a50ab252ca485c3c70089241e81e8346920b2a0c36f8a7a8ba300442e885cd00c241fc81a802491eb00442ea90c9047e4032273c06f11e628bc51684e7144d23ce0378a2f10ff03943a8d4a513f11ce69dd90db07825c9a34acbf523362d12340c54b132919f619690448cef00b415b86948cdf045475545ab9eb235341808f388b2f2e3c5d58303172515a65c8948315dd0c2e18583111f060f2c7ac45538aa621fc1e5830d1a75154e6b4830d1a91147e778830f1a4d124e01f95fa8737124c28f89090bbe0e6c4bd8939122e01c4578892a8a3f105c49796590926245c038855312550e6e2b4894109260e6c4b6851f0f4e25fa28fc9170bae01c4a5d892a8737245c2498071125615a44a087a70a3e0e6c4bf45699272124c20789090bbe245c15180710c3a5f3c495451fabde42aa249c49312e913ce206839889271eac48b89750f5a0d0a248c27504e2147c9c6837a86830d049c7837a891f41cc1bd43dd8cd24fca11ac5fd278d0796008827526b104a6a038297008e23a207ed5270e721e42011cd0d2495007e2898aa680331c1475683cd1d6d00460088019003e1eb411a401f802204a400c85770ad219f433b92d50e2e041c24895af12f2246c49694b9037a499200cc48f003e515c00c8979123625c40388fe3125a22ac3d395a71301007e00c87af003204a4321801f29325f244bc891b12fa24b41ee8944803f00640088129003e4b54083812101fa25e200fc01f003225e43408011025215ec0118107024203f6496890d24ce246a011c9790252124c24885710e06008c1be896112b225f42d5864c804719bc33e86f712c224344ac891b12fa1b7c2f080711cba35fc4968359037e249200fc01912f2241c130401980221eac753401181fa243448280111236061c2478926802303f409486430022165c2488019003e01b405187510af225e434085df23de22bc89181e5037a175200fc01f158a008c4bc868100e210cc496402381fa04a4247801100465f44aab81b312b231c4a49857518e5007e07e8129091e0044011801f003213cc133825d2fa2555cbe281b3124224744898079038231cc9168575123d13ce07e8129091e))) (q (ReplayFast.packedGroup 6 0x1ac4bc84d50bfe183c4ae854880570d14143888904e20a244988255031e153420685651fd606c488680f705ba05bc2c0904b2fea0f0427282b3004a25a466b845720b2408c35286dd00561c9c7ae402b99a23f24706802b1f811b7622b8f9a8acb0d14138828912621534bfa84e50c8e047408c8153047e00942cd85d50d6225747e285651ed5139613880b500e20d14144893104aa13943818647081a2d7410b8bdf12a625e4083811d024200942cd85d5097a1ac491d861523de22ac8ca855513cd15963938fc2868b222407b818f04e20d1410b847917be159436e85450aee5fd43d8831f17ce24f4463828f12f11ec62bb97f508f22eb4b93873902a6231a36ec33906465caa2b2c4790ee6085c138804f117e25e40858bad023a07921a2c0f7016a01c438182710c8e115c36e834528f21b4c17d86d70016006c10a856513a627b44d5861b070e130c4f1858121e255540b785f900da287c40689de8dbb02d403886d9109a09543d88b1713b227444ea861b0ebe1b7258bc9ed0c362c5a5dac6bf1e01213636c80b5109a259258bc7fb13c5259603889e0909b01c4272961913d91396272884c816b063c1388647016a01bc08a888908ba115c07b831f0672085c23c970517be30f4463811d02425fd439c823f02a6151402788bf004a166c1da85d5146e20cc4acd0cb138d245e7b68f0306be3cd2463d17525523fac2e983c12b5e5fd2444c7a7031d1fc62308a908e7f1e2c0c787a308a65fd431a81150cbe191c22a8af9042e1cfc7f5917525520f042e697270eef1ddc5c9473f94e21ce40a297f0816b063c3d3818f0f46245c08c80b514da21bc07ac0f5028a054447440f5823a09c407a89312776013c47481550e7d02d648b818f0f461e7c44497f504e224f44ac800d0096013c020828f05120f0c58b88c70fe20cbc05a48c7831e1e7c3d1891711125fd449e827112b2012c0278289001a0a3c1e189652ea6231c0ed8418918f4c544634b1784b2095411f93152ea6231a4acc1190e3a03dc08e87a30c8e24c4012895302a2166c47497ef12b924f608c811d031e1e8c3cf82710c8e5cac82c90230d6224f40128953238924f608e8271001a013c147873f02a6437a48bc18f0f462224bfa827123563fac48b860f0a0e094c4bc81d9039e076c025804725f224f414788c707822f9a48bc18f0f4609c432389170012004c0ec89792552182c38e906d1de5245e0c787a31fd62224bfa827112b2245c012893d051e0a241b38b1717ce45d41e04b178e3a3bca49eca6d1de61acc1b38719059a1b1c474491784e2063c3d18feb12b246ac3cf88892fea191c00582152c4a23542b286d3204617340ed86690c2618c4a1988c717ce31cc1e084131769231e54089eb15222adc4e384611bfd22260c785770242140cad793bf0ba61e7c3d182530bfe2222229c5030aee4efc0c786350ece114c444c215190521be34f8c4889cb442427248038a8a150c34f85050df1063e43787ad111221bc0c7804f28ae011c8838635100604543c588550a9213ec68689eb13ce278c60494471fc5200e138818f001a012c4b2888910de013c0239107118e01c44e38abf153e2ac43848917145e200c1c58bc8922f0a344858a62918f21bc0c78889009e515c02391071a1a27ac4f789e713c63f8cba884bf1156041c8ca90e124f64fac4ef917512ed22260c7804f0082160427c418f90de063c2c08889118e24f42c088c704e2346c209869f0535231e57c985d052d22262c0863504e2191cafa80f7171e2c5c44490710c0e14144a9914f144a1c54195837490df5f5c3d7418f90de09c431a9457122e063cafa80f7171e346c2a4920109f61e4422888551a1a27844f589ef13ce185ca50418f90de245ca2b863504e234446828d1b053e0a5c334866b0e2a063c28380ef0a91063e68c84171a3618d468289531a4e15242a2860f031e05540a9912d118d34a669c8f83061235222d5cf2d0b560c2469d418f90aa25e422f845522ea23dc68689eb0bae063a693c455042e4e441ba81492225346631a8d189a3718d408a8d198f22475c11a92010292057c07789530495344634f8a8d08260a6a0c7c18f0c2e277c9c189ee9a1b27a4680c071156d245e31a82590b06196a1d7d877075e11fa437c27120962c543d7910d10de006c10a856507c2245a437d04b1a0221ba684c4d52051340688686310d4234042128015050e105c9f14d0195f224f62098a3e90df09c44a9904b162a1ebc31885950d42191c4ad802515f20a7410995f507222e3c49e9029146e3404290837586ea21bc3938eec9a032c543d7848f01ee57d432386830f0e0bec474493d8ce6141449e4cf393be27bc4d589dd1fca278266ec34f1e85335e07782152c49335635b8684995f01c455e4c8d95f21502641c647276609c40128959009e150a63ac3e107aa48fa61ac171186a05ba639c47908851fb6032802485fb43043f642f985fa0be2483c2fd120d31c617e937298c30bf4bbb466f85fa19ba624c2fd20c104a617e812890970bf4a0f437b90960dea44dc89b06f52c5e58b837a988f0bf49cc401180220dea3d8c7b106f52096412837a86ff0bf41bf474f8e9e0dea3f8c7f106f51886310837a98874e4c1bd40f981f20dea4d8c9b106f51326264837a8b7f16fc1bd44d789ae0dea221c44306f5) (q (ReplayFast.packedGroup 6 0x12b40b98ded079637da0b9c3c91729038608a806f03ae191c0b980e10f16244c22b91f12e0a103c88884272eda565c1b885672e0105ce0eb83270f16115cb93891281c3075c3238173064e0ce419e8333022a0e6c018806f0f16244c22b865f222211e410b80e10cea1664a8294b3076e0eec29194531276106450c82e112aa099c723834d2b8d03863238031022a01bc0fb839304ce08fc0a9812114325ffc35885d501c2001213ecbd1192507de08a88c9277622541e041f587ee16b20ebc173067200c417381f703ae10ac0fa82c083af07dc173841703ae05cc19c83330062165459e8719064a16cc13e83c917d10c9601881ff064910ae08a89130cbe07dc39d82e7082e075c322878b08ae05cc19c833300625b642ea84e70856129c15d8719222a13a439544a7894e00c238cc031127a274c0cd8a2c8857045432f864502e60ce41cd803100de1cac2c3895d0a461ac421587a489cf244c32282e7082e5b640fb81d702e60ce419980310c9e114c15d84a783fe0b02229c60f13a627e45118b1d144d07de173841703ae0454489865f0c8a1e2c22b817306720cf419984270862565c2d687a50d8e07dc2ea86b10e32193c47985670ac2184c25397eb03fe114a253c20102e2414c0219115094e00c427389d283ef105c0188115030207dc1e082bb2a0a183c4e9850f221a21fa173c1d7022a244c32f86450f16115c0b98339006201bc13082c1084e10c4acb82e70ba606041e081df2a0a52cc030852323f90b064a682c085cf04540eb841900de0984489865f0c8a1e2c22b817306720cf41998031084e565c3d285d50d8e1ac438c864f11e6159c2b084d3186a544417092bd222a06546e441d7822a244c32f86450f16115c0b98327067200c4037840f081a11dc13081d7121a10c4173878b08ae244cab586c71496045432f864502e60e6c03785d52fde257438c86850ac21a749368612921b00c420183252db1075e0378261006204541fc81d7089617fc9f18195058336e46e84173864e0ce419e8333022a01bc160890d036a2d0c4b882610f16244c22b86450cbe55ac23b86c702e60fe40bd983d089505ce20685952db240a4bf7871929f223cc2b3943702e6315c15d899292e30b0408a890d036a1654037864703b61e2c48984572222436c8ba86c72fde5024133490d881e0b060c38339066624340fe81fb0f16244c22b91f1082e0b0449ec60f13a627e4a088a22921b1e2c08a81b50b2a10645a1832706720ccc1cd803100de115c48689130c8a5c9c130938b1ca24f74170803f127230f43d18e3a921b06d4a8d890d27c924ee8a882b08fb300d451e859f10ce1f64074893781ca2ada479c6432ae9231e018811510aa23ca291c5330a4522262e585990d6e25720c1c1150862060c1de484d80de1ec23f5c3cf1b911ec60fd82608f1f3a940a782ba8e571cac7758ec9079a376a395c72b1f260f24708473f9c46399c1e58e8e8e570f2c1e78dfa8dbb1824acb844a8d4b5c04132460f80de28ba2b2c031294a0392229c333067a05ba1a2c06f15610c965ac8b3907922daa173cb59051b2ce41e78b84849f04540e2cae90cd60c920c4c06f04c1043e3d3845c806304540378a63022a062408a89dd022a0714532861b021e299c0188997040a5e0436e8a5d14c244248868a5b030e42e43f541c5822a043c5338031132e0b9c146845100e2187406b824f040a1b74bc0822514c2297485b9109115a1fac52d418988a6093a087c115021e1e9c532410f822a00c44cb8345049e043430d964114aa2774933860e80630a34038824f040a04540188a610d4a0a34038824f022a00c49e48a60806307141468071049e04540188a5528220a3408a80310f4e299452a8071049e043c52e83a51649043e8848b1d14b500c62ca82e70ee60a34038824f040a187408a893712760e6c3d3840f14ca11744dc9267226e22b485b8501044a061c0188189074a2974087863125f2260452f43a58dbe0e920e2c28d00e2093c102861d0aca1cac0e290aa8e5704545308a67051a1b762eb8071049e081408a94bb0d4b2d0452a860f881e26e22b2c11514ce0a34038824f165a2992272caf90a91114e03889dc85cf045422982e709ca299c8e689dc89cb1e9c22b4453849e0d16038828c85cf045452b428d822a2772127c11513fd03d62da95d9119902d68ec8ced026a350a035c69f0df100ae0c780b500e200ac3d1806b049e0a34b9580f5111221bc16c840d16ba0a3a146c02b0e7e1172127ca71150e2b1495488c70b9a2f9ca55845c80d7063c015811500d62a1c1ea8be680d704540c787a3005609c41a2824f01ea0a3417386c710de114c38c86b10d6631d403542e784e2063c3d1811501ea0a34498972b005602d4038840516ba50b40ae828f9f3a3cec1818f5c81eb00ac0c787a3068a093c1388c63051e03d44748feb183e25c41ee428f831e1e9c437424f84e201044a989310f1e058c0ab829b0d3e23a2035c95300d60092015c18f01ee00ac18b832f0656093c14787a304e20d144a980f505ce24c21a2c11919ad093e0c7802b07220cbc07b88bf0e5615140b481550f46093a015c18f0f460d1414480b500e209c401589e70aee048442d402b868a0a1c1388289126209542b28feb03621534bfa80f7059e0b740b78581221a412c015801303b2) (ReplayFast.packedGroup 6 0x17603985950b36578c16c807300ba01d6527832e80e70b642ca803b20960f1c08a83e107aa0174197932b000a01cc6178c17205a2c046028b4b050a1a5c51680df02f22a7403e80d280e71a7c14d80270b2a00ec825826d182e40b45808c0516960a1424489f113ae02c40bc807300fa067202ec5f90b2a00ec82586070a920ffa01dc03b05b201d201dc03b00ba165452281b70a62045460d41b780ba06dc20e405d836e00ec02e8595148a143c2e588bf05ba13dc297857f05d619f4331874518aa1c9c62846638062198a33ec93713d10bae2cc859b168a30045f68031079a395c5f441b78076013c2ca859b07c206e203ac03b0b2a291430385cb0bf21cdc33e82ea80bb00ec02e8115117e0b3c02e8115007622fc20b807500ba00ec08a8af9063e001419b80e10c0e165452285f92aaa01bc133834b16bd01d62cd859500ba045401d804f15f206dc0dc859908a20f0c1958075006106de01d8595148a017408a8af9066e181c2fc80e12aaa0cac45f8031009e166c20684172b2e06dc03a8389134d017601d8595148a172c02e8af9147e104416e86e509ee2dbc2bf826680bb00ec3ec84ef05ba22fc20a8c410b2a00ec52282dd009e13bc5bb874b1ffe27dc138860b0b3617345298a7706465894012805d0112222412e96db04a5294e5fb8727188927de2ca8a450c0e172c2fc8737065a151a3ecc03b0b2a29142e584f70b0215fc3ec88bf082a31ca3ecc03b0b2a29142e584f70afe160429782d9082e30ea372c5cb0b024e9224dc25d274e0982175d555073100ee3ec83e100750a3658082eb17d900ee24d803b051a172c19684f502b25da224dc7d9093604545f6449b80761f6408a902d093630d40af8b6e893716544d183810fb21654143838f145900ee2e584f50fb200ec24d841d822a42721ffcc270b2a0ffc8168aa680771f6414681150dca0a1c2ca89f7154e0ffc585803b083a566c5fe43ff87fe2c024fbc7d9022a40b2372c6090bf21e44529902d0b2a2a9c4fb86e5184d294e2ca902d154e037c58047d995fe21fc1388a5315fe01042e584f1159e0c7c59c800501c201bc19f8b0f03fe01bc07087d89673182c303859b0112053c0648024961f099c3ec4acf95fe2c3c04d808b159e2dba587c5cb15fe13c45b78165257d2bfe2e584f495cf2b9c58783cd15fd2bae5a98c55079a30323eccaeb16fa2dd428987d894a7172c59c832d14a613d259cc5cb167213d261dc26716fa2d9c3938b7a9673172c278815b051a5da419b94ff000a09c4acf8bed066e0d3c593428d8b9630d42c0857f167230ec646884b09ea027c133828c991b30ec59c86070b9617e42a48a8d008213d2641c2db17412e160028b0106022fb259ccc3b067e181c2fc8c830a9232341918005186a15fc28787d98b2a2bac5ba8b85167202c43ec4c3b986a15fc2c085cb082a30ec27a4c8d986a15fc2c085cb191a118c27a4c8d986a16042bf82630c0e17e46418549065e0384afa8595191a2fb457d8c9380e22af453192f7156d323613182871919320e138859b0b9626c4641808b09e932365f68c6f0eee01c41c789d299070cdc61a857f0b0231ce1338b6e9877099c1388041187631cc946832d2b3e00145b3834f162531ce30385f90a9203845b74c3b8c0e17e4146854916de04545464c358b9613c2604c479031d0a361468c0926f204545b7428d96b22dbc0188a6f0519302694680ff16f92f7e6f483051bad2ef66aa87251ab12dae79f92db1ec12b165468c8c8a5714fc82e8bbd20d21e14295453f8f1214fc3de4a758a0615acb0e86b120b51aae3558e3906be4c2231cd3110c7229d2272cac516d613925e8cfe72652254a13fc27f18552f2684580a0975b361c67440fbaed203ec29f80b91fb22b263c28bbc85e71a7c025829a820b2b1421c8ac5159204141794ba7826603ea2d7c297053200342d74b4f969e3d725cac5372ed12dae0f6800b2cd12d062a585d4964b25148e28024962f11e49e241a1a2ea068486d4ae9860a378239cc4790e7118e61f38638913b045420c487581365672377c1c110e90a4e377889c81f30a4c07c49fd80de27f2337c66f063d0dee228837a907f011c41f4adf98761eea563c1fd1a4518ee31d803092c3190c4b040dd81ba2b1a4cac6f113291386ae284e091bb045c38788dc869350f41a44a87890a4b3a51ec34313dd238600588e0943f00145f68303184d28660d983e491c3003c00688e093b30ae465040a38a0618b405149d5878e0d0a4e8c8bf1096293c2a245eb8bd62b7a4c0c34313c525c602c81e4816b02d414a495d998e32cc1868c8e8e87394c3a18d0a929b57d42a2493d80e2274a489c9390891147e181851f06a634ca486cfe313de4ce44ef4895842e115243fc2dd174d1e5623c87948f672a0403889de8eef269439dc07113151c665628546886b10d43bb4397963605ba0f3c38d0c5a136409981e10a0615d41cb80a38396079c05141cb80b2072a2d9c2050c3a4d1401845ad82c6055c3dd44e79b9637343938dbe895b076c98c44a79dee0d5c7aa40a789b2029a231c1f904cd118677184db193110ae49387a4876f0acc15d81fd08310cf6831897c86733cdc7c283631e0d0cce20b81b4864f38fc1e58e4e864b1ecc00042e793de26ac4f6846313d507de230846f1529075e38f8b8282e7)))) (q (q (ReplayFast.packedGroup 6 0x376a0dbc06f139a27a448689ea833f01bcbc640ff88aa093c183819f0f161e3407f801f005e2d6200fc6070b2a04542b48af90a920cfc0db830f0d2a007c5fa40ff849e067c3c581150c7603fc3378df914760a622d5c0310a3e34a42d583cd0edd18ee31d83070f0e1e3408a866f18c6105c01081b517162d6a337c63b085e1e1c3c680310cde0082355c8211d7d093e22a878d0f0e067c18380ff049e2d645ad8020849f067c12780fe8cdf2db459d83cd170d0a6614c912c8c7703fc0cf4311885e19ba183c19f060e1e2c22a863b033e0c1c3c59309062211543c3878d04f200c41608a6f0042198e5c383cb16d918ee2179308862311540cf831104f21e2c31d4431886211522d7c5af0cc63e541e48e128cc70f3c1e58dfc8b5f3bbc6ee83cd1d99067e0cf878b0f0e1e3401881151d322dfc5be8e27079e0f2c6e68e6b0b5e2f3c7ec87ff1492424c22a45af885e11520cfc78b033e0b641c18e5c85332ccc414922e833f115408a878b033e10bc2d7842707ee1aaa0cfc78b00620454590884b033e0a643358297001644b43318c630e7523964d58071138d129e1368cdb00e2218a106c20d041625ca106c20d13990d46253835106963caa46ecebd1dc20c0c75848c3891200c2460c17d280922263449456828b048481197f50f76051439c440188024c62333c667139a27bc59189e88ccf00c4105866714223f8c80391ac8ccf00c4a528666819f033c4f548638542277a42fc7ab0e3521767018ecf079e3ec23f6d23f12f21fb44be482186063aca3fbc09712f91f663b987ae8edf33dc6f3474b8e760b3c3b7874b1e520d4c7e4476f9c1a0d4c6f2474b879a3c3c1a98f908e773e0c6f983cd1eb1147e01886630a3e33dc181948d084e0d346af46a987ee0b3c2d7451f8cc604540188d371a7233d41e68d2f084e1aa42d783f70a3d1aa6167851e8cc700c4180830f0cc518f621392ea833b2f0431e8311033919f64de84691395036e26d80da8cc73d4c33e8deb0cc62c8233ec3c715f23d341e68f3910fe32c433185af1ea20f9c1fb97b91dea217435482bf103a2eba331c2d907063cd231ecd211ac20c1c69a4435818202dc56f4277818a40da010c429085e10d2008d7ef0021003e13b800f004228622adcf47060a356a2abc0032d6912b678483cb1e39122e6478cbb0796332a041c02d010651aa07ecff901f90ade138827506810a1615b82848913266424489a7131601744c8820508e226945c689a30916061c4d289a70c5247ac403812f074a22ac4cf864d23162672245c9a500ba2644a08898a88e31eac23844898f4e11c6238805d132212244d2898b0c3a26a4b27899888e3103c23844898c921eb44c589a713aa265c4d4805d132247ec3314471935211c44d387591312262c02e8947132111c64c489a90f5a269402e84ac85fb11cc46e422d989e1e6a02ec7770c7a26a44c5847100ba08b41f3841113261dbcb3c422d80ba18f44d4898b045a11c202ec2fd133618f43bb89890f5a017217ec4890c7a1ddc245898b0eee156c4d1863d1352269c03889d5132e10244cc82fd0aad18f63d587768ab71ddc33e873b0f261ddc315898b0ab6266c238848900ba46044c4455b93321e4c3bb874b09125d7c4d387770c7a155e2ab855a8e971e4c42a898a8e771e4c4c5873780e21b96204804485fb16744c5877704ae26244d189a703820bf483c463d8eee18f433ec7ab135118f63bb82570f261ddc4c487ad134e1dec4d4898b00e227544cb85a30826264a2adc9a9133e503c8fa45579312269c4d487592af622cc4d0899d041212fc4cc90db24ae2642245c649131627541d1422d880e266202ec1e10aae122c4d1898b134e26a43b18ca3030e23944c8805d13323e344cf91090459017638089a900ba076c815855b2f0d122e0f0898b0c9201144d389a90ec618f42ab848b133e55ec45989a1133a0824331c4091331155e4d4826713121eb486c88f9216e43844c5820b134e5a3cbc189a2895b411c4c844898f5a1dda238c79310a9107608a806f12b10ffe3b68acc85d74a348bf42b785d63c7c15b8cce85d70b144ec42e9858a0ae46534285850a3b72148c2bf1c290a1675182bf192109b649e8a2e833f523467f405d80ba26a20ceceb3061234820bcc253072612b206fc1332edd036e35486c109b62304461885f0f9a59b406d922281a7221c2ab4075980a2e641e48b4a80e722acb41405d80ba01cc03a80d300de099c86d8991131216cc4c540d381a61cec02e40d3932201d402e89891fe6266203ac05d0062262c0388075081e26444cc89a7294a11c44d1911d2b3101d63c9877b05d101ce4cd805d00de262c3bb91cd132101760378793019e263201cc2cd073100be02e82d916c20cb40239429161a309c02e832d05b2011c14d866b16c2212c1ea807305f2001451085950076412c8168c2f180a2d2c6108b2702f2305c0cf802f03c245a456b402f891200e4017886310b901ce30586091ba6112202ec2d900e601d402e803106561fdc60a80d3033a037c0dbc0310b32166c2e585cd15ce208421383c107ee0014582835f15e506762ca803b209616642cd8c3f15d62b8c1488c4b07820fdc26d8bcb057e28d206fc05d05b201cc195829700165b5c3358309225a0012069cc15006216642cd83c31dca2bac57383090009) (q (ReplayFast.packedGroup 6 0x115c888870300de01c4472845d195e00c406781212fea2ac407c914b02a6052c57b84f709f22adc25e84952212404455440f98232115c08a839b00de17342e9823f12a61ce4049831909ea2b0c9fa8774819f115c038806f195e099c3bb90db10fa10748848aa88187001408a803100de030c22b80cf0c8e073c657885500e2452cb828479134a5db408392eb10fa1c0c55480f9156e066ca568745303e16d42ec8883153e03fc32793df03f22d5a07fc555156103e62ca91092add034630586dc819f103c002806f0f5e033c03782630c8a105c068806f18de336c1cc8b672db238ba068c0c3000a117420b80cf118601bc07080312f3622ac456812f216e034410294a50a02616cbc08187033d03461318a1513f221f4362838f141a0394c2b80d115a604b41cc8d7481a3165432285632a460e64829980e819f001406780c301f201bc55e861d02e62a0a067c0c301f20814002845d08ae01bc31487af082e03fc087819d0ca222b485b8225038a00c485b85010316065c86a94a512d625bc2b28a7f0dbe03440e480cf28c21df493284d92092044c9ae41c5818618a432888ad216e14040c388ab025e08141d2819fa21a56aa0ceca7d02e7583c328410f80625294314845d01c256442298205021e154453c410f870e17748799349120a29fc07b8c0e81ff105c3148205006201bc540860f01fe0d14ac88a9f192e336c35f846d23d6201c40490b7104644ac11182c907920faa07fc4170c1e0814037810f01fe2cbc54f410f9502117c9068cdb1016045c41b837881ff026c20b860f00de2a0408a865f01fe0cacb92846d050903fe20b860f00de2a0448d84c681f3030c0378a130062001450a86c51422165422e86291406038408a87af0c8a105c4fc80f9141e564450595230d7e0a841c38f211e0205a471b40f993f2194445888d3070e1c3492584c3141a03fc50540cf84622a749f688051155030e067806f13d600144f6861b08ba038448a891908ae04540619705139a103c4ef841713a603e44f38b2f13c6026c07f89e50dbe13f4087870d244240248e78883232a1a3435d887b21aa22ac28d96230efa3f8c01a875d0e6a4d32087c61b097a16d427a91ef092a123207fc09b01ee21d484f85810fae238414e873281f35c144e989cd00de27ac30d80e12b22278c2ee864d115622bc8ae91a9070e462435f90f30b861b7c26e89e5092a03dc1d440c3819e0454322806f13d600144f6861b08ba115c1cd8031131603fc0e791112eda1c0c08391c1115622b48ca900f0186418c4f185d5205249142cd859913d2279c3a2937f0c3e157c38889ad030e03e44f240c3819e01bc4f5898b000a27b430d80ff238222c446988b72332103c0e7845700de5db408391110e0611e410b898b022a197c32289ed08ba00c457d9279249601b44f293df06e25c9c0618319063e3b0c0b940ff80de27ac4e6840f2c82277a067c06f000a1eba061c631018640a2010d10913d1007e4aa82e0800b0084067840f000a114401887a7021e061c0cd90ab003d033e037819d019e1ecc3d3800508a2278403789eb006203fc4f7419d800a0084228840f139a27844ef8b070d5d033e20780218f4e01bc067800508a200c4037819d004223944d589bd239a26ca010c005006211440ce80212b962782010c031022a215456a8020833b272c54a8ad513dd043e08a804510aa00c42e0961b23ca281a07fc41f22e6179c97040dba8ae103445f40218b66281a00fc11513d221540228667151d00660ca8030800b00840ce80ff0f161e1c3c68031022a001400f8adf01b6006442681fb0c8e225444481b481b71e343c3878b033a008407f8005003e3adc56f8031022a10c40cf8705079e42ac06d8031079e2b7c03788dd0b3e043c131815f0d563b9a087c115021e21544f4419f83f6425a06dc5970d11007e07f801f03f6045457c94570369007e08a878d0f1603fc0ce8021000a1e1c00f884b008e2cdc06d804708aa04541cd8647112a3f645d58b9d181225e206dc0ff00de06da00fc11515f211542d5851f084e34a443f86a9122e07a434883091e623bc47998cab057e036a002c455022a00140cf8279067e071428f801f17f9071608a833f0b321154018806f1096011c59b824f06060714575424f808e2cdc08a884b067e166422a803100de2d1460083cd17d2071646495970726102c130419f800a00c456f8eb714de1c141e78ba906062e42010c19d0f1600c408a819f08aa10bc0108a6f067e0bbc2b4402181fe067c3c3878d08aa0084323884c833f04540cf82f5033e0c4413c819d0f161e3401881c5049e007c575424f822a067c018878b033a0c440e2842915f2482c3c3878d00de093c39d838b0e9628bc1368a2d0ea2274a127c031049e09ec601802084f700c413d83cd17d6008213dcb470041093e18787271a9633f41e68d64838b04540e2819f833a1e2c3c3878d0062115421781730b5e0c3459e8b3f0041067607f806f033e06740dbc41704c1067607f819d04aa5dba0cec4550c8e067c16c80ff0f161e1c3c6811500de099c0b4815d02a245d43d38855036e1654010819c836f34343d989eb2f8e27ba0cfc0ff174205a40ae815108aa067c12a91751139067e07f806f0f6242ac3c58031022a067c3d381b712160e842b288c701ca283413d819b13a2) (ReplayFast.packedGroup 6 0x1bc061801f04c2001200cc04115190016002801908ba038200cc00508ba00c418f833703120a24145814505ba0b3c0c5810f003e030c002811500de1ebc20680cf09621e8c0688019033a065200cc01909cd0676322911522163d3c2ff819f0156511461e41458062062416e810f033a051419b817517c2230a0cec40d0311062e01880c307c600c40c482cf031506560b58c571185062e018804b018604540c4810f003e00141cd818b081a065422e828b168659f49c584b1032e29442254197924a1ac4be0419588ba0c7a0c5c0310312043c00f8005089a0c7c20680cf986611f472a8e43069638ca018c0c3022a033c0da8189081a033c0a280e1021e007c0618031022a16540c587bb212a425c5a1817b032a4f74018810f019e051407087bb0186045484b8e510312007c170952f032e0c9c1a786fc832f38541aa8d6e831716540708031022a065c217842903162d0c0ca8e6527164f740ce83531c2906760ce83cb1d2a1c9c74c419d9cd21c9c7354197822a00c487f8910832b198c5ad418385f61c749cd40cf800a00c422b80cf085e0b02067c0cf00620b040c1810f006236fc1e78e608307060c0028457084e06541a68dc4832b00c41e7834d1d09060e0c18030819f043c70c8195019e109c2178e1f069a385a0cac2c100610626002845d022a030c44e810f003e0014018806f01c21ebc322818908ae098423b819507fa07d4b6c81d50582182c18f8c3c832b01bc1308e2f1c6e1c9c71c418980de00143d780c3113a043c00f806f08ae098423b81891caa062c1af8e3c831700c418f842f1ca10626037826100620d2c1a98e43063e10bc73241139682100a087c10f3006044c0a2810f0bf217dc1c896d8821f062c061801f0312051418c80e11c9638e41b18e97021e0d7c740418b8316065400f806f018609840028457022617dc0a2832b06320cc40188115072205343d7942b032e348c160889d084e41940ce4197822a0e6c44e847709c5065616f80c309e622720c5c1130316030c00f8189022a2ccc5a181b50c6216a40ca814506560384351800508ae01bc0c386150bfe0c64198839b00621ebc477889d149611dcab58711187a0e64098839d026605b42c3865109b222b442183d118ee19dc6b886771c5a0d94719419580de007c0a283310722049cb61840d1afa343c64081351185062e002845701860514195801f031601bc13280310582044c30a8319000a109c0cb81c50c6206520e2c8c300de23bc4829641112d065e279818b82260514195801f01860014018806f07221ebc0cb911508ae098444e82c12ad60fe40c5819f8bf217dc2ea86310eca23cc2748a36832f05141c8832b0632007c061803100de0984160819f1139044e00f80c300de09840378005028a044c3d780c3072222741958319032e07120f4ccbf194a1c841748e2683ab1914201945d2db2220430483670f49071601881150582442c0fa819f87ea06760188195832a36ec6e2419788ae191408a8477309e06d20c1ce4f079e36f2089c0c3022a044c0c181970226030c00f814500de09941958031022a06d4b8c873e832f065c089800500de1ebc061801f04ca0514195833101c200c4281819d0a9201340cf81150ee659f4b52916c832f044c03780c3003e09940a2832b006206740cb858f0e7d065e061814500de044c195801f04ca065c08a81b5174a05eca7c419f87321034488419d822a060a0cbc031022a01bc2c5873f030705fc5d241138732030c037801f04ca0014018814506560b043d78645022a1034acb818308ae197c213863d0c26044c1e0855903173a3c3f58e228227191400d8181022645b4b104145800a1172089c7730c8a166c0c086130da215842ea410f800a01bc5e640ff8bbe449a07cc5cb0b323352067c00508ad007e067801f00de00143d780c3022a0e6c22b845d0cbe11e48ba92a91fd64f140ec894901f203fc0b2889d08f24aa42e985cd278a03848ba8647022a0e6c08797270f760e4c144855911e9043e23c8217063e512c17040ff800a11740708457018600c408a816f2426106416e872b085e16b207cc3911139033e00f806f000a1ebc037976d08ad007e00280c3022a0e6c01880f9047e076c0ea845708ba038420c801f24260b7416f82c1086a10bc4a9803d0f75007e03780050f5e033c07c823f03b6075422b845d2222007c12481d90452045457d80ff06325c9c1b8855f1cfa38d41af8e4681ff08a41cd8e5905c2157c144837112d1007e11481150736046409097f50e720c6418f878f003e274a07cc0cf00de00143d780c30062045422b845d01c244448a582670242054438181070c8e23944f689eb13ce177c30d874123de2794456802b201e051496186b1205227a2067c06f000a1ebc32380c3006232bc038845711ca11e488880cf153e178407c906301fe40a457b8ab681ff0014061806f0f5e115c23c88e500e2033c54f85e101f2041c88887030062064422e80e1195e18a40ed8229083a03fc55488ef0a2226940908ab10b0e485c79183531f8903fe06181d5022a60da07cc03100de23940c88caf0c52115c038811522ea3fac3d993772cae10743f785f321aa1e04c1b882e819f01bc22e845708f201c408a839b019e45d4954821d1fd64f142e981d9129211d420e84a912a606c41769864819f))) (q (q (ReplayFast.packedGroup 6 0x14dc5cb41b9800a02cc0dc815d2bce001429b8e728373001405992b502d250d20d9c005256902ce3d380b2801f003c1cd40b3800a02cc19b412781ee0e62059c005144a1da43ab95f523ae06cc24780b3068e03dc0dc812704ba075c7374127800a57d41a380f70166123c0d9967b01e2104c00295f523ae28943ab876903720e6c4a98127049906e620881b9132e299c0ee886505dd0776106975d13fd06e6002849f08160efa0d9c005036657d41a0834701ee5fea0d9c005091e02ccafa8347036603dc3d687a704c606e452b89ff14ce194c53141b3800a123c05995f5068e03dc3d682ef03ba099c002839b081e06cc24f41dd8f5a0bbc0dcc00507364ef41fa81b384920efa093c7ad04cd02ce00295f5068e02cc0938005073626c4b3d81b91449049e3d68415000a57d45128769024e02cc1a3967b01ee099c0d98339095612840ee92bd08260ad20eec647002e07646848966824f001405995f5068e59ec07b87ad04c6049c4d88a25091e09243018767037210540d983390956259c29884d52052077419841b98c0606e484a829303a234244964337abea0cdc1a34127800a57d41a380b3024e14c419c841507350ce6b3d89330365049eafa87ad000a005c1a380f704c603c4093827314d6391a19bc0f707320d02059c7ad01650cc624085c11cf902ce3d380b285df27740388a62856b00142f58c7c816700140be877b0a1e57d41a380f701e200540bf945501660bbc002817f02fa5154afa834701ee0d049dd84f308fd02ce0028263024e120c41e8b831c86387c7408d790d8602cc3e0427f8d1e0ae4847402f805e1a7c111827f09c90a9e5ae80710fe21eca142c0051c11051e0028b4f1df10516002942f1ec60ad476840838ee62a5a03fc47912f100e688882fa806721ac0028e7700660ce402e82628067001401983891ec900ce00280331f7201fc6d380390672309c6148fad1cee157c285971701060304c238be30012261a041c0051f3a3c641af8f4280ff001403f8d57026a331c19c82df073101fe002833f00663ee46fa8f4300723c641af8f9d0a160d846d34039800a00cc7dc83390d5a331c03f835b0072014c6d381351aae39dc00280331f721ab466383390072014c6d380551da63ecc3478399056621a413381e10106136426d929f0b1d014e00286b30e0e32a41a3403380661c0c0028144806700cc029807f062d014e00280331e860dfc166828480670014769837900660acc0298cc7028e0dfc1a44147800a309c6148fb3057221b478c4053800a0b147d94033800a014c7b28337000a0cfc019805306823d9419c92a30661014e0a3807f00a5051e00286a71f65014e0028fb3000a00cc0a3834701820d3466383791da60ce46138c290d1e2f74408881b103a216436084d909b63e9c435858f0a5a148402982a70c261d84a5587d8854f001411d8e7680a700140608339184e30a4850958b00a63c64153836d07ce3e7421c847c828f00141a68cc706f200cc769807f028e206c42c8fb30d1e1a9c36080050672136c9fe8fa6869b0014019833907320b5478c836306da3a447a1428586c63c62019c0051b4e00cc1ae8f64828f00145ee8fb2806700140a38da7069a00ca0a3c005028e331c0198da7050a0b541a84147800a00cc6d38ed306720e2c5d097690566143c1ad81471f663e9c34786a709b6582cb36438b800a0d3618d834c80ff0ce4bb74033800a369c1bc800506920ce401982b3073100ce00280331f4e3ecc7698d5706920ce403f8cc7026a015426d976f2d6901fe0028349067201fc16a839886ff0ce41cc407f800a0d42019c0051f660d2419c8033198e13bc16f83d91ced00ce0028ed306920ce401987cb10260dbc5ee8f1905a62e82019c0050672355c09a8ed3058a01540198349010201fc26c81e106de3c6416985ea86f30014b84436985b20a6a19cc005067249fc7d6435186de3c6219cc00506a2369c7b28339000a0de41b48f191eca0d446d3837f11d258b43d183591f390dfe00283511b4e370466e4379800a0d2473b800502be3eb21b4c00506a2369c1aa8f6486a300141a8835b800a3eb21abc0c102620184ab7435182a639da1a6c3691e850d16002815b28c60d2219fc0051ced0ce61ae8fb8866f0d5c78c433186b63e72195c00505ca0e0c79788a71ec9065600281951f750c9e0028c1c863f0014a114311800a18cc34187f506fe2cd214bc005008e0a5c18882cd063e0c9c52c8da4864f0c7c8128005020e5ca218fc00502ba39d2188c0051f5600149bc8fb31ec60c0c7a0831125190c660028e74862300140af8e74861b00142d3430b800a4ed2184c0050bc90c1e002830a85eb00144918441042e1212177c1fb04cd0ba61a8833885931bfcaf4429992a652a2142c159174109f616e92de84f700cc13e426584c2063c133424f8e224812124c6750cda24b45124231865e089616c8c6284471b3437c421d8e3623dc64341f98b0a160c25b41d58e66058c52141c58c9e181c942419f876200920cec2dd184906567b4830f1ab5062e3358c1e83133eac3938f60828b3d947d987251f7104566aa94151ec5043e5de83010e4a3d1207dc0470d3e03ea070c0051ca503460da91091a45033e685976b1ca5030e73b8e53061e342a037ca451166412a018c0050e85007e3b98acc800b) (ReplayFast.packedGroup 6 0x590a2f4c3e70bd226fc3d389e3066e282c1028a9f1542078c2048a5a8bd3103c53c45878b0e04bc19b89e323d6282a2c3c8ab153e5e6c4f144978b0e26d424b840f1445125e4e9849704da27e41028a2f0c3a58fc8a945878b0e28a424b826d13f2274c5179137234a499c45888d308e628cc3d393371461161e24b826d13f228bc2c387a7208e28ca2c3c58713a6125c517826d13f2499c0838fff144e081451881e3143a2c742048a228b0f274c24b826d13f228bcb179266892f1eb451884970bd2161c2bc857f1456243c5144587892e1e4c2c38993100228ac38489b08b2323e447d900f224607042c885db2e1e083c8aa92ca90031eb424b87930bd2274c32489d5143a20040f085871326273c4598fff04ba090c11f840907320e24511846f17e2193a4e7c7ad13a628c42c3899310fa28a22f4c9cf0b0e20040f080a9132617a41cc9274939f161c40081e10152264c2f483990712196463d49b187320e244d4c71b1ef520064e98497136a1e4c32487ad13aa105450e45878f5a125c4e98a310eb2161c316945f0b06196c4da8259128e27e22c3ca2913a6125c518890f145652f44fc82050f2619244ea8a1d0812448451144978f5628ca19cc801066e259c68a85372686266c2c3815f0292125c84c8339050a1c4c3d182731262094400481db0561125e3d79457092e34324d3c26d00fa239412a81cf04da103c35f84a704421cea4d1ccaf13d926862cb86472a46129c22a475d828a1154161875c933f098401844578bca16b41e78456892f125c357499b93ca01c455442f785ee00ca0d9c1690365263613180ce92e70984067496f957a27248d28a1483ab0754752496ba0460d1a4b4ca3f144223d2124c71b06e90016002824892cf00147d14189800a062242ec00510b9043e002810e843b001410e40cf800a033a061c005018512b600284ac85d70014175495d800a2e123a3c0050e8d25660028c86822b001408a42b7800a0ada03ac00500e9122e002848a92ab00145ef493d800a2daa07ec00501f9156e002855a92470014581491f800a324a48dc005256d245e0028a1e887f001421f4913800a4372488c00512b924360028a869217001448942ff800a0bfa483c0051435154e002855291eb00144e7428f800a0a3a474c00515dd23860028a2491bb001448348d9800a247a464c005227504a60028128918f001446c48c3800a4a2a248c0050921226e002889a913b00146234825800a20923a7c0050e9d1d6e002875a912b00146214515800a1452262c0050989132600284c88b7f00142df4889800a45c226bc00509ad110e00284428bdb00142f64795800a1e52440c00525a121fe0028f5a90eb0014779486d800a420a435c005227921a6002927090cb0014a63456d800a15b242cc00523ad138600284e0909b001492d484b800a2e223dfc0050f7d210e0028b50907b0014474482f800a2f9a411c005107920860029772903b0014578481b800a5caa409c0052e51127e002849e900b0014b8547ff800a2b723f8c0052ac9037600280dc8fd700147fc4349800a0d223e0c0052b891eee002947c8f23001459a478f800a50d23c6c00527c11e2e0028bd68f0f0014b8e477d800a30c23bbc005180d1dd600290de8edf00148b34769800a40e23b2c0051a551d760028ea08eaf00145cd4751800a2c023a5c0051aa91d0e0028c228e7f0014610473b800a3c5a39cc0051da11cd60028f1c8e5700147d84707800a3e6a382c0051f411bf60028f108df3001460c46dd800a3542368c0051b411b2e0028f968d87001479e46c1800a3d7a357c0051ce11ab60028fa48d57001478946a9800a305a34ac0050f211a460028da28d1300147d44677800a3eba337c0051ecd199e0028cc88cc700147de465d800a3ed2329c0051ab118f60028da88c7700147cf461f800a39e2307c0051e3517de0028b988bd7001476a45e7800a3aba1a3c005068d17960028e1c868300141a045b3800a33e22d7c005169916b60028dc28b5700147c545a7800a37ba2ccc0051f11165e0028bec8ad300145f74565800a3d722b1c005183515860028f988ab300146b64555800a39ba2a8c0051c05147e0028b6e8a23001456b4501800a304a273c00516e1138e0028ad8888f00142234445800a111226ec0051ead131e0028cc0896300147d544ab800a3312254c0051ec512360028fb688eb00147b4445d800a3b5a22bc0051cf511560028ef888a7001475d4451800a3d82226c0051e29112e0028d528893001462d4441800a342a21ac0051d9d10c60028cc2885f00146c84429800a3c22213c0051c61107e0028c7c883b001469e43f9800a32ca1fac0051b390fae0028daa87c700146d243d9800a33a21e8c00508910f360028440879300147a243a9800a3cfa1d2c0051b250e860028e40871700147a0437f800a3d1a1bcc0051e5d0db60028cac86bf0014633435b800a35da1a8c0051b2901ae002806b20b21b243658b03170a184a17bc00505ee354a17cc6e10065062e0c582f8851b0014146434d800a353a19fc0051aaa0c3c7b14339800a408219bca9f00e2278a198c07115610ad60028bac8527140cb19424d800a19720ebc0051ce506e6002971d0a6e0d02059c0b303725dbc0eb41dd800a2f6a0ebc00503ae02ca0dcc005016606e40ebd71d0682)) (q (ReplayFast.packedGroup 6 0x1ffe27b81a88f930d24a8987868b4b53740d44489865e1512238c59b12f90e8e26581a885e329340c182f12d2d0176238898b134a0e8c4c4805d132216940c88997081212222d2c98b00ba26444d2861d074616944c44489a67e26621d1c40f09120e8a3cdc041102e433c33487f505391e5e17e8a148f030d040ac83468c97132cb67864a8e5f0aec377c2e1092d19361d9890a8c7f2c6c3c34291997e0b1414845ef95f200ec3fa86fe8bd31eec1a488810dfd179e1399523128a31aa01dc5950076412a07ac3870e1a008c07a924a8bb327bc0388abe8b83026c0d444ad92ce120627c81a8851f1704240828e89271e6c3cc85b727090bf617e85f301a5121e45981a8845f081430e9403045e16e42e2936923dd034e08b82fd2b822d242f7880b0b86034a1cfc77312bd01462498050867b140c19cd2e703510b96ab0924a84db1eac01542318aea028c21841a7920e18f2041c1b5093d00ae01582310826069a015c02b0352020c24b83990d7e0b940b19815094e2da439d40838f4e268c0d4841305be020c20b86e111ca0e4402e82671185069e04182ef0056069c20d8231081a1ecc153839f04da1c84393829b0cdd020e17787a71346069c0d480830462106c20b840d11ca1ecc15385e1073e0ce4b0c89ea86731d7c31488571fdd09b625483e30e0e16ac1aa835d0f46599c79342318352125c35f83870951020e01982ef005606a41188083066a09b41cc82e502ce0bbc563885c85cb125c35f89a7095509b61c882df082e01741338868810708c401587a7034e106c1728c63114e1f241d285e705a60b7cbf184ad10ea0ce41b787a312b100ae015812100ba041c0d387a713461d7c0d4826d0db217644f586290f0223c43f18083294e2392041c1a90f4e268c0d3875f0056048402e826d0db2106c1c485d90106073c20a865f067a4a3c3d2858f090d1766b26945084db00cc015812100ba0e243d389a3034e1b7c4cd808304da0cf420a82670c3e1c8418c433d93d6082c314841b05de197c94787a50f660a9c12392f508b21d1455b426d8f4e268c36f899b0242017408381a7035201c4a2888b723325804472841505de197c99087a513d2091c22c40838056157c0d3841b0c8a158c3d18561054e076cab7402b820e069c3d389a30ebe06a4198870d148e220c445919522c243548cc88ab119a514442389eb04da18a410581092dea1e044cd86d9005601741c488888057106c08c839101ee209441e802b05c6020c94782a7084107668d39186834f069c0ec43318662279a0ecc7ab0f4e268a0d3c1a7162207640d387ab00ba06a4bb681072222418c19e826711ca452c2f08079294e06f48ef87de867b27ac32281cf20522adc2ec94ad082a298a165c07b092d07660d381d90f565c1441784790ee619140d489eb11ca1e9416581070242418c55894b3148e220c442900f23525424517841314c61dd4397823f20522ada165c7ab08f21dcc3d2970511ca206c0d4917525521ecc2e985e9067a0df41c88497094e1bbc31f82ca867b1dcc10b847928961e940d4833d092e325c2538bb48bd31dec370803304461ef4ad783dc83b32c440d3c071034e278423c92eb0e06186c03881a90c9a22ac8ca85e922ea07622f4c107024249144f341d9835211e4975890f06fa186c03897051356277c0ec962b092d076619e87ff0bd2076219ec82f0826565c40d8479042e1dcc176944b0f2e11e43e08217067a01fa487c61b0c9a22c446987030bba192401184c3291e1cb44cd826d0db203dc01583910691069e324861b03521774038896508f24bacbb68703020e2bec02e93ed034e22dc13691991113580420b88e48e1f0e4424b4565907a1e1c1c9c69f0ded0a6e3d1856483b311e4975881b240a1dcc0ec877b08f24bac40d86d3105e52cc81183dd225a29041c98c370016104c14d83488bd311e495485d3278a085c3b9877b2b5e512c2f481d90f7a0be20ecd2a903b23fac221870f066e1e5e048828905c11c3e1a8856506d611522f4c1690d2215841b5844c80a7446c02944878ac611443d18487111252d44024429873e10a22c3c70d108e130c46685e3232a5f6a19bc387092d06ee2098496835f1b7c01941a9866e243c4c9877b13c60cdc0d489bf0c92275420a8a5a835306bc54c8337035226740dd8a0b297a2a6c4f18587154218a44c99791154506be0d78a0b037706fc4f183370b0e2a84a8b87ab154506be0d4899d2fae0cda0d4c993066e19240d487ad130106a619b81a913262a8c54d87ad15421d642048a79037624720d4c1af0f2e1c3c0d48a9d0bd2282c19b862d0cb6095c4df85db13262a8c724891d8826289a3cbc9931546278c54c80d90b0e2a843cb870f881229e20d7c993154617a4505833713c619642ba8a9901b2243c3e187971512436c53c41a993262a8c19b864913c6161c55089d514b61c3c0d485751532102406c879714f106a6387858713c60cdc324899313aa296c31585950bd2282c32089570e02328c0d781a9135a216c9ea823d20ea24748098c0b05261a12387c993136a2a8c54d870f0e3619da4dac99315462a6c38783370cb21c6c30f49938f560cda487c7ad154117a64f18205066e1eac5519739101e24042c38c851541161e3d68337866e161c53c43378bd22a8c54f83371416278c400c61d2b4e) (ReplayFast.packedGroup 6 0x1542ad83cf050502f648d891309b200a44aa830506fe0c1416296d110321f34b4e83a502aa5dba023c029008e07e4631829f005600a434e8539031217bc146816d1ffe149c05e81150c8a087205ec1890d9a088c89688a7017a4684a558641036d0a7e29c869d0312075c5dc80bd0dfd07e60fc86050c161a74023853903120a7c3748b9301650a7e015869d03f2088c3c7428da8ce1e3a0fcc69d008e12941b4802883bb04d422541d9aede00a20c4c6090c06197208ac5ef03ba1bfa05ec5cb09ed011e015869d00525254522878e80571a7429e8a7700521ef45708a8b0f1224b468a8327176100a6014802b008e012429e869d14ee2e8c08188e3017202f43de8ae1125a0c4205bc4f50351011e05b8029008e057c2564047805600a408a93790fea1a7c023853f0a3e14ac3088bab0a6e12b208ac029016e12b40af8115061504a617783c3093d045601484ad016e057c5208746816f12b40158b95005100ae05b8029022a011c0158a58816f07e41468029022a04a40c48667035202dc0158033053e14d42b9857f173a0bac05c8fd903b21e84b60901d0b750a7e015976900510a3605b802b005214c4bb441f980560e0402e4189822a00ac014928d122d04a6015805d070215a208ac02b00ba0e041a08029148219bc019872111b1043e30087f5158902de014802b00ba10fc05b8b9d0aa500ae0158101831200ca072c8e51365038e496811481af00cc2288553060650e41d4402b806616ec014815f14820c3200fc01f07fe1eba014c0d7005200ac01986e1021e480408a8933157a00a401986e101c61b8c06b81a9005617744f689a3142a040407241158c6a1a52087c02900661b8c06b899b005200cc3718f8f01c6035c45180c3035217740158349141a09844148aa713ca0406978818711e9035e01580290066035c08087ad1f1d038e01480d701c605bc41e810f0065038e07180d70af600a41a4883d006616ec369912d07ba002c14f40e381ae160401480330dc6038c5538349082625a2071c02900661b8c37080d70b0200aca2b8aaa805700a4019830f069220f406b8a3f009e2be435082b30056136408a81f90b0213a419f88a30dc616ec3938a71083a0d440b580e3082201c424d4115805220f401980d702de043e5388722805700a41a48af90fea0a3441e803301ae413482586312b2600ac2c18b1502de0d5c391402b80520d24826904b0c622be48c080c304ca00ac1304029872e1e1c31f8029141200a40d48397022a199c36184db060100a637c83970c7e035c2c087bd0f161dec3c3869f11d6136408a8133021e10741fc83510cde01543538029025228fc17983c70d821d342d340298d160acc0148a690f9d1be61cb863f01ae054c067436d99a604c20c7c02b031d0c06224830106d91b0e36e83010d8519763088ac88c7f24f41cbc0d7072e035c31f85330a5e16040d4865d20b21aee2888c2b09c71d0c37c84db09c5144628886a909b61cfa32ec0d7029218fc440865d0f5e1b3429987bb02091976299880a8c7f1ef4a1d858f8f12202a0a4c5830f5a1ef206bc05d1096035c2c781490d7621b431f8b1b1246033c39e87850cba148a39ec05d0292163c425863f10da2c6c3c3869f019e124443787af186e249c0d187a48c7f196439e813b0881163e02e80d710da212c41e80c1018619641bc87af03460174436883d14e2030400f87a486f318d41ff869481af01740a486bb10da212c1bc883d01ae030c53880c10cb2162c2c787af003e1e945e2864e81af01744368379107a29c402e87a7071a1074337870b01ae263a1bcc05d10da18fc02e81490d760de43de46bb8b2e04ec3a8437980ba212c34f814910da50ec49190690f1241741bc841d2eca1cf432ec23b13190de602e813b088208ec32c898c82930e341fc4147828e0524bb7832c852f1e7c3d7414782920a5c3978321067600cc2dd865d08aa0de41b0835128e6051a32ec149052e1cbc19d80330e4e0c6432c8497082e099a14bc72f052e01741c6883f006616eca398a71028d0a5e9468284829305840a4815f0d760b8432e888908260a5a450c7670d290a5e0238a8d052e222e3938032911305840af80e08cbb0c8419d80330cba11541bc836106a1197639383188b7716ec33787270cb9220e20f831909b61aba333c3f90cce12a2187c3f9061e1122425c43108a204ec2254105820a212a42ec3e310af136c3684791996a34fc09a8d968ee31e943d7475d869240cc3c3416b82d6315c02e47238e46114235dc6bb092e1d740ab87710066057c0c447238e4619da3b8d42910fd1d763ae841f02b6075a3aec6bb01c2125c36dc2c706311aee0ae816103ad199e26d86c0828b05143ae873a85ff1e4417f87851fb116ee391872109511686333868909b61972192d2d9140900861cc8c63092e0df407b802103521eac42b86bf13d61c0c38685dd13ce2e3c3b889ed097a186ca2890f3115e1b648d4988080430084381870d2c06279a010c7ab0f4e318c1cc80f713d621740998497122a24641be89ed0b42279c19280208b430e64b018fff029a4f7a192c5d70a1e16ec7f186bb115a22c480788d30e5a1b6436d8545092a168445083250895217630b802090af06a43d589eb0b0e130c4f3861b171e27b2037c70100dd205e304876090171e1c3dd88811855))))) (q (q (q (ReplayFast.packedGroup 6 0xe0c6a388a30dc6266c50689e5154e167ca3b428d80e23f8c97788cb115a28342f8887b2a8d06360c687891a8e05a46b0418d8f12344a069c62f0c66034c0c68d010c66034c4f4418d8c66034c4f48633142218d4553862f0c2a0814b588ab681a7034c0b4844a81a718cc31a87890692291447a405180a21212046c6490456078413081d702ce009c20f839100fa125a028c3ad090501161798ac1008a2af44d18a1500a220e40d4405193da011455e89a3142a0bcc56080512c92597a028c9ed008a2af44d18a1505e62b0493589c900a22a0c0e982050b6e175c5a4830b157101464f68045134628541799363158101164f6808d155601145598051217e0172028c2f3008a2acc38d8ac10e120c042c28e8d05fa096450a4045860215e44f6808d15560bcc560870b008a3ff497385fb2982435c0a593fb20f60172022c3010af2023432482f313da25ec02890a51ff617ec30385090e2e193c40a805b218a256c022405185e627b41808579099602345558641158225ec86294dd0b2a18ac38080510296017481d8a150246261a046c3010c820bcc4bd862d0afe31e40698a15011a580c7ff823b047e0a342cd89ad094a5a12046c30300ba0c042bf862d05e62b0455987090712044438d89b12d7236d404688cd02564f340c6872c81a70bcc56089ed040a0c14559870901a50c1611583010afe0bcc63c830304ba2b044f696030e064c941824303860215fc63c830f1566580c7ff814b27bd0c061798ac113da25ec1818ab3062252f42be8a1506022a4c18a862d0a06517c4e4847327460c9c4078ab91202451c4af43278326188c9d18845100e032c27f431586062acc18894bd142a27b418a89c9064e4e8c40789010c920bcc56091f50dca2a0a193c30315660c44a5e8a1505e611cc560431586062acc188857d2a7e0bcc5608aab205e096c3858e8d04b65f9c2598e8686030c0c5598311297a28542be82f3158227b420d846b062a2aac18089c92a7e40bc241870b1f7e3f1cbf384b28603189c3f38b070602299218ac30315660c44a5e8a1505e62b043b189ed28be251c4e44311862227b41798ac121c247d454186490dc90c4602e838905e62b0438581a906062acc4f687db119a211c39684970db20c440a08079082e2722188c0cb01b2606c555430383520bcc560831106060172188c2f315821c244f6830f155644a4a999195110e2a4c46688fd108e47d424b8a8308165d844e492b114290c3e1798ac10e125f5c3cb43038f8e5dd435f8887092e23f48fa88de85e727b43d589a3142a081455e861d060606a42ee91ef115604bc8a98a831162234c179865f061e117c3d28703108e103424b430f93da1eac4d18a15157a187418181a90bba47bc455812f040a454c541840f12dd0c2ea7c8ab2860727b41798a650f56268c50a8abd0c3a0c0c4e4819124ce10cc086811700da01747f08ab2860727b44bd87ab157a268c50a82f314ca0c0c182c40f15050c0e102861d276e11b48a9964113924c9c097805d157222ac844830285e70c0417989ed0f56268c50a8205157a11b48a991a5264e04bc4e48ab9115606b48c58303ad062aaa180c40915050bce4f687ab157a06a42ee89a3142a10249a48a8285d71c2417e42cd8af206a215fc25b00b90ad620b8496853f178437d91b8851b175432798228507338c1aa8d1684f3176c89f421d85ba50a20fcc3d507a1077634289250c9907663e0874e83670d240d980f702b60d0405d929d2dbd06ce1a4834103b2244405d81b31859076603680268367055c183415d8d2219dc1b7844c8293185c90e402f8b7600ca014c0e10db6107a013c027005e00a463084ac822b147c615402f80525dbc0d9802f0d9a009c0ec8149022a1ef43c48c7102ba06a427a85cb0b9e2e4a0aec0270d75045636680270a6616040d484e30a2230ac08287ae805f057408a81dd005e0ad409a805d00521e3c0b4882083bb06cc014946702ba00bcbb781511041057601480df005201740ae81d9804e12b20d9c027095a00bc014802b80565dba0aec169088100be01381d9095a00a41be827903ba1b6401783151062233c0ae876502aa0f641b7872c805f04540ae81dd005e009c01484ad036607640aa885c83671a7c0d4976f02aa1604217949511d60e941b1863c805f04540ee869f02ba009c014813500ba00bc2568169036606a42c088eb084e0dbc1b083c8836700a402e8027036612b2017c1dd0d3e00a482c94950f1200ba0eec11502ba009c0148033095a07740d9976e83bb077435586ad2ede06a40aa857b0e421b441b586892db61b2a0eec1a92ede04cc0aa857b03ba1a4c43387cf03f20f8c21782bf244507e634988670f9e5a741598c6283bb0f643a587650e420dac32996db069906ce0b4888282bb00a41668c62822b00a4bb78029004e12b40b4841e817b10c40ee8690804f009c0ec401f8176007a013c029017a05740b08027100a37d418640bd804e00a405e88c9005705a4184402783b200ac01380bd005206cc3c740bd80520b6451f40478f5623da013c0270d3a00a4a4a852f04461e242ca83271855009e015869d004e412c25c84b3001614bc0f6878e804f00ac34e8029008e14bcaf494f5148a009c05e976f005205a42f240bd80525254489891b09b21a3c16280bd0b6607640998155056a) (q (ReplayFast.packedGroup 6 0x3fe0d4808d1406081402280ff14fa1c34415933d110e171c47e92150f562a1207fc0d5011a15f407f87ab021f24142428a851f8a1c2c7e6905b1f8d03fe2be808d1406081402289410c5a517c28189bb064e478453f812f101e2404642968f150a0e7c53940d594060114066c05d2fd2033454287ab150102365018473150a1eac5018473150a30cc22f804515024bac06d80cd0e0629f402e871301aa09844dd913724ce22c4083836b06b2234c9258a7b0aee24ec7ff8e2f011a06a206ac0cd00ba036c53e80452b2206a42ee80fb06b2035207dc61d23de22ac09780cd00ba01145968a8501b629f41159267046626ec22f8c3325d61c0c06a83870569035630e91ef1162234c925948f0e5a29ec36c80f70aee56442a28bc70352412c423870f069103360228b2d150a24fc4a1861d040a08ac086979b07121264a13925d193e499445588b1019a035422f846718664c8c2dc81c7038620d446987b50f6e4bac40f882d0e060734396826b2daa57c2077d25d08e61e9c54240db8e1a045c11740a99b5a357409a8ccc806f4f2c13f401f803e0064138804f0d4200ec522904d193600dc2fa88bf059e0b643d390ab0f5a036c0c380a92e5a1ff405a84cd0d6e03bca3c8321064605ac34a86032f8206f41ca805d0d4a090407f879101f604e409d8cea81ff19f407f863881f7317409b8c6881df0b3c2fa80db05b203bc015914e816b006449680b481df28045db8bc317e60d2c5ec40a9948a013c3508c9b0bea036c85587a700321fac19180a90c8e181448640a9809e1a8464d8a450fd617d48558037209a007c05484e9005640a205ac9210d2902a600c8271102a26541ed93e4813f02d401ec16f00b900de5228d8f009e1a8464d84171c99007e021801f006e1a84522904d1936363c04f8e4c806f007c01e80a9006d00f600f8043003203bc04d84c9013600f2077c01f24fa02a63198bb2807b027c1cc401f8086006400f803d015203bc83784b5075619a433681b5021e045407d8268822b06d43c0923305da229424f89dd21e2298452f82370e1a383a087c10f013a125c5b981d4821f01749d78347022a099c22b810f13b9045642c86410c5e27f43f5881681df007c01e80ef0f0218cc05486950fd6180c08a40ef81de02a48ff8b432155043e8e38a5c81df006401e8043003e043c07741158c66165442c910b16661d82087c03d0086006404e83910bda0d140ab96de815300f400f804300321fd408784b724fa226c42c85950c661db40548115072206ca08ad74925661d841a340a9808612dc33590ed01520bec3c0410f807a007c021801909d6043c2fc80fb0fea006420487a7179206cc3fa85d521162f24b4d8781029a260c9c5811503bd043e27587f5007a007c0218019021e41bc33586950fd618243b38409082617548458bc90f0206cc17d8163029a006c4c181de822b06041f2410f807a209c3b687670c1a4c04903859509d613bc3fa801f0086006407d810f0f0209d44b8892d0ad61c6c20488a90d6d043e0218bc881f70274077c2df099100f600f804300321bc401b97711936165427784eb007a1fd40778413179103be204809d092e03bc13981d481df1e9c04490ab07ae4c043fa859500322524494902906f61e149c5827702321e1cb4d847f125d00f6bb884eb09de010c00c86f1193600dc1cd8595221600f407785bd01f61e149ce967d12fa4f4c3d88b7881df0e6c077803da216106404e803d098240a207dc0190dd619043c287c481df00f4814939d128900f630086030c0a097c5bc402b8982442a00fc0430d42326c52285f504f9006601e828d022a1eb4015803d0f4e0a3401380190d2a1fac00f80ef081e0a3c0e78d1f16c503be3d6802b007a1a5400f801904ce0c3201ec027007a1a7c0ce403d851a163c84c8027007a006401580ef016614dc087856301f5040e303803b0a8103be00c976881a7013c49c82c880330064069828d020600ac40580ee820703bc34f81030606009a081c01902061eb4077869f051a124400c802b032a248c4ae81ed004e01046128087031e25cc10e905d20d1087611c82f6831f0a343d6818f12e507b60d480ef0d3e20a4180904b12cd0656077943b0f5a0064077818f04c200ac995841109c903be14680ef022b065441e410382ca009a077c0d30033040c1868103003203bc1469439060d03be08a8103003203bc1bc4115861a040e00c810301de07b40818019004e087405941038032009c01e810311c60874146802b05fd006614680c305fa0a340158019022a033a181c09d18490c0604c8c2480331fd400c802685fb0a3401842f7847608f446a42f38b9a60aa146c027044b0b7c6314195805631c434a418da0e21a5206bc27104ea02ca069c157004d00ae06980cb01ae1e240c6802b0691063606b818d004e059c641418d8c6618d452280d30f12035c3178027031a059406580c2831b032c65e89f311ea118c06140d78f12034c06582f7044a2322069c63501a65da43c4802702b2056c06b40d3832a5dbc0ca837d0c5e18cc31a86150bf6034c4f489e513d63f8c37188ad116221ec469851b261e1cb427e81a90e064ba44f340d3832a0df40c6862f0c6618d445186e3154e18cc31a86150bae0a343c4818701a61f445228308832b18bc31986350f120d2452281950dba) (ReplayFast.packedGroup 6 0x28e02288f701462ad4552875308de1b7c11640a3814623348ca90e1259a03368fa8aac8147011439488470dbe125c55684170eb2082443b4097814601c404680970bb247d4385846f11f623f489587e1106e234c0668a2f192e129c462844f06e6239408382e3039e494412a805d07321d24198813b1ffe211c0d4413b80ba266c595924b0e5a50940d480450db201b44db801f0681033605180970826215204bc0a300e209b4066805d0276025c15387a7008a21f44cd816f0f461e7c0a08501116a4fc20b7c05d071209b4b018ab10e1a04440d3866f0c76142c4634141814609b4066805d0276025c15380710f4e01140a086290712226438187a3053621d42808107116a05bc55893cd242e1b6416c834682df132c09187f727bd05060388a910ebe082c171842110a6213c41b88e707de4e8419886b91335025e13688990c8e5db423c882f10364444060984708260dc4acb855f21ae025c4c3413b819a01741c480a307322682066c0a304da01c404680cd04aa073c8f8809b082e10541108a912d7a129c21482ee819b023405180cd04da01c44e381c102761e9c0a08a2f192e4424022807115621c344cd88ef02121cb454888cd105e45748ca839d2442170c1f841418f4e01142ca80a300e20334558826d0c8e0274419802713360e440848a91042e11e4417881b22221dcca2594b324821dd41ee8011047e05e209dc0a3019a09b409d85810282104c0da87a7123d05060518071138e2adc0c98ab10e1a191c0a094750552548ca188b548283028c0388ab11336129c0a08a9102af042407741418f4e4444477863707ba51645e587f08277028c03889c7156e064c311808d03820334558870d04da04ec0a0815709ee13c4036849504f1055e2538071138e2adc0c987d71bc65f9441782a70dfa5b6c3074141811a028c03889c7156e0704136809d09f21254c0c413b80e2271c55b80cd156209b444c800b001a024c27b84bd09f25e9424a899b2e1e224c9104115affe25aa066c26d113204842bd81c510c2024c7f040a3811a0334051861d02e5028e05187a7011a0334102813b039211b408a8aa92a6e2ac4b69805d028228bc0e482052b22271c8f588091092448c2db81eb00da3f820a0c11511de04ec64b8a2f019a02340d486bf0e624f0c466413b811a03340e4820508da0454554953715625b4c02e8417138e47ac4049263224606a42f0936b0826298a08ac08d01460334236850f022a24dcb5b87a7008a47ac403981f14c61054b5b8d03138d045688681870f4e011431491f281ff006431a95f5114103360668a130146023407f8115092e0a8409c8645089a158ca914139870e15dc2c08a0f0b0e06a209ac0f7072205c207fc0a30c8a098c07f8115811a284cbcd88af2246104c4ff9003082e26ca07fc05d19e2023424b8399237e2d9ca9140cd942603fc6788a0d2d0622dc8cc805d284a01b40d58263115a21ec05181152d8612540668518822b396468787a72a0e225c74540ff94262834b4188af22461874051808d01fe26cc80189ff0f4e01140dd9351101a03d40d4806d1fc2283a07fc0a301fe1e9c50981a90c3a225c20b87fb092d043e3868bbe81ff028c04d9591141e03ee3868a0d14265a0c4559195244212f4456887b0c3a13d424a80cd111d03be3d38044819b1e9c44b40a3811a028c50b8a130efe47d2051c08d01464d8c287846d040a2afc4bf861d264e590458e91a5126e01740d490891395028e9b18abf155a47ac8749682811b03ec54280cd15021ecc0468a0314f601cead38072811b2a043d98a0301b629f4051808d1ffe041c07740a3814603ee3d3808c819b1eb404640a38146280c54281a9011a20e43d68a80814702343d687b2811b011404687b301460964a5e8a7d01f603348988a7a81f702343d980a3297a29f43868259008a2504459858514f6042453997a104b211e48a589310ba6024c9d440cd835209b4b628a84814701741c4808d00e21ecc02287ab150a27543858a55082a26ec0518a7d0e3653848d88a7b035215fc33b40a380ba011404687b30f5601c44ea8a55082a26ec542870b0712028c53d890501b2492c46788d710f61f8c28c814130fa125403695570351028e04687b30f562a1407d846914e6085c22f805d008a01c44ea8a55082a26ec38587590712250431680cd0aea140c05191091ffe580c53f823f2fce41d40c987dd200a065c2cd84e1088e26b440a80430845028e2ba805d0352028c03c81e70976336465b83cd088a37d418e907081f70174022808d0f661eac03889d514aa10544dd8a850e161d641c4879911f223f485b88870fc220dc469924b14f6033407d8a7d01fe06a403c823081ff44242658fff14fe041c11d823f0486064c1bb97c10fca0b8c2238a7281f718b41c491b1027a03562bf81a8819b22ccabd81a9044e29f2046c0451406033406a808d1406011407f89bb01f6096c54080db14fa043c455812f04664bfc08381bd0389043e4a08fe32d0629fc8448a7a81ff08148f0880f1202321454287ab234a2a0207dc0d5011a280c07d8a8101b6564453e40fb8f561614898810e81ab280c04680ff150206a42ee80fb020e036c53e91a51376035408a870306ba587c0d480450c52241487982b4822b280c07f8a81011a46944dd81a9289e22c446988470569))) (q (ReplayFast.packedGroup 6 0x2092046c76f0eb501c604d8071013203bc5078a13014627fc0878111008a0234503810901ca177c0f182030be6585c3d7877308b2225a046c10f01de01c405189ff0132284c56a89b3011a074c08880450b2a026c507864f0352177434c821f027504460778071014627fc04c8a13011a04445038ad5081e26ca088c10f01de01c4051892b0136283c046840f00321db444d859528ae42ac599804d091e253c25b410f81de01c450881110032043a088c0ef00e2028c4ff8a110336026450988bd0089043e08780ef00e2028c4ff819b0132284c30e8fe3115a42dc24790fd140d043e0778071014627fc0cd80991426175c046813b0d8a3f8c0a480451162234c20684970f4e0e1c50b870b0e5a144c5dd40fb80322382077c109013203bc07d8abf08e6271c0df92ff101e240404692350b6e145c0a040fb81de028c07d913724d622b453390b7309903ee0778801139503be04680ef0f4e011420486290132271c4ba807104c2298c32f81911c8a16b41dc845f113e15b45a18515020e04341b587a5001a009c02e842712c60d9a077c0ef011a081407d810f234a078c233840914ad043e07d808d137a119cb0d8409011a0f9c11b82a52f3503ee3bd808d013201c413080fb040a1dcc23b956b08121f0408789b9171a271428f8a4b0e22407c4e08877098a5e04019878d03ae017434f87bd06520c742bd88f3081a115c0f79530821f0234ab5870308ee187407d8205226e469493381e3062622c41ac810700ba234c1728a5d0aee3ffc0d484c3291e04d424b40fb840a026404d808d156203ec02281091386078c2048a5e8213103c04640fb81360264558861d0f4e2ad423980fb25fe16e4b2491ee81f704bc40788ab120223dc24940db91ee1c6c31d40718146036c038826e81b7036c3d387370119036e04d80711562023406d87af03b609b423d84cb0c9e15cc2bd97c105e64ec494740db80e2023404d8ab103b6036c2b1864e81b709b43d740ab8806101c1e1409b8132026c055808d081e099a055c09b0a9a017404680ab11ee1c6c1c484f31cbd02ae3d380db013602642a6808d0c8e076c3d7826d08f64b5c85482510c1602ac09540db81360174088854d025a0d6a04dc54d0e1a042403880db022e04e41ee813d141a1d04b40809b01f6516444b958f0f463a0207dc7a7022d026e084807101b604f45068099021e06a408b8261013603ea09ec139011a045c08480db0c3a026432888ad216e1e9c03880450f3e1e8c09e8a07081227fc3628a11081e18c4262413d8a1e1f940c3910d081e164c0724139827a042406d80710e1a026430f82610cee04e415a413d821201c404681172ad6036c50381571419045e084870d01321534046871b081e01c4130861e821302644ba808d022e04f486d8a9102f2011408487af155209b423d92d72e6624c209ec13d008a05e604681170f4e1cda09ec0990ef604f454887af013204245548117011a103c472826d22122adc47681418812298a09ec77b011a045c20780990a9a45d420481a102a60bbc4ea956b04da206c40a9022822f023420780991426045c102808d138e49a409e8807008a102485b88bb14c504f617587a7157d04ee4cd8a0c824706a42c2805c8147102404640998f5a1eac324808d08120d0a033c0670559025e04c805c811b028c04b808d0f561214584875481b3328c0bd93e88147025c05180cd8f5a0112051c0a300ba0e2404b808d0c52048c0f081c10276033406c81a900f2089c09e91f511f623f489187e1041e50945578231154d04f603c8abb156a064cab6820f053e2ab43f984950c5a15d428187e123da150a06cc0cd0276028c02e8123012e04f40a08aad01b2538455a85790996553c99a4141871202348fa870b11fa234c9258195154d04f6066813b014601740918097011a05043bd864913aa15fc0bc88b30c5a18a410b818f12fe2aec0ce88850fbe234409e8ab51ffe140cb01823f04860494bf38197088e042c21184a503c906760c985db0382448c448820f237201b4bfe419583824a620bcca6714c247d438587590b21033609d81230146025c0468179042e0334884862b0ef619244ea805d0c8214340ca80d9031f168c0dd40d980ba2ab436f94e101b22ad42bc90d70c963582066c05d038206a40c78ca31d52061c24a912f040e1fbc47d90cd01990656533842d14b9063e02e81a9044e178403c81c1194624cc0c38495225e081c3f987df11f621c4a5391f509be041c9488ab482f3025c09d808d028311fc0fb875482771eac04b41238146017404b808d0f5605040d4813b0c5a22cc2bf8257139624248fa88fd110e1f84469813d13863ffc0918107047e113c24b864f0b36252a09dc0970f56028c02e8649011a04ec0c74141812e1eac051805d011a05040bc818f939610b44e04179812e19243d5808d027759e4083813b02e7113c15a413b8ef604ea0a0c0a300ba1dec04b86490f562754046817304ae59e4abd813b020e05020b9c77b0c921eac4ea89cb13721d4c330816f8d7e06ea0a0c7530eb245ec20a8a5e8277105451e40a3812e1eac04b80a304b21614a5e88f72f41028e04b97d7297a02340d4826d11ee1eb4022862701461afc24b8417027612fc0a08aad0dbe5edc80495431575050623794430eb208244e0413b812e19244ea841314bd) (q (ReplayFast.packedGroup 6 0xa243348417033603640ab402b800a19a40938af901a20a2435881030f5e105c0cd900102ae18c4015418b88e20092093c10100e2277406886750cd2049c24f910d05be0bf40ab800d1cad049e03880d1000a0b040ea89dd0cea013409382df0916105c03881b5027201e44d541279faa05fc20581b081a301c40938545031622fc4ee849701a20c1c35f80d70ffe42140b1845681a301c40938545009a5a9412c849713ba22fc0f880d105f206c40bf87770d0e1cca17cc07101a2125c4ee8675081e3f543bb8687049903460fe80d083e30e6c4a281f10831049e002812705830be40224127824e040212cc5450036141cbf686e683370b743ff418b831615120cbc1f703ad062e45f83488303006418840b39b6a36c43908db2800b02cc00287ad031e08bc127841701f707bc0eb40b3800a063c0c08005031e006407d8235117e02cc18d8100830308bc0cd40e7a10a0d2203ac07113ba5a9403a40a383de0b02002c18101ce00140cb818b117e0682002c0710146063c07389dd062a125c189825901f6180c304839b000a18d400c849f069216fc0da967b0d46455c20780b50d0e0eda189c071062a09644ee80fb0302028c00c831b062e068424f813502120c4a18ac0e7092e03ec3018609031e03fc0c080a300321afc18a80f703ce068445f834902ce5b6438d88f719490c56038849713ba01ec1c784a9062e127c24581fd0409039e3d680710302028c4ee80e704b20c54199849e862b04b400c8317082e0a760f782be81cf01c44ee80fb0c0618240c78859032e0604051863501ce127c18a876081cf063c11781810c6a006419080e7051606840ab829d221a0c5620b8b32853b18d40c7818101f6180c3048859032e1d820c0c0a3032e03fc0c083150f5a105c0f78269081a11fa0c0c635031e02cc11780e70302006414e88bf182203dc19684970d7e0e3c2544315831e006407b81d5107906060cb81808627455cbe0418180e204f40c780ff01f608bc3b58181082e103467941818c6a063c05980e700320a7445f866918221c54196802e81fb035cbe040e3886e1dd2051c39b000a065c1e181810c6a063c07d8603077e152c42c80ff0f5a0064051812d027a175408480d7039a103c0d080e303de1a8c1968e92814718d40c780fd22160e6c002819707860604006854b10b21eb400c83130146055c0d0817b01ed0c4e006801b002a0064189828b0d42125c0d080f7014a01ec35f84aa862703ec3b5819705f602ca183c7690919025604a830683e7174c0f987fe86230c6c19680b2861f077c32d85fb024215ac2e99800861702843ff4309892e421413c430781160092182c18f10b108be2fd860d0d2907460e8822e860719a45ea430183fe07ba0fdc1fb03dd0bfe209839a85fb035c3ff42f788362252177d0ab02f10bae34f81ab06450b9634f852f003e5162164c52f1c150afe1c480e0857b115c0bf877c854f027402e42a580e227aa150c69d02810a7e1a0853d0f0d0a6e072908b0ffd0a460388ae8851f01c44f2428d80e2277213fc49704f30e1c070427397c20172137c0bb13f509b684580a6839305fc0fe83d7242500a6014826d05662da41fe851f039109b60708427057a0c62135c07110a109a64118267879a0902131c07116b9097e273851f269d09763228b2484a3076c23d975b0abe0942107c503041d096e31580790272440a12cc13928ad09561d181170add08de15f8236849f006407b819a848301c44f0423783d631e2119c119064908c608c8024845f03942ea422d897a43941d1422b918e1552113c3a30281088e06b81408443048c32d421f87461ffa107c3a30ad504ce0999766814b04cc052420b82661622104c133250105ee099817a814304cc05042078266162a095c1330255081609992dc83ef04cc13141ef8266099a0bac13304b901760ba805c82db05b402e417182e20172096c12d00b9045e08b805c8127024c02e409d813a0172044c08900b907b62e0805c81ef03dc02e41eb8b0601720f3c57700b9078e2be805c82a7054c02e415f82be01720b4c16900b905560aa805c82c3058402e415182a201720b1c16300b9053e0a7805c82cb059402e416782ce01720acc15900b9056e0ad805c8123024402e41df84b201720eac39100b9021e043805c823b047402e411f823e0172090c12100b9046608c805c81db03b402e40f381e60172042c08500b9074e12a805c811f023c02e411b823601720a5c14b00b905360a6805c80d7006403541cd8b9e608a0d4c1a910050726168879a820b191408241c780da0a4203fc21700fd071610983ae838700644ca41898bfa0622071c18f01c507061538c32837f09d412741b384ea2f42081c5f90205062e0c58320800b006400241ab8032088a0d4c0191299069e00c886e83430064474419d803231220cdc18f17a5065e00c848e832b00643de4193803230da0c8c0190dd5063e00c95f4814b1364052417b89b216320bcc4d90965055e26c84b88293136425a414189e206a209ec573035104ee27781a8827312840d44135894a06a2096c5810351045e2bd81a88127024c0d4411189da06a2087c4eb0351042627481a8813b02740d440ef894606a2044c0890351022e04581a8812b02540d440e5899e06a206bc4cd0351028e06b8960813751c491d4099913a) (ReplayFast.packedGroup 6 0xec13882d905ba1ffc10f829b043a07340cd409f8d4201f413e810b00de195c3d5807d117e1a840278641019200ec138809f043e382c0ab80f730360c8c06d84d101b1036e20693e505ea0cca04fc10b00de195c3d581df00fa22fc0ea86a10c82032400f803b04e2040459980ed00be027c9ba80bf0c2609ac0f282fd124a120c06d4101821601bc0ef807d117e075401d81470202027a0a3c64106d9042e03e801f019222fc027803b04e2042c0a382d9035a0a7402e809f04c2048408c866512fa1ebc32f87a50d625ffc06941ad80fa22fc16c814702030cec0804147819201f445f82d9059e06b403e801f0f5e197c323810b019222fc159804f0d4200ec1388147053a06c40a98cd30232254c4be8025229604241098e0b0a46035a0d8c0c900fa0a7400f87af008a013c0de802f00661e8c36f8feb03620794096828e83cb013c35081d19c1644340ab41bd86460a120d6c26106320384393872500660b9430f41858e42187a085c07d0d4209f207ac1f70c8e087430940d386ea408c41e40c980fa1fa200fc005003d01f620a8051050e125c03e80c90076125c3fa84090686548c19b845481930a9414485df051e007c02286a1009e382c1be80c9004603d4381831304aa045c0a881d681930a240f7807703ae518c20f407d80a2291431585f480cb098413c405180ca1a84027828706ae055c06a80510f5610241a640658d42013c143807d082a034c130806501ee0a1c02786a1007609c4096842507aa042c064832f062e46d4b12895303090326138803b009e105403280d30d420a1c21283d50216098463a812d01ee00f4044821d004a141c064935f0201042e1308665047604643f640d380a2042c18b80d307aa09a4204847c81a7042c18b806501ee013c13880d312a6085408c962481a70a1c0328271009e034c0c2c7f5009e1a8401d8271084a31d488680250baa055c072410b850e09fa06bc83d25c61d84296837481a7004c1194065850e019413f841503dd017e41e80c1013d0146143805f210a014202fc05f04e2013c0c2803b0fea035c0858025050e01440698271009e00943fa803b2115034e06981d08217086c07882ed0dfe20f203ec35702ad017e03e805f00a2035c14387f50076125c069810b033e18b424391a102ea085c8b686130a52027c669812a833f07bc13c410b81aa0a72069c497010b0e3c03d83f880fb0144032c2872109017e0288287210a0a1c02882050276013c0508059041e004c1388497071e017c03f88f71351017e02f8175090d017e5768497071e0382028c05101ee035c14387f5009e1a8401d849700be14bc096852d0a42079c0f581bd02ae184c4138217008a4604130816b06fa107c03e89c70636186c261405f81ee019402f803c80cb03dc06b82870fea013c3508271065e0c5c02f91b5088e0f440cf816d075a0194316863102ae0394042826108f20992042c03b299101968da83d1075a0ecc138804f033e1fd4350803b12da1354a6491b502da019413281df0f05019640d87ab04c101463fa804f007609c4028806519a624e2032c0d700be01940428151030a013c07b87f500761bfc41e8cd303c9021607b805d065e0c5c8da81f880cb0614350804f04e204b4296815302ae17440d6820080a30a1c24b805102aa054c13c405181ae1fd4027803b04e201442ff821912721744032405180be035c3fa804f007609c437f808501a6042c223890b076208c4028410b81ee0c5c17681e500ba042c1328243202d034e08e811f0f060c5c12440858fea00ec669808480cb01942ea40858076035c02f804f04e202141ea890a810b03dc18b82ed03ca01741d8810b105e405c332405f850e125c02f814d029609e202fc7f50076035c069828701ee06f404286ff009e1a84138805f033e5a9c1768375004a1e8c085419f921658940cf405f8fea013c350808900b6017c8148156810b03dc02786a104e2085c49c91b50112016c02f8085065e055c0b8902b04c106f60b2816704fd034e143849701a605940b3827881a7034c3fa804f04e206f449c805b00be40a20dec7f504e200ec02780d701a618c40f986ff037a09220f9c1e722da140c87b893881a703dc06b87f5009e1a8401d827102ae04b4044893901a606f4124981b2f5e1eba0dec0f704e2058c0a683170f06589414c40d78fea013c350803b04e218443b9892506c204e406b81f301ee04b483882eb06d2121c11b81df0baa1ffc14d81bd00da052cb129027004a0ec41e6845f11ee0be412c81f10512176ca4e963083e70d8c3508271124a0d8406b82870fea013c01d8369090e0a6c2ea81f306150da63b687d886c70d843b6877301aa1eba1b0c6a1009e055c1438357884a44321a6c47f064215821a5c4c709b61b2a00ec01d025501c60388be4868b01c45fd402180e2008213dc07104f50d0e0388862867f01c45b242e780e20b9a199c07119e50cc603887f8864f01c468e432580e2116a190c07112ed0c6e03889ae862b01c483e40e980e203a2000c07100010c4e03889e6862301c44ef42f980e227a2144c0711355096603889ee83e301c44e6419b88a212c43928676824f0a2c84241038c365eb2015c02b020103461c48450805700ac06882df095900ae068812700560b641ba402b824e034408186b10056190406cc5d515f2)))) (q (q (ReplayFast.packedGroup 6 0x3f7c2ef88ab025e438408981f104d64c6c77e810d0c8a090418895732ad61dcc1019165088a2c4caad411385a604243238135080a436c0ed8112826b0c440e091f5278a096440d91112e9a04d40d94147a1b6090201bc49705a607bc7198c7f1cfe387c01b8bdc81470a9403e80c5092e0034084801f05123f7c2ef88ab115e04bc8918147008a104c206828d06220b9c9b3931f26ee191417c81f1030e40a423c84010145051e1448413081a0a34002831105463f7414740d9801a01f406c80c5092e057c0a486430212007c0b084130b2a190c14684570b52051a0b0c595120607ba0afc0c5092e01f4064852f29ea03140e684968293003406c86430a5e031403e801f092e07dc0a494f501fd05260fb810901fe07dc2ca85a90826051e14682bd1c422e92071c0bf002a084c70240d98a5e081c03e40c580fa003409d801f0566036403e80c5003e003409d8acb056601f4084838f01c503b620a828c81c7020c5fc8b91058a2b4206cd08505750316159908480fb0364006813b00fa007c06281c7092d036600680d90b2a031408b81090106191c322947111ee09ac5cf8c3881b3031403e800d025a042412f82a906060aaa062c413001a04ec00f81d505c201f408b812d051a031422b828d0efa105c84b40c58f0e0d240b595630d3a40cc7b88f4b00c61f2486d876d042e0ac434186752712038c24f4083a69e548a03ec00d0276007c0b4872f003e057c0b48349001a04b403e81170f0e054c084813b01062b2c15992050f0a0cdc06c828d018a0fdc82895232e4a23dc5ff40c58f121e14ab1819107ca53d43d8859513b6031206ccacb05660f1c0fa96d9091612a41628b9081070ad4130800d022e007c0af81690f0e0d24096807d0f121e14ab181530212125c3238413018a0a3424e90510d06020a062c2f30baa08e4309400d803e0034062815f02d20d240a3804d0b7e0362064c41703dd031600f80c50b7e032400680eb83de031e20b9084818b032410440b58cbe1eba006c0c5003e003405a814706820d1c0b0853113f502d605a800d0192007c004804900860d1c3c3869d0a5e08240bc81d52156125c7e686bf01d9003600680b5003e031c296852101fe125c35f81f30fea0f945bd843c818f03ac0218049001202d4064801f041203640ea84970d7e031c0bc866901db0ab465f40c78192082400f80b501d6012406c8a39001a42ac06387af0b2a190c97587130361031e21b80c681b30d2434e82ef01b1031e24f80c681d7007c05a8457051a007c3fa84090826125c35f8279210a059c07585952a4632fa075c279210a059c0a3814902ae079c33483dd055607a2063c3e50519003606280b501d6003406340eb81d6031405a80c9003e03b40e8820902f614b4290864305f6421436a8413051a1a0424f41d183aa125c17d86bf0cf60c1c14683e508120f12076c049018a007ca87834881d702d406280c785f619ac0e840c5816a007c005801b028e07940768349068e075406382ed018a125c35f80eb03e70c1c14640eb8fea0f94204961301d60f14309866d0a5a382a0f2c00b028e02d40809085039b007c07fc41308ae0a3205ac1cd016a007c026814703ca14c41a380c10b7e03fc84282df10d103fe0e680b5003e01340a381e50a620d1c17685bf03ce07540b38497009a051c2988347002607340f9866902ae07e400280ff0e3623dc6528409115107e62ca849715ea09dc3bc865f0812548c0e3c1c7083d07ce24b82ad049907960e680b5009a051c064801f0292382c2ca8669041228e432180ed03620d220e6c04d0a5a16a40a440b5819202d4104804d016a382c3348149028e032400f85951472190c0d885950692056c3978067037b105c209840d108106c60ea8167092e1afc0338cbe816b01340a380b50fd6032400f85310a4216fc0d881d502ce125c35f8af5009a125c65f873f0bcd06c60bd8643068e42140d8843d08265a920d8d0850efa06b6209828c816b007c0268147019202d41048531068e09d417d871d0cd61b540ab859502f645b40be96bb004a26b4a7d4101803e16fc08040b5809a051c00f80b50a6205847058ae5068102d60268147003e0d241a381d502ce09d417d84970cd619cc33d8157016a165457a80670499051e34e82c882171c2c12c40c98f5a0322080c3490682012413740db80b204aa064c045003e03242df828f0dbe00cc34e80d99c1601243e440c9808a12541be80c90aea0a3c36f87ab04b25184385955e81930df4064801f092a082c2978531068e0b8c18984bf008a0cfc523870d110a221c28e91a911fa036403c82890f56117c190826b0cb242b206cc4df0b6e1eac90a82588193011424a81eb03c60a3c18984bf0e1a404204fc349068200bc0ad92050e5d01f60af816906921a743e4403b8aea1eac38d88f70cb2187a00fc4950d42013c064810b0076007c70581eb0aea0a2418985e100f212fc108401f8076042c03e801f01aa0b3452287ab013d034e14794e10625027e022806f84b20a3caa9831280771a84027810b0c82032403e801f117e00ec0378657013e05d406c93e90036084c06d813913f6417c13e82fd043e0b6406940db8216032403e80d927d2005404f804f0d42382c099829504b60a2206cc04f00fa032404f86a102ae042c03781750cae19043d588bf009e) (q (ReplayFast.packedGroup 6 0xd741f1405980160594013404f8cce1c942d0403f8d3609ea01bc7a300430d2c3834011801a03dc0d0400f803201141c186e10e62233446b91952202514455884bf0e1a153c2f1911e801700dc0058011001e031401081d503265ffc33b4037801e004400580370043125c35f8021018a1c6c7e7403783aa0064160400b801612b4008801382c6075a005c50302120044007800b0086004c01b81d5092e029c35f81fd060e03b201bc2250021004e00f82db147d002e00580130d3a00fc0088503021200dc0ce81d5092e0d9c0e34037826a05b43218011248e174c2e58037008f009c0ea4037892e60140e34013826a002c0b6811b001e2f1c0098157009e201409a85030212011c0084013826a05b400886690cd61a841a388db03aa125c83381c6801700440a8800b0d42009cb0e85030212004c008400b826a00dc5e3801102a258742818109001e055c005804f008f2374009403780220544b0e850302121a740ce801f0027075424b83670499004609a8011002600dc316865b01121a740cd871b033a423453a801f02961cba01fc027003d004e008813b0026004409a862d007e150c13585030e3623dc7414013802204d401b803f090a151433f80130c82047c3168787008e140c47b871b081a0cdc7bd4037802204ea009c011027604d40a4854505d619fc008803f090612141e883b5026a18b42a18507029219fc08f925f007e19042488083022601040124011826a019401f864509220044009817100ba047408c8043004a254c2cd82132296035c3ae853900d6007a009c1350126019401f8011008a003c0e9801308f200dc11e80590dc2023a02cc0430c8a1e8403f4013826a019401f80110c8a003c02c805f025e0404379801f0a72055c3c388950132165401e801304ee029c209865e80bf19143b992eb042e206c03f80f914da17a4087805e80ff040437986ff0b2a055a02cc13500ca00fc008800b0086013c257809906921e1c0d5808c807f077c63c4011826a151400780590f0e03e405180110016060c01f808d0296024413f403f8f0e03e401e8091007e0cdc24b86bf060e3dcc7608d451b363dfc34b8344802304d402c87870146019403f82f1013208548d3801080ff028c09a854500b21e1c07c867f00ca12440d984d700fe052c0464011826a19fc248854500b21e1c07c86f301461e9408f80650c8a044c05c882f09ae110c1dd8953002102e609a867f092201643c3800f014624cc3d2811f00ca19141788099007a216c7f5943304da5fd4209812880b3028c02c408f8656090202cc1350292151417580650922023c0208059017105262ff81a90c4102e6b12897880b301640a5811927760092047c065026a047c33f85450c8a024c01e805d024208fc0ef87712fde5ffa032c13501460524032803d011e0236080877325d602e404681590c420c8c22341598f0e1cbc902915107ee48f205cc1010de64bac00f87870e5e48148a881bf149648f2047c895003e12b2032c1350292028c0328787003e188433f8447048207c4233856080cb04d4051814902021bcc3d580b902e20bc402c80c125d622e438981d9011e024403284968293028c09a800f025f009c087c10f0a8a0d2404492a50d4218c40ab410f81f21e1c34f81a703121e9207cc2eb063d02e60ff826081471e8c0cd40938032063c0804089907a1c640804083826a0db401e4047887227d201bc03d04860172007c037001e066a01bc03710be00dc243820f0746052c3ff4037826a003c01b820f0746048402381ed0ffd011e0328261054e125a01bc00f006e011c04e8481003e313414f4047826a00dc24b8047003e151411197fe808f04d40078787240a0512007c03703aa011c0a6820f001e008438d400f808e053401b81d5001e088c5b9815c801f011c0b18487012607b40448135006e07540778139021e04ec0af88050dda0c7400786450b62020a007c6450146003cab5825d081203e400d94330171028e35b86450832003c07c80a3124e07742ea86ff048a11f2023c12f067a0524023812f026a00dc0af81d502b1057e00f848882b3125c3ff82fd194a03941564149890200dc00f81d5092e04ec32287ff0ba6172c635824c82771ebc127818f045d04be01b8135043e120400f811585fa045201bc037025e318a01bc19b026a00dc0c997ff034e1b1c1078787023644b201bc1350a8a0d2441e8375147e29c401b413581ee04d40ac8026826b03dc1c18450825f0274013411f8bf2181c2a1410182021512089d08b19a600f2086c2ed04810426269811f0ad5040600f83488003000458c87d48143422c099405b80b6073c05040d9851a0ef424f40b9851a127caad83bc81471adc2154037813a00f2019c28f06265be412c400d801a00dc166885f006e028c32c8319030a00ca051c0370cb200dc3d6869d0172003401b80d50c824dd437b86c90146195430940a3801a00dc06a950501460c7419a80b902460b343208109027621a458f80e3048e085c134955b078902e601b800d059a1eac05c40c58e1a0c4a05cc65911ee1c6c5c040a3801a00dc09180d5003e0404051869d0c821f240248a7713f602e4315850c814700dc006812307120b343d4807d91ee1c6c3374037818a125c20b807d03de031424b80d902020034084813b003e028c01b82a50512) (ReplayFast.packedGroup 6 0x479c32080e30a7600c401dc79f0d9d00c6014800b066a2012017c00b03ae03ac00040298002037c0058001071a1142013c1750cb5007600584508033002c0688000800b002c31a818f000a06040c640058032002c0c7810101e218d400280dd0d2a014411a400b805e125c0188041007e00a401d8001008e05ec00e800b005e125c01880410f5e14dc15b967b01e2009c088809500b6166c8004047803a002c000802f092e00c41c2967b0c8604f403d83f9014a165c8454041807600143d38305003a002c0178497011604f435f800100620e1401485252cf601045fc8027014a019409291a70812011a045c0050076000400e800b005e125c0188537056e00a4b3d80f102f6010424b80270286022c088809500b623542cd81a520020712018c02f006100a60178001210a00bc0008093040a125c014819e812700bc24b800101aa42140cf402f8076024c49980990016025c20b81b528620a1c04f800103ee0acc09e802e813f000400e800b03ee59ec04981331105025e3238099003a002c04b967b08265a9446080b525f5026600080c90002007400582bf065a03fa04bc00b000a0a1c00e81810a6e14d407880dc8127002c0064037883600da008c41b0021023e20d820c811b242c120408983b20902042c4d70481020e20d826280ff106c190407d909a0902036c7b9048101ae3e0824080cb52ac1204061a2ea090202fc9250481017620d871c80b3085c120404f888a0902023c41b08fd01060028001005210540cf403f8002002c00e8029033e0e3c29b82b72cf6149429a80f1001a0fe420a807b0f5e197c05b864512a2172c07292fb004a03d40be82008053000404280d4804f521c13c401d801600743798001004e0e240149085007e0a2c1a3403f8016007400686f3004e00041c48029062e1a8a014c6f306920a2c24b86bf0951009e00e813d07ba002c014801d0de6000401380378cd65a5c41e8127068d009e005800d01aa009c09e80290002444458f4029803a002c00680290de61a8a014c029001600741458001210a000401b803f01aa07bc0ff886c807f19640bd4037801600741458497000204f41c786bf095200040058127003900a600e800b0516125c0148031a10a000200ec01d027a00da00ec01d0016000402383890882038401f80af01620d6c1d08317003a00c4321855d000201047028061057e42148148417286203fa023c03b02f60002020c0ad007f00041c4801d0016003428786af088200d407487d52086038400686af210a0acc14082d90bc900c60188037027a0074005800d110500c6018803b0f5e00dc01d801d00620004020908505aa01b41c48251007e098c02387e1027e109c1b7822a808f011445891c1054901060008389003a038201fcb170abe444201bc01d00761104005800d0d5e0004287817b0712038484282b3260a0c642f2868d062e0c9405883a0806300ec005800d004e00740008309001600340c7982d24020f7cbd7803b000205ec31a854925e6001400e82b3050e0d1c36b802f22962c5c030812a805f002c00680010a1e2c7c1988d6f260a35ea00ec03b0016003400e802783421eba00ec03b003a00040f781ff0002009c0648000804f4214436401d807600040f781f7039e068c00e855d0abe066200ec03b03460004005800d02f600743b984d7004d007601d800103de05ec00e81a303ee073c005800d00620bc4013801b005e00dcbfa911b0155007600b801c806300ec00081ef02f607dc11d81a3039e191c005800d006200dc90087a4806f063c3b880fd085500c6131879f28f200bc2808522805f000441e834705b24212013c0010256036c010c0e5016d0046209840d01b1003e35e82908017000406f8027001e010400080210602002a007c01903722ca41a488810a661b3408287af001e0002005c00b03722ca4018400f8aea0042005c00f00022e9c05d800a804300042ba87ab00230e3403e400b8a6e0c32000c00b00020064008400f81860bac0674001801607ac3d7802f0016079c09681eb001e008402381b9013e14bc29b8883012e00044cf8795114d0006010800b03d604b4017800f03ce011c0dc809f0a5e14dc44185330566191428780372a1e02b401f89f50cbe0f1c02780010881013e39c84530e4a0a5c2f5403f8bee1aa401f8750806f09d4322877305da002c0438091127200942cd85228043003c322800b025a0cdc24b86bf0e7e12a40b396d90499003e00581eb03ce04b40108337092e1afc007800d095205540b3831707c60e2c1b2803710d500860058021008f059c0234021882e0114017800b03d6008414383830dc2397429b82eb12e61e540474021808a00bc00581eb03ce04b401082c101ee0b740b581071d261c0c189810305490086017800b0a6e0bac010816b05a20a12010c00b05d614bc096814f081a1444005814f0a5e197c32281eb03ce04b429180bf06da206c12381c1004100be00581eb025a05940b48059001a013c01786bf092e0a1c002804500ba1b64175805f054a1774b0c8241103606da02fc059009e002c096802f0d7e125c0f58287000a1eba02ec88b0ccd00be0278059001600340b4815302ca079c096866707c600bc1a7838a805f0c8c017920506aa1cea027c059001600340b4815302ca079c096872f0372481402786670b42))) (q (q (ReplayFast.packedGroup 6 0x2d0c24f828c804b5a0c15240218042009c0188329003a00a423a845d091a1c941618663092e2f3414b840d08261c14041807c8043003c010872b01961b6492c8031001a3aa417c402180620ca400e802b00425ffc00c83a3059a0a82010c2e907da0feca7782b100d2008400687fe800f01040194003806200d434780550586000c00387250652194c225800d0dba0d543b29205022e136c22481650881001e057827a80070154392803d005a053c0b28d81005a00c401e8055006a0b0c24b8091010e053c006868f065209d4026810d004a05dc1ec86d119f609ec408800307d620ec003855902fe013c1fa404d805a00f402a803505861a3c0b2814f00620ca4670827b015a0172016c031007a0034029802d10ae00f4029835e805b00c419480550e4a00d4161803d001a014c02d8117240a0d7c3478bdd005a20643e6804d0102015c672405b98da36bc6db8cef0aae0c9a029c031001a015401a82c30e4a0bac18e80c100a6125c17083e90b42018c0a981170262051c15886b5016d00f602f84ad00620ca418e803d0d9a1a74008805b0335017e0328690809f0f2ca404035806a013c04e833700a9013e027805e80cb052c0eb405f85d610d2027c04f006a059402a82eb00be0d5470a405f85d600d40b2814f1add013e01a86bf05ae125a01ac0550e4a00c4175831d006a1afc027800d08c2014c397962d00be136c6c587a306b23b6202fcc650f460d646484053a2361bba027c03500aa1c94018832905d61b3418e8c95007a3ba426d805b009e3b7a01ac0550e4a00c419482eb0d9a0c7401a803d1dd2120402d804e806b0154392803106520bac18e800d022e014c01a92051916017c63283551911017e62f805f1b060d4cb6d8d8880bf5fe43e587d3062a0a0a01ac7251dc632646c68d25006a0b1cbfc954b0629014e01882eb063a054c39780531c51015601882eb063a114c018832900be0c746a1805518b20594683405580620c7402f83291a8600346a084db058a5ad402a8ce702a6341a02fc031063a114402f868f05d600c418e800d10fe0fe433386c10aae09ea02fc68f05d600c418e805f015e0d1413d83c705661afc0f684190ad2165c228814502224d3a02fc031063a0d440a7845080b70bac018831d04ea1cbc359822907ee070a028c7a30056089c818404f8d3a0042026ccb904f500fe34e937500320ce2019c03f001a0e8c05b4001800200ca023c00101a5010e000806e80830004104403f8002081a01dc0010f9100e60008564806f00041c9403180020652017c0012a5900ae0008fcc80530004a8240278002542a00ec0012a0d006e00093fa80330004a2c401780024e22008c0010ded003e000828e8017000421d40058fae2b6c05b400180160004002800f210a066a007c417001e001400b800b0002007401786410c5a009c00c833d0ffe172c0728011068e41c42a382770a0a04ac01c80b311ee358c66c4011801e00140178027001631e400e8019067a006c3ff80e50b96174c240813901de0bf43168641002e0004293861300221e8412188f726ca336200dc0170016000411d80bc8023009c00086110052094c095801b2866004200cc00b00020064218402980d6017a00cc0790511003e16f8018800b0004002801905be4212002c01d000a003c005800101f6065c0e7840f082e0804a3a90850055007600b8029001600040af80d0800b005c0058005043e0452002c031001e001414b8bcd0076007400b80290016000402681570d3a00dc8da80e7009e105cbf2403b800a003c5e680010016007402681570ce20f7442d81968063003c0188631001600048c080fa80630004007800b01f60a342e484170595003e007885e803b002c256400f801e002c00b981b0f5629d2007c01d0c5a002c00b85030a8600a400780430cb6072c00f969b05ed007631680173036003c0e5800b0a06150c0218029003a159c32d801f28e200c43d183a70a16423401540318c5a002c00b85030a8600a4021865b039600040358031021a0214a298609222e009a018c18b1c09007601486ed0de651c4005829314ea01b43d18088801f00a400580170c5a140c2a1801f003a1acc149865b0e5e142c01480173036002c31685030a86007c00e86b30062000401d872f063a1c4c32d873304ce003c25d826b00f2095c144403b8c5a002c00e87130cb600a400b85030a86007c35987330526606c17b83e90a1601fc00740318016087a007c0290016005c31685030a86007c00080a9001e159c3ff400f802e002c2878fc31aba3d240078eda803b00a400b981b0dda1eac38b401780020e2400b801c805f002c07d8000805707fc3974017802e031c0004017805e1904014967b0016000400b802718f200ac81396e7041e0a4c2e580a10062216c2188079121100c611e87a30d9e497a015c02900160cd40158804804f18b40058027000100ae42f802e802f00bc3168029066a002c0008017163e00ac63c823b0062158c04d403180162012015c029066a002c01580010826421200bc02f0c5a00a4078967b0016000400b867909a200fc32d859b12fa05d200bc02f0002421400b859b05fe00fa00bc029066a00bc8f3864101e2002c0008031007e005c7028c79047614ec01d8804807f18b4014967b001600044d68026806300bc0008029066a) (ReplayFast.packedGroup 6 0x1eca003c77b01990006007800103c200140f782a504c2177ca0088ab232a4384003800921b20182004c00f000200140f08261054a1864b3287b2800f003c08381210dea0c4a000c00f0f26001c00081f10216002402286df190a23e447e900f110e234ca9c872d06260e2419b81e30e020be496181ac80131eb4003c00103e2411c1524001801e000415285df280222ac87091f521b2051c3d94001800e0004004800f0f860332000c00f000e1d8c3c9831300160c440ed807f00020034083824b0bfe24d4110400da016003a005c00f06261e4c47b800708ca510c005800f08ca1d4ca6287630f3a23e443d80cd001e13f431296f9026e4d52003c1470622001c0048313001e11bca21800b8246075a004c1e3061d001e007814706221e4c1c4810b08de03347fb963480030e243c9800101990016066877b0007000c02281af001d000e001869f0062007c1978015008a002400382f9084a00144324009801e000c01b86c90062007c175869f04e200a40228ea9054a445402583e1084a105c2068b430512546c04685df0d3100162ce8007066d000e0028031001a000c25840058006005401480050e72104c1468769079600b42d54005800a000c19b84a8800b0014001801500620c7400e801100620c741be80050006002c00a802900560114004801a80231ab439c838b004e1d2a002c0030db201140078005092e0e1439888cf11ae435488080110f56507412c4011804a003a002c045002a001c7548004800f0be420987450519001600a8031008a104c20b828d008203ea001c007051a002c01884150812104c24b86bf0006003401f80c48007125c35f8725005601140028003001e0a2418897df054a1eac00082cd044d000e35f8003002e004c008801780461e1a008c1670499001e0058725002a00a40158031008a1d14008869d000e00cc21a83cf079615440168598800f004434e8045002a1d14018802f0006001c0104011808a00543a2800b0e4a00a4015803100221b3400b80190067001c004c0090062114c2fb875703aa0554b6c888c801300c43a28007078e0f3c1e58009005a169c2d7816700710026018877709ba07540b38009193a125a016c1c92a3610341fb824d092d006600b8015086a0f3c1e584ad0aa207242cc4017802a00a4018800d086a0f1c1e783cb0aa2166400b85a92a36103c9f2400b8062002c006869d003219da005c00b06fa005401886d9008a00b4007924b11ae4404439803b00660a34076803d082600d414480fb092e0be42ed87ab00ee1afc000822d028100ce02286d900620054016800b06fa003c92588d7220200ec3a282f90066445201dc03b051a01063a280068077010401e402d801600c40ea8497005a00c40ea831d005612b40a68b7310ea204c35f805107921efc31e402d801600c40ea84970056059c0b48af5007200b40e340398062075424b824d03ea0022013c697004d004e0098480804f02c4038400b802a00ac01886d9008a002c194803b0d3a00e41468027007a104c20484970d7e001475240359d525e5c07d4027808a00540058031065200ec34e8039051a1b6401a800f007a010445888d3004e492a020c00f0826125c01283850d7e1eac1668000807b003c39488d72202102401283110f5609643a98c52806b00e414686d900061ca446688d7232a440443980351fc603b415284130512048c0f184972a120c4a01cc0310db21d14010800700061ca446688d7232a440401ac00f05f23aa4152945127da045c2da92210625001e17c8ea9222a00e400340218e8a00c4194801b00060be4754911501f607ec0fe827280371da4256873903920f2c2d5400b8f0e006c0058045002a1d1417c8021222a00cc01a815b007307240fe81ef0ef900d6015872f10fe06f424b4033802a12b421a81c907961662010c031001a0082005c045002a1d1401887ab05f2010c7548049001a002c01f401b80360a32016c4090555008634e80190335006e00d80210f0e104c204849728ea008e397815b1d49008600d80190d3a1e1c06586d90046008443d88cf0e5a009e2098385092d008600780450c4a00c440e84fd06260e8c2098415092e0504166819e8037011400786250f0e032c01886d90042008c013887b103a13ec27e831307460ce42b882cd0036001a013c8cf07121cb2011c02310f6233c0b787288047003c987851905f21254bcb8ea9008203ea010c00f0f0e032c01886d9008a03cc010800b004e21ec98782f92f2e3aa414482a50bc2008c2098336804f233c42381ba804301140078625004e00841d1811726ea0502013c00f00621b6418984fd103a21e443d915d232a233ca6f92210e5a0d642e285c3066e0d5420283f30621008608b8338802b00c4016801500423a54598830080433f445988006802b00b400a8497004200ac0188045004e0cbc16f8047082e0a2401987ab0b4a210c085807919bd00ce00380fa804f00b436c802707121c0c0078f7d0e5a235c73091010cb20092016c015092e008401881d5091a000c01c87870d8e0b3c174402788ea1c94331401585660cdc00a803108ea123439a832f05721172004c031065e0aac15680670812002403a4015856600a40158027081e105407682af00120054a8a83c10eee01d49274027856600ac0188475065e0aac156840907ee)) (q (ReplayFast.packedGroup 2 0x1c15280090626002c1d1864321b223fc88090291fc60be2005c00f000a001c152861907a5001e003800523a2003c57e8044801326140074005801e0014152800900e607c2004c00b00020a240e980088017003c00282a50c320004144965303e2599420787b280130164002800105125c4c0a3810702e6) (ReplayFast.packedGroup 1 0x300021e9c12c4001801e1e4c0028763000e0a9430c800103e21c7c04790e68003000414481cf000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43129 : (runProg 6 (evenMask 217) (s43129,get4 s43129 0) p43129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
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
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [15] [40, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6237 := (m.poolC false [15, 18] [40] 0 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h32 h40 h56 h64 h78 h87 h92 h96 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u108 := (R u128 (R u124 (R u92 Z3097 92) 124) 128)
  have good : Claims4 f s43129 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z613 u108 108),Z5247,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1398,(R Z6486 u122 122),Z1398,Z1398⟩,⟨(R u109 Z2319 109),(R Z7258 u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z164,Z3680,Z164,Z164⟩,⟨Z906,(R (R Z5667 u32 32) u96 96),Z906,Z906⟩,⟨(R Z1621 u96 96),(R (R Z6773 u16 16) u40 40),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2518 113),(R Z7373 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3886,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1098,(R Z6066 u30 30),Z1098,Z1098⟩,⟨Z1913,(R Z6917 u16 16),Z1913,Z1913⟩,⟨(R Z2786 u120 120),(R Z7507 u116 116),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4588 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u23 Z1204 23),(R Z6282 u16 16),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2088,(R Z7065 u16 16),Z2088,Z2088⟩,⟨(R (R Z3182 u30 30) u64 64),Z7682,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3508,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z693 u16 16),Z5346,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1490 u30 30),(R (R Z6582 u30 30) u116 116),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2335 45),(R Z7300 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z188,Z3733,Z188,Z188⟩,⟨(R u23 Z941 23),(R (R Z5759 u32 32) u96 96),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1768,Z6798,Z1768,Z1768⟩,⟨(R u113 Z2558 113),(R Z7402 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z335,(R Z4166 u78 78),Z335,Z335⟩,⟨Z1127,Z6122,Z1127,Z1127⟩,⟨Z1970,(R Z6940 u40 40),Z1970,Z1970⟩,⟨(R u56 Z2841 56),(R (R Z7552 u40 40) u116 116),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z484,(R (R Z4861 u32 32) u96 96),Z484,Z484⟩,⟨Z1266,(R Z6326 u40 40),Z1266,Z1266⟩,⟨Z2176,(R Z7138 u30 30),Z2176,Z2176⟩,⟨(R u128 Z3241 128),(R (R Z7774 u30 30) u122 122),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3560,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z756,(R (R Z5454 u32 32) u96 96),Z756,Z756⟩,⟨Z1513,(R (R Z6654 u40 40) u116 116),Z1513,Z1513⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7323 u16 16) u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1001,(R (R Z5788 u32 32) u96 96),Z1001,Z1001⟩,⟨(R u43 Z1793 43),(R Z6848 u30 30),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R Z2652 u60 60),(R Z7429 u116 116),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z4474 u32 32) u96 96),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1143,Z6178,Z1143,Z1143⟩,⟨Z1990,Z6975,Z1990,Z1990⟩,⟨Z2963,(R (R Z7600 u30 30) u116 116),Z2963,Z2963⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z5013 u32 32) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1304,Z6370,Z1304,Z1304⟩,⟨(R u43 Z2221 43),(R Z7177 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3326,Z7799,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z826 u78 78) u96 96),(R (R Z5611 u32 32) u96 96),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u23 Z1583 23),(R Z6725 u40 40),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u49 Z2499 49),(R (R Z7341 u16 16) u122 122),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z268,Z3861,Z268,Z268⟩,⟨(R Z1038 u116 116),(R Z6012 u116 116),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z1860 u40 40),(R Z6885 u16 16),(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨(R u56 Z2749 56),Z7470,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z395,(R (R Z4560 u32 32) u96 96),Z395,Z395⟩,⟨(R u23 Z1160 23),(R Z6240 u16 16),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2034,(R Z7023 u40 40),Z2034,Z2034⟩,⟨(R u45 Z3119 45),(R (R Z7654 u30 30) u40 40),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z565,(R (R (R Z5138 u32 32) u78 78) u96 96),Z565,Z565⟩,⟨(R u92 Z1347 92),Z6434,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2251 43),(R Z7206 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3463,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u45 Z627 45),Z5267,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u124 (R u92 Z1443 92) 124),Z6506,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u109 Z2323 109),(R Z7262 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z174,Z3686,Z174,Z174⟩,⟨Z921,(R (R Z5708 u32 32) u96 96),Z921,Z921⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6779,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2523 49),(R (R (R Z7383 u16 16) u40 40) u116 116),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z304,(R (R Z4082 u32 32) u96 96),Z304,Z304⟩,⟨Z1105,(R Z6084 u116 116),Z1105,Z1105⟩,⟨(R u109 Z1930 109),(R Z6921 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2795 56),(R Z7513 u30 30),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z460,(R (R Z4741 u32 32) u96 96),Z460,Z460⟩,⟨(R u56 (R u23 Z1211 23) 56),Z6294,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨(R Z2098 u120 120),Z7074,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u128 Z3198 128),(R (R Z7699 u30 30) u40 40),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3515,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z5374 u32 32) u96 96),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1494,(R Z6588 u30 30),Z1494,Z1494⟩,⟨(R u45 Z2339 45),(R Z7304 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z192,Z3756,Z192,Z192⟩,⟨(R Z983 u87 87),(R (R Z5763 u32 32) u96 96),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1772,Z6803,Z1772,Z1772⟩,⟨(R u49 Z2579 49),Z7408,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z348,(R Z4188 u78 78),Z348,Z348⟩,⟨Z1131,(R Z6136 u30 30),Z1131,Z1131⟩,⟨Z1976,Z6947,Z1976,Z1976⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R Z7562 u122 122),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z495,(R (R Z4867 u32 32) u96 96),Z495,Z495⟩,⟨Z1278,Z6334,Z1278,Z1278⟩,⟨Z2199,(R Z7142 u30 30),Z2199,Z2199⟩,⟨(R u128 Z3293 128),(R Z7779 u30 30),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z767,(R (R Z5467 u32 32) u96 96),Z767,Z767⟩,⟨Z1517,(R Z6664 u40 40),Z1517,Z1517⟩,⟨Z2435,(R (R Z7327 u16 16) u116 116),Z2435,Z2435⟩⟩,⟨⟨Z244,Z3813,Z244,Z244⟩,⟨(R Z1011 u28 28),Z5970,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1807,(R Z6853 u30 30),Z1807,Z1807⟩,⟨(R u113 Z2712 113),(R Z7438 u40 40),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z383,Z4484,Z383,Z383⟩,⟨Z1147,Z6190,Z1147,Z1147⟩,⟨Z1994,(R Z6980 u122 122),Z1994,Z1994⟩,⟨(R Z2970 u60 60),(R Z7606 u40 40),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z5019 u32 32) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1315,(R Z6382 u116 116),Z1315,Z1315⟩,⟨(R u43 Z2225 43),(R (R Z7182 u16 16) u40 40),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3339,(R Z7813 u122 122),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5617,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u23 Z1587 23),Z6740,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u113 Z2506 113),(R (R Z7348 u16 16) u116 116),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z272,Z3874,Z272,Z272⟩,⟨(R u23 Z1057 23),(R Z6037 u16 16),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1864,(R Z6892 u30 30),Z1864,Z1864⟩,⟨Z2768,(R Z7476 u40 40),Z2768,Z2768⟩⟩,⟨⟨Z399,(R (R Z4564 u32 32) u96 96),Z399,Z399⟩,⟨(R u23 Z1164 23),(R Z6248 u16 16),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2043,(R Z7032 u122 122),Z2043,Z2043⟩,⟨(R u109 Z3137 109),(R (R Z7658 u30 30) u122 122),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z589 u28 28),(R (R (R Z5151 u32 32) u78 78) u96 96),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1371,Z6450,Z1371,Z1371⟩,⟨(R u45 Z2306 45),(R Z7218 u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u45 Z638 45),(R (R Z5271 u32 32) u96 96),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u92 Z1453 92),(R Z6526 u122 122),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u109 Z2327 109),(R (R Z7281 u40 40) u122 122),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z179,Z3710,Z179,Z179⟩,⟨Z927,(R (R Z5712 u32 32) u96 96),Z927,Z927⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6785,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2527 49),(R (R Z7388 u16 16) u116 116),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u23 Z310 23),(R Z4142 u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1114,Z6102,Z1114,Z1114⟩,⟨Z1950,(R (R Z6927 u16 16) u116 116),Z1950,Z1950⟩,⟨Z2827,(R Z7531 u30 30),Z2827,Z2827⟩⟩,⟨⟨Z471,(R (R Z4774 u32 32) u96 96),Z471,Z471⟩,⟨Z1239,Z6302,Z1239,Z1239⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7086 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z3209 u122 122),Z7708,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3528,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z747 u16 16),(R (R Z5380 u32 32) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1498,(R (R Z6596 u30 30) u122 122),Z1498,Z1498⟩,⟨(R u109 Z2360 109),(R (R Z7311 u16 16) u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3761,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z988 u87 87),(R (R Z5769 u32 32) u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1777,Z6814,Z1777,Z1777⟩,⟨(R u113 Z2613 113),Z7416,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4276 u32 32) u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1135,(R Z6148 u40 40),Z1135,Z1135⟩,⟨Z1982,(R Z6962 u30 30),Z1982,Z1982⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),Z7571,(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4915 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1286,(R Z6342 u122 122),Z1286,Z1286⟩,⟨(R (R Z2205 u108 108) u122 122),(R (R Z7158 u40 40) u116 116),(R (R Z2205 u108 108) u122 122),(R (R Z2205 u108 108) u122 122)⟩,⟨Z3317,(R (R (R Z7785 u30 30) u40 40) u122 122),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z87,Z3591,Z87,Z87⟩,⟨Z775,Z5473,Z775,Z775⟩,⟨Z1554,(R (R Z6682 u116 116) u122 122),Z1554,Z1554⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7332 u16 16),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z256,Z3828,Z256,Z256⟩,⟨Z1018,Z5982,Z1018,Z1018⟩,⟨(R u107 Z1827 107),Z6859,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2719 113),(R (R Z7456 u30 30) u116 116),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z387,(R (R Z4515 u32 32) u96 96),Z387,Z387⟩,⟨(R u23 Z1152 23),(R Z6210 u40 40),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R Z2018 u40 40),(R Z7002 u30 30),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u43 Z3016 43),(R Z7623 u116 116),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u107 Z547 107),(R Z5077 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1328 u28 28) u30 30),Z6404,(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u107 Z2237 107),(R (R Z7186 u16 16) u122 122),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3372,(R (R (R Z7835 u40 40) u116 116) u122 122),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z149,Z3656,Z149,Z149⟩,⟨(R u113 (R u65 Z866 65) 113),Z5642,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1591,Z6757,Z1591,Z1591⟩,⟨(R u113 Z2510 113),(R (R Z7363 u16 16) u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z283,Z3878,Z283,Z283⟩,⟨Z1078,Z6044,Z1078,Z1078⟩,⟨(R (R Z1884 u108 108) u116 116),(R Z6901 u16 16),(R (R Z1884 u108 108) u116 116),(R (R Z1884 u108 108) u116 116)⟩,⟨Z2778,Z7489,Z2778,Z2778⟩⟩,⟨⟨Z403,(R (R Z4568 u32 32) u96 96),Z403,Z403⟩,⟨(R u23 Z1168 23),(R (R Z6260 u16 16) u30 30),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2048,(R Z7054 u16 16),Z2048,Z2048⟩,⟨(R u109 Z3145 109),(R Z7665 u122 122),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u92 Z594 92),(R Z5159 u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1384 u28 28),Z6462,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2310 45),(R Z7232 u40 40),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u109 Z663 109),Z5302,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R u92 Z1460 92) u96 96),(R Z6576 u30 30),(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨(R u45 Z2331 45),(R Z7295 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z184,Z3716,Z184,Z184⟩,⟨Z931,(R (R Z5753 u32 32) u96 96),Z931,Z931⟩,⟨Z1746,Z6790,Z1746,Z1746⟩,⟨(R u49 Z2531 49),(R (R Z7393 u16 16) u122 122),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z328,(R (R (R Z4151 u32 32) u78 78) u96 96),Z328,Z328⟩,⟨Z1123,Z6112,Z1123,Z1123⟩,⟨(R Z1966 u40 40),Z6933,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7535 u30 30),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z477,(R (R Z4839 u32 32) u96 96),Z477,Z477⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),(R Z6314 u30 30),(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7112 u40 40),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3235 u64 64),(R (R Z7770 u30 30) u40 40),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3543,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z751,Z5402,Z751,Z751⟩,⟨Z1506,Z6620,Z1506,Z1506⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7316 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3765,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z993,(R (R Z5777 u32 32) u96 96),Z993,Z993⟩,⟨Z1781,(R Z6824 u116 116),Z1781,Z1781⟩,⟨(R u56 Z2634 56),Z7423,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z359,(R (R Z4430 u32 32) u96 96),Z359,Z359⟩,⟨Z1139,(R Z6170 u16 16),Z1139,Z1139⟩,⟨Z1986,(R Z6969 u122 122),Z1986,Z1986⟩,⟨(R u113 Z2937 113),Z7584,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4981 u32 32) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1296,Z6356,Z1296,Z1296⟩,⟨(R u43 Z2214 43),(R Z7173 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3322,(R Z7791 u30 30),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z812,Z5607,Z812,Z812⟩,⟨(R (R Z1569 u78 78) u96 96),Z6719,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u128 Z2481 128),(R (R Z7337 u16 16) u40 40),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z262,Z3842,Z262,Z262⟩,⟨(R u92 Z1026 92),(R Z5996 u30 30),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1837,(R Z6871 u40 40),Z1837,Z1837⟩,⟨Z2734,Z7461,Z2734,Z2734⟩⟩,⟨⟨Z391,(R (R Z4556 u32 32) u96 96),Z391,Z391⟩,⟨(R u23 Z1156 23),(R Z6234 u16 16),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2025,(R Z7006 u30 30),Z2025,Z2025⟩,⟨(R u45 Z3108 45),Z7639,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u107 Z556 107),(R Z5086 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1338,Z6420,Z1338,Z1338⟩,⟨(R u43 Z2244 43),Z7195,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3380⟩⟩,⟨⟨⟨Z159,Z3671,Z159,Z159⟩,⟨Z883,(R (R Z5663 u32 32) u96 96),Z883,Z883⟩,⟨Z1614,(R Z6766 u16 16),Z1614,Z1614⟩,⟨(R u113 Z2514 113),(R (R Z7367 u16 16) u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z292,Z3882,Z292,Z292⟩,⟨Z1093,Z6052,Z1093,Z1093⟩,⟨(R (R Z1889 u108 108) u116 116),(R Z6908 u30 30),(R (R Z1889 u108 108) u116 116),(R (R Z1889 u108 108) u116 116)⟩,⟨(R Z2782 u120 120),(R Z7503 u30 30),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4572 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u23 Z1173 23),(R (R Z6272 u16 16) u40 40),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2080,(R Z7060 u16 16),Z2080,Z2080⟩,⟨Z3153,(R Z7674 u40 40),Z3153,Z3153⟩⟩,⟨⟨Z602,(R (R Z5198 u32 32) u96 96),Z602,Z602⟩,⟨(R u92 Z1389 92),(R Z6474 u116 116),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u109 Z2314 109),(R Z7239 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3458,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z618,(R (R Z5248 u32 32) u96 96),Z618,Z618⟩,⟨(R Z1412 u123 123),(R Z6488 u122 122),(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u109 Z2320 109),(R (R Z7259 u30 30) u40 40),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z165,Z3682,Z165,Z165⟩,⟨Z907,(R (R Z5670 u32 32) u96 96),Z907,Z907⟩,⟨(R (R Z1622 u87 87) u96 96),(R (R Z6774 u16 16) u116 116),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u113 Z2519 113),(R Z7374 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4010 u32 32) u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1099,(R Z6068 u30 30),Z1099,Z1099⟩,⟨(R u109 Z1918 109),(R Z6918 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2787,Z7508,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z449 65),Z4648,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u56 (R u23 Z1205 23) 56),(R Z6284 u16 16),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z2090,Z7068,Z2090,Z2090⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7683 u122 122),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3510,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z5353 u32 32) u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1491 u30 30),(R (R Z6584 u30 30) u116 116),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2336 45),(R (R Z7301 u16 16) u40 40),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z189,Z3735,Z189,Z189⟩,⟨(R u23 Z953 23),(R (R Z5760 u32 32) u96 96),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1769,(R Z6800 u40 40),Z1769,Z1769⟩,⟨(R (R Z2574 u116 116) u122 122),Z7403,(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩⟩,⟨⟨Z341,(R Z4168 u78 78),Z341,Z341⟩,⟨Z1128,Z6124,Z1128,Z1128⟩,⟨Z1972,Z6942,Z1972,Z1972⟩,⟨(R u56 Z2844 56),(R Z7553 u40 40),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z485,(R (R Z4862 u32 32) u96 96),Z485,Z485⟩,⟨Z1267,(R Z6328 u40 40),Z1267,Z1267⟩,⟨Z2177,(R (R Z7139 u30 30) u40 40),Z2177,Z2177⟩,⟨(R u128 Z3246 128),(R (R Z7776 u30 30) u40 40),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3564,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z758,(R (R Z5464 u32 32) u96 96),Z758,Z758⟩,⟨Z1514,(R (R Z6656 u40 40) u116 116),Z1514,Z1514⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7324 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3799,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1002,Z5842,Z1002,Z1002⟩,⟨(R u43 Z1801 43),(R (R Z6850 u30 30) u40 40),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2688 49),Z7430,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z380,(R (R Z4475 u32 32) u96 96),Z380,Z380⟩,⟨Z1144,Z6182,Z1144,Z1144⟩,⟨Z1991,(R Z6976 u40 40),Z1991,Z1991⟩,⟨Z2964,(R Z7601 u30 30),Z2964,Z2964⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z5014 u32 32) u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1305,Z6372,Z1305,Z1305⟩,⟨(R u43 Z2222 43),(R (R Z7179 u16 16) u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3327,(R (R Z7803 u40 40) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z827 u78 78) u96 96),(R (R Z5612 u32 32) u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1584,(R Z6732 u16 16),Z1584,Z1584⟩,⟨(R u49 Z2500 49),(R (R Z7344 u16 16) u30 30),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z269,Z3866,Z269,Z269⟩,⟨Z1042,Z6014,Z1042,Z1042⟩,⟨Z1861,Z6886,Z1861,Z1861⟩,⟨(R u56 Z2750 56),Z7471,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z396,(R (R Z4561 u32 32) u96 96),Z396,Z396⟩,⟨(R u23 Z1161 23),(R Z6242 u16 16),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2035,(R Z7024 u40 40),Z2035,Z2035⟩,⟨(R u45 Z3121 45),(R (R Z7655 u30 30) u116 116),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (R Z5148 u32 32) u78 78) u96 96),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1350,Z6438,Z1350,Z1350⟩,⟨(R u45 Z2299 45),(R Z7209 u40 40),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3464,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u45 Z628 45),(R (R Z5268 u32 32) u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u92 Z1447 92),(R Z6510 u40 40),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u109 Z2324 109),(R (R Z7263 u30 30) u122 122),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z176,Z3688,Z176,Z176⟩,⟨Z922,(R (R Z5709 u32 32) u96 96),Z922,Z922⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6781,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z7384 u16 16) u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z307,(R (R Z4083 u32 32) u96 96),Z307,Z307⟩,⟨Z1107,Z6086,Z1107,Z1107⟩,⟨(R u109 Z1931 109),(R (R Z6923 u16 16) u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 (R u23 Z2796 23) 56),Z7514,(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩⟩,⟨⟨Z465,(R (R (R Z4758 u32 32) u78 78) u96 96),Z465,Z465⟩,⟨(R u56 Z1214 56),Z6296,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2099 u120 120),Z7075,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u128 Z3199 128),(R (R Z7700 u30 30) u116 116),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z724,(R (R Z5375 u32 32) u96 96),Z724,Z724⟩,⟨Z1495,(R Z6590 u30 30),Z1495,Z1495⟩,⟨(R u109 Z2356 109),(R (R Z7305 u16 16) u122 122),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z193,Z3758,Z193,Z193⟩,⟨(R Z984 u87 87),(R (R Z5766 u32 32) u96 96),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1774,Z6806,Z1774,Z1774⟩,⟨(R u49 Z2587 49),Z7411,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4214 u32 32) u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1132,Z6138,Z1132,Z1132⟩,⟨Z1979,(R Z6950 u30 30),Z1979,Z1979⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7564 u122 122),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z500,(R (R (R Z4911 u32 32) u78 78) u96 96),Z500,Z500⟩,⟨Z1279,Z6336,Z1279,Z1279⟩,⟨(R (R Z2202 u108 108) u122 122),(R (R Z7143 u30 30) u122 122),(R (R Z2202 u108 108) u122 122),(R (R Z2202 u108 108) u122 122)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R (R (R Z7782 u30 30) u40 40) u116 116),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3578,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z772,(R (R Z5468 u32 32) u96 96),Z772,Z772⟩,⟨Z1518,(R Z6674 u116 116),Z1518,Z1518⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7328 u16 16),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨Z247,Z3823,Z247,Z247⟩,⟨(R Z1014 u28 28),Z5972,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u107 Z1815 107),(R (R Z6854 u30 30) u122 122),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2713 113),(R Z7439 u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z384,Z4508,Z384,Z384⟩,⟨(R u23 Z1149 23),(R Z6198 u30 30),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1995,(R Z6987 u116 116),Z1995,Z1995⟩,⟨Z2971,(R Z7610 u122 122),Z2971,Z2971⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z5020 u32 32) u96 96),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1316,Z6386,Z1316,Z1316⟩,⟨(R u107 Z2232 107),(R (R Z7183 u16 16) u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3352,(R Z7815 u122 122),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3652,Z139,Z139⟩,⟨(R u49 (R u1 Z846 1) 49),Z5619,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1588,(R Z6742 u40 40),Z1588,Z1588⟩,⟨(R u113 Z2507 113),(R Z7349 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z273,Z3875,Z273,Z273⟩,⟨Z1067,(R Z6038 u16 16),Z1067,Z1067⟩,⟨Z1867,Z6893,Z1867,Z1867⟩,⟨Z2769,(R (R Z7477 u40 40) u122 122),Z2769,Z2769⟩⟩,⟨⟨Z400,(R (R Z4565 u32 32) u96 96),Z400,Z400⟩,⟨(R u23 Z1165 23),(R Z6250 u16 16),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2044,(R Z7037 u16 16),Z2044,Z2044⟩,⟨(R u109 Z3139 109),(R Z7661 u40 40),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (R Z5152 u32 32) u78 78) u96 96),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1381 u28 28),Z6452,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2307 45),Z7223,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u109 Z657 109),(R (R Z5272 u32 32) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u124 (R u92 Z1454 92) 124),(R Z6570 u30 30),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u109 Z2328 109),(R Z7288 u122 122),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z180,Z3712,Z180,Z180⟩,⟨Z928,(R (R Z5715 u32 32) u96 96),Z928,Z928⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6786,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z7389 u16 16) u116 116),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z318,(R Z4144 u78 78),Z318,Z318⟩,⟨(R Z1117 u30 30),(R Z6106 u16 16),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z1962,(R Z6928 u16 16),Z1962,Z1962⟩,⟨Z2830,(R Z7532 u30 30),Z2830,Z2830⟩⟩,⟨⟨Z472,(R (R Z4789 u32 32) u96 96),Z472,Z472⟩,⟨(R (R Z1248 u87 87) u96 96),Z6304,(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z7098 u30 30),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z3211,(R (R Z7721 u40 40) u122 122),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3531,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z748 u16 16),(R (R Z5381 u32 32) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1499,(R Z6606 u40 40),Z1499,Z1499⟩,⟨(R u109 Z2361 109),(R Z7312 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3762,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z989,(R (R Z5772 u32 32) u96 96),Z989,Z989⟩,⟨Z1778,(R Z6820 u30 30),Z1778,Z1778⟩,⟨(R u113 Z2614 113),(R Z7417 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z353,(R (R Z4330 u32 32) u96 96),Z353,Z353⟩,⟨Z1136,Z6158,Z1136,Z1136⟩,⟨Z1983,Z6963,Z1983,Z1983⟩,⟨Z2893,(R Z7573 u116 116),Z2893,Z2893⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4927 u32 32) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1287,(R Z6344 u122 122),Z1287,Z1287⟩,⟨(R u43 Z2210 43),(R Z7159 u40 40),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3318,(R (R Z7787 u30 30) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3594,Z88,Z88⟩,⟨Z776,Z5587,Z776,Z776⟩,⟨Z1563,Z6690,Z1563,Z1563⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7334 u16 16) u30 30),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z257,Z3829,Z257,Z257⟩,⟨(R u92 Z1020 92),Z5984,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u107 Z1828 107),(R Z6863 u40 40),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2720 113),(R Z7457 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z388,(R (R Z4516 u32 32) u96 96),Z388,Z388⟩,⟨(R u23 Z1153 23),Z6218,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R Z2020 u40 40),(R (R Z7003 u30 30) u40 40),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u43 Z3018 43),(R Z7628 u122 122),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z548 107),(R (R (R Z5078 u32 32) u78 78) u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1334 92),Z6406,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u107 Z2239 107),Z7189,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3373,(R Z7837 u40 40),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z151,Z3658,Z151,Z151⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5653 u32 32) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u23 Z1592 23),(R Z6758 u40 40),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2511 113),(R (R (R Z7364 u16 16) u30 30) u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z285,Z3879,Z285,Z285⟩,⟨(R Z1089 u87 87),Z6046,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z1885 u108 108),Z6902,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2779,(R Z7492 u30 30),Z2779,Z2779⟩⟩,⟨⟨Z404,(R (R Z4569 u32 32) u96 96),Z404,Z404⟩,⟨(R u23 Z1170 23),(R Z6264 u16 16),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2076,(R Z7055 u16 16),Z2076,Z2076⟩,⟨(R u109 Z3147 109),(R Z7668 u116 116),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z596,(R Z5166 u78 78),Z596,Z596⟩,⟨(R Z1385 u28 28),Z6464,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2311 45),Z7234,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u109 Z664 109),(R (R Z5317 u32 32) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1466,(R (R Z6578 u30 30) u40 40),Z1466,Z1466⟩,⟨(R u45 Z2332 45),(R Z7296 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z185,Z3719,Z185,Z185⟩,⟨Z932,(R (R Z5754 u32 32) u96 96),Z932,Z932⟩,⟨Z1754,Z6794,Z1754,Z1754⟩,⟨(R u49 Z2532 49),Z7398,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z330,(R (R (R Z4152 u32 32) u78 78) u96 96),Z330,Z330⟩,⟨Z1124,Z6114,Z1124,Z1124⟩,⟨(R Z1967 u40 40),Z6934,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z7536 u30 30),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z478,(R (R Z4849 u32 32) u96 96),Z478,Z478⟩,⟨(R (R Z1253 u96 96) u120 120),(R Z6316 u30 30),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7113 u116 116),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3236 u64 64),(R (R Z7771 u30 30) u116 116),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3553,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z752,(R (R Z5433 u32 32) u96 96),Z752,Z752⟩,⟨Z1507,(R Z6622 u122 122),Z1507,Z1507⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7317 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3767,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z995,(R (R Z5778 u32 32) u96 96),Z995,Z995⟩,⟨Z1782,(R Z6830 u30 30),Z1782,Z1782⟩,⟨(R u56 Z2635 56),(R Z7425 u30 30),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨Z365,(R (R Z4431 u32 32) u96 96),Z365,Z365⟩,⟨Z1140,(R Z6172 u16 16),Z1140,Z1140⟩,⟨Z1987,Z6971,Z1987,Z1987⟩,⟨(R (R Z2942 u122 122) u123 123),(R Z7597 u30 30),(R (R Z2942 u122 122) u123 123),(R (R Z2942 u122 122) u123 123)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4992 u32 32) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1299,Z6358,Z1299,Z1299⟩,⟨(R u43 Z2216 43),(R Z7174 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3323,(R (R Z7792 u30 30) u122 122),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z821,(R (R Z5608 u32 32) u96 96),Z821,Z821⟩,⟨(R Z1570 u78 78),(R Z6722 u30 30),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R Z2483 u108 108),(R (R Z7338 u16 16) u116 116),(R Z2483 u108 108),(R Z2483 u108 108)⟩⟩,⟨⟨Z263,Z3847,Z263,Z263⟩,⟨Z1027,Z6000,Z1027,Z1027⟩,⟨Z1853,(R (R Z6872 u40 40) u122 122),Z1853,Z1853⟩,⟨(R u56 Z2736 56),(R Z7462 u40 40),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z392,(R (R Z4557 u32 32) u96 96),Z392,Z392⟩,⟨(R u23 Z1157 23),(R Z6236 u16 16),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2028,(R (R Z7007 u30 30) u122 122),Z2028,Z2028⟩,⟨(R u45 Z3111 45),(R Z7641 u122 122),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5092 u32 32) u78 78) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1341,Z6422,Z1341,Z1341⟩,⟨(R u43 Z2246 43),(R Z7196 u40 40),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3392⟩⟩,⟨⟨⟨Z160,Z3672,Z160,Z160⟩,⟨Z894,(R (R Z5664 u32 32) u96 96),Z894,Z894⟩,⟨Z1617,(R Z6767 u16 16),Z1617,Z1617⟩,⟨(R u113 Z2515 113),(R (R (R Z7368 u16 16) u30 30) u122 122),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3883,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1094 u87 87),Z6054,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1890,Z6910,Z1890,Z1890⟩,⟨(R Z2783 u120 120),Z7504,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4582 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u23 Z1174 23),(R (R Z6274 u16 16) u116 116),(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z2082,(R Z7061 u16 16),Z2082,Z2082⟩,⟨Z3158,(R Z7675 u40 40),Z3158,Z3158⟩⟩,⟨⟨(R u92 Z603 92),Z5207,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u92 Z1391 92),(R Z6476 u116 116),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2315 109),(R Z7242 u40 40),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3460,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u45 Z622 45),Z5257,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u92 Z1441 92),(R Z6498 u30 30),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 Z2321 109),(R (R Z7260 u30 30) u116 116),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z172,Z3683,Z172,Z172⟩,⟨Z908,(R (R Z5671 u32 32) u96 96),Z908,Z908⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z6775 u16 16),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u113 Z2521 113),(R (R Z7375 u16 16) u122 122),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4012 u32 32) u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1101,Z6070,Z1101,Z1101⟩,⟨(R u109 Z1924 109),(R Z6919 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2789 56),Z7509,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z455,Z4676,Z455,Z455⟩,⟨(R u23 Z1207 23),(R (R Z6286 u16 16) u122 122),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2093,Z7069,Z2093,Z2093⟩,⟨(R u128 Z3186 128),(R Z7685 u122 122),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3512,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z5363 u32 32) u96 96),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1492,(R Z6585 u30 30),Z1492,Z1492⟩,⟨(R u45 Z2337 45),(R (R Z7302 u16 16) u116 116),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z190,Z3739,Z190,Z190⟩,⟨(R u23 Z954 23),(R (R Z5761 u32 32) u96 96),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1770,(R Z6801 u116 116),Z1770,Z1770⟩,⟨Z2575,(R Z7405 u40 40),Z2575,Z2575⟩⟩,⟨⟨Z344,(R Z4172 u78 78),Z344,Z344⟩,⟨Z1129,Z6126,Z1129,Z1129⟩,⟨Z1973,Z6943,Z1973,Z1973⟩,⟨(R u56 Z2847 56),(R Z7554 u40 40),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z488,(R (R Z4863 u32 32) u96 96),Z488,Z488⟩,⟨Z1275,(R Z6330 u116 116),Z1275,Z1275⟩,⟨Z2178,(R (R Z7140 u30 30) u116 116),Z2178,Z2178⟩,⟨(R Z3263 u123 123),(R (R Z7777 u30 30) u116 116),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z762,(R (R Z5465 u32 32) u96 96),Z762,Z762⟩,⟨Z1515,(R Z6658 u40 40),Z1515,Z1515⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7325 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3800,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1005,(R Z5890 u16 16),Z1005,Z1005⟩,⟨(R u43 Z1802 43),(R (R Z6851 u30 30) u116 116),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2693 49),(R Z7432 u122 122),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z381,(R (R Z4476 u32 32) u96 96),Z381,Z381⟩,⟨Z1145,Z6186,Z1145,Z1145⟩,⟨Z1992,(R Z6977 u116 116),Z1992,Z1992⟩,⟨Z2965,(R Z7602 u30 30),Z2965,Z2965⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z5015 u32 32) u96 96),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1306,Z6374,Z1306,Z1306⟩,⟨(R u43 Z2223 43),(R Z7180 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3328,(R Z7804 u40 40),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z828 u96 96),(R (R Z5615 u32 32) u96 96),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1585,Z6733,Z1585,Z1585⟩,⟨(R u49 Z2502 49),(R Z7345 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z270,Z3868,Z270,Z270⟩,⟨(R u23 Z1044 23),Z6032,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R Z1862 u40 40),Z6887,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2754,(R (R Z7474 u40 40) u116 116),Z2754,Z2754⟩⟩,⟨⟨Z397,(R (R Z4562 u32 32) u96 96),Z397,Z397⟩,⟨(R u23 Z1162 23),(R Z6244 u16 16),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2038,(R (R Z7029 u116 116) u122 122),Z2038,Z2038⟩,⟨(R u45 Z3125 45),(R Z7656 u30 30),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R Z5149 u32 32) u78 78) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1358 u122 122),Z6440,(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u45 Z2300 45),Z7211,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u45 Z634 45),(R (R Z5269 u32 32) u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u124 (R u92 Z1448 92) 124),Z6518,(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨(R u109 Z2325 109),Z7268,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z177,Z3707,Z177,Z177⟩,⟨Z923,(R (R Z5710 u32 32) u96 96),Z923,Z923⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6782,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2525 49),(R (R Z7385 u16 16) u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z4084 u32 32) u96 96),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1108,Z6092,Z1108,Z1108⟩,⟨Z1939,(R Z6925 u16 16),Z1939,Z1939⟩,⟨(R u56 (R u23 Z2797 23) 56),(R Z7517 u116 116),(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨Z466,(R Z4763 u78 78),Z466,Z466⟩,⟨(R u56 Z1217 56),Z6298,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R Z2100 u120 120),Z7079,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u128 Z3200 128),(R Z7702 u30 30),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3521,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z738,(R (R Z5376 u32 32) u96 96),Z738,Z738⟩,⟨Z1496,(R Z6592 u30 30),Z1496,Z1496⟩,⟨(R u109 Z2357 109),(R Z7307 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z194,Z3759,Z194,Z194⟩,⟨(R Z985 u87 87),(R (R Z5767 u32 32) u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1775,(R Z6809 u30 30),Z1775,Z1775⟩,⟨(R u49 Z2588 49),Z7412,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4216 u32 32) u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1133,Z6140,Z1133,Z1133⟩,⟨Z1980,Z6959,Z1980,Z1980⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),Z7567,(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩⟩,⟨⟨Z501,(R Z4912 u78 78),Z501,Z501⟩,⟨Z1281,Z6338,Z1281,Z1281⟩,⟨(R Z2203 u108 108),(R Z7146 u40 40),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R (R Z7783 u30 30) u40 40),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3579,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z773,(R (R Z5471 u32 32) u96 96),Z773,Z773⟩,⟨Z1550,(R Z6676 u116 116),Z1550,Z1550⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7329 u16 16),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z249,Z3826,Z249,Z249⟩,⟨Z1016,Z5974,Z1016,Z1016⟩,⟨(R u107 Z1818 107),(R Z6857 u40 40),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2714 113),Z7440,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z385,(R (R Z4513 u32 32) u96 96),Z385,Z385⟩,⟨(R u23 Z1150 23),(R Z6200 u30 30),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1996,Z6988,Z1996,Z1996⟩,⟨(R Z2972 u60 60),Z7614,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5063 u32 32) u78 78) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1317,(R Z6394 u122 122),Z1317,Z1317⟩,⟨(R u107 Z2234 107),(R Z7184 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3357,(R (R Z7833 u40 40) u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3653,Z141,Z141⟩,⟨(R u49 (R u1 Z849 1) 49),Z5626,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u23 Z1589 23),Z6745,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2508 113),(R (R Z7351 u16 16) u122 122),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z276,Z3876,Z276,Z276⟩,⟨Z1076,(R Z6040 u16 16),Z1076,Z1076⟩,⟨Z1870,(R Z6895 u40 40),Z1870,Z1870⟩,⟨Z2770,(R Z7480 u116 116),Z2770,Z2770⟩⟩,⟨⟨Z401,(R (R Z4566 u32 32) u96 96),Z401,Z401⟩,⟨(R u23 Z1166 23),(R Z6252 u16 16),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2046,(R Z7044 u30 30),Z2046,Z2046⟩,⟨(R u109 Z3141 109),Z7663,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (R Z5155 u32 32) u78 78) u96 96),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1382 u28 28),(R Z6458 u30 30),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2308 45),Z7227,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u109 Z659 109),(R (R Z5275 u32 32) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R Z6572 u30 30),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨Z2329,(R Z7293 u16 16),Z2329,Z2329⟩⟩,⟨⟨Z182,Z3713,Z182,Z182⟩,⟨Z929,(R (R Z5716 u32 32) u96 96),Z929,Z929⟩,⟨Z1731,(R Z6787 u40 40),Z1731,Z1731⟩,⟨(R u49 Z2529 49),(R (R (R Z7390 u16 16) u116 116) u122 122),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u23 Z319 23),(R (R (R Z4149 u32 32) u78 78) u96 96),(R u23 Z319 23),(R u23 Z319 23)⟩,⟨(R Z1121 u30 30),(R Z6108 u16 16),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R Z1964 u40 40),(R (R Z6930 u16 16) u122 122),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R Z2834 u120 120),(R (R Z7533 u30 30) u40 40),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z475,(R (R Z4803 u32 32) u96 96),Z475,Z475⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),Z6306,(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7109 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z3232 u64 64),(R Z7728 u122 122),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z749 u16 16),Z5384,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1500,(R Z6612 u116 116),Z1500,Z1500⟩,⟨(R u109 Z2363 109),(R (R Z7314 u16 16) u40 40),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3763,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z990,(R (R Z5773 u32 32) u96 96),Z990,Z990⟩,⟨Z1779,Z6821,Z1779,Z1779⟩,⟨(R u113 Z2617 113),Z7419,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z354,Z4366,Z354,Z354⟩,⟨Z1137,Z6160,Z1137,Z1137⟩,⟨Z1984,(R Z6965 u40 40),Z1984,Z1984⟩,⟨(R u49 Z2898 49),Z7574,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4942 u32 32) u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1292,Z6350,Z1292,Z1292⟩,⟨(R u43 Z2212 43),(R Z7160 u40 40),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3319,(R (R Z7788 u30 30) u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3595,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z808,(R (R Z5588 u32 32) u96 96),Z808,Z808⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z6694 u122 122),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u128 Z2475 128),(R Z7335 u16 16),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z258,Z3830,Z258,Z258⟩,⟨Z1021,Z5986,Z1021,Z1021⟩,⟨(R u107 Z1830 107),(R (R Z6869 u40 40) u116 116),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2725 113),(R Z7458 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z389,Z4524,Z389,Z389⟩,⟨(R u23 Z1154 23),Z6222,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R Z2021 u40 40),(R (R Z7004 u30 30) u116 116),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u43 Z3019 43),(R Z7630 u122 122),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u107 Z551 107),(R Z5079 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1335 92),(R Z6414 u30 30),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R (R (R u107 Z2241 107) u108 108) u123 123),Z7190,(R (R (R u107 Z2241 107) u108 108) u123 123),(R (R (R u107 Z2241 107) u108 108) u123 123)⟩,Z3375⟩⟩,⟨⟨⟨Z152,Z3660,Z152,Z152⟩,⟨(R u113 (R u65 Z875 65) 113),Z5658,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1610,(R Z6764 u16 16),Z1610,Z1610⟩,⟨(R u113 Z2512 113),(R (R (R Z7365 u16 16) u30 30) u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z286,Z3880,Z286,Z286⟩,⟨(R Z1090 u87 87),Z6048,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R (R Z1887 u108 108) u116 116),Z6904,(R (R Z1887 u108 108) u116 116),(R (R Z1887 u108 108) u116 116)⟩,⟨Z2780,Z7497,Z2780,Z2780⟩⟩,⟨⟨Z405,(R (R Z4570 u32 32) u96 96),Z405,Z405⟩,⟨(R u23 Z1171 23),(R Z6266 u16 16),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z2077,(R Z7056 u16 16),Z2077,Z2077⟩,⟨(R u109 Z3150 109),Z7669,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u92 Z597 92),(R Z5171 u78 78),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 Z1387 92),Z6466,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2312 45),Z7235,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3498,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z665 u78 78),(R (R Z5342 u32 32) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1477,(R (R Z6580 u30 30) u40 40),Z1477,Z1477⟩,⟨(R u45 Z2333 45),(R (R Z7298 u16 16) u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z186,Z3722,Z186,Z186⟩,⟨Z933,(R (R Z5755 u32 32) u96 96),Z933,Z933⟩,⟨Z1755,Z6795,Z1755,Z1755⟩,⟨(R u113 Z2554 113),Z7399,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z331,(R Z4156 u78 78),Z331,Z331⟩,⟨Z1125,Z6118,Z1125,Z1125⟩,⟨Z1968,(R Z6937 u30 30),Z1968,Z1968⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R Z7537 u30 30) u122 122),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z481,(R (R Z4859 u32 32) u96 96),Z481,Z481⟩,⟨Z1254,Z6318,Z1254,Z1254⟩,⟨Z2155,(R Z7119 u30 30),Z2155,Z2155⟩,⟨Z3237,(R Z7772 u30 30),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3557,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z753,Z5435,Z753,Z753⟩,⟨Z1509,(R Z6630 u40 40),Z1509,Z1509⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7320 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3773,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z996,(R (R Z5781 u32 32) u96 96),Z996,Z996⟩,⟨Z1784,(R Z6833 u40 40),Z1784,Z1784⟩,⟨(R u56 Z2640 56),Z7427,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4432 u32 32) u96 96),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1141,Z6174,Z1141,Z1141⟩,⟨Z1988,(R Z6973 u30 30),Z1988,Z1988⟩,⟨Z2952,(R Z7598 u30 30),Z2952,Z2952⟩⟩,⟨⟨Z512,(R (R Z5002 u32 32) u96 96),Z512,Z512⟩,⟨Z1301,(R Z6366 u30 30),Z1301,Z1301⟩,⟨(R u43 Z2217 43),(R Z7175 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3324,(R (R Z7794 u30 30) u122 122),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R Z5609 u32 32) u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R (R Z1571 u78 78) u96 96),Z6723,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u49 Z2491 49),(R Z7339 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z264,Z3848,Z264,Z264⟩,⟨(R u92 Z1029 92),(R Z6006 u40 40),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R Z1858 u40 40),(R Z6875 u116 116),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u56 Z2745 56),(R Z7463 u116 116),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z393,(R (R Z4558 u32 32) u96 96),Z393,Z393⟩,⟨(R u23 Z1158 23),(R Z6237 u16 16),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2029,(R Z7010 u40 40),Z2029,Z2029⟩,⟨(R u45 Z3113 45),(R Z7652 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u107 Z558 107),(R (R (R Z5117 u32 32) u78 78) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 Z1344 92),(R Z6426 u40 40),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u43 Z2247 43),Z7198,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3393⟩⟩,⟨⟨⟨Z161,Z3675,Z161,Z161⟩,⟨Z904,(R (R Z5665 u32 32) u96 96),Z904,Z904⟩,⟨(R (R Z1619 u87 87) u96 96),(R (R Z6770 u16 16) u30 30),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u113 Z2516 113),(R (R Z7371 u16 16) u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3884,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1095,Z6056,Z1095,Z1095⟩,⟨(R u45 Z1892 45),(R Z6912 u116 116),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2784 u120 120),Z7505,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4584 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1201,(R Z6278 u16 16),Z1201,Z1201⟩,⟨Z2084,(R (R Z7062 u16 16) u40 40),Z2084,Z2084⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7676 u40 40) u122 122),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u92 Z605 92),(R (R Z5212 u32 32) u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1394 92),Z6478,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2316 109),Z7244,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3462,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u45 Z625 45),(R (R Z5258 u32 32) u96 96),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u92 Z1442 92),(R Z6500 u30 30),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 Z2322 109),(R Z7261 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z173,Z3684,Z173,Z173⟩,⟨Z920,Z5701,Z920,Z920⟩,⟨(R Z1624 u87 87),(R Z6776 u16 16),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨Z2522,(R (R Z7377 u16 16) u40 40),Z2522,Z2522⟩⟩,⟨⟨Z300,(R (R Z4081 u32 32) u96 96),Z300,Z300⟩,⟨Z1102,Z6072,Z1102,Z1102⟩,⟨(R u109 Z1925 109),(R Z6920 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 (R u23 Z2794 23) 56),(R Z7510 u122 122),(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨Z459,Z4704,Z459,Z459⟩,⟨(R u56 (R u23 Z1208 23) 56),(R (R Z6288 u16 16) u122 122),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨(R Z2096 u120 120),(R Z7073 u30 30),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u128 Z3188 128),(R Z7697 u30 30),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨Z35,Z3514,Z35,Z35⟩,⟨(R Z696 u30 30),(R (R Z5373 u32 32) u96 96),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1493,(R Z6586 u30 30),Z1493,Z1493⟩,⟨(R u45 Z2338 45),(R Z7303 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z191,Z3741,Z191,Z191⟩,⟨Z960,(R (R Z5762 u32 32) u96 96),Z960,Z960⟩,⟨Z1771,Z6802,Z1771,Z1771⟩,⟨(R u49 Z2576 49),(R Z7406 u116 116),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4184 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1130,(R Z6134 u30 30),Z1130,Z1130⟩,⟨Z1975,Z6946,Z1975,Z1975⟩,⟨(R u56 Z2853 56),(R Z7558 u116 116),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z489,(R (R Z4866 u32 32) u96 96),Z489,Z489⟩,⟨Z1276,(R Z6332 u116 116),Z1276,Z1276⟩,⟨Z2180,(R Z7141 u30 30),Z2180,Z2180⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z7778 u30 30),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3574,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z764,(R (R Z5466 u32 32) u96 96),Z764,Z764⟩,⟨Z1516,(R Z6662 u40 40),Z1516,Z1516⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7326 u16 16) u40 40),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3810,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1008,Z5958,Z1008,Z1008⟩,⟨(R u43 Z1804 43),(R Z6852 u30 30),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2708 113),(R Z7435 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z382,Z4480,Z382,Z382⟩,⟨Z1146,Z6188,Z1146,Z1146⟩,⟨Z1993,Z6978,Z1993,Z1993⟩,⟨(R Z2968 u60 60),(R (R Z7603 u30 30) u122 122),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z5016 u32 32) u96 96),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1307,(R Z6378 u40 40),Z1307,Z1307⟩,⟨(R u43 Z2224 43),(R Z7181 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3337,(R Z7805 u40 40),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z829 u78 78) u96 96),(R (R Z5616 u32 32) u96 96),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u23 Z1586 23),(R Z6739 u30 30),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u49 Z2505 49),(R (R Z7347 u16 16) u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z271,Z3873,Z271,Z271⟩,⟨(R u23 Z1056 23),Z6034,(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨(R Z1863 u40 40),Z6889,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2759,(R Z7475 u40 40),Z2759,Z2759⟩⟩,⟨⟨Z398,(R (R Z4563 u32 32) u96 96),Z398,Z398⟩,⟨(R u23 Z1163 23),(R Z6246 u16 16),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2041,Z7031,Z2041,Z2041⟩,⟨(R u109 Z3134 109),(R Z7657 u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (R Z5150 u32 32) u78 78) u96 96),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1360,(R Z6442 u122 122),Z1360,Z1360⟩,⟨(R u45 Z2301 45),Z7215,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u45 Z637 45),(R (R Z5270 u32 32) u96 96),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u124 (R u92 Z1449 92) 124),Z6522,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u109 Z2326 109),(R Z7280 u40 40),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z178,Z3708,Z178,Z178⟩,⟨Z926,(R (R Z5711 u32 32) u96 96),Z926,Z926⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6784 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2526 49),(R (R (R Z7386 u16 16) u40 40) u122 122),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z309,Z4120,Z309,Z309⟩,⟨Z1111,(R Z6094 u122 122),Z1111,Z1111⟩,⟨Z1943,(R (R Z6926 u16 16) u40 40),Z1943,Z1943⟩,⟨(R u23 Z2807 23),Z7518,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z470,(R Z4767 u78 78),Z470,Z470⟩,⟨(R u56 Z1220 56),Z6300,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R Z2101 u120 120),Z7083,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z3204,(R (R Z7703 u30 30) u122 122),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3522,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z746 u16 16),(R (R Z5377 u32 32) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1497,(R (R Z6594 u30 30) u122 122),Z1497,Z1497⟩,⟨(R u109 Z2358 109),(R Z7308 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3760,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z986,(R (R Z5768 u32 32) u96 96),Z986,Z986⟩,⟨Z1776,(R Z6812 u40 40),Z1776,Z1776⟩,⟨(R u49 Z2591 49),(R Z7414 u30 30),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4274 u32 32) u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1134,Z6142,Z1134,Z1134⟩,⟨Z1981,Z6960,Z1981,Z1981⟩,⟨(R (R u56 (R Z2865 u40 40) 56) u64 64),(R Z7569 u30 30),(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩⟩,⟨⟨Z505,(R Z4914 u78 78),Z505,Z505⟩,⟨Z1283,Z6340,Z1283,Z1283⟩,⟨(R (R Z2204 u108 108) u122 122),Z7155,(R (R Z2204 u108 108) u122 122),(R (R Z2204 u108 108) u122 122)⟩,⟨(R u128 (R (R Z3314 u96 96) u120 120) 128),(R (R Z7784 u30 30) u40 40),(R u128 (R (R Z3314 u96 96) u120 120) 128),(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z774,(R (R Z5472 u32 32) u96 96),Z774,Z774⟩,⟨Z1552,(R Z6678 u116 116),Z1552,Z1552⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7330 u16 16) u122 122),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z255,Z3827,Z255,Z255⟩,⟨(R u92 Z1017 92),Z5978,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u107 Z1819 107),(R Z6858 u116 116),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2718 113),(R (R Z7455 u30 30) u40 40),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z386,(R (R Z4514 u32 32) u96 96),Z386,Z386⟩,⟨(R u23 Z1151 23),Z6202,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R Z2017 u40 40),(R Z7001 u30 30),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u43 Z3011 43),(R Z7619 u40 40),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u107 Z545 107),(R Z5066 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1327,Z6402,Z1327,Z1327⟩,⟨(R u107 Z2235 107),(R Z7185 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3359,(R (R Z7834 u40 40) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z146,Z3654,Z146,Z146⟩,⟨(R u49 (R u1 Z850 1) 49),Z5641,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u23 Z1590 23),(R Z6755 u30 30),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u113 Z2509 113),(R (R Z7362 u16 16) u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z277,Z3877,Z277,Z277⟩,⟨Z1077,Z6042,Z1077,Z1077⟩,⟨Z1876,Z6898,Z1876,Z1876⟩,⟨Z2777,(R Z7484 u122 122),Z2777,Z2777⟩⟩,⟨⟨Z402,(R (R Z4567 u32 32) u96 96),Z402,Z402⟩,⟨(R u23 Z1167 23),(R (R Z6258 u16 16) u30 30),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2047,(R Z7053 u16 16),Z2047,Z2047⟩,⟨(R u109 Z3143 109),Z7664,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z593,(R (R (R Z5156 u32 32) u78 78) u96 96),Z593,Z593⟩,⟨(R Z1383 u28 28),(R Z6460 u30 30),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2309 45),(R Z7229 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3493,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u109 Z660 109),(R (R Z5276 u32 32) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u124 (R u92 Z1459 92) 124),(R Z6574 u30 30),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u45 Z2330 45),(R Z7294 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z183,Z3715,Z183,Z183⟩,⟨Z930,Z5746,Z930,Z930⟩,⟨Z1742,(R Z6788 u116 116),Z1742,Z1742⟩,⟨(R u49 Z2530 49),(R Z7392 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u23 Z320 23),(R (R (R Z4150 u32 32) u78 78) u96 96),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1122,Z6110,Z1122,Z1122⟩,⟨(R Z1965 u40 40),Z6932,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R (R Z2835 u87 87) u120 120),(R (R Z7534 u30 30) u116 116),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z476,(R (R Z4828 u32 32) u96 96),Z476,Z476⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),Z6308,(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7110,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3234 u64 64),(R Z7769 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3540,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z750,Z5391,Z750,Z750⟩,⟨Z1503,Z6618,Z1503,Z1503⟩,⟨(R Z2381 u78 78),(R (R Z7315 u16 16) u116 116),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u65 Z221 65),Z3764,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z992,(R (R Z5774 u32 32) u96 96),Z992,Z992⟩,⟨Z1780,(R Z6823 u40 40),Z1780,Z1780⟩,⟨(R (R Z2626 u116 116) u123 123),(R Z7421 u122 122),(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩⟩,⟨⟨Z356,(R (R Z4429 u32 32) u96 96),Z356,Z356⟩,⟨Z1138,(R Z6162 u122 122),Z1138,Z1138⟩,⟨Z1985,Z6967,Z1985,Z1985⟩,⟨(R u49 Z2902 49),(R Z7576 u122 122),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z509,(R (R Z4956 u32 32) u96 96),Z509,Z509⟩,⟨Z1293,Z6352,Z1293,Z1293⟩,⟨(R u43 Z2213 43),(R Z7164 u116 116),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3321,(R (R (R Z7789 u30 30) u116 116) u122 122),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z810,(R (R Z5598 u32 32) u96 96),Z810,Z810⟩,⟨(R (R Z1568 u78 78) u96 96),(R Z6715 u16 16),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u128 Z2477 128),(R Z7336 u16 16),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z261,Z3831,Z261,Z261⟩,⟨(R u92 Z1023 92),(R Z5994 u30 30),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1833,(R Z6870 u40 40),Z1833,Z1833⟩,⟨(R u113 Z2726 113),(R (R Z7459 u30 30) u122 122),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z390,(R (R Z4554 u32 32) u96 96),Z390,Z390⟩,⟨(R u23 Z1155 23),(R Z6226 u122 122),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2022,(R Z7005 u30 30),Z2022,Z2022⟩,⟨Z3105,(R Z7634 u30 30),Z3105,Z3105⟩⟩,⟨⟨(R u107 Z554 107),(R Z5082 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u92 Z1336 92),(R Z6416 u30 30),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2243 43),(R Z7193 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3378⟩⟩,⟨⟨⟨Z158,Z3668,Z158,Z158⟩,⟨(R u113 (R u65 Z876 65) 113),Z5662,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1611,(R Z6765 u16 16),Z1611,Z1611⟩,⟨(R u113 Z2513 113),(R (R Z7366 u16 16) u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z289,Z3881,Z289,Z289⟩,⟨(R Z1091 u87 87),Z6050,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R (R Z1888 u108 108) u116 116),Z6905,(R (R Z1888 u108 108) u116 116),(R (R Z1888 u108 108) u116 116)⟩,⟨(R Z2781 u120 120),(R Z7499 u122 122),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z406,(R (R Z4571 u32 32) u96 96),Z406,Z406⟩,⟨(R u23 Z1172 23),(R (R Z6270 u16 16) u40 40),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2079,(R (R Z7059 u16 16) u30 30),Z2079,Z2079⟩,⟨(R u109 Z3151 109),(R (R Z7673 u40 40) u116 116),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u92 Z599 92),(R Z5181 u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1388 92),(R Z6470 u40 40),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2313 109),(R Z7236 u122 122),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3500,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z692 u16 16) u30 30),Z5344,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1489 u30 30),(R (R Z6581 u30 30) u116 116),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2334 45),(R Z7299 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z187,Z3724,Z187,Z187⟩,⟨Z934,(R (R Z5756 u32 32) u96 96),Z934,Z934⟩,⟨Z1756,(R Z6797 u30 30),Z1756,Z1756⟩,⟨(R u113 Z2555 113),Z7400,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z333,(R Z4160 u78 78),Z333,Z333⟩,⟨Z1126,Z6120,Z1126,Z1126⟩,⟨(R Z1969 u40 40),Z6939,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R Z2839 u87 87),(R Z7541 u116 116),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z483,(R (R Z4860 u32 32) u96 96),Z483,Z483⟩,⟨Z1255,Z6320,Z1255,Z1255⟩,⟨Z2175,(R Z7137 u30 30),Z2175,Z2175⟩,⟨(R u128 Z3239 128),(R Z7773 u30 30),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3559,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z755,(R (R Z5444 u32 32) u96 96),Z755,Z755⟩,⟨Z1510,Z6638,Z1510,Z1510⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7321 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3774,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z999,(R (R Z5782 u32 32) u96 96),Z999,Z999⟩,⟨(R u43 Z1789 43),(R Z6834 u116 116),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u56 Z2647 56),(R Z7428 u40 40),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z4473 u32 32) u96 96),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1142,Z6176,Z1142,Z1142⟩,⟨Z1989,Z6974,Z1989,Z1989⟩,⟨Z2953,(R (R Z7599 u30 30) u40 40),Z2953,Z2953⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z5012 u32 32) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1302,(R Z6368 u30 30),Z1302,Z1302⟩,⟨(R u43 Z2218 43),(R Z7176 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3325,(R Z7797 u40 40),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z825 u78 78),(R (R Z5610 u32 32) u96 96),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1572,Z6724,Z1572,Z1572⟩,⟨(R u49 Z2492 49),(R Z7340 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z267,Z3854,Z267,Z267⟩,⟨(R u92 Z1032 92),(R Z6010 u116 116),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R Z1859 u40 40),(R Z6881 u122 122),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u56 Z2748 56),(R Z7468 u40 40),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z394,(R (R Z4559 u32 32) u96 96),Z394,Z394⟩,⟨(R u23 Z1159 23),(R Z6238 u16 16),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2032,Z7012,Z2032,Z2032⟩,⟨(R u45 Z3115 45),(R Z7653 u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z559,(R (R (R Z5128 u32 32) u78 78) u96 96),Z559,Z559⟩,⟨(R u92 Z1345 92),(R Z6430 u116 116),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u43 Z2249 43),Z7203,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3394⟩⟩,⟨⟨⟨Z162,Z3677,Z162,Z162⟩,⟨Z905,(R (R Z5666 u32 32) u96 96),Z905,Z905⟩,⟨(R (R Z1620 u87 87) u96 96),(R Z6771 u16 16),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u113 Z2517 113),(R (R Z7372 u16 16) u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z296,Z3885,Z296,Z296⟩,⟨Z1096,Z6058,Z1096,Z1096⟩,⟨(R u45 Z1904 45),Z6913,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2785,(R Z7506 u40 40),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4586 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u23 Z1202 23),(R Z6280 u16 16),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2086,(R Z7064 u16 16),Z2086,Z2086⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7680 u116 116) u122 122),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u92 Z608 92),(R (R Z5237 u32 32) u96 96),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1397,Z6482,Z1397,Z1397⟩,⟨(R u109 Z2317 109),(R Z7257 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3455⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43129 ok43129)
