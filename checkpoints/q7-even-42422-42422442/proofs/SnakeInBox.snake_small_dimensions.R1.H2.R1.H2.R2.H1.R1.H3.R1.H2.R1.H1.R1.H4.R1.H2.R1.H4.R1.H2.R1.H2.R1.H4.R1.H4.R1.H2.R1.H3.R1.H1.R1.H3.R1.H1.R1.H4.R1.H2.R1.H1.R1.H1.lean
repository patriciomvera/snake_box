import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s36412 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14020088513050675347548) (lf 104465550524466) (lf 57349)) (node (lf 972865490711117960) (lf 1134996726899245086) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 106115557138605) (lf 927847081589604380) (lf 106115557138605) (lf 106115557138605)) (node (lf 2072797) (lf 950357388916310052) (lf 2072797) (lf 2072797))) (node (node (lf 40134926016521) (lf 3473695) (lf 40134926016521) (lf 40134926016521)) (node (lf 125906229502117) (lf 1080973874818842696) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 9298086841542593069086) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1071986467847127148) (lf 1892455) (lf 1892455))) (node (node (lf 9961376916589078724614) (lf 3424599) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130303739125925) (lf 98965710602256) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125265038) (lf 138550545711156) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906726061) (lf 10738630676) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013707411) (lf 810737552788455440) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766697) (lf 9297969744653746339864) (lf 106114751766697) (lf 106114751766697)) (node (lf 1777863) (lf 9372081002112122585152) (lf 1777863) (lf 1777863)) (node (lf 1990771) (lf 13959954512) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1335435) (lf 115457101795695841518534718) (lf 15570796648) (lf 1335435)) (node (lf 10551960965571011592206) (lf 131952939393136) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325151) (lf 1080987063388209180) (lf 17114325151) (lf 17114325151)) (node (lf 8302034753247350751392) (lf 950373881725190182) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 92919001325701) (lf 3260715) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727112241189) (lf 1135039060579942512) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035269) (lf 113260972589096) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129454243913) (lf 103364831543304) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 113810124955783) (lf 3228003) (lf 113810124955783) (lf 113810124955783)) (node (lf 8707709974640019669132) (lf 7379562399781945344016) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448465) (lf 9298239976024551850036) (lf 14027448465) (lf 14027448465)) (node (lf 69826572574799) (lf 1098959680723943444) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 83418980840614172431630340) (lf 10939990040) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1089970077883973778) (lf 9298059816646293913624) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 5973385241) (lf 950357387037261832) (lf 5973385241) (lf 5973385241)) (node (lf 16443662549) (lf 801730897383931940) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 106113677910161) (lf 13422362659) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115624304800) (lf 1080958479173025822) (lf 106115624304800) (lf 106115624304800)) (node (lf 1876131) (lf 1098994319501459506) (lf 1876131) (lf 1876131))) (node (node (lf 2885804043) (lf 3375425) (lf 2885804043) (lf 2885804043)) (node (lf 57728185999369) (lf 810727101253779472) (lf 57728185999369) (lf 57728185999369)) (node (lf 1925323) (lf 9298167911833444024360) (lf 1925323) (lf 1925323)) (node (lf 132506789388457) (lf 103363220275208) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10035389090457605750796) (lf 3342703) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16040583339) (lf 900803493189877784) (lf 16040583339) (lf 16040583339)) (node (lf 132506252353681) (lf 116562057658446) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040911055) (lf 1098968479770247204) (lf 16040911055) (lf 16040911055))) (node (node (lf 1677910023) (lf 286748) (lf 1677910023) (lf 1677910023)) (node (lf 99517816152213) (lf 954849988058529820) (lf 99517816152213) (lf 99517816152213)) (node (lf 761883) (lf 950350790370050062) (lf 761883) (lf 761883)) (node (lf 8523800679) (lf 96768163708966) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 9597689991) (lf 3522833) (lf 9597689991) (lf 9597689991)) (node (lf 417827) (lf 16912769148) (lf 417827) (lf 417827)) (node (lf 13490495621) (lf 123155906297886) (lf 13490495621) (lf 13490495621)) (node (lf 7315693637) (lf 127557510332520) (lf 7315693637) (lf 7315693637))) (node (node (lf 1206980094371930122) (lf 3424585) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1044931881915941000) (lf 8855148803294062952464) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1062970472298791052) (lf 1135017068803883080) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 15906726059) (lf 104463000387596) (lf 15906726059) (lf 15906726059))) (node (node (lf 97317584773261) (lf 3506557) (lf 97317584773261) (lf 97317584773261)) (node (lf 1369129474381381648) (lf 9371657641756916432920) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 9003002018649834406084) (lf 8265042170506912530496) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488242360368) (lf 855781796473192498) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10330428896601853558792) (lf 107213927727134) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228325399) (lf 131952938975260) (lf 4228325399) (lf 4228325399)) (node (lf 1728667) (lf 14161182740) (lf 1728667) (lf 1728667)) (node (lf 8523849851) (lf 11811618864) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 548883) (lf 139104664395965) (lf 1540152) (lf 548883)) (node (lf 1946378251) (lf 13087604776) (lf 1946378251) (lf 1946378251)) (node (lf 105565801316524) (lf 1135012667535654940) (lf 105565801316524) (lf 105565801316524)) (node (lf 778271) (lf 1004407181514620964) (lf 778271) (lf 778271))) (node (node (lf 79791760605864921497911300) (lf 3195173) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8412526037914533249156) (lf 1135020366734786638) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933166948361) (lf 9371954882630858309662) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798631) (lf 15973638254) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731956875) (lf 3359067) (lf 9731956875) (lf 9731956875)) (node (lf 97318390243469) (lf 8264952072126085890064) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434569) (lf 8855301945472603127860) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980517101) (lf 9002749779680795328532) (lf 16980517101) (lf 16980517101))) (node (node (lf 15944596496403) (lf 878307490117713936) (lf 15944596496403) (lf 15944596496403)) (node (lf 132504104607917) (lf 113259898847256) (lf 132504104607917) (lf 132504104607917)) (node (lf 2023635) (lf 9298167936022699835476) (lf 2023635) (lf 2023635)) (node (lf 9224480056519836713138) (lf 1071986464424575084) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 7158066364012550996100) (lf 1148555359906676926) (lf 127556100358206) (lf 7158066364012550996100)) (node (lf 86441664369572064459407374) (lf 13087703092) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187619047669808) (lf 1144046255204073500) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 876645) (lf 116011094638640) (lf 876645) (lf 876645))) (node (node (lf 110512261177481) (lf 3211569) (lf 110512261177481) (lf 110512261177481)) (node (lf 31338833174537) (lf 6198790635077291409424) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668971721) (lf 138549740404776) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807456308923179341512744) (lf 6493992579054663139336) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1187857) (lf 3211625) (lf 1187857) (lf 1187857)) (node (lf 11879669903) (lf 9298023783451228373008) (lf 11879669903) (lf 11879669903)) (node (lf 132506252353743) (lf 113262583201856) (lf 132506252353743) (lf 132506252353743)) (node (lf 13503521126143666995278) (lf 1098981673104474132) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 99516071190661) (lf 900827138058944536) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638579221) (lf 9298167903037351002136) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101272277) (lf 950367282642059272) (lf 15101272277) (lf 15101272277)) (node (lf 16980549861) (lf 1044925280483213348) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 11074117765) (lf 3227913) (lf 11074117765) (lf 11074117765)) (node (lf 123705863905425) (lf 13826023502) (lf 123705863905425) (lf 123705863905425)) (node (lf 581699) (lf 7084360459103108497438) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 122608297689144) (lf 1892515) (lf 1892515))) (node (node (lf 11476770955) (lf 3506497) (lf 11476770955) (lf 11476770955)) (node (lf 97318121824393) (lf 927820693310242832) (lf 97318121824393) (lf 97318121824393)) (node (lf 15772246155) (lf 1144013272942362676) (lf 15772246155) (lf 15772246155)) (node (lf 16175145161) (lf 104462731952136) (lf 16175145161) (lf 16175145161))) (node (node (lf 88520417992845) (lf 3482023) (lf 88520417992845) (lf 88520417992845)) (node (lf 16040386703) (lf 1080947480969052184) (lf 16040386703) (lf 16040386703)) (node (lf 1745107) (lf 139651802185806) (lf 1745107) (lf 1745107)) (node (lf 62129856946281) (lf 11141382182) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2080563207) (lf 107215269134364) (lf 2080563207) (lf 2080563207)) (node (lf 134702859460773) (lf 11274616860) (lf 134702859460773) (lf 134702859460773)) (node (lf 1007691) (lf 14966439950) (lf 1007691) (lf 1007691)) (node (lf 2089207) (lf 882808892198256678) (lf 2089207) (lf 2089207)))) (node (node (node (lf 11208351879) (lf 3408153) (lf 11208351879) (lf 11208351879)) (node (lf 1466531) (lf 17046986878) (lf 1466531) (lf 1466531)) (node (lf 14295801989) (lf 7379562407478526738462) (lf 14295801989) (lf 14295801989)) (node (lf 6778560549) (lf 1540179) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731940491) (lf 3408207) (lf 9731940491) (lf 9731940491)) (node (lf 1342130965958639626) (lf 92368640737296) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 61028331806735) (lf 1144027566593523790) (lf 61028331806735) (lf 61028331806735)) (node (lf 15772246187) (lf 6567833601843698991118) (lf 15772246187) (lf 15772246187))) (node (node (lf 114909770817673) (lf 3408255) (lf 114909770817673) (lf 114909770817673)) (node (lf 11216124835161333628944) (lf 7822176175558769311768) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 729159) (lf 8855365002464456196160) (lf 729159) (lf 729159)) (node (lf 132507192107185) (lf 127554087092280) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10330573028832560971784) (lf 10603487262) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11437512784544570687510) (lf 927840484519739420) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 9224371956932425629850) (lf 14161281080) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523833451) (lf 1098981674983522352) (lf 8523833451) (lf 8523833451))))) (node (node (node (node (lf 1204357) (lf 1139548160517701820) (lf 15972810808) (lf 1204357)) (node (lf 10671579275) (lf 1008913530189774888) (lf 10671579275) (lf 10671579275)) (node (lf 1564735) (lf 1135017065582231580) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 1071972720797663268) (lf 1826975) (lf 1826975))) (node (node (lf 84122371432583) (lf 3162407) (lf 84122371432583) (lf 84122371432583)) (node (lf 11342766215) (lf 1135023667417153620) (lf 11342766215) (lf 11342766215)) (node (lf 99135164195684672269221896) (lf 11544100904) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 720654014831771656) (lf 15638257863) (lf 15638257863))) (node (node (lf 113809185431687) (lf 3408225) (lf 113809185431687) (lf 113809185431687)) (node (lf 130304007577741) (lf 105562780467216) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843434513) (lf 9298059832039456702516) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104127590573) (lf 6567833605142233874452) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 15944596496389) (lf 1144021517400522768) (lf 15944596496389) (lf 15944596496389)) (node (lf 132504104607889) (lf 138548666662936) (lf 132504104607889) (lf 132504104607889)) (node (lf 1826967) (lf 9372081013107238862932) (lf 1826967) (lf 1826967)) (node (lf 64329148440629) (lf 6494001601647080685604) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 8191075032088930599054) (lf 1080962877555081268) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1441187619047669808) (lf 7084306415907579953182) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 843843) (lf 14161412144) (lf 843843) (lf 843843))) (node (node (lf 7379454313395251101828) (lf 3162419) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786647049) (lf 7600743184681767469072) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560226109437932765320) (lf 8265006128515753967656) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175145191) (lf 6494001586253917896712) (lf 16175145191) (lf 16175145191))) (node (node (lf 26939175854089) (lf 3178861) (lf 26939175854089) (lf 26939175854089)) (node (lf 16040468647) (lf 8855446040869469945872) (lf 16040468647) (lf 16040468647)) (node (lf 16174948553) (lf 138551351017536) (lf 16174948553) (lf 16174948553)) (node (lf 16175194343) (lf 129752305074196) (lf 16175194343) (lf 16175194343))) (node (node (lf 810731505810817156) (lf 1080971123154092056) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64324987412501) (lf 9372080980121890029592) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101272265) (lf 14161084424) (lf 15101272265) (lf 15101272265)) (node (lf 16443547829) (lf 104464611000356) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13221798021) (lf 3195149) (lf 13221798021) (lf 13221798021)) (node (lf 1008894837821472912) (lf 14228676692) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1663171) (lf 8264952079822667284510) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 130856044576824) (lf 1990851) (lf 1990851))) (node (node (lf 13624500363) (lf 3195205) (lf 13624500363) (lf 13624500363)) (node (lf 128104984289445) (lf 1143993478645252112) (lf 128104984289445) (lf 128104984289445)) (node (lf 15906513093) (lf 14228488276) (lf 15906513093) (lf 15906513093)) (node (lf 8855486620552901755048) (lf 720654015100207116) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 97316511015049) (lf 3252619) (lf 97316511015049) (lf 97316511015049)) (node (lf 1071953479747289230) (lf 774706007527112728) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1744981) (lf 139652204838996) (lf 1744981) (lf 1744981)) (node (lf 62129856913457) (lf 103365905481776) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671562903) (lf 123156241842204) (lf 10671562903) (lf 10671562903)) (node (lf 1098981675319574692) (lf 1080956277062172700) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810643) (lf 950357387842568212) (lf 1810643) (lf 1810643)) (node (lf 16577896681) (lf 12617859114) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 7305658333200028598407) (lf 3375389) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88255274414891845003001860) (lf 900827140743299136) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302181895) (lf 8855301933377975222302) (lf 5302181895) (lf 5302181895)) (node (lf 15638241445) (lf 950373883335802942) (lf 15638241445) (lf 15638241445))) (node (node (lf 11611021453) (lf 3539279) (lf 11611021453) (lf 11611021453)) (node (lf 129204227498123) (lf 9297915697060171284496) (lf 129204227498123) (lf 129204227498123)) (node (lf 100948774286038799349235726) (lf 1144037462198173792) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930661) (lf 104463134605326) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7674638247921714299016) (lf 3539327) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11879686289) (lf 11543969816) (lf 11879686289) (lf 11879686289)) (node (lf 778311) (lf 8855392024062220468288) (lf 778311) (lf 778311)) (node (lf 132507057856689) (lf 114361827065936) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88520954912905) (lf 878307491057238046) (lf 88520954912905) (lf 88520954912905)) (node (lf 3825639465) (lf 13422362652) (lf 3825639465) (lf 3825639465)) (node (lf 8389369941) (lf 116012436684880) (lf 8389369941) (lf 8389369941)) (node (lf 17114816755) (lf 8707718983484380266544) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1204359) (lf 14093884496544902529118) (lf 1044939579771912254) (lf 1204359)) (node (lf 1279072873654468628) (lf 113261241720910) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8523341855) (lf 1144027563506122780) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348696) (lf 950357389050527782) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110511187370119) (lf 3326247) (lf 110511187370119) (lf 110511187370119)) (node (lf 1384489) (lf 1135030262339436640) (lf 1384489) (lf 1384489)) (node (lf 128106595147973) (lf 8855247895680004816936) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 8559955857719852957704) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671480971) (lf 3514795) (lf 10671480971) (lf 10671480971)) (node (lf 6936768500368374268044) (lf 123154966773776) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192721) (lf 9298086853637220974644) (lf 62128917192721) (lf 62128917192721)) (node (lf 1957999) (lf 801722101290909716) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 94568939978776) (lf 46732801155093) (lf 46732801155093)) (node (lf 133602810945683) (lf 8265006119719660945432) (lf 133602810945683) (lf 133602810945683)) (node (lf 9076798002143725928598) (lf 950340894362599432) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 13724936101522781798452) (lf 6567833613938326896676) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 8191210140077751713934) (lf 12885426211) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691323553) (lf 810742501530304542) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892581) (lf 950363986925699122) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 3359031) (lf 1138699) (lf 1138699)) (node (lf 57727112224777) (lf 9371630615761105649680) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 8855364989270316662824) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 792708304966385672) (lf 15638257833) (lf 15638257833))) (node (node (lf 44531361882121) (lf 3342701) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819194023) (lf 94568200765464) (lf 12819194023) (lf 12819194023)) (node (lf 16174948497) (lf 123158724870216) (lf 16174948497) (lf 16174948497)) (node (lf 140203773485263) (lf 801730904363253796) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 954862087250813060) (lf 92369915805724) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64324987297813) (lf 10603446300) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564270233) (lf 14966423564) (lf 14564270233) (lf 14564270233)) (node (lf 9298262528114529304756) (lf 792724797640802342) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 2617319431) (lf 3162383) (lf 2617319431) (lf 2617319431)) (node (lf 1008911880453030032) (lf 15033983072) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 97926681115941660810297348) (lf 105563719991326) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 116011228954686) (lf 7852597349) (lf 7852597349))) (node (node (lf 15944059559941) (lf 3342661) (lf 15944059559941) (lf 15944059559941)) (node (lf 1044931881915957412) (lf 7084261372214724771856) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15906414733) (lf 17047060606) (lf 15906414733) (lf 15906414733)) (node (lf 7449960491) (lf 792721504743063564) (lf 7449960491) (lf 7449960491))) (node (node (lf 114910844559503) (lf 3375485) (lf 114910844559503) (lf 114910844559503)) (node (lf 35737416572945) (lf 7822131139562495524888) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726248130400632852) (lf 138554572243056) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722499121) (lf 1071953479075741744) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 711652314142883974) (lf 138549404860444) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228325427) (lf 1409052) (lf 4228325427) (lf 4228325427)) (node (lf 2056415) (lf 950367283447365652) (lf 2056415) (lf 2056415)) (node (lf 135256306680024) (lf 103365904629808) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 40133852209159) (lf 3522845) (lf 40133852209159) (lf 40133852209159)) (node (lf 125905692598437) (lf 1080969474624847936) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512007) (lf 8855337962174994251806) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 14161576004) (lf 16443547845) (lf 16443547845))) (node (node (lf 17043571204107) (lf 3490133) (lf 17043571204107) (lf 17043571204107)) (node (lf 97318390292621) (lf 954857688666898448) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967695) (lf 113261777895476) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177963) (lf 87970862792724) (lf 16175177963) (lf 16175177963))) (node (node (lf 3422724115) (lf 734173610343907344) (lf 3422724115) (lf 3422724115)) (node (lf 16174686377) (lf 1144008873553674264) (lf 16174686377) (lf 16174686377)) (node (lf 974871) (lf 9298167925027583557696) (lf 974871) (lf 974871)) (node (lf 8892402629997261095088) (lf 1044939577892864062) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7969714099905612644488) (lf 1008895937332641822) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3825541145) (lf 16107044892) (lf 3825541145) (lf 3825541145)) (node (lf 1843421) (lf 134154579869812) (lf 1843421) (lf 1843421)) (node (lf 14020088513050675347548) (lf 103366038847538) (lf 14020088513050675347548) (lf 14020088513050675347548)))))) (node (node (node (node (node (lf 90117) (lf 1711436585663037532) (lf 134152364916786) (lf 90117)) (node (lf 1269787) (lf 1135014319085289502) (lf 1269787) (lf 1269787)) (node (lf 139101174472885) (lf 954868679756480540) (lf 139101174472885) (lf 139101174472885)) (node (lf 794719) (lf 116009483042852) (lf 794719) (lf 794719))) (node (node (lf 40134926082057) (lf 3490079) (lf 40134926082057) (lf 40134926082057)) (node (lf 6641602578041397330052) (lf 1144024267454660680) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 40136939708425) (lf 9371873817837565493278) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 1099008066416705644) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961593089371192508422) (lf 3473751) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 130304812884139) (lf 7084360451406527102992) (lf 130304812884139) (lf 130304812884139)) (node (lf 8781650092016033906830) (lf 139650057355316) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091621) (lf 6493992585651732906004) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10403111059) (lf 10939924496) (lf 10403111059) (lf 10403111059)) (node (lf 97318390276241) (lf 9371756720948718764056) (lf 97318390276241) (lf 97318390276241)) (node (lf 2023641) (lf 8855365006862502707272) (lf 2023641) (lf 2023641)) (node (lf 7852679219) (lf 1062977066146562152) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1597579) (lf 140204578824383) (lf 15839232108) (lf 1597579)) (node (lf 10551960982613777399830) (lf 131954482970736) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139650863194270) (lf 1135030259721961500) (lf 139650863194270) (lf 139650863194270)) (node (lf 1013431976714764448) (lf 1098994318696153126) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 110511187370117) (lf 3309867) (lf 110511187370117) (lf 110511187370117)) (node (lf 31339370061863) (lf 1144052856904466556) (lf 31339370061863) (lf 31339370061863)) (node (lf 114912455598217) (lf 116559507521576) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129454227529) (lf 936836692550746120) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13892706439) (lf 3309923) (lf 13892706439) (lf 13892706439)) (node (lf 8707709976289488437388) (lf 7600923328666862616592) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085573321) (lf 9372026952319524274228) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826438324303) (lf 9932570644) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 99516071190675) (lf 10201096216) (lf 99516071190675) (lf 99516071190675)) (node (lf 133052920774802) (lf 9371846792941266337816) (lf 133052920774802) (lf 133052920774802)) (node (lf 6510288969) (lf 116007603994632) (lf 6510288969) (lf 6510288969)) (node (lf 16443662517) (lf 9002812838871671652388) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 11074084997) (lf 11074084997)) (node (lf 123705863954577) (lf 13422362691) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115624206496) (lf 1135001674701570078) (lf 106115624206496) (lf 106115624206496)) (node (lf 1925351) (lf 14161428530) (lf 1925351) (lf 1925351))) (node (node (lf 5033287691) (lf 3408193) (lf 5033287691) (lf 5033287691)) (node (lf 97318121824421) (lf 9663905808) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663115) (lf 12081004596) (lf 1663115) (lf 1663115)) (node (lf 15638241481) (lf 9127264264) (lf 15638241481) (lf 15638241481))) (node (node (lf 10035389090457605750792) (lf 3375473) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16040419471) (lf 927825091356753944) (lf 16040419471) (lf 16040419471)) (node (lf 8855446076609906933904) (lf 123159127523406) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114718415) (lf 11007164452) (lf 17114718415) (lf 17114718415))) (node (node (lf 204823) (lf 1335324) (lf 204823) (lf 204823)) (node (lf 134702322573477) (lf 1008893184392282140) (lf 134702322573477) (lf 134702322573477)) (node (lf 680011) (lf 950357387439915022) (lf 680011) (lf 680011)) (node (lf 1040503) (lf 801731996895559718) (lf 1040503) (lf 1040503)))) (node (node (node (lf 10134560903) (lf 3391763) (lf 10134560903) (lf 10134560903)) (node (lf 1351843) (lf 16912449603) (lf 1351843) (lf 1351843)) (node (lf 125908377215173) (lf 131951999451166) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 129756533588076) (lf 7315693605) (lf 7315693605))) (node (node (lf 1206980094170578948) (lf 3457353) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1400875) (lf 9297870661063897497616) (lf 1400875) (lf 1400875)) (node (lf 1062970471896088716) (lf 1144024268058640456) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16846282987) (lf 792721504877281294) (lf 16846282987) (lf 16846282987))) (node (node (lf 114909770817677) (lf 3539325) (lf 114909770817677) (lf 114909770817677)) (node (lf 1369155863667154984) (lf 6641584554839210524696) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 8117540287063797563540) (lf 8855337980866691924032) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312604388730732592) (lf 11946688562) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10330573011789929414664) (lf 810734797835231262) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7986470969) (lf 139649520484380) (lf 7986470969) (lf 7986470969)) (node (lf 2056395) (lf 116009618112550) (lf 2056395) (lf 2056395)) (node (lf 8389615731) (lf 855787295105073200) (lf 8389615731) (lf 8389615731))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1139548161054703836) (lf 12751192120) (lf 77978150488493595035746308)) (node (lf 2080595987) (lf 864783498371137576) (lf 2080595987) (lf 2080595987)) (node (lf 138551351550132) (lf 1144019866924613660) (lf 138551351550132) (lf 138551351550132)) (node (lf 1843423) (lf 950367284521107492) (lf 1843423) (lf 1843423))) (node (node (lf 79791760605869319544422404) (lf 3227941) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8412526040113556504708) (lf 1008922875703066708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 9298239963929923944478) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 16376291444) (lf 6912794663) (lf 6912794663))) (node (node (lf 113809185431691) (lf 3391835) (lf 113809185431691) (lf 113809185431691)) (node (lf 130304007577765) (lf 8855247882485865283600) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523123217) (lf 9298023803242437673012) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104396091565) (lf 90169885884436) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46730922074131) (lf 1080953530431176720) (lf 46730922074131) (lf 46730922074131)) (node (lf 132503030833297) (lf 116558433779736) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728663) (lf 9371954912317672259668) (lf 1728663) (lf 1728663)) (node (lf 2007157) (lf 15839002732) (lf 2007157) (lf 2007157)))) (node (node (node (lf 872488965) (lf 1148553160883421374) (lf 129755123646526) (lf 872488965)) (node (lf 105014166282395) (lf 878307492533633076) (lf 105014166282395) (lf 105014166282395)) (node (lf 1441187619047669808) (lf 1144052852273938460) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 942181) (lf 1004407182319927344) (lf 942181) (lf 942181))) (node (node (lf 110512261243017) (lf 3244337) (lf 110512261243017) (lf 110512261243017)) (node (lf 57728185999399) (lf 774702708455309328) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035209) (lf 139649252048936) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282128667113555558440) (lf 738665109437841416) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9346855575561) (lf 3228009) (lf 9346855575561) (lf 9346855575561)) (node (lf 16040468651) (lf 9371810759746200797200) (lf 16040468651) (lf 16040468651)) (node (lf 123709085573265) (lf 116561118134336) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203907735787) (lf 12617678868) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108257235077) (lf 1008895936929988632) (lf 117108257235077) (lf 117108257235077)) (node (lf 64325255864371) (lf 9371954879332323426328) (lf 64325255864371) (lf 64325255864371)) (node (lf 14564368585) (lf 1044951121154342920) (lf 14564368585) (lf 14564368585)) (node (lf 16980549845) (lf 1098968476816965668) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13221601413) (lf 3293449) (lf 13221601413) (lf 13221601413)) (node (lf 123708011454617) (lf 14227767331) (lf 123708011454617) (lf 123708011454617)) (node (lf 614467) (lf 7379508364282998194206) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 116011630624824) (lf 1990891) (lf 1990891))) (node (node (lf 13624254603) (lf 3522881) (lf 13624254603) (lf 13624254603)) (node (lf 128104984289447) (lf 1008885487810871312) (lf 128104984289447) (lf 128104984289447)) (node (lf 15906513099) (lf 12886310976) (lf 15906513099) (lf 15906513099)) (node (lf 16175145129) (lf 114358336749576) (lf 16175145129) (lf 16175145129))) (node (node (lf 97316511015053) (lf 3506545) (lf 97316511015053) (lf 97316511015053)) (node (lf 16040583311) (lf 1134990677302804504) (lf 16040583311) (lf 16040583311)) (node (lf 1728707) (lf 123159530176596) (lf 1728707) (lf 1728707)) (node (lf 62129856946257) (lf 855777398426681386) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 253975) (lf 109964249595932) (lf 253975) (lf 253975)) (node (lf 134702859460757) (lf 864783491727163420) (lf 134702859460757) (lf 134702859460757)) (node (lf 614427) (lf 116009215361044) (lf 614427) (lf 614427)) (node (lf 2023655) (lf 12617826342) (lf 2023655) (lf 2023655)))) (node (node (node (lf 13355835527) (lf 3424537) (lf 13355835527) (lf 13355835527)) (node (lf 10773132748219717271556) (lf 17046683715) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8412670170696942895236) (lf 7600923336363444011038) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 1728700) (lf 15906709733) (lf 15906709733))) (node (node (lf 11610988683) (lf 3440975) (lf 11610988683) (lf 11610988683)) (node (lf 1342130965958639626) (lf 7084306408210998558736) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 61028197556295) (lf 1008922876307046484) (lf 61028197556295) (lf 61028197556295)) (node (lf 9224444023324234301610) (lf 96766553096206) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114910844690577) (lf 3441023) (lf 114910844690577) (lf 114910844690577)) (node (lf 11216124835161333628944) (lf 8264898033328603856920) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 974937) (lf 9298086860234290741312) (lf 974937) (lf 974937)) (node (lf 132507192074449) (lf 134151156957240) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88520954929301) (lf 10940039198) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437512784544570589206) (lf 1008905279020367900) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 6510321749) (lf 14161510560) (lf 6510321749) (lf 6510321749)) (node (lf 17114833147) (lf 12617908272) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 1335429) (lf 9335178535360133824700) (lf 16375513144) (lf 1335429)) (node (lf 86871821664394) (lf 1134999476013858856) (lf 86871821664394) (lf 86871821664394)) (node (lf 4362592287) (lf 1144024264971190300) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 1098994318561935396) (lf 1843297) (lf 1843297))) (node (node (lf 92918464454791) (lf 3211559) (lf 92918464454791) (lf 92918464454791)) (node (lf 15503532199) (lf 1144030866671910996) (lf 15503532199) (lf 15503532199)) (node (lf 99135754491495030974873608) (lf 98967321215016) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638257831) (lf 78074452492296) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671497359) (lf 3440993) (lf 10671497359) (lf 10671497359)) (node (lf 103915460010125) (lf 109960827043856) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192777) (lf 9371846808334429126708) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906676909) (lf 792714902036152340) (lf 15906676909) (lf 15906676909))) (node (node (lf 29139004497941) (lf 107212584484888) (lf 29139004497941) (lf 29139004497941)) (node (lf 8855301943827363070096) (lf 139648178307096) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 2023623) (lf 9372026976508780085344) (lf 2023623) (lf 2023623)) (node (lf 68727329300565) (lf 747687701855387684) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 1409392645) (lf 3195139) (lf 1409392645) (lf 1409392645)) (node (lf 8191210140627843104918) (lf 1080971125033140276) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926222979120) (lf 7600815249972386922526) (lf 175926222979120) (lf 175926222979120)) (node (lf 942187) (lf 14966718512) (lf 942187) (lf 942187))) (node (node (lf 7379454317793297612932) (lf 3195187) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57727649128485) (lf 8264825971336519286800) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262138234951729288) (lf 8855301938875533361192) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404873) (lf 747672308692598792) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 44531361898505) (lf 3195245) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819243151) (lf 9371954874934276915216) (lf 12819243151) (lf 12819243151)) (node (lf 14027399313) (lf 139650862661696) (lf 14027399313) (lf 14027399313)) (node (lf 140203907735759) (lf 134150351650836) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 954846693886673028) (lf 1134996726496591896) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339638464533) (lf 756691601501437980) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843417) (lf 14966390792) (lf 1843417) (lf 1843417)) (node (lf 16443416757) (lf 127554355527716) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 7231862348606289805445) (lf 3244301) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1008911880453079192) (lf 15033172003) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1613893) (lf 8855247890182446678046) (lf 1613893) (lf 1613893)) (node (lf 1597603) (lf 134154579509304) (lf 1597603) (lf 1597603))) (node (node (lf 7453250302387237781643) (lf 3227973) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128104447385737) (lf 774706006990241808) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027366541) (lf 15033794656) (lf 14027366541) (lf 14027366541)) (node (lf 1925227) (lf 846754804666581004) (lf 1925227) (lf 1925227))) (node (node (lf 114908697059465) (lf 3449251) (lf 114908697059465) (lf 114908697059465)) (node (lf 1071961176731369614) (lf 6641539518842936737816) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 64327135043605) (lf 131956428636256) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856716849) (lf 882802294725836848) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268893319) (lf 123158389325852) (lf 10268893319) (lf 10268893319)) (node (lf 1098981675319574676) (lf 1134999473395925020) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810635) (lf 116008409301012) (lf 1810635) (lf 1810635)) (node (lf 135256306680024) (lf 104465013653546) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 1122313) (lf 3391773) (lf 1122313) (lf 1122313)) (node (lf 10773348927598900822020) (lf 927847087293972544) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217785703672605851654) (lf 9298023791147809767454) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 14161526846) (lf 16443613413) (lf 16443613413))) (node (node (lf 11610988677) (lf 3375445) (lf 11610988677) (lf 11610988677)) (node (lf 1053936882281627786) (lf 11543904272) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644900102929465358) (lf 1144046258291196016) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1639371844329750628) (lf 738678309751390228) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 7674638256168252850316) (lf 878285499884830736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16174686381) (lf 927836091439497240) (lf 16174686381) (lf 16174686381)) (node (lf 778263) (lf 9298113881832055013440) (lf 778263) (lf 778263)) (node (lf 132506789224625) (lf 127555966599272) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 119307280490633) (lf 900827138461597726) (lf 119307280490633) (lf 119307280490633)) (node (lf 3825639449) (lf 13825064988) (lf 3825639449) (lf 3825639449)) (node (lf 6241820701) (lf 122609506451536) (lf 6241820701) (lf 6241820701)) (node (lf 17114816747) (lf 8781505959779352690736) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1335431) (lf 14093884496544902398014) (lf 12752224318) (lf 1335431)) (node (lf 1279072873654468620) (lf 116559776604244) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12953575583) (lf 1008922871206674460) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348688) (lf 116009617260582) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110512261111943) (lf 3162411) (lf 110512261111943) (lf 110512261111943)) (node (lf 26940786663461) (lf 1135030264486920288) (lf 26940786663461) (lf 26940786663461)) (node (lf 110514274869385) (lf 9297969753449839362088) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 81372987424776) (lf 15503777959) (lf 15503777959))) (node (node (lf 113810124955787) (lf 3539297) (lf 113810124955787) (lf 113810124955787)) (node (lf 8707709976289488486564) (lf 131951059927056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448521) (lf 8265096207105371308084) (lf 14027448521) (lf 14027448521)) (node (lf 69826572574827) (lf 9002812830075578630164) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 29139004465157) (lf 107213927677976) (lf 29139004465157) (lf 29139004465157)) (node (lf 98968060313746) (lf 8855301930079440338968) (lf 98968060313746) (lf 98968060313746)) (node (lf 1777753) (lf 116009215262728) (lf 1777753) (lf 1777753)) (node (lf 112434676543674628493180980) (lf 792723698129174564) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 4630683653) (lf 3293443) (lf 4630683653) (lf 4630683653)) (node (lf 88521357598865) (lf 12886237248) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115557105825) (lf 11544018974) (lf 106115557105825) (lf 106115557105825)) (node (lf 1925349) (lf 950367285460631602) (lf 1925349) (lf 1925349))) (node (node (lf 1006739467) (lf 3424567) (lf 1006739467) (lf 1006739467)) (node (lf 31339370061833) (lf 711647907975233552) (lf 31339370061833) (lf 31339370061833)) (node (lf 7181295691) (lf 9298086847040151207976) (lf 7181295691) (lf 7181295691)) (node (lf 128108608430249) (lf 846773496096096264) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 44533509398541) (lf 3162479) (lf 44533509398541) (lf 44533509398541)) (node (lf 11476983951) (lf 810731499300290584) (lf 11476983951) (lf 11476983951)) (node (lf 132506252353737) (lf 131954818023496) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718443) (lf 90170691354660) (lf 17114718443) (lf 17114718443))) (node (node (lf 1237015) (lf 107213658325020) (lf 1237015) (lf 1237015)) (node (lf 103915996995749) (lf 864777994168942620) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777817) (lf 950340894765252622) (lf 1777817) (lf 1777817)) (node (lf 2023543) (lf 846773498109362214) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617368583) (lf 3211535) (lf 2617368583) (lf 2617368583)) (node (lf 303139) (lf 16107462768) (lf 303139) (lf 303139)) (node (lf 11953940565910645915652) (lf 109961766567966) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 122608298721342) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887580933094851559428) (lf 3211591) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8560081976655523119240) (lf 7379409277394614468624) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1062970472298791108) (lf 927851485944463432) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16040960235) (lf 103364831576076) (lf 16040960235) (lf 16040960235))) (node (node (lf 88520417976457) (lf 3391869) (lf 88520417976457) (lf 88520417976457)) (node (lf 62126769446953) (lf 8264852997332330070040) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510330671253) (lf 139654083887216) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129454063665) (lf 1098975076840013872) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1253401) (lf 138551552344092) (lf 1253401) (lf 1253401)) (node (lf 3825623079) (lf 109962706092060) (lf 3825623079) (lf 3825623079)) (node (lf 1826971) (lf 1044951121959649300) (lf 1826971) (lf 1826971)) (node (lf 16510681304) (lf 936845484885475376) (lf 16510681304) (lf 16510681304)))) (node (node (node (lf 13745036271621) (lf 3359007) (lf 13745036271621) (lf 13745036271621)) (node (lf 99517145063557) (lf 1080971125838446656) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503843527) (lf 9298059819944828796958) (lf 15503843527) (lf 15503843527)) (node (lf 16443547813) (lf 1071984268823871592) (lf 16443547813) (lf 16443547813))) (node (node (lf 17043571204103) (lf 3539285) (lf 17043571204103) (lf 17043571204103)) (node (lf 130304007577771) (lf 1008900884195442704) (lf 130304007577771) (lf 130304007577771)) (node (lf 8781650092566125297862) (lf 116560312827956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057873069) (lf 855771900063236116) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 82814444134824463330082835) (lf 878288798419763216) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953460881) (lf 98966247473176) (lf 12953460881) (lf 12953460881)) (node (lf 103367511432038938879508502) (lf 9371954901322555981888) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085498367919390896) (lf 1062953976402378814) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 972865490711134356) (lf 1008913529518686238) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 35737953542185) (lf 16912449564) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980386013) (lf 1728672) (lf 16980386013) (lf 16980386013)) (node (lf 1711436586065756268) (lf 1098976173398360114) (lf 1711436586065756268) (lf 1711436586065756268)))))) (node (node (node (node (node (lf 90119) (lf 139105067245757) (lf 104466221613112) (lf 90119)) (node (lf 2080612379) (lf 1144021518340046878) (lf 2080612379) (lf 2080612379)) (node (lf 139101174472877) (lf 1008911876090232860) (lf 139101174472877) (lf 139101174472877)) (node (lf 778319) (lf 116011094540324) (lf 778319) (lf 778319))) (node (node (lf 79790579942186610048679940) (lf 3522847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113757855906) (lf 1144024269602144328) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874309) (lf 8265096195010743402526) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 15839420524) (lf 7047274535) (lf 7047274535))) (node (node (lf 9961593097067841052678) (lf 3490135) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 130303739125901) (lf 7379508356586416799760) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712209) (lf 7822284277342989189172) (lf 1712209) (lf 1712209)) (node (lf 16175177957) (lf 6567779561946705330196) (lf 16175177957) (lf 16175177957))) (node (node (lf 7748434236364146507923) (lf 13087408144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833321) (lf 105563317338136) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777815) (lf 9298239990318203011150) (lf 1777815) (lf 1777815)) (node (lf 16443662515) (lf 1071984265401319528) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1335443) (lf 1148555360443678942) (lf 15973449838) (lf 1335443)) (node (lf 10551960982613777399822) (lf 139649520787582) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 1144037459110920220) (lf 1581121) (lf 1581121)) (node (lf 1013431976446263456) (lf 14161330214) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 92919001391241) (lf 3326251) (lf 92919001391241) (lf 92919001391241)) (node (lf 26940786663433) (lf 684626310076760080) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906181) (lf 123156577386536) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 10738532360) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13892837519) (lf 3342691) (lf 13892837519) (lf 13892837519)) (node (lf 11879669927) (lf 8265006115321614434320) (lf 11879669927) (lf 11879669927)) (node (lf 132505178595529) (lf 9372080995515052818484) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826438291535) (lf 882808890990297108) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117108257235091) (lf 13087473688) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482805) (lf 8265096191712208519192) (lf 1482805) (lf 1482805)) (node (lf 6510288921) (lf 116011094310920) (lf 6510288921) (lf 6510288921)) (node (lf 139104664576213) (lf 97867541135396) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13221568645) (lf 3178761) (lf 13221568645) (lf 13221568645)) (node (lf 123708011454623) (lf 13423370312) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115489988768) (lf 1144008873956327454) (lf 106115489988768) (lf 106115489988768)) (node (lf 1990887) (lf 14161510456) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3440961) (lf 9597722763) (lf 9597722763)) (node (lf 92919941079177) (lf 864770297587531792) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772278987) (lf 1008905284121002036) (lf 15772278987) (lf 15772278987)) (node (lf 15638241449) (lf 855787292420718600) (lf 15638241449) (lf 15638241449))) (node (node (lf 10035389090457605734408) (lf 3408241) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12819161231) (lf 954846689523630104) (lf 12819161231) (lf 12819161231)) (node (lf 696403) (lf 131955220676686) (lf 696403) (lf 696403)) (node (lf 9372026984762366017742) (lf 91270202982438) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2080563219) (lf 548892) (lf 2080563219) (lf 2080563219)) (node (lf 134702322573461) (lf 1134993975837704220) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007699) (lf 1004407180038225934) (lf 1007699) (lf 1007699)) (node (lf 974951) (lf 1044926379994841126) (lf 974951) (lf 974951)))) (node (node (node (lf 11208302727) (lf 3227925) (lf 11208302727) (lf 11208302727)) (node (lf 1368227) (lf 16913031292) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 138549069316126) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 130856045215854) (lf 7852564549) (lf 7852564549))) (node (node (lf 1206980094371930116) (lf 3539273) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 163830118498314) (lf 9371657637358869921808) (lf 163830118498314) (lf 163830118498314)) (node (lf 1062970472298741900) (lf 954876382243618894) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16040943819) (lf 10738581518) (lf 16040943819) (lf 16040943819))) (node (node (lf 114910844559501) (lf 3359103) (lf 114910844559501) (lf 114910844559501)) (node (lf 1369155862660448272) (lf 92369177608216) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 9003002018649834406036) (lf 9298059838636526469184) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107241) (lf 12617777208) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330573028832560988180) (lf 810737553727979550) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228276263) (lf 12080021532) (lf 4228276263) (lf 4228276263)) (node (lf 1663131) (lf 116010289201200) (lf 1663131) (lf 1663131)) (node (lf 8389615723) (lf 882808892869345328) (lf 8389615723) (lf 8389615723))))) (node (node (node (node (lf 1106053) (lf 1139548161054703804) (lf 13959299128) (lf 1106053)) (node (lf 2080595979) (lf 878307491728326696) (lf 2080595979) (lf 2080595979)) (node (lf 138551351550124) (lf 927851479636181020) (lf 138551351550124) (lf 138551351550124)) (node (lf 1827023) (lf 1044951123033391140) (lf 1827023) (lf 1827023))) (node (node (lf 79791760605869320014209030) (lf 3309861) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1368103) (lf 1008922877850550356) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 9372026940224896368670) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 720652915320127496) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365063) (lf 3318163) (lf 87420906365063) (lf 87420906365063)) (node (lf 103915728511117) (lf 9297969740255699828752) (lf 103915728511117) (lf 103915728511117)) (node (lf 62128917192783) (lf 9371810779537410097204) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177901) (lf 747678905762365460) (lf 16175177901) (lf 16175177901))) (node (node (lf 29139004465171) (lf 1134996725959720976) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751733905) (lf 123155503644696) (lf 106114751733905) (lf 106114751733905)) (node (lf 1827015) (lf 9298239993616737894484) (lf 1827015) (lf 1827015)) (node (lf 68727329415253) (lf 15973220462) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1409359877) (lf 9408965512754617893054) (lf 130854635290686) (lf 1409359877)) (node (lf 105014166282391) (lf 927840490224205876) (lf 105014166282391) (lf 105014166282391)) (node (lf 175926223028280) (lf 6641584558137745408030) (lf 175926223028280) (lf 175926223028280)) (node (lf 876647) (lf 950373882396278832) (lf 876647) (lf 876647))) (node (node (lf 6198790635083801870468) (lf 3309873) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727112241161) (lf 6641512492847125954576) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769540) (lf 7600923341861002149928) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282160193960348811304) (lf 8560027915313891016712) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 26939175854093) (lf 3309929) (lf 26939175854093) (lf 26939175854093)) (node (lf 12819243175) (lf 9298059812248247402512) (lf 12819243175) (lf 12819243175)) (node (lf 132505178595473) (lf 123158187999296) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194347) (lf 104463537258516) (lf 16175194347) (lf 16175194347))) (node (node (lf 117110136316053) (lf 1008913529116033048) (lf 117110136316053) (lf 117110136316053)) (node (lf 29140480991253) (lf 9298239960631389061144) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777877) (lf 1062965519663857672) (lf 1777877) (lf 1777877)) (node (lf 16980549813) (lf 11006312484) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 11074183301) (lf 3326217) (lf 11074183301) (lf 11074183301)) (node (lf 123708011454609) (lf 14228414548) (lf 123708011454609) (lf 123708011454609)) (node (lf 1614019) (lf 7600869293167915466782) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 116012436029496) (lf 1925315) (lf 1925315))) (node (node (lf 10403045515) (lf 3547567) (lf 10403045515) (lf 10403045515)) (node (lf 128104447402121) (lf 1080943082922541072) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027415693) (lf 13423181896) (lf 14027415693) (lf 14027415693)) (node (lf 132506789159081) (lf 127552476479496) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114908697059469) (lf 3178869) (lf 114908697059469) (lf 114908697059469)) (node (lf 855780697633505422) (lf 1143997876691763224) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1990867) (lf 131955623329876) (lf 1990867) (lf 1990867)) (node (lf 62129856946225) (lf 801737501433020464) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 188423) (lf 116559171977244) (lf 188423) (lf 188423)) (node (lf 134702322458773) (lf 927833887449874460) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007643) (lf 950349691261059092) (lf 1007643) (lf 1007643)) (node (lf 17114783987) (lf 129753513033766) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11208417415) (lf 3473689) (lf 11208417415) (lf 11208417415)) (node (lf 10773348927599102173218) (lf 17047249022) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1630279) (lf 7822284265248361283614) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 1540191) (lf 16443580645) (lf 16443580645))) (node (node (lf 95117487743109) (lf 3457359) (lf 95117487743109) (lf 95117487743109)) (node (lf 11611234443) (lf 8264898028930557345808) (lf 11611234443) (lf 11611234443)) (node (lf 61028197556239) (lf 1080980470345105492) (lf 61028197556239) (lf 61028197556239)) (node (lf 1941613) (lf 1098956382189060110) (lf 1941613) (lf 1941613))) (node (node (lf 6493974569610265067656) (lf 3473791) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11879686313) (lf 9297915701458217795608) (lf 11879686313) (lf 11879686313)) (node (lf 729111) (lf 9371873836529263165504) (lf 729111) (lf 729111)) (node (lf 132507192074417) (lf 1310776) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84122774184073) (lf 10603749406) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512784544167936022) (lf 1144013269854748700) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 8389402717) (lf 122608298491966) (lf 8389402717) (lf 8389402717)) (node (lf 16980599027) (lf 7674701315354766327856) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 1597573) (lf 1139544861982818492) (lf 882809993186279486) (lf 1597573)) (node (lf 1279038238836817932) (lf 1409187) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8523358271) (lf 1080977167783411740) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600517712) (lf 14161313828) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110510650499207) (lf 3227943) (lf 110510650499207) (lf 110510650499207)) (node (lf 15503515783) (lf 1080987066810892384) (lf 15503515783) (lf 15503515783)) (node (lf 99135754527527676485877768) (lf 7084360464600666636328) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911047) (lf 720657313366704136) (lf 16040911047) (lf 16040911047))) (node (node (lf 113810124972175) (lf 3473761) (lf 113810124972175) (lf 113810124972175)) (node (lf 130304812884133) (lf 113259361976336) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750363153) (lf 8265069185507607035956) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980484269) (lf 846773496901402644) (lf 16980484269) (lf 16980484269))) (node (node (lf 46731190542357) (lf 878288798956634136) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 7600923333064909127704) (lf 1466419) (lf 1466419)) (node (lf 1630359) (lf 9372081019704308629600) (lf 1630359) (lf 1630359)) (node (lf 68727329300533) (lf 8560036937906308562980) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 2483134469) (lf 3227907) (lf 2483134469) (lf 2483134469)) (node (lf 8191210140627843104910) (lf 1144013272338382900) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691421873) (lf 8855193846986918133790) (lf 106115691421873) (lf 106115691421873)) (node (lf 942147) (lf 116010422566962) (lf 942147) (lf 942147))) (node (node (lf 7379454317793767399558) (lf 3227955) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 31338833158153) (lf 8855121781696298680336) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443769480) (lf 9298023796645367906344) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789404841) (lf 8560036922513145774088) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 44533509398543) (lf 3244397) (lf 44533509398543) (lf 44533509398543)) (node (lf 16040583345) (lf 711652306021744664) (lf 16040583345) (lf 16040583345)) (node (lf 16175079633) (lf 113263120072776) (lf 16175079633) (lf 16175079633)) (node (lf 17114734831) (lf 747687708834709540) (lf 17114734831) (lf 17114734831))) (node (node (lf 954862087250813074) (lf 1144021517937393688) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64325255864357) (lf 94568603435036) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101272217) (lf 116009215295500) (lf 15101272217) (lf 15101272217)) (node (lf 139104664461493) (lf 130852890460196) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1105927) (lf 3293453) (lf 1105927) (lf 1105927)) (node (lf 1008911880453079184) (lf 15033720928) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55531042054213) (lf 9297969747952281223198) (lf 55531042054213) (lf 55531042054213)) (node (lf 8929278100447367282850) (lf 1728568) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1155085) (lf 3260741) (lf 1155085) (lf 1155085)) (node (lf 128104984289417) (lf 6641539514444890226704) (lf 128104984289417) (lf 128104984289417)) (node (lf 15906611409) (lf 16107536496) (lf 15906611409) (lf 15906611409)) (node (lf 7449976939) (lf 78074720927756) (lf 7449976939) (lf 7449976939))) (node (node (lf 97317584773263) (lf 3187075) (lf 97317584773263) (lf 97317584773263)) (node (lf 1071961176731336846) (lf 86871619387416) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 102762974726248130400632900) (lf 138553498501216) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722695761) (lf 1044931881311469616) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671546515) (lf 131952334995484) (lf 10671546515) (lf 10671546515)) (node (lf 1098977826827436180) (lf 1144006672784883740) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056413) (lf 116011094409236) (lf 2056413) (lf 2056413)) (node (lf 16510779624) (lf 801737494453698608) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 13745036271623) (lf 3440925) (lf 13745036271623) (lf 13745036271623)) (node (lf 99517413531813) (lf 954870336271843392) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893181639) (lf 9371810767442782191646) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 14966833214) (lf 15906676933) (lf 15906676933))) (node (node (lf 774698310208405636) (lf 3391829) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292645) (lf 900814493138354192) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929432590) (lf 105565196386356) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1639378441399517284) (lf 747685509006147604) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7674638256168252850312) (lf 89619861569552) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12953460905) (lf 954857689203769368) (lf 12953460905) (lf 12953460905)) (node (lf 974919) (lf 9371900858127027437632) (lf 974919) (lf 974919)) (node (lf 1085498367919587536) (lf 130854501482606) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 119307817394313) (lf 927831144039825438) (lf 119307817394313) (lf 119307817394313)) (node (lf 4362543145) (lf 14227767324) (lf 4362543145) (lf 4362543145)) (node (lf 8389369885) (lf 127557510103144) (lf 8389369885) (lf 8389369885)) (node (lf 1144052860663513322) (lf 104465416306736) (lf 1144052860663513322) (lf 1144052860663513322))))) (node (node (node (node (lf 1597575) (lf 14093884496544365527102) (lf 13154877508) (lf 1597575)) (node (lf 1279072873654419468) (lf 116561320181844) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 17114341567) (lf 1080980466318344220) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457315920) (lf 116011094556710) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 84122371432581) (lf 3195179) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833174565) (lf 1144037461594194016) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035271) (lf 9371756729744811786280) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 792721504474628104) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13892706443) (lf 3162467) (lf 13892706443) (lf 13892706443)) (node (lf 8707655931444491223180) (lf 138548129792016) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101206735) (lf 9298167918430513791028) (lf 15101206735) (lf 15101206735)) (node (lf 69826572574823) (lf 97866467393556) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46731190509573) (lf 810737553325326360) (lf 46731190509573) (lf 46731190509573)) (node (lf 133052988022946) (lf 9298023787849274884120) (lf 133052988022946) (lf 133052988022946)) (node (lf 6510288981) (lf 950349690455752712) (lf 6510288981) (lf 6510288981)) (node (lf 13724936101521842143284) (lf 8560081973902582349860) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 4630814725) (lf 3326211) (lf 4630814725) (lf 4630814725)) (node (lf 106113677910169) (lf 12885450816) (lf 106113677910169) (lf 106113677910169)) (node (lf 869299194305052832) (lf 900814494077878302) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1990885) (lf 1044951123972915250) (lf 1990885) (lf 1990885))) (node (node (lf 2885787659) (lf 3506487) (lf 2885787659) (lf 2885787659)) (node (lf 57728186064937) (lf 756683904920027152) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302214667) (lf 9371900844932887904296) (lf 5302214667) (lf 5302214667)) (node (lf 16175145189) (lf 8560081958509419560968) (lf 16175145189) (lf 16175145189))) (node (node (lf 44533509398537) (lf 3244399) (lf 44533509398537) (lf 44533509398537)) (node (lf 16040419495) (lf 10200776728) (lf 16040419495) (lf 16040419495)) (node (lf 123709085524113) (lf 138551887888456) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203773452495) (lf 855774099891798052) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1677910035) (lf 13087637532) (lf 1677910035) (lf 1677910035)) (node (lf 103915996995733) (lf 900806791724777500) (lf 103915996995733) (lf 103915996995733)) (node (lf 761931) (lf 116009215311886) (lf 761931) (lf 761931)) (node (lf 8523800691) (lf 7674638259462424887334) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 4764852231) (lf 3293455) (lf 4764852231) (lf 4764852231)) (node (lf 319523) (lf 16107724912) (lf 319523) (lf 319523)) (node (lf 14295834821) (lf 113260301500446) (lf 14295834821) (lf 14295834821)) (node (lf 7047258149) (lf 116011631607876) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887580933094851559428) (lf 3375433) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1044928033423917192) (lf 7600770206279531741200) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 990906280788394124) (lf 954873083708735560) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16846266603) (lf 96766418878476) (lf 16846266603) (lf 16846266603))) (node (node (lf 97316510998665) (lf 3416479) (lf 97316510998665) (lf 97316510998665)) (node (lf 62125695639569) (lf 8855148807692109463576) (lf 62125695639569) (lf 62125695639569)) (node (lf 134705007206549) (lf 139654889193596) (lf 134705007206549) (lf 134705007206549)) (node (lf 13577312605488510992464) (lf 11812470832) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 31337759285257) (lf 139651063988252) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825623063) (lf 113261241024540) (lf 3825623063) (lf 3825623063)) (node (lf 1728715) (lf 1071972719723921428) (lf 1728715) (lf 1728715)) (node (lf 16376463576) (lf 1044931877552980016) (lf 16376463576) (lf 16376463576)))) (node (node (node (lf 22541666230281) (lf 3408159) (lf 22541666230281) (lf 22541666230281)) (node (lf 125906229469349) (lf 1135014321366990912) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893165191) (lf 9371846796239801221150) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 1099005866588143720) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789811215) (lf 3359063) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915460059301) (lf 1135001673762045968) (lf 103915460059301) (lf 103915460059301)) (node (lf 8191291231262545068174) (lf 123157382692916) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980484331) (lf 936836693356052500) (lf 16980484331) (lf 16980484331))) (node (node (lf 10134659219) (lf 94568939913232) (lf 10134659219) (lf 10134659219)) (node (lf 16174817457) (lf 7379508360984463310872) (lf 16174817457) (lf 16174817457)) (node (lf 1777875) (lf 9298239982621621616704) (lf 1777875) (lf 1777875)) (node (lf 1085498367650955440) (lf 12751994942) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 972861642219094152) (lf 1080953531370700830) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953542169) (lf 17046683676) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810645) (lf 1826976) (lf 1810645) (lf 1810645)) (node (lf 1711436586065756252) (lf 11945836594) (lf 1711436586065756252) (lf 1711436586065756252)))))) (node (node (node (node (node (lf 155655) (lf 139104664527037) (lf 114361826410552) (lf 155655)) (node (lf 1946378259) (lf 11275624488) (lf 1946378259) (lf 1946378259)) (node (lf 139100905971885) (lf 1080969471201902620) (lf 139100905971885) (lf 139100905971885)) (node (lf 1040479) (lf 950363985986175012) (lf 1040479) (lf 1040479))) (node (node (lf 79791760533807327459983364) (lf 3178789) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412490009117514285188) (lf 1080977171206242382) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120437257) (lf 9298167906335885885470) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 1099009165123027054) (lf 7449927719) (lf 7449927719))) (node (node (lf 87420906365067) (lf 3539287) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915728511141) (lf 7600869285471334072336) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750412361) (lf 8265006135112823734324) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823917) (lf 738671706507608084) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1220629) (lf 864780748316999696) (lf 1220629) (lf 1220629)) (node (lf 106114751766673) (lf 109961363914776) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728711) (lf 8855446078252865290324) (lf 1728711) (lf 1728711)) (node (lf 16577880243) (lf 15570567272) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1597587) (lf 1148555360443547838) (lf 16376103028) (lf 1597587)) (node (lf 10551960982613777367054) (lf 12080930868) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356228145) (lf 1135039055815114780) (lf 35738356228145) (lf 35738356228145)) (node (lf 843877) (lf 14161362986) (lf 843877) (lf 843877))) (node (node (lf 110511187435657) (lf 3178801) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727649128487) (lf 5829855753602429288464) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595131529) (lf 131952670539816) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040680) (lf 6125057697579801018376) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7600770206283894702214) (lf 3178857) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819243179) (lf 8855301925681393827856) (lf 12819243179) (lf 12819243179)) (node (lf 114912858284177) (lf 109964048269376) (lf 114912858284177) (lf 114912858284177)) (node (lf 13503584177088541573222) (lf 1044938477575929876) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 117110136283283) (lf 878307490654584856) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638579237) (lf 8855446045267516456984) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973286937) (lf 1004407179635572744) (lf 5973286937) (lf 5973286937)) (node (lf 139104664576181) (lf 103365099323428) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 10000375941) (lf 3211529) (lf 10000375941) (lf 10000375941)) (node (lf 106113677861009) (lf 13825761358) (lf 106113677861009) (lf 106113677861009)) (node (lf 565315) (lf 98966650126366) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 116011227922488) (lf 1892547) (lf 1892547))) (node (node (lf 10403029131) (lf 3473729) (lf 10403029131) (lf 10403029131)) (node (lf 128104447402149) (lf 900799095143366672) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893197963) (lf 1080962878159061044) (lf 13893197963) (lf 13893197963)) (node (lf 128108474212521) (lf 12617580552) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 79724190736521) (lf 3457393) (lf 79724190736521) (lf 79724190736521)) (node (lf 16040583335) (lf 1008889885857382424) (lf 16040583335) (lf 16040583335)) (node (lf 679955) (lf 138552290541646) (lf 679955) (lf 679955)) (node (lf 1974385) (lf 1044926383753330726) (lf 1974385) (lf 1974385))) (node (node (lf 188435) (lf 1597468) (lf 188435) (lf 188435)) (node (lf 103915996881045) (lf 810740295393411100) (lf 103915996881045) (lf 103915996881045)) (node (lf 679963) (lf 14161133582) (lf 679963) (lf 679963)) (node (lf 2023667) (lf 11140530214) (lf 2023667) (lf 2023667)))) (node (node (node (lf 13355786375) (lf 3375385) (lf 13355786375) (lf 13355786375)) (node (lf 1400995) (lf 17046683683) (lf 1400995) (lf 1400995)) (node (lf 15369674949) (lf 139648580960286) (lf 15369674949) (lf 15369674949)) (node (lf 7852564517) (lf 134154580099188) (lf 7852564517) (lf 7852564517))) (node (node (lf 95117487743115) (lf 3359055) (lf 95117487743115) (lf 95117487743115)) (node (lf 163834346430498) (lf 6641584550441164013584) (lf 163834346430498) (lf 163834346430498)) (node (lf 1695823) (lf 1080977171810222158) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 6494001589552452780046) (lf 16040943787) (lf 16040943787))) (node (node (lf 97317584773257) (lf 3383707) (lf 97317584773257) (lf 97317584773257)) (node (lf 1369155863667154960) (lf 7084306412609045069848) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 9002984002601856041108) (lf 9371846814931498893376) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107217) (lf 104464342564920) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10330573028832560988168) (lf 878300893987373086) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4228177943) (lf 864790088797028380) (lf 4228177943) (lf 4228177943)) (node (lf 2056347) (lf 116010423418930) (lf 2056347) (lf 2056347)) (node (lf 8523833459) (lf 936852088397889584) (lf 8523833459) (lf 8523833459))))) (node (node (node (node (lf 1138821) (lf 1139548161054572732) (lf 15570108472) (lf 1138821)) (node (lf 10671579283) (lf 1008898686447255592) (lf 10671579283) (lf 10671579283)) (node (lf 138551150149804) (lf 1080973869248479260) (lf 138551150149804) (lf 138551150149804)) (node (lf 2089183) (lf 1062965521542905892) (lf 2089183) (lf 2089183))) (node (node (lf 79791760605869320014209028) (lf 3326245) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 10847144904496058220550) (lf 1080980471888609364) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754527527676485877828) (lf 9372080983420424912926) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577798375) (lf 76974940848136) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956871) (lf 3375457) (lf 9731956871) (lf 9731956871)) (node (lf 130304812916909) (lf 9371756716550672252944) (lf 130304812916909) (lf 130304812916909)) (node (lf 53331750412305) (lf 8855337974269622157364) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980484325) (lf 93468420816916) (lf 16980484325) (lf 16980484325))) (node (node (lf 46731190509587) (lf 1135014318145765392) (lf 46731190509587) (lf 46731190509587)) (node (lf 132503030800529) (lf 131951596797976) (lf 132503030800529) (lf 132503030800529)) (node (lf 2023647) (lf 9372026969911710318676) (lf 2023647) (lf 2023647)) (node (lf 68727329415221) (lf 16375873652) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 2483101701) (lf 3162371) (lf 130857722298476) (lf 2483101701)) (node (lf 105014166282383) (lf 1008913530995081268) (lf 105014166282383) (lf 105014166282383)) (node (lf 175926223028272) (lf 92369580261406) (lf 175926223028272) (lf 175926223028272)) (node (lf 942183) (lf 1004417077924724784) (lf 942183) (lf 942183))) (node (node (lf 7379382255801213173892) (lf 3326257) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31339370061861) (lf 83572547584016) (lf 31339370061861) (lf 31339370061861)) (node (lf 7969930299079227113608) (lf 7822284270745919422504) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282160193960214593576) (lf 90169080578056) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 44531361898509) (lf 3342697) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879637135) (lf 9298086833846011674640) (lf 11879637135) (lf 11879637135)) (node (lf 15101206729) (lf 131954281152576) (lf 15101206729) (lf 15101206729)) (node (lf 140203907735783) (lf 114359142055956) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117110136283269) (lf 1080953530968047640) (lf 117110136283269) (lf 117110136283269)) (node (lf 64324987412517) (lf 9372026936926361485336) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564368537) (lf 1071972718918615048) (lf 14564368537) (lf 14564368537)) (node (lf 16443547861) (lf 12617809956) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13221666949) (lf 3178765) (lf 13221666949) (lf 13221666949)) (node (lf 864779649745617040) (lf 14227767363) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1630403) (lf 7822230222052832739358) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 127557509644344) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 3178821) (lf 11476787339) (lf 11476787339)) (node (lf 97318121808009) (lf 1134986279256293392) (lf 97318121808009) (lf 97318121808009)) (node (lf 15906463885) (lf 13825835086) (lf 15906463885) (lf 15906463885)) (node (lf 15638012073) (lf 130851011411976) (lf 15638012073) (lf 15638012073))) (node (node (lf 88520417992841) (lf 3277173) (lf 88520417992841) (lf 88520417992841)) (node (lf 1071961176731369638) (lf 6198817661073102192664) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1728659) (lf 138552693194836) (lf 1728659) (lf 1728659)) (node (lf 62129856913489) (lf 96767761121328) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268893331) (lf 116561319460892) (lf 10268893331) (lf 10268893331)) (node (lf 846776247694688404) (lf 1008898681950502940) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 104576584825608356753915930) (lf 950350790772703252) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783975) (lf 130853024677926) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13356032135) (lf 3522841) (lf 13356032135) (lf 13356032135)) (node (lf 10773348921001831055364) (lf 900825489529700416) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5302198343) (lf 8265006123018195828766) (lf 5302198343) (lf 5302198343)) (node (lf 15638241477) (lf 1827004) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731940485) (lf 3490127) (lf 9731940485) (lf 9731940485)) (node (lf 15772000427) (lf 8855193839290336739344) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644900102929465414) (lf 1144030865128407124) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930667) (lf 12617629710) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7674566190327676371080) (lf 3506559) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12953460909) (lf 9371702677753190219800) (lf 12953460909) (lf 12953460909)) (node (lf 680007) (lf 8265096213702441074752) (lf 680007) (lf 680007)) (node (lf 132507057856721) (lf 104466222415934) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 88520954929289) (lf 13087522846) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362543157) (lf 12885426204) (lf 4362543157) (lf 4362543157)) (node (lf 6510321693) (lf 116011631378500) (lf 6510321693) (lf 6510321693)) (node (lf 16980599019) (lf 8560145030894435418160) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1138823) (lf 2089087) (lf 936853188714823742) (lf 1138823)) (node (lf 10478164980977407000588) (lf 1597612) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823350956063) (lf 1135020364117164060) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944728738600517712) (lf 14966620196) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92919001325703) (lf 3309863) (lf 92919001325703) (lf 92919001325703)) (node (lf 1035920284480454790) (lf 1080987068958376032) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135754527527676485861384) (lf 8264952085320225423400) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 7674512142180183867400) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892722831) (lf 3490145) (lf 13892722831) (lf 13892722831)) (node (lf 130303739076749) (lf 116557896908816) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843385361) (lf 8855364995867386429492) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298240007368016167084) (lf 96766955749396) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 46730922074117) (lf 878294296514854936) (lf 46730922074117) (lf 46730922074117)) (node (lf 11289920812058490978322) (lf 7822284261949826400280) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 2023575) (lf 950337595827666952) (lf 2023575) (lf 2023575)) (node (lf 68727329169461) (lf 91270471270436) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 8191210140627843072142) (lf 1144021519816441908) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691421857) (lf 9297915704756752678942) (lf 106115691421857) (lf 106115691421857)) (node (lf 106994141370981130044981282) (lf 116011094655026) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793767399556) (lf 3277107) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 57728185999397) (lf 9297843639466133225488) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443753096) (lf 8855337967672552390696) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257865) (lf 91268592222216) (lf 15638257865) (lf 15638257865))) (node (node (lf 26939175837705) (lf 3309933) (lf 26939175837705) (lf 26939175837705)) (node (lf 16040468623) (lf 756688302966538264) (lf 16040468623) (lf 16040468623)) (node (lf 15101206673) (lf 116561655005256) (lf 15101206673) (lf 15101206673)) (node (lf 16175194319) (lf 792723705108496420) (lf 16175194319) (lf 16175194319))) (node (node (lf 954862087049461892) (lf 89620801110044) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64325255864341) (lf 810734797835190300) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777865) (lf 116011094343692) (lf 1777865) (lf 1777865)) (node (lf 139104664330421) (lf 134151425392676) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1006706695) (lf 3326221) (lf 1006706695) (lf 1006706695)) (node (lf 8265006124671624741008) (lf 15033172035) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 11953940559313576148996) (lf 9371756724247253647390) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315726437) (lf 1826872) (lf 7315726437) (lf 7315726437))) (node (node (lf 15944059559947) (lf 3293509) (lf 15944059559947) (lf 15944059559947)) (node (lf 792726454291169416) (lf 86871082516496) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15906513037) (lf 16912842876) (lf 15906513037) (lf 15906513037)) (node (lf 7315742763) (lf 81373255860236) (lf 7315742763) (lf 7315742763))) (node (node (lf 114909770817679) (lf 3219847) (lf 114909770817679) (lf 114909770817679)) (node (lf 1450033) (lf 7379409281792660979736) (lf 1450033) (lf 1450033)) (node (lf 102762089264516544363790356) (lf 139653010145376) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695729) (lf 1062946279820984368) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671546503) (lf 131954482479132) (lf 10671546503) (lf 10671546503)) (node (lf 1098981675319459988) (lf 98967589650460) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1810587) (lf 950363984912433172) (lf 1810587) (lf 1810587)) (node (lf 16510779608) (lf 97868346441776) (lf 16510779608) (lf 16510779608)))) (node (node (node (lf 22541666164743) (lf 3490077) (lf 22541666164743) (lf 22541666164743)) (node (lf 95119098552453) (lf 1008913531800387648) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503794375) (lf 7600959365160463040542) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 1099000917779185732) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171471) (lf 3424597) (lf 1171471) (lf 1171471)) (node (lf 103915728511147) (lf 927836090902626320) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364644899552838074382) (lf 109963242962996) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091627) (lf 801728704534691860) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7674638256168252833928) (lf 107212047613968) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879653521) (lf 1008900884732313624) (lf 11879653521) (lf 11879653521)) (node (lf 581655) (lf 8855446067257749012544) (lf 581655) (lf 581655)) (node (lf 1085498367919587504) (lf 1540256) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 720660063086346376) (lf 954870333990141982) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362543129) (lf 15033171996) (lf 4362543129) (lf 4362543129)) (node (lf 15101305045) (lf 129756533358700) (lf 15101305045) (lf 15101305045)) (node (lf 2072701) (lf 130853695766576) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1204363) (lf 14093884494345342271550) (lf 13960183888) (lf 1204363)) (node (lf 1302559) (lf 123158389948512) (lf 1302559) (lf 1302559)) (node (lf 140200686117023) (lf 1144030862041055260) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013431976714764496) (lf 950363986120392742) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 92918464454789) (lf 3244331) (lf 92918464454789) (lf 92918464454789)) (node (lf 22542605918217) (lf 1144037463741677664) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147913) (lf 105564391079976) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 87970057486344) (lf 1908841) (lf 1908841))) (node (node (lf 10671480967) (lf 3195235) (lf 10671480967) (lf 10671480967)) (node (lf 8707709976289488486540) (lf 139647641436176) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16174948559) (lf 9371954894725486215220) (lf 16174948559) (lf 16174948559)) (node (lf 62129856897103) (lf 103364025581588) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 46732801187861) (lf 10200834072) (lf 46732801187861) (lf 46732801187861)) (node (lf 1089970077883973778) (lf 8265042148516679974936) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 5973385289) (lf 950350789967396872) (lf 5973385289) (lf 5973385289)) (node (lf 16980549875) (lf 96768029491236) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9463472261) (lf 9463472261)) (node (lf 123705863954585) (lf 13087801408) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115624304816) (lf 927836091842150430) (lf 106115624304816) (lf 106115624304816)) (node (lf 1876163) (lf 1071972721737187378) (lf 1876163) (lf 1876163))) (node (node (lf 5033271307) (lf 3350935) (lf 5033271307) (lf 5033271307)) (node (lf 57727649128457) (lf 94567663894544) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695947) (lf 8855446054063609479208) (lf 1695947) (lf 1695947)) (node (lf 132506789388489) (lf 96766150443016) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10035389073414974177288) (lf 3285391) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12819193999) (lf 864774695634042904) (lf 12819193999) (lf 12819193999)) (node (lf 132505178546321) (lf 139651399532616) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114718439) (lf 1044925284241702948) (lf 17114718439) (lf 17114718439))) (node (node (lf 2080579607) (lf 98966985670684) (lf 2080579607) (lf 2080579607)) (node (lf 134702859460787) (lf 927828389891653660) (lf 134702859460787) (lf 134702859460787)) (node (lf 1007709) (lf 950349690858405902) (lf 1007709) (lf 1007709)) (node (lf 974963) (lf 8560081975002093977638) (lf 974963) (lf 974963)))) (node (node (node (lf 4765048839) (lf 3457297) (lf 4765048839) (lf 4765048839)) (node (lf 352291) (lf 16912449571) (lf 352291) (lf 352291)) (node (lf 15369576645) (lf 116558836432926) (lf 15369576645) (lf 15369576645)) (node (lf 7852630117) (lf 116012436914256) (lf 7852630117) (lf 7852630117))) (node (node (lf 1206973497100812292) (lf 3408201) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1044931881915957384) (lf 8264852992934283558928) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1062963874826322060) (lf 1080973873275338824) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 15906726091) (lf 12617613324) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697043081) (lf 3441021) (lf 114908697043081) (lf 114908697043081)) (node (lf 62126769446929) (lf 9297870665461944008728) (lf 62126769446929) (lf 62126769446929)) (node (lf 134704470204565) (lf 7822320312737077985344) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312605488510795824) (lf 103366039699506) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 48932092846089) (lf 94568940027934) (lf 48932092846089) (lf 48932092846089)) (node (lf 4228325415) (lf 116559775957020) (lf 4228325415) (lf 4228325415)) (node (lf 2056403) (lf 1098994317488193556) (lf 2056403) (lf 2056403)) (node (lf 2056315) (lf 1098975073886732336) (lf 2056315) (lf 2056315)))) (node (node (node (lf 40133852274697) (lf 3440927) (lf 40133852274697) (lf 40133852274697)) (node (lf 99517413499013) (lf 1080973872671359048) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486430125394151096454) (lf 8855364983772758523934) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041038983332) (lf 15570985064) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 43432789794823) (lf 3408215) (lf 43432789794823) (lf 43432789794823)) (node (lf 95119232770189) (lf 1144008873016803344) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297806) (lf 131953475846196) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127639725) (lf 1098966279941685268) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10403094675) (lf 107213927612432) (lf 10403094675) (lf 10403094675)) (node (lf 16174686353) (lf 8264952076524132401176) (lf 16174686353) (lf 16174686353)) (node (lf 1827033) (lf 9372026958916594040896) (lf 1827033) (lf 1827033)) (node (lf 1085497268139327664) (lf 13154648132) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 972865490711134344) (lf 1080971123556745246) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 35737953443865) (lf 900825483422728220) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980353237) (lf 950350791846445092) (lf 16980353237) (lf 16980353237)) (node (lf 1711436586065690716) (lf 12617924658) (lf 1711436586065690716) (lf 1711436586065690716)))))))
set_option maxRecDepth 524288 in
private def p36412 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x256c3ff51938fc2447a8c8c57b10ce259c47e518f918223244b3891910f6245c11185c10c3143868708222a23f105488f912aa1bb43744b2518d918210aa7c0c5151f0145ce30385ef22e5462e307841f0466179c4135149a29221ea8c4c7f30fe219528c3c54d0fe21e228c2c96710f61c428c1c5490bfa15928c0c5490ac9158622e8560a2ff148425f84dca2fb17b430188c1121e2564217861b0eb21ffa8bdc0d5043545e62a48560a2ef246448b517583020e6a8b9c5a5228218628b8c1c303c945be10c916da1d221a28b5c205037e43541115043a08607928b4c411085d459e30784210e6a20aa05bc1d708f2166205ac0b5001a02da87ac6bd21e9459643d896722c7230421747dd8d1a19ac3ee51618ada18628afcfff1f5e0e9c804515d8f421ebc8adc73b0e7e19528acc7a30f6219528abc735104945463e4860f0f3e1ea43f59150a2ab065487ec54521f9454e33687b8a2a320948a7c72b0e5e19528a6c6032076243c4b3887b2071452e2dd81faa207181c881514992ce243a881c619121e259c43d89652205442e303910aa28f17d488d51058bea4412891c60b224545161088107046144262d085452211450e81d9141885a44fe48b8919119144a62f59128a27b16dc36487daa277243c89cc96712c944de364877ea26b1f8481d890f2267259c4b29126a26304ac10b512f8c021c24408512d8fc244ae30387c3082a206a894c1992219449e30387c30832206a882c417220944962d28618a24716b42fb8622a243206c88fc96512ce2304216511d882e1824885c5ed21b2442c4ad856b12ba244430c511b8f86105488550ff8c1643fa88cc4750969445e4ae895a92bf257c47b8558a22b23e448c89610ff923d62fc862291bf23d44ae88dea2271ff4829903aa1f716ec87d48f792a623da888c5f3221b1514886510f881a1eb4204510d8b3a156482b903aa217181c3f090d91036256c4ae8968a21315640f2910791ea257443451058c0e1f8486c895b12ba21f44b49103844615e440d510191ea257443e50ff8b66439a87ec55911ee254c43a8218a1f708f40e881faa1f31a3441250f78ffa1864829d05312b543d63e4860f0d6219543f9872b104943ce2a487af0dca1952878c5cd0ff943be3c587fca1db1e7c3d486549107246444150eba0aa0862874c95d10e5439e2fd8622a1cb165c3eb50e388261c44870c42d21bf21ec86ec9671181436e30787c9104d43663f087fca1af081438890d58432434e43d896710e141b6305906ca1a31f24867c7b3219b16b43eb50cb842208ca137c03d04dd22462fe845d0ac51a6e044889112aa211234cc69b0d321662037c2650d3601ba864c86f110d431e12d86dea18b052c07a50c38dc2032418282f2a0df0d848378888878b09a41e250c18db20ba21e2c181078a0e82174c0c105d142fe2fb8564a17b16dc36787d888b7111c22d50bba106221a46bc90d11ad42e684788868deb1b5c37a50b788f200a285ac0bd01c542ce223855308b140ce1349032a16302ec09680daa15f19b436850ad89321b423eec7650da101be03782968fab1f542c187dc92572544495485192ae2142855c601101d42a644f883720d520be417800aa14f04b41b050a591222554851c8a706c120ce419800aa14319dc38b509f8d0642763a886a6a137254449a5099a1120da284bc4470cca154c22d48b184c601341e3828a90df2554458484383ce2056421886e901b20342ea8814929f01bc2cc493f8d1a1b423cdc44708b61e6c46ac8d5127e253a84ad06f1265424e131804906260a0a418c6d704be20c244dc89b12aa233a848c85120df255c4544831817a20c249cc26320dd20c637989311062226c174483f907e24e2847c9551121423613180510cfa0a2244ac9310de520de41b8894924b18dc41f89248dbf1b5c17346dd8dba1b7c2f4508b86c642264488955114d41d61319074916f224c44ec957113920e641c88b6a10f420c4275085889a014433e846aa107255444d48b392ae22ca272c055052d137e27285d309bd420649b8855921a215283fc85320fb2544469507b84c6014433e8286a0f324d4445c95111151ba6331803904e5034637480d105e541de0c083a18f0a0e8283ac67b0f0a0e84008828a924320dc4908636a0e71bcc838c89b12aa24c2837c39b073a004431e828aa0db17dc2d48620a0d7097c02d828ea0d3259c43d506780b21a1414748e39292238a756c2a705363ab2832c60b0b66188a831c60b0a3a12fc27e50618c1a4122252c0c905f203d224cc4a50932166282fc6e50e8941763878239096f084401444b1896e160425846e58dca1b8c2f4505b8b7207f282cc5b903fd415e48886af92ba23d2356c6af0c4e1ab282ac87320a7257448850518f961f1c3f7865491df098c13282dc90832104477504f88423542826c1ad03f915ce2bc85731035412e3068475097e146c27e504988ea1402823c60b0a5e17e430f5045897e136a821c87b12ce219a820c5bb03fd40fe40d8201910624644b741f7840216140fb503d8d061b64394470f83aa083c11c46fd8dfa1c3c32a47118c12081481e46ff8dfe1c4432a503d882640e281dc6030b3a17ac30c50398396088a81bc6030a32169430e40cb8b4a1852063c0c7019617a281ac64f0c760134145503383020e7a818c25b04dd) (ReplayFast.packedGroup 6 0x79c8ce80caa55312fc27052a79086246a952c5b70d921f4a87cc16901691f3e3e790f8a547183423a8598a54311b428986a5092945163089144a53f0fe40e1910892bf1e5c4af50478b6e411a94ec60b0b6e14ec312529b832a486e30183f92435426e37988d3a136234a94cc5970fb5256e3cb895aa52f08148cb495f8a8a17d44af48f58c1623d294ac78b0fa946fe30591bea527081410c52918ce21b42947c7e1251317d43fe50f78c0643da4afc7fd033e257a8d7c7c90fae1f6c3d190f4a24b180c892513f820e0434014495b8bea43f230cc6030c31245e4ae895b0ff921ae43589170b66334a887c537049d233630481bf044521ae887886b119a332c64887eb21b610441fa860319aa2dc41ad913ea357141c92a510f8b76245a511c263235d245e43587eb21b6183c3e48825066a332c648910f122e0d6c7f54917919a21ac5108a230fd6183c3e488250e761cfc87687d690d7332c64889172512332c48b8c91119a4a3c66a8b7119a60d6c1ff860b0bf6187c21988c512a621ac8d581e100fa020c579853d19994a3e3018cd516e20d6c1ff920b2249439e0c39180922f16ec66588cd122e324466a8cd919a60d6c30590e724c6092461d8393082e108c7fa528da1ba10aa48bc5bb199632441fa8916a4271fbc3f68654922f332c4668c91251a33541ad84331192246448b903b24263342946cccb119a32442f7860319aa33341ad920b0c294a2e2eb85e7102523366658c91119a16ec944c5ad0b6616dc9448cd291c3254c4705233a4661f52944d28907fe2dc2944c60316e233346688083032a449493bd19d03c1233693b88cca21f443c3eb52858caa43b43e387d2a37b1c0c94248cd919a332c64886c924e2102466183fb2011233666588cd192246f43018b71199a0ffc04191251226254c43581e12357061c0ca91ab19a123366488ccb119a46f68de8cd2919b17bc3018cd9199a168c30c8917123223241fa8a17142a10b4219841706b230ec93e8af290f3233443c528781062bd2942c6f70ca94a0e1029038a0931cdc82452818fd6455a4b2c9670c0e259440d527f8c16439a8abc60f22ad49f629c926a916b254445a527b8b6646f293cc7ad0fad49de3f592758c1e1f248ab4fbd8b761f5a716ce2d1f7a01bc2cc5103a20615b42b5903ea4e7181c30a890f12ce25943e1881aa4e31eb43ea526f8e122032936c7ad243a1f5c3ea87c70c0246ea935c23b03a218441bf811302ea08c4048809d24d3083c25b45658b5e1592933c6110bae108411950498c224122932c0ef0051412609290488aaf15142ab52638c2217ec2da823f0c4523e647c886aa4c3182c311861f0a82093a92fc5f324bb06548845185882646128dec5fb0c1646f28c2d185231947ce30491f2a4b743a4461525992861d8292bc5f3240d49562378494a4a7061c928c5ad2355493e209923ea49b0fd41ad8430a497098c1e852498fb61a442cc52478f921f5a922c19f0431490e8f781fca45b0f4491683d2a1fb067c87e483b8016243441d524187ea10c291fc5ef040a469e30491a68acb1edc2b2523d8cd6195291dc1bf03c948e620b842ca46f029c29f8174a46b461448752338eca203281cc609083240e2918c2c11d5d48be2a281870ab121ce488895d10e6086a916c04d050d485e471886c91f3254c90b48e7923223e2430c8cd10c107a64b388e683c307a42b681e0a447183c911522b8b9a16fc10c522983ca489e8cd88c4a35715248d552258ada15ac1f545618a921582448c5491121488e39a8828928f25244a350e58b0a4392910c601243f1c24405521d8f961ac43e9521b8386467a90cc6011015485e4628432a42b061c1018218a42715243d585ff0ac148463d6920f901a483c3eb51ab8f5646aa8e9c5a123a515962a485ff0ac948360e88611047608c40ff81fb020e483289fd13f2249483e38186f7233148360d191e8a417245c48c88c9086548261ac8432a40f065410c50e18c124382902c5490ac9480e88b88c2a40317d40c991b922da079281fc607207d44863039120a3ff06bc0d38028a3fb0df421f51fb897e17a28e6c6030bda1f848e651f990ee24644b051f7837e442281fd03f044547d62d781faa3e7088c86fd0df086147c686e842ea3df061c10c51ed8b5e460a8f5c0a720b147a604e80910051479e1c884449173259c45c51e58e7647828f1c46f11fb259c47e857aa3c31f343e78654a27f44fc21851df8b9a449a8eec60b0a7616c430f48cb919a232a8edc96d11db252447651d98e1214e427051d780fe079a8eac35f0865474e0ca81e4a32f182420c9196a3a3100c22251cf8e421d728e6c81b227618622b2c1ad0ac9472e1db81e28c2b168c2898614a393045482551c78d261b428e2c51500fe3b2a8e1c0c7005147063f09126a37f17e48dec5350c3d46ee35e91b10ca946e60c98218a36f070c0f151b58c1616cc47a51b380fe078a8d8c6f70fde202a8d7c6710509465e3f09197207146b62d185150c2d46ae2ff8564a353259c4b2912aa24b17bc89251618226096243dc8c11192259c48c887b122e458411150bf8a9242fa8d3d125037e246c1118885919a22128d2c5f90a6e18828d1c5e7101d46861f488bb92a622ea8cfc5ef0b4a44940f2919d9226466e4a9886aa3331f2c3e38654a32f0804893519592ba)) (q (ReplayFast.packedGroup 6 0x484c40553a392224e86874911725bd4e7e8bb861aa73b025c0e9936ea7371ccc41253998e1214e43bf53978b2e07ea9cac6cb24e14e4e33c846aa72316ec9c7c6cb0fb54ba69748558a71b08e49c5c119023e00a29c4c0f725df147c25f92eea5334a649b750458a3e411244ac63711294e1e3e487daa70b0a440385383a292185a9c0c0a503ed4dfe3f5937d8f9220929bdc0a503fd4de61018238a6ef16042ca81fca6eb1f0c971505d8e4241729b9c6c50ca94dc625f8502a6df16ec0fe536d8b2e07fa9b5c8ed12294da60e881fea6cf15dc27853658e4213d4279857726c7172c110536188a6155a9afc411104d4d7689c81e90fc21c8440c857509e94d6e38c882ca6b31cfc39d90eca6af43a410b53558b26140a9a9c7191031218e30381c30f86218c4b78818a6a313bc8ed8818a69f43cc170534d837e03f40f188eba33623aa9a5c59704654d2636587d4a68f11bc07e934711d54b2e9658558a68f238424a534591c212429a1c5f103321e5c2ac53418f5645e299fc57703cd4cf62f184e2a6770354271533981ee08e299bd30f23a54cd603080aea66702bc998c01903614cbe4b581c311b54cb64768880a657484c2f4522f8f1648ba994c7e110314c9e3878028a64b164c3ed532389821952990c4c109b54c7e2e48818a63b173440d51dfa0d244e481cd1df20714c6e2bd88e309294c663c59180a32346440f153178daa195c35493158de6242c4945313808202ba988c01f03614c3e40a897091bf125c46f855491d721fc4758eaca5eb11b4831512788324bd4893530d8aee1242873c78b21cd4c2e23a84fca6134874983d213101d4c1626184dca60711bc27853018d4e240c49452ff8ce61f6297ec6730e2d4bee26085e8a5f317ec97952f78b66469297ac96f1106089a979c5b30c3d4bc60df820504414bbe39b84fea5db17bc30c820525d7243c8348220a55702a42db86cf25554ba635789110c31252e2ab86af1222185a420c4ef0eba21044a552e782fe08c2972c1d500514b8e3f0881aa5c3179428152dfa4561ff296ec11302d94b6e2109186a5b3169430e52b98b6e1b3c95c84b2a5af01cc0f152d58d3e1f628dbc5a5236d4b4e25f84faa5a316cc31252cf8b9613c282bc61720ae15620c2c1d503094b3641d8904a597441c0f152c9829e027c4a052c7915a0d82962c6e705e54b0696081e6a587014433e828aa583466c489861ca57f1fac41252bda1d224ca95dc5ef25694ae62c987d8a55b1f64229869f091d46e68aa80dea36f4ad4489919b236d132e26585e8a35b172c10c519f8b66463e2fc861ea2d710448c35155906a214a889c88d10aa0392886c475095941de2d69076a1fb061c8c140cb87f2032a879c041008a158a033c0670b31119e2339178a0ef17dc30f50678dda1ffa82ec7c3103138be3c586ed0ff138b67178e2ca09b1e848794ead8c0a4ab24b3c5bb235d25762f990fc92af17b488949558c06467a4a9c603231d2546304916a929317cc8aa487b8c0621ea3cdc6650f35139613284e49283184482e493b8bd64432499c5f5237124be30191ac84df19a413740b78c2202da174c25d05d1248e330845a923f0a94756491d877a41da48cc2ad20cd1b7e12f86de8dd3096c374490d8b5e4132112c60904491876301861c872f09841cb428f84ba0a3a172c25f05c90b9e12f82e685d7097c1754457888e115a22cc44708b109b612d826c84e7096c13944f18c0a13c22acc5450ab115562a285548c37180c30d481b8c0e206a114c609045108863048220844f1824113481d8c0e207240cc60710312086303882089ef181427b44f58c0a13d2277c60509dd13ce30284f284e3096c138426b84b609aa431c91910c521de48c8876906b254441a486592a22192424c9511091240e4ab89029067255c41948d192ae2342444c9571111242e4ab893290bf252442f48db92a6236a480c95d120105ee4ae817a8b9f259c2e748bf917e2502484c8bf125d236645f88d890bb243442e484b921a212a31bc9550c6d20be4aa882e920f255449d485992aa216231bc91d0c6d241649186369207247c31b45cf9212173a480c90b0b9d15ee481857a91ff241c2bd48db920215ea431c9050af520f647f857a88e7236c239417b90c605ea005c83d001520d641a800a8c2b180c30a52b78396088e3048222a56b169430bc6030c2d15862d585fd0ac14ace0e88232903f181c40f47cf8c1e1f3a8d2c60b234941262929048a1971844865517584d245d284bc03b212d430612f90c0874309a41d05075878641d2145c26305150a26131828888d7113423547898a9a1e220c2c54f03090a161318284850f098c143428384c60a0a14bc265052d188e30586228c43182c310461f8c16187a2b1c5490ac5159e2a4856689fb183427e46258c16189223fc44f08fd0bce13382f289ff183427f44fb8c1a13ea280c60d0a01140e3068502905b183c41648258c1e2092414c60f10510e8e13483a2873f09a41cf439b84d20e6a1cec269073908de30882368463184411842338c2208ca11ac6110469209e30788269057183c41551878fd6436a3e6c7cd230d430e13390c281a3099c068470f8c221c3a958c69f0fa946ee3eb87d5243a1f1c8dd42398c2208e2957c4770b314ab611085cb09e14aae23a85270969032e0e185a50c06) (q (ReplayFast.packedGroup 6 0x1674a0a54a98a3a187a93fc24b24fd0a1633d8284a94f032496254a5825a04ec9c18220a94743ac30c4ffb9eda3e8e1d38f429f430ab47c84f1b9ece0e9c79e4f19803e06da782cf191e363e8c1db8f049e370ed41d98f1a9e333fec78c83b91f41528633b8284a93f011c0db421da89a40c210ac2150b820872a4ec5bd0c2d046e090811b0051526e07b81bb0461526602680510ac5525ea018618a7af14c49eb5495882248faa49c5ed0c2d524620892b68c132204476887f0c12524290bd217092d524607e846f11b6170c2785357a6ae21f2a47c5c909dd522e8bc948b23013dd637f88109ee73dcc3a88f74a91b46048bc81812917013c0d853f188324fc4941548985261a72a43c4c7005122462d58890a90b011c0258562a27f51cc89f5483a4262042a40c66b05b544fe89f947fa8e608dc11a81d7096d47868f0882aa8fb04240878028a86f0124a1b547ba312479641391e5105151e62d28618a8bf0904a2f53f38396081420c93f3044551de2c285950965044623e811109f9512e054944aa293452495a54758f864732a39c20f03aa08caa38c79712754ba62f592e8a8df1cf422b4185841e0612a36c6010e2a2042005c0d9001551ae425892ca8d3070c4aa54678bc620a2a32c721103d4b960eb92e4a8c7044c11a5461832a16841029042a8bf106ca2ec113046d4d2e9a586230b0616148c5534b8bae175420f934b28b7107c413545983263c02a2bc41b046d50ae376942aa3c718148f154558b6214f4312531b8c0a11bc98d5453832a3c0292ec5f303864972a28c205119933860cc8ce08453503c114544f883a20aa9a6c46f2699445688a8558a89b222c429544b8d9a14fc258544982fa0762a23c04d288b19ec14551f78bd647daa21c70b0635410e0df904311994d3603f934ca88316fc30c513b903e44ec30b44a9895212742cc543f8d221a3c2cc543d8bd615625cfc59d0b42167c5cf54278cda509aa1dc25f04dd50e68138fff075e3ebaa0ed41d0c2d50de33b8317051533862f88ce0a86b030417251a187020c8a771c7c3234225aa768c89d11513a467688e91026e3b8aa19c5190c354a4e2f79292a863104c0e58953085925fe4bf8cd0a85f0fcc900495583262552a16c83f0de5459e3e49166a80f106491f50458326501a5bbc709208925fe5bb897f281a3352a15c7190eed50968cd91d2a2df45bc0f1541d92ca243aa0ad14927ed06e6300870909b506d60dc801103694a1e03e9286a7df06544aa53e9a0d24a0a9ebc7090efd44c6092904aa213020c0f151018b6e1b242564ce183861e5c8844b798386255257ed0f50fa9277e2f994152075266629c817092ff3344665941d12fe2f62479c1bf040a16840ca85f32596156447988fb20d221e4898822092ff091457e897f16a226645bc9283110625bc20c87c3103e1c845b985fb0a3a4bca4cccafd12fe266c4cc8ce092ff09144bf8c3b032a17cc20c895092ff09144bf89df13c23114670c5fb19c125fe4bf81bf040a16840ca85f30b6650ac8c3942508221e2c11191010ab125fe2fd824d12fa25fc57f8ce18b664fba57ecafd16e1310e3c5891695fb091412693d70b4215142d98afd18861f842fc90470c3e30f428e8c3f0e4211bc4314afd8b4206541028afd037e465c941887f208e466c6704afda32e2bf29ebccd90b6616840ca85f3048a09343e493e927ae15629f4c8f320d230ec5798205037e088407e93e8a85717e4823861f19c6141428e807f19d211bc9a6400b81ae115c46c800aa853012407a54278cd62032a12d187086e1fac85554238d3e0d5c3b154218e32506aa0fc1250a0550766688b7796ee2dc2a0bc4f90a854d863f0895e96ef505c5bb8bd926c2334aa0dc12526e150668728238a6c3332ca0c85f3032a449448886af0ab21e2c489919b15e6070c90d895503c6324403f9361199950661208c3aa1431b84850541799a22f64a0b8b70a82706542f99412a82f334c0ca85f3224a505648890e92525504e8759124a82314a439b877ca81f4cb427a510987e64422a06c5b3237d5006a00880ca4df100c3d6926ea817147c3bd54098332501e1f981e4a80b40eca01d1df121d50063b887d4a7ff11442f453fd8e6a20aa9fdc411087d4fe60408142a7ef17ac30b53f58e6613ea9f9d14920754fc6100881ea7df1fac3e49187104a10dc92387db10221ea43cf868d27a94fb636287d4a7d71a7c3b053e9999e4f9e20e874310554f963469188a7c71ae48c453e1904e20ac92387db0fe61fc49efc68d0cda1952670c1e300fe338245ec8bd1176220c9eec96b20714f6e024828a8d8f09f416c46bb8d761b1c32a53d985220b5a9ebc78b248d4f5636d8654a7a7107441353d1a0fe115a9b1c0fd26c613ca9e7c6cf0fb54c3e98781e6a79b03f4110536180e607749b092b8a7970dd421f53c9850e1a4c0068296a78f0ac47f04b7796ee2dd42d28cea96ef16842ce8b76a78b01f4065473d91b2223a39cc73d0e7219529dac825104e1c6420893b509e94f0e108811b04614f0639087e122724d7440e80f7082208da9dfc20504454ef623f8598a77716d447a53b9833e3caa9dbc9590ff14ed6478888504493ca63cb819f1e514ece22984e2a6cf4d9c11053b1a0aa18629d7d1770c314eb60e980b0a757031407a53a988ea13ea9d3c6fd274b) (ReplayFast.packedGroup 6 0x18401f80b0811f27344e78028811b0234000808eab170f5c1e78785074556265008a0300514c2e293930aab0f045c3a18500ab0b14ac31085810b0a13f42f282308c9f192413282670c9e1d141a754d9854e5362ac1c5ef292d41160e19044a24f072c893429584ca0a52a8fc4152a3d52ce02094b2a95f1004a5750578bd6415a2a3c2b129c905ee2a3817a88e711242395105840a4412ab9c60f2ae55606201956e9d0719e474154a98bf252a2a55c1d1295555fe2d99246a68716849a1426f84b609ba491c03712452476134891c929716742f5894aa11316a4844527f8b6a49fa9a5c2452695511e1e69446a91f1c84a47881c93bf067c4ef51038fc2105c881557da2ca0892a43c50109fe11f4a43557b8496448aabcc50708de13ba486c0ab1219257e4ad85cd12bd55de3e1881aaaeb08ec0e881ff228a47a2ab9c54b089e16ec3e48598aae310748c3556f8f5a2032ab6c0a50da144563cb9114aad7445c3fc55698b5217dc8bc5567870e55962008444aac7104422155418f9253a2790c41d08853c2629995408feb1fd42f44ebd8fc2299275acf051e420e9c7844ea9859e0a1a48fcea91d7a247c7ca82b11d695586226844f0b7212caaafc81b2abb15e4111554f880a0e1c222554d802a008c07a81b98a7206e2aa3c51f0373113422881b8aa83113422780a70b7212baa95c52d2a4154a622684510c021c24271552188a2113c9fa4ebd9d523af47ce829f1f7d4406226844f220121ce2f5887327ed5466168922ca9ff0b44a7754b18b5a158aa24c1d122955056a0a8222a80709d41c082e0a6e7067c2f990d6a34f1eb4864c5bb248d131e13a83d08217042c26384fc8a4b149488650898bee158a741c55f08d539dea24817d001a06c272dc6b926e525262d089488dc71a3437186549caf16cc401c7c927c11fee3fd85bf1005392666c919719ad385e05586cf05c13826a01861a9bfb16fc2e691a69bdb1044a3a4dc581264f6250fc7310e5a19524f0c2d1050d26f63758654933726f44cd89e1247e287a6d9c05b2111246612e89189b4f43241cb415b884a183c308842302b515fe02494b082b7396c6d98425074a54a4a7f81db0afe0f1c1e595411c92382472b8dfd1cee04a46f6815b0292369c6e2802f1c2d39de33486670cc639dc26c8e829bfb553c6fe54ff884a182c30882532a8d53be3388e2b80920a1a6fece091c560ad46fe8da68aff182c2c886110afe55340fd4e57884a54aa6fec4252a3136ce6d984252a4253fa6d9cdb31bf9372685d94ee9b671094a7c8dc91b660554a908dc49b9336cc6fe8e570c161844212825502aa3722aa3d541084a551c6f64e5b884a396aaadc783072d396eaa38e5a9b6710946fe95211b65385e70b827094230f243ec4a0f9422283c8f4551d8ce25472aa0c6110c1e1094211551d85a6010c1434db9859a55026d9cdb91b6653fe73a8e579c66109c72b4e1780ae53fc4464db3884a53e409481671cde385c72b8035084a0e946d982b500ae54740428847111253baa8ec60b0c225472a7fc84b0109385e70b84250c161644308857f29fd5566425888caaaf1dc41c9555585da00a2aa9c697052d554625580b0aa9f39241578e08aa4f549c139554d84aa056c0fe42958c8e0a54014554b8d260a5aaa4c06500c20d42a91ce6f0802548caa3c60f0c2254a4aa2d51f1a65548e2009522aa87222c37448318cc220c2aa0c6932a7f019414b553d8dae0baaa8cd5191bd954ee36a86f2aa7313a481e5537808202c2a9ac12b00ae0212a99c201104154c63a88362aa5f42e4a86552d84d20a44a5b8651005154aea7c8dec9abf168c6af5529882a183c308841318cd549ea2680daaa4b17bc2d19496aa4739d4a90c60f0c22108aa8fc41918b154760ed8252aa370164a8455198c1618440b38254aa2f0304175551582620d82a89c6d905d554463a886830d51543e09e8364aa1b016ca84550b80b60a3aa84c687051d541e36c94f0aa0b1c0432a550380b61a141475501840a17bc10b54ff878e07f412954fd8fb61f5c3589158a7ef16749fb54fb8f5a204aa7cc60b0c220952a7bc7c30b3a4732a7ac849115553ce4848898a9e30304a6ed4dd06c153be01a826aa9db42ec17554eb8b6a188aa74c5bb0fb5539e01b845720fe0372a72c02f2061538e33194e120f341e437954df817a537aa70c0352061537e36c836529bb3b4417554d980b65362a6dc3652122037aa6cc68521130d94844828ea9af189c31686f2a9ab0224a69c8d91099534605e82eaa8c7106ca3154cf8b6a09248d254cd88de141c27854638482518aa65c37b048e10f2a5dc597104a0d1c4134f9987660ea47cc406380c607b4a5d53418b5a17fc9a0532b8c024caaa64c46d0e32140aa63c4a70cde011423552ff8cd64bfaa62c5a30a0e185aa61c17f019a00a2a49c5a3292553062d1861ca6d7143439094c1103215ac2ba861726d613baa60c96d12de23b48bb84ef0ad2185aa5fc5af013a06ac0fc4f89a28218627c2c6c50fb13d667c48f590eae3e12a5ec30129413e864a389149d6319d433c880c9d533aa415982a7057e3a9a754cea905720a847584ea99f423aa2a5dc041016552e61eb94b783020e8aa5ac00d003206caa59c1f1015952c633b8286a95f0e0421f50578b3a415aa56c861123552ae11e8232a82b)))) (q (q (ReplayFast.packedGroup 6 0x414a992c5812649570e3d5880ca65b072cb52456981fa143cb6b861d0b8216f42b48225265a570a9b1c0fd0a1e5b5c30d8411121e20b483481e90e324d8ab72c36d19395b8e1f7842cac23584448d56e18a323822b6fc46f29395b76a63804508d619e43ec56db8a1e5a6a2b9c225044e17342b956d98a2a5302b6bc50f0c365a6c487513387de44cab6ac6b708ee12b28fbc3f323ed1d063a08502ada7066482b56d18b8e23f2b67c50f01fa168c497846f121e52740f48eacad9b0fbca1856cb8b9a245e48b88c292cb259446056c9a0d244e440e881f0b9a5572b63c7192d0d510689c917c92a7105c46088c912a644e48bb94410ae55b163f096c387de447ab60c7cb0fb55afe097861aa22b17b42ce9114ad7b0a4c16f56bb8d6e1f6ab5cd19d03c55ade33987b8ad6b1f843ff51cba396079ab59c78b21b11e663a196868d431a8496646378c6e1e62b58c81f0aea523ab57c5a507ee50c295cc07325715ab6825833727515aae25f95ae9b8b0ddc6e256a180fa5a829e2c51927895aa68bb888328f2170446656a78b4a06fc20c87c3292e37f42e0903ead4b1f0c81f56a38b5a460a065c08301955a861fc81e6ad3f1e343c98904ad3b1af43ea569b83d241a407e92cf844e08942bb92cead3306fc11356978b4a581aac3c5272b0d042e293810a8d7f1afcb4b54778b7251dc0fe56978d661952b4ac4c301a54ffe2a593fead27146430e55dbabb6243ab48c88b29c15a36b468b210a32358ab47c4e309be12fc2a1568d8a2a144c593568b8bda4362acdc2692b355a2604c905aad0f045cb42c52109ff12fc27f48138e2a204ab41c5ed2c0e414e82987fead0317ac2aa567f8a9e15341d1567d85223fa2b3dc359192159e6055905aace301cc0fe51fb8c1a47ea9b3c50f01fa07a483485cd0b924d9a2b1c4690ac54b0628a807f25814d9607e9364ab570474ad55363ace24d8ab3bc8d112514d8e2879362aceb03f4b39d3632ce315dc27a566f810212529d4c4bf0a364ea2b36c07f02855276440906911da243ca4e84f0acd7170430b53f5897e147c9fa566982c605843bf51f7833247da8ecc60123b14d1628393452989599e2f793b12a01599642980dea387162c0e991c2a6db160c9b656638e423002b30c1950ab1597e06a8214acbb0654949565b802600940d855d1880e5742b2cc4191a6523fe7a1829b1e91171623785c511fd595e8909643ac8610b2b2ac04d036d3a0e0278e82aca3144cb2856538a261872360c2df05ae1b041455651921e5302b27c3430ef122fe45f8898ac9b4ebc464564b882e2ff2b24c60101e21c54b0946fd8dfa204a029c5b90356014ab23d1ef230159160b6817701ee14142785643918643a4915564186fe1cd438485390ef53e867d08760ac7f48d481d563d833a4b32b1dc27f063158e6152951aab0f11d4ac3563797da066460f5635a09633e2b06c5332c1958ce3f59220ac631754413562f922243a4949562d91c64952b15c069052d19d633a867322f158a61b88ccaac4f0bb48ff562584ea0e0c19155e38baa455a366c5930b061b34af1562381ce0c62b10d6210a26141c6a256219a6a143469d55ed8be257b2b0fc53308ba1372b0ec0610051586e29c8176a4b7086492d842eac3302840d481f6a3e7104c0e591f2929b14dc83646378c6e2532b0bc09101ce05cab0ac53902e5584e25f852109c15846465842eac1f0d7c2175165872e18ac13944658b921ff2029c46521e65214a4c80528b574594111409588ba16ac85b8095095d58360788176ab27564c3fe557d86be03f4abe560b8a3a1882b04c5b50c414d169a28912ac0f17b430c5605884a102c7bb51f9a3f2086ab01c53f0efd58061ad84329dd709d41704edd9dba3afc0958eeaabff0d6465f47b5a0023cb41d68fb08f4f1ed43d38654abfb20dc42950dfa1be08922d8c5b10a46187a85fc5a9217d57ee2d884750a4612ba85bc44f216d57e688b87faabef214442355f5918a10c2af9c36d199557c68a78824abdf14ac83655ed83324452af5c7e11a6557a60e590e08d37246402c869a9167224c4598396abcf20ec44b55e58a4e4182af1c0a90969578669684171aad3fe602495b29f4f3e9c7fc83ad1e3d577e34c82968feb194432684510fe957761a38502abb744e440f55d98ece2092aebc07f1d4957560268288aba7061cae8c27507ad52e6a5c83d0ab9f1b8417955cd84c6099c18c55cb8832355aae4c2750631468613a91a0ab8f0dd421e55c587121112ae1c0fd09e1570620c8b1eab7f01840564e2b8cf60c2471550119fc240443a8900eab7b0dbc21e55bb822e521aadcc6770515079620c81e4ab6f0e4422155b5a11a12c2ad9c67b051156c603f8d38a7bb21fc9ee55af88fa140aad6c7eb1021140639b8500ab57048c014542b86fa50aaad4c389087d569e13f8322ab4b1bec32a55a3883a4ff2ad0c41d087d567e11080f70a05042e23a810aab3b0dbc21f559b84c60f3aaccd0f303f12bc61ad835f15e1565e3b08947118d565620a8c66ab27480c21751198b62148c88c5133882e43842e69120a087456c41241e58386079482188670b9a44caac8cc4519d203f457f558f85e618ec145558d889e152c2cc40e781ce03b401453978b064e5a9c2c295052d3fa60e980709fcb11e49c24f159fca3fa42a98f14939f) (ReplayFast.packedGroup 6 0x41ac31682e88b1b16342c085950b0e50fc16a849f0da15f0e14794f30d4d5f062fe845d09b55efe2108125105a178c2f385030b2a08e282cc0ab20b15ef60e781a322955eee18c8ccaa4ef49dc30c57b988061edc83b95692f6f13444065141a2824492bdac5a5224a244c8cd9044af6704ac0f157b18ac2150aa11c4032b021f5422286ed284546168c28c3aaf5f061c85f50f1a1e2086aa76c6d72f2e02f4a7657ad806a5eae36b80bd01c63fce84382ea9fe31fc41d14ed98e9a1fea74eced902563a727f7cfef1fe61d247f857a9a0fe038a033c1d300cd549e3319526af4f09941338350a387073c8e152cb882e08143f091210af24382347c46f0c0a169c2a281950be64b2c0f1878b10ce21b447e88e30f764b5492a44998d1e50fc24c85ad08d54b9e8048faf053a3f2a0a8c1d103fe55d40a892e6af4b084411857a385a2288a114c46f0a1603f411457a1a9d219b486455b587de438a48fc53f0d9256d448f52458be64912bcfc23f0c495e762dd93ceaf3717bc86b57998ed65dea355d6770d555e5e33194e0a2a317ec8a857958b4a4732b05c5f92c155e4e1fc9008af2356043d697692ee95ceeb9d8236ae1b17d4b86578f86de111221ad00b086a3f82908c5bb24215e361fb9172af171c2cab75789ac9a10ba9d7c56b275d5e1e3c5928eaf0b09d472d82d8af07105c21791df118145468a892f8a4cf499ca7557818fc25dc2bbfc51d09fd5df61fe81932bb31f0c20a9656a2a31fac3e495d922a2202abbdd0f50fe24df2bbcc78b2afd5dde205900887f70fecb00569d883a395a9acc7c926b24afaa20d69d121d4c76a20937492a723044a9887b227215ac98e5775901e1f543eb868f24255dce0e9809920b15dc61fb911eaedf20ec451576d8b4a4112bb5c33704711c163828654a68b168c2379344aed31ec4bb3c66b0fa9458607580f3005108ce119916104715d961b188ab106e5432854d0a905d15d8e3e4882a9b4f18a43198da704e526f62a5854d0bba177c4de479d8cca1e72bb0d6ef1059545e337846aa1671b5ca8b48d5890e115a312c5b50c491e762a990b311aa1e72863c3ad0dd2221c84190c6a2cb227c44588b522c95d7e38684de80db01bc14b806d0b3154bea978270aebb1a1c14d8db2802f005c00780b0aeb70c04a8e57598e9a54eababc74b2a7552b601894ad01115d56081885d11455d4e00782ed050d226644c88a52ea30a3c00282eaae9f3ddc7be974d886a3d728b8c3f722e1089e0e58226ae970924a7551d78b4e475a257c5b9216e00a404c84aeae9307440ff957502a65d1e1078230a60b092ca7548218a562082029c0a70b7217f422e88910a66014c25781a5216e03a498253ad83f64eb40fb56cb8b825b2a3cdc5530f061e6a78ecf1d07660eb47fe4f1d9e460e9c78e5745875a3d8aba1cec709164072817c7510eae40baba0c17f04255cfe390969ca5d70814975861aae7b08148a6555984c6099416b54adaab209ba877d0e91222186a0a0d4ad02813d3e87790be9e6f3d3c79b518b847a07443e4918aae7716ecb9cc1ff03f6018402094c2ae6f3d241f28f62ae6b010cb99c67105115cc69c080a511620b5ab97c54f0a9206dab96c41b0885515e0e8823d28ad56662d781ab2b315cae3c2839cae530744a2f572783a245141188175041e47a2aeac3cd2ba95c9602b802b02560222b91c6570d0a12343aa86a8ae43196cb848918ae3f2344449571d8a1e59cab8dc56d0aee1252902c5af240937ce125897e9be337c46f985e89b07143c6c157198a0a50524b2c7e1082e08142d5842f0af22592b4ec1e9227215d2ac7c7cb0f8e1954876969c8c9752c43dc401f87760bf4325839f003e563ab8bc2b329c15c5605d80de8167019416280b29f533e6c7d482a71f253cde79b8f3b057a3cfa783cf0707623eaa7a7cf4f05660abc7b44f4f9eaa0adc7a757138d324ef21f5c7c307d55c461b9970f943e1ddab86c19312a155be203956ea21b146c8864f339e66404c1d98fb6ae1705fc0d8566d8a9215343dc51198d9e02ac88c55858a2a59b22b7c11306e208e40b8870f03ae039a275c56f09d624022bac4f509e615d498f4821822a561412185d30bae13f42ca823089ef089c11285770af2172c2e684f723b62082b35c90f2cd55c2644988d108ad192e008800f05fa0bcc325839eae0f122c22b4d6182525a346b085171aed47c620a91f122595c1620981cb2e0708142d557018a824b42906d20d041e55d2b7fc7c927215bf61af920b28655bee20b83fd08595be6208914cadef17bc30c56f5832a25422b9c4170ae55bce3f5874326f9567e0dd85952b3d5bc609196aaac674544b1956ef8d861adc8c44573a27241a42b956ed8a621b243848774add734cc3908d2eacd7089c112856d2cd559d60f490692ce94fe61ac93f8ace717b430d4fe581fa41a40f4969b082220ac38c96728ad3143cb4d890f0ad1119e3d785ad08cd026e04d8fe4add3104caca558584865612911c41d244550f62ce943cad031674b4046cd8a7e1b324e7c147139d440e2f69102aa5b0604a964a0f814a283a304c50b0c1150be0e1942e91bf167c46f52cb8b424b2a6c1c5190a2a360aad1c7c92b454d569aa882aadbf168c28a80fd2dbd5b9e3969158adaf1eac2b056a58d9e12ca9a9c46d0aea4d4c28150538bda)) (q (ReplayFast.packedGroup 6 0x286c66e835f0b4e475c6768867102a4544294913919de339430387c30b8a44aa347c1c321fe091466583f7032a474c43490e90d1e2bcc09b82148d1f070c97c85050b66336c57a868f29522bda66dd0ff048a332c0e192f906be496428285b30d1e46fca548ce6998f2afc7f0835f0a6a2f8261cc1c321fe0914665835718722afc5ed95f5082210548c38be298732bcc1ab90ff048a332c1fb92f90a0a16cc8df94a925b630e466f8ce3231a336a61cc1c300fe57d420a8cef0d1e33a2304d3410f56119c30484d10d724e92304d3410f56119c26887d320a2202a278ccd730b6182427845a98b5246fa304c24d24fe5ee4212981312fd13c661c985b19ae332cc0d8129049e072c20984f106be5c0c2da85fb0c3e14141af84130c122f748b191df2de62f8a304c35f0826610cb4d8be31182469c21883ef17ad13c66658413039616d42fd861f0a0a46fca54904717c2337c67382050e2256d423780fd045222044428cc70e3223b44b8856509e233b42e4859f2256182467987bb257d606e579985b303609245b84b399672092455f581b99ae616c0ed985d049d49ee2fd985ea4b3411c93d8cde9873616c66b986130c6606c12785b5187246fc6204c39849e16d461c94a9187d30e6569851715a6332c1af8747049e611c1f78c39234e49c462296e90d3e5ac43909258b08f2ed4665984715a5618e8238c3ca31b0d7c20a96b123196186c2e8cd6b0bf16cc930585d8a6e4be2c2dd0ff19ad60ee09292eeaf73093cbdc983a9fbb0a747ee4637a8ce5f9c3328636b0b347fcbed585787ee45022b3c7b30acd6156376933a893f127c3ec585387de5bf282ad055042961460d697dab09f143491a861a917b072c45e83eaa71f16cc9c758438a22610ac26c5b3295142e685c951ab09716cc12288f4b0931ecc85f56b1a27207a439085112d61611e620835f230961161af8be09e373c6c7b05843882e60fac20c1d1022608c2c1fc7210aea03f427b50b9a1725392c1ec8fb102a45c2b80c2432e01503e237872101fa503c9e645418a824be2c1dc24f307310944bf51b38b4e46ca475c0fd0a1611bc0df88eb23ad60de2fc9304a68f142c9a35445a9325112c1ac07f268d5c4e132826305b1253e4a79712a4bb0fdc92e4949840a2522b6fc4112e195b6e83b95690cde128429a86d0a1a7081494990d304453f0e9c886cb06f2563c37b872d0eed2dde3008b769e8f3e4c1d68fc29e6b3d1c15b8f34acd703f4b6f96db2cd545b63e586b10fb50a161e482849d6745b40f14eab9d723acc14d8eaab0670df4b9658138bfe15249a087ab24a21f54866844d0cde013cb2d858f0f961f1cb8586552426604a4f0d4b707460f5c00889e0aa3354641e858318fda42aaa00c7ad280160be1c8982d8482110a999c041266560ae2ff85ad0f5646eaa00d4010889479e12391e6b05345b48e9537b848e4deac13c01d004e0764ac658258b5a1f6ac11c1c32beb0fdcafa91d69f8b1f242db96ef0fb53ee67e282b31f7156de12395b6b04314cc27053e58f925d8c9f28826b03f1f24bbd94e8a7c31f249f0581d8b4a5a860e196a0a6134d043d585ff1d624c2211ac237046a165c2f3945aa7ff008c013821327fd606e1228c3aadeb17ccb7a58198a0a1df229dc53b20ed605e3d0914eb02b46748b858138dba202ac08c66b0eca1c5ac07c05b20d6040442e8896aeab0304274975505d56036422808481170774016808aa9e71a1435494f320d5602e2d791789deb0f6c77a5809a72e53a2c03c7bb11f9601601f815d27555c8624580312e415c1e0189706af871a1402d97c2a38f0b2c8e358038d0a0164be1555b82f2556a862c0c52189600634297c29d53010c75457ff908a423c48c46ab8d0a1aaabfec92b113d5fee1e49444aff30294820524186b2490237ac66320e21bd2bfbc42d118a466c8b8571b918a23848cd971b23ad5fd69c5894092ab0ff44aa57f3a0f6159ab64c5ad23014b3e20b96c88aeb22144b8888111da03f4390857491d323a443e92ce8e7b1cf413757f1830e597aa30c41307ee5182bf7c38d014a05b2bf6c46f0a1613d2a20d44127ed5fae3a687571cf55fa610285ab085e15e446088c3227243a4915881aa63f4c7cabc57e7832a155abf2c417247d576eaed9124afc7015c0e081e2a90b093483250f3822644fca4290f302d95f861c3824108795f7e0c397daa8cf17ccb305227a44e07829aad46726a95f7606b882f119e116abedc7b32d4556f620095bc9d9702bc76557d9830e0852be7c5f90a3a1372ba8c5f3032a085ab16c6cf2ea14b2e3e490bca20b142c98151038d3e58b286ac205220525962fa8417040a259496591052f9e04b41db90d504495f5e2da85fb0c3e1eac9a08fbd0faa1f2c33784d127495f5683493beafa7092487f46ff8dfe55babe8c5bb24195f3e1028417043621c48349139277e15e497151f9a3f24362be6c37b08855f2e05081fcaf931ecc90257c787460f520a0c1410c3559c6b388142a4cf074411f9266a7c310742dd93e0ac3f02940fe55f5a33657d2951c5b72545025623085e50bae14cc448961f00a605fcb8580e9012a47fa230c5e50bae14cc23080ef09b95f1610293fb11995d462db84b4abab19ecaea449f8b32127c0ff56318f9258c483257078cb65c1a2cac6870db25d42174d08f2106) (q (ReplayFast.packedGroup 6 0x244c8cd87f5134a16942db844d089e070cc0e8a090d9e12cc03981e3030e61d45288195138d1fd652481b9130a26a452e85bd148a143c765890f03d241a422687f5268218045288a0514da1c849b296b1288227bc20880f703a208dc11e8415147d2816309808f102e183c3e496f30fd64d8c50247f5938e184c047850f1d96244488b90e9121e44e42db8a651dfa294475e87f50baa417453687c92de64d8c4f747f58a1e3b2c4878ebd14ca16744af8a290fea244275ecebd26ce4a5453647f594ca152cc318a1704060814a9192950fe93bf622685fd22f261d43c5818725bd3b2e22693f714a24d04b398a648b7b184c52e8a49130a12042a18ecb134a16f448796d88b7b11bc28781e9220213d4a6687212b6e16f45368a3f1dfa4a52880d13903d203dc07e89ef2de6515c536948f147d3c260a1875109e93b2e24089850a1e005400e81db00fe3b2a4d4c1b914923a5452289a9138d3bf677e890f01fa5b3c2b981bb2ae629b277ec50f089a5c7498f4e958a6244024d4c9850a1e184c00a8027003a120423789a9147e3bf44d29769015e096403f81b314a2065474a4efd8bde24bc48988e11222445c874890f20d2168c784878b1df93c262268f09030e61d4528819f145254a4532928f14da1c4494ad6f313dd3c262f7844d20ae29449a092df14c926a62f7892f12262384488911721d2168c237850f089a11444d489a51dfa1e2c784818720ae29449a085fd14ca48ac10a985510013c262f7892f1226238448790690b46143c78492550d3e5504a748a6d272e4a0c11e89ee9e1316ec039808103fa28242cb93909dfb1f549a4869f2cde28224d4c5ef125e244c47085a30a1e076c03f976924aa294434f8195252a415a0dcca49002a009c0dc89a51e1226a4c0d8539148a271cbb48507257606cc5288911032a43a477e9293048227ba4d4c1b9134a292400a802714ba14344d48a450a66271cbb481b314a2065479749a99352271a98fd3f714ca4d0452849a994923c2452e95b7037226942f789a92ed2243c4888a5103d243a40ca931eab6f1c64390944f14d94c7e8d695789e133c2451f4f218e424c7a784c9c7037226941fb81c32ed24fbc52841b98c2629247848a4508de168c28389c7011e3c8451f8617121e41a40f491390e2227bcb798a6d225a523c53281b914b93c86309808f138e3c245248a450a0e168c30b890f20d261e453696f32ae63c84adb89ef037661ee20893beb0f3168c2838617121e41a4941972913dd523e20a948eb0ef1a9492a5769889a005401385ad0bfa45e4bb498758bfa52c2c39c247088561c61fb93eeb05f1694c0a49a9a24a26a251bc193305e28dac37c5f909b961b695e8910b0d70d7cb8252078bde481ac31c5f5089a11448749117043661543ff4a05b0c62812c34c41f2955619e20895bca8bb08ec0e8842128b9619611d945c8f6f113400a8027211255a43db81b0b0c71fac9ff52f784864bdabafc53901e25d7a4a6c2431299618630785fb0fd6498c9ff56a580fe5a942db8a70ad4b1134227807300fe5a9453853cf8b6e4f3ac2fc7152b0160be2268187032a159c5494f07883e60ba782d19b2ed93ad675a8f0507560ebc7835833848260caacec41d2b39513e3e4944eaff310741b78442aac302ac3679560ab1308f4c195383a7064efa4fbc44d002a009c011801d13ee4d04ac4537b8b764e442cb937a811f023c4e985f50be65fe2047c5ed011d3c8612386470c7e5504368838d1e41617619a8826b0b7106ca5558478b66182c3e49826aa9b421ca9e5529af165534a9453bb8f2e446a8d2c23f277540b612191a4943708ec50d4aa18e4240b24d4d4c50c3626a4282850d220226c2047c5ef0bd6023a547c44d151e4d04550581b8a7e4402bfcc44d15364d04546408f889a00540138023003a023c9a089daaf9b0ffcb0057b9889a005401390892ad25da63d981b0abdb1684af65735832a45c22b3c5ad0acd5bce0e89572a3431054a3a4fab8802468275acf051d6a0ea41d68faaabeb182c2d9958cab4b0b4cb9a542388360904be64cdb8482336a9d2c1951e554e8e2cf895aa673177c2ec8598a357168c8d5413f843604fc1019338a6135264b9952c58bfe45e295fc7972da51c1e38395a4a50f215442e80df0002040292cc04d078e0a0a925c5b30fa548b68928193274547d619f843ea2a30bd475450f98dae5342828c12d1ddd3a363d694229c5f04b47464cef879256ca676c1ad23e9337666e8ce9889a4d02673d6070ad64b8a672c6cb0eed337e3ea8e2f0eed336e2018cda99bb16b49844cdb8f5a5604aa784452ed21f54c18838d198f278461cd24b2459249612e868712492be6386877a95eb3ffc1ed9008944b106c308811328c6517c1bd8a250bc208442c2859700da190c34b82f306a52896089946306f60d341aa8211258928861578fc0943b50fc3ec4a1b83a25fe250cc50d0e4251024bec38f0d961dfa278ccd709e21714347c24321fd1826014938b2f49171666b84f1208e43fc11f8b7121fe0914665823f25f20fdc2e28609192243e49438ec28c134d0422687ab199616cc97c85fb0d1e43449a494a90c122894510897d231a2862347d34124a211342d992f90bf6596c30445c5a1fe091466583f718723f8487f92f9048a332c1fb81c31872331c3478af9143a) (ReplayFast.packedGroup 6 0xbaa004c0bd05c6097c06a83a50bc217742a5854f001220e4443862f10de00cc0bc827128de0e5c31a863307b60f64175889f106a015449182650d2e0d2414b80d3068e00a413d8e0690df00241ed83d91b9e0d1c6eb4839a1060b92004c009017a0e946ee8e6502f220e4708862f110e420c43782eb0c660e5a41cc0bd07923a1c315d46f04e320e445082e4801302f417180d5074a17742a485d12a26227c841888b114e09c4004862b1baa18bc6e683c91bbe01dc1ed8dd91b9e4214a6384a1058e2da4270462f806a0abc135462b916a222c05e825f074a00cc0bc946f072e0f6c1ec862b0c6a09cc41a80550c5e0a64aa589239c3a388c1e48dfe8c5f429c4918dbf1bfe0d147034009817a544c84188a704e218bc44f88b511161b6412f83a50012376c7308e7d006605e41e483971c1a18ac15790308c5f0af4a9840098f0651bc1cb8ddb00120af43a886830cb24c02138cde1017a544c44f892b116a222c12f83a5006605e4a37839707b60fd431586350c5e09c441a8055213a38544918e61079239f2491c923058e09d413d8e1d2ff6388a491cc912a9609fc70e8cef1c451a0606a85d108a61774271407788a603542ee85d100ee138a1e3c3f7010901de71389230cca111c05e82630a92162c2be93d500ee0a6416382750d020f1c0c3855303fa2dd40ee8d9b07ee25fa1e3c2c70532389c05e8925078e37746cc88b71b9d249616382991c4e02f473286d92a26229470d8d991b3e0f0449287831b41386e05e88b71c391a066d18e51116e386a03bc26327aa389c491807716d23914491826327aa389c03b8b692afa324401b8680aafb0aec6d24b69878e0c546e98d990576324203bc037088e02f42a4858b0afa061c2a981fd16d20eec18a8b75192201dc15d83ff12fe366a03bc25f1b4638d4728807702f25dbca894b69830e15f42c581fd0a9239146d2957d05762da2491ce2704c65fcc49193d5302202f484b88cf2106544c732581192465474bf982d3006e389c340c0bd04c64f5433284470ce2097c2a6854b1baa39941e086d91c6e0bac3c1889f20fa248422b868109021c1c3684923afe6389c4918e451baa0f0471b8db907b63872491ce630aa602f449188cf210654f2bf9d51d08a603542ee85d1062a138abf7c5890fb15f9e46b8937125a535c3545677acee1aa2508c58914215efe1a389bcaf4306545c852c790964b1ab3ec5870afa12cc26984b4acab15242a79654acdf19ec3ec566b8cba0a8434286a8acc31d4c1b256538cd61dbc36853d58d1a15342a5866b27a958ce02b813101115876a6b86a6abeb011cb9755b7807e152c2a780c52c3955f66ea81dd1b4922fe343950d117e1ca22b9c573121d437621890dd103922de36c951b116e0baaaadc02b02720222aa3c1810365549e2428f92a0a7414c30e4953882e254a3cec03b0f3915c601a952689d715c4275479b87621e6a975c5ef25d54b062d392c09f2700f47c95535805654d2522c59d148954ce2fa96b49493169c524552b8a1659aa11ac41f046954a604b967caa43091cbf754ff8b425f9aa5fd3832c65235633088d4a91f1f24bd0445b8cd2116a850c3012141492e3e4924aa8df0ec4aad54678db66042a20c5a128cd02ce02180b2a84b0c24a7f457f862e15fa233c5fd08cd4fdea9081b8a77754ac0dc5383aa8e06e2005c44700154d962889364a6cf168cb2951db878e01340d8445b807a116a3bcc81923b65fb235fc6bf0a621de426d845f143d4d563e5869329d14d3631c86450f961ae4c1287b8a66f3db47ae82bb266e36e475253379eba3db41518f48a63f14c489b51f38bde4e0a7eec1bf30693efe1af91f3086217044648fb9a2ee50ca7d4c1d1297e44fa7cec1cb21a53e5601f93aa850b0a14bf94f938cd251bc1374f918cc640c2755c2a505463aaa2b1c5fd0ac523d647a85429f073e447c18fa905460aac7ce4f919f223ee415782b71f7d3e467c98f91057a3e527c1c29b05423f727accec3053e3eb27abc66329c93d567ac8f550e9a1d447c14f559eae1d247aa52e9a062189ca8552e190b2213a96fc2750da14a563a197bea2ab10843a1812526a93c863a181d108420494bdf82390b264b8203cc0df00f24552765c0bb01fe46e275ec5a32399337e2dd823d26d103662f980d9033a085a550c27505ad2a4e2f7922c9493142c9a64a45832a4ba2326c1d130c906e60dc89ef0c9a3af42d98a49147e271cc1b89a52f7229442d081950bf2521430f89850a0a4d348238a44946f16842f9887d0d5e5de4b304a098a2260fa326c4251d7a06e452484131412108ca068a6d149219343238a5d0e8a2a82504c5b30c161f24c139861138e299410287110bea41a486b88c1030e3c84209957d249a26145048a0584924e024dac5f1277525ce20c87c32a664a0a2bac5110ae906e60dc8a591e4246d411f97b91d9628145248a37136a1c845498b1712e625dc20a87c307ee070c99b881e952708fc77e89a4946f5ee43e495f5130a271c4d28a5103760d7c1fb8cdf086526d6bdc899113ba2a4c4da835f146e1684947c3f711f245c2880c4212c613c86a068a5c9dfb0fdc8c64ecb9d7a612c51f4ebd83722962502c1b91409337ea1288c4940b4bdc52c49a98cb64c023fac6cb19bd16f63e18f20837306e452489850a1e26a42de8a451d96))))) (q (q (q (ReplayFast.packedGroup 6 0x1ebc32a87db287e4f941168e76916b47a40fc48a18f5e42fa437cbb3047e2f3a432c027002a11340d894b09073245c8ea479b86923f2a374c5f50fbe175487491170432439c3fe46d38fe20e72325d08d0cf6192a340c04d2e65199e3ed94e90b66094a32cc823203518be33b9480885750fc23f43bb86b23f621cbc7eb07de1094bbb4303814a0ddc170426ba99e09ac8da823f15e62f64181970518750c0e1af967b2dfe3352135ccd904d61e2c2789147157e50345f0835f04d61e2c278841526ea25c4465911b085617c41f78bdf0f662f5a135c26b19220fd418191b503b6092411f8b3921c62b4a181c26b19220fd4b3d8303236a08fc8c28bb4860709acb3d970517b109ceaae92e284d709cc1359349060661145028abe860709ccabf8be3234a09ccbc18bb484e709ac50291a52afe4d2427882732e0a47c4622427384e608148cb8cf306be2bfa139cc4106be2b4a135d1a52afe4d240c391b5049209ac2788abf17c22f8c5da86070fc2610c5ee911917b61f0cb6281cb232e4f748938bd70b8e03dc0d68bdf0b3e4bd446d426b89e217d486b8c45188210549ba89711196533cb078ad2819f10b489093af119101560da93b8803f08bc0ab8254801304dc07240079cd609cc00f8055072e00240038e270d02196474483bb06061b841d2826b111222a43698e8b2b9e033c6e3812d0cce54bc1b28e250ea20a4c3178e7e8da7201c97e43bb9d120e94135888f12121b4c1dd8e7e8da71ad4317465980120e94139801f00aa0e5c135888f107e1962340c3a504e6007c02a839704d6223c41f8009000e389c64883030cb33a2474286338cc65d621ddc65d213d0e5e70a801f8cb20e5c00f82730012001c71385870b120eec3194659872e007c1398009000e389c64883010c67398c7328e612fd61b543418657262a1a9a2b8d09106c90eeea448632872f15f4508801f81aa17742e8801f0c6a138a00fc0071c4e03542ee85d10c660c0400f86b50ede41ec26e401f800e389c85087f706021b8433882670a9a152c2a48e6b003e0f24ae7800f050e1aec8428de1006639e4745879b1c8509ce139829b0546380c13982a7054a0a8c0038e271b46391417e951d1c9d09ce71282990012001c71382730776196419d86930c5e0e5c15782b11b720e946d78d971b5a02ec09686e90e9a15c4443888910b222a4272810121c60d9a1cbc6930c5e0cec2a48e111b7e0e5c49b8e0f0e9a1b543408e0b298e367415d8e028d031984379462f84ce15342a5862e872f04b405d8033072d19661dd8659055e0acc72746599c1a0af470143bb85320eeca9f80071c4e0eec31982990cb2369417e907b0d0236a232cc0071c4e0eec31982990576391417e907b0d02392a31ac5dd0a92174484284a109c118ce133854d0a961b8433b865487771a4c1dd82bb057e393a1ddc693077636ac15e8da2877718e414c80071c4e099c2a5854f00860194aaa828684e70e940038e2704e60a641dd8d990576374a1ddc26701aa17742a5854f0ba2010c032802905da5d4c83d867709c509ce2a480551b9a0acc1588ddb1b320ceca638dbb1bb202ec0968669077609ca317c6e1247918ae15395028787016c12e908f105e18c4a8543bb911a0e5e42a80de8013002472a4315854e57f4a814009800e389c1a080071c4e002418a854d07b60f7c72c801f1c710c5619e8e248013153cac5854d0a9e5f1c0038e2700120d0c18186e704ce0d5c1d283bf05c60c547c183971b7e37fc7078e0d025a1d5ca6c43979c4e099c37382e3068618bc443908f072e0eec70c95031c790eee1ed83d90682387a1cbcdc307b6370218ac007067a389a004c0071c4e1b9c133967f07aa0cf4171835700110b8e2a6854b27bd002616c8f831921001e00483a51cd60eec0038e151caa18bc443908321f23a1202ac03500663732003c0091cd60efc13480070b1215f402a427b86d60686455807792561a9a004c0091c85001e00480bd074a15242c58315072e01dc1dd83c91c7e374470c8e351c821b64a8980330d0e0a8c44f88b7215220dc4328da11b860f7ca848e39000e379c21b814f045e093c0ed81a10aa638ec84294c72cf209ec6484077801238dc1cb8315078602f417185491c3a39947338e45054618ac45b8e611b4a01dca638e5c872f0c541d280092cfe02f471f8e191c02544c14d8dc8862b002405e83a5062a37546e88ddd1ba60eeca8986351b990c560048315017a0e941cb86330da60efc7438e530cb2384a369c0bd1cca39147028659aa2618d685d862e8c670f0c1dd8e66872f002418a826505c615342a58633072e0eec7308693058e19c403b89bd0caa3974380907a872f18cc01980bd074a18d4a89889f111619641cb8e028cb30e943178e148c6b099405e854d0a9639447088e7b0c5e1a4c443908305d61b4c36b86550cd63a02319c78b0b1215f496a462b8cb2399472295132ffa18ca18ac0bd05c60e9471f8e372a26227c445892b1c6a18bc70083c91c820c5471e86830cb218aa18ac3c91c82099434982c70ce201dc4de8e3b062a41ea319c6830c570af484e43978cce09ca13dc2810e32098c17185870b121a747358315137909c62ef8589104901569ea87d8801302f400480551c06374c72283c90c56394a02ac009017a0e9401a805502f2374a02acda722ca) (ReplayFast.packedGroup 6 0x296c52e886527c22e3a432c7c9040a296c52e860f0b4a5c344ad84111a9a2ed4bb146d3846a568c52d8a5d0cce118c41185d526964c146318b8f14625c32333c2352b4633fa11ac0bf0fe217543e4823519ea289c5148667188e107cbb186d30b5a2842369c235017e33d43338c47269633f4231918b16f6449448a8947083e5d8c38c87c90e8e33ec0da8a45032a3c043c582411602146479786d306ba324c8aa93cf0a851b4e95887608ccf02fc11a8cf50f92208c23185f50baa081433393050b6652145bd8b01037e21943698cfb27ce28dc9e68cf890cb17549828b7b0c3e08143ef88cd1102217c476887d037e141429794a919ee33e42d3807f045203f42758f091fb9199e2318205046a28a451388230bea33f433386d3247e4adc5bd90692a82243cb77861519ed1b4e5148a270baa1f242d68ad30fe210448ad97628ccf118c11a8cfd040a28a45138cfb2076243c488906921d252445b4920716f508d62318823017e08d443286671a561b4c4ef8d2c8da723dc5c285bb040a1f242ea861f2e96141458893a3248a349c43885231fca34a2333c0bf1046118c11a886511ee2e142dd87eb0816087c52385d520ca02fc51f87f10fe628ec3e485bb15a6195436987eb0816177c307957f0cce49249a6930903d6327c1f88fa6948f28ec102821f0bea34b47bb86e904aa244430a80531a4d23de102970d1266104443a88f7268634ac2d68a3f14761f243f885d52ec62846569915a90cb118c11a82051046175443293050b662844b8692b710fa43a492286e91715284641184630f9208d42ea8865260a52142d9861f0a0a284410f98471463104472b4a11840a26844c1893310e23f949f38a4690cb118c11a8205104617d43f5886514aa277c52685ad0dd221f448891252c0e186c4d0856d0a32088c4c18411048e2afa432c7c910ca4f9c0dc4865846a118c3e487470fe21fcc2ef860f10ca284451895410b76523c5b486d32dde396c3688f6d08223d8c92483a90376434a518ca1108c608d441189df040a1f243a385f50fe21fcc2f185df0baa183c51885ad15a61ba432a887d12223f145da92492b3e588430d4a31836a51645c54a1188c608d441189df040a28c450897630f9217d43078fc5176a34dc5c5986d0c2928463f88437073a2842518c7f10fe61fac2ea90c92a8216eca478b690da61ee472d9309086e457a432d3e108c6208c11a82050bea2e340c989511266104443a976311ee4d0c5ee4235846a28c4621886514aa4d2c4f54c4394b24d2c4f74865946208d44328c6123162e3420f9763104633845eecd4b22ba2f72432ca31046a118c2ea930520ca310c0c983f310ca10dc72b486590ca3c7a518c235017e3164696842114612b4e56987af0fa528c605f8a3f1476395a11ac82308c61f242fa80bf0fe21fcc3f587df0bbe183c11a840b147628fc62c8f77146207442dd823b1622146430d8911222e1ff43c587971a56119c50e86549463118c05f97b5170908d63f88cef083e5d8c51882351efa0e741a497369463462c23188230fbe17541208cf30f161e5c518965b2d922932518c8230fbe118c8c5824119e61e5c3c5841f2ec6184c3a385e717ba06d45c58b17032614645188f2f09f25062679c5f50ffa48b44b08fb9155d33be4f789eb27c2208c23185f50fbe2d540c9922d222a1e2c5ee8c5e98872e349a58b5488c7118c6218b3d138e270c9f0446388c6310e05f8bee97bf144c0654bdd8f924332518c1b914623cba231c7c927ce107423181b917ee270c72b4463883a5d8c3e493e72b462f940ed882313862fe45f984630a1a4afc5fa44638b5a1cfc0dc87c90fe2179c2ea860f22b64134231918097af066460148238fd6208c5fd46758cea2b4c3bb4b698fe25d8caa0948f0dc52b4e337866d22f1208e411944f16d1208e41187eb15a62e425dac5e70baa16b486687db0d1a4132411cb690fe21fac2f385d50c1e4324aa0948f0d1a1ee44118b7514c241325bac44d2ae607aca58482390461fac221844106de103a5b4c0bf0fd634c2569c7eb15a635543f58a6114ca208c72b44638c72177c2ea948b22f200640be846327792b4e56987350e861fac6a38d590a1a4aec782891295a71fac6804abf8882110c1c3840e872f17bc49740bf8fd60e5c05f8d0094633f142a143e5830e46b205fc5d5072e0f9405f87f1073a1fac212840b1ffe196467e85ed1462108480d864d160233fc1ec96fc9463459c05f4659847e53aa05fc397146628c455f83970fd610942058be50cb240943f8839d1ffe39b473487df017e08142fa90e32e0a1c441ed887d1f9643a41a2905104352afe1cb8c4694631fac212840b203502fe10285f521c65c1438890d707ea21f487491171202086c3ff80bf00661d34a6d43e5872e0f942ea87df0bce28c45f28b7b30ae33f2518c4250822104c5f28c4716f633f42fa83f7038608cc89293ef0b0a07544888cfb1886522a1f2c5d520ca1fc41ce83970fd610942058a311ffe2afc12184212ec6406c580835f1fd60cc41f28fca957f17542d9861f157e4192519c413188d28c62d985d520ca0e5c5699167146228cc59cc4211cad2b4e30f8abf884a443a508c865124524963e485b32afe19b43ed49239ffe402448bc3a91e5521963e487f10fe6177c2ea860f036a596c2d68865219a)) (q (ReplayFast.packedGroup 6 0x7ce0f9828288c7118c5eb8b3e8d833b1c7d782b9204110d6876880c871b43b48dd4283993a2d8c64a8bc72f1a325a0f9c3ef07e62d9a0f6cf471e1902ce05991e7072202cc12391d1080a0a0c29c93990e121dec458844303da0d1c1c641ed8722091c221841119223a2404e809103da07ccb9786c10f4e10d47198a211c4a0a5a3d3c6c11d120abc14d82b31f8e36e480746c19d123eb47cf82bd05463a2c7d940ef81de3ff47d283b520050a0e384853905051ad6aa9834c850702cc0688391048e1dfc8e88405144603b67438c9081a3091c9c040b3872202cc20280d12886098c385831f01da203414181631d0a05243bd899b0d6a56cc39687a68d6b02cc1c8840501a21c2c18f828302c625f2145c9171ffd0a0eaa780b38d6a100c1ee80b305160a0c7a18f632e5645d47c783b91e010a2e2018cc285070f747fd40ef9b863eb41d7901281671ad41ee8403072202cc51194a105061ddc1a488fe81671ad473c83dd0166010c07740b38d6a100c961944b1cf20f741c88129051656e433887770efe1b04059815307ba1d1c7818f871dca53647a44f0387ba5d3422146c182da0d243604e798d6a100c1ee83910092424c9ed94370ce21ddc3bf815f08860d1c3604e59a132540a4cdc4511cb11ad61c886b527311e961638ed08d6b0e4435a84450482098ca1384250fee13c44bf87a5087e10444cd8e789da31a4cb154ebf9cfe0d3a35ac0d107221fdc27884250252111421f824112fe10444cd85ff0f4a3a1c64886b5029e36e42128a370e8e0dac45390831dde3f4486090b305d23f3c3b28fcc9d0f3afc7438db914423f8414d8fc694430a745104ebf9f5a3e7c15d82a31d5e3a2e6dc8f969d133a1c7d68f9f05763aba743ce871d860abc75f4e87856a4f1a35ad4270d6a0b5c13291bd29051cc6081885d11591ace227845109f606e2296d5cb18c1034629680d08d631cc4359877c81a30e4429c870901a21deca5391d88a5b1014385880d04ce0e4421f834105de1dec3bb852d03721ac2742c1632cd21a343bd47a58bfe1fb43d2880e9d031b64baa4e59889e39640dc4e79872244bc29c93990e1239e273fc7370372287a73ec013004a06ccacd4e7b840a06fcc1497509cf31b8c3bd4e7782e20d0c3bd4e61876e3d0247fcc911eba3d2447f82a714463e1a47fc8ff1eb90a0e8498283008605b272cc52d09f9394e0098025036d39462dd916d21da563c7de4d158e321c84b438d149c9f006400681b69c474e2ca3f4e1f9c465d0270cd1990fad36fe20d8dda927306d4a2943dd880a100c6618dbf1c9e08f493f8e19080a100c70f8939086e402c80083dd0752334c8698c3a9b7f393c11e84051b7e336420c8c3a9c9f393c20298389c9f10142018e1f25864d02725c5ff258651149624e1f880a100c70f8cc29c834d244038e1290473c744118f0a9c3f387c70c4e3b9c764a4a71fc50b1a8538f60ed98129c3f38f42018e1f047a604a70fc4050fee13c46698c3b1b7e336471f9293030e10dc20c8e1e9c7f477c4384e3d880a10943fb84f112fe334c66889df047a30ea71dd3e910e138d620c900a9c4b1a64a1f8f82875b389471a8f13075a3f5271ac3b3074e3c42712cf9b1f323c0a711c00f1e31387e8058f2d07663ec2358c6b121d9386e7998e1b076a0edc7854e1b9e460ee47d648b18ce222c270cc40517b1384e3cf87a90d965c3a708c7372815060e00c81832779383eade8e029c1b383479a8f449c1b38347b4829d1e7d383615082ab1e75382e0fd81cf2b15204e30088129c0b375c6544e038f9202fc4134e01848e02740fb4dff83a65a226f0c5fd0b5a45e26efc7150c025a3a44ac65f1129376e11e81d12e764aca6ebcc2f1bae2f246ed8205232e32ac6488ddd880256726edc205232e32ac6ecc7c9017e4f4a6ebcdd71792329410285f5193e104c86b8187229a5f6c6514dd799262f24ada8c9e871b091c052838d2e620b5c33882de82df0e74b9587871f7903be1c8961a808b17942eb80ef0a42045426e804502dd374e91587fe9ba31584448878b030e36aa6e7c143085e03dc20889409b9337249b74dcd83fa37260fb81d104a9371e20395d299cf44e48bb8ce69b870e9c1d58fb69b8306d4aa383d09b7f10dc8c34dbb9ee63d426d7c5890dca46626d6ce5b0fa936ae2fa93a09b5308fca244da78b7649e26d1c5a711c2466c99f84909b431d24a9d4d9f8cc200dc22b4d9d8e924c5a6ccc67706163aa4268830b210a41ec16884b49b2f197415c903099e702f414f88b68d3700ac34d4cef8bfa47ea670c5ad0b31310e33882d10da12f7614f94ac976b06e4a3d8744972f04c48598ed106c92da62f790ef04292b4ea4581b4957f20d4b32821a948f1fc43f9915b23c128de7ae84371fd528c634290a894230994133834e92b721c42b697d491ef1bb418e48cd801a4cc2432c0f109c1200628c880090473eb41d48fa4900317d430d86e91221192eaea864a8da71bc43c988008cf316744ad4667836a3caa231c19f03262e5a11ac00f262102fe05f8667147e1fc451d82351a5e43d43e4846319ea1fac2058fc529d21f6c3ea8d27170a16b42d9878b0f72064c69581b51a5a19e47938f25090a5b4a333c23508c6208c2f3860f0cce568c52e8a5b0da6354c4328c63083e61a45c787c92ec62ed46708d4c90cb) (q (ReplayFast.packedGroup 6 0x55e202ecd5300ba4b6c6aa405d82521f2494a81950b4217cc1fb91711ba6219c434919b14a6295c6a181e921d21abc4628219042a53fc21985cb040e082401b80df0e9a1d6427784f310a6017441a4f73832a16842f991711ba621a437686af09be114ca7f4dd3832a16842f9917110d243a488b8dd28f4f14243d34f419ed23d047b98b549f0756d45bf4f73ac7e2e327a0cf411ed316cc7a3c537231d3d06a308f409e8b070cc384f41832a16846308f3fb02a449279ac3f72fed3cce8ad937c9e5f1c44b9a8b5482434f0c09080289e5b1054c11410d821a01c2793c1872c3d23961fb90e28323145c0c848438f4e020c42188e4898b13143754f258b761eb4ac092712b3648cc907876f0d653c7e0e981fe9e0732147818d889c0306a47004f1d848e559a78cc2751b8a588a789c41b087d3c462e985e3101d288e1288f768ec7288c3b14f0d88061804bc84f0981fa11bc28593b49a83064c8d94a518fc2218e2d3846f0e421f0c4314a4d9e0a17e49828f05281a3c146a691b517162fd4782824d048a2c5c62f8205037e29348238d370a2e55c46a8940f309a3502526cf0517ea353c1228c5f040a294452691972d3a3542782c0e91a953c0e94b8d8a9d1b16cc72b87c9124a006c32482650026098c3ed86d1015e0b5a21cc3f31e450ede7f5843920350a2e8048f2b05160edc1d090269d17029cb064e858276186a73cc5ef2865370e38681d10a725d7c078823b1b8539de0558dc89b870e2c8f58dc302ee05cca63964e9c6702fc9114dc3a10a0c726dfc0a72ad9368e07b894099a309441c495649947180420287152b59202e29c870d2ebe03c41c591370efe4214a638e770639032e28a80ca81d32fd4074880b1a9a36fc6958a51149a17bc6d18d510f92370c58b835f0a3250cc487891b122a41a44658861128e1c4462f904f19a25bf41f783f519f6328c13a836d1b9e1a7c36286b90ec246249ad4dcf83a20b64170829100e602846e74dc39aa217bc3cc8d410a1a186c48790690e22317c827864c9b4717bc20a8da31b862c5c712c35f2c2250ca6d1c7c30bde4fc440f8c5f12de368c9cf4dbf9a9a294452685ef27c235447128b170a32186c48791df1b7e317a712c7c32e52317c9f88dc38e321c84b438d409017202c0744c958e4a22525ebc6eb05de1022405ca51149a202c6a88735303d287e05f937c901729445268c9518be370c695927d162e287c4058d4e943f1054896947512de168c8bb8d372e3a41246a0480b8b7629345288c9518be49f458b8dc31a562f5c3848601082a294452696c32dc61f7c464880b22ee1ea43cf96d9143e5bb469b4dc394a229346df4c95840a465c20c8d4f0e1216ec64a8d2b06fa02cc708931f162e3504a958d369b471464289850d162e34dc8e48d4099b73a1c7c14c95840a294452691972b6a353c5ebd26d19f51c1628681e90bde168cabc85c30b9606ec92146f98df21c12079c0f32b4d2f1e29880ab2c592d8e46088c9117245dc9128618949f19c4b374a4b8a0606e2511c69f2805266635291aa8feb03ccb1d47c5880256a23dfc70105de0c7a35fc3dd1e5503a63098b6314462e2c2d287f51a9e2fd46958a4b149e17b40e1912507ee5e0448789111226246c87191411aa243a488b919b1196317c20881e7086601cc1ab80e91a9a5bf46688b1702261e6407881711a8214142998d370b861c643a687ff0fbe20a22e1c46f03d217b430184f52af2172c2e485c3018612ec10d87ff11fa4a1c37887c50f7e2412074c35700e62fd407482330406086c06a8137162e044c4cc40e98e6a2944526859703ae075441680e90baa1f7c2f187f30fe22c5c3ff91d70dda1afc69b40e982262664074926496cf165c2c286cb0fb11fd65c58d4f149a2fd452891251226466c5b38c5f08362f1c65187f5037a35423fad1251226466c5b38c5f178e328c20d890f2272070c3e187e110321c643fa8d4d20ba35046689687024a4ea42008275162e1c3c69b958b030e46ca3fad125121e44e43e187e110321c641ba8911222e17b43fa4bc78836070c5288a4d0b4a0fe4c0e81e7162e020c1209463022634dc230947e96cf2944526923f2d4e10446a88b67037b1f24bb188270e7e1cec3f881bc96cf070c2d296a71aa2449491f84111226466c5288a4d19460fe43e481e7104e020c7e28d3696c72d8c5118b6717e9245e20a83f70b4a245a5b3cb8b224a18046958cd10e2a101c5b395ad1aa12d9e487913922561f7ca7d46a387ee1a8a459c7e7054a22cca8d46a3882a169421686a32ee12d8e511840317ea2e2c892891323362d8c62f8b6704822c5cc0e8ca308364f2a5b3cb6318be449448a894719b649bc6a68b170a323a325b1d125121e41a4941923f22d63542511cbf517165ed467d4a21883e380a4cdc5a522560fdc4be81c312d625bc8cd917703ce04f430e491792fa10c4351c5bf2c9907068ce981c837b45646d64191a3aa231c42f88c523360d7c03f891723ae07840a28da30d4606f40e081912fb91e561af920a8f1f06fc20b87e12df61e3c3ca83fd1182230c462912121c241a49679117233615ac3e0820b041a5a64b5a91cb24761b5402b802d259925f689583f72519245e03f971b086523fe1269122916352649a74863a6a2170c43147a78b4e020cc3b473d8e7a116a141c0492e65) (ReplayFast.packedGroup 6 0x5bf471283e307c20fbc3ec88db18aa278c626878b0ffa11bc238893b2d0217340c7800b043510ae2ce85f30c32246c465890f20d210ac8c384110e225b8c56a413f8b3a17cc30c890f20d204fc2f985bb0b3a186448790691236232c48a89470e2214641af87c91c4a170c20889eb185e27bc23b882d128630ea09fc71115ad01ae1f2870500ba01ac05f81d10b3a17cc30c8915128e246c43089110d5e43a42dd87c925b61084416871908560d7c28c875f0ec21bb434f87d90f1624ecb40818708a659c40fe80f700e608e409f85d70bca4cea215cb010dde2c72035c05d07ca1c1464b84211e425bcc0e8859d0be6186448a89471236218446585bb0f9228cc7938519140e11dc41685e7267208e403580f70856050c3c580731276061c9b74a078b86281a793c5c315d128ce64b96f303a216742f98619122a251c48d88cb121e180c2dd85451a861c64519851908ee1d8413282630d3e0b641b68a149a8710843e4882d267211b4219842f19830f8c1f088fc946728cc1b68af2992f0d6c1af8ae919820d5c21096f30b761f2464b882d1422250a660c35f15e5325e1af835714675bcc579898314650f961f28d5295db28cc41689438fe61fc44a14a339e4207442dd87c90c1e1cfc39d9159128642f42a6894f0b322a8404b847e87cb1c141f28aed192e0d7c5194c9795be4dcc5844aed8842380a52bc3f514ad2a6e7ec8fe307be3eea52bc3ef192d0f96382805d07ca28cc1af8b1888571f2441693390bbe183c21549439cb60db44a144778f921c6439f873b0ec2456496a43e588423c848d396f303a216ec3e485f307ca20b43ef85e70fe61fc499c823900d611dc58c87c9105a4ce43ef85df0c1e29546aa8ca507ea20e43c5842b8fb2295c21544778be62a6c58c847714aa396c3ec878b085e230c88b87fd1aa911de23685f30a8a29546aa8d431cb618143ec878b22b21ff441c8477222e0f8c1f08d390b3e20f254dc35706be284457d8e5b12875e143ec829322b10f9679096f30b761f242f987190e7e1cec1f2894294a70d7c1ad8aec92872c6452a8d43194a0d7c8ac85110b86294c3ec43e58e761cfc38c8f212de607443e4860f0b762c6452a8d4306be456428887d9217a1a7c72d8d390ec215342378943128a16640f490e908fe13bc1f2939c8e0b1c146608a9a9db31864487891b20d2232c38896e318a532661fa8c9899830174a2e8abf8b3a17cc30c890f20d21c446314a9b8e0a354a544c23b143616ec90693690c82192413282631b7e3834503470580ba17cc3828a9b0b3a1864488891b122a445c4658947151245a47014a898b761f246d387d70fb61e2c3d8869f085e104441588270e321d0c39f873b0fbe1d845da87fd0a1a2a2254dd7051db128ceb828c6093474fac3ec48778826072c2d5470580ba1c14b1f870506b60d5c43b91a713464dcc64b49a3a6fe1d0c0dc9187068e16ec3e480a50fae0b5c131935890ef1c141ad89a3157e0814a2e85bb0f9217cc3eb87db0f161ec43d18a9b1bae28cc4ac896120d221dc9df821903763c9a54dc7c915322a6c8ad882519821fcc72d4a338ffa295452c87df1e651c16a2e85bb0f923b6438291a726fe1d0c0dc87d70f164d6449d819f13c91c161ad945d134628cc4d785bb0f921f5c3c5893b030e1ec43ed835728ba029438286b92c3e28045018cd7231252ec5504ed9a8ba318255fc20526e6453467e4a3398c2450c1f78c469363375c66049af9bae30da382c0a528ba04a42dd89e913da30ec13a83030d3e1b3c62d87050f323172382c5130b3a17cc30c891311c2244488b90e9121e11bc382848f0e9a3b643ff85532455268ea2e89a31466067c2098c6128e231924d1c41106b60d5ca2e81290b761f242f9841313d631944f78c6113d227b461d8c2f0b3a186413a80a5121e244416b830321d2445c14986cf0d8a462462d882d0e321d0c3828c5c8ddf067ca38405d80ba1bbc4d18abf084a26bc12791b4935f26c44d78b38957f268c55f8425049e41942ea937d2c620cd47ae8dd386be2aba55fc9a308421f2494a81b91342395a529c69f2b2d268e0e183f72ef2497a279c1950b4213ca377c05d0dde268c5294a578f9216dcbb087d894a717cc529859d0c32243c489906923363cba529cab316b661ac5d349a38dde01745c78b8d084a4b6c3e4929504b216742f986191236232c48986030a8a2e445578b8912be0d7cb7e8e250b862dec5b883d907c20f8c5b288db06da11bc7a88f4d170e0efc96546ef80ba1bba490c3f71ed91bbe37788359e8a354a3c9cf451aa91bbe0ca85a11e7e2c64279c35f251d01767a0805d048644020cec715243101767a0805d106a2e3c10f87c90842044c96d92950e1e2e442f987c90b3a1864279818712be06e448d88cb02522dc41b885c313422dec5b2871f033a09d438c83d51fe220b22e1c3f52c0106760dc8b89033a063c2ce85f316ca26842e1871f2595170e28686191222445c874890f03d2267c4d18b872af2170c2e584bd039a2afa279c59d0be6186448891170d5e43a448781e9025224ec2ab8215043248ac3c68793133e268c5c4845301aa00dc2e582090ffe1bb437780df09be214c299892109e62e1a41acf4100ba2e3208ac1152d091c7e3e487b10f46456c41683550526462202ec5a1032a3cfc02e44f38e3e)))) (q (q (ReplayFast.packedGroup 6 0x265e3888c669043265c4ad8aed1722256c4cb8aed1ab210543e19461140628044338821227251946a34aedaf0216cc8168a87a52e2d524cbc00b1aba256c0058b930b66002ca30902d132d256e5438aed0f271e4c5c849438fc2250c20a895a95e319bc3684aedaf0225e45c64a8780162a1a55fc7d7215e1f6a543cd571e8a2e4a519c417040a5fa42d581870376452a509c7c327e21c648ef88c1082a1c84926824921ae061c50281f72296284c65d809d039e14acadd4a2d98aa281e0cf899494071684b9a4a01882a25745af49e3af022d4a4cbcb61188a14dc0788f728c6f1fa431b499587de57624c7d13921d22636915912a93032d6c5b091a116bd25e620a94f692bb06542d08f3492b71674a3a914307ee2eba4a1cd932ee22e9a492c601033a102440748efa25e370c20448df8a2e4fe246dc6a5092d22761fa90e28e271c4ca824427a036109c80448778b3a5e22405c1a92f951dce28e92a88e0b1e2c52240258be6474c88394fe8043108401094730372388a010c421252a04942cb82368017002ca06800b00420094324428386360a0c18f44718032073c9de406b86363fe418f402580d61f247de84250b765bfca74913d043e455c2f1847112ce072c00985f321ae00940c3855584aa4eb2012c4250f9216ecb7f8fbd29d244f4035821f22ae178c238896704c6009410291a70be6154439a882b08224efc43e90e90432061cac5880b081911c6227801503724eec9fb873304aa1dbc3b993fd0a064eb419f83cb079a0c6c076406badfe469c3e4913d22ce26bc03589eb12cd01ae212801d002a4eec4bd89f304aa02c404083f51d3d008600580210b661f2421291672bc64982010c00b0c9200843e4800b22ae1fc4238812928c21c1443b889d00d6072c10287c927fa1554208971927ed2276094842504b23db243bc7c9084a4a0412c86cb084a1cd41bc87771eee1c3420647058aa24d243828997135a216e209875f87ea450a238c4710c92002a39fc3ef16fd192605f927488e3002c010873f0f161eb423887a30f6219242aac7c9227a2e7c3c58949043e10948ab85e30baa094c10285f327fa10443af806b039647cc9df850510fa43a4357821b0aaa035422984dc8ebf1f249fe84110f461eb42128f65081a0f241b9914313562dac87a8f368e7f1f242a8915708e21fc4382c05d15f90086010800a8c931f2489e84710d9619248a787051aaa1d7c39f8ab68ebf065458e9057071e6062382d37d0fbe1f2489e8b9f0be61c1487b86cb15661cfe1c785390ef91c160ca983d2881192600d82650026098c47782d9071e02ba238d3bb130909ae1fb83f516c901ae1fa8b6a80bb09a4009802504c606cc1ea4021a2ce31847a289950f92459c4f591570fe61cd4bbd80210b021f544f5878b22b21a7414985f316aa30bc0ca929e8043459c4f591ae80170174005847100d6008413582050f9202fc412874326e6345c78490471a1d09ae9338c6280431c14abf87a300d6499c2dd826b295224941028413039608a43e487db02521cfc00d86490042049c82397a706da1b4239fc1b9124a081420981cb0e2221f4874822926fa175430f85050fe617cc10d9069118221fc47087c90fb61a7c72d8fc50e7e10a41fa8ca68e7f0d6409b8cb9196e167c92a42298e3211dc3a18a870452411c53f470580d617cc93389ff13fa1f242dd87db0d3e55fc3d1878b124a04a4307842522b64df42ea85df0bc61fcc8c48fc520ca187c72d943f18f2141461a81ef01020d641fa8eb91d82237c1c9830f061a4eca035d2670e0a533c035470587ca2c6a238c05d001611c439f885b24ce183c05f85fb27fe380c3e4882506960d1c19a87430ebe27ac102826906be380c208957f0f161c1451680fd21be3b9c1ed8ee890b711c4212840b06be380c3e480bf104a0cd47f5473f80ba002c23880bf24ce183c39f885b0bf64ffc43b4705840a1c1243bd7d30ebe4dcc4c0485b80ba002c238873f2c0a09249b98b008e7f499c39f97d312f625e43afd3592afd1cfe3e4842508e202fc4128e0308160d041a58347066a3fac7e58eef1fa20d6c02d80c1301e0404316885b113a0baa382d24512b62572238c47106be55fc3d191a724ce17ccb82835f2afe1e2c3e485bb0fb6249430787051402280c23b937d0baa177c3f991891f8a419472d943f18f630dc0f783f501023b0a382c7c913d611dc415937d08221f7cac944778e8606e48ad44718be6499c8d389252afe1e2c1f287c90b761f6c3d18ad7040a11c44c7898d22b621dc9be93e315e111c63e4871110fa445c3fe898513061f7c82143e58f9216ec3ed89252afe0924ba594550baa1f3c6df86d103ee07fc1e694bb06ee0b5a035cae126e62c2a005c70500ba0f94005806b157d10ae8c4937c80d701ac96d8d590b3a257c67f413f87de3262035cb1b1e425bcc0e8859d0c0616ec3e485f30a8a1864487891b119601ac217843307c60f841fa8a5b1a8a329c47e8d4308de1cfc39d8d3b22b242f2035c35706b21084b7985bb0f92296c6538aed19a9002e1f2870500ba01ac09f842504aa10ac1af800b230e4dfc19a8f5c801702fc3e485f3001620b42088e24801714641af859d0be6186448a89470b761f2438c87430ebe1d8434f86570b3a17cc30c8911222e1abc874890f20d2244c30185450e22) (q (ReplayFast.packedGroup 6 0x945c6495d972600963848601032a49740e18a0307ee1e2c01288692442114c87485e32cbe138a41ac6ef1a051bd61fe94688c130fdc1fa8b6e898f1f0c9f84409830e452a0adc601274d0546304815b02a2002c20492630dea131c64693731a451bd6be99263084a108cb7487f72036101c2e2440982a2002c6ad841512ba2e3a0adc1510c12002c0ad86f51ab61eb46a9903b121e244448d913921d2232c20a912b248248ac6538dc719a9056e0a8800b0812056c37acd5b098f281c67f415b9ab6056c2f98d530b3a525c631415b898e16742f9815b1635131e5988a97152a5f42204c151106a2e3a0a8c1510c121fdc0058409098e498c1af842508465ba44da8ff520360c34183830f05ee3b847d8902b0dea3f4a4dac1290b8921deb828c56898f054400584c715122e9c2f98d570f275bf41f78d02898f10240a8800b098e21dc1af800b0be61e4c212812904aa28cc63048778be6355c3c9d6e91c49131e204860902a2002c2638793080e1eb41af8415085e230489c912b0fbe204a3c9c00b0c12054420484c706be17cc20a887719a5131e66c87ad136a07442f98d572076246c46584c689e7484c8cc8a1c898f101c1af8e250b8610446558a6d14d20db426395d11536060414897f488130544304800b0f2613cc2048c328deb035c37a953c98672e4c5038b7a881315440da835f032a3c5c2128c791e5610241868307061e0bdc76b8f0b1e6253b478744f386be13cc5c987ad15d317ec09487f70b8a1054203842f101e23043ef91a891bf1c54ab7468f86720b5a0a8c60900161a3c0a888df24c65f4c97c8ae9140e2b543e193f10e4214745834ae9961e4dcc57248dfafa6369c3e587c70fee26144c186ff0b890546347800b11be05444cbcb01140e2c7a0a8c00b15d2054481d890f20d2265cb1f8c3295d32c640a88ae9186a30ca574cd1f26e632220a8c55103a208ec0898231041e08ec0e885bb02a207ec00a81b6951333f45038d56941f0d4c1aa82ed2a59263652a8a592fa1237e30487ad0d1e002c2f98a0f0b3a40ec4878911227243a465d963f11be26324dac1a9136926364c68187082a5e241ad8af32ba22ba246fc5f30b3a056c81d891b11962444874890f22721eb42128d15131a061cae8964911bd056e0ad85bb03a22a243268113089e11440dc958d082213f428187bb0a0a1c6489d4d1590d6286c61d4cbb941e40ec48790690e222c7c6338a6d1511283e2f98a0f0f5a5c1486b835b030e3294ae88cd2941f318458c81d10b76193411d8113228a10449b4914b2f7a08c4507818704060d6c92d4cb983a602440ff4c35a6e61f0c68a93f09867297481d890f22721f0c20a8a0728ca207cb638c4c94bb281c62848df8f8610542e1946518651a3e304800b0f26237c97c90ff084a1a3c127816302d605a40ab842508465ba47fa8ec91dc23bc41ad802b017654d4423885101bd1a3e3478aae91bf18243c9800b11be5ba44ae48df8d1e30d458f47938c12002c3c988de936b101c13f83d691bf237c5c644c7880e131a46fd03b1236232c48890e9121e44e42e18b93140e44ac5bd8b7116ca48ac3d68dc6910718048bf47938016070c1fb895d27de10546ab46379e8e093a304c6091ab2182400587930c6e356c52e8a5b0be626d4896929719fe25a46318da921d2074411f81870352068c410c2192716080c11846378c12002c6ad9781171d182600588210f26182431b8d5d163a0d7c20a9705085e319446088c31b5244e48748187131918de0058b911aba297c53186368c13237c5bf8cb911be1e4c4108983130a26d420a912d160225bc4b8888311961c449268ad715d2074411f961920825ef404b86089973237c4109781155d237e46f8793001632e465d445f8e26117a65dc35f2e0a319a65cccb9047e32ec11f8cab07ea3db265dc1d12082416405080971a7e32ec2cf97bd12be340a65dca6d14d2182222fc4df09c2117c9914cb989e62e4a46fc82100162c7a463c0c506a1217e3e18415186e2bf4926918d1182231c640913910be207c38c977f275203dc46f8c7a996f48bc1e74c998a3a4b4a3c1c36d2b9118de3038545038616843e18a0310ce23f420a83f711720fac345925d07d21e0c43486af227217cc50386372255325e8cc87d898f30ffc03e922723a930d620a895c928717e419084e309c214bc84247938f26002c41089431ab2002c6aa8d5d0be610547128b1c9287250c6a9903b121e44e48968d5a9287109461a903b121e44e463c840b225a250a63cd03b121e44e4896903b1236218446585f3163e389428c96fd2dd20d7c21285c307b20f7c6558a6d14d2336413a836d1fd6373c7e08fd71b720ef46e44c359aae2dfc58c4ba78be610547124adfa52e2b7a5bfc35f23e12ace1948fd0928717cc4a186ef161e0d7cb7e8feb07ea5b9466449439a3e24861f790088f271e4c410800b1242250c3f09781225a10544b89139119645f4217835f15652486212825912422e4a57ec3f5186d05460e885bb2296394c0a8974902265c9a500ca071a01208641094cf14012bb61fa911e940320845008aed0c8235549f98c6495db28044108641252e25e463046418b7608ec0e88f772c0a452c1e593691f7a1f543e58dbf0c7e1904be84a018016357400588211aae29b453486ef2076340c48797d120d2) (ReplayFast.packedGroup 6 0xfa69288187082a1f0cb2b85652682113492889a104d62dc420383e88e7f23044c788c287d715945c641f39166295c45983eb172217bc20a87e122365b14896947503e61e2c89c85a322fa2df439f8b8e91673c1450e88b3172209ac8c948b39722433c5c684150fc244b4a3a91390b4645f45c386cd171d1cfe36690bc83e7105440b84252326256c0f943eb97521cfc8c943e986e2069c13a8f191b8a589a0c4d1251226466c4879139117216943e1841507ee070c48b899707d644acaed83e903ce06244594a958bae080cb234a89882a15ae1fb856a94cb5e046aa4a638c821a8c005864114c62992541c6cf129d29965328f048ad7590c2b54a658f8610541fb97812cae061c0c992511a39298e00586411e0a1f0c20a83f72fbe595a2b5d121085a15e42b5922894bf10541fb978122e6362252ec23b3081295e11d9604945b4494489919b2eda33fa50ec1d1047633b24d4c4fd0371190697b864089e71fbc92887ab0b5a1524a45965b02fa13ca320c00b0c8226a49c18a1d08d21eac92896d70b5a119c910921d030e178c90991d9153a2a0c06a85ef0b464ec410a4a1da97e26d40748a8a9353459c23489a904766144b0249a99352281e6ab8b93132e064c68149a993525f6a500c997172521ae132826706991906005886b084a1904a2e84690aca08ec3d598410bce24924dac5ad0f56491a4d4cb93030e355c4cbd82f224926362f791250c32168c5d149799b56357204ac5fd08ce5da42d685491122117445d965b0caa025497d48ef830e1e2cb5148bb8a665b52435c86b172621ac00584691aae16948928913233645c40c381932fb6340a435c6ad1023002c78246ad88421f248678e02891703a45d2446981d2362a1cac46922ba3782136c7e12bd905460dc947c8157061c86b4025996e0f42005c151281a09b44358025015605440058395040a105c8a6839526e633f21eac9df1a010e56b74839507aa1d7c63043d5945a0f545038c2c87ab1544212939126921e2c1ea8255272e061c729911113f63f0a1ead3490f164e442cb85bb0d960e3c052971305c207f40c3944722221c2c4fd8e12872b25e452e426d82a2503405581510016109413686ad07aa0e54b74848a8d5b09b4055800b2dd205441ea9395091708148a68d5487ab4a5c435426d815610940a8826d07aa3192136c0ab10d61fdc40884250fee02ac005842309165ba412a8f6f081a21ac1d281510e8e0a6436582751ef23cf432e826d111e242435687c30b3e4734630448b90d61fdc055800b2dd21094211802502a21544245881192b626ba245c12903b61d1c14c86cb071e029440882e1081a4064762895d0902122c842901490230e2c365881090d70544a06800b015621acb74973d1aad21ae055800b18cd20d68cc94fc9023029477547078f961f1c38347e9af02321a304c89d16d910a61fa8b4e871b081420986092bd102ae0058151004a0e3405543ed8b262f1a1c6c3ed0fd2498c2f9883510220e342ce8a07082a324c1ac9788871b20442dd85f3082a295c67e819f194a0d6421488c30d5e29548b68601270646ec1c6878b0e5a1564b76859f1a7120462128a6d14d2394430087090fde1cb42608bd710211fa63f483ed132d20d6365939126920de4b8985930f8e1ea47e188219cfe1144a0f81b88fd30fb40e8823b0aa2109408982310bce23ba3f3c41522850fb621283d5a72a0e56bc5886a815700940a880ab047e58140e8823f0cb2175c118929d2e0216ec6d4936900c254dc9a483cb1eed02ae00580ab15120e545008d5c872b1674b03890f227244b441a40ab936a00940a8839507aa0fb45318a5f2076246c465891311c2243c89c802502a21d1c2f987c3082a44ac40f92410fd21f9c6548cd70d960de413a82e100e602ac69e88213076351a410d1ab0e4a26a49a243ed92f20e521eac3950b7625e458e8a6514c248321cacd55131a07442dd85f314b229543e18415223644b48c991f10f1625a44b583f506ae43a488b88e11176329466995330d96202c13a86ed05c20b6403980ab051a34e42cf882107aa28741ca80d507da08542bb8553092260ec71f482183a2061c0d181f1104126364c68b18936b002c54a89b51ab928761b981d10b761b2c4058275273a0c7416c82ed06760ce499349b58b3a581c48890e9004a002c2f98a1d152e2c7c2ce96071236232c4da8caa952f074411d8113046248548a54a1d804a07442dd81510016286c365880b06f22c7cb898a9701ee04940dc8a1d27152a5e01281510016286c54b8b1e943b07440d196790b3a581c48d88611222445c874890f03d2352469f850f143a59c254bc1d10b76202c2ce9607122243a42f98a9714d22a6a54bc6cb0b3a581c48890e903a217cc5768219152e4de2576c5f30b3a5e24b038911222e43a448781e903a2061c9b7967900e634fc576983b1a912bb62f98a1d268a04b42a990f0952f0de410a8cd901aa09d438682d906720c724a0c1d104722a5c4a04a9b83a21044387823914da5fd454bc20323de4e7254ac00b1aad28ce28593032fda12ec64a4a1d8a1e17cc98185cb0b9221cc10c87fd026e280e2a99344936b0fd4904495d8d5a51ac046495b8fc22bb2012c151281a0544005895b004a25744da903b121e44e4501878b0f5a24ec0cf8b7a940748843ef912a936b))) (q (ReplayFast.packedGroup 6 0x7cc86786cd123e1e4c1fb87b6923f2d5c2d189808f6f45048c98b608f2707cc20a879307ee2d823c9c41516c25f7c5bc46c78042204404a81f30fd20e6e3c9820521c60fdc8cb8baa85bb5c4c73f83470d8d07ce8688648827f029c48f40aba312455a04ac81100421edc04a8945073602ac09f95b51a464354690413f827e295cada8d251402105c95582dc827f4354ada8a350e22014c83496511a2502ae01088110f6e02544a2839b0bde16b405595b508261c4476c90690b46243c87190d71a1e186c09f8187014e1b3c28281f28157008440887b7012a25141cd80ab0f99295eada889d19351f3644e8e048157008440887b7012a25141cd8425081602ac3e695872b6a28062f7984f1a311f3620995b505bb34440e585a30a2647ca055c0a506ee556405f87c90bde16b450095610d9e42f418182dd0f1645744168dbb06721f340559376940356d438890692ca233da1cdc39b140128b66298c8d2d8a322a503d6c518f9256e62b895b18592806212840b13eb108cb74901a87370e6c63143fb8356158a16ec0a505be0b741c19447258651da1cdcc470bde1094205839b1c0a0fec46491770c364d9c286879918ee27d4029439b817e02941bb955907361e843d7847726f91f36b1684b30a0a058c961861b063e244437695f887371e642a485ad0f9202941bb9559217a3e143ec86b91402183c0dc847107361f34a1c8e5b058e5a8c0d5903528fa0bbc1a84a018c1e1d0c23b847107361f324c7d2971a3d25566288c872d8a32224a2c02118c21edc459d5b519f92106ada8d1c88671d7442089450b9246521a6c2c7069902563db8021084a094c04a88b3086624964928a012fca06fc4aa8d24924b4354b5795b5170510ce219857796be1a8c647443388662d4cb628b60886717bc2d29125121e244448d81e921d2232c4928c5303260ff44aa893324ee085421985770b9601cc06a835702da591408b8c7e924b449448d88cb1222445c874890f227207a42d285ef124a064c1fe8955126649dc9158215086615dc2bc85cb00e61ffc06a83570e9a05dc0b696451f1a4ca427c8c82924b278c62b48b392fa1fa65ad87e9191102563db80211022263c4598095171e06fc4aa8cfe812b008440887b7131e22cc49287a12d5e02fc30780951241249640887b70042263c45996af12492806ada8b809167263c4598b5f0dea3152459c5ad0bde2d54459878b245a311a232c4652af1263e630897d91ca3e0a3dbc81130a21eda4bcc89d1bad250686a96af17251ede01087b71022245c3d996af171e24962b089218e2241a4b288b86922f2d5445cc7b30b5a22ce87e89968f6f20442b598510d591e4e4728ba88d5b438c1fb8b8c8ad70084630448b81d23214ada8d1a88d345649a4426b81d23c0a0f9d37709690646074848b11ca3212010c00b03e600840c8826b084a498c3db85fb0c2215ac3d5846708d115ae3fb88df0b8909aea0692db24c635441358b8b2efa33ea135cb170f5a09aa1f4c41512f909ae6a6835f15d1064601081f30016064411f91231a9e2c5ca0692671aa22dfc6a64191804209ac0c886ad1aba2e44bbe8a8907d234020c8c02104d6002c2b5940d0d5a06445c98b7f171d064635697810f26356c681819107ee0d7c0c9878b086625e446147938f6606465338d5b14d60fdc0c885611a7d15ae35681f3155e5e0458f426b8042503400580211716411c00581f3162e002c1fb81c31a9a4754462919b23ae34da010c1f3001600843c9856b04d622cc45c856524a2061c20a8995144e4d0422685ef1c4a60ac67f48b9a4a2061c2b28995160109ae2b588b304d649440c38995132e2dea135d251030e22e44cb84150f8617bc7129657171e4e5413548b9932e2aba459c0e90ad715ac6a59251030e265467e456b882a352c92883eb030e15aa3c9c02103e6002c3c98f05116622e448b84150bde34044ca96e3030e23244489177125e34f248bc41528ea5b148a385a30f16158467b48b991662c74b628b0091673c14c288f050f661a8c5c886a3082a51d42d18561170d1e4e00580211e0a1e4c6aa96c519f91e4ec288a6517191cfe20a873f085d0e561af95fe804307cc0058021072a26d445988b90aca17bc58f9341089a1eac2d6842514d21e4c90e84672426249245cc8b9072922ce45c89b51166494245cc9b51aad11a62798924872b4b6c2344021902200841ca842530a2102c4908d028f271e4c6ad4395902200841ca8a072fb622ce0c38a00872b20446ab802183e622cc01096f330a2459c7908421122e109420587c930a2108405f882d1e42459cb79839519fe296c6a283ef22ba143c45c43958f92614421080bf105a5bcc2f785ad2dfa50cc1f783f51222289c64990e922ba460c1ca86e91281245e3e480bf105a10942058b1b162a260c580850d22ba0fbc45cd7b1200d00868b388b9084a096421094730bde0084205839b1ede3d7c1ec96fd145a2e3a010c42504b25f6c0c381af132e268401048b9884a09642d68aaf1306265c01081870ac522ce459842130a2380a459c1f3084a09643e49295037210842d68a550042003400783950ac620b48ff80be8dd306940d5938a8c8315242e584b90dd217a20f9d2f703e50fa63d997ae83e719040058f0514c607cc1f49251268211340c385ad132a2dec51381a52ae9) (q (ReplayFast.packedGroup 6 0xf2c2b045c9ada2219a2e2c4e9117d16ae0968e928aef1d5c810456b8842033a2b2c11310d643ca292c1af0ac5130e2fa90e9222e5f647a744af8e1214c4be084938986224422e8531034a12ba245c1d10476451445a43e58fbe48821c7c63f0ca220821c6d189105909ae2e589328453113c2288a4a827f10543f0931c819f291c8f240958f56487a010c7c9027e1ecc3d0802080170254a06800a80431f2405f95f0801702541c6802100160e3c13583e5019e2a3c52d97d71ab1033e1f28711110a25c42fb97c9225a033cada8d22819f0f940678187217e1e84844844d1142072c20982050bee5f243e480bf104a5d2c114898b22b90f960e584130bee5f24b8195b506be5d2c580426b8bee5f2413589fd13fe0f94beb8a2c87cb17dcbe489ff13fa1f2405f957f22ba2092135c3e50bee5f2424589f704d61eacbeb826904c603bc4f2426b8bee5f246478c550f8610541f796e3118244e4a328c81092609ac2e2835f10be0db47f04493849257ba245c3e50bee5f242d987f709261e2c8a38c5707de122cba5826a891717d42fb91d51072230446188c50b9a17240f490e9222e36ac470821b0ff6061c06a86ed21122244229848b18f9124e2fa87f70bee182c85f9569030e114ca67826b06be1cfc62b845d07de281c8ea88c1118623140f490e9222e238454a82152456190406a87ff0dda122e1f5877319050fae28b846f260613bc095874909250f96abf87c90bee5f2405f882520ca2dd44f5915c87373fbc8179028871f0e3404a80210b66109431b9122871b02541c6802100160e3c62f8d4d2fa661ac58b438f804202541c685b3084a18dc87f438d812a0084005838d18be0e3c20982052e0a0e6c6c68a911b220d7c9968b170b7e284a1cdd705113a17d494b90d71b1e32f40c3835f07c90e3e62f838f07350f965028b16873756d467d438f98be0f9458b970506be35321c6c00b071a23945c5438d8042002c62f4191a6821134c15418988463d9a055c3a91ec502560108095001602ac0c48191071a26d4928818718ce26546234191936a49440c38191136a0e3c2099251030e081486b85bf2659064662889951911062624580ab815606240c8838da4a2061cbcd4191a4a2061c2b2899716a9062607480ab8156352c0c488e507d506262b29251030e32245448b5a815743448d38ba507ee10948d3825319d6101c7b24095812a008400580ab03120e340c88649073656d458790d516190e360c888410c920e3c4c7896515bd06460c880e90c9209ac2f78649071a31546478415132a5b8c0c388c9112245dc4978c7a871b19241c696c518cd10a6364845d0a490e3662b8415221651d43c585a30ac2312a0c8c64912a906260058021012a02ac0c4848b03220e341cd85ef084a1c44ada889d21ae41a45858ae7030e243c73b936716090e360558021012a002c0c4848b116606466308191145a17bc1358e252dfa0d7c20a83ef10ed09ae5728ae32d8a2b520c8cc6115ae17bc2dd80bf03220fbcb7e8c6283231f2462989e713ca3894a19851906be104448a882d128e1c648ae89a2831306240c8838d12fa17bc10286c71c0609ac208923f10f65b8c4ce426b8b5a183c3e48a1f248e609c135438d832206242148649071910a62d687e913f227ec3e48a1f248e09ae09f9816832306446278b590dea32120f9c4131f7d06260c481f304d60e6e2f782050e2221f4874821b20d2243c742970484d7104cada923f155907ce4be818998c206242f781f316ba614c5a941f38bde0fdc4cb96fd0326314a0c4caa70dea2b52055c02100160624055985103e6205c13541f381d2362c5468a8b12cd02ae055881703e606443d9839b0ac215da1cdc817073507ce05588170fd207cc3d9842903e65e0440b87e90ac2247a0f9ca5f16b102ae055819103e617bcbef90d683e743446ca8bab082617d4bef8950832303a44728ba48157317c05590d111722d82055c7b30b5a1fa44fc89fb0f9204fc90e80aa8313008404a800b0312614458b81912e0a0d7c0748d86832303a464241898042025400581890d5a06440e58205082648fc2d58dd317590646356894103221ab43d985ad0f921f640f986cf12f107ce9278921171d0626010800b0322245c2b540cf8bea435a04ac0cf0d9a105c04a80211022062430481f3084a102c21187cd03b61d1c09489248d9b008440880950312182406786cd03e6109420584232dd2076c3a381290f6e249614c80a50d963b1480c895d091a14e480b47b78bde081443d842d07de227464e46cd83e60e3eada8d1e827f16b43d786bd0fa5033e01081891022025430481f312aa17bc1c78c672b2a033c62a8afd186e5b8c3db88c9051a45dc30c837f0b4604fc63d40cf8bde256c3f083ef019d0e3e2f785ad014a0e3c36582df051a319c20a87b70d9a0fbc62a46cd8d96442c3c587d90f761b348e685a3140e312a3dbcb63085918260f986088f2706fc1fe90e08c131824363c92512f918263f4838d871a10a4b6289e2871b2d8437a8c5683132044c288811004202540f986c7031215dc3c9838d249e18221c6d0d507191e4e36690ce8aef15dc9278bb12a4a2e822bbd0d5246a26320c4c1f3031215da214c6a316bd06260c481f30f261edc1fb84288f2707ccb744189874a07cc86786cd123e1e4c0c48c8e8f27) (ReplayFast.packedGroup 6 0xcc47e5495bac962fba4aacac501fa30024a6c2cb1f95251662d885f15ad24e619892e692670cfc80d4925a10e544a48fc33906823f2c812868705461d346d948b18eae195cc00452980fe169c470919b0a5117262fa91f882c305847bb443388de10ca2d8c5bb0f56392c0b780ee84d75ce411b41b1836209ac2e485b1124a0814662919709e116c60058ccb037e081410f8cf1199213c40c988e31266293443888750bee23fc834919b15fe4bc48d995910b62338a2e4c1b104d6247c458893903b64a5c4a285c9302634024a2c4051a0124e60d8826b124a22c6681891f036209ac0ed8939116236540d8826b123e24e4ae5970c927324e40ed8d5d116310144584939832606fc10288e32e1a24cc526887110ea17dc47f9069233657048d993cd1a7e16c46a4491f836209ac48f800b252e24e40c38193032a342c9288d04924b064c49c426b84d6334c13581b1171a355c492900902de3ffc67e83a9127124960d8826b124a355c20289448d6b0bb435a8352928b4a5c6aa492584d606c400589251a0e35bc0cf8944924b24949288187001625166bd8939840a1dcc8ef8871245524960058d79252e35ea2bcc38b01e25852135c1b104d61fdc278857924fe10145bd88b1b02601523b9c419265915e648f800b0af233d4be98205001622c44c391df0ee621c49228b16916316cc20c91bf11ca282400594a91a511dce67497d68af343fc97c821f001649ec1278b9b098e14ac3908b9484d706c41358579306e1dca434d29719ad1dce94b8b908af306c41359837172513ce68592971a1909ae005891f0b6650342bc84f304d515e600592971afa106450494a91ad513ce94b94cf16510fae2ba8721279a4d942bc88ed12da4ca2135c00b252e2e720d8c925036209ac3b983eb18a233142028611145e076c2e485ff26821eac75884f3101d0fae49281b104d61dcc1f58cd28ee71fdc27884051c7a17260ed85c887d710140ed819307d509ae26181b1124a2504005826b1995199eb758d288a6b1eac0da43ebb026199a135c91f0326076c00581c307e61f0c13585fb0016219c434913921d248ac10a881901aa1c6438a87731a525bac1b985350ef509ae8e998131a5506c649283eb04d606c467e455d830e0654b518a4c836324941f5826b1aaa24941f5826b18c2334c6ab855d036121ee20d97e083632c641c387e12bda293420d824128e6076c43d81b1008e010496e487b848216b4a3185d70aca1134a58455d9aae15741f990088abb15741f98f6c8abb0dbc3f095ed149a064c21b887b07e629542d6861103b63c8c49c8d53128a165c3e5855d0bae083cb85948b0fa222c22aecfe10a92184411c8125129a1b3c3ea90110aba417a4a6c1292666150c761813d20192516791812903b64f3c99995b11d8524e62d686cb26921f6c3d7855d11622964b8587071b5e1dda43dc12903b60fcc79188cd2966329403e8ec28a534c348d9426b8a5209ac62a8c570fc216cca068c53208e61348c78c4b189a141443145c9949a06d49d2426b8a5231942948c670fc257b452688ff04d6503457085c9208e2b6a2e4c7e12bda293447f90770a0a2944c268adc84d75034823984d18ba316c1358c628a53076c1229123127229321f5c92507d62502236c50910c50fae00583eb18e631d40058c4908da411c634446d8016503463885a70c0e1f8400581c30f8650bc82285c710ce44e447e932920ba11b438c8c9918d50fae1f584c3801633d21f5c4c3001614a46b985a10a8a0fac30381930016070c3e1904510ce21a489c88fd21d211b491588190e323264a068d6b0e4235f2294c52907d509ae237826a8a531f84af6800b1a55130e261892084d7145c0c987210a5215e48d9886710d207a4874826b09dd14a63f093511032172c95e896889870fac4a285f70a52002c4a68b27208e2c842d387e10bea17dc005904510ce21a489c9117098641743ff80d510f62c8a294c60700165c0497991dd0a522c840e187c31646169c23790450b9250ba4a2c40b208e002c693812903b6169c03f89550f16251485f4955832636ac434904487d7002c6c083eb1aea238e2d0895e87d7002c6c0800b0b660fac8168b2a87d7002c0c981c3281a35fc1f985f70bea411c6b385a723664804433886910da172c2e681e9222e36ac26188e30ffe1e2c06a86ed2ad21dcc22983eb1ad925169998ec6924b24944a08b8d18c243ecc2d945719be049408f8a55008206e4a614941801634b2492c925306e612c5aa492591aa469448b4921801634c248fc00b1a65245e0058c5891cb002c69748d580162e1202ac0551499231668487971ae1230e20990e0813f07541078232812701cc04f809303ce44fc0dd92c8917b01cc0518da3028522e639980c528520b5a45ac27505b122ce1a382d891431054a32489dac2e05d243dc6ed0ee521de37c84da8137026cbfa485f80fe02045b2484184763ea241cc41911791ca63438728904b1acca434821871e49aa408c7b11f091fa632b8da0850b496414247cd8e9e54e23dbc2ad2e450e3e227838e8e7f00bc6cb4733828e3e52395c5f329fd1c4601888d48e131974b8b46f5949a300a1fdc5af07f51b36397872b0e6606e432a46c793c20e7224cc639093116462c891c28d5b1f24bb046418d06367231bce911d3a04c471746099122)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cf4443888f0b3e423c41f9759204a0f9c10e8fd087cf14140398e691cda0d0c777950b13161a2424a88dd11fa0f9c1a0901a878f01941668a5e878741d47ff420baea6573a004c3c300123b1c7f5820b203e04f41e38edf00560394429884f106e212484184e50af6408415f848d2ab6294c3cd457b80120f0c7f58ec704160f1c76f802b203e04f40728853106e213c84184e50af63f44a68862d0dbe3f2c02c82a5051d1b7e3b2868d0db619dc1318349058e1f74332d04b0cbf0d1c5da457b878600247f58ec704160f1c76f802b203e04f40728853106e213c84184e50eca2164180834321423bbc0b8833d0fee015c05d8fcb09e20a9457d8a530a0e040a272cedf1d8e3fac81296391f9627f48128feb1d8e407c09e830106763bbc0b884ff09d22bda1e3cec70416407c09e84d9062e15fc80e8487078e12c45ed43c780620a641638fcb00b202244228847211e234422b8627051d082e26884d7203a3b7c018813701ca214c4278855106e41f44249083115a5c1c81083c71f9601641529639204a082c7e894d10c5a0a3a1e3c4d71dbe134480e82630d260b1cb2984810a36115c0dc86290cca53448138fd10dc24564a5e43c380123b1c7f59023078e3b7c015813701ca214c427885710aa20dc4249083107e22b487c8fd10786137c33e84e51dbe00ac09b80e510ae20fc4278853106e212442a88ad210643e47e883c3203e1d64a6b833d1f960a94a85898e89cb407c8118feb204a1decbab96390fd2197c7e59021204e1a4c16395d50da2402479584810576139404543c389de4094105c859026e00ac1a18eef00ae02ec19e8fcb054a0f0c04283610202070c10583f7118513bebac96390fd2198432f8fcb2042407481382c700a21284ad987b327250f1e8118feb078e407c3ac84ef17c21dec3bf80091d8e3faca7782991426529c7e88b9706963bba277cfeb1d8e0f1c80f813d20461d6400480f105fe2b347e8877b09de3bbc02b90b301822e5c4519083054a217445387351f9604041b38ad1068e27e2277c34b0af50f1e81180091d8e3fac269901d0cc213bc1e390210eae0afcba197e72e0d0f1e7f59023020a4094269901d00620124a778299058e40247e58059294e3f4436b86df14260d2c77794f105d221141e34a139fd6109c21f8cca8dbf04a409893ab1ddd13be269901d0cc200247638feb05fe3f4436b84ef20421d5c84d970689df002417f8fd10dae03c47f58ec7020a4094269901d006213bc36f87a58576402236fc0091d8e3fac55e82c704ea3f2c8048ac100b215ec1a58eef29e20ba41fe980c8af73fac213843f158913be7f58ec702623bbc1a48fcb201204c4777848987be0d2c80d421d910e420c36f410589a640743309759126224d4847908320fa58e4b838fcb20420b1ca7782ff1fa242cc3d28eee80133b1c7f58faf005e0ac400481051dbe087409b901d01ca1344429884f10aa407c4458837210622b4a7286270c5212248128a1306860cf4777950b1f95122609b9660820b3fac7d782b109ae136480f901d090e3e4a004cec71fd63ebc158802f20463e444468855020a002476f41059fd6408c7d78ec7005e0ac47c88889115229647f590231f5e198c763802f05623e44447883f2eb2409444488a9111a235c44388592106423c7348e6d0a0a134c80e84570912120c5478a911dde04c402b90b31fa20cf47e583412a160d8480d868907ce104c2bd8101020a23b406184ee95233ebc7f58ec7056232441a482d6951f3fac8118faf0cc600bc1588f91111e20fcbac9025063603c41a18eef02622b0a546c8531116279a3cec7f705a2310cbd1828720f612041d287ad009a4074813879d1e5505560aa8f7693f71dac4fd492b82ae3dda45fc65d203e3bbc812874f09d21b6481e893d125622fc15b9008917f1a0c45f86a91f961204164801695171974342966b124e24a48478889051e00048184a89aa26000c8184a65a876221c84790830b2a43047e58eef059a273a2e2c5c51ddd298e763901d2e8600c432d963328d6544252fc03f02be554252dc6850d52242444c4a59a03e1d64a874a57853e0c947e54a5586624092529c02b01b657dcb194a2f827600dc51780e50c52196c427902121065d6c509d4d11fa1281e24086611b3e281c46b8a2f145a04b449b901f017a3bbc5098fd0948f19dc1858ea8946b40944c78fd0945f00dc09d93d101c928b601b97a908ad284e255834320421fa4812479b80b21e6c7774a07806e367c83f80e4940b0cbc7774a0182a602c24ffc48508ad27f67e880bd2a25279e7d7826f0e12279a4fdc68d05a64a4210ecedf00563fac09b8faf056219a410e80e493f3105c80d49f7866e3bba4fac0e521025d5a4d1c0bd0176268a4f3c29b204236e47e549e382ce3dda4f0c16b1eed268e5598eee932f128c80e46c186161b024cac32f1f95263e1a18eee85cf2b34607807f1691036e05d812b01b50b968479083286a0b941738eef000a18b436c828f0f3640924c6c9191d8d25a616782d112d1262e345805f051d1e3e3c790d924065bea4c0c2a305763f2ca9f8ec6872b26041ca8d7706ba32c24c0cb3114a62c924bed4d91f9525e614f8c9092e3598c605496d97de10545fe4969ae8640824afc9f512be108cb2c901a92cb09bc7d7495f98ea108ca8f901a92bb) (ReplayFast.packedGroup 6 0x18616a8faf0cc61b540728fd1059a3f2c34380611dde4b9c85440618cc601844e78a5f0902129c80f901d2eae00f44698456859b0cbc1e38eef203e4304838975681cb0b5417c8c91064a4b9a031cfaf0cc6409400180e51fa2018c14dc32f1dde430444f888b1eae054e15a900881cb198c00480639f960a7c85c4009864a000e7f58063203e0a6c810875b01ca054c0018009059a3b7c09d83151fa202f40708855115a0d9414c82a71f960194aa943158cee010c1808343050e3bbc162897c859b3fac3ad84d90afe407414c82c50cb612147e586850d52249c494908f11a20a3c0008456853703940a98063203e000c0048feb2a3a0b4c18b87dd1dbe12042538a2f203903967d78feb01ca40841598063203e0c5400140e59f5e3fac004800302a60b347e5829b00c6407c1f38fd1084e3b7c01a813b01ca214c427888b210640c431494d0884f3fac1668fcb05361d9480f84d9007e40741378f93110e222424082e911523bbc0a393350b76463c1a5843f084e35841b042cd8eca1a3433586db04ca0b343ee83490cc90f9e0a98063203e000c7f590c31dbe00d409d80e510a6222c41b83431dde0cf47e5829b25d1054e031901f1fd640943a980030012054c28590210ae23f4436c83e709b215fc80e8299058a121432d8a5b1f9515c6031902502a6142c3be8003203e3fac3a9830117c1142e031901f000600247f5975b2a3a3f4418b83e78db23b7ca68813b017a1c9c451415380c6407c0018feb1f5e054c81082b3062b1c2476f84d902bf549c80e41539f5e018c80f8feb204a1d4c0a98eef026a15ecbae8fca82a7018c80f8feb204a1d4c00180090af63f2c14d815f1dbe13640a9901d1fa23e4c2408a6482bf00d409d857101c9054e182833f142502e61ef901a80c7000c03186770012010c13184d71dbe134480e803709aa3fac05c90250ece1b6c4fd90210cb6057c7e880bd01c628b44298481106e0c547e5862b1dde054c27c93350372150c32c983712be0d2c06743158086098c03282c50d2e02c41a385211769057e0048063017240944fd9021000619dc02184d71dbe134480e80371fd60c041a182871dde0b1485883151f9502e600180630cee002402184d71dbe134480e80371fd6057c7e886e12eb60c0481082870ea20a6450982f3067e02e4777812d29b5057e05e892501c5018e00184d71dbe134480e80091fd62a3403190250006135c76f84d1203a00dc7f590b101c63bbc05e85b880c7000c26b8faf1dbe134480e803700123fac4f38887111a423c42a90b101c63bbc00280bd1fa20cec7e5829b2a11000e7f5902300c640843ab865702be407c1f38edf0276000c812850b1f960a9c34294d911851ca60a78f768007195c3f489f5126e000c393c85501c10f9e0af901f2046018c81086571fd61d5c1f3850b1f960a9c342888f118516e61a18fd08a171e6c81144e58e663bba1f3d023204a1b540af86b300c61dfc80f8feb20421d5c00483e70086098c27287e9018a051c0308931107e00a448388af0b723f2c15387290c82142c1b245b980c2010c7358e6f058a02c4adf85b9039e577a0afd02300c6408432b8feb0eae0f9c00480771dbe1c9c812815f1f960a9c34286df1fa20d0c7778909825a5362393d02300120f9c03180771dbe24247f590210eae1b5434187e9126224dc41f908f2106241c42a88af132e3f2c153862b0b2a1c9c1b18eef1fa2105449949978086019416289fd01623bbc09480bb01c124260048feb140e265a03bd023204201dc32b8feb0eae057c7e582a70d0a1b7c7e887c585fe0d04509415f80ca0b14aa94077a04640847f5902502be3f2c15386830cae1d5c3f480771269057e0af804320463fac03282c5016212043208499857a4022031c3e704c60024338951d0f8a0c7c031868d13f61b9c26f844d298e19543d085ad1c31018e3e283e7001256941698671008639ac737902512121dec26f94c7094e1b4424c80632fb524268118feb0e9a1f1476f800907ce0b4c3388043095624247e5868713fa3bbc09689f91b6527f60308a00921312ac0328693016214e436847c580123fac6dc8fcb13f21f12437d07d212d1f168118feb00120f9c48489fb203e1d64a8e804305a603c46dc8fcb2b4a2af45e8888f0e6e1cd47778f77179a273cadf834b0a1e411c80d87c52bc221ba4fdc4ab13f524267f583e70012547417f82d31b723f2c81190250e9a24243bd8bd113f30a8c80449098012552452f4709827600d4889870891873bbc1a188999fa21b7e36b942d11310f9e8118feb07ce407c3ac8faf0cc61b7c7e5829b108e40944478eef06863f4436b86f3126224d4841888b2a7a000c7c8488f8eb204d46d98365212a535a423c29b0cc65d5c4988935211e222ca8480011f211b7e8118feb07ce407c3ac8faf0cc61b7c3cdc349067a3bbc7e886d720e642ca36fd0231fd60f9c80f87590ef6139419d831b17c11396812901f1dde13fc2748c1487cf408c7f58faf07ce3b7c2728fcb0af640843ab82b329c61b5436b9025067a3f42272c0351fd6198c14d8f91110e2234447908310aa20fc87c84e48af736e400444e5a1625d6451a43e7a0463fac7d786630012134c80e803d043a40843ab82b31f22223c41f89092c3908767d7803d20463fac331869f078e3f2c14d8f911f26)) (q (ReplayFast.packedGroup 6 0x19a47e5837f061241ec80e94252042408ca14808b2e421dd47638531002d19a63328389084d19961b9865d800618ce0058cca8b8b19c449f403d8ca2114423b803c8b2b4c94b16457b909224f22b8c54919c1142e3f694270dc5133e3388446890b2d3403f8c1283eb07d40f78598886b099c3738434888f1d0c0dc826706824f921e1c7a121990cce9a687d485ab4b9411c42cf9bae2f4a150c02b0111001e0038db6845f04c409b8ed2841702c405a85bb00cd04e62c087d281c308bc12b40dda11658e2000c633126224d4847888b04de3e447e480012a1100f62278a4a8067198c83c8f5680130ce421f40038006002410587690db600cc523830b0cee3b1c38b80e1204200f4156895c807b000c004820b0ed200cc18586770db61c5c0709021148e3b1c01e8edf134600ac1988fcb00b20a84268901f0272123406e95f701110a860018009041600cc1858a471d8e1da433b86db0e2e0384810833107ce3f2a070c68d0f3900f65238ec709b250942bf901d20420b0c4b4865b2e0e1aac7e540338012000c49c8032806b3ebc14f895c80673ebc1058009000600cc76382a107863f4401e8edf006a0384429888b206209bc32e901d20420b5425387dc807b0cc47e58faf099e0c440ae83371dde0b3c8108685007a5c7c83542cf8db61da4335868d05aa555ca33858d2ae213f43a242a18416002400184d109ae407476f832b1fa20384a26826e80673ebc0048003041600cc7e582a1203e0f0c7e882cf1dbe038442782e91dde05e60bc9008859f016401784d9203a19a4243845711b22134044813313ed0a867d7820b09a2135c80e8edf0cd20f0c7e880e1289a5392105c0090006082c81082a100060024811820b06664082045c08b05430cc4167408b85423ebc1958fd10dae022c76383311f961a1418483311f960cac7e8980521523bba045c2a11f5e0c241988fcb088e407c0459008888f134c1f3d7212039022e02c87b7091a24a449688d110965c1c04583db203a3cac7ff83c125850a861988fcb05420cce1988fcb0d0a0cac7e886d7215227da166c4d3203d082e811800900061db434680331f96082c76f83e718860ccc001800906563f4405e802b05990f9e001800900663f2c1058edf20463ebc1e197ad1fa10f0e001832b00110cce76389fb094e137a168c48120fa21246cf955b203a128480f420ba046509449c94251f5e0cac7e8868d0eda0cdc77782e9110e3d5c1378ec7203a0b542538af082f30ccc05c403380120cc40014009800640940198009148e3b1c0bc902104163f2c156825f1dbe268c01597212a36407444984d110a2407c09c80dc84bf1a0c76384d709b2407c80e97430e9e196cb3b9706841705e48108003006600245238ec706160b0c2bf907b1dbe4074ba189a30cb6539c0958a0482f3000c0198009148e3b1c33b830b204a50941688edf050e41ec4d1802b009a4074795820b1fa20f9c7e5805902f2224c031951a82f3097c22388d11066425c0bc83c3204d0f9e004803300060c2c33b82d12791082e004803300060c2c33b82d1041500f632e84d709b2407c80e803d13fd0c56334803d053e016424397092a11057e6dc8ec681b7015c099810280133ebc01980db204219740048fd1062a3f2c150815f1dbe0384a2694e082bf135c26c815f203d0c5601984851d8e409436c83e700060c5426b832f007e057445f80f4890b1cfc446885511ae0384b83845a80133ebc06d90210cba00cc812800306523bbc0048fcb05425434449888904de538422dd01d09b23b7a06dcfaf07ce00cc00180db1fa2116c24292e6862b3b7c4d18314890b00cc33580030ee2409419791c71dde1204860889f114641f442a80e11dbe136480e803d0cd2115a22dcfd1204a324416a82cb1d8e3f2c679951b1dbe224c26c888904de407206dc0031f5e0f9c06d832505aa109e9738c9081b73ebc1f3800306523bbc8128ec7005e109c76f80db10a620dc52b8c912a1a2532213c00300660ca4777805709ae1364004901f203a3f2c099848717b90f9e019902500060c4417d8edf1fa2268c36c83159fe60382167c3651f95096e8119025204254fc7e5825b00b66014777425b8e926002030c05b0cc61b54a84889304b6407403084d30e96407a12dc8d10d0e096c223803d08b6240ca9785510f221e041d29153204d0396160900880c3134c19485c5203d00ce8129023000600cc81087e91262420c03080e51d8e0c547e582cf1fa24304a898eef017a3b7c1848732859f0b3c17a8c9106cb0aac8044315864a3f448608a0481cb018481287e9126e215449a907d1262423cb83901d01ca24647e540e580060b0c192907b1fa20c2476f80bd0056038a030d0250fd224c4841908f00063ebc0308fd121823bbc1978fcb05421652070c035216901863f4893511163ebc39f8ec71262423c00180091f960a84bcb950d1dbe3bbc17c87328067408c812800300c2509433882d11dbe039476395a522a23f4405e95131146215407180e1006600dc0948f2b203a5754a6384a70bfa481405a40e58006509476f802b062a0b4419282f51f963244031c2a920110186811902500063ebc0318ec700c23b7c01a80e5062b5eac7e842cdaa9a038a072cfaf0006409481180631d8e018476f8035064a0ca477780bb01c6214c44592e72f2d) (q (ReplayFast.packedGroup 6 0x35c3a68759204a407c1a18eef0f8a3fac269901d0006002c7d7826f111222a410e40d79fd60f0405cd1f51ddd001600f8feb0006002c811801705323f4436b80051dbe02f4a6894ed29ba420c7d78137114e3b1c1b182d30aed001600f8fd11fd63f2c81180170532001481086850cae1d5c36f4005803e001418d8fcb1fd60004001800b2046005c14c82d31d8e10fc04282ab1dde0d2c8124005803e3fac001800b1f96408c00b8299000a40843ab80d7053e13947634005803e3f447f58fcb2046005c0028759203e134c80e80b91dde053445c40b99fa20a6404282e91d8e221c1698964800b1b5c001800b05320d8c45588a7115220dc841890b05d60014a6b828e803f00041ba80168003000c0058fcb2046005c14c800120421a1432b83651fd61d5c1178edf12123bbc804827b0276407c7bb801f017108be000902120460d947f587570006002c7e58017053208bc166842705fe032439981291cb23bba213d0231fd61d5c32b868511310b36000836505b2005a117c0012042408c1b28feb0eae195c7e580170532600c76340d7a0463fac3ab80030016035a045c003001657ca000c0030016408c00b829906ca3fac000874d204a022c76f8ccb06460c7c16983431d8e3bbc117802b01bb0d8445488512e29022e81183651fd600043ac901f0e9a409400b86cf0d8a1ae43658299059a0b4c763808b010a3bbc0a69416811703243738521088e1d12042cfeb0006002c8118fd10dae0232000c3651fd6005c36286b90d96000c0058fcb053229ec0458a7900023b7c6658323063e09d41698d091d8e016409b802b01ba0dac81288ab086a1b9c4248d7d1cb6466404283c3118a2a4a000cfeb1f96408c14c83c100023bbc16990091d8e3fac001800b01ba122481242cd89a640747f580030016005c14c8faf04de332c444831b11520d0c777821d86c204c410e8ec68003408c7e58feb07823bbc001800b05323ebc665831b06864094000884705990f0614c800300160d8c45588a9106e242ca6b950a86cb000c00595f3002d0cae84c963885cb0ba485140c981920bfca1442a78fd651b2150c3092851059642c8844805b2b340058b26802f005c8118fcb1fd6059401690210eae0a9c15082e5008632441958edf063e0d944848eef068627f481284810c810d967f582a71dbe408c3ab901f0276536457787291ddd0cae7f59021054e3244811875705420b9432b807705fe407c7e8832b0dae120452d42e59fd60a9c81187570006002c7d78c9106462a2c1b184811156273c41b862b1ddd0a867f58ec7054e01644589022805b005c7e581651fd6408c001800b13f232440168ec705420b946599009087e0d9476f831f23ea3bbc096891e86cb324417f82d11fa10b963ac874d203e27ec81242d19fd6002c1b182e5114d0a860168ec720463fac4fc8c911f5e0c8c150901f09a6087480e42a1865612042538f93203900b60b280031fd627e4811800b06ca00b480f82ab204a171424084a1203a0b4476f81370542534c6cf42d1805a407c00589f9055640942e284a1203a00c4330848119220bfc7e8845705ca233a046c13129e100b602c89f900161d6409e8cbf01ba0dac81288ab0b8a2124168848101120234016905522490d968118feb000627e4648800b1f5e0c6c7ab88871112423c4549639204a0d0ca8a8eee85f34094155c74d01b905967f590230e8e0594810877f0eee1a1432b82a72f861a9c7778927211e420c4c682ab068601dc7e890f91dbd05967f590230006002c36489f919220be476381650ed6407c1b2831f111e263a1b2d01f1fd6408c195c9cf111e3bba17cc6c913f21d1c06e90250ed6407c09e836b1156222c83e8f570e223ebc80e9085211a1eccb5183c115e90aae7f582a70006002c648831b06863bbc14fd08b0c5505967f58c910e8e000c005877b204a12acbb28eef13fa273c021832282c3010cad940d7a116246200bc01706f6109a00bc16502c2005c76f8fcb20460d5c14f8c9105ea035c7e886d706de3b1c001800b196632c45758e790a32246c80f886102ba050c518902082cb05840b240d786de000c005839315d60bd406b812b1fa23bbc45b833720490a8602c82a0853f3f2c0b080171dbe408c7d78c9106425e5c443908f06520a7c02d8eee853f0caca84902482cb0dcc6484161802e3f2c0b080631d8e4b9c4f190231dbe018c76383572012018415582f520423f4433895a5017a16347bb816507be0eda0b2ce6f1cd609640f881f530a254f479587d1298e227c813886f203905867e580631d8e4b9c7e5816106ca40820b0c3732a39057602189fb0956150c05889fd2d550186754951d0cf61f5201fc7c930ba4df201cc5d52679005e00b803902ba0dec811832b204a3f2c06482f9094a50a4025803f065219a47d7901d1d8e3bbcb90829f00c240820aec2f902c20e4a01cc039029605940ae90231f963f44777901f1d8e109c1c389791f5e509483d90210cae0ab43aa974329e5109e001800b2c51096e659800b17a1022e6bb800b184100e600b90231fa200e41b784271f96408ca12804920f64084143901d0cae5c8404586391d8e0d9412d4669901a38ac21340399f96000c06a835707260c247d792e7001632cc6588aeb0bde14640a08b6905d200e44438f90866b4dfc19a9186802f) (ReplayFast.packedGroup 6 0x68480f40619f963b1c0008061045e05e481082ad04ba40940b58eef06523f44147825f84be3b7a147c2ad134622da0b5c2ad00b254340b58897203e212c099848d0111097619b8ec7055a0164777825d203e04cc24697ff0111097600084d71dbe3b1c09582ad00021a6c268974282f308bc7e5817904b9012e000857f062243147d7804b062a407212ec22f00c23f2c7638eef04ba4094147901f00c613a409980590002546c44b884b10ba022408184871346116a147c06302d7000426b8edf0256268c02c951b112e212c42e9725020612042738f7702d6150a12ec001045e01843ee904b0d1a1b6c3a2836f2ae2519a117cfcb1d8e000c0058feb054a08bc81286870342407c1478fea845f3f2c030822f1d8e3fac15280590006002c12e90210d0a0a3c80f813d0eb612341b594f501110a3e15280590006002c000827b026e135c76f427ba14a0a3a12ecfeb054a0164001800b000209743ee901f090204f496380898002556c0448edf005e15fc7d7422f9d8e3fac152800300163bbc098827b204208bc81290a52c7109ee7f58ec702620a94001800b214a18aa117c0010db61f74346904b045d01861ba8060843b123402c800112325c8444b901d10961364aad8ede80c3087414c8ec71f96000c0058feb00c2407c0d0827b2049068609e81a084f70d2c21f40618002087414c8fcb1d8e09ec81082db00c23fac76f81370006002c852891884f73fac000825d204a58e484788a70006002c7f582990002135c76f813706c1097636d84f90d1a08bead08744843b0dd409a41df89a20f9a0d0c753065504d67778ec71fd604c414c8fcb00020b5caac82df0d72057c370830105e6008c09a90a082bf000c00582e51fa104b62c18674802f1b6c335812d0d2e09943ee8527261616dc04285d3002d051e00f842a82731a5c13287430cbd04d601990ed1b5904be3a1834b176904b60789466820b5354b834101ab36456205cc6db04c619dc5da408da1da3862043c1d52e8d02162278451135101b636586c90161001e0038e2880c30b7c2bf405b82721a72019c79f3061007e3399766802f43b4bba4009a1da4c1a000c001002e0cf40008017064a002400f800100660b1c8109023002e0c943bb8feb0eae23940014033802e000419c8001002e007c192843f067a197417f8edf0006002c81183251fd640943a6803306760bbc777812d06ce22a4485805b0fd2408202dc003001629ec7378e6b04ca1a4c33886d10b6e46640364033a0460c947f590250e9a000c00587770ef60cec7778ccb05fe3b7c0968367115622a441b890b1b7213bc763401f9f5e408c00f8017000200cc0018feb0cc60cf4812874d00160412019cfaf01723faa00fc017064a000200bc0030016408c0008fd10dae005c3a3801f00663fac3ac87570e9a407c810902513f60b1c2e283491d8e12042508eef00ae407406090b3011a04c43308031113e228c15d907d109221746cf8459010e39ec0804033803e005c7e89023000229543a386d70e921d2c810901f0d260cbca128c431dde3b7c24084a101824074175889b1b3d007e00b80030016408c000801f1fd60c6c3a681351995007e000801f20460b2c81080170e92295200fc03300b6000452a80331fa2408c7d7801f000100ce001800b19960c840008a551fa2408c7d7801700021d243a59021203e0f1c14d8ec6802f000400b8061053200cc16182c51d8e10fc04283451ddd00ce0308299002e408c7e886d70006002c0008faf0cc600cc7f5812f026b035c812412f86c622ac453888b21062a2206bc347087d01de455888b0a8d00ce14c82c900663b1a030cfd10006002c811800100c23fac06b83491dde42cc03b90832042229c24c836281af01848118feb0006002c81280772042195c06b810586c622a4485975881af12647f5407780023f440308feb00061a4c1688981201101868118fd1002e01dc02d836f201241ec80e80d720420b040308ec681af50944188ede80ef00047d780771fd60c6c64880b985620acc05c40779fa23ebc00b800114aa408c000801f00b70dbc648401fa0120ad4196832f06f63b1c2208eef00ca52cc8608f2b113e0eccaa140178002007c14c801705860b1c1628ec7010a3bbc1a490232042195c7f582990006002c812868303420d8a00fcfd10006002c8118001002e007c7f58ccb063e016c1a48eef2166420c4538367026204d4763901f13f601da02dc0030016005c00f8ccb063e4024001800b1fd6000402d8cb3057a0aec05cc15f2041016e8128feb204600043bb877b078e0414763401f80020cc4000832f1dde409400b8fd10006002c8118665003e3b7c66590b306e22294593883f025604bc3f48ec7203e0574810401fa84a38ac3ea40178006002c0008ccb06360cc4001800b1fa23ebc665831b204a408c33190230dae00041978eef20e64302002c0811d75000600b82990006408c7e5800b0002007c7f5800501ae016c8108757053e02e202dd0231fd63b7c05c825d0006002c7348e6d0532016c09680bb214e22ac453888b106e212442c97972a16262c0808faf0c621a2410281cb05a63b1c804802b2a6a0f6c41781df03ba05ec41e40d79fd6000c0058fcb20460a6406b90210eae087477782d90192051c1a182f91d8d0876001800b053d035e7f590230532)))) (q (q (ReplayFast.packedGroup 6 0x2b3c60b8c2b1dfa309a0a9c205037e054a0efc401036106863528e9882f306e44ea856a80af0d7c1fb805682d725c4603416580162fe20afc5bf0ee505660058ad12c1e0fdc9134155830e0654c248d7482a7168492b81951d6505360058bf282970d6c86e4139882610ba09ac86b0d6a00a2099c5f72f9104be636800b178104760058bb8820b2c440058ac281cb2b640058aba81bb2c840058ac681b70fcc5f340d7840a3162060c575250502e6a398e2281175b1c40c40899a4e218c694407790c63002031c00b06b60d7c55e4059af0230a202bc1c311f2475a025c4170f1e17043c940358a225a6a017c5112e7d005e23780098c0e1f0c997912c80070474069400180c23b1c004801700060ca47e88035204200bc812800107260cbc0a58fcb051e3b7a000c02f204a0024000800306523f44763831106163b7c7d78cf3132900d6004800100060ca47e8801700c23b1c1978fcb005e409401a901f00963b7c6798faf06160554aab4035805e40940048003065e3f2c00083291fa2005c0308ec709ae056476f839319e60c2c7d7402f80120cdc001c00900c23b1c001800b1dde01dc80f80352042123402b902509d21d3c017405786623f2c156821c806b01dc80f8ec71dde01640308003001600d481284e900ae2c9459190612d19015e03b901f1dde00d481284e91d8e002402c80572d0e018c7e583251d023f42031c0030016018400b8cad00c63b1a01acec700123bbc02c801700c2000c005800101120c2c1b8803515d5022634687dd0db6519cb5683350e8901de76380091dde016400b80610006002c000807701120e4c3608aea80ef3b1c004800109ae3b7c0158eef00b2005c0308077204a02241c982fb1fa243048439714811327840044077802e00240308ec70006002c000807707262bac185803480ef14cc3ee405982660002017cd6320c235a200bc00900c2022a004cec700023fac14d80091fd6018476380030016005c0178fcb0692409402c9021057e1d446594059802e00240178ed11f9500be0308003001600247638feb054a2bac6588cb3002e00bc80f850d022e32b2017c003001624ac575401780123fac0308ec70006002c0008eef00ae00bc00b9021057e32cc3a890250db60cf434b80770cee15fc09c8edf0e8a139c0bc40179fd63b1c3d28059203e00bc0048feb00c2000c0058001196632c457587530a1a05c481280171959016600480010cd600bc34986d11fd63b1c3d2800900c2000c005853315d500be7638eef00ae3fac001800b1f960a9401790210d0a09ea017cec71fd63f2c15280610006002c0048eef1416000433580d70db61a343ee80890682412c5da40099fd63b1c000829b001200bc80f8feb20421d6c030800300163b1c24685951ac50026004829900b20b1c19d8faf1fd60184001800b2f7641bc000826f09b2407202cc02f203e002414c8feb00c23b1c001800b1f9606848128ccb0b720164001800b00020d8413d88ab114e189c316888b2106151ca688faf062e3b7a017c0091fd60184001800b005e0d2481280b920421d444958b2681730024017833b005e0b1c00080610006002c26b97ba805f3b1c0008fcb005e077c810402f9d8e3f2c02c80010c5e002414c8feb00c2000c005802f01824092017c6db0d1a13e41a18745069604bc05c8987029a5eea004cfeb00c23b1c001800b00023bbc0988009204200bc80f875b091a2c9c6b1817109b212c2017c00920423fac7778299000200bc12e9024805f04d47638eef067a1a5c00086db1fd604c402b829900ee19dc0b584e702721d12004ceef05323fac0308ec70006002c004902501ae0b1c017901f0ea613a427f8d68805f000426b8faf005e3fac09880030016037476f40d79fd63bbc8128ec70262015c001800b1f960306343827a80133b1c777829900123f2c163833d00ef3ebc7f581310006002c7e894f106c218a403b40098d1a000436d866b1fd63b1c777813100ae0a6400480850112099c06086550066519a044c15f1fd500267f5868d00021b6c3358ec70262015c14c80610006002c04482670182519c30084d709a200240dc888313110306001800b00020c14180827b06c23b7c7d786272d2222aa044cfeb0532057a030c0d706fa035c030832f1d8e0004777813300c2035c1928fd101123b1c06080e52041030612f80d700c23b1c000866b0182054c7d740c186de4f22044cec700c2035c12f8eef05564094060902100ae036c80f848d0f9a15ec04440db84be035c76380611dde0aac81280c12042000426b8edf00560412060c057000219ac8e38481064a3f4406082b3203e13a4044816501b50ace240800109ae3b7cb92884521064302155c0d70662018212fc37501ad04ce099812b04bd04167638eef00ae0004268901d2e86041214fc30120f50a6e09b813d04bf3b7c26b901e84bb1344531422f837e1694976417981761cc4853416b9fd6000c0058fd10182040c42c90a281af3fac76387a500c23b1c06b8eef068a10fa06bc0d7204a3fac098843f06723fac001800b2a0e3f42030c06106fa01843a38fcb1d8e000c00580011fd60a940b5902102f24094b1c908f114e0da409b825e82f33f2c76380611fd605ac8108685054a0164001800b00021d9c80f813d04f505ae1528003001600043b2876f204a) (ReplayFast.packedGroup 6 0x17b487b428f802e0a3c69642ab8bae16142b2429b8bda2fbc69781bd0c1201e2147cb8500ba43445f781bd993e4a6c6954079993e2f7c693405d802e01e4147805d153206f202ed0d1149a005c02e878b05362fdc5c6894918c10a6e02e87b10f16434452685f10f924f3c00b8b9f28b61f7c3fe896111ce156420f90d1149a0a6c0ca89ad1356033a14dc9d103790a3e03c827b802e34b203cc07921a2293413d878b051e0a6c5c88a4517f50a6e8688a4d053626840de429b8bd61f2452294791222445c3fe8bb90fbe4d7c6fe428f80f209ec3d8878b21a229343e4945b083e0a3c14d8a45136606f214dc9db13b2033a147c7df12ad09ee03c805da1a201740dec7c927ce10740dc81bc80f31034200807917dd09be2d692ad1bc101e62008a3d170a28e43e485a5224a070c488891321d21abc8cd827b00f228ec51f87c90f6616b440887d90d724624137882c84f71044210923f18b109be3d987c9147611dc3c483bd2fb501e66958a45240e0654395878b040e08240f18215006242f469391b300f1097e1a1831c84bb06b48f642258a722be210ec07f140646ca0efc5450be224020bccf6d2e9e4cdc15e8f86825b1cd420e8a110e6a488c20e93fd019e1754096416b87ee0fbc59d4159839644ca0a6c5ab1d1d00d63f08bfa802f17e400b974b306e041400b8035001660dc2da94a91a52056401a80170b6a17e430f8505306e1f240a682051fca25640b58f090fbe1facabf878b00164a24698416b806a002c8238017306e349a0acc0170bf260dcba58105006a002c00b85b5295260dc6949047002e60dc2fc86590b6a46fca54803511ca002c309814d1996056420381b082b303f4102800b2a8a089444088ed02b2199cbf6414d802e60dc2fc8659122e00d600b9837006a2fba09cc59f01024d1a01ac0170bf25d2c56180170b6a52a45f985f9002e16d430f8505006a05e40a6835f0f923f944608138829b005c2da91bf17f100d60bc85f9002e16d430f8505295246fcc1b974b208e00d45ff8c0112aa302c0b5846f09ea23c4442841909ed00d600b85f92e962b0c00b85b52952053400b98370b6a46fc0bc8bf906be256c01a916282f317e400b8659177105666b383eb1ac9005e7b4801682ab35f40058c2682a731cc0058bc481bb1f242d987da80af5ba4aa240178bf2411c2d9940d0c3e52a431181b9002e091421d83dd086e3a3402b80dd154a2ac45538ab715722ad439087e112e503760dc8e8d0a0a16cc30980dd171e054c0d8840117222e4c10283eb16e5054e30981b108022d4206ecb35169a2d0c5a08b4916961c843f080fd2cea1de41f589590f761704b5987d680af17e42d98623002e10dca069047295206e421d8e8d0c26015c06e81b1208e50342fc85b30c4609141ee80dd1626169c30f850529522c6c0a995c12dea5144526887f0f6623842ae87d52ad2254434f84530bea123c2378b2e82a72b9456e815915c503762fc85b30c460f74a54940d208e2b445638ac9159a056456740578bf216cc3118017086e503482394a9037210ec746861300ae06c406e807f0b4e17e42d9862307ba091430f850529525034200815502f206fc0a98a4d0f6655a42ae87d508a646cc34f921682f330fc6328c4502b31f84236415580fe169c0e18c63040a054c52687b30aba29248b785f51b0903762fc85b30c460f7412290470c26077c61e808990d2338a02bc5f90b66188c00b8437281a411ca5481b908763a341ee824500ae01640448be918322efc1f98e3481132ee45f283f311d501662008bd880af30446068c13177a1f8407e9126802f17e42d98623049e005c02b85b3295206e451d8b3880af002c59e800b0bf216cc30f8623049e005ca5481b90a0a5034823805701ba2b2456685a707ee070c4218abd25b6002c4ba87c9081620442b54057802e17e42d9861f0c46093c28294a9281a411c96d840b00b2015c03bc00b17e101660058c15181e0b9c2d383f7038605e48eb87b110da440c9254017802e01645c285b3295250340058b43169a2cec5528b4907de463202cc01700b2184c0d8405997de16cca54904700ee25b4082835f00b101dea068bf8802f005c3fb88df09e1016602c982318250166796825c802f503400b88d5167e2d2c5a68aa516fe2d2200bc5f90b66187c28294a9281a411c00b800b1242016406e8b231656294401640598bea002c2fc85b30c3e1414a54940d208e016403b8d6d1ace05546ba860508de169c03f81c303c645bc86788670b8e601a03bd0470b6652a42fc861f0a0a503402c85f500ee002c2fc85b30c3e1414a54940d208e35c46b18d692fb61ecc2d3807f030e433c3ea87bb0d3e070c98d85c722dd016600580591a6601de00587e1011101660ca85a10a8a002c6bf8d631ad2181c03f846f03861f0c8c840178b6652a4a06821d002e2b14bc08ad0802f50342fc85b3208e52a410e801700b25f6c0c3861f0a0a01dc605848512da056202cc059180d005ea0690470b6652a410e8017158a03745648ad1162e169c23785450011005ea0690470b6652a42fc821d0c3e141400b8c1d00ee307a00bd047281a16cca5485f9043a187c282801700ee302c02b8c1280ef1f8412e977100ed005e2d994a9281a411c00b425d97fe3bf460640178b4215146038c15181e005c614421d9812)) (q (ReplayFast.packedGroup 6 0x16b43f085ed002e28741c58b850b4a44944878911227243a454a87c328ea206420887190226027c119835306aa075c5b382ed0a4a4e1202ec7b30bda1004c2893490faa1b2402e8b7115e632440658ccc843b04fc10e95890fc217b4695859d2c0e0ab448789110f1a44e488b96b50f86206436a8a39147a1d1cc1d88950e4a34a210ec2e5027e0acc00b82590bda1d1c5c28a3d147234ac5f7840d162229140ca91250f1a243c488891303d243a4357911723361c3492b82150e565ad410180d508a6137c28f85311a52349c10e949b14650ace526859d08021f8400b82ad0f164d2415942e7947628fcbe842e5827e03a42f6903b1222445cb5a86ed121e44e43f085390f86206438c837f0ef50a162dd916d0faa5b9c3bb40ed88021ecc2d693490faa0a1407642df99b654fc7444179888610440bc42db92b2339c4b042cd98de002c5e1413f859a04fc168c017128209ea166c401027e005c669405d88020172165c8c112a641a489c85c10b7e557a09fc2cb027e248409f8bfa859704fc15fc40119ad0a6e2008d32827f0a6c165813f0fc244ac4b791770d46002c15f8b488597004c14d82c580162ff215fd8512076307214dc0130536100415f8cd908022f6420082c3a52e30ea15fc40119b233542008bd908020afcc288a4d0b3a285c50a8ded1bb50afe3e187e116e2169489281c3055a243c489878b2272466c82e8819199e1c64092904b0aba5a1c66691b315e50a6e00982c31a660a6c6389297180d0a6e5f780131a660b0c14d98511a56167415f429b80260a6c69942c1840a51e448890e924ae0b0494942c39a6634bc5f7829b0f8661443f08a3f147634acbe8859d162239e4156890f0f1644e47de905d1032164ca108d288537332c3e187e10bda005c5c291250536243c4889139222e0db482e88192d6a34a438c874d2d0e09647ae42c1830e5f6c074405d80ba289215fcc592b062fba02ec377083660b2009c05d0016004c13dc01717ed006e3d893ec80271f2402e800b084a005c00d827b0b760afcb7f80131f7a614489e83cb0aaa4eec4b389cd136e216c4dc42bf80ba1094206805d001609ec00d8bfb0bda002c5dc8bf908260afcbc4859d30a22fd215fc4250bda002c5dc84131c4a04141b881cb002e0d6c6eb82751c2e2fc42d1851326ce243c83481e90446172c2e690530e9a55e43cc8bf284f7017400d809380162ee4b578b3c80370174212840d01260174005801b04f62fea147c5eb1c49006e3e4801b07963ef213dc5ed0f926144005842528ba4a545fa8bf9020a2fcc2a2859d20765bf4712890f07c20fd41f18bc923c609d41b68e1717e1028e15f81f11541024e02e8425081a01740058425012604145fd8b3d0bda002c1fb91672dfa2fe2049c7c900ba002c8b3837102264a5421081b910d62fe45fd8b3d17e614342f685a52ce6243c4888913123607a488b88e12336232cbe68bc904ea1c7c9658bf107ee45c42378093030e0b5c17082930d3e1b148c4848f2fb620b45fa87190aa6119202ec0a300ba1004a4795410f924f9c20e81b9142a4f92051c05d01465bfc00b85bb0f9244f47de83cb0036004c2aa93bb12ce282c1e4938706fe3a1a009c013002a259a00dc7c9227a5bfc2dd81d12de607ec0fe89670476006c00980b0814709ec51d8d3100ba028c51f82c1081a0a3c00b82551bae61443e485bb05861f643c587a30f620f2c1df83c908ee383479b82c505ee0c3c1968efb1e7a3d2c7bd90c71ec10b0e00b82551bae43241e583c903ee3d0c7b68db9053a3d22160c05d01460b0469885bb0f921f643d887a308ee16ec3e487d90f661e2c1628c59058616ec3ec878b055a34ac2e6914c859316746af42c5882220b43ef82ad0587167469542c1858201743e4868d0e7645647de42c1881a1f2402e85bb051e028c307801706e25d8c2088fbd30a24df413887b107923f148c4924903760b0c6be8d650a260b02161ce871bad0a3e13d8a3b051e1032160cc0902a635cc1029414851f1f2402e85bb1022028c00b8275147e2fbc6988d2f18b2072c2f78205051e095408298512c32146473c8d2b25d624442ce8873229a0db407b90e9294a104470b871f04323d6c23585531ea50a3e10285ef039628fc3e480a507060b5c70b82e11a4e1a7c35c85a30a26524c8c491f31222245420890e9128e20b410d8719067a035447b875c8147005c696842100ba07442dd87c905861f641e5936f0f621e8cb798a3b2fa20b04c2880a308ee0a3c41696dd09364ce2161c05d2de628ecbe882c103a21f24c2885bb01460b0c0fe81a903465fd49c685e1016e545c14742c380ba28ec05196f32fa20b040e887c930a216eca63828f881a327c697810506ba1464147830d061e137a160c0171a5a01742dd81d110165bcc3e4842105821f641e583bf273a061451d97f485833c8421085bb03a2202c3e48a1b2de6183c00b86cf2d1a150c15f818703462fbc2f7861b121e24440f490e90432080c2e58239271a03dc4c38a6f220a29ca15fc6cf0d724dbc8a5939d1b7211fc0fa8e711c420f7c72640a3a8ba3c8421096f30f9216ec0e880170a860afc3ec83cb077e4dbc0c28dff01465fd215fc7c90c1e12a435686c30a9a11da147cfdb1fda0f7c716405d851e4344526840100ba005c159cb7119a62f6494d8c90855b) (q (ReplayFast.packedGroup 6 0xf0610185cb0b9a08e49b58125171101561de8a4d033e167403781b517264d845c88f0107ba01521dec06f16f50e36364960285570aac2d29423224a244c8cd9045056701bc26142aba84623520ebc5ef0a1a186c4878911227243a4915905c837b0aac52640cb80263dda03cc0132c4901be1de806f0026002c03c87ad071a28fc51d92db1a661f0c0eb92510b5a061c90d8c9f04fa204a03cc3bd00de002c1c685a5224a243c89c8079147634c406587b30b5a0dcc8b38d332bd61f0ca3a881908221c640de82b3193d06f60e1800b147628fc89289132336169490d83f9303a061c0f38105230201cc04185d71a4e14fc2b740cb8016070c8928913233616940de8d2b070a1b2c13a819525ae0b8203cc38d224a244c47085a5077a01bc309800b1a5e34c41e087c908424a5404f8d290a1a0f0c3d980792596032a03cc00b0bde158403c43c38f92002c51d8a3f224a244435785a50bde06f4695836d04ea29141bc80250f1606cc02094b7057e0b5c31e825c8783002c51d9125121e44e42d285ef1a6657ac3e1947520ba4ca42088d290e3204940eb87b307820db415943c180f2327caf293c51621075e00581c3224a244c8cd89110d5e243c2d28603037a34ac522878b03ad032e0658d26877f175c8d1427d8f5a1fb43f7838b1cb609f464b41d78016065439581d703c6114c95c8d26877b01bc319438d80de235219ec37d069101be037837d08360d22159c27506520cac0c081af05a2283a155c2410836517c1559462822304449a4429b84ea17bcb4596b50f161bb419597f11f5501be037829a84bb0a4c19e838c80df01bc20f80130f925d8c0888827087e43942f3976a80df0a6c892891323360acc0378111038660741de8ca704ea09741c5832923661e1c85e8d3a877b01bc66a42b380de508c58d406f8566184c03743338d720cca179c45105e50e4e00b902085d74e0c175438f882a266a0c1c5db03050b2e2c482ca8717004ca5c43798026562a1b5c01324210da60098c38825b0df40964225871608920b5c00b02d50d9e00981b086cb004c3c143638b6e22ea1b0c0131cf90d6e00987f480eb0d5c03a435980264f2a1a4c013087d0d0e00b95c4825f2934097433b8f8e0f0a19ac01307a50cae00983d68653004c1e8432580260f3a190c013081d0c56009840a8623194c1c7430f802657d2182c0132b350bee07e8eca85bb0de416e42f98b4e210a145c3a505150bde009951885e70fec24942eb87f612ba012c01300490ba600b894285cb153c23841838a9e060a165c57d0fb50a362c78dae84df1f2c924421d883a200a04ac5ff012908262018f24840f100ca0041c1871e49f203dc0171fd501d61468eaa80df09bc14d806f19b204448928913233617bc00993c5038632ac13a825d297246cc3e3821c80df09bca11829b05964494489919b0bde004c088806f278a070c654827504ba52e48d987c7217a34f2037c11106de4494489919b122243a448791390b4a106c2f7860300261f840e0806f04ea0974a5c83d70f8e42f417282e9042e080c2e385cb040e082411c936b0376078c8d9807b00ea290452188330f864ca447e871d08e50ba628c9125122a251c489919b0b4a03547d586ed0386078c03981370ec50b9607b811f024a00bc9898543238a34d2037c7e10f8641749948ca10e3204941aa806f26e107060e0912485970a6c1378111224a244c8cd841b0bde002c9e281c319220dd4221897f0aba15848d98ccc84df508c58f829b04de0b2a168c12503724e2a15fc01304fe0f5c023831884df0dbca1191251222445c15f8b1d0b4a449448782d10fc2244c8cd88e112221abc89c86030222070c3e1905d26522c5438c9139097e44c49a985031626164c13781d714990b4607b812526ba2c5215fc5ef0026143428982bf2d6a1d647f542cba8462bca15fcb2f22622cb2159c41b00261eb493893cb087e509c1b78033198d0a6e009841b087e0dbc5b842858d8e5462135c705149909760098187032a0f5c3d98a4c843b42f469f41118f161ecc5228a4c808b12fc290811123f6084410780450051004e009821d0016101c5ec4233967a1a8c5fe409b83a259e40d181a92716026a10ec0130806101c66541d78a8a065439588fd0906078a09fc4170595004e09f800b00262fea09fc0131a62004c15f40edaf422fea049c37329d21c1c142405d83a209ac959405993a6002c53b401380260b4400b840119a5004e0098059058a004c02c829b0026336402cc09300ba17b409f805900162ee420b8953223a10b43c5913528ea0fd45fa85a3179206b45f88b672cf1016602e80ed252e0162076cc3b08023162049c05d01260174076813f03ae005c12887e11eda2a1c2d29125055a24443c590e926921f5436480b51d4a0774949894481db03b402cc05917dd03b602e813f01da3164b538b8481db10041c88c3b16e203b491f897f2ac5075e5dc96a716790176009805d058a004c14d8cd880bb075c0e8821d00ba002c0098ac3001610944b691f128ea0d642ce85a317922fd44868bf0843b075c02e800b138e270cbe841d78fc2017400597711679032e237826e80bb08743d985ad0bda04fc00b805d17de032c588825d170a16948928911122643a48cd8a9528ea5a842088c9f16ce08ca065c21d027e01742068bef0f66) (ReplayFast.packedGroup 6 0x184c00c81871296114c01c8c9f04fa204c66540398252002c040835d1996051406a8dde803318043d680130b76006419a80b704fa1e1c3e586fc805f0114037800b1476205c06c8a3f009e17bc694850f0c36243c0f49139005e34ac9a084532dae349c9a285bd010234bc7e18c9e805f17bc022806f001634a4287861b12221abc487913903d228ec40b80d9009e00bc67a819f129650f466584530f1600e40eb8d2f0d920dcc9eb40399a5216ec51f8a3b1a4e1c542de8d2f243a4864406921300720c4c35e867e805f17bc022850f0c36243c037800b1476205c06c8a3f009e0744009836b0f5a34bc01796b101ee104411c928b0e2a332a022c06f001628ec40b80d9147e013c0e885ef16220114173823b228a286c9a09251034a06ac4208a5d211a1ba401491e90bca0254694847d2bba0dd204ac817047607448a28a5d0bce1f0c51d8a3f1082104492881a523d206ac50d8c9f012a04341e18347065a5bac1584095902e349c04a85a30a0e5bac89d4045809e16ec17380d900de17bc0058a3f020a08ec52e85d70bc2179c107848b036e527c02285e51a52071c2308d26838f531448791d903d244e42de8d2e823f10449ba40f387da5e7206cc06f001634cc08f80d905420c4402785bb00de0744308800b1a6233d43778d2b0a92071c1cb80f31a4d071e037800b0dde34ac02785bb03a217bc4878911227243a488b968b0f162a549ba841104721ba48c1411f854201bc0058d3300de013c2f7800b1a6204143f0823b02260dfc3268821246e104428287c31a4e168ca0e40f385560bca06cc2e7001601bc1508d33009e6144037800b1a560364c1d8d2881b340ec487913900de002c69887e10f86206438c859d28ea104448890e90a8a28fc51c8a3d009e07442f786030e4a1c8c08f870f0472080c10880d90b9e13ac25e84ed199623f41b9870d039a071c1f080f306a60d5441d82ef052a5a7c8ac8eec823f40ec487913900de002c69887e10f86206439187250b3a51d448891170bde5acc08f80f7082201bc0058d31147e28e451e804f0b76074430883cb1a4e026c95285890f8e577c1c58ccb0f8e0dcc1408ebf05de46621e5d03b1222445c35790e9121e07a42ce85450bde002c8f19105039a071c1f085cb097a0364417883b199624c4b4f83731fbe5a043fc84552eb10a8602785bb07960a8403786130016013c2f78d33062a34c46978cf50fc21bbc73c8d2b12223ddc00091170bfa07c498c87fc854301bc0278315054204121e5c2e70016013c03798510b7607443088a3f1a6634c46978d2b0fc239e42ce890f22721f0ca3a905d265210446948719024a08e438785e10bca0844137850322625bc42c9802910162afa173c00b009e01bc1738b10879317fc3d5934123621134728418f831e58f2179c5310bfa11742b082f30f4221da1e3c78b241d03ce00980f2878714fc41040b7a6de16ec19587d905a60062058c6112b1a0b44bfa82390bc202da033c26904c60ca200cc5bb26de0cac19a8043016200641d1854d0f8e019a086c029216e04321dec6150a261a947d042d5804e11349a081b6854308ec7bb41439f463d8a037c06f2b12013a05cc41b017101be20d806e82433db47b183db1e9101be02794ab040608f40e8806f20b20b5415080a10812013c11e94ab0406074411b94730bde08640a190e91222186c1cb8d83150229fc09042a1809e07442f781ff03ee166c0c394a280df106c02790fb05aa08f403791751eda3df41ec8f62828717bc8758e7880df013c11e81d1046e03dc8658cdf00e643ec0208187025218442f7801319da01bc21e8a4d06ae167481d893b1222246c3c586af10c20e2c2ab8143148e0a84229850509bd0ac67fb8ecf05623ed21bac1d106e90af680382bd1fcd0dd61188fe9096d0b5602790fb19be010411e82b30836515ca39898305a101be2a687c700de082a159d729009d0aae3e592ae85230e2c33b836880df16ec3d187c7093d013e03797b50016013c5c2426b8a2a143c69392a31a5101be159804f80de288402785a5224a244c8cd9045009e0a44155806f16020b541ba9349302609aa1bad1251226466c1ba42d5852201bc02782ab1986101416a83811e250b562f78b0119fe4f146494291809e01bc14891251226466c2d290451a010a4602791251226466c2d2904505220ef402791251226466c488911700de340c16a8375b03a324a148c04f224a244c8cd85a5208a01bc68187e1077a013c89289132336243c89c806f052233fc82e81c319f246cc092963519ed0a4620d83bd0fc2013c89289132336243c89c806f030e065452685ad0f86607440c8cff144e28a464987190e420dd467c8cc3024a1c3c1aa835305220bb42b18028877b013c892891323361694155806f208a2c0216ad787269101562a48cee809f01bc510804f171e01541558aaf077a01bc1e182d530262e4216acb930f8617bc3f082d5121e244489c9117103250ac3ff43c3955e1b243658b87016a2d9442f83f11d850f065c987e10bde0b5448890e9222e086447787fc85ab16b4b3983970a1e2e1c2148b88809f01545c9841b05562abc73c8911222e43a4487913900de17bc2d6804f172217fc92887ab2916061c0ea83c10431013e2d689a513421f843fe905d0f162e24b518a951bc2049411a804f05a9))))) (q (q (q (ReplayFast.packedGroup 6 0x1abc07f805d01860dbc50b93e11c91030e0028a4d040a004c061410d839e04d2002c00500323192002c5ef149a167430c89110d5e03fc02e8019000a27bc9f04005803200146338a4d0b3a0df407640058032319c52680ff01960064081836f18c60444526859d0bde00bc30c890f22720064488911721d21f0c994871b13da1c744f4893b2d3e235c35785570fc2417462e80130c260854b5a829b021a1d346cf89af03e20012088c59d0bde1864487913900321f0c99487e120ba31740c3810d8e32004c2ce85ef0c32244488b90d92d6a1e2c3a6832b1e2a4ea48424103803230ea07fc103005e29342ce903b021603fc5bd410b9226466c48890e9121e41a41028195037e4bc4bd997508207006462380ff805e004c30980190252288a075c0190c26037a01ec63f0079036600995c6812b048c04a40b180860104195405d84d2098c012402f805e568c0178a4d0162036402e8b1e81bf06d41288f0081b30364526802f016202cc1ea802f149a02c406c82050cf2017468140d98c26006401780bb149a02c481d80d9121e2c7c58e90692272037a05dc0eb0175037e102827308220cf206cc01301b102c600c89eb15ae27bc0598c6501fe319c0588c47033e1e5ca1e88fb102a5db45aa80bf0c1e02cc1c887c9143e16ec86495412dfe44f49cd872f0eca1dac17280de8163006407f8c6713de27ac4b38b55032a044405840ff803202cc632859d26c2311c1c880ed9bda0d22075c2090f5a56046d3978b272a068c3e383a30521037e2dd91e7048e32e419080d101ce097c44e40d1abaa05840fb40bb8166094410340b78032311c3778c64805f00bc05b8a4d005e02ec86485bb291e1e2c49d8187060a03444c293e081a3004c70082471e3a03441438e0a817702ec00980190c2603641288aaf292a110206cca4d040a184c7bb806102ce030e9fd914c817700bc00c80132b3a30ea05bce03083a00ba051c3b51de500ce123954e805f2934017803300ba277c681405da7e62932019c033005e293400c8c4715ae067c123816f009f24ec7b683ab1ec500ce0178a4d036a00cc81d891121d2277cb2e8b7a8067006481d89110d5e2d5462381952686319435f8f00805f29342ce8019005e00cc56b9583163d00ce0098247006649c43d68da72a9e4744a1380670f8e0a12019c2472f7a38040098019009e319c10280332299013e2dd824719721674ac180190bde318c4f58c6513de00a4027890f227230ec1c3811f0879013e30b86150a1a316c0858c5c80671044a65402f8026293400c8361005e49c43d694272076243c834804f18ce2e4c58f97c5070e0bdc01986c6809f293400c903b122a251c487906900261eb478895810dda49c434f836125062b5c4f7804f1e1a18042908581101e142c27d404f98c6317428691ce805f29342ce8019014600bc81d890f122641a48cd804f18ca2e4407681bf25e2599c0f180f701aa0dec05b404f949a0064017903b1226466c48890e9121e41a4051859d009e0e1c02e8c67172608140df92f1032a5d440f180f701aa02de039852102e1017652680a3005e017402740b1a43630ba02ed03b12221abc02e872b08a61f8488b85ef0a4203c483384de80bb006489a8b54805f293402e802e814700643098251155e2b5c91f986715e5017652680190bde02c4051805c8163006481d89110d5e43a4487906918ce2e4c5338a6b040a48fc97881bf032a1cacba893ef006e0bec1ec817a8147006481d890f20d2028c9418c6281471f8481d8911222e43a448791390bde1c842868a1926d64ca406185cb089612ec3e087bd0da6504c00c899f16aa03fc4828855031e54044a5803701bd017663282c11721013e66c8019058500be2ce80192076243c488891320d21abc8cd8b8918ba065439592f12cce02ecbf1803701be4b840814019805e013c2dd801903a201bc0058a3b147e34cc3e4805d1a56152413589b5062a028c010901f2f321f4a051c06f001634bc00c8d33009e01746959851017e00bc69883151cf224446e88a3b147e18443e481d10ae20fec058854904d6184c05140b180aa11f493440a38252150c80f405d80de00640058d3325b601bc00c800b1a6628fc51d804f1a6201744b386ef19e90176037800b1a620064699802f009e34bc28c8e790dde246c67a886100ba1f2451f8a3b0b760744210809b193e0d74051936f1bfe22f2051c1d10352068c058405d805e184c005806f1a5e39e448988e112221abc69886ef19ea332c28c859d003234cc3e4804f0bde4a546938d2f0f9228fc51d81290b7607443088d290a86108402e8045193e09d41b680252cfe253c05188b4808b0204c3b402f809e0064037800b16225174699401980de002c51d881701b2006469587ab005e1584693402f80de002c51d881701b2006469592512682114c02781ab034a00bc02285ef125e244c4708ccb016e0f2469740b7897e168c28a8a3b147e046c01c8c9f012a00a4176821101d6034a04ac47d2a5100e604088da80330064898802e8033011481d891121d2243c89c802f025201bc0058a3b102e036402781d10bde184c6938515024a006467a819f1296332c22987150c022ddcb4780d5042e080c2e68239082255da00cc06f001628fc0278a3b06d634bc3d680131a4e145481d891b10c204a42dd81d10c22) (ReplayFast.packedGroup 6 0x552403641c7838e073694b8c60838f32240e395cb076d06a614e8eae833759ccb0385190b4a2d2206cd59d03360dbc05c824b158603643e181a9087e00d4208881b12d6466c59e807d07f25a8476185a1016a14ec52641a986de2b0c0d483f91fc20d745fc41a98172066c1258b3c81b32d34a0683f901b23f820cdcbf7018602e411e8bb92b3a066c561819f97ee2ff401a84190ad2449c9c48bf2833702e411e8bb92b3a2b0c5fb818f97fa00d40c785c10ee5063eb708bf882f73ecc80782b51d9902e60bd80b8831b4a5c5d640b981720dbc0c7819b179e06340d4419b800602e45e4418f8172048c20f8e0e8173067c0cd97f901722e341fc818e838f2ccc1ae8d9283530d9c21e419f97ee066e05c80030185063e1b38f6481730dbc05c8179802e111205cc1790172000c65240b99c0a43ec66f8041137226ec05c418d8836048a0bdc0172f1d05e61b7817882df0b7c0a2c5bb01a21f543eb95a526d9049687d8cdf28ae51cc02081250c9e0b4209acbfd226a2ee2095cca9252e32aa091c9b100060b3a08fcc61252e355a08dd70d1719044600181b0821b09041c3972c8207101407f802e81f3101407c40ff8f5603ee38a880c81f31c54ae18a4c81db00640d840eb84c6099c386831a81b32b441ae8c2881872cf45618bfb0b4a60748ce960680bb01745e7409598562f14b538b4a80f3072c20c8ee3238101765ea8b372d4e2eca02ac5a5037e4a9ca3c404f8b4a06fcb5c9478800701746ec804f1aba000c03c85ef2b06382426385a30a1e1c6469e93a91a8d013e02a802f0b5a000c102805d00f217bc04a804f078205bc8b6833b01b21e2c0618a6d14d21be407582f31a7d03ae0e596cf06fa38446a440d99bc24d2484680ee818708142f787e12d161724156895912c215b483491772d7e088202ac00300f217bc02a8d592dc2357205dc1bf1a81015605d800300f200bc02a88910ac2061c3c592931b5621e448889631cf25a2c6ad40558b5a08142f7929714d6299c6ad8d3f0a3239e440085a30396244448992ed2d9e43a488b88e101f603e46a49293043601540c3819b031a04ac54a98750f16114c15687fb092e1f8c3f286f10d4102ee001805d012b4a5c68140399e720ea479d4003805e119c2d6801918ca017462389ef13d6000cad18c670fc202ec1fd916d05e6316c2d182ad0f164d240b7828901dd000e00c8c6500ba311c03c802f18c630ec06180031bb2319a001c3fb1cf2244c4708911222e43a428c85ad003227bc4f585ef0fc25a2c3c585611bc25a8c54a8c5b08a6061c0d285a30072086410a8c2f0b9603549b58c5d097e025401482ed0005030e00c8b5503262a4c3c585611bc2114c075405d8c2600640178079025201742fe80c32f92334202ec02f30a203b403c8129003217bc3098251172231946ac85a5224a48fc0df891308224bb447080f701fa351c25f904b01b234f402e8ca881db00bcc28802f21a2006403c802f0bde1eccbed85611bc2061c22980eb05824a5c5c940eb96aa318c62d90370a3214a448940c388ce1eccbed934906d20cec0d383a2816f548c2a485ad08ce1ecc2b087d506764394a1f92df071501e605b8078817700645aa97b5188d02de017808ba1a2376203cc079011602ec05b8b1e8177022c06182051aba2c7c5c98391247e013c20883491a05022e00c808b016e2c7494b8ad6816f479c1c88247064261cc2bc834b0449022e045929701fd022e00c8ad718ca2d541c885a5224a244c8cd80ed2eda311a03cc02f003217bc2d680bb011601e41fd8c671ab629a45368b1f00a603c41c382471a7e32e42d186150a2624440e590e925da47cc94980f70822061ca90810d229501e604580bb005e030c1028d5d163e2e4c07883870b4a06fc892804f25da244c68180f723361ecc2b08de10aba34fc0f18073010605c465584d100f1022e017808b01d64a5c58e8a6100a602da075c08b01d603fea038b9081d74a5c045c0bb005e17f400c85ef15ae319463189eb01e21f84045805318b6185448789112272445cb5a86ed2c26417462e408b80322d54892890f22721f84631905d0f86022c62e40df88ba15841b185330f42117a05dc0bb19b1030e00c8c668177040c01780bb1122061c71d40bb840a465c05bd5251a7902063f085a50559013ec369124805f02040028a4d0032184c05d80c3033e00bc2dd80b7000a00bc3098019010202ec0b78a4d0186067c1ee804e816f3cac49d8e53016e0f1a017ca4d0186067c01740c38c2600640028081018602ec52691fd08220064b9e8c46818702ec2028cc2805f184c00c802f0252020400280bb01bd02de00a82d48103293404089df000a29340178081074a02dc3c580c31f7a05bc3ea87cb0f8e006407789eb13de19c40ad40c3949a00bc040819f074a04a407540b7833e006482b851918c5020605b8081000a55c401785ef19fe14647048d02816f020400c8c46810302dc00280ff24e202046d387c7296e1eb4ac0985f040a293414896f906b102de002801930be30ea040c7ad1b4e1f1c1c587cb21ca019c19a936f0746547401386fe800b293400283a513be02da02ec51906ba020435283bd29921252002c005149a16742f78619121e41a402e82052506453468184111c05017600280b714990016526859d0bde18644888005040a)) (q (ReplayFast.packedGroup 6 0x30e061803280bb00cc002824d068500ce02e95710066037cc2f81b080670174c2f805d01fe037c002803301f2604c5f58b47033206d421c40ff800a0934aa740df80ba040c06f985f00b9037e02e800501be0904aa740df81be051407f8136828b0174c2f80ff00ba328c5f64137976e5a9c59d40ff874a03fc01780df3026017207fc3a500ba101406f80f901fe06d42028f2b03322cf206fc0050066017205ac0f10bfa037a02ec0b5026e01741b380b504f6017205ac0b5000a0acc5fd805d000a02d4159801317ca051409b8005016a0acc1c38bfd138e2cf413681bc828b0014b9480b5816a04dc02e801706ce2fda05ac00317f604dc00180b7026e000c0028387048e02d209ac005048e0e1c0918145026a4d5466d40b58bda2ff45dc87e108323a2c05a413780ba004c6ec4135800a091c1c3816f0245047e2fe980a80bb001443d805c81f708149ab945080bb0014bc7824d01f63554002978f049a017407d959d023d04c65ad9297175503ee001805d800a5e3c1268bf701f600141c380f12b9a5e3c123959d012a0014123824d01e2017413a83651b8a0bb4098976930b1017659e85a52c0e244c8cd805d038604c4bed87b30ac2061c8848bf0826304d452640fb800a5e3c126959d02222fdcace80052f1e044412380b7967a02dc5fe8419177103ae3d98de08173045c0a840b78b4a2feca3a8bfc816b2fe49398bf080d71ae4b5e400580d6617c002406b800a10141b7843f083603ec3c5879f0f561ea4b958a4d016e01ac305927f0bf616cc0da8923160204c407587cb00da04943ed80b50d26324c66d95b3001a00440ec826f1b6238c415d8e54816f009c00a82d5026d01ae0028601000a10141b7843f01f61e7c05c841b04a216ec3d487ab2ae2053405b8a2701d61f2c09294e90d221c54a36806b0bbe1764095833f03ea074c0e7916100c102de05b8179805e2b020a6c005080a0dbc21f80fb0f3e02e420d82510b761eacb9587a91246394c0f580eb0f9653a4095946c81f7001420280fa826f0a2c5144131933a26fc47989e48257177c2ec943f2425049e0e783a081d7484c7ba40b9800a1014bc740b783622b2a058c38926921b2c13a87a305ba5c4c16c8777068a0a4c37d822908d101be6f695a880c33b740a68131026e3b5200dcfc71d6e0ad47cb400581d601841c0818d295e00149c786cb017250440dc400581d602dc0c68061070205e412280eb295e00142d9812500260d8400d80b1296a04aa002c12700c203ac037838130a200140c78d5481d701bc68080eb00c20e040bc824500de3194030838101d6005c21f8411024e01bc10281cb163a088c43f919b033602ec8238d3c833701841c080eb02f2092c0378b90831f092c0bc40eb80de3764075418d80de049c0018d54824f01bc5fd40eb81d6000c5fd40eb8362308a037c06f01d6049c2d480b6824f0184075806f002e0e04ab2843f049609141b085b3024a006ca5a8127025704ac823931282571e8c2d98275002e182c1c0940305ae1f4419c98270255006e2d9812500360e0400b8275064a0de41cc80270caa0bbc095c7130635049e13a8dc1057e010434740b1a96a018413a83810162370434782be81d701bc00b80610702111421f824b02565ee407580b9271d03ae03780eb0c26063c03780610702005c2228245025603ac19d824b2f7217dc2a485b3031a0ccc30589232cb608d4466974103361ebc826865505de1b7418d984d024e0d441638017087e184c0d88bf9146e40bc1c9419b867641dc00b83812ad236b426987be825701bc2d9818d00c20e0400b84450496184c0da812b1246063e0d88be4831b0e74b9587870fad04ae075806e824b1ae4b6040f3889e11342564097812e3c7a037c06101e6049403740b180c209d4195832901624c4c2b09546824b106ca57406f81e6004cace806f0006047a079c06f000637640d840b98f8e1b2cb8987072e221ddc13c88b280df2fdc030806f26921e2c07980b92b122ff43f082ad0b4a2cf2079cbf700c201bc05c80f308224d243c5910b17f903ce030806f26921e2c1c080b9088609440798bfd0fc25a2c15682db0b4610645de40b9818601be05c841b00c252bc5fb806f00c20e0405c812515862cf40e1819b121e44e45fe8bf917ca1f8482e83f317e64b048988bf0824b106c11e812480df018405c841b00dd03661958181065102e605c8bf71586063c5dc40b980c21074037d4af1c0501860308ca900de02e40308245031a03640958c2e81b303ac037c0d903b6018405c8251031a01bc652418d80c22f2206cc061017203641258245166e2d3c075929716dd03ae00b959c81b3018405c80d901d6018409140eb847a01bc5b540d980c202e459b823d059d030e6ee8e3280c302e40308013086e030c70181108187018400b80d903b6030c5fb40d98172018421b80131c06044406c8bb9047a2cf206cc0b900c2005c21b80131c060444561819f17ee380c0c74061af260182049c7b3219e1f543e596da80c30184ace836f0172091412580d9087e024c51b835d281a2d740c68bae81272a9c55c9297156d018606c8061017201bc11e9793171901b63e585b72d75018606c80031aaa036405c8251000656740d8836f0b76071c075916d05be0a0413f81cd2b3a0dbc2dd8a9f106a024c39682ef00c2) (q (ReplayFast.packedGroup 6 0x55d2091c0151cad048600a932a8237005435d4111802a4d62086c0150e71040e00a921281ff00548ac40f9802a43b207ac01523fd03ce00a90f481df00548c440e1802a1952014c0150051037e0bd80df056e0ae476140dfa4623eb2065c3a5036100ce01980cb07663982065cf6b07723cea01cc0cb2e8a00e2065cef71df20e9c779403380663bfa061d03301dd02e609d94de800b001418a40b79f3e3f841d38fd681630abc15d8ea6815f16ec3ec40ad861241ea00dc01b1eb20aa40d4408f8e16000a045c5a507fa3e22044cf431ec60ebc7c740858f2a5a4a02cc0590016270a02cc03d1475013e1b68002804f0c6c0014023a5fe11da00fc015101a007c2fd85b32ee900761b88002802b00740dc85210ca6005401380b90109007600e8023007a0162011d40d009d00760278089007a023c00e898901160c444bd401d809e0c440278e95007a02b45388515011201fc3098023002a007405781b904ae147c75140ad811e00f43098023002a00740278e95015e0224045831104ae575c4f9408f807a023c4c8804f1d2a2a1404486130046005400e80af0162575a047c08f0bda184c0118015003a013c74a80af011200f432886530c7e4fdc366850504525d8c07b841101c2261495a890f20d25a64056800b016d023e047804f037211342278b7727ea2a8a047c04f03721134047800b16ee276a058c31104ad023e047804f007a02b618889f0811f0224027803d01164e0c53e408b8b4a105cb548dfd12de207438c86b30452141407b85730c39022601e80230111013e01e8023009e02264d3800b1325013e01e8023002a0074045804f015a02242d985b704b2030a044c089007a008c0dc8015004e194c227960b20c60b441274089807a022c02780ad13ae007400a8089004606e4226805904b2023c28c891b122a21844a380b10e321d8434f910d018702bc05bd5d7139502c60dc8229275203dcac289ca815b061c226800b032a064c53a85671455022e4bb800b1311013e01e80230372113400a80270c8e18fc00e808b015a013c4e489d713760ffc03e81e12336244c04797b92bf606cc4e586d10341023e02c808f0b4a146430b404f803a0054011808b015a00f40058a7b141a01f4027408b807a008c0dc8015003a022c03980af0b6e1b3c07985050a46016404791b6811700f4045800b14f65a94027c0b100b2023c00c804f13e102c601e80230372113400a80272f7257ec0d980b114e1022e01e80230372113400a802713ae022c12c97b92bf606cc4e5807f0163145c28e8e96811706e404585b32c15022e01e89c913ae016404785a5302a50ca011c0230196022c01180150ca2009c1cf82d5272e07dca748db90241022e0118f77011600160028320811728fc00589c68047008c11f823d0115008e011803d800a000a011c255004600f2051c5bb2531025618f8002807b06e422684512f9d008e2dd81b9002a008c07a8005007a02c411f808b80b200644e3403d802a008c07a80050b7606e4306854b004e194c227960b011e016401e81d12de60b44a0d913100321664042871913ba272c4b687bb0a0a028a01ec015004603d400285bb0372582c02c808f0116035432886530c7e02dcab98477007a06ec35980f70a0a025400592eb13e102560448094816f108c02b8f7c816352a412a40a38b4644ea04ac9770282274a045c1b90a3e1cdc3594089939225dc1af89d680df135c8c740678386502202fc13f247101763f085a10a8a0fdc41c800903ca465c893805f0d16062c0cb820d2bce542a001c05d17b2002c665802f0b5a1524037844d00061eac2ff8089002649e4ac08eb1077e019c2c786dd233102265ec800b199600bc0018cc30b62604a02ec05d19a501be02e8bd90016332c037802f19a501be9a08cd700ba02545ec405d97b2184c037805d2ad2028c3d981b080bb2f640058ccb208e5034c26806f20ee141489182452af623fc278861308a6022c0d898490f66061c3ea869f011201745a88c3f1882294461e40898bea1fdc1028089043221c443a906911c202c45b9852915ed02c6237848f0ada169c9e68aaa81172f640058ccb011601ba051c4f117b2002c665806f224655a43d982452af602fc86d8c3b19865b7c5b8406f97b2002c03791b4812b1fdc0058ccb0006334a037cdf31995017662282451996002c5f1403381463be2010c073009d00160028033016601740378d55012a01bc010801300ba001401980b3070e0d248f39833018602c4091802100260174bc98130812b01bc02e8bf680df00140868005006602cc00180c3004200cc002806f0166004c8f3809480df00cc00280b3000600cc0108013000a479c0618b3d17fa16940374021804201740028033016602dc5f580df1e0e044206fc0c30042017405b8beb18a2347c002803301664a5c68e40b78042001401980b300ba355400280333066008402e80f90186040a010c005006602cc0018be50042001401980b3000603e4c1980b68043001401980b300063c1c5dc800500660e1c06f86cb2e264eec9a48021149a1e2c059800301f247dc59e40f9800a00cc9bd80df80ba03fc67e80df006603e40028dd901fe01740598d5502073184296811b17ed03fe01980f901be001405980031bb202da07cc0333066001206fc005006602cc02e97290269) (ReplayFast.packedGroup 6 0x17742e884db04521372055c58b0b0e153c055411184e62f9a017c03d04e62f9ca068d07003200bc094825504ea3dda017c03d005e09cc13a805917ce04440908d07003231243248cdd033634341649582824304442a0802e822309cc01e8be70222184c32481b082231924139803d17ce341c00c84f3189100bea06802f15aa2c2400c8ac0805f00bca068b08805f00bc5868273160609d402c8cdd02f100be1398b031c662b040d88ac104e62c0c0179297025a2c3a086c5a5302a5a5a047c08f03f63392080c7c3114103a62f68e2481a31fcc13d40cd8c76048202dc7cb00b50116284804481731d4c05c40678b42019a034c26500d100461338010818b0b4c0ae40798a120be202ec013020100262d0800907ee01e4224826100b900268cb85c7001102ae03880288147076426f407580322f2a034c0c500d200a2008c68d0255003e59280191589003601c8013001a034401e83152e56016413a81110311003601e83150f52202400985bb0072016403a821d041a57540b082890102028c006800f0022162caa582130222108c02b80ab069d01d601e803901d2004cb958275021a03342cb81ef03d6074ca7483ad2a9601d2074c0e90016327a086c03d002e007412a40cd80265cac01e831500b209d4088842300ae04343da803d0026016418a811108461ea440487ab0b7600e470f8e4f019a53a42c7817b02b6577c103834e821b38e472383a71c0d033601e83150f56004c72780392a96387c02c811100ae108c3d488090f3e16ec055834f040e038473a943e81571a3407c8e750dc90206aea816103f900e600980cd028600e409380aa80731e2c01e803902fa079201cc78b04ea004c00b803d010200e41668b99129235bc3d58d792e1a10447018366807304340a18b8f007203340ac8f871f161d5c0278f5c821b020401e80cd0f1609d4009819302a614d47804081807a2eec0a18c07002e301459f8039019a1e2c0ac805904ea3e1c7c591290eae1d2437a8f5d1f1a1e843d587af03c20cdc040810d12aa3b920a9c2751526064c892962f02a5020600b8b3f180a302c0408c08828707ec0ac8059007a062c18a40ab807203340ac803d0286087433d80ab301207dc7aa816483ef004c02c803d062a1eac4048e1f02b653a2055c1f704ea02ac78041f7802606d40bec7ab0629050e066814304e900e6066803d007205f448e83150f1609d4009981304ed05f60098127878a049c8a5403980720334009827503ee00143d5817c83ef09d400981f72b4a208a0bec17d0287050c7b6417d844656940db817d208100e63678013007a00e40da8e8326820c5213dc60f0dca4df201cc0cd04ea00e4163827b015702ac7b6427b9dee3bd477c427783ca118c78041e584ea005c00580b517862cd4894812e82df37a46f383a91b9503360b7803d002e09540f08253014a004c02c806b000a04443d58809100a03e4211805702ca081c13d80cd1c3e4dba066c03d002e09540f08253014a16ec0ac8597039e1f6c13b821303ca03341a6427b82b207847398e75040e02942dd827d0dca073c13d827703c909f673a86e5073613141a787d1150509ee1cd82c7069d09de0f0805904364f64073416f807a005c12a81e1000a01640b741ed83e20962058c82304e901d603a80b103d903a65d980b51795038e95a919d00cd00de01b803d212e154c46c885701c6002c0748d6e843f1354265418980ae108c78d415983b2001205ac27507de104c10f8425002e09dc05a8255031102d613b800b04ea0fbc0ac805f08260164b6691430b46307c05a8c1282b309dc0ac4279834a00a213bc41304ea0fbc13b800b002e26d45fb914317e905660ac800b002e30920acc7c302b209d20cdc37f0b6e1b2429f838d0d621c0c37b819a84eb004c13a803d19e9050639a814084ef109418a4275802609ce0058be484d7130c5f242699a5a002c5fb416b84764da206dc16b01b62cfa090c6430982048212fc17b0ae1097600580191a59095e1548fba83af293c3d8832882cb05940eb400390ca000a05ac0b5000506860d0800284a30a9c001424d86ca000a125c2e9000506360c68002848f0a0c001419d833a000a122d46d000509061ad8002847b2a8400140e781ce000a11ac701000508a618b8002844b0c2c001422384ee000a110c27f00050876183800284370c4c001421985fe000a10bc309000508561868002841f0c04001420d85fa000a104c2f50005081e1778002840b0bc4001420384ea000a0fdc385000507d61b9800283cf0c8c00141e5863a000a0f1c319000507861c1800283b31c5400141d7807a34ba0e6d077002e1eacbdb9340838f30740058d7080bb06fc3f085a107ee477c41c83e900ba219c0e340f181e2000a0e3c2a503cd025e0e8880b03f6025c0d182d102335e9401440d38232034a0dec013073904ae37380e0802b005409541b9802a087205ac015016906a600a95aa834300548b0409b802a026a0cfc01504b904b600a812c828f00540a34101802a04020cdc0152509023600a808c832f0054215418f802a15aa0c6c0150e25062e00a8e1282f700548cc416f802a39020adc0150519033e00a80ce82a300540ad414d802a3f120a2c01527c9050600a981e827f00548ae413b802a1642073c01501cd04de00a86e2826b005472d4131802a)))) (q (q (ReplayFast.packedGroup 6 0x1b60598bef281a2fdc4e180b5177259040e0823280d31a8c59e4065a25625bc8bb800b071e5b6459e82eb17e1018606b8bee80a306ac13c40498cde42b2021c1d503a22b4a01dc0030f0a03cc00040378b760492018c1a92b5e00a2016c23f0b6a025a011c1a91049004612a80751961000e2d980590372000c7b4957f00b216cc01f85d50bbe178c05f801120ca1ecc3d880cf031e0c9c0168e2b044a092a008c7c90fe21fcc09a87da801f56943ed40038bf2008cabf8059002e00440138003001e1e8c3d88476801f0d0470140038022000c83285b3001e3da4abf80590f9220ac9be8421005b1fcc30780bf01fe00ec13740118b661f243ed957f0cf6000c83285b30c3e008c02c87c9002e183c0a280110d721b3c0cb80ef099e025406394a9099a17a4115818304250046008957f0cf60164011802d002e192c1238645099e065a008d57f0cf6016400185b30c3e4194011800f1ed2005c3d987a3079a004407087cf00da178c84280310192138a018d57f00b219ec3d180170b663da4007802320ca187c00183cd002203840a2868d0842183ca1f8693012a012412781d3039e231c0144011828a190c3f980d1032e08ac4fd8011012a0124127813b03f9000e011802d2afe0164a06801704e2037433682e32cda00c410180030b8900b600b8036804716ccc26806f002e00b40f180230b6617e483287c9001e3da402c860f0fb6048c1a0937d028e50fc116803b817e093c0e781eb06f100b601185b30bf2187c28290650f924bfc376800f1ed255fc3c58059281a005c307820f0fb6048c34f841100761f7c3f587f10fe603bc09b814d026a1a4ca1f864b012606ec116822104160d4407b802d008601440308b1701ca2ca45918ac50be655ac474406186ba3aec12b8fd880a332d45758caf186232b42f88fe5276d010e031807a805b096c0e3802d00860fd41dd404398e2358c09c8d68807701642fc81230b661f243ed861f001e3da4a06937d13f60d2c01d8061005900ee2fc80590b661f243ed87cf2afe4df436d80ff027e048c210861f0046183c97f808d043e387c823818306961c6403085b3208e1f243ed869f0bf2187c28286ed1ed2005c58b828b161a2c1c58285f10865008e13885b300b215343e48022801f016400740378bf656b2018c6e70db6009a007c5b30371001e5268d2a8007003c2c4857d000600ec2538043001e000c8468031000e00da01dc003001e00dc14f8e2704c615340c684d109b200c484680130b0e15f425a93d50d2600ea01bc0030062003c01e80510a9217842ef85dd0a9e174401b84d301e20194a63904700d206cc12c8df11b96366c6f28de9027a077415d8aa880d3411c007854900ca531c01b821904c6153c0d080f1007a014433e85e10b1615f40ff825500d2153c2c3858b05a201c2034c0690d265efc11c4065801e000c01b82630a9e068407884d3006200f4b3e95b700ca0264055904704b102ae2f085df0bba17446f88de31b7a37946fb8de90546223a01bc00f000617742c485d10afa608431a84e1094614bc01b8043abaa1f6201bc003006200f42c5905b006d00c600780510a9219f413185e10a9e161c2be8d99015a02bc1048635094600c4198832f137a5a5414a40318bc200c419b9695015500c62c385890061000e00187f7001e152433e854d0b12080c3dc90bc806f09642a4800f0b0e15f425a853109a201442a781b31bca37a46cd8df51b9637dc0ee8757171d000e00780510a9217742a6854f0b1617440018017002609d401e821b02b2608427084a3073e06dc82d825902dd000e2a4800f0cfa098c2ee854d0b1617442be80370596531c250803d01721ee41e686b726de463c0c68003008502e62ef8244815f15242ee85870ba215f46cc821709c1001e26c8006808709646fd40378afa010c05783572fde083c7138549001e098c2a6818d046a1364a6393d502361a4c01b908c8087003c2c4857d0086003c26985df215600f405785891cc6397c3ac92a502a902be00780af1c5215242c3857d1b32398a057c6ed1c52003c2c4857d042e010e31a87d8807738a47228db71c3a399472f82a3017100de0098e291b6e38746d28e65017a0a9445b40318d3a26f2003c013000d003e01d96550bba174400784e303b215242a6803b2d6e00c41078e27024214bc2a48db51bde37e46e580bd006d00ee01885dd0ba2003c271822504c615340c6820f007a048429785310a6612042c3858b0afa0904021914b0d6e00ec25940438a92153c2c4858b0afa06cc1e681ff018a02ba018c5dd0ba2003c27182630a9a063401e81210a5e14cc2c3857d006207b435b84b280630484299803d0a5e09542ee85d1001e138c112854d041e05640ec85490a9e00c4b5b804302220e7c6ea8e67076238da021c00b003235e46838f291add00c601e825504b2098c2f085dd0a9e09046ff80d30051003e090852f0a6214cc24082630a9e162c0d0804301325dcc82d803d04aa0864713821b042e08a42a4854f293e080c7318e5d0cc2003c49a907d08ae00c46d2400f8dae00f43798e2900c60e54007801906ba2f2a021c21b007a0484297853304b237aa01dc2591bde098c2a4854f008603140d98df51b96196c01d8457119e420c0938229019256dc6fb8e27216636f2093c5dd0ba2138c0ac8dea8243) (q (ReplayFast.packedGroup 6 0x146c02040c388ba010205ec533008102a60548040817311e4020406780ce002c59e40b7823a019205ac2c500b901a6034800b138101ae035800b13890266132809881675a5c2d281c307ee4a9a058c3f7225a070c98740af88f61d02056c6cf008102ae020853d0109029605280848143184c00180a0814f14bc02040a382e20212045c5ed0115028609981b080b72fec005805a813f148c020409b8492021204cc339033d025e0b68637010902560e88087810e0462049c4750081023e87096cb085900f611f9608806f00f401b4053807a014a030c03d00c1023601e8268811300f41354057807a015a042c03d0209020601e895a80f700f412a4077807a094a037c03d1a5101b601e8bee80d700f451e4069807a28e2033c03d1709019601e8c5880c700f4211405d807a34ca02dc03d1a6101360538040809300f45f9800b1a51011e10182e08087080c126806b0656081c02e404180ee010200fc7ad003d010601e8d26801b1b2c101800c802700f4009403f837e143c8a493cc8077073c0d181fc800b0014128401f800a007a01cc0050579009e00280268067001480b402f800a3dba014c0051db5006e0028ea0802f00148024015800a3dc2009cc9f00162f22007c0051fd500060028000801b07ec1704005801e00f400684210009003e01e800e802317ac2ce80e2801b004c7018005801a003c00284670bfa16b42a486110026016492887ab008606743f78103002a097c34c869500b500360068013036a004400780ed01b63c8a008c275001a118c009800f01da005c0088b47168a2d3406d87e68023004c0768275002e0664b1b86a31835003e00682750026005c129800f036a00ec780400f8022003c00d80392d45003e00b800d04a609d400780390065003e00b800d04a63d0c14c85ad0aa209d4009800f0e7a3dfa00dc017001a094c8ed81811ec600e413a8f8f07563db2008c017001a094c00285ad001a09d400987ab0bfe4d04a46908d0111003e2af855b291a0222006c029001a004cb95400d801e16ec02c800d14ba04c40bf8184801f01042dd801122da00a40078013002e001401e800d0f5637340178e4f052e011c00d8bc8802300f40028029001e005c2dd80411b9a57540098805001a18440e88011042a00fc076804d0092037c5e440498b7609bc014800f0fa216640248abf093a028a026c2751c2a390c1d38e548023003c00b85bb0082373401495d5001a4da413a801702ca3a2405b8063002100360068028808300a4007827500260584002800d1046074430880290f56004c2dd805900825cbc0db826f02fe013201bc03700ad011e00b825c806f09744b64029801e16ec00982751f7a1f5487287c700521a04061402984ea004c0fe95a5073a3ad2007c5bb04ea011c00787d521ca07f41698e1a801f0014023806500720564050939d006e16ec0098059101203e440287a90f3e06f40c280290422132410286eb0162056c0074065808e4dbc0e88038809b033407c4047809e00dc0098059008e16242c7800500ce01a43e887ab01f20b84026806480d3001402387c7006e01640344067800a011c3e3803700b2028403380698faa1b140a840678b1e162400980590f5603e4032c1b702fe0332023c0052f3a16ec3eb8e83272200dc00980592682202407c8807100a0194a4f830f008e04ec0bf806720820f740348163264101a6a7c80cc80cf02940f891fb098223d426d40658b761f5c40388092f3a3a0c9c8801700ca0294b474065af3a16ec3eb8e83100e20249c88017001a05acb474053abd634c201dc463001602d459a8199025d00be2dd81d10101009601e8bef17fa1f0c4b6802f17ea16740128ac300ea40eca3a890f12362fec89c88cb103e490438c808f179100960178bf50b3a00f45fe87c312da009481d9475121e2fec89c806d10361f7c8974025805e00945fa402f807a2fbc5fe806917fa00f40178ac300762fe45f789c300a62fc403285bf225625bc8bb936680cb168c01d8bf90a2600bc561803d17fa1f0c4b6913b292e1c643908bb9022a2fca01dc02f158600f45fe87c312da270c0378bfb2f2a2cf40298ebd17e100be01e8bef00ea2ff43e1896d00762fecb629795005e614459e403b807a2fbc03a89c30f560f94032402597f200f45f7903b1236232c01285c3179100965fc803d17de40ec487913920d201d4561802517fa25b43e190390202207c5dc8bf30e320452012cac3004a2ee401e8bef2076244c8cd859d0c26286c59e917100ce061c0888421013e080c1bc4025807a2fbc81d8911222e1abc2f5859d158602d4209914d0b9a01eca188357007a2fbc4e183ef07ee044459e91a7040602941818bfb004a37143ff803b0dda036407381e680f700f45f79611207501d65fc803d17de146403a8bb903e6104c03883ef07ee2ff40888b3d234e03a45fd4075807a01d45fc8b3d0b4a2fbc1fb808480eb2fe401e8bef06be01d45fa85450b3a17ac81d890f00f65e245f8860317f200f44b68f2117e611bc660803d010a2fba03dc03d17de0a3c01e8bef0b3a1044042803d17de270c1f783f50222026c5e4407597f2146401e8bef06be01d448d88cb00f610444b6918717f661442f6985317c901ee01e8bef08620fbcc28811080eb5b64b398bf12dae2fea038ce090b82057a037c9c319ba) (ReplayFast.packedGroup 6 0x8c07692f8804709b402d400f800201f4009807f0036001c03980ad009e003c00f805b11c6011c044401f8006184c02c801f0361003e000807d0026013c018806d06be003a00ec03507d1006e0398001002e01fc0539076802f000c0e6805b016a184c035806900020034076808920da032c06b806d009602da000c017011a00dc0338017011a000440b87c3003650342fc80a702ca00f405b8057141201240498c9920c61c6407b881f0402089a00dc067002e023400d979f0036019c00b808d102e00040318057281a059428b80328037019c00b808d0002006c024801d004602dcc218030804700740338017011a006c0248059000250340b2918d07ea0fbc009802d0111007600b808d00360124282803100ce005c046806d102e016400080c100ca074411f80a121fe001c02d859f01964f0404488dd005a0114009401b802e1474046401780ce000400b801b016e02d402c861300ae00140e58071280a1f0c030903f0a32001c029819102c9006e3098026802f184c01380b70c26001403681cb002e17bc0008059028202fc3e4816526c639e4024890f0e8641a4c3d8828802f184c002806d003201940e5800100f601642dd98512f7a001c2ce94052e7a4bb402e841101ee03f43e480490e8620a42f187f10fe602bc1d181d701c100360008017001a0234003801b0092008c036801900ee007406d802e80470034002400797ea002c003401b8002019c006808d0b4a03ac22980c30a0e11bc00d88e112264b6200dc48f09221a7c041801b0025003600b800100ce000c05a802517ea50343d981cd02ca55a401a80c300560094001801717ea02d4036940d02ca01640e680ed20da035c05b8081006a61240d781a70002019c006802300261c641ff814a804b03b402c80170016001cc248025039a016c2fa8187003a000c000806720da028c06b80d5016e015c07d40258192034407a400d803a0004033800d0036059405680f1020200aa00bc02500da00740008067032a16840088017006f000c05a40178002019c2d0806d032a007400b8010806350340b2401180ce023400c8011016e01dc06a8105045d005e01880b700c2005c01b80ed003a03c405140378002019c036860701ee038c07292f125f221f402d80530d5e077c39584b908a661ba018c01d01ae0364017c0f1012d00960008025011a000c05a940d02ca002c033801d001202dc06b80d921fe03cc01a80ab01ce00ae23680488013000c05a806700b2002400f805a804b184c002401b81a6011a008c0192cce02da000c025000a01b400d80cd016e023400080b5006e4a5cb9e8f9d00b6494c0034001804a004402c8141000100a6049850080370094046801b016e009e00c800500d9006e0088025011a006c00e806b00d203c404b8101010a00a407b80490a0a02f401594c10b4611bc487949d03d23ab4a6681c5039212f48dc402581360092008c0a500260134039801100da009c04d80df018e037404685a32dee244c47085a3005e012425f92ef09fa4a840b2402f8a0e00e48d54027802201b40528013009a01cc012808d0b465bdc48988e1004e03bc0748165133201ba013c025011a013400a85130a0e059402480db25dd009607686248023024404e8059000a026c00881d101b2021a008c005014a004200bc0ed25a1004605b801307ea104c0018063002d0016046800500b200440a0800b004900460028011011a009c03a80cd005e059402c85af03a218442a480b30026493446088c9227245dc018805b0bda44b430a80b5009a1f240fc8599035602e404a80cf00a100c606681d100b217fc4da92512b3202d404581a50f86519440f85e50422012438c8030800b019c008808d000a1a8c8b380b48023023402c80b72d5e104c033803b00ea01ec0a0801080770234b578067004e00ec05a805f07de6144044403b811a5abc03385bb0396104c01389b500b600eca18808f0b461e2c061811e80770fd41f780130112029410181ad00760de2013c00b011a01645fa859d0bd6010c05b96af082650c48a696cd292e019cbc483f50b9a022405a81410b760d5c00991a70f9201d4052881100b608f4b41820301321bb4013404380160234021807522ce0092021c08d0086459c002806703a2033403c404380162fd4021808d016a1a8c03381d1019a02cc3af801281670294820408b83a2036411840798842036411b4043806e459c017c411011a001403381d100ea036406682368023018c017400582ca01d4002800b07ee016cb4b801d121e44e489680b5016601cc086818700b2184c0e181db01e2040408180490a0a02f403c801300861f2404480bf0022022c5fa84112d4604fc4164005800a02dc96d86a301690016b5380050169041607b80968207028c04280d900ed040607480db014501d6005807481ff024c27e407b825201ea042c177010903e60b9808481e705d404240bd817a0212054c0a901090136026808481e303c4042401d803a0212077c539010903b629b808481d3148404240e78a560212072c1570109038e0a4808481bf059c04240dd82d2021206dc11701090366089808481af090c04240d386ee0212068c10f0109033e08380848123024404240cd8476021204ec09d010903260848084818f053c0424043809e010a062c5a10215014e40b80528083))) (q (ReplayFast.packedGroup 4 0x23403680010032076c03b80148013001c0018001011a01b400c81db00ee00242898014801301b400080070006023400c81db00ee3e04036816503ea00040038003011a006405b822f01ee449448890e900c2076c03b85ef22f603e2003c06d0012003400380ef02c9001e001808d0002449448988e101d201243d3801301a6003c0ca800b000d003e001808d003202dc2f780010b4a076c0108010801700040c38193001500360048001000602340368019016e06fc8928913233646cc06280bb030e001c005d7db01110026001808d00da000400c80b7045e02f407e80410091000e0188003016a0004004800d00160d7c00792f90039003e0048031001a000c05a8001001e027c77e8048801f0024018800d06be000c05a8f2d00010036036800d003e016a006c003016a1f848cf8003006202d400080a70a3a00aa004c5b3000602d4006801700b6002400385f701da188406b80b7004600042d98003016a003400b805b0012001c07685f70c42035c05b800f00d601a402580890f6655a406185a701610026006801701da4b4406b80b70036000c02d80b50002076c0048023a52e01b200dc003016a00040118088802f43fc06e92f8801b003c00081db002e00340038089036a066474d400f800602d400080730036001c007800d0112) (q (ReplayFast.packedGroup 1 0x24005816503ea00a4024803f01e601cc054805507f2004a005c00b0012001c001808d00da000400c80b7045e03dc2868049097e03fa005c0070006) (ReplayFast.packedGroup 0 0x180050006023400081db00da17bc00c80b700ee018411780f7000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36412 : (runProg 6 (evenMask 217) (s36412,get4 s36412 0) p36412).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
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
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h29 h30 h64 h78 h87 h91 h92 h93 h102 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36412 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3183 u30 30),(R (R Z7711 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R Z617 u92 92),Z4246,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1556,(R Z5150 u78 78),Z1556,Z1556⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6306,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩⟩,⟨⟨Z160,Z3464,Z160,Z160⟩,⟨Z927,Z4608,Z927,Z927⟩,⟨Z1837,Z5296,Z1837,Z1837⟩,⟨Z2575,Z6690,Z2575,Z2575⟩⟩,⟨⟨(R Z321 u23 23),Z3719,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1128,(R (R Z4827 u29 29) u93 93),Z1128,Z1128⟩,⟨Z2047,(R (R Z5606 u29 29) u93 93),Z2047,Z2047⟩,⟨(R u102 Z2770 102),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u65 Z440 65),Z3998,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1238,Z4989,Z1238,Z1238⟩,⟨(R u107 Z2228 107),Z5788,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2893,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3237,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R Z746 u16 16),(R Z4354 u22 22),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1618 87),(R Z5183 u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2483,Z6378,Z2483,Z2483⟩⟩,⟨⟨Z181,Z3522,Z181,Z181⟩,⟨Z993,Z4716,Z993,Z993⟩,⟨Z1875,(R (R Z5366 u29 29) u93 93),Z1875,Z1875⟩,⟨Z2634,(R (R Z6770 u16 16) u30 30),Z2634,Z2634⟩⟩,⟨⟨Z344,Z3769,Z344,Z344⟩,⟨Z1146,Z4859,Z1146,Z1146⟩,⟨(R u102 Z2079 102),Z5648,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2795,(R Z7255 u92 92),Z2795,Z2795⟩⟩,⟨⟨Z483,(R (R Z4078 u29 29) u93 93),Z483,Z483⟩,⟨(R Z1305 u93 93),Z5027,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2246 43),Z5986,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z2975 124),(R Z7434 u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3337,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z811,(R (R Z4517 u29 29) u93 93),Z811,Z811⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5218 u22 22),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2510 113),Z6526,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3614,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1009,(R Z4755 u78 78),Z1009,Z1009⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5410,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2667,(R (R Z6839 u30 30) u92 92),Z2667,Z2667⟩⟩,⟨⟨(R Z377 u16 16),Z3825,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1189 87),(R Z4912 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2095,(R (R Z5732 u29 29) u93 93),Z2095,Z2095⟩,⟨(R u87 Z2832 87),(R Z7305 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u43 Z521 43),(R (R (R Z4145 u29 29) u78 78) u93 93),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1341,(R Z5067 u78 78),Z1341,Z1341⟩,⟨(R u45 Z2301 45),Z6114,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3016 43),(R (R Z7511 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3399,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4546 u29 29) u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u102 Z1770 102),(R (R Z5263 u29 29) u93 93),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u49 Z2528 49),(R Z6582 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3654,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1041 u92 92),Z4780,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u102 Z1993 102),(R Z5479 u22 22),(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u113 Z2714 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z393,Z3878,Z393,Z393⟩,⟨(R (R Z1222 u22 22) u23 23),Z4936,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2202,Z5756,Z2202,Z2202⟩,⟨(R Z2865 u64 64),(R Z7345 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4196 u22 22),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1366 27),(R (R Z5098 u22 22) u78 78),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u109 Z2324 109),(R (R Z6230 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3108 45),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3203,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u1 Z16 1)⟩,⟨(R u45 Z627 45),(R (R Z4272 u29 29) u93 93),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1566 u78 78) u93 93),(R Z5155 u78 78),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6320,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z164,Z3489,Z164,Z164⟩,⟨Z933,Z4666,Z933,Z933⟩,⟨Z1852,Z5306,Z1852,Z1852⟩,⟨(R u49 Z2590 49),(R (R Z6706 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3733,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1133,Z4833,Z1133,Z1133⟩,⟨Z2055,Z5613,Z2055,Z2055⟩,⟨(R u102 Z2774 102),Z7200,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z460,Z4012,Z460,Z460⟩,⟨Z1242,(R (R Z5005 u29 29) u93 93),Z1242,Z1242⟩,⟨(R u107 Z2233 107),Z5855,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2942,(R Z7392 u16 16),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3261 u128 128),(R (R Z7811 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z750,(R (R Z4428 u29 29) u93 93),Z750,Z750⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5189 u78 78),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2491 49),(R Z6458 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z186,Z3546,Z186,Z186⟩,⟨Z997,Z4735,Z997,Z997⟩,⟨Z1880,(R (R Z5371 u29 29) u93 93),Z1880,Z1880⟩,⟨Z2651,Z6781,Z2651,Z2651⟩⟩,⟨⟨Z353,Z3794,Z353,Z353⟩,⟨(R u87 Z1177 87),Z4866,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2083,(R (R Z5710 u29 29) u93 93),Z2083,Z2083⟩,⟨(R Z2810 u23 23),(R Z7263 u30 30),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z499,Z4088,Z499,Z499⟩,⟨Z1310,Z5049,Z1310,Z1310⟩,⟨(R u107 Z2269 107),Z6002,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z2983 124),(R Z7448 u92 92),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3353,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z821,(R (R Z4528 u29 29) u93 93),Z821,Z821⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5237,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6540 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3618,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1021,(R Z4761 u78 78),Z1021,Z1021⟩,⟨(R u109 Z1936 109),(R Z5442 u22 22),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u124 Z2671 124),(R (R Z6862 u64 64) u128 128),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z381,Z3830,Z381,Z381⟩,⟨(R u87 Z1193 87),(R Z4917 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5737 u29 29) u93 93),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2841,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u43 Z530 43),(R Z4152 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1351,(R (R (R Z5077 u29 29) u78 78) u93 93),Z1351,Z1351⟩,⟨(R u45 Z2309 45),(R (R Z6168 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7532 u30 30),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3433,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4550 u29 29) u93 93),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 Z1775 102),Z5268,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u49 Z2532 49),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3682,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z4788 u29 29) u93 93),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2006,(R Z5493 u22 22),Z2006,Z2006⟩,⟨(R u113 Z2726 113),Z7107,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z397,Z3882,Z397,Z397⟩,⟨(R Z1226 u23 23),Z4946,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u43 Z2212 43),Z5770,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2870,(R (R Z7357 u16 16) u92 92),Z2870,Z2870⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4209 u29 29) u93 93),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u27 Z1383 27),(R Z5120 u78 78),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u109 Z2328 109),(R (R Z6254 u16 16) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3119 45),(R Z7658 u30 30),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3208 u128 128),(R (R (R Z7767 u64 64) u92 92) u128 128),(R u65 Z21 65)⟩,⟨(R u109 Z659 109),Z4296,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1572,(R Z5163 u78 78),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6338,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z172,Z3498,Z172,Z172⟩,⟨(R u87 Z968 87),Z4688,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1859,(R (R (R Z5316 u22 22) u29 29) u93 93),Z1859,Z1859⟩,⟨(R u113 Z2604 113),(R Z6732 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z333,Z3759,Z333,Z333⟩,⟨Z1137,(R (R Z4849 u29 29) u93 93),Z1137,Z1137⟩,⟨Z2059,Z5623,Z2059,Z2059⟩,⟨Z2778,Z7227,Z2778,Z2778⟩⟩,⟨⟨Z470,Z4048,Z470,Z470⟩,⟨Z1247,(R (R Z5010 u29 29) u93 93),Z1247,Z1247⟩,⟨(R u107 Z2237 107),Z5862,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2956,Z7399,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3318,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z772,Z4454,Z772,Z772⟩,⟨(R (R Z1650 u16 16) u64 64),Z5198,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2497 49),(R (R Z6490 u64 64) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z190,Z3553,Z190,Z190⟩,⟨Z1001,Z4744,Z1001,Z1001⟩,⟨Z1886,Z5377,Z1886,Z1886⟩,⟨(R u124 Z2659 124),Z6794,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z359,Z3810,Z359,Z359⟩,⟨(R u87 Z1181 87),Z4894,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u102 Z2087 102),(R (R Z5715 u29 29) u93 93),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R u87 Z2820 87),(R (R Z7289 u64 64) u128 128),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z506 u78 78),Z4108,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1317,Z5056,Z1317,Z1317⟩,⟨(R u107 Z2273 107),(R (R Z6026 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z2987 124),(R (R Z7467 u64 64) u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3373,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z825 u78 78),(R (R Z4532 u29 29) u93 93),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5242,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6558 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3633,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1028,(R Z4767 u78 78),Z1028,Z1028⟩,⟨(R u102 Z1981 102),(R (R (R Z5458 u22 22) u29 29) u93 93),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2677,(R Z6885 u16 16),Z2677,Z2677⟩⟩,⟨⟨Z385,Z3854,Z385,Z385⟩,⟨(R u87 Z1197 87),(R Z4922 u22 22),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2155,(R (R Z5742 u29 29) u93 93),Z2155,Z2155⟩,⟨Z2847,(R (R Z7334 u16 16) u30 30),Z2847,Z2847⟩⟩,⟨⟨(R u107 Z545 107),(R Z4170 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1355 u92 92),(R Z5084 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2314 109),Z6190,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3080 124),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨Z139,Z3451,Z139,Z139⟩,⟨Z907,Z4556,Z907,Z907⟩,⟨(R u43 Z1802 43),Z5273,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2552 113),Z6606,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3688,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1078,Z4797,Z1078,Z1078⟩,⟨Z2018,(R Z5502 u22 22),Z2018,Z2018⟩,⟨Z2745,(R (R Z7151 u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨Z402,Z3886,Z402,Z402⟩,⟨(R u87 Z1230 87),(R (R (R Z4955 u22 22) u29 29) u93 93),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u43 Z2219 43),Z5775,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2879,(R (R Z7364 u16 16) u30 30),Z2879,Z2879⟩⟩,⟨⟨Z602,Z4216,Z602,Z602⟩,⟨(R u27 Z1415 27),(R (R (R Z5139 u29 29) u78 78) u93 93),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u45 Z2335 45),(R Z6270 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3143 109),Z7663,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3232 u64 64),(R Z7771 u30 30),(R u65 Z25 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z4342 u22 22),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u27 Z1591 27),(R Z5177 u78 78),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6358,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z176,Z3506,Z176,Z176⟩,⟨Z989,Z4702,Z989,Z989⟩,⟨Z1866,Z5348,Z1866,Z1866⟩,⟨(R u113 Z2616 113),Z6759,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3763,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1142,(R (R Z4854 u29 29) u93 93),Z1142,Z1142⟩,⟨Z2069,Z5636,Z2069,Z2069⟩,⟨Z2787,(R Z7238 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z475,(R Z4062 u22 22),Z475,Z475⟩,⟨Z1290,Z5016,Z1290,Z1290⟩,⟨(R u107 Z2241 107),Z5962,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2968 u60 60),Z7423,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3324,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z776,(R (R Z4513 u29 29) u93 93),Z776,Z776⟩,⟨Z1659,(R Z5209 u22 22),Z1659,Z1659⟩,⟨(R u113 Z2506 113),Z6502,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z194,Z3572,Z194,Z194⟩,⟨Z1005,Z4750,Z1005,Z1005⟩,⟨Z1890,Z5399,Z1890,Z1890⟩,⟨(R u124 Z2663 124),(R Z6819 u92 92),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z366,Z3817,Z366,Z366⟩,⟨(R u87 Z1185 87),(R (R Z4906 u22 22) u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u102 Z2091 102),(R (R Z5720 u29 29) u93 93),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2827,(R Z7296 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R Z511 u78 78),(R Z4126 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1327,(R (R (R Z5062 u29 29) u78 78) u93 93),Z1327,Z1327⟩,⟨(R u107 Z2277 107),(R (R Z6100 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2997,(R Z7502 u92 92),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3382,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z829 u78 78),(R (R Z4536 u29 29) u93 93),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1755,(R (R Z5258 u29 29) u93 93),Z1755,Z1755⟩,⟨(R u49 Z2524 49),(R Z6570 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z258,Z3641,Z258,Z258⟩,⟨(R Z1037 u92 92),Z4774,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u102 Z1988 102),(R (R (R Z5463 u22 22) u29 29) u93 93),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u49 Z2694 49),(R Z6920 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z389,Z3873,Z389,Z389⟩,⟨Z1218,Z4931,Z1218,Z1218⟩,⟨Z2178,(R (R Z5748 u29 29) u93 93),Z2178,Z2178⟩,⟨Z2856,(R Z7340 u16 16),Z2856,Z2856⟩⟩,⟨⟨(R Z559 u91 91),(R Z4182 u78 78),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u27 Z1361 27),(R (R (R (R Z5091 u22 22) u29 29) u78 78) u93 93),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 Z2320 109),Z6206,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (R Z7643 u30 30) u92 92),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩,⟨⟨⟨Z150,Z3458,Z150,Z150⟩,⟨Z922,Z4574,Z922,Z922⟩,⟨(R u107 Z1819 107),Z5281,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2556 113),(R (R Z6650 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z302,Z3713,Z302,Z302⟩,⟨Z1124,(R Z4807 u22 22),Z1124,Z1124⟩,⟨Z2032,(R (R Z5601 u29 29) u93 93),Z2032,Z2032⟩,⟨(R u102 Z2763 102),(R (R Z7178 u16 16) u92 92),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3982,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u87 Z1234 87),(R Z4965 u22 22),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2224 43),Z5781,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2889,(R Z7372 u16 16),Z2889,Z2889⟩⟩,⟨⟨Z613,Z4234,Z613,Z613⟩,⟨(R u27 Z1421 27),(R (R (R Z5144 u29 29) u78 78) u93 93),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6286 u16 16),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R Z3179 u64 64),(R (R Z7688 u30 30) u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3184 u30 30) u64 64),(R (R Z7732 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z618,Z4248,Z618,Z618⟩,⟨Z1558,(R Z5151 u78 78),Z1558,Z1558⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6310 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z161,Z3465,Z161,Z161⟩,⟨Z930,Z4618,Z930,Z930⟩,⟨Z1841,Z5297,Z1841,Z1841⟩,⟨(R u49 Z2576 49),Z6696,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3721,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1130,Z4828,Z1130,Z1130⟩,⟨Z2048,(R (R Z5607 u29 29) u93 93),Z2048,Z2048⟩,⟨Z2771,Z7190,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4006 u29 29) u93 93),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1239,Z4990,Z1239,Z1239⟩,⟨(R u107 Z2229 107),Z5798,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2902 49),(R Z7388 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3252,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R Z747 u16 16),(R Z4356 u22 22),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1621 u91 91) u93 93),(R Z5185 u78 78),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R Z2484 u128 128),Z6394,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z182,Z3524,Z182,Z182⟩,⟨Z994,Z4732,Z994,Z994⟩,⟨Z1876,(R (R Z5367 u29 29) u93 93),Z1876,Z1876⟩,⟨Z2640,(R Z6773 u16 16),Z2640,Z2640⟩⟩,⟨⟨(R u87 Z345 87),Z3773,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1147,Z4861,Z1147,Z1147⟩,⟨Z2080,Z5649,Z2080,Z2080⟩,⟨Z2801,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2801,Z2801⟩⟩,⟨⟨Z488,(R (R Z4079 u29 29) u93 93),Z488,Z488⟩,⟨(R (R Z1306 u91 91) u93 93),Z5028,(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u43 Z2247 43),(R Z5990 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z2976 124),Z7442,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3339,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z812,(R (R Z4519 u29 29) u93 93),Z812,Z812⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5220 u22 22),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2511 113),(R (R Z6530 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3615,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1016,(R (R (R Z4757 u29 29) u78 78) u93 93),Z1016,Z1016⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R (R Z5432 u22 22) u29 29) u93 93),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u124 Z2668 124),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z378 u16 16),Z3826,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1190 87),(R Z4914 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2100,(R (R Z5733 u29 29) u93 93),Z2100,Z2100⟩,⟨(R u87 Z2833 87),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R (R Z4146 u29 29) u78 78) u93 93),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1342,(R Z5068 u78 78),Z1342,Z1342⟩,⟨(R u45 Z2306 45),Z6126,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7512 u92 92),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3403,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4547 u29 29) u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1771,(R (R Z5264 u29 29) u93 93),Z1771,Z1771⟩,⟨(R u49 Z2529 49),(R Z6586 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3656,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1042,Z4782,Z1042,Z1042⟩,⟨(R u102 Z1994 102),(R Z5480 u22 22),(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u113 Z2718 113),(R Z7056 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z394,Z3879,Z394,Z394⟩,⟨(R (R Z1223 u22 22) u23 23),Z4939,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2203,Z5757,Z2203,Z2203⟩,⟨(R Z2866 u64 64),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4201,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u27 Z1367 27),(R (R Z5101 u22 22) u78 78),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u109 Z2325 109),(R Z6238 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3111 45),(R Z7652 u30 30),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3205 u128 128),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u1 Z18 1)⟩,⟨(R u45 Z631 45),Z4274,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z5156 u78 78),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6322,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z165,Z3491,Z165,Z165⟩,⟨Z934,Z4674,Z934,Z934⟩,⟨Z1853,Z5308,Z1853,Z1853⟩,⟨(R u49 Z2591 49),(R (R Z6710 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z330,Z3735,Z330,Z330⟩,⟨Z1134,Z4834,Z1134,Z1134⟩,⟨Z2056,Z5615,Z2056,Z2056⟩,⟨Z2775,(R (R Z7201 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z463,Z4034,Z463,Z463⟩,⟨Z1243,(R (R Z5006 u29 29) u93 93),Z1243,Z1243⟩,⟨(R u107 Z2234 107),Z5856,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2946,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3262 u128 128),(R (R Z7814 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z753,Z4432,Z753,Z753⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5192 u78 78),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2492 49),Z6464,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z187,Z3547,Z187,Z187⟩,⟨Z998,(R Z4736 u22 22),Z998,Z998⟩,⟨Z1882,(R (R Z5372 u29 29) u93 93),Z1882,Z1882⟩,⟨(R Z2652 u60 60),(R Z6783 u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z354,Z3795,Z354,Z354⟩,⟨(R u87 Z1178 87),Z4867,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2084,(R (R Z5711 u29 29) u93 93),Z2084,Z2084⟩,⟨Z2815,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z500,Z4102,Z500,Z500⟩,⟨Z1311,Z5050,Z1311,Z1311⟩,⟨(R u107 Z2270 107),Z6010,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z2984 124),(R Z7451 u92 92),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3357,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z822,(R (R Z4529 u29 29) u93 93),Z822,Z822⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5238,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6542 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3619,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1022,(R Z4763 u78 78),Z1022,Z1022⟩,⟨(R u102 Z1972 102),(R (R (R Z5454 u22 22) u29 29) u93 93),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u124 Z2672 124),(R (R Z6873 u64 64) u128 128),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z382,Z3831,Z382,Z382⟩,⟨(R u87 Z1194 87),(R Z4919 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5738 u29 29) u93 93),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2843,(R Z7324 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4156 u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1352,(R Z5078 u78 78),Z1352,Z1352⟩,⟨(R u45 Z2310 45),(R Z6170 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3434,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z904 u22 22),(R (R Z4551 u29 29) u93 93),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1781,Z5270,Z1781,Z1781⟩,⟨(R u113 Z2549 113),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3683,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R (R Z1068 u23 23) u29 29),Z4789,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2008,(R Z5494 u22 22),Z2008,Z2008⟩,⟨Z2731,(R (R Z7117 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨Z399,Z3883,Z399,Z399⟩,⟨(R Z1227 u22 22),Z4947,(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨(R u43 Z2213 43),Z5772,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2872,(R (R Z7360 u16 16) u92 92),Z2872,Z2872⟩⟩,⟨⟨Z592,(R (R Z4210 u29 29) u93 93),Z592,Z592⟩,⟨(R u27 Z1385 27),(R Z5122 u78 78),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 Z2330 45),(R (R Z6258 u16 16) u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3134 109),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3209,(R (R (R Z7768 u64 64) u92 92) u128 128),(R u65 Z22 65)⟩,⟨(R (R Z665 u78 78) u93 93),Z4306,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u27 Z1578 27),(R Z5164 u78 78),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨Z2435,Z6342,Z2435,Z2435⟩⟩,⟨⟨Z173,Z3500,Z173,Z173⟩,⟨(R u87 Z969 87),Z4692,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1860,(R (R Z5341 u29 29) u93 93),Z1860,Z1860⟩,⟨(R u113 Z2605 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3760,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1138,(R (R Z4850 u29 29) u93 93),Z1138,Z1138⟩,⟨Z2066,Z5624,Z2066,Z2066⟩,⟨(R u102 Z2779 102),(R Z7228 u92 92),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z471,(R Z4052 u78 78),Z471,Z471⟩,⟨Z1253,(R (R Z5011 u29 29) u93 93),Z1253,Z1253⟩,⟨(R u107 Z2238 107),Z5865,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2963,(R Z7401 u92 92),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3319,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z773,Z4456,Z773,Z773⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5201,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2499 49),(R (R Z6492 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z191,Z3555,Z191,Z191⟩,⟨Z1002,Z4746,Z1002,Z1002⟩,⟨Z1887,Z5378,Z1887,Z1887⟩,⟨Z2660,(R Z6796 u92 92),Z2660,Z2660⟩⟩,⟨⟨Z360,Z3811,Z360,Z360⟩,⟨(R u87 Z1182 87),Z4897,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u102 Z2088 102),(R (R Z5716 u29 29) u93 93),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z2821,(R (R Z7292 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R Z507 u78 78),Z4114,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1321,(R Z5057 u78 78),Z1321,Z1321⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z6028 u64 64) u128 128),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z2988 124),(R (R Z7482 u64 64) u128 128),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨Z87,Z3375,Z87,Z87⟩,⟨(R Z826 u78 78),(R (R Z4533 u29 29) u93 93),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1731,Z5243,Z1731,Z1731⟩,⟨(R u113 Z2520 113),(R Z6562 u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z244,Z3635,Z244,Z244⟩,⟨Z1031,(R Z4769 u22 22),Z1031,Z1031⟩,⟨(R u102 Z1982 102),(R (R (R Z5459 u22 22) u29 29) u93 93),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2681,(R Z6892 u30 30),Z2681,Z2681⟩⟩,⟨⟨Z386,Z3861,Z386,Z386⟩,⟨(R u87 Z1198 87),Z4924,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2175,(R (R Z5743 u29 29) u93 93),Z2175,Z2175⟩,⟨Z2850,(R Z7336 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R u107 Z547 107),(R Z4172 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1356 u92 92),(R Z5086 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2315 109),(R Z6194 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7611 u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3452,Z141,Z141⟩,⟨(R Z908 u22 22),Z4562,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1807,Z5275,Z1807,Z1807⟩,⟨(R u113 Z2553 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3707,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1093 u93 93),(R (R (R Z4802 u22 22) u29 29) u93 93),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2020,(R Z5505 u22 22),Z2020,Z2020⟩,⟨(R (R Z2757 u22 22) u38 38),(R Z7173 u16 16),(R (R Z2757 u22 22) u38 38),(R (R Z2757 u22 22) u38 38)⟩⟩,⟨⟨Z403,Z3976,Z403,Z403⟩,⟨(R u87 Z1231 87),(R Z4959 u22 22),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u43 Z2221 43),Z5777,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2885,(R (R Z7365 u16 16) u30 30),Z2885,Z2885⟩⟩,⟨⟨Z606,Z4220,Z606,Z606⟩,⟨(R u27 Z1416 27),(R (R (R Z5141 u29 29) u78 78) u93 93),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u45 Z2336 45),(R Z6272 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 Z3145 109),Z7664,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3234 u64 64),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R Z4346 u22 22),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u87 Z1606 87),(R Z5178 u78 78),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6362 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z177,Z3517,Z177,Z177⟩,⟨Z990,Z4704,Z990,Z990⟩,⟨Z1867,Z5350,Z1867,Z1867⟩,⟨(R u113 Z2617 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z341,Z3764,Z341,Z341⟩,⟨Z1143,(R (R Z4855 u29 29) u93 93),Z1143,Z1143⟩,⟨(R u102 Z2076 102),Z5638,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2789,Z7246,Z2789,Z2789⟩⟩,⟨⟨Z476,(R Z4064 u22 22),Z476,Z476⟩,⟨(R (R Z1301 u91 91) u93 93),Z5017,(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨Z2242,(R Z5966 u16 16),Z2242,Z2242⟩,⟨Z2971,(R Z7424 u92 92),Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3325,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z808,(R (R Z4514 u29 29) u93 93),Z808,Z808⟩,⟨Z1665,(R (R (R Z5211 u22 22) u29 29) u93 93),Z1665,Z1665⟩,⟨(R u113 Z2507 113),Z6506,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3575,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1006,(R Z4751 u78 78),Z1006,Z1006⟩,⟨(R u45 Z1904 45),Z5401,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2664,(R Z6820 u30 30),Z2664,Z2664⟩⟩,⟨⟨Z369,Z3818,Z369,Z369⟩,⟨(R u87 Z1186 87),(R Z4908 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2092,(R (R Z5721 u29 29) u93 93),Z2092,Z2092⟩,⟨(R u87 Z2828 87),(R (R Z7297 u16 16) u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z512,(R Z4128 u78 78),Z512,Z512⟩,⟨Z1338,(R Z5063 u78 78),Z1338,Z1338⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6102,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z2999,(R Z7503 u30 30),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3384,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4538 u29 29) u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1756 u38 38),(R (R Z5259 u29 29) u93 93),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2525 49),(R Z6572 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3644,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1038,Z4775,Z1038,Z1038⟩,⟨(R u102 Z1990 102),(R Z5474 u22 22),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u113 Z2708 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z390,Z3874,Z390,Z390⟩,⟨Z1219,Z4932,Z1219,Z1219⟩,⟨Z2199,(R (R Z5749 u29 29) u93 93),Z2199,Z2199⟩,⟨Z2859,(R Z7341 u16 16),Z2859,Z2859⟩⟩,⟨⟨Z565,(R Z4184 u78 78),Z565,Z565⟩,⟨(R u27 Z1362 27),(R (R Z5093 u22 22) u78 78),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2321 109),Z6214,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),(R Z7646 u92 92),(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨Z152,Z3460,Z152,Z152⟩,⟨Z923,Z4576,Z923,Z923⟩,⟨(R u107 Z1827 107),Z5283,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2557 113),Z6678,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z305,Z3715,Z305,Z305⟩,⟨Z1125,(R Z4808 u22 22),Z1125,Z1125⟩,⟨Z2043,(R (R Z5602 u29 29) u93 93),Z2043,Z2043⟩,⟨Z2764,(R Z7180 u16 16),Z2764,Z2764⟩⟩,⟨⟨Z429,Z3984,Z429,Z429⟩,⟨(R u87 Z1235 87),(R (R Z4980 u29 29) u93 93),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u43 Z2225 43),Z5782,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2890 u128 128),(R Z7373 u16 16),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z614 u92 92),Z4236,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1424,(R (R (R Z5146 u29 29) u78 78) u93 93),Z1424,Z1424⟩,⟨(R u109 Z2358 109),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7695 u92 92),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3191,(R (R Z7733 u30 30) u92 92),(R u1 Z8 1)⟩,⟨(R u45 Z622 45),Z4252,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1560,(R Z5152 u78 78),Z1560,Z1560⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6314 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z162,Z3467,Z162,Z162⟩,⟨Z931,Z4620,Z931,Z931⟩,⟨Z1849,Z5298,Z1849,Z1849⟩,⟨(R u49 Z2579 49),(R (R Z6698 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z325 u23 23),Z3722,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1131,Z4829,Z1131,Z1131⟩,⟨Z2049,Z5611,Z2049,Z2049⟩,⟨(R u102 Z2772 102),Z7191,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z455,(R (R Z4008 u29 29) u93 93),Z455,Z455⟩,⟨Z1240,(R (R Z5002 u29 29) u93 93),Z1240,Z1240⟩,⟨(R u107 Z2230 107),Z5848,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2928 113),(R Z7389 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3258 u128 128),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R Z748 u16 16),(R Z4366 u22 22),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1625,(R Z5186 u78 78),Z1625,Z1625⟩,⟨(R Z2486 u128 128),(R (R Z6398 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z184,Z3525,Z184,Z184⟩,⟨Z995,(R Z4733 u78 78),Z995,Z995⟩,⟨Z1877,(R (R Z5368 u29 29) u93 93),Z1877,Z1877⟩,⟨Z2647,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R u87 Z346 87),Z3774,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1175 87),Z4863,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2081,Z5652,Z2081,Z2081⟩,⟨Z2804,(R Z7258 u30 30),Z2804,Z2804⟩⟩,⟨⟨Z489,(R (R Z4080 u29 29) u93 93),Z489,Z489⟩,⟨Z1307,Z5042,Z1307,Z1307⟩,⟨(R u43 Z2249 43),(R Z5994 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2978,(R (R Z7443 u64 64) u128 128),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3351,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z813,(R (R Z4520 u29 29) u93 93),Z813,Z813⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5221 u22 22),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2512 113),(R (R Z6534 u30 30) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3616,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1018,(R Z4758 u78 78),Z1018,Z1018⟩,⟨(R u109 Z1930 109),(R Z5438 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 Z2669 124),(R Z6848 u30 30),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z379 u16 16),Z3827,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1191 87),(R Z4915 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5734 u29 29) u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2834,(R (R Z7310 u16 16) u92 92),Z2834,Z2834⟩⟩,⟨⟨(R u43 Z525 43),(R (R (R Z4147 u29 29) u78 78) u93 93),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1343,(R Z5071 u78 78),Z1343,Z1343⟩,⟨(R u45 Z2307 45),Z6140,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 (R u27 Z3019 27) 43),(R Z7526 u92 92),(R u43 (R u27 Z3019 27) 43),(R u43 (R u27 Z3019 27) 43)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3415,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4548 u29 29) u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1772,(R (R Z5266 u29 29) u93 93),Z1772,Z1772⟩,⟨(R u49 Z2530 49),(R Z6590 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3660,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z4783,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨(R u102 Z1995 102),(R Z5488 u22 22),(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u113 Z2719 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z395,Z3880,Z395,Z395⟩,⟨(R (R Z1224 u22 22) u23 23),(R (R Z4941 u29 29) u93 93),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2204,Z5759,Z2204,Z2204⟩,⟨Z2867,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2867,Z2867⟩⟩,⟨⟨(R Z588 u16 16),Z4202,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u27 Z1371 27),(R (R (R Z5116 u29 29) u78 78) u93 93),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 Z2326 109),(R Z6246 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3113 45),(R Z7653 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3206 u128 128),(R (R (R Z7758 u64 64) u92 92) u128 128),(R u65 Z19 65)⟩,⟨(R u45 Z633 45),Z4276,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z5158 u78 78),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6330,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z166,Z3495,Z166,Z166⟩,⟨Z936,Z4676,Z936,Z936⟩,⟨Z1856,Z5309,Z1856,Z1856⟩,⟨(R u113 Z2602 113),(R Z6715 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z331,Z3756,Z331,Z331⟩,⟨Z1135,Z4836,Z1135,Z1135⟩,⟨Z2057,Z5616,Z2057,Z2057⟩,⟨(R u102 Z2776 102),(R Z7205 u92 92),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z465,Z4042,Z465,Z465⟩,⟨Z1244,(R (R Z5007 u29 29) u93 93),Z1244,Z1244⟩,⟨(R u107 Z2235 107),Z5858,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2952,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3263,(R (R Z7816 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z756,Z4442,Z756,Z756⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5195,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2495 49),Z6470,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z188,Z3550,Z188,Z188⟩,⟨Z999,Z4738,Z999,Z999⟩,⟨Z1884,Z5375,Z1884,Z1884⟩,⟨(R Z2653 u60 60),Z6788,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z356,Z3799,Z356,Z356⟩,⟨(R u87 Z1179 87),Z4874,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2085,(R (R Z5712 u29 29) u93 93),Z2085,Z2085⟩,⟨(R u87 Z2817 87),(R (R Z7271 u64 64) u128 128),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z501,Z4104,Z501,Z501⟩,⟨Z1315,Z5052,Z1315,Z1315⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6014,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z2985 124),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3359,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z823,(R (R Z4530 u29 29) u93 93),Z823,Z823⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5240,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6546 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3620,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1025,(R Z4764 u78 78),Z1025,Z1025⟩,⟨(R u102 Z1973 102),(R (R (R Z5455 u22 22) u29 29) u93 93),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2673,(R (R Z6877 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨Z383,Z3842,Z383,Z383⟩,⟨(R u87 Z1195 87),(R Z4920 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5739 u29 29) u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2844,(R Z7332 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z4166 u78 78),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1353,(R Z5081 u78 78),Z1353,Z1353⟩,⟨(R u45 Z2311 45),Z6174,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3037 107),(R (R Z7563 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3436,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z905 u22 22),(R (R Z4552 u29 29) u93 93),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1784,Z5271,Z1784,Z1784⟩,⟨(R u113 Z2550 113),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z285,Z3684,Z285,Z285⟩,⟨(R u87 Z1071 87),Z4794,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2012,(R Z5495 u22 22),Z2012,Z2012⟩,⟨Z2734,(R Z7135 u92 92),Z2734,Z2734⟩⟩,⟨⟨Z400,Z3884,Z400,Z400⟩,⟨(R u87 Z1228 87),Z4950,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u43 Z2214 43),Z5773,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2873,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z593,(R (R Z4211 u29 29) u93 93),Z593,Z593⟩,⟨(R u27 Z1386 27),(R Z5126 u78 78),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u45 Z2332 45),(R Z6264 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3137 109),Z7661,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3210 u128 128),(R Z7769 u30 30),(R u65 Z23 65)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R (R Z4326 u22 22) u29 29) u93 93),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u27 Z1579 27),(R Z5174 u78 78),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R Z2456 u64 64),(R (R Z6346 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z174,Z3501,Z174,Z174⟩,⟨(R u87 Z981 87),Z4694,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1862,Z5342,Z1862,Z1862⟩,⟨(R u113 Z2613 113),(R Z6748 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z335,Z3761,Z335,Z335⟩,⟨Z1139,(R (R Z4852 u29 29) u93 93),Z1139,Z1139⟩,⟨Z2067,Z5633,Z2067,Z2067⟩,⟨(R u102 Z2780 102),(R Z7229 u30 30),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z472,Z4056,Z472,Z472⟩,⟨Z1254,Z5014,Z1254,Z1254⟩,⟨(R u107 Z2239 107),Z5868,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2964,Z7406,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3321,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z774,Z4466,Z774,Z774⟩,⟨Z1653,Z5204,Z1653,Z1653⟩,⟨(R u49 Z2502 49),(R Z6494 u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z192,Z3557,Z192,Z192⟩,⟨Z1003,Z4747,Z1003,Z1003⟩,⟨Z1888,Z5380,Z1888,Z1888⟩,⟨Z2661,Z6801,Z2661,Z2661⟩⟩,⟨⟨Z363,Z3813,Z363,Z363⟩,⟨(R u87 Z1183 87),(R Z4904 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u102 Z2089 102),(R (R Z5718 u29 29) u93 93),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R u87 Z2822 87),(R Z7293 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z508 u78 78),Z4120,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1322,(R (R Z5058 u22 22) u78 78),Z1322,Z1322⟩,⟨(R u107 Z2275 107),(R Z6038 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2990,(R (R Z7487 u64 64) u128 128),Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z88,Z3378,Z88,Z88⟩,⟨(R Z827 u78 78),(R (R Z4534 u29 29) u93 93),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1745,Z5245,Z1745,Z1745⟩,⟨(R u113 Z2521 113),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z247,Z3637,Z247,Z247⟩,⟨Z1034,Z4771,Z1034,Z1034⟩,⟨(R u102 Z1983 102),(R (R (R Z5460 u22 22) u29 29) u93 93),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R u49 Z2682 49),(R (R Z6900 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z387,Z3866,Z387,Z387⟩,⟨(R u87 Z1199 87),(R (R Z4926 u29 29) u93 93),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2176,(R (R Z5745 u29 29) u93 93),Z2176,Z2176⟩,⟨Z2852,(R Z7338 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z551 107),(R Z4174 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1357 u92 92),(R Z5087 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2316 109),(R Z6198 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),(R Z7633 u92 92),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨Z146,Z3454,Z146,Z146⟩,⟨Z920,Z4568,Z920,Z920⟩,⟨(R u107 Z1815 107),Z5276,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3708,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1122,(R Z4804 u22 22),Z1122,Z1122⟩,⟨Z2021,(R (R Z5598 u29 29) u93 93),Z2021,Z2021⟩,⟨(R (R Z2759 u22 22) u38 38),(R Z7174 u16 16),(R (R Z2759 u22 22) u38 38),(R (R Z2759 u22 22) u38 38)⟩⟩,⟨⟨Z404,(R Z3978 u78 78),Z404,Z404⟩,⟨(R u87 Z1232 87),(R Z4960 u22 22),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u43 Z2222 43),Z5778,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2887 u128 128),(R (R Z7367 u16 16) u30 30),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z609,Z4226,Z609,Z609⟩,⟨(R u27 Z1418 27),(R (R (R Z5142 u29 29) u78 78) u93 93),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u45 Z2339 45),(R Z6274 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3153 u93 93),(R (R Z7666 u64 64) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3235 u64 64),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z4348 u22 22),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u87 Z1607 87),(R Z5179 u78 78),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6366 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z178,Z3519,Z178,Z178⟩,⟨Z991,Z4706,Z991,Z991⟩,⟨Z1869,Z5351,Z1869,Z1869⟩,⟨Z2626,(R Z6767 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u87 Z342 87),Z3765,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1144,(R (R Z4857 u29 29) u93 93),Z1144,Z1144⟩,⟨(R u102 Z2077 102),Z5645,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2792,(R (R Z7247 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨Z477,Z4070,Z477,Z477⟩,⟨(R (R Z1302 u91 91) u93 93),Z5019,(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u43 Z2243 43),Z5970,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2972 u60 60),Z7429,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3327,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z809,(R (R Z4515 u29 29) u93 93),Z809,Z809⟩,⟨(R Z1672 u92 92),(R Z5213 u22 22),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2508 113),Z6514,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3578,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1007,(R Z4752 u78 78),Z1007,Z1007⟩,⟨(R u45 Z1905 45),Z5407,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u124 Z2665 124),Z6824,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z372,Z3821,Z372,Z372⟩,⟨(R u87 Z1187 87),(R (R (R Z4910 u29 29) u78 78) u93 93),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2093,(R (R Z5723 u29 29) u93 93),Z2093,Z2093⟩,⟨Z2830,(R Z7299 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4132 u22 22) u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1339,(R Z5064 u78 78),Z1339,Z1339⟩,⟨(R u45 Z2299 45),(R Z6106 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3011 43),Z7506,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3388,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4540 u29 29) u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z1768 102),(R (R Z5261 u29 29) u93 93),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2526 49),(R Z6574 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3652,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1039 u92 92),Z4777,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u102 Z1991 102),(R Z5475 u22 22),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u113 Z2712 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z391,Z3875,Z391,Z391⟩,⟨Z1220,Z4933,Z1220,Z1220⟩,⟨Z2200,(R (R Z5752 u29 29) u93 93),Z2200,Z2200⟩,⟨(R Z2861 u64 64),(R (R (R Z7342 u16 16) u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z579,(R Z4188 u78 78),Z579,Z579⟩,⟨(R u27 Z1363 27),(R (R Z5095 u22 22) u78 78),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u109 Z2322 109),Z6222,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),(R Z7647 u92 92),(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨Z158,Z3462,Z158,Z158⟩,⟨Z924,Z4584,Z924,Z924⟩,⟨(R u107 Z1828 107),Z5284,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2558 113),Z6682,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z309,Z3716,Z309,Z309⟩,⟨Z1126,(R Z4811 u22 22),Z1126,Z1126⟩,⟨Z2044,(R (R Z5603 u29 29) u93 93),Z2044,Z2044⟩,⟨(R u102 Z2768 102),(R Z7182 u16 16),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3990 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u87 Z1236 87),Z4982,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2226 107),Z5784,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2891 u128 128),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z615 u92 92),Z4238,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1425,(R (R (R Z5147 u29 29) u78 78) u93 93),Z1425,Z1425⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7696 u64 64) u92 92) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3202,(R (R Z7735 u30 30) u92 92),(R u1 Z9 1)⟩,⟨(R u45 Z625 45),(R (R Z4270 u29 29) u93 93),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1563,(R Z5153 u78 78),Z1563,Z1563⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6318,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z163,Z3488,Z163,Z163⟩,⟨Z932,Z4658,Z932,Z932⟩,⟨Z1850,Z5305,Z1850,Z1850⟩,⟨(R u49 Z2588 49),Z6702,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z328,Z3724,Z328,Z328⟩,⟨Z1132,Z4831,Z1132,Z1132⟩,⟨Z2054,Z5612,Z2054,Z2054⟩,⟨Z2773,(R Z7192 u92 92),Z2773,Z2773⟩⟩,⟨⟨Z459,Z4010,Z459,Z459⟩,⟨Z1241,(R (R Z5003 u29 29) u93 93),Z1241,Z1241⟩,⟨(R u107 Z2232 107),Z5853,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2934 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3260 u128 128),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R Z749 u16 16),(R (R Z4426 u29 29) u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1630,(R Z5188 u78 78),Z1630,Z1630⟩,⟨(R u49 Z2490 49),(R (R Z6446 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z185,Z3545,Z185,Z185⟩,⟨Z996,Z4734,Z996,Z996⟩,⟨Z1879,(R (R Z5369 u29 29) u93 93),Z1879,Z1879⟩,⟨(R Z2650 u60 60),Z6779,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z348,Z3793,Z348,Z348⟩,⟨(R u87 Z1176 87),Z4864,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2082,(R (R Z5708 u29 29) u93 93),Z2082,Z2082⟩,⟨(R Z2809 u23 23),(R Z7260 u30 30),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z495,Z4084,Z495,Z495⟩,⟨Z1309,Z5047,Z1309,Z1309⟩,⟨(R u43 Z2251 43),Z6000,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2979,(R (R Z7444 u30 30) u92 92),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3352,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z820,(R (R Z4526 u29 29) u93 93),Z820,Z820⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5236 u29 29) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2513 113),(R Z6538 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3617,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1019,(R Z4759 u78 78),Z1019,Z1019⟩,⟨(R u109 Z1931 109),(R Z5439 u22 22),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2670,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨Z380,Z3829,Z380,Z380⟩,⟨(R u87 Z1192 87),(R Z4916 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5736 u29 29) u93 93),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2840,(R Z7315 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R (R (R Z4148 u29 29) u78 78) u93 93),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨Z1350,(R Z5075 u78 78),Z1350,Z1350⟩,⟨(R u45 Z2308 45),(R (R Z6166 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3432,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4549 u29 29) u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 Z1774 102),(R (R Z5267 u29 29) u93 93),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2531 49),(R Z6594 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z276,Z3680,Z276,Z276⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z4786,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z1996,(R Z5490 u22 22),Z1996,Z1996⟩,⟨(R u113 Z2720 113),Z7083,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z396,Z3881,Z396,Z396⟩,⟨(R (R Z1225 u22 22) u23 23),Z4942,(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z2205,Z5760,Z2205,Z2205⟩,⟨Z2869,(R (R Z7354 u16 16) u92 92),Z2869,Z2869⟩⟩,⟨⟨(R Z590 u16 16),Z4204,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u27 Z1377 27),(R Z5117 u78 78),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u109 Z2327 109),(R Z6250 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3117 45),(R Z7654 u30 30),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3207 u128 128),(R (R (R Z7762 u64 64) u92 92) u128 128),(R u65 Z20 65)⟩,⟨(R u109 Z657 109),Z4294,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1570 u78 78) u93 93),(R Z5161 u78 78),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6334,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z167,Z3496,Z167,Z167⟩,⟨(R Z959 u23 23),Z4680,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1858,Z5312,Z1858,Z1858⟩,⟨(R u113 Z2603 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3758,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1136,Z4837,Z1136,Z1136⟩,⟨Z2058,Z5621,Z2058,Z2058⟩,⟨(R u102 Z2777 102),(R (R Z7226 u64 64) u128 128),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z466,Z4044,Z466,Z466⟩,⟨Z1246,(R (R Z5008 u29 29) u93 93),Z1246,Z1246⟩,⟨(R u107 Z2236 107),Z5859,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2953,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3317,(R (R Z7850 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z758,Z4452,Z758,Z758⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5197 u29 29) u93 93),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2496 49),Z6472,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z189,Z3551,Z189,Z189⟩,⟨Z1000,(R (R Z4740 u29 29) u93 93),Z1000,Z1000⟩,⟨Z1885,Z5376,Z1885,Z1885⟩,⟨(R Z2654 u60 60),(R (R Z6792 u64 64) u128 128),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z357,Z3800,Z357,Z357⟩,⟨(R u87 Z1180 87),Z4887,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u102 Z2086 102),(R (R Z5713 u29 29) u93 93),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2818,(R (R Z7282 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z505,Z4106,Z505,Z505⟩,⟨Z1316,Z5053,Z1316,Z1316⟩,⟨(R u107 Z2272 107),Z6018,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z2986 124),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3372,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z824 u78 78),(R (R Z4531 u29 29) u93 93),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5241,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6550 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3632,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1027,(R Z4766 u78 78),Z1027,Z1027⟩,⟨(R u102 Z1979 102),(R (R (R Z5457 u22 22) u29 29) u93 93),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u124 Z2674 124),(R (R Z6882 u64 64) u128 128),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z384,Z3847,Z384,Z384⟩,⟨(R u87 Z1196 87),Z4921,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5741 u29 29) u93 93),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2846,(R (R Z7333 u16 16) u92 92),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z542 107),(R Z4168 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1354 u92 92),(R Z5083 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2312 45),Z6178,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3042 107),(R (R Z7565 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3439,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z906 u22 22),Z4554,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u43 Z1789 43),Z5272,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2551 113),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3686,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u87 Z1072 87),Z4795,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2017,(R Z5498 u22 22),Z2017,Z2017⟩,⟨Z2736,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨Z401,Z3885,Z401,Z401⟩,⟨(R u87 Z1229 87),Z4951,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u43 Z2216 43),Z5774,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2878,(R (R Z7362 u16 16) u30 30),Z2878,Z2878⟩⟩,⟨⟨Z596,(R (R Z4212 u29 29) u93 93),Z596,Z596⟩,⟨(R u27 Z1414 27),(R (R (R Z5138 u29 29) u78 78) u93 93),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 Z2333 45),(R Z6266 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 Z3139 109),Z7662,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3211,(R Z7770 u30 30),(R u65 Z24 65)⟩,⟨(R Z693 u16 16),(R (R (R Z4328 u22 22) u29 29) u93 93),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1582,(R Z5176 u78 78),Z1582,Z1582⟩,⟨(R Z2457 u16 16),(R (R Z6348 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z175,Z3505,Z175,Z175⟩,⟨(R Z986 u91 91),Z4696,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1863,Z5347,Z1863,Z1863⟩,⟨(R u113 Z2614 113),Z6758,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3762,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1140,(R (R Z4853 u29 29) u93 93),Z1140,Z1140⟩,⟨Z2068,Z5634,Z2068,Z2068⟩,⟨Z2782,(R (R Z7237 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z474,Z4060,Z474,Z474⟩,⟨(R Z1279 u29 29),Z5015,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2240 107),Z5958,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2965,(R (R Z7410 u64 64) u128 128),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3322,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z775,Z4468,Z775,Z775⟩,⟨Z1654,Z5206,Z1654,Z1654⟩,⟨(R u49 Z2505 49),(R Z6498 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z193,Z3559,Z193,Z193⟩,⟨Z1004,Z4749,Z1004,Z1004⟩,⟨Z1889,Z5386,Z1889,Z1889⟩,⟨(R u124 Z2662 124),(R (R Z6805 u64 64) u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z365,Z3816,Z365,Z365⟩,⟨(R u87 Z1184 87),(R Z4905 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u102 Z2090 102),(R (R Z5719 u29 29) u93 93),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R u87 Z2823 87),(R Z7295 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4122 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1323,(R Z5060 u78 78),Z1323,Z1323⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6066 u30 30),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z2991,(R (R Z7488 u64 64) u128 128),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3380,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z828,(R (R Z4535 u29 29) u93 93),Z828,Z828⟩,⟨(R Z1754 u38 38),Z5246,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u49 Z2523 49),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z249,Z3639,Z249,Z249⟩,⟨(R Z1036 u92 92),(R (R Z4773 u29 29) u93 93),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u102 Z1985 102),(R (R (R Z5462 u22 22) u29 29) u93 93),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u49 Z2688 49),(R (R Z6916 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z388,Z3868,Z388,Z388⟩,⟨Z1201,Z4928,Z1201,Z1201⟩,⟨Z2177,(R (R Z5746 u29 29) u93 93),Z2177,Z2177⟩,⟨Z2853,(R Z7339 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z556 107),(R Z4176 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1359 u92 92),(R (R Z5089 u22 22) u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2317 109),Z6202,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R Z7642 u64 64) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨Z149,Z3456,Z149,Z149⟩,⟨Z921,Z4572,Z921,Z921⟩,⟨(R u107 Z1818 107),Z5278,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2555 113),Z6648,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z300,Z3710,Z300,Z300⟩,⟨Z1123,(R Z4806 u22 22),Z1123,Z1123⟩,⟨Z2022,(R (R Z5599 u29 29) u93 93),Z2022,Z2022⟩,⟨Z2762,(R Z7177 u16 16),Z2762,Z2762⟩⟩,⟨⟨Z405,(R Z3980 u78 78),Z405,Z405⟩,⟨(R u87 Z1233 87),(R Z4961 u22 22),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u43 Z2223 43),Z5779,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2888 u128 128),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z612 u92 92),Z4232,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u27 Z1419 27),(R (R (R Z5143 u29 29) u78 78) u93 93),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2356 109),(R Z6278 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3158,(R (R Z7686 u64 64) u128 128),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3236 u64 64),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z724,(R Z4352 u22 22),Z724,Z724⟩,⟨Z1608,(R Z5182 u78 78),Z1608,Z1608⟩,⟨(R Z2482 u128 128),Z6370,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z179,Z3521,Z179,Z179⟩,⟨Z992,Z4708,Z992,Z992⟩,⟨Z1873,(R (R Z5363 u29 29) u93 93),Z1873,Z1873⟩,⟨Z2628,(R (R Z6769 u16 16) u92 92),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z343 87),Z3767,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1145,(R (R Z4858 u29 29) u93 93),Z1145,Z1145⟩,⟨(R u102 Z2078 102),Z5646,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2793,(R (R Z7248 u30 30) u92 92),Z2793,Z2793⟩⟩,⟨⟨Z478,(R (R Z4077 u29 29) u93 93),Z478,Z478⟩,⟨(R Z1304 u91 91),Z5024,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2244 43),Z5974,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z2973 124),(R (R Z7433 u64 64) u128 128),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3328,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z810,(R (R Z4516 u29 29) u93 93),Z810,Z810⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z5215 u22 22),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2509 113),Z6522,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3613,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1008,(R (R Z4753 u22 22) u78 78),Z1008,Z1008⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5408,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2666,(R (R Z6828 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R Z375 u16 16),Z3823,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u87 Z1188 87),(R Z4911 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2094,(R (R Z5724 u29 29) u93 93),Z2094,Z2094⟩,⟨(R u87 Z2831 87),(R Z7302 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4138 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1340,(R Z5066 u78 78),Z1340,Z1340⟩,⟨(R u45 Z2300 45),Z6110,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 (R u27 Z3015 27) 43),Z7507,(R u43 (R u27 Z3015 27) 43),(R u43 (R u27 Z3015 27) 43)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3395,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4545 u29 29) u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1769 102),(R (R Z5262 u29 29) u93 93),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u49 Z2527 49),(R Z6578 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3653,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1040 u92 92),Z4779,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u102 Z1992 102),(R Z5477 u22 22),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u113 Z2713 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z392,Z3876,Z392,Z392⟩,⟨Z1221,Z4935,Z1221,Z1221⟩,⟨Z2201,Z5755,Z2201,Z2201⟩,⟨(R Z2864 u64 64),(R (R Z7344 u16 16) u30 30),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z585,(R Z4194 u22 22),Z585,Z585⟩,⟨(R u27 Z1365 27),(R (R Z5096 u22 22) u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 Z2323 109),Z6226,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3105,(R Z7650 u92 92),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z159,Z3463,Z159,Z159⟩,⟨Z926,Z4606,Z926,Z926⟩,⟨Z1833,Z5294,Z1833,Z1833⟩,⟨Z2574,(R (R Z6686 u64 64) u128 128),Z2574,Z2574⟩⟩,⟨⟨Z318,Z3718,Z318,Z318⟩,⟨Z1127,(R Z4812 u22 22),Z1127,Z1127⟩,⟨Z2046,(R (R Z5604 u29 29) u93 93),Z2046,Z2046⟩,⟨Z2769,(R Z7186 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z437 65),(R Z3992 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u87 Z1237 87),Z4986,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u107 Z2227 107),Z5785,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2892 u128 128),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z616 u92 92),Z4240,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1430,(R Z5148 u78 78),Z1430,Z1430⟩,⟨(R u109 Z2361 109),Z6294,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R Z7704 u30 30) u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36412 ok36412)
