import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s27977 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3539313) (lf 90119) (lf 90119)) (node (lf 12282388627) (lf 9371846796239801221150) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418185) (lf 1099005867393450088) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 8781695105466144456742) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 864780749256523806) (lf 13624500363) (lf 13624500363)) (node (lf 11585104751533024952346) (lf 8265060184905422045248) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 2023623) (lf 134149546344456) (lf 2023623) (lf 2023623)) (node (lf 66528306159701) (lf 129754318340146) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10671579283) (lf 1080987068958376032) (lf 10671579283) (lf 10671579283)) (node (lf 42336097181701) (lf 1004407179635572744) (lf 42336097181701) (lf 42336097181701)) (node (lf 12986944728738600517712) (lf 7010555459613533536270) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 140204578824383)) (node (node (lf 31338833174537) (lf 139650862661696) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772262603) (lf 950360688256548912) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 15973220462) (lf 1908841) (lf 1908841)) (lf 3522881))) (node (node (node (lf 1089541) (lf 3473789) (lf 1089541) (lf 1089541)) (node (lf 16443187349) (lf 1008906378532012072) (lf 16443187349) (lf 16443187349)) (node (lf 132505178579145) (lf 738678308946083848) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194343) (lf 104465013653546) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892837519) (lf 123156241842216) (lf 13892837519) (lf 13892837519)) (node (lf 4362592287) (lf 9372026958916594040896) (lf 4362592287) (lf 4362592287)) (node (lf 1007709) (lf 104464342564876) (lf 1007709) (lf 1007709)) (node (lf 8121147447) (lf 7674701321951836094524) (lf 8121147447) (lf 8121147447))) (node (node (lf 10551960982613777367054) (lf 113260301500446) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412634141899923931268) (lf 129756532932620) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 127552879132686) (lf 1925349) (lf 1925349)) (lf 3178765)) (node (node (lf 15772000427) (lf 116562057658446) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947140) (lf 1004403883919212594) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992019110461640) (lf 7674638258362913259556) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359055))) (node (node (node (lf 882795696851320965) (lf 1597612) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 101717107957911) (lf 1080980466318344232) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762089264516544363790356) (lf 6567788562548890320904) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695761) (lf 103365904662576) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3422724115) (lf 878307492667850806) (lf 3422724115) (lf 3422724115)) (node (lf 17114325175) (lf 9371954907919625748556) (lf 17114325175) (lf 17114325175)) (node (lf 1728667) (lf 1044932977064558604) (lf 1728667) (lf 1728667)) (node (lf 2056315) (lf 8560226103384309628990) (lf 2056315) (lf 2056315))) (node (node (lf 303139) (lf 983080) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877828) (lf 1004399484933111844) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047258181) (lf 828753601639153702) (lf 7047258181) (lf 7047258181)) (lf 3195173)) (node (node (lf 16040468651) (lf 138554572243056) (lf 16040468651) (lf 16040468651)) (node (lf 1695823) (lf 14161477688) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 107763145932836) (lf 16846250155) (lf 16846250155)) (lf 3318163))) (node (node (node (lf 1122313) (lf 15033720928) (lf 1122313) (lf 1122313)) (node (lf 35737953558569) (lf 9298023804341949300790) (lf 35737953558569) (lf 35737953558569)) (node (lf 778263) (lf 8560117987306438590472) (lf 778263) (lf 778263)) (node (lf 132507057660081) (lf 127555160834096) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2080563207) (lf 918844280247222307) (lf 2080563207) (lf 2080563207)) (node (lf 106115691389089) (lf 1135030259722158176) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832804045) (lf 1062977062656868364) (lf 14832804045) (lf 14832804045)) (node (lf 14020088513050675216444) (lf 8781713142954398154832) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10846928731713944436742) (lf 112162400469046) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 119311039013001) (lf 950367284655325222) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547813) (lf 1062950677867495480) (lf 16443547813) (lf 16443547813)) (lf 3326257)) (node (node (lf 1071961176731369638) (lf 819742001653530654) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8191291231262545068174) (lf 1044957721847988286) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127639725) (lf 7674647266661679644710) (lf 139104127639725) (lf 139104127639725)) (lf 3342697)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (node (lf 1089971177395601554) (lf 8265069173412979130398) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7583965261) (lf 16376389748) (lf 7583965261) (lf 7583965261)) (node (lf 69826572574799) (lf 96768432144426) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1207006482449645572) (lf 954870333990141982) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 173731159212093) (lf 8265069192104676802624) (lf 173731159212093) (lf 173731159212093)) (node (lf 1777753) (lf 765690004797243404) (lf 1777753) (lf 1777753)) (node (lf 139104664576213) (lf 7674701319752812838968) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12684894357) (lf 131954482544752) (lf 12684894357) (lf 12684894357)) (node (lf 97926681115941660810297348) (lf 1098994316682887176) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457315920) (lf 97866064740366) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1148555359906676926)) (node (node (lf 26940786647049) (lf 123158724870216) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634004080183119200394) (lf 1004407182319927344) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129454227529) (lf 6789149506826970382372) (lf 62129454227529) (lf 62129454227529)) (lf 3227973))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 846777896962130068) (lf 954868679756480552) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1080978823360118984) (lf 855771899257929736) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17114718443) (lf 8707800044979138199594) (lf 17114718443) (lf 17114718443))) (node (node (lf 5435940877) (lf 138549404860456) (lf 5435940877) (lf 5435940877)) (node (lf 69823350956063) (lf 7600977402648716738632) (lf 69823350956063) (lf 69823350956063)) (node (lf 614427) (lf 11006148620) (lf 614427) (lf 614427)) (node (lf 16577880247) (lf 104466221613116) (lf 16577880247) (lf 16577880247))) (node (node (lf 105014166282391) (lf 10604183582) (lf 105014166282391) (lf 105014166282391)) (node (lf 5302198343) (lf 1004392886386851854) (lf 5302198343) (lf 5302198343)) (node (lf 1925351) (lf 7674638249566820237332) (lf 1925351) (lf 1925351)) (lf 3162383)) (node (node (lf 130303739125925) (lf 138552290541646) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114897932) (lf 1044957721042681906) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1925227) (lf 7010564478907416199204) (lf 1925227) (lf 1925227)) (lf 3539279))) (node (node (node (lf 2617368583) (lf 13087719478) (lf 2617368583) (lf 2617368583)) (node (lf 135802505339063) (lf 131949449314344) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002018649834406084) (lf 8781397851398063046664) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488510992464) (lf 104465416306736) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1220629) (lf 1080971125167358006) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 8855446074954330406990) (lf 1581121) (lf 1581121)) (node (lf 9224371956932425629850) (lf 12348489740) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1007731) (lf 127556100358206) (lf 1007731) (lf 1007731))) (node (node (lf 1351843) (lf 12886310976) (lf 1351843) (lf 1351843)) (node (lf 114912455614661) (lf 950373881590972452) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693605) (lf 11409817642) (lf 7315693605) (lf 7315693605)) (lf 3326245)) (node (node (lf 12819243151) (lf 139654889193596) (lf 12819243151) (lf 12819243151)) (node (lf 61028197556239) (lf 936852082156765244) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727060930667) (lf 114360215797796) (lf 68727060930667) (lf 68727060930667)) (lf 3473761))) (node (node (node (lf 9740205152082650513412) (lf 16107724912) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1405158271937331240) (lf 8265060179407863906358) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 103367511432038938879508502) (lf 103363220307976) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085498367919390896) (lf 134152230699056) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10671546503) (lf 1080973874818842696) (lf 10671546503) (lf 10671546503)) (node (lf 7121298999747529801888) (lf 116007603634184) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1810637) (lf 15838576652) (lf 1810637) (lf 1810637)) (node (lf 1139548161054703804) (lf 129757942218856) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10847144912192639614982) (lf 131953610063926) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8560226109437932765320) (lf 1062972118746890278) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274535) (lf 12617777212) (lf 7047274535) (lf 7047274535)) (lf 3424567)) (node (node (lf 1071961176328683662) (lf 7527136360068471586846) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1712209) (lf 950373883738456132) (lf 1712209) (lf 1712209)) (node (lf 132507057823917) (lf 101166210285606) (lf 132507057823917) (lf 132507057823917)) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (node (lf 16443220147) (lf 1008893186003435550) (lf 16443220147) (lf 16443220147)) (node (lf 7584096337) (lf 846751500762972168) (lf 7584096337) (lf 7584096337)) (node (lf 13503584177088541573198) (lf 101166478721066) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 5301723143) (lf 1144021518340046878) (lf 5301723143) (lf 5301723143)) (node (lf 139101174472877) (lf 9371873836529263165504) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510288969) (lf 855761998686830604) (lf 6510288969) (lf 6510288969)) (node (lf 16980549861) (lf 104465953177656) (lf 16980549861) (lf 16980549861))) (node (node (lf 990895282853200020) (lf 139651063988344) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 112713432342661) (lf 122606552645644) (lf 112713432342661) (lf 112713432342661)) (node (lf 1013431976714764448) (lf 103363622961166) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3195139)) (node (node (lf 57727112224777) (lf 139651399532616) (lf 57727112224777) (lf 57727112224777)) (node (lf 42336231399437) (lf 1044957720908464176) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500509225) (lf 8781397866791225835556) (lf 66527500509225) (lf 66527500509225)) (lf 3408201))) (node (node (node (lf 4630683653) (lf 3506559) (lf 4630683653) (lf 4630683653)) (node (lf 1098981675520786580) (lf 1144019866924613672) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 696403) (lf 6125057697579801018376) (lf 696403) (lf 696403)) (node (lf 9372026984762366017742) (lf 134151828045866) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3288440841) (lf 107214598930486) (lf 3288440841) (lf 3288440841)) (node (lf 69823216672799) (lf 8855446071655795523656) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810643) (lf 936842186350477324) (lf 1810643) (lf 1810643)) (node (lf 1144050111280365750) (lf 114361826410556) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 8191210140627843104910) (lf 12214255656) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15503794375) (lf 1004407180038225934) (lf 15503794375) (lf 15503794375)) (node (lf 1990891) (lf 747687708834709540) (lf 1990891) (lf 1990891)) (lf 3277077)) (node (node (lf 8707709976289488486564) (lf 14228062292) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323589) (lf 950362887816708152) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960491) (lf 8560118002699601379364) (lf 7449960491) (lf 7449960491)) (lf 3490133))) (node (node (node (lf 11208302727) (lf 13087801408) (lf 11208302727) (lf 11208302727)) (node (lf 135802505322675) (lf 927841590339813430) (lf 135802505322675) (lf 135802505322675)) (node (lf 729171) (lf 6789194527430081380360) (lf 729171) (lf 729171)) (node (lf 132507192107241) (lf 8560226095687728234544) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220755) (lf 918841539252813888) (lf 1220755) (lf 1220755)) (node (lf 35738222010417) (lf 1144027563506466894) (lf 35738222010417) (lf 35738222010417)) (node (lf 8389402717) (lf 936853181466918924) (lf 8389402717) (lf 8389402717)) (node (lf 16980599019) (lf 114362363281476) (lf 16980599019) (lf 16980599019))) (node (node (lf 1351717) (lf 14228488276) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 14966620196) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906709733) (lf 936845490254381104) (lf 15906709733) (lf 15906709733)) (lf 3326247)) (node (node (lf 11476983951) (lf 918821190502776862) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644900102929432590) (lf 1062965523153518652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930637) (lf 8781713118765142343716) (lf 68727060930637) (lf 68727060930637)) (lf 3162467))) (node (node (node (lf 13422895238) (lf 16913031292) (lf 13422895238) (lf 13422895238)) (node (lf 4228358187) (lf 9298113876334496874550) (lf 4228358187) (lf 4228358187)) (node (lf 2023641) (lf 8560172030501967134728) (lf 2023641) (lf 2023641)) (node (lf 16577896691) (lf 103366038880306) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269787) (lf 954875284275494988) (lf 1269787) (lf 1269787)) (node (lf 869298094524989600) (lf 1004396184519131144) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 778319) (lf 10738581518) (lf 778319) (lf 778319)) (node (lf 1139544861982818492) (lf 134156257230956) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1035927981061849222) (lf 109964048269376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 1004399485335765034) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 1062957274937262148) (lf 16577798375) (lf 16577798375)) (lf 3391803)) (node (node (lf 7583703081) (lf 8855301933377975222302) (lf 7583703081) (lf 7583703081)) (node (lf 5436465229) (lf 14161576004) (lf 5436465229) (lf 5436465229)) (node (lf 139104127590573) (lf 7674701309857208188966) (lf 139104127590573) (lf 139104127590573)) (lf 3285391)))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 12685090981) (lf 1134993975838441502) (lf 12685090981) (lf 12685090981)) (node (lf 123709085573321) (lf 6493893499862860808200) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192090831) (lf 103365502009386) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 113810124955787) (lf 109964249595944) (lf 113810124955787) (lf 113810124955787)) (node (lf 2072765) (lf 9298167925027583557696) (lf 2072765) (lf 2072765)) (node (lf 14564368585) (lf 9529573388) (lf 14564368585) (lf 14564368585)) (node (lf 2023543) (lf 127555697705016) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 100066161770526) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 116011093688332) (lf 125908377247941) (lf 125908377247941)) (node (lf 876647) (lf 8560226076996030562318) (lf 876647) (lf 876647)) (lf 3293443)) (node (node (lf 57728185999369) (lf 131955086458956) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162573) (lf 1099000916437008432) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789404873) (lf 7674611236765148987428) (lf 132506789404873) (lf 132506789404873)) (lf 3342667))) (node (node (node (lf 13221568645) (lf 1597480) (lf 13221568645) (lf 13221568645)) (node (lf 93696104730989123407855638) (lf 1080976068271767592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728659) (lf 8560027915313891016712) (lf 1728659) (lf 1728659)) (node (lf 62129856946225) (lf 7674674293757002055728) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1225023080049508360) (lf 131954482970736) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 12953575583) (lf 8855365009061525962828) (lf 12953575583) (lf 12953575583)) (node (lf 2056415) (lf 855780690384781324) (lf 2056415) (lf 2056415)) (node (lf 13872496543863466033208) (lf 134153036005436) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15100813471) (lf 13825065000) (lf 15100813471) (lf 15100813471)) (node (lf 8486430125394151096454) (lf 1310803) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990819) (lf 1044925284241702948) (lf 1990819) (lf 1990819)) (lf 3473695)) (node (node (lf 1062952877965025444) (lf 15033368672) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1062963875027697860) (lf 1062965522885083192) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906726059) (lf 103365099356196) (lf 15906726059) (lf 15906726059)) (lf 3359067))) (node (node (node (lf 13355835527) (lf 13691805772) (lf 13355835527) (lf 13355835527)) (node (lf 9076626847213796245654) (lf 1080980470345105492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 680007) (lf 8560081958509419560968) (lf 680007) (lf 680007)) (node (lf 132507192074417) (lf 114361021104176) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1745045) (lf 107215269593152) (lf 1745045) (lf 1745045)) (node (lf 1441187619047702576) (lf 1144030862041350228) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305045) (lf 1044949469739221004) (lf 15101305045) (lf 15101305045)) (node (lf 2072701) (lf 134153572876356) (lf 2072701) (lf 2072701))) (node (node (lf 1315106069256880132) (lf 16912842876) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 128107668906181) (lf 1004403883113906214) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443613413) (lf 828760198708920370) (lf 16443613413) (lf 16443613413)) (lf 3260715)) (node (node (lf 16040419471) (lf 1134993975837786142) (lf 16040419471) (lf 16040419471)) (node (lf 131405666967695) (lf 14966816828) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429788193594314358860) (lf 93469628776486) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3342691))) (node (node (node (lf 2885804043) (lf 17047249022) (lf 2885804043) (lf 2885804043)) (node (lf 4093992987) (lf 9298239977124063477814) (lf 4093992987) (lf 4093992987)) (node (lf 1728663) (lf 8707908112678497615880) (lf 1728663) (lf 1728663)) (node (lf 16846315699) (lf 107764085456946) (lf 16846315699) (lf 16846315699))) (node (node (lf 221195) (lf 1008922877850550356) (lf 221195) (lf 221195)) (node (lf 1630403) (lf 1004400582565707784) (lf 1630403) (lf 1630403)) (node (lf 1827023) (lf 7674611224670521081870) (lf 1827023) (lf 1827023)) (lf 14093884496544365527102)) (node (node (lf 57727112241189) (lf 123158187999296) (lf 57727112241189) (lf 57727112241189)) (node (lf 7181295691) (lf 14161362986) (lf 7181295691) (lf 7181295691)) (node (lf 16040911047) (lf 13959954512) (lf 16040911047) (lf 16040911047)) (lf 3375425)) (node (node (lf 16174686381) (lf 7822320294045380313118) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192783) (lf 13959422032) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167084) (lf 8707800042780114944038) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3441009))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16308953267) (lf 8265060166213724373022) (lf 16308953267) (lf 16308953267)) (node (lf 5436448841) (lf 15571083368) (lf 5436448841) (lf 5436448841)) (node (lf 69826572574827) (lf 127554489745446) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 909820593553129611) (lf 878307491057238046) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 11585104751532353863706) (lf 8855355995265201438784) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1630359) (lf 87970459795468) (lf 1630359) (lf 1630359)) (node (lf 68727597867093) (lf 130853829984306) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671579275) (lf 123158389522528) (lf 10671579275) (lf 10671579275)) (node (lf 46734143692805) (lf 950367282642059272) (lf 46734143692805) (lf 46734143692805)) (node (lf 12986944728738600517712) (lf 7674638246268285353998) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 140204310388927)) (node (node (lf 57728185999399) (lf 112163608428616) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758980235) (lf 1004403883784994864) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642343) (lf 16375873652) (lf 66528037642343) (lf 66528037642343)) (lf 3547567))) (node (node (node (lf 872488965) (lf 3506557) (lf 872488965) (lf 872488965)) (node (lf 12684927125) (lf 1135007169977434152) (lf 12684927125) (lf 12684927125)) (node (lf 132506252353741) (lf 747685508200841224) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735759) (lf 7674728333653995716650) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 927828394254614662) (lf 123158389325864) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8523358271) (lf 1135012667536113728) (lf 8523358271) (lf 8523358271)) (node (lf 761883) (lf 114359947362316) (lf 761883) (lf 761883)) (node (lf 8523800691) (lf 8560145037491505184828) (lf 8523800691) (lf 8523800691))) (node (node (lf 86441664369572064459407374) (lf 116558836432926) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670170696942895236) (lf 134154579509260) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 129751902421006) (lf 1990885) (lf 1990885)) (lf 3244301)) (node (node (lf 1053936882281627786) (lf 123159127523406) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344237589254090412032012) (lf 950362887414054962) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108541542600) (lf 8560081973902582349860) (lf 128108541542600) (lf 128108541542600)) (lf 3408207))) (node (node (node (lf 1105927) (lf 12214255651) (lf 1105927) (lf 1105927)) (node (lf 135802102669491) (lf 1144030862041055272) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632852) (lf 6789149491433807593480) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695729) (lf 7231979457584931782704) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10134659219) (lf 918841538581725238) (lf 10134659219) (lf 10134659219)) (node (lf 140200551833759) (lf 9298239989218691383372) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056395) (lf 11945787404) (lf 2056395) (lf 2056395)) (node (lf 8523849851) (lf 8707800055974254477374) (lf 8523849851) (lf 8523849851))) (node (node (lf 319523) (lf 16912449576) (lf 319523) (lf 319523)) (node (lf 99135164195684672269221896) (lf 1004403882979688484) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047258149) (lf 1044926383753330726) (lf 7047258149) (lf 7047258149)) (lf 3227941)) (node (node (lf 12819243175) (lf 139654083887216) (lf 12819243175) (lf 12819243175)) (node (lf 44535523139655) (lf 14966784056) (lf 44535523139655) (lf 44535523139655)) (node (lf 15772246187) (lf 8560226089090658467876) (lf 15772246187) (lf 15772246187)) (lf 3375457))) (node (node (node (lf 2751537159) (lf 15033172035) (lf 2751537159) (lf 2751537159)) (node (lf 66524816023607) (lf 9371810780636921724982) (lf 66524816023607) (lf 66524816023607)) (node (lf 974919) (lf 101164197019656) (lf 974919) (lf 974919)) (node (lf 132506789224625) (lf 8781713125362212110384) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3691241495) (lf 918844288233209928) (lf 3691241495) (lf 3691241495)) (node (lf 106115557171361) (lf 1144037459111116896) (lf 106115557171361) (lf 106115557171361)) (node (lf 16980353237) (lf 1071984262045827084) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050138345532) (lf 129756331606096) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10847144912192706764834) (lf 113261912113206) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 128107132035209) (lf 950373881725190182) (lf 128107132035209) (lf 128107132035209)) (node (lf 15369543845) (lf 1098979474886524984) (lf 15369543845) (lf 15369543845)) (lf 3162419)) (node (node (lf 1071953479747289230) (lf 9297978755151535980574) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8781650092566125297806) (lf 1062965523287736382) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 130307900154029) (lf 8560090982201348735014) (lf 130307900154029) (lf 130307900154029)) (lf 3178861)))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (node (lf 12416606373) (lf 8855392005370522796062) (lf 12416606373) (lf 12416606373)) (node (lf 62128917192777) (lf 639585914816921608) (lf 62128917192777) (lf 62128917192777)) (node (lf 110621361578709332567834702) (lf 8560090984400371990570) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1171471) (lf 1008913529518686238) (lf 1171471) (lf 1171471)) (node (lf 12953559213) (lf 8855365002464456196160) (lf 12953559213) (lf 12953559213)) (node (lf 6510288981) (lf 792711602964119564) (lf 6510288981) (lf 6510288981)) (node (lf 16980549875) (lf 8560145035292481929272) (lf 16980549875) (lf 16980549875))) (node (node (lf 14832378005) (lf 1135039060579942512) (lf 14832378005) (lf 14832378005)) (node (lf 97926681115943859833552900) (lf 9127485448) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123709622460577) (lf 7674674275065304383502) (lf 123709622460577) (lf 123709622460577)) (lf 1148553160883421374)) (node (node (lf 57727649128485) (lf 131954818023496) (lf 57727649128485) (lf 57727649128485)) (node (lf 1679437) (lf 950367285326413872) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 6936723459416915230756) (lf 66528037642313) (lf 66528037642313)) (lf 3293509))) (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (node (lf 1098981675520901284) (lf 1008911876090232872) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1080987069898670284) (lf 936836692550746120) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 17114718439) (lf 114360618450986) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288457225) (lf 138551552344104) (lf 3288457225) (lf 3288457225)) (node (lf 4228309023) (lf 8265060189303468556360) (lf 4228309023) (lf 4228309023)) (node (lf 1007643) (lf 936839987327189004) (lf 1007643) (lf 1007643)) (node (lf 17114783975) (lf 7674728343549600366652) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014166282383) (lf 138549069316126) (lf 105014166282383) (lf 105014166282383)) (node (lf 6912811079) (lf 950357387439915022) (lf 6912811079) (lf 6912811079)) (node (lf 1990887) (lf 8560081965106489327636) (lf 1990887) (lf 1990887)) (lf 3375377)) (node (node (lf 130304007577765) (lf 139651802185806) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323595) (lf 1062965522482430002) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449976939) (lf 7674647265562168016932) (lf 7449976939) (lf 7449976939)) (lf 3391829))) (node (node (node (lf 4764852231) (lf 12885426211) (lf 4764852231) (lf 4764852231)) (node (lf 101717107859607) (lf 1135039055815114792) (lf 101717107859607) (lf 101717107859607)) (node (lf 8117540287063797563540) (lf 91268592222216) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312605488510795824) (lf 7674728336952530599984) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 151734014066692) (lf 107214598504502) (lf 151734014066692) (lf 151734014066692)) (node (lf 35738356260921) (lf 1008919574282502222) (lf 35738356260921) (lf 35738356260921)) (node (lf 1810525) (lf 936852081955274764) (lf 1810525) (lf 1810525)) (node (lf 1007723) (lf 129755123646526) (lf 1007723) (lf 1007723))) (node (node (lf 1368227) (lf 13423181896) (lf 1368227) (lf 1368227)) (node (lf 128106595147973) (lf 1004417077119418404) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564549) (lf 828759099197292592) (lf 7852564549) (lf 7852564549)) (lf 3162407)) (node (node (lf 16040583345) (lf 819741997224230942) (lf 16040583345) (lf 16040583345)) (node (lf 100949364644900102929465414) (lf 950373883201585212) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722712141) (lf 8707908128071660404772) (lf 62129722712141) (lf 62129722712141)) (lf 3490145))) (node (node (node (lf 9195012228) (lf 1335416) (lf 9195012228) (lf 9195012228)) (node (lf 12953526455) (lf 9298077847537477845046) (lf 12953526455) (lf 12953526455)) (node (lf 1777875) (lf 7674701293364533772296) (lf 1777875) (lf 1777875)) (node (lf 1085498367650955440) (lf 101167015591986) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12282224791) (lf 109964249989192) (lf 12282224791) (lf 12282224791)) (node (lf 869299194305118384) (lf 950349690455752712) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2072797) (lf 15972810764) (lf 2072797) (lf 2072797)) (node (lf 1139548161054572732) (lf 130857453863016) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12282290311) (lf 12214796342) (lf 12282290311) (lf 12282290311)) (node (lf 8560262138234951729288) (lf 1098994318696153126) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986864231) (lf 936853186835775550) (lf 7986864231) (lf 7986864231)) (lf 3211577)) (node (node (lf 1450033) (lf 7600923336363444011038) (lf 1450033) (lf 1450033)) (node (lf 44535523156041) (lf 1044951125180874820) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091597) (lf 7010609516003201613862) (lf 139104396091597) (lf 139104396091597)) (lf 3342701)))) (node (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (node (lf 12013838485) (lf 9298167906335885885470) (lf 12013838485) (lf 12013838485)) (node (lf 114912858317001) (lf 855758700151930888) (lf 114912858317001) (lf 114912858317001)) (node (lf 13503584177088541540430) (lf 7674692304856976687146) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 5301854223) (lf 100066497314856) (lf 5301854223) (lf 5301854223)) (node (lf 16980123837) (lf 8855392024062220468288) (lf 16980123837) (lf 16980123837)) (node (lf 8120967257) (lf 936826793187459084) (lf 8120967257) (lf 8120967257)) (node (lf 16980549845) (lf 107764488110136) (lf 16980549845) (lf 16980549845))) (node (node (lf 120958896832666) (lf 1144052856904466556) (lf 120958896832666) (lf 120958896832666)) (node (lf 125908377215173) (lf 116010288283660) (lf 125908377215173) (lf 125908377215173)) (node (lf 1013431976714698912) (lf 7674701296663068655630) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3227907)) (node (node (lf 31339370061833) (lf 113263388508236) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928551710733) (lf 1062965522348212272) (lf 59928551710733) (lf 59928551710733)) (node (lf 108807751488355205487820872) (lf 91270471270436) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3424585))) (node (node (node (lf 4630814725) (lf 3539327) (lf 4630814725) (lf 4630814725)) (node (lf 1499191) (lf 918844280247222312) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 6493992579054663139336) (lf 1745107) (lf 1745107)) (node (lf 1974385) (lf 6936777509209513541680) (lf 1974385) (lf 1974385))) (node (node (lf 5435924489) (lf 109964250415176) (lf 5435924489) (lf 5435924489)) (node (lf 12953575607) (lf 1135017065582624840) (lf 12953575607) (lf 12953575607)) (node (lf 1810635) (lf 1044928579017981964) (lf 1810635) (lf 1810635)) (node (lf 66528306077753) (lf 127555966140476) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8191210140627843072142) (lf 12885426216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13490512007) (lf 14161133582) (lf 13490512007) (lf 13490512007)) (node (lf 1925315) (lf 792723705108496420) (lf 1925315) (lf 1925315)) (lf 3359007)) (node (node (lf 1062946280693907620) (lf 138552693194836) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306960662733) (lf 1004406083345154104) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040960235) (lf 101166076067876) (lf 16040960235) (lf 16040960235)) (lf 3359063))) (node (node (node (lf 13355786375) (lf 13423108168) (lf 13355786375) (lf 13355786375)) (node (lf 7010591510958326464662) (lf 100067101835318) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729159) (lf 6936768480020026228744) (lf 729159) (lf 729159)) (node (lf 132507192107217) (lf 8707800048277673082928) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14295408787) (lf 954870336271843392) (lf 14295408787) (lf 14295408787)) (node (lf 11806208975238779568176) (lf 1080980466855444564) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6241820749) (lf 1044939574134423564) (lf 6241820749) (lf 6241820749)) (node (lf 17114816755) (lf 127556503011396) (lf 17114816755) (lf 17114816755))) (node (node (lf 1315073083908046852) (lf 15033794656) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 119311039013061) (lf 1004396186532397094) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443580645) (lf 1044931881311469616) (lf 16443580645) (lf 16443580645)) (lf 3162411)) (node (node (lf 16040419495) (lf 954849988058611742) (lf 16040419495) (lf 16040419495)) (node (lf 100949364644899552838074382) (lf 1071972722408276028) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016824881924623630630988) (lf 134151425392676) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3195235))) (node (node (node (lf 13422895236) (lf 17046683683) (lf 13422895236) (lf 13422895236)) (node (lf 4228358171) (lf 1008906380142968886) (lf 4228358171) (lf 4228358171)) (node (lf 1777815) (lf 107761266884616) (lf 1777815) (lf 1777815)) (node (lf 16443662515) (lf 8560145031993947045938) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080595987) (lf 1008918479804039244) (lf 2080595987) (lf 2080595987)) (node (lf 565315) (lf 950356287525617672) (lf 565315) (lf 565315)) (node (lf 1040479) (lf 7674584203072756809742) (lf 1040479) (lf 1040479)) (lf 2089087)) (node (node (lf 26940786663461) (lf 112163071557696) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302231115) (lf 1004400584847409194) (lf 5302231115) (lf 5302231115)) (node (lf 15638257863) (lf 13154648132) (lf 15638257863) (lf 15638257863)) (lf 3244349)) (node (node (lf 7583834161) (lf 864777997927317534) (lf 7583834161) (lf 7583834161)) (node (lf 53331750412361) (lf 1062965524495695952) (lf 53331750412361) (lf 53331750412361)) (node (lf 130307497500845) (lf 8560145025396877279270) (lf 130307497500845) (lf 130307497500845)) (lf 3342703)))) (node (node (node (node (lf 1597579) (lf 3375485) (lf 1597579) (lf 1597579)) (node (lf 16443220153) (lf 1144001175227400222) (lf 16443220153) (lf 16443220153)) (node (lf 132505178595529) (lf 6936615357632695353352) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194347) (lf 7674701312056231444522) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706443) (lf 112161125400616) (lf 13892706443) (lf 13892706443)) (node (lf 16980091053) (lf 9371954901322555981888) (lf 16980091053) (lf 16980091053)) (node (lf 15101272265) (lf 792714901499052044) (lf 15101272265) (lf 15101272265)) (node (lf 8121147507) (lf 129754720993336) (lf 8121147507) (lf 8121147507))) (node (node (lf 10551960965571011592206) (lf 105563719991326) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111747289221) (lf 116011630624780) (lf 117111747289221) (lf 117111747289221)) (node (lf 942183) (lf 8707800029585975410702) (lf 942183) (lf 942183)) (lf 3326211)) (node (node (lf 1400875) (lf 13691191372) (lf 1400875) (lf 1400875)) (node (lf 59929625468997) (lf 14161412144) (lf 59929625468997) (lf 59929625468997)) (node (lf 132506789388489) (lf 93469494558756) (lf 132506789388489) (lf 132506789388489)) (lf 3391821))) (node (node (node (lf 11074183301) (lf 1409059) (lf 11074183301) (lf 11074183301)) (node (lf 93696104703966975552176150) (lf 1135019264605519912) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1744981) (lf 8781388844198808289288) (lf 1744981) (lf 1744981)) (node (lf 62129856913489) (lf 8560118009296671146032) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1225023082331226124) (lf 13087637624) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 17114341567) (lf 8855446073854818779212) (lf 17114341567) (lf 17114341567)) (node (lf 1826971) (lf 936845484885409804) (lf 1826971) (lf 1826971)) (node (lf 113643491687329514818043960) (lf 7674728344649111994430) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 123708011454623) (lf 14227767336) (lf 123708011454623) (lf 123708011454623)) (node (lf 1646665) (lf 1826976) (lf 1646665) (lf 1646665)) (node (lf 1597603) (lf 1062939682751217700) (lf 1597603) (lf 1597603)) (lf 3490079)) (node (node (lf 11879669927) (lf 138553498501216) (lf 11879669927) (lf 11879669927)) (node (lf 1062970472298815690) (lf 1062972119954849848) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16846282987) (lf 7674701308757696561188) (lf 16846282987) (lf 16846282987)) (lf 3391835))) (node (node (node (lf 11208417415) (lf 13826023502) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651826838) (lf 1144037462198173792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974931) (lf 96766150443016) (lf 974931) (lf 974931)) (node (lf 132507191877809) (lf 8707908134668730171440) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14295408773) (lf 1135014321366990912) (lf 14295408773) (lf 14295408773)) (node (lf 1441187619047669808) (lf 1080987063925211232) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305037) (lf 1062963868517138444) (lf 15101305037) (lf 15101305037)) (node (lf 68727329366077) (lf 8707908152260916215888) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11611185285) (lf 17047060606) (lf 11611185285) (lf 11611185285)) (node (lf 119310502109321) (lf 950362886608748582) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676933) (lf 11946688562) (lf 15906676933) (lf 15906676933)) (lf 3309867)) (node (node (lf 12819161231) (lf 1144001175226744862) (lf 12819161231) (lf 12819161231)) (node (lf 131405532717199) (lf 936853181668393022) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091627) (lf 6789194543922755797030) (lf 139104396091627) (lf 139104396091627)) (lf 3178857))) (node (node (node (lf 5033287691) (lf 89620801191966) (lf 5033287691) (lf 5033287691)) (node (lf 8254890027) (lf 1135007169977974838) (lf 8254890027) (lf 8254890027)) (node (lf 1827015) (lf 8781695088973470040072) (lf 1827015) (lf 1827015)) (node (lf 9224480056519836713138) (lf 8560226096787239862322) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302683) (lf 1080980471888609364) (lf 1302683) (lf 1302683)) (node (lf 1663171) (lf 1004403881100640264) (lf 1663171) (lf 1663171)) (node (lf 2089183) (lf 93468018163726) (lf 2089183) (lf 2089183)) (lf 14093884494345342271550)) (node (node (lf 31339370061863) (lf 131954281152576) (lf 31339370061863) (lf 31339370061863)) (node (lf 5302214667) (lf 14966669354) (lf 5302214667) (lf 5302214667)) (node (lf 16577781927) (lf 1062977066146562152) (lf 16577781927) (lf 16577781927)) (lf 3408193)) (node (node (lf 16174817457) (lf 8265042151815214858270) (lf 16174817457) (lf 16174817457)) (node (lf 6510223439) (lf 1062977069569114216) (lf 6510223439) (lf 6510223439)) (node (lf 8855504637150434525356) (lf 8781587019075087368230) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3457393))))) (node (node (node (node (node (lf 1106053) (lf 3277173) (lf 1106053) (lf 1106053)) (node (lf 16308920467) (lf 8855355976573503766558) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192781) (lf 15839420524) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574823) (lf 6567833617236861780010) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5167489035) (lf 900827138461597726) (lf 5167489035) (lf 5167489035)) (node (lf 1548349) (lf 9298077853035035983936) (lf 1548349) (lf 1548349)) (node (lf 2023575) (lf 738668406630367244) (lf 2023575) (lf 2023575)) (node (lf 13724936103172250681444) (lf 7010609525898806263864) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10805797013) (lf 1135030264486920288) (lf 10805797013) (lf 10805797013)) (node (lf 46734412128261) (lf 1044951121154342920) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457348696) (lf 96766553096206) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1148555360443678942)) (node (node (lf 57727112241161) (lf 113263120072776) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772278987) (lf 950362887279837232) (lf 15772278987) (lf 15772278987)) (node (lf 62129454243913) (lf 6494001601647080685604) (lf 62129454243913) (lf 62129454243913)) (lf 3178821))) (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (node (lf 16443220133) (lf 1144014369366392872) (lf 16443220133) (lf 16443220133)) (node (lf 132506252353737) (lf 792721504474628104) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114734831) (lf 107763548586026) (lf 17114734831) (lf 17114734831))) (node (node (lf 1006739465) (lf 131954482479144) (lf 1006739465) (lf 1006739465)) (node (lf 35738356211743) (lf 1144019866925072448) (lf 35738356211743) (lf 35738356211743)) (node (lf 680011) (lf 1310732) (lf 680011) (lf 680011)) (node (lf 8523800631) (lf 8707718990081450033212) (lf 8523800631) (lf 8523800631))) (node (node (lf 88521357615247) (lf 123155906297886) (lf 88521357615247) (lf 88521357615247)) (node (lf 8412670172895966150788) (lf 1728524) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 134149948997646) (lf 1876163) (lf 1876163)) (lf 3293453)) (node (node (lf 97318390292645) (lf 131955220676686) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827885064449117683724) (lf 1004407182454145074) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131957033582792) (lf 96768029491236) (lf 131957033582792) (lf 131957033582792)) (lf 3440975))) (node (node (node (lf 1006706695) (lf 12215148598) (lf 1006706695) (lf 1006706695)) (node (lf 105015777091751) (lf 1135030259721961512) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311307415701) (lf 6936723444023752441864) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129722499121) (lf 7674701315354766327856) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013707411) (lf 954870335600754742) (lf 12013707411) (lf 12013707411)) (node (lf 17114325151) (lf 9372026965513663807564) (lf 17114325151) (lf 17114325151)) (node (lf 1663131) (lf 936849882931986444) (lf 1663131) (lf 1663131)) (node (lf 1024123) (lf 8781587032269226901566) (lf 1024123) (lf 1024123))) (node (node (lf 352291) (lf 17046683688) (lf 352291) (lf 352291)) (node (lf 99135754527527676485877768) (lf 1004406082002976804) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852630117) (lf 11141382182) (lf 7852630117) (lf 7852630117)) (lf 3260709)) (node (node (lf 11879637135) (lf 16912449656) (lf 11879637135) (lf 11879637135)) (node (lf 61028331806735) (lf 950363987596787772) (lf 61028331806735) (lf 61028331806735)) (node (lf 9224444023324234301610) (lf 8707800041680603316260) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408225))) (node (node (node (lf 4899020805) (lf 15033983072) (lf 4899020805) (lf 4899020805)) (node (lf 66524279136297) (lf 900819989085880374) (lf 66524279136297) (lf 66524279136297)) (node (lf 581655) (lf 7674692286165279014920) (lf 581655) (lf 581655)) (node (lf 1085498367919587504) (lf 129754184122416) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10671546515) (lf 954873085252239432) (lf 10671546515) (lf 10671546515)) (node (lf 106115557105825) (lf 1144046255204139120) (lf 106115557105825) (lf 106115557105825)) (node (lf 1810645) (lf 1099005860212703244) (lf 1810645) (lf 1810645)) (node (lf 14020088509751603462204) (lf 130855843250256) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10847144904496058220550) (lf 116560447045686) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560262142083443769540) (lf 1044957720237375526) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892455) (lf 12349341752) (lf 1892455) (lf 1892455)) (lf 3227955)) (node (node (lf 1071961176731369614) (lf 9371765731446508404766) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8781650092566125265038) (lf 1071972722542493758) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091621) (lf 7674674288259443916838) (lf 139104396091621) (lf 139104396091621)) (lf 3244397)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 12416606357) (lf 9371900839435329765406) (lf 12416606357) (lf 12416606357)) (node (lf 6510223433) (lf 87970057125896) (lf 6510223433) (lf 6510223433)) (node (lf 13503584177088541573222) (lf 8707664936990316838954) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 2080497675) (lf 1080971123556745246) (lf 2080497675) (lf 2080497675)) (node (lf 1581245) (lf 927847084408291392) (lf 1581245) (lf 1581245)) (node (lf 5973385289) (lf 828740400519954444) (lf 5973385289) (lf 5973385289)) (node (lf 16443662549) (lf 8707718987882426777656) (lf 16443662549) (lf 16443662549))) (node (node (lf 103364831690900) (lf 1144046259834699888) (lf 103364831690900) (lf 103364831690900)) (node (lf 117111747322053) (lf 14161084424) (lf 117111747322053) (lf 117111747322053)) (node (lf 1013431976714764496) (lf 101164599672846) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 9408965512754617893054)) (node (node (lf 31338833158153) (lf 13422755912) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162635) (lf 936845485086998576) (lf 59928820162635) (lf 59928820162635)) (node (lf 66528037642281) (lf 7674593222366639472676) (lf 66528037642281) (lf 66528037642281)) (lf 3342661))) (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (node (lf 1098981675520901268) (lf 105561169854504) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1080987069898670280) (lf 1044923083607834632) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16040911055) (lf 127554758180906) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435940873) (lf 139648916504616) (lf 5435940873) (lf 5435940873)) (node (lf 8523341879) (lf 8855355999663247949896) (lf 8523341879) (lf 8523341879)) (node (lf 104576584825608356753915930) (lf 1044926379994693644) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783927) (lf 107764756545596) (lf 17114783927) (lf 17114783927))) (node (node (lf 8191075032088930599054) (lf 139648580960286) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 6912860231) (lf 1004403881503293454) (lf 6912860231) (lf 6912860231)) (node (lf 1892547) (lf 7010609506107596963860) (lf 1892547) (lf 1892547)) (lf 3522833)) (node (node (lf 130304812916909) (lf 123159530176596) (lf 130304812916909) (lf 130304812916909)) (node (lf 130305886871749) (lf 1098994319501459506) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742795) (lf 7010591500505180471332) (lf 7315742795) (lf 7315742795)) (lf 3424597))) (node (node (node (lf 9597689991) (lf 12886237248) (lf 9597689991) (lf 9597689991)) (node (lf 135802102669479) (lf 1144046255204073512) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406036) (lf 8560054936911655288840) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488242360368) (lf 8560172052492199690288) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1243039678052057092) (lf 1135014320695902262) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35738356260913) (lf 9298167932724164952142) (lf 35738356260913) (lf 35738356260913)) (node (lf 6510321749) (lf 1044938474622779404) (lf 6510321749) (lf 6510321749)) (node (lf 17114833147) (lf 130854635290686) (lf 17114833147) (lf 17114833147))) (node (node (lf 1400995) (lf 13691617356) (lf 1400995) (lf 1400995)) (node (lf 110514274869385) (lf 1044951123033391140) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564517) (lf 846773497706807344) (lf 7852564517) (lf 7852564517)) (lf 3211559)) (node (node (lf 16040468623) (lf 864777994169024542) (lf 16040468623) (lf 16040468623)) (node (lf 100948774286038799349235726) (lf 1044951124644003900) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930661) (lf 8781695104366632828964) (lf 68727060930661) (lf 68727060930661)) (lf 3514795))) (node (node (node (lf 109960357789828) (lf 1597560) (lf 109960357789828) (lf 109960357789828)) (node (lf 12886417590) (lf 8265069186607118663734) (lf 12886417590) (lf 12886417590)) (node (lf 1827033) (lf 8560145008904202862600) (lf 1827033) (lf 1827033)) (node (lf 1085497268139327664) (lf 8560136024794692288562) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12282159239) (lf 1135017070347386952) (lf 12282159239) (lf 12282159239)) (node (lf 869299194305118368) (lf 1004392885984198664) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1826911) (lf 792721504877281294) (lf 1826911) (lf 1826911)) (node (lf 1139548160517701820) (lf 134155988795496) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 15503646887) (lf 138550679928886) (lf 15503646887) (lf 15503646887)) (node (lf 8560262142083443769480) (lf 1099000915765919782) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927719) (lf 12751994942) (lf 7449927719) (lf 7449927719)) (lf 3326265)) (node (node (lf 4362477609) (lf 7822284265248361283614) (lf 4362477609) (lf 4362477609)) (node (lf 53331750412365) (lf 1062965523690389572) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091565) (lf 8560136018197622521894) (lf 139104396091565) (lf 139104396091565)) (lf 3162479)))) (node (node (node (node (lf 1597575) (lf 3539321) (lf 1597575) (lf 1597575)) (node (lf 16443138213) (lf 1080950780041494558) (lf 16443138213) (lf 16443138213)) (node (lf 123709085573325) (lf 9126903816) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503584176538450182222) (lf 8560136020396645777450) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 9961593097067773902854) (lf 107214597963816) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1548461) (lf 954868682172563520) (lf 1548461) (lf 1548461)) (node (lf 8120901705) (lf 1044913185854963724) (lf 8120901705) (lf 8120901705)) (node (lf 16443547861) (lf 8560226100085774745656) (lf 16443547861) (lf 16443547861))) (node (node (lf 120958896783508) (lf 10603528222) (lf 120958896783508) (lf 120958896783508)) (node (lf 117111478853765) (lf 116010422517772) (lf 117111478853765) (lf 117111478853765)) (node (lf 843877) (lf 104463134605326) (lf 843877) (lf 843877)) (lf 3252619)) (node (node (lf 57728186064937) (lf 116561923440716) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928820162629) (lf 1062972119417978928) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751488355205487820840) (lf 6567806592340562624548) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3457353))) (node (node (node (lf 10000343173) (lf 10940039198) (lf 10000343173) (lf 10000343173)) (node (lf 31339772796967) (lf 1008916274136809512) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728707) (lf 6789140484234552836104) (lf 1728707) (lf 1728707)) (node (lf 62129856946281) (lf 7674647272159237783600) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5436219405) (lf 112163273670732) (lf 5436219405) (lf 5436219405)) (node (lf 106115691372703) (lf 1144024264971583560) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056413) (lf 828759092217905164) (lf 2056413) (lf 2056413)) (node (lf 13872496543863466164312) (lf 129754989428796) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8191210140077751713934) (lf 13422362664) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503843527) (lf 14966439950) (lf 15503843527) (lf 15503843527)) (node (lf 1925283) (lf 828752502127525924) (lf 1925283) (lf 1925283)) (lf 3408159)) (node (node (lf 1062952877965025450) (lf 139652204838996) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 8707854109071898132676) (lf 950367285863284792) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846266603) (lf 7674692301558441803812) (lf 16846266603) (lf 16846266603)) (lf 3424599))) (node (node (node (lf 10134610055) (lf 13423370312) (lf 10134610055) (lf 10134610055)) (node (lf 9076653869361651925158) (lf 918844286689706056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974937) (lf 7010555456314998652936) (lf 974937) (lf 974937)) (node (lf 132507192107185) (lf 8781587024572645507120) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1220741) (lf 1008913531800387648) (lf 1220741) (lf 1220741)) (node (lf 11806208975238779568176) (lf 9298239993616737894484) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8389369941) (lf 12751192076) (lf 8389369941) (lf 8389369941)) (node (lf 17114816747) (lf 129755526299716) (lf 17114816747) (lf 17114816747))) (node (node (lf 1315106069458231330) (lf 16107536496) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 128107132035269) (lf 1004399485067329574) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 1071953479075741744) (lf 15638241477) (lf 15638241477)) (lf 3195179)) (node (node (lf 12819193999) (lf 1080950779504033822) (lf 12819193999) (lf 12819193999)) (node (lf 114912858300559) (lf 12617146428) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429734148749317144652) (lf 6936741474914936373286) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3228003))) (node (node (node (lf 1006739467) (lf 17046986878) (lf 1006739467) (lf 1006739467)) (node (lf 4094058539) (lf 9298167919530025418806) (lf 4094058539) (lf 4094058539)) (node (lf 1728711) (lf 8560226073697495678984) (lf 1728711) (lf 1728711)) (node (lf 16846348531) (lf 8707718984583891894322) (lf 16846348531) (lf 16846348531))) (node (node (lf 2080595979) (lf 112163273244748) (lf 2080595979) (lf 2080595979)) (node (lf 614467) (lf 1004399483054063624) (lf 614467) (lf 614467)) (node (lf 778271) (lf 90169483231246) (lf 778271) (lf 778271)) (lf 14093884496544902529118)) (node (node (lf 31338833174565) (lf 113262583201856) (lf 31338833174565) (lf 31338833174565)) (node (lf 7181279307) (lf 1004407181917274154) (lf 7181279307) (lf 7181279307)) (node (lf 15638257831) (lf 1044949473497514064) (lf 15638257831) (lf 15638257831)) (lf 3277117)) (node (node (lf 1369155863667154984) (lf 9298023791147809767454) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 62127843434569) (lf 13959323728) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127393965) (lf 104464745218086) (lf 139104127393965) (lf 139104127393965)) (lf 3375473)))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 12416491669) (lf 9372080983420424912926) (lf 12416491669) (lf 12416491669)) (node (lf 132506252353743) (lf 7010402333927667777544) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735783) (lf 8560145027595900534826) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671480967) (lf 112163272884264) (lf 10671480967) (lf 10671480967)) (node (lf 1564735) (lf 1080969471739166784) (lf 1564735) (lf 1564735)) (node (lf 123159866671304) (lf 96767761055756) (lf 123159866671304) (lf 123159866671304)) (node (lf 8523817079) (lf 130854232637496) (lf 8523817079) (lf 8523817079))) (node (node (lf 10551960982613777399830) (lf 109961766567966) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670172896167502018) (lf 116012436029452) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 8781587005880947834894) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935)) (node (node (lf 1342130965958639626) (lf 138552156323916) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 51132458639373) (lf 14966718512) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080992019110461640) (lf 6789194542823244169252) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3440973))) (node (node (node (lf 13221666949) (lf 1409187) (lf 13221666949) (lf 13221666949)) (node (lf 93696104730989123407757334) (lf 1008919572671741992) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135043605) (lf 90169080578056) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913457) (lf 101166881374256) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1225023082331226120) (lf 138551552737404) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 140200686117023) (lf 1008918474770874444) (lf 140200686117023) (lf 140200686117023)) (node (lf 1728715) (lf 11811553292) (lf 1728715) (lf 1728715)) (node (lf 13872496543862660726840) (lf 8560172060188781084734) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 15101075617) (lf 15033172008) (lf 15101075617) (lf 15101075617)) (node (lf 44535120437257) (lf 1004393987374891044) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 11007164452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522847)) (node (node (lf 12819243179) (lf 139653010145376) (lf 12819243179) (lf 12819243179)) (node (lf 1062970472097464516) (lf 1098994319904112696) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943819) (lf 8560145024297365651492) (lf 16040943819) (lf 16040943819)) (lf 3440987))) (node (node (node (lf 13356032135) (lf 14228676692) (lf 13356032135) (lf 13356032135)) (node (lf 9076653868811560468630) (lf 1144046258291196016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679959) (lf 8560090965708674318344) (lf 679959) (lf 679959)) (node (lf 132507057856721) (lf 8781695110963702595632) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1237015) (lf 1144019869408149568) (lf 1237015) (lf 1237015)) (node (lf 1441187618913452080) (lf 9298240000213807661152) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16980386013) (lf 1071971067906097164) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675347548) (lf 8781695128555888640080) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15369347237) (lf 105565330604086) (lf 15369347237) (lf 15369347237)) (node (lf 128106595131529) (lf 1004406082137194534) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676901) (lf 846777895753318456) (lf 15906676901) (lf 15906676901)) (lf 3326251)) (node (node (lf 16040583335) (lf 819749700785061918) (lf 16040583335) (lf 16040583335)) (node (lf 131405532684431) (lf 950373883335802942) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057873101) (lf 8560081975002093977638) (lf 132507057873101) (lf 132507057873101)) (lf 3228009))) (node (node (node (lf 11476787339) (lf 819744752982736926) (lf 11476787339) (lf 11476787339)) (node (lf 4228276267) (lf 9372080996614564446262) (lf 4228276267) (lf 4228276267)) (node (lf 2023647) (lf 127552476479496) (lf 2023647) (lf 2023647)) (node (lf 2007157) (lf 114361155321906) (lf 2007157) (lf 2007157))) (node (node (lf 1269907) (lf 116561319755860) (lf 1269907) (lf 1269907)) (node (lf 1613893) (lf 950362884595482632) (lf 1613893) (lf 1613893)) (node (lf 1826975) (lf 6789194530728616263694) (lf 1826975) (lf 1826975)) (lf 115457101795695841518534718)) (node (node (lf 26940786663433) (lf 12885884992) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291179273090748661770) (lf 950357389721616432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15503777959) (lf 15570567272) (lf 15503777959) (lf 15503777959)) (lf 3440961)) (node (node (lf 132504104607917) (lf 8855337962174994251806) (lf 132504104607917) (lf 132504104607917)) (node (lf 7583965263) (lf 1062977070374420584) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368015970476) (lf 114360350015526) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3482023))))) (node (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 133602945163411) (lf 9371864810638310735902) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510223437) (lf 15839518828) (lf 6510223437) (lf 6510223437)) (node (lf 62129856897103) (lf 7674638261661448142890) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5167489029) (lf 918841536971112478) (lf 5167489029) (lf 5167489029)) (node (lf 8389140541) (lf 9371864829330008408128) (lf 8389140541) (lf 8389140541)) (node (lf 9076798002143725928598) (lf 747675606019325964) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 13724936101522781798484) (lf 103366441533496) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12684894363) (lf 1144037463741677664) (lf 12684894363) (lf 12684894363)) (node (lf 97926681079912863791333380) (lf 1044957718224109576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348688) (lf 7674647253467540111374) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1148555360443547838)) (node (node (lf 31339370061861) (lf 116561655005256) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893197963) (lf 1004406082808283184) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642341) (lf 6567788577942053109796) (lf 66528037642341) (lf 66528037642341)) (lf 3195205))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 16443023509) (lf 918839882200645672) (lf 16443023509) (lf 16443023509)) (node (lf 1008921229322191048) (lf 828750301493657608) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16175194319) (lf 8560226092389193351210) (lf 16175194319) (lf 16175194319))) (node (node (lf 3288457229) (lf 13087211560) (lf 3288457229) (lf 3288457229)) (node (lf 69823350956087) (lf 9372081002112122585152) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007691) (lf 936838887815544844) (lf 1007691) (lf 1007691)) (node (lf 17114783987) (lf 9002866895261339729980) (lf 17114783987) (lf 17114783987))) (node (node (lf 88521357582479) (lf 131951999451166) (lf 88521357582479) (lf 88521357582479)) (node (lf 1630279) (lf 1826828) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 828750302298963988) (lf 1876131) (lf 1876131)) (lf 3326221)) (node (node (lf 130304007577771) (lf 13825409102) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114947084) (lf 950367285460631602) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957033566408) (lf 6936777502612443775012) (lf 131957033566408) (lf 131957033566408)) (lf 3457359))) (node (node (node (lf 2617319431) (lf 12214362166) (lf 2617319431) (lf 2617319431)) (node (lf 105015777091735) (lf 1144037459110920232) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704470204565) (lf 8560036922513145774088) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129454063665) (lf 8560145030894435418160) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7748434236364146507923) (lf 1008913531129298998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1144019871287656606) (lf 954876378753957966) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2056347) (lf 1044936275599491084) (lf 2056347) (lf 2056347)) (node (lf 1040507) (lf 114361960628286) (lf 1040507) (lf 1040507))) (node (node (lf 417827) (lf 12215222326) (lf 417827) (lf 417827)) (node (lf 99135754527527676485861384) (lf 1004407181514620964) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315693637) (lf 792727003643379754) (lf 7315693637) (lf 7315693637)) (lf 3309861)) (node (node (lf 16040468647) (lf 17046683768) (lf 16040468647) (lf 16040468647)) (node (lf 61028197556295) (lf 950367286131720252) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941613) (lf 8781587017975575740452) (lf 1941613) (lf 1941613)) (lf 3440993))) (node (node (node (lf 4899282953) (lf 16107462768) (lf 4899282953) (lf 4899282953)) (node (lf 66524816023593) (lf 9298059833138968330294) (lf 66524816023593) (lf 66524816023593)) (node (lf 974871) (lf 8560136001704948105224) (lf 974871) (lf 974871)) (node (lf 8892402629997261095088) (lf 130853695766576) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12282159251) (lf 1008916280780783688) (lf 12282159251) (lf 12282159251)) (node (lf 106115288670369) (lf 1144052852273938552) (lf 106115288670369) (lf 106115288670369)) (node (lf 16980353229) (lf 15570108428) (lf 16980353229) (lf 16980353229)) (node (lf 139104664527069) (lf 8781713156148537688168) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88859811120682653817520134) (lf 123157516910646) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7969930299079227113608) (lf 1062965521677123622) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449944167) (lf 855787294031331388) (lf 7449944167) (lf 7449944167)) (lf 3359031)) (node (node (lf 1071961176731336846) (lf 7379562407478526738462) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8781650092016033906830) (lf 14966833214) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057823949) (lf 8560118003799113007142) (lf 132507057823949) (lf 132507057823949)) (lf 3260781)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 16443187379) (lf 8855446048566051340318) (lf 16443187379) (lf 16443187379)) (node (lf 7583965257) (lf 792708304429219848) (lf 7583965257) (lf 7583965257)) (node (lf 13503521126143666995278) (lf 97867943788586) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 2080497671) (lf 107212987891742) (lf 2080497671) (lf 2080497671)) (node (lf 12953559213) (lf 9298086860234290741312) (lf 12953559213) (lf 12953559213)) (node (lf 8120901717) (lf 846754799297871884) (lf 8120901717) (lf 8120901717)) (node (lf 139104664461525) (lf 8781505964177399201848) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 120957017735316) (lf 138551552344184) (lf 120957017735316) (lf 120957017735316)) (node (lf 125907840344261) (lf 14966390792) (lf 125907840344261) (lf 125907840344261)) (node (lf 8302034753247350751392) (lf 7674692289463813898254) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3162371)) (node (node (lf 57728185999397) (lf 138551887888456) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551710789) (lf 1044951123838697520) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129453998121) (lf 8560036937906308562980) (lf 62129453998121) (lf 62129453998121)) (lf 3375433))) (node (node (node (lf 2483200005) (lf 3473791) (lf 2483200005) (lf 2483200005)) (node (lf 1098981675118133396) (lf 1135012667535654952) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1080987069898653896) (lf 10738532360) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17114718415) (lf 130853293113386) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436219407) (lf 139651063988264) (lf 5436219407) (lf 5436219407)) (node (lf 8523341855) (lf 8855365006862502707272) (lf 8523341855) (lf 8523341855)) (node (lf 1827037) (lf 11140382732) (lf 1827037) (lf 1827037)) (node (lf 16577781943) (lf 8560226102284798001212) (lf 16577781943) (lf 16577781943))) (node (node (lf 8191210140627843104918) (lf 1409064) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13893181639) (lf 950362884998135822) (lf 13893181639) (lf 13893181639)) (node (lf 1892515) (lf 103364025614356) (lf 1892515) (lf 1892515)) (lf 3178773)) (node (node (lf 846773498580123812) (lf 131955623329876) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121510062301381) (lf 14966734898) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742763) (lf 7674674287159932289060) (lf 7315742763) (lf 7315742763)) (lf 3473749))) (node (node (node (lf 10134560903) (lf 12885450816) (lf 10134560903) (lf 10134560903)) (node (lf 105015642841239) (lf 139646433427496) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002017000365523092) (lf 93467615510536) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312604388730732592) (lf 107763951239216) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 151738241949714) (lf 900827140743299136) (lf 151738241949714) (lf 151738241949714)) (node (lf 35738356228145) (lf 1135020364117508174) (lf 35738356228145) (lf 35738356228145)) (node (lf 6510321741) (lf 12616957964) (lf 6510321741) (lf 6510321741)) (node (lf 16980599027) (lf 134153170223166) (lf 16980599027) (lf 16980599027))) (node (node (lf 1466531) (lf 13825835086) (lf 1466531) (lf 1466531)) (node (lf 128107132035271) (lf 1044957720103157796) (lf 128107132035271) (lf 128107132035271)) (node (lf 6778560549) (lf 855780696961564720) (lf 6778560549) (lf 6778560549)) (lf 3227943)) (node (node (lf 12819194023) (lf 900806791724859422) (lf 12819194023) (lf 12819194023)) (node (lf 100949364644900102929465358) (lf 1044957721713770556) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722662989) (lf 127554355527716) (lf 62129722662989) (lf 62129722662989)) (lf 3539297))) (node (node (node (lf 109960357789828) (lf 16912769148) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228358195) (lf 9298086854736732602422) (lf 4228358195) (lf 4228358195)) (node (lf 1777863) (lf 104462731952136) (lf 1777863) (lf 1777863)) (node (lf 7852679219) (lf 8707709977384637136946) (lf 7852679219) (lf 7852679219))) (node (node (lf 819742003734659206) (lf 1144024269602144328) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 869299194305052832) (lf 1004393985495842824) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 794719) (lf 828750301896310798) (lf 794719) (lf 794719)) (node (lf 9335178535360133824700) (lf 130857722298476) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15503515783) (lf 139650191573046) (lf 15503515783) (lf 15503515783)) (node (lf 8560262142083443753096) (lf 14966636582) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040927463) (lf 1044942876427747396) (lf 16040927463) (lf 16040927463)) (lf 3359035)) (node (node (lf 62126769446953) (lf 8265006123018195828766) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843434573) (lf 1098994320709419076) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057627309) (lf 103365233573926) (lf 132507057627309) (lf 132507057627309)) (lf 3211631)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 16443138197) (lf 9372026940224896368670) (lf 16443138197) (lf 16443138197)) (node (lf 132505178595533) (lf 720654014831771656) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735787) (lf 8707709972986590625834) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671480971) (lf 105564055535656) (lf 10671480971) (lf 10671480971)) (node (lf 16980091053) (lf 1008911877701107776) (lf 16980091053) (lf 16980091053)) (node (lf 15101272277) (lf 1071934784021839884) (lf 15101272277) (lf 15101272277)) (node (lf 1135041812513980628) (lf 114361557975096) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 120958896832660) (lf 11544018974) (lf 120958896832660) (lf 120958896832660)) (node (lf 125907571875973) (lf 116010825220108) (lf 125907571875973) (lf 125907571875973)) (node (lf 876645) (lf 107761669537806) (lf 876645) (lf 876645)) (lf 3260675)) (node (node (lf 57727649128457) (lf 123158993305676) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388872717) (lf 1098994319367241776) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807456308923179341512744) (lf 6936741473815424745508) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3490121))) (node (node (node (lf 11074084997) (lf 13087522846) (lf 11074084997) (lf 11074084997)) (node (lf 34638307680295) (lf 927853678659469352) (lf 34638307680295) (lf 34638307680295)) (node (lf 1990867) (lf 6936714436824497684488) (lf 1990867) (lf 1990867)) (node (lf 62129856946257) (lf 97868346441776) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5436219401) (lf 123158389948512) (lf 5436219401) (lf 5436219401)) (node (lf 140200686117047) (lf 8265069198701746569292) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810587) (lf 846773490995822604) (lf 1810587) (lf 1810587)) (node (lf 13872496543863466164280) (lf 130854501072956) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12953329823) (lf 13690830888) (lf 12953329823) (lf 12953329823)) (node (lf 13893165191) (lf 122607358967856) (lf 13893165191) (lf 13893165191)) (node (lf 1990851) (lf 855774099891798052) (lf 1990851) (lf 1990851)) (lf 3440927)) (node (node (lf 1062952877763674276) (lf 131956428636256) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 990906280989769924) (lf 1044957721445335096) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 15906726091) (lf 8560136017098110894116) (lf 15906726091) (lf 15906726091)) (lf 3473751))) (node (node (node (lf 11208351879) (lf 13691543628) (lf 11208351879) (lf 11208351879)) (node (lf 9076653869361651925142) (lf 1080976072298594380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729111) (lf 7674638242969750470664) (lf 729111) (lf 729111)) (node (lf 132507192074449) (lf 9002947953457562779696) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14295408773) (lf 1080971125838446656) (lf 14295408773) (lf 14295408773)) (node (lf 1441187619047702584) (lf 1135023662652391508) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389369933) (lf 13153894412) (lf 8389369933) (lf 8389369933)) (node (lf 1144052860663513322) (lf 130855037943876) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 10773348921001831055364) (lf 1409144) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912455598217) (lf 1004400584578973734) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 11812470832) (lf 15638241445) (lf 15638241445)) (lf 3244331)) (node (node (lf 16040583339) (lf 86869471985694) (lf 16040583339) (lf 16040583339)) (node (lf 114912858267791) (lf 14161510460) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429788191944845590604) (lf 7010528451209908797478) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3309923))) (node (node (node (lf 2885787659) (lf 17046683715) (lf 2885787659) (lf 2885787659)) (node (lf 8254890035) (lf 9371954895824997842998) (lf 8254890035) (lf 8254890035)) (node (lf 2023635) (lf 114358336749576) (lf 2023635) (lf 2023635)) (node (lf 16577880243) (lf 104465550524466) (lf 16577880243) (lf 16577880243))) (node (node (lf 253979) (lf 1135019269370642508) (lf 253979) (lf 253979)) (node (lf 1614019) (lf 950357387037261832) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 7674593210272011567118) (lf 1843423) (lf 1843423)) (lf 14093884496544902398014)) (node (node (lf 22542605918217) (lf 116561118134336) (lf 22542605918217) (lf 22542605918217)) (node (lf 5167996939) (lf 1044957720505810986) (lf 5167996939) (lf 5167996939)) (node (lf 16577847527) (lf 1098992669026058320) (lf 16577847527) (lf 16577847527)) (lf 3350935)) (node (node (lf 12953460909) (lf 9371810767442782191646) (lf 12953460909) (lf 12953460909)) (node (lf 5436465225) (lf 14161674320) (lf 5436465225) (lf 5436465225)) (node (lf 9298240007368016167116) (lf 8560226090190170095654) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3408241)))) (node (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16443187365) (lf 864791188308672552) (lf 16443187365) (lf 16443187365)) (node (lf 123709085556937) (lf 78074452492296) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192058063) (lf 8707718980185845383210) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 13892706439) (lf 116561319460904) (lf 13892706439) (lf 13892706439)) (node (lf 4362592311) (lf 9298239982621621616704) (lf 4362592311) (lf 4362592311)) (node (lf 761931) (lf 101165807632396) (lf 761931) (lf 761931)) (node (lf 8121147495) (lf 7231979464182001549372) (lf 8121147495) (lf 8121147495))) (node (node (lf 10551960982613777399822) (lf 112160789856286) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7822338331541218279556) (lf 127557509644300) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 114358739402766) (lf 1892581) (lf 1892581)) (lf 3293449)) (node (node (lf 11611234443) (lf 139651667968076) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 950360688390766642) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957033582820) (lf 7010555471708161441828) (lf 131957033582820) (lf 131957033582820)) (lf 3490125))) (node (node (node (lf 13221798021) (lf 1409091) (lf 13221798021) (lf 13221798021)) (node (lf 101717107957927) (lf 1135020364117164072) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632900) (lf 6494001586253917896712) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856716849) (lf 7674692308155511570480) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1812111379) (lf 864791194952532022) (lf 1812111379) (lf 1812111379)) (node (lf 12819292319) (lf 9298167931624653324364) (lf 12819292319) (lf 12819292319)) (node (lf 2056403) (lf 936846584397053964) (lf 2056403) (lf 2056403)) (node (lf 13872496542763149099064) (lf 107764890763326) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 123158188531870) (lf 16107044904) (lf 123158188531870) (lf 123158188531870)) (node (lf 57729259970569) (lf 950356289404665892) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726437) (lf 792724804620124198) (lf 7315726437) (lf 7315726437)) (lf 3178789)) (node (node (lf 11879669903) (lf 16107110512) (lf 11879669903) (lf 11879669903)) (node (lf 1062970472298815684) (lf 1099000916973879352) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16040943787) (lf 104464611000356) (lf 16040943787) (lf 16040943787)) (lf 3490139))) (node (node (node (lf 7305658333200028598407) (lf 15033172003) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1515577) (lf 864791192066850870) (lf 1515577) (lf 1515577)) (node (lf 778311) (lf 97865662087176) (lf 778311) (lf 778311)) (node (lf 132507057856689) (lf 9003056039848619868208) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2080563219) (lf 1144021520621748288) (lf 2080563219) (lf 2080563219)) (node (lf 106115691389105) (lf 9372026976508780085344) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843421) (lf 13959299084) (lf 1843421) (lf 1843421)) (node (lf 14020088513050675347516) (lf 127557308317776) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1026915284114751620) (lf 109963377180726) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668971721) (lf 1004407181648838694) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547845) (lf 855785095008075832) (lf 16443547845) (lf 16443547845)) (lf 3211569)) (node (node (lf 16040583311) (lf 7084369466302363254814) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092566125297862) (lf 1044951124778221630) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057873069) (lf 96768163708966) (lf 132507057873069) (lf 132507057873069)) (lf 3309929))) (node (node (node (lf 13624270987) (lf 878301993499017246) (lf 13624270987) (lf 13624270987)) (node (lf 11585104751533025017882) (lf 7600977398250670227520) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 1826967) (lf 129751499767816) (lf 1826967) (lf 1826967)) (node (lf 68727597867123) (lf 127555295051826) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1269899) (lf 1135023667417153620) (lf 1269899) (lf 1269899)) (node (lf 46734412161093) (lf 1004406080123928584) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 6936768483318561112078) (lf 1843297) (lf 1843297)) (lf 140204578889919)) (node (node (lf 57727649128487) (lf 138551351017536) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893214411) (lf 1004400585250062384) (lf 13893214411) (lf 13893214411)) (node (lf 9076870068535266164902) (lf 15839002732) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506497)) (node (node (lf 11289920813158002606098) (lf 900806794946347038) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53331750395977) (lf 1099005866588143720) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007367613317292) (lf 8707908129171172032550) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3506545))))))
set_option maxRecDepth 524288 in
private def p27977 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e8280ec03500d5406e033894aa02b13ec80a4fb788663eda3b9c4330ee540662c8849500ce0ca41fb8344a02f1e0416e50158c4a1c223fec64d0ff71ff43fd4f6b8ef20b6a784cddd03323c2240ec4f51ed5095612a881ca02718bc78750119f061dea807c2af1e0b13cc7824fc79fea1ae27c4c4f31f11036e06d8fc6a01b07ec175500b86fe1322804c4c507793f6e27784d10d863f6a12ac81f1015094e129848504a93f4e7e986b49e0b3c1408e50078d5a3f7e27d8fdea00b10c43418442a0071a4c2265001850e0b5a7ffc69d05463e227fec11d1ed33da416d4ffb89e61a7415186c703e61bdc7fccf6705b13fde31a86dc9feb3c644054ff38d3a3de27b8c4ef092613447b84f3f88663cfa3b8c81f0ee13fc621882ff087d1d9e41487669fdf18a47f44fed857635b27f5cf9510111ece41487b308d13fa635386ab0a793f9e09b84fb1f820af424287069f0b0a947c28fb49e7b10cc79e4f8d89563e327f2c4f7084a126c2864f858e660a1c7c24fe38e6619f441488090d711e063c187809fc320bc3d3c7fd0f4d3f7e36687069fbb1a4c27186ea9e0713d41588f029fb71bdc7cb85049fb313742884fd78b161af27eac4f702723f5215ac0fb05691406248840b0a013f5607582bf1df13f4e23183449fa31b0c7c64fcf89b6108c2864fcd89e61a9415686f69e071b0c7818ef49f4f124420685028f971de43bf88290f9a1ccc3e58fa702391cf63c1873c9f97131c3754769901e1da27e4c5d11de13c0e7818f8c9f8f034c00f4f6b9ed604727c8c7790efe20a43e687330f96047425185049f0f0a9c7c38f909ecf3d9c4134fc58c460f7a7e1c4fb057a04bc26387069f8313ec15e8ef89f373e6c3994fbf8daa1b4c29e4fbd8e763ddc16c4fbb886613842264fb9886611327dbc30d08913ed60718f809abf357c1688d4e9f6710cc2244fb189d63ebe14c86ea9f5b1f343e5407389f60b14312870a80e301c400280729f5713ec16287069f4b1de47d24f4f8ade15447a74fa98c0219327d3c4570a093e9614382d89f4718a4315853c9f4318943824f9f8f8a207c40e8f9d8d8a0a1c370461d89d61bb230bc6170c3a14f27bac4f31ee93e6e41487c2856b13f415a80eb025d3dd628287c310521ccc4138f749f331f2c7bbc7cd0efd1eae7bb87aa9f2f1f0c7cac829104d3e4e27385eb0dd93e4627986a5054e1bda7c7c7c31df53e3627986a505621bda7c5c06b06d53e2637b8f87904e3e16414877905ad3e0e40f881c9f0313d415080f702393dfe3d887cd10461b827bec3470f231eac40f87908f5b203c3d64f7b8862122c2218f1b1df53de627986c31eca1bdc40e8f77903e20aa7bac11d08ce1bda7b9c56f0e093dc637085051e2b3c5440e4f6f8d8a1b827b6c7cd0e75204e3e587cd10253dae16b8f698e663d9e41487789ecb1b0c37045fd89ee17f20abc03302ad3d8e24c84e508951dce270830d089515f6356870680bb052c2be805c8eab15442cf474b8aaa3c7c2d147438ee61d0a28bc5b11ebd145602481410a2e059428a851902aa3d6c7af451782821d2c3a6881710321cfc3aa81550a2e3d7a7b0c055090d273e2378471139d1dd63f887749ebf01e40ce4f5d8e621fc43a24f5b877e1cfa3c5c7c10f153d663a7873e82b305040ac45d78b5e175a7abc5710a793d56199801e9ea718cc2fb4f518932121a7a7c6510b41017602e81708b7b00f42de47dd900e1f727a6c7570af23cc2387c70f00051c4638880028ee7201c3b94f4b85e6152c21e830a8ec7205c3b1480589860eea3b2c765100e1d5a374c6e9096a1bc2192c2f706491fae3f888048fb314743a688190fa51c7638e87ea8e9f205c3a547158ade167a2bcc7150e9d0f7628e871d0fb10ce617c805907ba15e419c4f498b6a16dc2644f478e9a20643aa4721877e1c827a2c2f7007e158c190475385ee00fc2b1832282c7050c0b143bf902e1d4a1dcc3bf09660ee27a1cf1d02293d0604487e90e4b1f043924f3f89323cf6272844c9e771c8c3c4c8070f113ce603b80889e6f052401f856302bd3cd63f28f33900e1d0a3eac549005e05622ffc7150faa14722fec4d9092e143a290c5fd0a4217fa798c14500920592795c72b155f20a43994aa99e562aa455683f1155d2aa620483fd15513cbe133826312613cb6132895c9e57103c20183f715713ca6023856902c93c9e14a815b01aa08c2792c53d0c3e17ea50ac69d0d7a27f616d89d5901a203c3be49cf89ee142c38284c307bd169e2d389cf13fe16344fe47958ffa1e522d3c5a713ae162c4ea45a78b1e164450a45a58b4e147c2d24f2389ee10cc24b84869e4305fc0b98c38825b03ec0964f1f86b20d2c243436f890e132433a853d0daa1ac2080c101026a040e081801e86d30dbc23783688b7b0bdc223855f064916ee2de85bb09913c7607e80ff003d3c6e3e28f19903e1eaa78bc10301053c5640f87c49e270e1c1f346ff89f6121c37f84c888c3119c23086f69e2313e4197837f08260f82787c4f708320cbc1f24f0d865e13dc20c83e09e1713dc20f84db0a193c2661f8c5103063162783c4f501ee1b1c08f8f058dee3c0e39d87cd10610406072810102693c062a9859c9dff17842f8853c9dfb0a9477a4efb89de122c26685049df303ec0974ef7899e101c2834ef581c60472779c14102ad) (q (ReplayFast.packedGroup 6 0x158c19250e98f4e1f22873c465079943961f68f28a1c70aac07b9068a1c3182486fc3d1079e1194254811aa1bb12041f350db858604ba7bec2ff09a63df422050d99f8e110a86bc0930fd9435682386dca1a7137c08950d1890a04ba851c41b2145433e21284df0936143a866c0fb219703ac15f812ea1931cec1a150c78442086c08850c589860ef2861c5c70cc9430601c806ca17f1ab4161870c9f571b347d5507581ee41d285ec04d00d9205e0498816a1771e9c39c50b988ce1ae285bc5eb053242d64028f92a1671aa4101867a9f1b129c37a4ef5955e3e547c68ef4a163125c801446988d21e541a250af8d9a42b635682c10e0d207e24b881ea15714f430cc3850c320f7a854c6c31e031a7437a452b8aa63c042958696a0f30d1c3c8c791087d039e0739078a14f3fa438250a58d8e16ee34e84f287b716ec1ed8388a1470cbc1f050a18932400a84fc2990ddd427617f90909fb71a747ed509b86520f3284cc039063d425e36286dc903303b440c50958c4e0f8a849c6c70de9424626686831df63c6e78d843ea11f3e5c282508d9e321f14282508b88823c643e28502a1131edc418508781b21a5a842c0e5003d420e34e90818d8613ca83fc5d10c9541f6239812ca0f70aac08e50798402031a83bc37f07bd41d636382ab1e0941ce1b983cca0e312a41e6506f8a863bca836c4cd0d06140c78d8442a0b3113c7a28230a0531b343844fa7a0521ad27bdc7b51ef63e9c17e867d089d4146387872ea05b204c284502988c60d027d3c58b0d7d3e4655787c30a113dee39d87b50b160d0423186bc9ebf1b343824f2da0a21c12794c37307953c963d083ca9e430eac2644f078c120f2a77bc0350072112a414c053090d207e26c850c9033039c00f481789e24162224c433089120462d98f24901f13bc77b480d89de3e423e5c4ef0f95040627e8100900f03dc81647f3891a40a23f8c4cd1ef51fb61578f068fc3106c40847d789de3e9a0abc54f02ad1f560a18f5e8fa7099c79647d182fa3c823e6c1851e511bde0a087d4823f13d408f416182860582284c4ef0a1107fe0a381fe82cb050c0b24169828605a20cec14503390c1e179830686130bcc184430b85e60c2a0aac14102a90f3627883cc888710c4221443f886210fa283c4ef0a0d13ce27986f6824713d4091411b89ea046a090c4f502411be627986f88deb13cc37a46fd89e61bf21e9c4f107a50f4627883d0879713c41e543cf89e20f3a0a9c14102a51ede3e687b68f2f1f343cb4713900e1c4a3dcc8190f711c4640c87108f0f20643c3474190321d0238dc80f0e351ed6407880c8f33207c3cc479b903e1e6a3bbc8290f691dbe414876e86fb1ddc1be47c18eee1fca3dfc7770fc11e363bb878c8e3f1f0438f47318fe21cc228ec8170a391c3e40b870e8f7b205c3f64729902e1ca228ec7d10a391eee3eb851c8f731f4c28e44ad8f7a12b23dbc7bf09591ed63dc84ac8f331eec25644698f6e11a238dc7b508d10df63cc837c80071c6c00147178e2e000a389c713000541ae34e900f8d8e03dc80741678286059a280c4ef0a0141a6071811d89ea0472281c4ef0a053ede24c84e11f6d1bee27986fa9dfb13d477e4f7389f63dca7e0c1371f813d8e2198f629fb313ec7ec4f4b80623d2a28bc1450a2d04b627e812c9e2713e4789431d85ee0c72191c2f7064519ee21b867a818f10e4063415f8292057a0b8c14b02e1144e27b85128a2313dc288450f89ee143a286c4f70a19113e219844e889710cc225438985f60e2218fc2f7063d0c8617b832087c313e41f041a3829a068a1f1c4f907c50f7e27c83de87cb13e41f243e789f20f9a386c4fb0e191c1627d87048e1313ec3844209829e0822099c4fd02653be627e8ef8825f13f4097413189fa04c2383c4fb0e0d1c2e27d870aa097126c82542b5826e0ad2833c2b7200d3c2e24d8f0aa053100c814506580720eda831c0070145418607d905f81d60afc09ac4fd026941761988486a0b710142e88ee2a0b3046c25483cca0af0dfc1dd4feb9fd61ae2226c433089941562a9869720a714ac2cf444d89ca19f406c844c9ee71aac7b950518d1e1a2430b504f8de2176c376500389ca10cc06c90028bb7176c7f446f18bca1a44378504d89f20cbc243504b89ee136c20f850ea09307c4326479f8f9a1e7a823c7b110453f3e27b8fce8b43155c2d0450589de1412822c2650d421ae216ac9d505a9410e7b382daa083115c399503f8b221af281ec77905b13dde36886cf0a791e4e26386ee8e77203c3c942d38e763ddc169503b89ba3f927ffc4f31ffd3e863668fa0a0731b3416290149fff1b1c7ff50378d7a2024413c82909e6209c37b503589ee3f627d0c4fb1f4140ce40986bc9f9b1b1c7e64f759eea40c622b84551e0940be35684fb0c020b04386502d89261b1c1578f74a057099435086bca04f13f481350298b22019c17f83468afb13f4161857ca04f0b1409750258176064c05c444188621102224c4491f6e0c4c2fd502380ce316a7fec4f51ff91cce27a82db0ef21df4414880f0e66203408e84670d7940862d98fe8a03f0bfc7694fc586520d1238cc0030f821c6277ac4f505623bd2624c199187920461978fc48ffb1af430487fd10211ec63e687b08f0716946be472d8f061cb261dcc7b187605e462447a19052) (ReplayFast.packedGroup 6 0x232645288a70b163e2c44c47439c8e36f47518ebd02e61d0a0aac8c51186134c464813d118d00be8338fdf0d4e1aac14986cd09d61bb48fa85ed0eaa00bc6f9826f1bd900be366829309d61bac3768d97034e0bac1108fdf0d561a9c83391f523e61b641648d93005e1d143ba82891bdd00be2a1815902aa00bc015818b1935365e8338fdf0d4e1aac14986cd09d61bb48fa85ed0eaa1bac8f991f71b2e37566eb826f1ba9365e3768e1d1c4208dc1378d9702f2224c44a8efea3ef0a4c13a827d1d5137ae13a827d1bd547d60a58171002a3bfa8f9c1ab043e0baa8f0c2751c41232644a88c923c2232a8f8c01b1fd147be13e826f1c31387670e827d04de385270ecea304ea38728b0c48b22c147b613291e0a3d7105428647198e32167a8f4c27d1a91479e3669014a3cb204c35e51e3830a36128f0c4930b1a40cc28251df855639da8eec00b001a3fa28edc4d9092e14428ecc5710d61475e20384111331176e09b85daa3ab124c28251d388e201ca8e8c7090e161aac7df51cf88e60ae477c51cd899e140a8e5c4cf080a140a782c66d07b2199277ac4e51f650ac607186a109260ac47828ef50a0940b67f4853d0c561c12099c6ed02661baa7ebc493081640b47eb423b8286051c11d44a58e721e9c39b84f501260ca438d84a50799129e25383caa3931894385870908e21aac25a844b1f72157c7df51c7870e007a3b9c4990ee547162db83889e5b0af417745db81f6044a099c6cd0bb63cb2081c0e5026604c40748102822f3fa4385410d821a12dc08b4fef8e0e3fbc38451c38836188c33551c19cb202c466f51bf8b2e46f63df8748a3771b1c8b151b98e6a438a834c47309060daa2b5c56b20d146de2a18ef3236b3d640b2508d899a42328d9c137235d44968928306a3631ae412a86e4a35f13ac8d740e581ca3be28d7c293235b03ec08851ab89ce46a62fa86eca34f17d41de51a587b210aa8d1c373079d46862f686eca33f130c384508581d24212783c40106e60ca4783519d891e12544c34fc3a1a2144423884731f85434625b84b5057a434415e87069f8f1a0c7e3519b8c4a1992676c4db19d911a6278832908d146662e886c50dc5465e05081309f8f3f1c21f519581fa0e242645155a2aa048a8c9c2bb0e151ede3db8822a3230aec177518f8d4243628c6cf330e45462e2f681b8a303124c8c051898bda06c28c3c03d064946162508504a3073e5c2815181891e26b28bfc4d3088545f62b98571090d45e68bc83e0a2f745ec4d88493092a26228bdc48b091a26228bcc1df07bd1c662a98718a2ef104c1db47438a9e05543a18288a2c7458c2814c098d3a4362603cc070db630228bac2ff08813d968238f649fd71b0c7f584f2a2e71ae4409c8130a0545c634e86a112dd45be20e85129e0b128c2508f04a1b3123c34184d521b133b621185129907126c2884c179906305c0588ceca2db1044283480d854a038c40682d6a2d70c5406b8f62a2d31a4437451678e3a17528b2c3bf033942d626e84230bd642d2408c6eb0dd2130c36785eb1021458e41387c2a2c33e6c84e481190220f7a8afc6830d7145767c18734a2b7001c036476b8f0e1daa3ddc07d003d1c662a886e88c0b02841f346038e32181430187baa2b314743c2437d929204f41be51578d5a452a8aad0bb07a1403614e826b2019454e13591518566403277acef50f85453e203840d14a945362ed86170e09450601c8324a0f70bec264437d929204dc1be89512282254a1bec94906fa41ec15b86ad12aa452e312870aa0f704dc4a8895320f6245a8a4d1390a09451e7ba895aa287019c05e512989a23dd284ec4cd0a05172631183de8ad73e6c77d437d929204f44a9837d0ad625242e4906722851db634e86b48b9344a44a58951128e102c26681370a0644e448b437d92a613bc2b59129129204dc4ab883f129625444ac8917081642742c58431099a3bec34187c30f8a1f1c55787a11f061ed439d86bf0d6a43dc23386a121f603dc362826902361b743bb876d011a17241be514582d6007a89dcfbf0e0941ee83d89468ad7254c4a4856b227625248a1c13712a245064ad8917227f13347bac0f7055e1b1c7ba513b907a210415d90218b9a0a4c36684eb0dda15647ef90210e11173636684eb05261baa2b5c95112b244a44a9833b1df61f1478c841109aa44ec21f844300621f243fd87c70f6a20fc41d8957125e07c42c6864d0d6a193c2d5856b0d3617442e6913d8f761e2c183513b8d06255a89cc7c3226f2abc871507b81c63bec3e18aaf01ee41ea89ac37f226707341ef5131800e13a47a1512f8126046a896c2b305d544ae0c48e3ca25325442458952a24f0564892c78d0e91448e38287070c020a7488b83d0a2431cf422e811aa0eb038c83a511f90361b7288ec0932135446e00280a29feb3fd435a51198d8a1dda88bc7a90e7a047a88ac2fd0779439e873811aa2270cbc1ef43a7894e0e9a888c7b50e763e9a887c823221b3eb428345db8bca176a885c3730eed442626283baa20f024c08f5105899a122c1ff82ff211542368468442a2070c8c2ad83baa20304d487fc097013a007a87ec41706fe425287dc329102d43e686286eea1ef019c2c88fd2a1eb164449750f387a202ac32650f18d4a4202877c11b1f53022c0558fa907cd43b61bf83e6a1d7))) (q (q (ReplayFast.packedGroup 6 0x11b41e1843b240e3ecc27682eb0bb215145dd817b16d117660e781b48a8b2d945b68bbf0a8a278c5d08b590cde05f43438afb0fd60d7438c87e70b4a0e2c31985d893c7064c0bd8aef10070d7403844ed88da12bc7d982f708fa12e433d8fb908760a543778b0115fe2e0c5cc8b9516fe1b6c2a2866f143a1a1c5c488030e9e09d45b881a1033e073c29e80db16aa1594021823502d10f0e5808295240a2edc175829d097212bc3778aff173a2c3c5d984ed160212e414a84af0dde0f0c5e144ed89f613dc27e8a7514e229f489f89e2878713e427684fb09ee13f41328ae714322b845678ad721c61b1c35280f701c6133424584310e6a1cdc3cc871b0786326a587cb0f02e22cb2587cb0f165b2f0c0bd8b6e961f01440ed8b0f032602ac5964bbf96da47bc36d817b17752ece5d986db177606540bd8c010aea2da25d9cbbf16da06542ba8c00943b13ec27e8bb314fa0aac50e4bb3855e0ab44f14aff970e2ecc0ca819302f62f3c57f921716b92ede14a9205056611f423f825704263e425b2cb6516b205fc5db4b6582f606545b252218a5a05bc00f4b9196822bd40c88b90a43f014403541e3a3ce487c0f1857502e111ee23d846d0aea19741b385a2a43f014402681e2a43b062c5e75145833e451290dc2ab13ed48663ab856d009215e40b44f5b8a2e3d6c0ac4b3d967a2e0c5a0817516a92cf690c8b3d030e2d6290cc17b02e62d0a90bc57500a205c290ac5af0339484e0cb8aec966f2e241708b36a2cb16c48b24b6d977e05ec5b65211a42205cc0be8aeca4232bbc0c48b3ca41f16ac2ea520d968a2e1c0b98b5ca3df2da436d8b6c98032ff436d8c00980f301c5ec4baf975e47bc59e818b16c947be0bf8173169d2ebe5a08b9102f22d525bdc4b9095e468259ac4af1fbd2c9e026806a96032c0414a8bd896030a5490281f7160206bc59384bb095e04541098bae964f2c0413a8b7a960347bc0cf920503ee2c9c59a8b3116022e22598c2e116752c0627c84fd014e2cc405880a3009a2c0259ac295240a07dc59382eb03aa2e740538b34a41712ec257920981b2045283ac6a520e9481e257846d042608547dc51efa40a07dc14e829505d609ac8f789309653029c59452059ce60a5425784bb0225480e00a853ca40327341578a30a3ff0a8415189daa3fb011c8f151fb80f206720b3c04702cd47e62d8819ca3ef18f42b38596a3eb01248f151f380a2007a8f8c3ed22c547be27d84fd055a0aac4ed49cb855a0abc4e551e78ade13e427d85b30ca218c28f1c56d02c9477e319861ea37f178c29e509d8676109a810c0490ad205927f3c2951f213f7e10e81149f2312ec7c5c4af02293cd613a8b7e9d7b141c284849f08a60f32751c48b213939ce27b84fd027d39b602680a29c6700ac0a94e1d9eb60672705ce0b176e2e0c0c58b429c17382c5c8818f1681382e0c38195169d38160c5819118a137ce0128ef29bd715246f08f350ba9378e2b38543237e37860158ef29baf0d5c7a24dd580ee06726dec09307f63e4408f4dab86520fcc1e6461f8b6617da2f3c61f066a0f7a18cc4e106fe105c2f383190769026604c8f169b4f0d742aa80390645365e24885089937114c23285031f36047251ac4e902291d0e24a858b22210f2e1fc86090e861bd422a84630a0643a41e54743905e20c43d38fad0796114c2814719807215541ae832082ab16342c58a34805f0a4c30e84eb0e861b3414986eb02aa40847ef801d005e1aac353848108e2419c104871923ce1c242998525002a17ec8f981711b5a0bdc006801500d60dac217862f155237846d58e7b02f2326a6c3cd871b62363c0c08c389b0f361c0ba818d188d361e63081771bcd1d0e366815520423f7c29287090bea365c3a14c418ff61f223a1c15520423f7c00e86a720ce082401782931c1e39c41388e768e3304f481a4155829a05241498fdf0d561b3438481551b5a1c64376865909c606c43a1487b867616720aac293005e36f40a786cd20ce055462088931fce477c43d4c418292052c0a7818b02fe361a0aac293005e05340a781491baa31040aa8da69bab0a4c0a7802f125e375c6ea81f71c65375e0a7802f1ced37560a6814f04e207dc7024c418016052c0a7801300d631026dec14d029e39b473982711c1536a62ad855f0dd130fe61f818b02fe065c6184c3f9b5206440bc8c3e9b53478c6194d9f8c46109c3364d43985a350c0bb8d389883367c0c881791881367e6f1817718b936561188d37818a08220aacda904e23652017c6cd0e1205541498fdd005e1d0c0e081c71bd637520aac6cd0e1205541498d37038247ba69bc293005e1b347ee874282ab05546cf8d369b5b19443aa4d9f8d9a1c241498fdd005e1d0c0e08fdf0d9a1c2414986ab0caa1d5470e4d97829a16fc8f881a29a6f0a4c30ec6cd0c391d0e164837d05dd055614986cd0c3a1b34384802f02aa16cc7ef8743125e060c0bc8dad05ce34da464c9030b16239a11bc581002a003417b88c882ab3f7c017829305921b3417781550e1216cc11b87438aba47740af42379b3e24ba0aac6ed09c60df2017c2931fbe1aac3538699090211c4366870920ce1b6416484eb0dda1bac2d985f10bea17b434991dd064a47cc3aa8d97029a069c77f82ef05d6097c0178155046e1d0c64d8d9f82f205fc6cf4c9b802a) (ReplayFast.packedGroup 6 0x1c342618f9187c60f9c197842e9f1707dc1754f799f223e2c24984d70a0a1f1478c8f790192036480289ae9ef33de41c591d709ae124c28287c70e761ed43e18aaf04d60a3427a86ad01ee1b1483689af086613947dc867d0d2a1a344aa893f21ee262c24c8fe701ba1174826877706e626927f3c0f7056e21a4433811b01163e8c0fb81e703ca06840b6853c9f733f9c7dc506d89ae124c282843116e21a0c823c7c51f061f0c27a84d701ee1b143bb9041871e1b727c8cf8b09ae3e42816c7c3155e438c4b44fe7893241627c5cf8b13813f7e7a2844e9f87101c8e64fab829208a27c5c9271f1626dc26789b71f23124c8a489689f17419c7bc44498dde12642244f7d855e46ea7bcc9b713863d4626788069c17382c18f4f358cfa1a0c5ca89649e4b135c1438b411e27404416c4a1585521ee422b8a149d4f03dc150904109413a960f6892e9d3f0dcc049811b21760f3273ed01105b939d614a84df0d9a1bb47d885e10be21a2c81644a181ee0a847fe43a789420e9a413c6af066a3c8a3dcc69d05520b6c7fe87790956209a2e7c5cf0b961ee2739c2a320862d7a737caaf1f2a047c25585ba9687137c24b8b429c3f0e7c7254e1784aa1b72706c2951c1703540864e0581fe044a700ce011c3e39d413a8ea49c03380470b826f1c19380613e82711cdd373617c8435090d36b600b8439232936460e381c30e19357e0de81bb04b534de25a84c7021d34b617f85911da5326e0a7814b04b131ee6968e9f087a3a9a5c3c2a1170d30fe7158e7d04ea3ac261dc43109a61e62603c6090ffa19342298f250fe91ff634e87fc8f23125426b82ff0d061e441a046b78d6e115435f4c038c4e444a600cf9516bd2f9e30486fb1fc2468a5f0c0f7223129f62478a7c979f08c41148673041121fe04d8f1290fb21f443f801e978740d42388faa97530a8c1438ba8977f0a640894bbb8d3a0aa47bc4bb781b204425d9c3ef06e617442c5879c97531a7426986831ef12e9624d84190a1d2e8633e8b948f3b125426b868305fe44443ce83a0972b137c5ca4b9d89ae1a0c17f8f9d208e10fa5ccc46f0a1d2e5624b80d91f712e4630483ef0c951f6633787d902c92e262c6858b12692e1e14f82a313c9136617e84d897071a848f64b7f89ae46625bbc48d1ef92bb62dc8aec96eb063c7024b73a30226c25b8c48b21211b962af86e496df15bc6d64b6d89b647aa04cc38701312da607590da8fc313ec3f041578282055a5b2c48b099a422a50ec497143904ee09d8fc296bf1b1c15185ba96bb182425386f896b33ef408f4b5787ca0f8c19b91c68a03140420587c916ab1fec32746ab8d561a9c7df86170e112d4e2198f5096a32abc27a86c51f0203dc22e877687b710cc272807f899201fc1ed4b4f846208a43398696968f0bdc5a2c4e51687036422543cb8d8e0f2a5a0c28723312cf66af82cb059a352a45ec2bb005d22d645a88bc917313ac08948b5916a174445c4b3b89d20ef226cc49709b23eca145c28b05e12be657c8c3b030a06446c84b378dae132253ec68314f92cc643c86c716612cd676d8e510c723b72598c86d10ca21a442c88790926133c202869d055e458a596c4c70dd92ca6436858b10a92be663d8e0102ee3732464c8c912011f4661f8af90fa2363c0c48c46962307dc8964b0f855e13cc583c46702392c06157910695ff1b3427d82fb086a13ac07d84c895f717b414b86e895f330fc62c8da302ee377257ac4e508952bc68b0811c95df03ac12d4aed834e17ea573c61f0bee16d43824a7d89aa43542214a71881241fa50ec4d908951b9622383228dbf1b7c25086e49433124c83649e39f2e3f323f3cf9b023d188634e90d68c3734dc115447b8c42186c29e41e388f6078c4a445c58b8a14f23e6c1430f9913b62768b908e3f04fc0884687899e3dd210cc2191fbd11ee23d8b3a8bb300dc0af447b859239ca236c71f0e8d078e59d81e303ee39ca0f1cb9d08da48140f1826b052a2c044f181b9242213b42ba85510b3e05c423d85ef000a482c19245458342067c910920302e113b62768b0703122d3a276c18b242511b65ce8545240a078c1358295160213b490b85d9180e1a1c598846c8bb348140f1826b0a8a12e414a84af0dd6287459d82e117cd13b627681e316624812276c5d90a8a2c04276817f14e21f9c5a38a1916bd29c614a8b4516ba28660ad921e8fcf2c042a285d909da05fc3f389e3175e2c440e88b2893c7078c25d829516691f9e14a81af02b6487c1388b5289db48140f1826b052a2d3c5e78be10fce06a427647e7897212bc60086ef14391766580920503c609ac2ec4545a40a078c13582951602087c2a28b87241a2d1490b921c8a8b078c10f920504d62c042a2868796a217660b9818b16de485c601454583c6083c9028b7f04de2cda276c27116ed11b60d491e703c10f0e1b986c30795078e90282951602078c7058b3d0aea0f0c028912d02e10f0e1e1846d1682063457a446d8326061c57643c397062d0c0c48afa83c72f0c14a8f91160211b40bd8193032a0f0c0d48295176e2bfc10981e304e209bc5b941e389da09d45d28af91752078c5ab44ed96ea2bc45a98b7703c7076c0f1446d878606a45808295176e2bfc5b88fe704263cd21e1c3c30976089c14a8f8a87872c0414a8bb715fe05740a49205095e)) (q (ReplayFast.packedGroup 6 0x1ab4385509783ee254a823c29d208e0adc36286dd10362abc8718966a0db1b1457d911ea08f411c40d9096a08f3e5484189bca01b38f474e863d1d313f464b3826512792c2e2ac855b089d14c629185310bed173626b84f50b9a1a0c4da89a1130e3f44361837300ce20ac58587988b9b038c350919d09ae1ae4404880b155e3c6409180930b993fc634189509ea30b2408c863308a2385e09e911897c307ec1784afb89ea2f822e6c9a11fe22612228ca7908a20e3449285cd12560a4c2758493099e101c28187c31f2a411c496869d0d8e3f348b1900d12311736064840714320364491438d871a441c2e6481187da47322e6c38d08a229e42e689bb01c613d406482ab01ee22f44de86c71f9a20ac41880d91e323db48c089ad0246134c61d809322ea0dc483689a28f5b460480289ac8b9b13d407b86c501b226b482091b8871b114453c85cd071a1eb42678807224625ba3d6c0c9080e286406c8964871b29e4228838d0b991bc670b86b8871b0e3413591511ef20a4c2679156871b032406c8f791ea2124c26784f5136a03dc36284311432401453e838d0f5a12b22e6c45114f2259c853886110ca13d406480f7055e1b1c2dd882b1e320a3406c9181135a134c8208c3b22fe45d44dd83730cfa262427586f113462bec20d832f1021116e84187ab2009114622d892508a2116c2e68a789fbf3cfc7ef51c38ab21a5a2e6c28d2386219443089bb09d61bc42e691c7a0ea26f2836cc03131117362e686cd20d91f8631187e0a38741d44de82bb01ee1b14430886509ea438c39a91c9208226b28d9c33707cd454e36686ec88a3116c2288924a1471394264445188b629e44b3845113761a1e149915288a329e4135828d08a226f434381fd12a5114636280f704d60a3426b84f507161a741579083105620b441890410f6a3db44d684e51f7219f422886b521460abc84188311eda20ac36280f709ea41ac580845d13461e641b88c02a14726242c8893c88a313d422b8451092a048c3cc89890116024c1b890a31345429e7bc89bca0b3100c1948e9ea07f09c47085025813e007a22dc45b14f240fc8838493123a133c1ff85030f863e5414690a70d4224743e387b5204a0a341c59059208a245282cc67d0d06248c2729058a04b097c812512d898a0f82888c4e5089d430e15d91c8a07f116c53c9107051a124c26784070a061f0c7ca903f214f24ac27590a7208f20d441b8625225940fe3e18f950d42411c81f90a79f9a24b281fc91703fa1894362903ea08f19f43418f3f124540fe3e387b50f8a3e0c35a86dd0b02430a3f0c7e12386130c1c2859b214d409681f89149ec711641e64d9fa08220ac84149e58d56452a34ccdbd12c5116e53c838b051a2794272845b123209ac7dc867d0d32124c267891d07fe140c3e3873b0f6a43dc48a469987160a34272826b1f721a4c495868d0d2a19f441b916b1ec646cc49686c30d3a039c41a88370926133c203850322c61f1c3e7829d0f6a1cb448b86b90d6a07ec23d81e50116471c48a4687856e0baa22dca7913ca1a1c22d82b303f6466230bc5df0a79116e2678f7512de124c26784070a061f1c39d84e50716448c422884912be251c0fe869908b6113c17e89310b22019c1a3445b8d8a124c26785030f8e1ed43e28f830cfa1a3436e86170b8e19942c091110d6a116c82346998d2a17a422785551b3e1992343c9e5051a45ac24c8f3f1ec642845a3867d0d2a1a3434c91b30d0e40928e3c195033202f2812c0e70926133c28287c51f0621d44e486c501ee1b744ad81fd08f6251481282b301160792812c407099e124c28287cf0e5a1f1c3da87c3155e13bc08d845d08ce1ddc35c83932049039e07e80e6a36709ac15b91b28d3327947b18f3f0d1a1a5424c8b47099e3dd426784930a0a1f1c3da867d051a25bc8e3825f0d721a6415d914aa38f0aec8d9c2eb03fa3cdc114814f0c2e1aac38549e593ca09ac14691b3238d429615790a4a38f0acc0fd82e8a28b0acc17441e583ce45140f251b386fa0acc0fe919984d60a341755157900e27227bcc2b722ad27962038f7913ca2594267919912323dd44b751af83f60bba8ccc493099e140c3e387b5051a448c34186b904be453615d82ec93cb27947bcc9651ef2448c8b849e5880e2792896c6cd209e1c124f2c965051a279426791231232201c4b75123851a2114424896d09d6173436686f120db1a2c8a686ec9807106c60149e5899e124c28287c70f6a1f147c184ef0d061ae41be81fd224641b436289e50dc241041399162a247097c15d82ea9ef341b448c4a799ef225ec53c89b7225a448c8a4512d851a448c09b80fb225a04428cac28d0221448e89180c9220a262a891c493099e04dc8d7898b1e361a0c4e04a79936e29e48a48a79224619f479f89ae94f3448c341867d051a29e44e085cd0926133c20385030f863e547e689c294f30ad453c916189d6176a891d123225a04dc07d828d0222452606c89aea25b13944d751238926133c89191b30192110c78c87c51f85448e4e08493099e04dc28287c51e3240140649119851a0432883c493099e452286dc0932245435636191629ef33de44bd5091852a2522845c55b230d41fe028806ea0833e0c78c84d7091e1a0c21f904118753c6e1ff82ff1e36140a7bcc9271ef226da826c62f1fcf) (ReplayFast.packedGroup 6 0x1a8413186b88e3f05544bc8d7b01ee45344a982950e3e259c13180e322fe26ec27590eb136e07cc7fe517f82aa25e438f909792ce3dfe1318f848e3f254c14a914d02aa35ec08c838b0d5a0b0438f84eb0d9a43ac38689b70c5e268c1f790968e3f0a544bc89bb0e0e135c14386c5096a131c38f80c901b226b43d686831efd454613180e3103945360aa8979229a099c49e514d92f226f4739914583da24f27d0c29909d63e82891c6ef21663bfa88fc0d90d2935be25a8d6e969f08c42ac8b4ea09f1a0c3704fa1a09e3e8288cc4c502291a2e348868b1f451a5634a8f3ca20f1a3c2f886eea1d71b348d050898d8e42245af5097827e10ac6b550478dda1bac3448efea03f03fc2644d7b854225e26b7c4c70229297640c8a5c8a3f1494296859e88a3147c2284b378a6e14cc17d8b368f071494296859c85e30dac32e836684a313d407b86c52081055612881551af60bc46b7813d206a126c3198b890f053fc6033893a9adf09440aa8d7b05e218cc26f813d071626cc641898f0b160bfc1468e0b0b4a35ba7e9c06718e13ea617f84010b16123c27a80f70d8e16ec415882d105e20c461d873b0ff63db41b88341068e0c9c2328fa902453bc601f90ea9a5b162c80f42f1827a0e2c1788fd3052640d424d8e471a5a0e2c149813d206a126c72384df0a2612248b786610cc61ba4376867d0d82131c36681111de2032434e822105da0a7480285bb105620b478c87b522fe1ad42c889869fa7137c09e89c1219e144c4c7894300e2198c2c8806718f90bc626f813d07163fc4149903505e20bbc23884890936097c14e8e471fa634b64d78d2d13153f4e1c58e470a2645bc79a86cd0dda194c3824f3580e213d480290471e6a261c7e98984a08f367c4c8806718e5401627a893b127225147e9c43109a63f4a7f8c4df027a27044d990cf22de144c4c789a907d20dcc0498329079a1e9439d87f3128534b649f85a51a593f4e07b86c706e642242dd4f51827a0a348c844ad8e3612b279ac5911c85391e6d4831c85e304f414982f09c871a7436382af206d35ee84b8155059204641c689ad1af626f4721907512cd390e15786c70b7620bc3fd882d0e7603dc27a882b18761024159893d0b1a07c43f9864f1c8e39144c4838f06aa390a6bdc8bd1af53bde1b185a4850703f41044147828a051c1414d959b2a08aa0aac1550cfa2e54128828d02aa19f427289bb0dd6131c71ec0d91c2f139408a4d8381b204326bdc251137535c6272828d01b23ee20aac25102aa036424b813d206a441c4ac4a7d86ae3bdc1904a7784ea384252ec33316a529662dc81a2875305240a681ae874b0e9424f83a894870abc1558a7682ab09441648119071a18cc4dd8693214205542d28eec8c37162c76f45298d263ee2132c47108e60962128c2510a52296452e82650c36174409e84df0c6629f464185a48c37137c09e868304ca18cc36c838b0a42186c10e8c830b4a01c449d858d1b9e31f40c481f71cc1186e132863307161b64290828f0a6204f433e8a4305e20bb48ab82b70c35290e319838b0db2148414781f7027a1a0c2e882e9053a290c35989b5210620bc3fd893b081207c43274a438d0617445219083105e1fec49d840903e2358e2c6864e94871a0c5218e3c96ab2d54410452984a229642948a5c948707c452145298a5234ee09e8d828a5304f413286330db20e2c2de8b0b20aa089c2944a7d99062e2477445298ba203246b88d3b1af6162c2c685290d8a29f25f0c48f2009297652c825104ca174406486c514fa26b252cc0d904a1173624a858b08023f4a294c0330a9e0c243c587471de5116e2dc85f688a314a42fb426581b2099470b8a5884cb0364132825f08b60b2408c845109be04f4867916f14ba0a3c0fe82ef1b0609ac15d829d0d0601c479a85cd1275297606c8ff114b30b2408c8451027a116c6c145cd81ee1732132c0d905920464228813d17c20a3c6b18e1705920464228813d17c20a3c6b1845b14b23d441328a5d12d13d46164811908a204f4147893f1ac707f41784be197c2255252cc2c90232114409e8d6288b70b2408c8451027a0a34110914d01b2088414682c90232114409e80c91ea2296426b81f71ba60ba414e89af08b6270a52ec1f72289296627a86c514ba03dc52c4f5184422f8614682c90232114409e8be09de326d44a28d2d132138c604983cc9b3f26d417f899094b30abc52e8d9f14b1385e34189ae9ba7123c4d742519c2e09447a886d9059204641c5838d0ba24464823911f05c60b8417391231de23ae47348ecf0a4214c41358dd3035209c47184dd39ba608bc1048011001201ac64081891279447e82382c902320e342e882511ea21b641c5828d223e08c48a891578356148288fc28d05d608c488f9151a2463bc288fc6d90aba17dc30f85290eaa40341598fd0a08f44641648119071a17441288f510db20e2c585828d208e0b8475a911f1d95411e14682c90232411c1c651238d0626b2883c28f02192c2e29891c284a3385c585424f84a2093c2434b0b859204641c685d1051a0e2c7a8910716163ad46bf82e11d96447c79f81550b4a3ba288fc20f04de3a02585c6d909ca2c2c2fb85b90a423f7c08682e7035d3f7e272821f1fbd441e14682c902320e34272838b1f72411e33e85d109ae411c84b82eaa14f)))) (q (q (q (ReplayFast.packedGroup 6 0x21544298fa08737051c1c7830107460cec366838b074a098c1cd90af12d2259414c8fb11c8e1a4438943a5874a0e9c43488671cea25521cdd0af07350e9e26f89cf054203dc857839b01c6207482c828521d6253a1cdc6cd108a21247d0438f86020e8c0a3838f05420e6c1d38267128a41ac22e893b09a624d4398900487270e4c32743a7874e39cc0f981ed127d0e9e15080f7136a270c24781f30e6616344a2439ba07626444c3869d0862134c3f683a70116024c1b889850c4e10741f1438f8806125418083a309ea03dc3c8879504ce25145af906b105620b4417845d08ca3c6439d87fb0f2e26bc0f9858b0c9e0d041c7839b21111e5e24a84d305fe10fc35983408f2b100c24a83a5138626bc34e8b5f20d639cc17f87ed105a119405590c8874b07cc1d2479187460a84201833b0602051c26f838b0f220a64723879504ce40123cac49506763cd23c8c2a101ee10742868ec708de189c1f2808b0392047c334873d0bda20cc5af895a8747051c428884d0746260473a89488e2734b47b9859c8747213c42581470d3a1c4c4ba809307e20c044bb83a312e240ec4bd82af17cd0e8e269848f08620fc41b984f506520bfc88e87a30f4a1e6c78c871b074645d406f80e1010e021438b4713860225dc21884d30e2625c4398c69d09ea03dc15786c70fda16ec045882b1e1a0dc43cc4713860225dc0a3871312f60abc7d44713871640ec20e8971103e100c4bb82ff1da21fbc72343a789ea03dc84443438d3a3e547378f0f0df50c06858814789ea1e440a38301138210241a183a713661cc44d4837301261c4c131896d01ee0a8408f87350e7230ec3d386c1205e468a398c5cd03e63a9c35f858b0116404c4c743a78f22051c18083a70b9a26a404989c10e2707cc35fc0f705423da408f43a7828e1e441d385cd84ce250a1d3c49722fe1e440a38301138207cc4c783a58b163a9a1a1c791028e0c044e0840909be272434e82a9074a26a41a18bb313661a741d289a91f52263a1a1c81f08320d0a1d2c40901262f9a1a1cb4305fa2e5433e898f0e8620b45af43018f22051c26f830104c625b41a189c9139e3f944d4898f01ee0a84049911722390d0e34e8343074a26cc2698431083a1a7427a80f70fda4224045837121290d0e34e8343074b435c4d44343972a1a3424b80d90d2a10744378871201e1fb406e808b104e11ec1f14301828e137c18089c9139e3f944d4898f223a1e9439d901912850c063c881471ce607b44a142f5887e1ebc78c879510163e9a0a3c791028e0d0c17a8683074e0c044d742f58f22173417a83a48d73163435b45c393fa1ae21a1c3430f2217341d2c2a1074a26940f98f248713170c1c445cd828e0e9e26f8fe486872e8417ac1470f22135c07b82a11f3a206c5578b5106e21cc408f41478f220bd40a38987074e137c1a144d9811e1c3a1a1c2a1050e09445d4877b13220b644e781f31315051e8ce814706861a0c1d289a08687135c1a18f9c828f46740a343758552420a0a3c40309ae137c27a80f705420a1c5ce81470b8e17444a889af052a273c20e81f90c4e26d45e48667210641ac8448581105a11941c7873b06810bd63c882f506ea0e9e4c283a581260dcc26b84f501ee0a84362811f1d3e1cd422e879886ef1ed485c4375892a135c3ce8343828e0a1c15080f70806135c40d8823104a2abc5a887970f023e0408f838f05b21194055834285eb135c3c884df05ea0c044c589cf13220aa4841882b1f061e72180c1f305423c9217ac79105ea2e840f984030ba2162c32787f90f6a1ffc3cb87f71f061e6c3fa8aaf092a135c36f86dd0b9a1afc25583a7014a0b2c08f42f58806135c1c580f705420a1c36281470b8e0c0417a8ba112aa3e745a1829510363d143b781b703360a02180c6c5050e0a8424a869d16be2eec7c4906b105a19f435984650e76136217ac4df139e256c0fc8b43052a47aa0a3c6c5050e0a8407b840309ae1b8c40d8823104a2abc3b78b510f3e1e0408e811f028e0a0417a837506ee0b6406f80e1014e06741d2875706021c4a3cecba11f391e464bf84d7224225ec2e8879d12ee10c4341879120da25d23c8c4df0f222ece24d914c8f3b25fc890897b0ba2102426b879d12ea0dcc04991e710361e847b18afa8f3b1e4420c881e8f2325fc890897b0ba2102426b8971092a162c823897717660bfc34187910f3a25d43a19079064e119425483710e6e1fe4877504792fe44844bd89710b1625242e8840909ae479c40d8821155e1fec324864f0c0207ac8f68981208e438c4ae5047a392131c14a9046a24344844bf51ef87e20f3288ec40306e64472890c4df1fca1b1407b84d709be13d44b88403129207e48f68981139e25d41b9809306520f343d187a922421e628f6c4d707160abc841882b052a3e0c128897723ce2d0c2e391eb9e8a06e28f3c6c517421b72120c241090d209e1c288270a793d5617c8f5489b313641a0504781b2137c08a4f779eee411a3f7c29b129118563f78614949707cc0f68a4aa3931ab4160870ca2df1ab4160914a9e1f022c3008f0e9e573cac05d49cf8c4610748b789cf0a193a7e27a837301260fc474f811b08b246e63cc8734a0db0dcc836517f89be453620c850c8e63022c78640f58d5a03ce160870a8097012c07980f50e2f1c5c39880ca9ffb) (ReplayFast.packedGroup 6 0xf44792c6010e153c3e78783fb081a26943178f2b13153c3e24985090f862abc79287c70e7618bc79580f706fe18bc4c58f350236022c1f383271e1d3cd62328f0f9e1e24fa795c37f0826444a792c4930a1222f481682b70d5a124c28487c70e761f0c3d08aaf09d203dc4348867138226942688093023609ac06e845d08ca096c57d83d102da24fc1b8860120321c344c58fbf061e0ef42f9895497770dfc27585f50dda1ba41dd841317753c4e27585eb06fe105c1dd4f0f80ce16441a24f0d89860eec2108bbb898e130c5dd81149d4f0fec26785030f862abc3d08ea69dfb18bc8534ea786e63a7e04990e69cdf022c84a4dbd89d20c341db462387f626a22e4c5c90902188a6bdc3c11af5188e31191929af70aac6bd45c986fe105c2e44d7b936626a407b83fb15e135de88c83b69aeb0a6406c8fdd098e385a6b5cf7d12dd359e63a8dc302ee37da6b0c58b0a0135667fa84429a9b16348154d378ab60c92225c44b0636007a69ac67d1ff934b60128d278a923bca5a8cb511ac92eee1de86e5807a1b925dbc14712992e66205850896a3355c1688d6896871f043a84a758652365c3e187a121c929be34e90369497053c0a5825c948b07348e44a23828e260a50ac2cb059e3532431c58d03de193242fcb3d1acd20266d483248a53138c29447b98ab615647d947a98f521cf408d47b38ab617e23d6c77304423eda3d5c82d0f6a1ad23ced0830f562f823cbc4e9098a419478e476f898a044a3b3c29d050a0ba202cc0591ec11d0e29e868d21651bc634e86c31f8e209c1ca86f08e2f123c8af46df96aa1b7a2e6c48f0d0641121a1c0e312d900c601885cd0f3a173438b8031068641d451143438e86173438b82a9006207b416d87b9142a1de407185911cde299c1a1809314dd1d0e2e6871700621d0c13380310e2e17343a182a903da0b6c3dc87790efe115c0718f951f5a29d48c285ba8e87288c1588a448b9b00c42e687431ce61c5a3a1c0310b9a1d0c38b803120d6115c5258e431286433c2c8898e8e8700c42e68717055235b40188d65048a35144a1817f1376124c7214731a2060eda38bc71700621e74164826d1ac91c5e38b82670062250a38bc031139200c43988ea70d5a0b048a587168e631ab401882c12296292a38bc9c10b1a250a1bbc0d90d29033e795811e8063033c018837510623eb45f382871ad209fe14a895280f70ddc16b404b9efe01ea018c031019e425c03d849310a61f0c557873100963bf4142874301e213945db40318466033c03d8031137901ee24988530f8a3e0c3e1876f155e134407b82a1050e09fa018c2c910c6217c6bd80f70ece46044d684d50d063e7440d8823155e2d443d88f81023e1eb421f80df01c201ec01887168ecf051c4cb82c91af603643b98989058224f4038806718511d967cf88528d2b0a5408645ad852a255213fc6c51f3a2d447c08281023e09fc371867f0b5a037c03c876503fd08ee3c082d8843707cc16c404b8d061354247843109ea1a8413182a501c63ff47e390d910120bcc0188aaf0ece1ecc77e81210476012a067c0cf06ea20ac7c1821b0a571354112c6831f39086e06791db050e3ffc133893a842303dc58040cf8f2e33b43cb84db019e144c20a89c3042226aa067c0cf209614ac26a86830d2a08945a18f7f0436257a5a1c41501ee0a841438f7f1742258a112c0cf0a56135434186952096136c5a1850f08de03dc1508f9d044a206c1bf83e1155e022c08f4b4389aa1a0c20a80f7050e2eea34ac0f70d2a34b2295c9af01ee0a1c34a852a8ff30a1408647439efe259237bc54f02b11a563178b98844b1fe4112452b9b7a2682112c2c1054235aa10dc40f0b1635dc2958d74819f17f420a83e9092e136c82580cf04c62d0c5ca80d90d2a2d1c17e867d0d1a34dc087810d01e20a1414a8947043607cc15082d916b21df404987428437219c6034211812607cc07b82a1050e2d62067c5fd08762d0c5ca80d90762043410d8211044a35646938d611a6a03040678f5d0ded36f60f9809305422d625ddcd2d03e60a845dd4d2d934a024c1508f9d22ba047a40ec1f305b51e5e3d287970fdf099c49b47978f4a03dc15082870f2e20743be87b50fde19f43418b95132930ee7de811c980f3e8c8e447438e8626125f3c49310a52f8626a8be085ab0b5435b4bc989aa3e72519ca33155a164451c4a338b1a162c5194bbb8d8a3c4c3704b9989b610545cc9076974307cc0498b58973b10346cb4a5da2d6297406d49fd89d2044a4e7c5ef0775214e2688504909b1344413c49322e5205631291c8901b405c40a47f987fa103c4c247ef88ae42e21bbc37710391ebe31791c88ecb1d940ce47a589fe051a3cfc6270cc90dde3be845706ed1e76131896c8f2f0a84800479581ee0a846de479184ce07b416d473387da41ca398c49304c6203238fc1ef0b1a301a389c2ff0d211afe1b991ee8c2b1ad4326864f0d3e1a6c2e7c5cb0b9e1852348c48f09a610fa1d3c6cd1f410e9665e8c5b014a34121d1c6af20b90e6e2c68a78871f07bc2c682671d4d0bd624a82f486030a6c875415589ae3e720a3c1550e3e051c1d18301071e0e6c1d28263215e21144248e75128d0e961d286cd215e0e9c0f986bf0942022c04980e312c6404c4af43a79ba625a47d886a11fc6438a1d2c6cd2076)) (q (ReplayFast.packedGroup 6 0x1bce60087c28d570a6c5dd46498b16192234cc3bd07720dfc216445d88ba0452343c14f1f55188e1bf83e28c2b17d437745c9a272113e208850888270a54349844e871b134442982b19e2a1b8a04dc4cd087d000e08c84ff027e124c27f81190592000c319838d01361a74158841312c20abc3f690a510623eb40fd82b30a1202bc72444138c2a104c2e446158b92000c04d82b109263c4c07b82af0d31172604d85c9225244fc4d945c98de6124c06c877322521e5c4c78831081a3eb428441e58d261ba204dc4ff059204640018633071a026c275829303ca267c2f58f931e1a1ba20f2c8bd013713fc1648119000618cc1c684930136267c4ce88530f862abc7bc90e312c1026e24981e51392214c3e18aaf0136112e871896e813707944e4809b00050dc627c900a8137124c42987c70e761f0c7ca887510f213a40738371149603643b989910b920dfc20b8627212a41dc04f809b08de112a2e4c9ab203225121b8c6c50926214c3e28f830f861344274843116e21a0c57d82fd0dba0dc42e383bc83cb0a340f280030b92124c30a80d90ee6188c42987c3155e438c42488452185188e249896d13520d0c311898f0d421294871461583ca000c2e484930c2a214c3e18aaf0d0e10c424988530f862abc26880030592438c57d8849108a0aec1b881fb22960df418586aa8d0f438c4b2461592da26a41a18d7a88271a1c00141e59ef2000e0f2800313860ac44b484ff0ed6104c226913f135d104e4e1912913810f761bf84131b790bae04990e084a30ac44e441e58006124c12891d70a121f0c55790e303ca45c44b084cf1ad50796249825123ae14243e18f95051a000c0f282eb0f2d079612883dd0006094424991d70a121f0c7ca8a4b099a07947ba849323ae14243e18f95149613343e28f19087e0bcc3e487fb0f8e1ed44cf887301ee3a9c42381f10b1a18520f2c00304a2475c24985090f863e5452584cd051a19f45b28f750cfa000c12891d7092614243e18f951496133415980e704d61f243fd87c70e7613fc598899f10ea03dc75389ab108e256c0f8858d0fe63c9c32689910c020cbc43f902503c90f7634983dc8727026c8124251851a000c249825109a2214c3e18aaf21c6104417591711ad50bae268826b05660bac0fb914684a3000c2498251082214243e18aaf1f2a438c852896e84a3000c24984110a121f0c3e387c9155e1e847ca87b50e761fec3cb82510cfa1a4c52584cd0f2607ac423858d21ee1ad4326846708c61a74300881707251e4e15991988727264479589aa84a3124c20885090f863e5414682c90726292c128879296cb124c28487c90ff607ac37488470b8e358a525d0a51369094624984110a121f243fd84e9051a133442381f10b1a193c2e386ef09860942423cf7512891e5e85289c88f27113c1be4607946a11762749008889f13a42fa879314691136349839389d20364227826b051a08c42748393098e28d21c9c6ef0bea3cda128c4e9019244545b2411d8902017a08dc09321bd00be40c825a8007124c27f84f50006181c07b91d70a121f0c3e287cf0f922abc39687fb21c61dac15d802f023a26744b684cf0c5e472435686c11fce022c08d845d0f32250c0f8858d072602ea08ec49323ae14243e18aaf21c60aec27f876b0f8a13443cb84ff0926475c28487c50f862abc268811d08ce03747c186c50ed6438c07b811f053a113442382510ba21b7433e8a4b12ca03646b88f3f04be3f5c4af4a4b8d5a292c13580e707ba096c42e895100ae026c793801e908f216442b89610c5e472404d809f051a039c25a84c7003e210e06a8114823b1dac87180f7023a046c14e8797811611323b5c2c902321daa226cf830d8a1e5c4b0862f04a217447f389650dba11c422647978d5a4132073c0d101cd181e00182c909fe0464303876b871a2662303c0f70926104428487c3155e438c303876b1d4e2584833899c8ed7258c83389a88c0f124c20885090f862abc87187c70f6a1f147c187a101ee134436286070dba17444c98093023611942338f5d07a1181e249867d0d06181c753899507ba2582303c96313420f761358d7086f707c40338c5880073c3c45e8002861713a42f981b90ac60ef2134c7970229000e24984110a121f0c55790e301ee1f1c39d87b507160b24001837f0c5e3cac1bd896d12be162c134811b01160f9c193834500ce24c2134c46508ce0d141a086b50d7a019c032854b0d0609a43b5830a86f7000c1bcc62f0576429a001c493082214243e18aaf21c61f1c39d87b50f8a3e0c3d08f350b163c944b1896d108e210c04983291b5643ec7e284d10d8a0f441a0837906f6119c07080df00ca181c7ae80030a9619fc1ee4f2589fe3cd419d842d0926104428487c90ff63c942c58493082214243e3873b0f861e842748093065236ac1a0837105fa0eda79ac493082214243e18aaf21c603dc3e387b50f8a3e0c3d08f3512c625b44af809309a21b1408d846508ce0f447ae867d0d063edc4b24f5d9fee1ad279ac0f70926104428487c90ff61f0c5578f350236024c792c9390d5a0aec0f8858d1e4a193279ac6ad0576124c20885090f861e842328f5d1e6a26127aec4670926104428487c70f6a3d744d489390b1a1ad433e86831f6e26827aec2bb0d5a119424984110a121f0c3d08f358126) (ReplayFast.packedGroup 6 0x1c2824c29123413e9615483191f490b4e150826305a6438a823c6c70df1367e6cf8ea2860313ac180504584c62b4281dc48f1fd71a0c34e8fea972f2e1436d8b96a06f1a0c84643dda33e0f72818c3f7213540be27184c8844718bc111502d81b23cf2815c0fb204b139406c810ea02f04f48ed5015851a176a79ac4e91e69404e27385f521f1402e27391a6a01313a43b783bca00b053c0a582529ec715b42d88f629e631d3c1df8f310a321f526b3d0051b1a06146b3500582a206446b350018d3a07fa7fbc003028d3fd62a885f69fe70b14050870d0986131c1f3848302693fc626a86831fe53f9e2c690488ffb0ff43fe4f8784c63e1a7f1d18d01113f860158fdd8b5e01dc0448fdb8e4206725b4cf1917c11fe607d8b6889a7134c24785d10d0643648d880c90ff10e861d0863506813f5e75289489f8f32740528c249e773cec0444f1f8ae23c7c2d247ab8d3a1eac8524fbd8066449c18345e58bca45a27dbc32907ee024c8aa4fb18a92378237ac60907fa1b0c53887f50f423e5479484630de9176e26f85da9ad735ac411428b83ee0a2a7d5c2b9235d3ea6146813721a2176a7d3c4931fb5088e20a8622836706d411181b29f43137c09c85109f3f10dc2434d9f9b3e1f0a7b3c493211e2d7a793c2bf1e4d2e66248840b0c9e1ffc7d68b989abb3d9c7e64a6594ca2f0e18c87c2967b04e45e144ab87da473425587c2942b0bcc89e485f90be2cf450a8d5c9e9b3d343ea45c5886a10dc25e84bf0b893e4e7f889869f1b16bc8fd405b88e6092c02e817100b6121a7b0c35d1ec13e26007915a9eff355c67880a719493df631c920e9ef718dc9074f738ce219dc1174f6986be16920b3c23502cd1d463a8875d1ec70594000819c9ec315542d14f5d8936143279ac28f0bb53cae15c91969e4f03ac0508f2581f604d2777cd6d23d2356a3b1c0c101951d560bb81891bbd0e161c283e68a3718f43218eee88a311443aa41ff892647920b3c74f0ec6059c28d81fe9e273c4c730863b1cb13c4e31f863d1dbd048e07b80e30556048a4e7c4e906fe105c4e74f038a821f3418387870e993be61fd87b29d8b115c23283449cdf04dc07d84e501b246523c9c4fd01f61e4a379c6f31b57124c2844d9f8f423e541e74b65831637825a0cd9d1b6205fc6c44b0f81f604c2583c6cd09ba1baa11ec6a504791bf60fc847b0cc9033682880cc895713c4267910a88b3367c4cf43c788b20f1c3cc449f8d5a1c321e7c3d1079e118c7c6411b87f6046c3e18f25093d0f4e090811f08ca119c25484ab07a63f8437e4af189be04f42884ad982723be2569c0230a7e0e7c19f830695a30a7c8004acf81ee0a8408f4ac7813e358a55ac4e90bea0a6c377430f85420c3a532c0f70d8e40c4284411b8f422abc08d449f8a0e142424f8f268f671344283474381262abc3d08b71053a1c2c30090de89470fec187cb710f86128a0f2c4ff023204fc0f288bd0006269c1fd81e509fe046409f874309861b4c36a87b310da21ac27f82bb22961c2c7d1830f12ad1ece07b800310da21ac23886ad1fd225ac07182ab15e2447c4d84743800627140f284ff023204fc26882bb0e0e1ab458382ab12d51a1e15d90148137122c04d4545829615122f5c3fd21e5179e24a8f7a846f0be411b45dd89d642da252c3f70949136626b8b40889b1ecc1db43dda1ba1c2a1b8c66b0762199218dc4630df90b9604684d883cb13fc00182e503ca0c6c3e18efb15b22dcc1578ad309463c4c563431b80060c644e341e58006079418d87c3173a26341ee83710e7a20cc4e389a7137e0abc04983fb0c1236aa1b8cad1134d0c6e557811909fe04fc1728003089a2c0218cc0f71f2a2abc3638b0e83cb046427f813f05ca0a4c2f581e485cb0b940018ad705d73dd44e342e585ca000c17589c485cb000c567837f082e0b946018ad709fe45ec28287c3155e1772172cacf07ba105c1bf811909fe04fc2748003131a103418c82e51cb2470466f83b718ee029c18d806d009a347a18cc003159e0f74532811909fe04fc1b883188bbb39bc07b811f055e271a1b8c4e9098e482218cc31908660dfc20b85e709d20dc408283b707760bdc2ee826b0d0e1d0a532c0f716022abc3e18b9d14ca2acc7818ab49603438c4b54acf80062b3c1fd8b650f862abc568c0f71602271a567cad122522b3a718cec51d8618d476044a381260fec58385090946127c229811f217638c2793c4570f513c9625185068f53024c3d483ce847708ec3e74f158bde0ef2583c3fb0a0e2dc43e1462d8c5a0f9a37dcaaf1f2a1be437d84ab160d2eee2c7850085d7000c4df8411138e1b645dd87c3155e1e8417589a707ba26344a085a500e23c3e033858f18f92b4e77d850908222b4a753c2fb05ee0ef2749c6c30dc536f664980b11a0536ae37c86fb0956119c23191549af7098416d4b5d8df6118c5ae4d718cfa1fc26b5cfad10a5358e1bf91b295af13442668ad6980344344184bbb96ca10444df4b718f422abc0498121023e11948384b658a0e13444e2462b8d9a4724345862b22452cc6749833f1d31211e2cd884695f702946374a4b8d061b7251dc1ed1475211e2cc853c908b1a0c3b5481784c60a9416d47f38706020a187c4e90be60eec1de830f08591e5e2fa81b68f2710d483d477389a21b8a3b5c2670d71))) (q (q (ReplayFast.packedGroup 6 0x2c3c17781f7037e22d4700430f857201ba112c06f026e473a037c30f10da01bc1128865028e3c2c42c4225844a12948668836894b129409c8836894b0c3c4324225861e0894436885110b612944348093159e2abc3bc80f705422e840a381f3050e205c37c44a590920894434885100de21b4187829f04c61a8442d84a5103a1df43da88370c26241c57f890510721c5c2448b3a8c27126c7d0450983e6098c16d430f8a1221b4428885b07f61bcc187450990da2144112806f09a20a1c36282f717ce3dc43e2867d0d063e0c40886e311f6171c3fe422590b62144037886d0f361e5424983fb0a121bcc3e187c5155e3e0c309849910ba1334112830f861e20ca3cac79500dd1e6e037879b0f2b1e5443248398d420bdc822877d0f6a3ff438b867d102223e23cdc86d00de214442d879b109120ce41b887115fe21e2408c4991de91e6e578879b0efe3eb41fd8daa8f370a7c3cd8d7b113d1e6e131829f05b641142668f6703da3a9445783011155184e43c84fb0d5a373430980dd1f0220da3cac2f7001a0be400a849b084a2cb237cc2f705f62334461900b11611b8630486f88bd7222c0a388f289e3164445243cd8b1a22621d0c3f91d461f1c39d87c50f361334248832906e60bfc1d08a7485ab10b4398406f80de0b541e643f38d0641621e6c8690f06216c432885516520fcc2168ede865b1b14278837306590b56037885105aa21b4434885b10f22d7c304882d105e1cec3d387fb0bd6215216ac06f10a20f3409c90cd15fe244c438886d10d22174424828703e62ca43418263053e0b521e6c01510b6006c0518783106e21a40498b291a4101be428885b003600540378855079a20cc05186e10db20c0404646e18a6e1494489869710e221b442e88370d06024c69243cd89be0bdc17d83cd08460eda1e6c85b065213fc42c886d10f20fdc1b98b5f028e20bc41b87a702723e841e68473011604b2037c85110b601bc47588e709261b84442879511de2d7c4188fad1022238c43188b28f2b23ac57f88ed050e1b1417b8f710cfa1a0c5ae88e48dc3124c3ca406f916e1b8442d849110221f1c39d838b07e6003400a842700de2e9480c8838974b229c5c8c06718ed22ee0758f248dc3216c45b83f310a2006c00a88bb11ea109c5ce86f30f8a267c7c186e111ee2bfc44380a30126347a370c6c5050e134437048bb90b622dc1f9849110c614243e388bb0e76406449746e18dc219f417b88f50d0623c45aec0d9222122de5ae88f310c622da5aec85b07160fac2138903001a14b429280150b46228c037859100ce31d259dcb4711f12cb6035836695e312645a34ad98d06234a489c497168d17ae1fe84950b160ca42f5486389d20bdc17d8f149067474c7d0473d89163c6a18dc0930d8e0ff418d473985763e2a1e8cc011f990c6e39e88330e721e9c30482af06360f4241fc721242920ee36386c512251ff617b82fb09b22cec42c47ed85ee0bec27483b48b0f0a942c346f18d06134424986f08fb3124c81b461389fa03ac6e644b9897e12e42434611896e2cb228cc6110a32184a30bc5e90c2d1ede0d285d88ed316bc6ea46fb814e34422f5c5eb1f8919460d886510fa11bd60538c0c821f41c408746038d8e16ec7cb91d48bbb214c22a908087eb0fe43048d9e811b25641fa808c8b9711cc15c8ad887eb04e41fa44a784c6255a1fac4dd01f62efa046c3f5027a245c0468959094e13fc4aa908d08461772253c957128e252413180e303e61282252c1f3054e0f3c7b543f592b2023448b894720da13fc4ab8147129a1a84048849509ba144c20a894f094a438a046c959011a42bc4ad408d811a2562070c32907ea18242538f00811b13742e5808d129204f41498af1056642542898ced0122255c177848905da10544aa858b03d6097c3fe894e811b255c27f85cb028e253434e883b107e42c414c8951216a41ac3f6831912aa022c04680930f1e1fd40f9894f01c23c444a545cb8b9604e448b45cba19a245a1a0c1751c75038607080df08ca115c207858b06821eac762864d004e152c34086028b0f03dc2b544d38df63e3a229c319207908f61fe823c87a743248fe43cf9f2a1e8430483fd16b908f6154823c865b1edc5bf423d8c120f3c04983d284730a1c7ff4091929642dc861904b129a126c4a484df174a253c0f9809112b21bd44ad895721721fe44a382630d42134c8158950812307cc26f850f07d220ec41f894d09fe3f644ab895b028e1a743048917212620b441787b50ed21e9c3fd91a31e5219345c88863011602442328453065a161c2e5812d161e03ac14e894704c63ff411e87d904711be67fc86f89eb33d643e650c99eb237ca861d0cf12a92f2634187171792202a85cc031122d42de4a5909789362bc284ac4ff211b25340a38956a1130b0c853507b8abe450283ccc51188605cc61a50739bce062c6ed4339867204d2838c03d063d41b64a380e3122d31c617f8c708267138c3668132a0cb16cc32a85fa8fb7159c2cb90650fb5183e3de860e82cf03040b3506783963d7a832c74f0f9935966be86b31ac9417619d806c9af707b46bd4101a1fe040282cc7c517933e0c5e449d5891e1a0c56889d51ff91bee15486fa879f1cf441987390f4e024c30483ce88c320ac39a86c708c23e02828cd3f1a6605dc612504d8932) (ReplayFast.packedGroup 6 0x3e8a6b8c0c91ae10a9615280e31875368e202864a9b3f206c74943398ff20b0c07586ad083e142c2be9089098e0ce425c4d97a1c63e6c4074d8f8d52095a6c5d11d217608426c4ccbd193202bc66f481d880631da22bc4931039115618c87c3089e115c22a900e847708ec8b64d4b8162352a6c2c3e700dd36062f181a1036920762278f991039356e0fd919a9ab3137c09c8512847707cc11d4d5189ba144a621c179188533b609e8cec87ff0ffc6cb4d4198d236e40c88eb29a771a840ff46b18ce21ac2692c46f08e215fa651cca31b6636940c98c3c9947328c631818718b5328e0c6912a98eb0be417d83df00dd31460a6847a988f259c301896e88f7189c037847a988b10cc8174207840e0972081d0ff020530ce2498502985745f42d14c2388f211dc12b4c0da38231da600c1eb016e02ac6de4bff984205e461145f98bf240d2255c41109552fce208864e97db18544fe4be9899e0f4230ac4c7096e46a2273c4e70c292efe208840714712e9626f85128e03130c38083e696e72dcc0c681931b452dce71d81891b612d5626884d9080a443a05cc0b91d45177616c87790efe3e547d685dc969b3fe484149e185420a7c4f04b41960a3cbc130896a80ff01fc09a4b3b81d60afc8804b3981f6179a59bc635241d2cb62a3802d060d2ca66a88c2b0162328a582c9331e5e2502575c1ab1e6d2ab62a181911de52aae03b8177107129d627383ba840b081433d4247848e121a36ac5570b3d1b4e5b99181091626e208bc6d30daa3e8c08b489991321692519cea9146639c2532c14b029a0782519c27d1c3123e647c8c448f731ee42fb43a38292158c3a983a30a79287e74686351d1d0b8e74882e31d5127b63dc86650aaa154c7d9490785823aa247cc8f91bd91136226852091f306446c548f7854e410c87848658ba22d5426c485d90ba21945f948f186ae4262253c4a7128d068e2dc81a90aba057c00381a291df18e42d5839f0ba9239e473818b03122c12473caeb032e2d32472c6db17fd23360bf902090bb0e5c42e47c18ca6187a2a6c54d02b1058e2b681628ebb16c48fc863d0ace1d743e0860c9187230c5c248b7916e2f42463c1811071231636d8afc918709d45be48b784ea2eaa45ac03700d522ce0bd8235143d054e0bc8569009246d40a948b1807234da452c54302f215a42cb48a386c601c244fc33b00e122662aa8366804f0cfc01348859eb241ba43cc4c109620452432c39f17d121761cc8bec90b710342088aac90ab10cc851484988121044555446d88da335c76883991da911b62368ee3072e33a2236c395073e337a034c02502a611b403448398b6220e241dc5b100ee20e68fe8f47033920ce3548f56902f1344249918321511c4e341871288bf196c8d2405b890a016a1e3c45f078d009e0138f028f670a84532473d80661eca315c4cf0e79006600d8018871300dc83f40318db200c2040c08107110a5e14b862a8893138c22445e789d62efa205c40b0bcd20462478d58900f10d459b4019803244c2209c0d908251ff606c8fde8fdb13a427283248f67153c89281568f3736c40c28d888f2b41443cd87951a611e6e0be817b20f11e560c38d408f071e0c3ca8f09032a064c62347958f06310c6ed81971bcd1e0e3c1879502fa05fc63047958f0631440c28e3a8f0705ec0c1818118b10d063c18341168205ec0c18da28f071e0c8398187031e37723c1cd891b0a06546c7434182e605e41a0477d98c605dc6d946f9a3ae26dc20489968de327d44f6868313e51b8e29190528d6f18bc7f943dd858a18bc05083dc879b0f3448246138d061ada2fcc4711ebd0ba617488e48b970fb4267845508c6140c8748f2889e306540c78c328997194c66f80a71cb102e63e7872d01710f0e26783c289573e6c3d943f98862122c255406f80de21b21e6c68311f108de3638225855a458a037c3cd046e0894037814710ca04f46768858879b08dc112806f10b60f34001849301ee2ce442084eb2092218c36084ab10b10f36112800307f20f3400e8537041201bc299801b1ab6132c14e826f1dde35a414781a289973fb403743f9844a08dc0378f79079b21c4268880710f108de11b8225079a2194001851f1af90f3611b88690b1a228c42d822510d20fe46d587c3155e438c424885b044a21a41fc8dab0f860c642c688af10b60fe4356874285270a4c2c584f085270f344744237922614dc29282370d2e0a4c252c85d0d0621c21cdc8fb0d06242a174c68311d908de03788bd00de04f426f8c830f0635f442d85330a5a18c46c08237121a162c47742939a7601ba11bc60910d1089641b822500de216c11b829303f60a3409b8f2d026e0ad407d84fd086a2cdc41d84cb09ca13a48c082b905d2097c43c869d0736233448288f7055a47c21cdc39b118e23e41568fea87370e6c15688c50de2230a1cdc69d1fd6458c1f688f0852701bc149830f826e3eaa11bd01500dd08960378435044a13dc26f813d106e04ec07d8b370b9640d2112c8370a4a14b42cf806f061e2bfc25282bd1f82089400e8537056a082416482f7001a00540359069085a1fb455482371d823b6c73d826f116a0a3c757423794660e6c11b44a58a6614942fb8f350bf10c3e037828d22c201bc15a828d003a14dc104813701f613f429984350a4a2cdc27485f7061e)) (q (ReplayFast.packedGroup 6 0x20942cb8eb518d219843d145978c6631a403984ff01663ac4331865b1d6e165c1e084268b2f16ac759856718d201cc2cb8ead1e8a36e46a08d2d0c1e1cfa2cbc5ab0ace14fc011839f067e2b4c47087850f1628543de87e90fbe182c2e985970b261a7426881990cfe209a4f0c10d22ae089c2758fcb11711b7e03b80750dbd21960598c68904b31a4667807309fe10bc3d1c0b31d611b7e6f38d108c9b0e641cf8eb10b070d5c7564461838a37ba1bcc1c51d6e2aac6f7430f83b234420f7c41d014505863b8891c80e70584230816103de01cc1bc82bf1d520c3c4bc85831c8207b41518a468b0707e41518a5a86f305840f7858306f2451472045839ad204dc4bc437983f207ec1bc894880e707bc8b7816103de01cc2428fc106f225e2290cead0dbe333a0f7c16103de118609c8d6883df11840b081ef12f23c9c1bc446188563ac42308abb07e22b22230c42b1d62102423041ef826e35a20b0c16103de3c542908583065a137c7f280f7054219343b887a3134e266c6c589c68f47051c4cf862113251dc6511898c8c9b10743138eb10a1a11bc1f2808b16b202d466745838b06246a304c91d00ce24522c1c92d12523ffc13389148a4345bc29083790659148648d837996820b4e1368e86854b085412c421b80ce26220f7ca0f1d3d05860b0821b1e2a07bc152832d05a626fc12b89c685a7051c4cf825713310a96152892705a6286c15181f31d522b7c72042d39ff624b2152c4dd13e227a44fb86c70f4627c44f982a51d6e18244f58bb313ce162c2d28eb2854b390420486010382071c0e68f011c3237bc688882f0ff6192c7f3864d0b5e160c7a641ef82c2086c78a81ef1ad20cb485782a503e626640a389be854b0b4c4b580f705490b4e7fb82d312c10cb64b9814712f907be583867d1236249c49481ef1229086e507821a8567281c50682ff1401086e10d8d69124a0cb45719075055e0aca196cff7132d0ace75482b314e5086e45e81619ad2058410d813d1249058610d81611ad204f41968abf028e2b82196c2c9065a2aec53c8ada865b2f5407b8997028e135c5bf832d10362abc8718acb06f229ca230c42b156e0ff4758421b82c211842908927123e086c495877103e61024432858d12291dc614e89e103e6136485388210c021fec538421b923e086c49545218a42051c4df85210ee20a8475480f703e630ec16083428ee30a8410dc4d904362092290c99905423aa407b81f3054a0b044b0446192363c544b98147153a137c2308aa3053a2f54290877105563bf452f4771955210a475845219766135c07b832d151911865518ea916fe206c55790e3058225720b0cadd0a42058477a8e410ee2293449389c30632206c541846113812a0e0f68a38949b2a0c55089f11b3e2a7a3b8c1611dea39043b881f31c821e8e0f889cc8ee339040f9898112e6051c18c881b1546118626b8e92850302c463441619dea39040b08a17050207cc4f485d113e90a0678d85d1055e0a8455341619dea390475481610502249c4bd877108c22b123b8ce4100e20c64634877905ae064c49f42819dea39047548161124e137c24d850d07d22ecc2e38e4117aa0a043d14461828e2b92140cfd7050207b452642818d8e03dc23087710502066c0da47a395062a8454f8a8b01ee1b1c26b83730f45058616382330c723adc0ef81dd03ae34446f78e1900923e343ab857903e2058277acadf1d523ca448d82a31de93ca615082af1301285e50b82af05422a8278dc2af05422a1a50bc9f10546285a56fc2c7037a072c0e481c30466386475b8d111bde486428b4add8a42283e09e8d688a433c5478d85210b8e07dc7208a0f199e02d405380b11d623444634842f234a0d8c75b863d1d65283e56f8abb141e2b746cfc4d70632367a78dceb513763ca478d89969e53283c2e88a029e3717440a38ada9e2b04fc6b44f1183aa3aa2390c72123f13a7e4cb8925028e26e22e0c5c10dad1e8e27a87990e6a1e8c74f417d82fa364a0d6c4db035a37325a1c2e71ad101fe27e807e901b314c0528cfe82cb16c4023856d02ca2d0c306476b84c6115a36fc39f1d690ed64af82ff12c103862c580e083df07bc3b542f58d06162c20782f505fa0ed42e386de8ed7099c406876a81c3182432687f50f423e540704f0d80ce251260bc5ef182d2d5e63a8b5690870a544214b378a7e2cda5f6c29b17d92d061648b4080b711e402d420185f20802556c02515592cb61cf8b2c96cb150c5b24019801e0062265c65509951f6e0c287da982f12d478641678302059a230c2af08c11bd660b8fc701561bd2784c26312313b563578ed49e07024c0674ef5854224b276ac4810d5242aa762c0a7183d3abe04586be9acf359c63b46b78d5a1ada747ce49014e34521ebc3d7090d0fae1b983ea8403149429b820084af07cc12b4e8d85f20bec6c24117822e3fba73dc30d0771368e31789a487d70fac84d421b8f02086a370c1f30dc118161f0806e88a717446d1425b8c4e38ea12bc2a908a5080623d82fb0c0a01ba080c2bf04ae096c100816b020138ee20a90769c03136c0db83bd0776107c3a94de7837e38624f1c9e31df5110e7b28442868f163c1a34ddd8be646fa6edc0eb05861ab4577820d04b9375626d8dcd882a415a577c6ad05862bba6d8cf5f0bc23fa26d5c62f00de) (ReplayFast.packedGroup 6 0x6047568d2f1d0e0bcc2a3821f04163ae4738823f9e9619bc8ac417f9d6a01cc1c58db9199e00ac0bf81f59fba38620d4c83f011105fe03980011d6e3ad40bf8c691b7215242d5838b037e06ec6888def0ada06a475886371ef60f1430787e28353198c77b417f9b72152475b8001035238640bf80250a92071439e41a98a9205640bfcdef02ee0f4a0acc1bb00031cec0ac80010c1600dc0398ccf07623ab40168e41071605fc75b827d1d6615040d48e1900ee02241838723067615e41c48def119a14620d4c17f1d6e333c0fa8e4082ff0564000855d0c1600dc0398ccf07623ab4016838b02c606a470c416380ee1c84044400182b201cc66783b11d5a00043918f33092100060008eb702b201cc66783b11d5a00b4720838b014e0224688807702c500060ac80731b72333c1d88ead005a39041c584910e7e1d1c3a78725014e0224688800100ee38640e88def02e6478a0b1c1d91c3105660b18e410c16056411f8037164d058e75a830f1d6614fc720864302b2182c039838b199e0a040b18eb7071237bc0bf8569048a38640fac1d90df5058e75a80730c1605641878ccf050239047598643071616ac2b38b370fc61c743a783bf0f7a1d841c48def02fe23347b181630c1a07d46888e19054e3c42140c60b1c820a042c1430f82b2182c039830f0ade09f47b083b8861f182c039830f0cd20ee4195c35d0b490c3e7208ccf0c16056401b83630b2909f61b18460848b16bc8b38750847f0cac75841599d6a39046dc80730716333c0dc823f1bde05647598643031637ac2d585af1d6e074c70c423f805639042a48073071605cc693873f0e920efc38e8769061d05663058db9005639042a480730716485c49781871d0e091411f8ea91ce205643a4871d04fa0c3e0538f7d061d164e1aa8f4488c3195c41243979882472a126c24d090d0de65938d1080a3014445a432b815e3442184c40710b5059e073801e80e7333c19581671d5a0c242ad837906ae3ac403985d90f0901ce6dc81671d5a0de438c8eb3199e0cac1ab8eb1007201cc3c28543199e00ac36f83970e463ccc7798179243e37ba1cbc40701110de66678c690cfe059c7568379007e0c242ad81ab02bd0de66678c69061219fc6dc8ccf06f231a2184c1671d5a0cac19d8ccf1d6a0c241ab87190c9a3ac475986410a7e0e5c77887850ac61edc70c80d9005301dc2d78d2f0baa00a47a043979d663ad47588641199e36e41cb8def08c206e43368a5688c302a41a2439782f222948de8fb086133ad46678c690cfe059c7568ccf06560c242b1803f0fda3bc40a48c6905ee0cec03984ff072e3ac41aa8eb30a7e1184688845f1d6e18d43ed8def00ae03647a14461814a333a1cbc865199d0c26634867f1b7231a419d807309fe219475883551d6635040528d1108be3adc31a8de282cf0cac0b3833b072e17ec6678e4105023ad439d83631d6615041f4802d05e601cc27f87411c32051403b8307099e029c68884611d6e18f42d8856723f21d743ab87dd0f1217fc8fb859306121a8c0ca8681104d1d062ae8037035306a40af473b9c82333c05a8eb085030cec3268547165a1e2c05a8307014e1fa475880771a220a0470c45fb872e059c2fd8eb50cb715742ecc1ab0bb117ee0b3832b0676333c32685fb1d620d8c7598b2d0f161fa42a3807309fe0c1c59b80751d6e117c68845fb965a1e2c3f48547060e3dec03b8075061f3adc1878e18872f059c667832b067601cc27f8db90a9e17ec75a83971c8202d475883631d662d940c587490f7e029c8fb8d111d6e118632991a4872f333c19581670bf63ad436f8db90a9e0cec03984ff060e0e5c758866106a20d8c2158eb30cb6386439d8eb70e821d7c0bc84608ebf16c470e81568e833adc2a78ccf005a1cf67ad8d108e77117c0e38d111bde05e4798873f02ad196e0d381c110fe2962183c02d060d17ee016833b0c9a2cb43c5878d0fd21c9c044807700ea386468882811d6202d40df8e4085030d8c0ec8eb3166e3ada0b3cccf02ce0a04720416798d2333c016807309fe2f5c5ec865b0e7606ac2ae90650e7a19848ab85fb13c213ac2da85b71e921bac2158105043e08547c88d2f038a3a1c7388def02ce1cbc3b1473d8f4631a239dcc69199e00b4195833b1d6a0e7c596878d0e4e02940448d1100ee379a32dcc69199e0cac19d8db90cb63ad41bcc0b31d621b7c03984ff06f23acc556873f077e0294688845f037e3adc8fc8e1886f3198403984ff0aa22bb470c80a5085634441ec83788cb736e4634839f0e7a05dc6f78597814a0d160e28d108657333c2cb8e410cb60cac75680390b290cae32d85971c82333c1a2832a8cbb08547384595814e146685e8d1086572384319832b199e165c720807309fe36e42a784910e7e1d243a087bd0f7e1d7c05a8eb10cba194c2138eb31d6e0f040c585670b2a146437981f4892336e42a7802d02b10cae667865b0b2e0cac72083458df600dc85e432b91c21f7c66785970cb6018403981b91d6a0e7c7208a55092218cc758854709fe109c0538b9d078234443e383d91e0a1cec75b85810b5623bc1a287e30656183a470c7df1d6201cc27f842e904b15bc2d047df999e165c3c2c0b51c8119fe0588e408cb7165c305ce410502333a183cf3b060d165e03885968ba707346884597999e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19741fb8415103e096c4e089c3137e1d744d743f78cba0fdc40f8423138626fc31089a487ef197414283f7134e26a44d5875d13410fde32e82850c0a1e1c0b284231382270c4df8a171fe226ba0b2c3f701263c2c3b08d1f00ce47040e281bf039207346fe8e2b1d8e3b9415181648cbb0a143028929125624b44938423103e1972302cd591f4204e407d842308e6125c09789c1138626bc30289be8f0f3c2c4c8898b084626346ac869d123a096c86b89848f0b0b0408b42558d06135438b82551edd1da605380b51a3d1d8e6648e97015234323b0c09307ee31dc68f8f891cd9040e5c381028ebf335476380b51c91096e5b6846f04b507d631781f4820f105426f81068ddb326c8f9823e8cdf19bc4e2444d8dda2702083c10708991d761548ff08eb7162c3d54751925a051c4cf474d976e245a3a4cfcd12b91d0614690908c9b1934552473d984a354c0c88d328e77353c65080b118511c8e15781c9184e327c0528cee855f309c6a58c9e8207040c90d8a6282070abc39140e581ca040a391c2ad13bd0bd626a82f48d4703dc1c782a1174224e2226c4f706fe373422685b30d463d22370c95b03e60a8c3618fa50dc11c867ea8946844707cc07b82a116b22e840458223134d1c464ab8031122d19fe33f89be8ddb249c01889be8dc31b8449046df87fa2dc2351c47520ed1a0614a8958848f0924123467f924e051c4cc466f933a051c495465f852a255a32ec2a31fe2248a221c48f0d061354221465b815e02d46054659852a023232bc0b3191519563e98b048c9b27dc0a38a86865b0cb448d460f8a5626d2306c4d5209d143e26f813920fa143a305c0671319181614e8ff08bff33cc0528ca68bf717ec68e80b3192d17ee05680a519b909361268cb1015a3222126c0a5016633e2125c24b0499176623889ec8b2f0fc42038a88868b18bc037814d0689165627580fd0991160e2ca85830b2d17562748d768ba703ec16345ab85f20bec30245958b2a323a2d0c14d03aa47422cbccff015238fa2caccb7015e332a1eac3d50101160e05a80a71a1d09a627482688acf13ac190c321021906a67f481a88ac303ec45c454b8be236c2242c40915810c8608a80fb027d059e0b38320823b121408e4549867610ba2a1c04f1051146624886ec896f12d44024491896a4312230c4b722110ade15b82ec88532d6c5d88235174500a629b82fb1b5600a21e9c40f10910f1603b8306877f41a4792438991f20e240bc8185186d0e266db8c6702ee37b21bcc40d07ee2ada1a2c1d7022d0c864068cb6861f082c33d4281a10a04d213ec679041108fe40c825883eb38ec2378b6c835315fc89d416782ce30440538c1a82cf02ac0588c8e82bf425c0384143825604fa060c41b00de211a039c16b02cd011e19d842880530be46c2402786760c82000c0010052030432d8c6900e6333c0af80730716000402380290182196c634865502863acc0e380271bdd050e2b786d48183011c00080291b7203040e38def02f22dbc75940c19b7200a402380730716030463481431c32333c015817f0e463ccc77981570a863ab4759835d1e9d0306023800101823ac405685d2818336e4014807307160ec47568ccf0a9e050c70c817f231a37ca014c047000201cc1c58eb501823acc29f8ccf03ea06a411f8c69038e37bc0c18e8704fa3ac41dc86410ac61edc10e80291c3109f60238001047e31a40398eb5199e0e2c0e681c11a22386403a92150eb61c9479c802d0b0601c20d4c001008e3ad406081a91d6508fe667823f014a344211fc001039a011a013c0271d5906a60e38def0ad2070470c85af1e9a174a060ceb5008e000403986590ade333c0fa85a10182000402381c11c3201dc039838b004606a20fac073199e3ad41c58db902863f8470c41438002070402340c198d209f41ae83b8811300cc0fa4047800201cc1c581430112196c63480471d6603046f78ccf004e3ab40afc3b10f45030600081430112196c6348597199d011e00081430112196c634855d03563adc039838b199e057c79b86df004600ec7568d2f05e60c3c70c81450b620a046f7856d008e03043a691fd03023a1c10f820b1d7239c42a5823e8183051417987870e223d2c060865d1d710a060a18001199e0714140430f8286000466781bf0503344432f80a5015231a477b8eb0848b104451e415982fe46346f040899b723adc00080730716056400081431b7201cc1c581bf1a22333c36f802b01121c8c0fa8ead076202a475841f59e661bda0accccf1c321b7c2d88fdb02fd050e75b8eb5000201cc1c581431d662cdc3f187e5077e1e240ac81f518d200dc1228def0502386428b837885031edc0d285610ac624bc75c8ead03063d2c743821d1a5d09160dd8e190a2e0d120faceb700e60e2c59b87e90e4a1f8c3a781f50f9a37ba0fac00100e60e2c0dd8e19199e01dc011808882b33adc039838b166e1f8c1df874f000236e40ac8e190a2e34440e28def02f23d8a0bfc02b1e710566039838b166e1f947998db9155a31a43ee87e30e9e18d40ac8def02f222948fa815706763444756804d2181050e75a8eb7000201cc1c5817f0aae333c0a18c690f6e386403b91f90eb61c94044802d10063ab20a1c001199e3adc039838b004607d42ab85ab037606946f7815f125e3cdc0a1856d0076) (ReplayFast.packedGroup 6 0x24a416f8295219e057c3c24295852a2b8a16fc4d105d50ace13586c504be0b7c1bb8e9f09be433c288815f23b6182417784891c160a7463982b3207629bc2c889f886ef1b142688225892624b448f891922e2101c11242df84d6097c15e81471d3e476c1778995053a40ec3a842bd89a2124c4298f750f862abc225421b851e06240fe919083ef1a542f7821d037106260c481371c1a07dc436886b01c907de0c4828f0bb607dc0c481370436383445488ab01c9086e0fb81891e6a0b2410d81891e6a07dc2c68e6f056a097c4b689bb13661be42668d3a83ef062409b8e6f03ee0ad412f89310f1a24ea0fbc189051e176c0c48f350592062c0c4828f1cde1b4c362813704be07c40fb858d05de1cf414e82bd14de26d20c4c26b0311086e53c8ac2831306244b582df043604f41478d82843706240ffc9c5125226fc4dc84ab21c5062616f9017031225a4147825f12da259c249844f0f8e1f2449887b50ff616340f886b917e61b6c32c4189831204f41bb82de8313097c0ff8925124e245449584110b1a06220ffc2df01b2097c16481ff0f5a1a5403882e105ce000c4db893d043607c41558c5483ff3a7c37c86a1092610c4268884d0e0e07fc33e893f1e7e2e22218c4930b92270216fc2df12d60b7c49482df137e15ac16f89b90556425c4a081f100e2182c2d2878913190b7e16f856b12d2097c4b689650f46184c34a880b01922da216fc56b05be097c49587a30f1a248a16fc1470556038c350828f04be1e8c706869501920b7c218848f231e19bc4dd8943138213a482589fd0b1a263c2628067081e11a4398841513510b7e4d789ad127626540f8858d209601c42d28f9305bd1e8e09e82e7135a26dc49e89bb03e21cf22b5c56b15ae1af627f86d30a0a1f0c557896b21c624a22b5c25f09fe1b4c2b5896912da214c3e387b50c2625922b5c6a10ad61e8c00188530f8e1ed438b86bd141616344e9456b925603dc15585c90ad62b523d1c7a3124e248c26886a10d06104441347a38f1a17244d7478da31e032434a46e1880e1b823c5c57502e51e262c782df98da0b7c62c46bb8d3a1aea3aed1e11ced1d56249858d2066113a39ec6830b1a39a482a8e608313134469d417d8e7a062461081971a7105ce0b9875d0eaa05f23c3c6e9043e06e23c2c60b185d1dee0a389368ea31d444e347619c9231bc0588cd482e71d7461e817318951d7662d87551b491d364a089452076250a3a0c3b103711c864968003138d1c6e53c8a3884a309444e2470789a2204c383471180061c5c49147079a9a062e53c899883131cf40c5818918590ade13f826b056d1b862088a048d4707c48a1468789721c32340c62f134d00a629280288c2724c44b6858d0c250d1e03383468cbf3b1c1388e2a81cb0ae4072465d8c6a3952116c26d0459080e1018d8e8cb32d0c720462184fe3652307c27f179d181653e88f08b2b09fc7dc42bb83f60aea294c4390b2911fe13f852880b711fc02d45e584fe17922eec27f1ee508be13f822e845b09fc116423184fe08c2115c27f045508a613f8228840314ec10045d9820e2c1a2d6c27f041a04321d1c2f70745040664d810081c3038470045a384fe2d3a256c1071d510fde2a985a28563041c7204299814201bc87f427f853209fa146d08f1f9909fe340828d04fd0a5683a8a72851b0a54158895b051a252414282a31d4a17721e7c9f700062a921e4c68305e90ca61fd8a7e8247038c21880f7091a0ca438d84ad0e6e0f2409142b18562197a17ac4d105e90ce63c2825b00dd0bd66b58f6e85630ac417a8680856309fc158868085af0a7c13182d685632f9c3e28f8305621d04295829512a10ac65f387cf0e5a1f147c184d10e820a143628f9d0562171c14a867d0e820b1406c8f3d1e7e11c423987071e4a022c19c83e9096e453a19ccea5125e406c05e42f58e8209fc02583f684ff041c13f42d9858622ea158c2b117cd0aee31282bb14ca189434382bb2296045c25a85d884b718bc07a425582721fe2083c25b050a041c14a828d129209544ab412f997a04bc7324255811a13fc16c813923b6095216cc147122d095638887f9094e254412a894684b7038414a894c84ab1a8412a422397e230141cf8b2483eb07b481141ad9d8a30520b2cc73182a0e7c63f412f873e393a087c1791895041e14690910cbe137c07084ff020e267c0a3892d1f4204e407d84970936043c22c8d72820f03841428659052a13fc3a686c31f0e1c82070c28d21220a640b2828501c2041c0978223125104be0b280e103ea0a1435183f7020f3e8409c80fb08e6409a070c16503e618cc7858285025e038416c840f05ea041c12d89a6820f136c20a85131cb206b4083425b9352096c4d542f589b624a44958921082a0dfc40f82f512450b664c8898f123a263412dc2a9169903860f98f0b050a0f041fe825b01c208f44e482950dc1038649680e11251096e4c8823d123904be0b282851ab23e8409c80fb082a11cc24b812f053a096c4d389a913563fc44d0425b850a0a740f982d9053a1de43bd83cf1f06272430789c682cb0a6412d85ad050a0ce40fa8f0b07ee18142118165134e03dc150915122de258a302c98b131a03dc150915122de257a1fbc295122d0ce66ac8fa10672108c24b8969138226fc4d786a104c6095212dc299050a)) (q (ReplayFast.packedGroup 6 0x4ea09ec6a5011a122c266823682772c3c795808b07ea2942091c69d0f861f143e38f951f061ed4091825f0e2d048e36190830ece1832048d13f011b254c046813b129204f4048895704ae1a0c26a82550192048c34e90f51021048e091895a84ab048c4ad89530276252409e810709be044407d891712a604ec4a4908d19da254c046895704ae1a0c12a813b129204f4048875b12a909564a9813b129204f4048849512ad04ee4ab812312a602344ad82a3050e10c2091c1231292254c04681070276245c12a82870542241a12ac9530246252409d8917024625244a98947011a129c7c2413b811a095409c894723b625444ab84a713a9048e4a9808d0d8a405c4a884d5027a2e94048813b056e245c8368957128e13d40a380f705561a844a684150246253a225c27f021910fe0908f74887b134486a4431811a3fc412b43f781f60f4e272827f24110e968b58f5516a5095e4a88257122e0dde09c91da84af095c80b894884af023412b828701ee0a848a8895b128e0b042564257811a0dd44188f6d09fe051c4a68287159e084412b808b129e43f44aa434382421412184c7790efe1e847d68ebc85df44a44ac428b83d60a2c14842ed89c6441a175cc7d02ee380a173c63b0c6e372c6ff817718f10b8e31a86371dbd0b867898e671dd6191c77242df82da096215ec2bd1ca2396c31b8e5c857b0af4320863b1cc50af632e8e5285232cd431f86451dcd0a2e31e86471dc1094612880a7015e3312128cd0b016a32320fec381077507967268d2b087a397a0c4c4b30edd04de2718f76818307f414880c11622094409b8189057a24620c4c251027a094415e8189026e24a20c4c25105160af40fe8137124a24b424982ad0c063f3436384cd106206244918fad0bea2e74227891d03ca249a15ec251057a0b7c09e896685bf0af40fe88bd04a204f48e342bd84a2000c4b58251000607f445e9075138d0ace34e849323750a561848294805f4014017429587a62ac42018aba805f01cc017428f8d0613542748f191f060a520fec1fd051e0304588429597c210fc36e80c905fa171c22e426b9eea249a0fec1fd027a094211bc411046d08960ca8c7c84370e940d6c1ad015602c464c41ff9bd2312c0c68d9283fb09ac11281fd043607f411289c505be24a20fec225137208944b5886d12522c040ff8aaf055607f43e184a3173a0acc4c6422584d608944b3828b044a471c4924225844a0a2c14780c1123225bc4b680031f4e0a74176422589260a2c11284d1052a0a34496429585160af4112428b851e030439c426b826e0946060828a844b0944495421b852a28420fbcdc91d2e05d46fe41e5884239ea0c5c1751879057e6e78e99031a31f2072c40f0d45037671b82751c11030606080e5051e4582060c15f0316037414780e509d641242f686e90d9e1b440fe85e5043e46240a6847b0cd2199406088a307ee15d40b989148317039414785ed0c221ba4275813d218d037613580dc8243133c266899481bb0a3c07284eb02be41242f686e9182e19f436786d1098612fc3088b7b03fa0c0412f8d750bca431c10f86d32312053462886690cca160406083f7084e1274615857307ce0374045818b1486048439b87b5137a1aec4dc418b8006266c4d8862b1319062648f84cf0449057e072818b031204f481a8d5109363da40af85a70c1231f20c4c18b124a06240f2818b03ee276c5df89d713a21b1c34e8493099e458c13589ca83ef097c164892903ee29e450241f78822163448f892d099e40020c5c1e50312039412f818b027a476c81a8d510912126c7b4815f03ee24fc4a089451712390a0fbc28f01ca391c12f878503ee26644d7898b00ce164463841f78b1a390c22c8fd31321062e0c481e51d3e079412f82c9031607dc5278455149107de12f82c90316124c38d84550b9209ac512418b8316271c22a89be8317062c24980f708aa10440f8858d0eaa113c233869f0d361f0c3e48aaf0ff621dc439899f225e3f9c2e78bf283cb039414785f503ca0b9c3c341e597da03920c4c8bd01cb079409b82b5051e06240fe8e0d1cde3cb412f81f70436224c44a80e4843704dc10d82ad040222b4072421b8e9a24ea0fbc18903ca04dc706813703fa0a3c10082b901ca2c3c0a58149029a2994593865083cb07dc0f2894283ef07940c481fd051e097c13581f7043613fc09e8ced23b60bbc14e82bb13ae276c81d89d28437245410d8a2120ea291a10dc4d11eea086c4e341f783fa3d440fb42bb8ef625020fbc915127a07dc001894084372f9c3e19137126107960f289c504360794495813d000626ea10dc1e5138a0794495826b03ca086c1a1906b139107de0fe828f232107960fb813d03120aec0f282e112523a7c2688f750e410b8609e84311d3e09ac1bb41e5827a273c17182e103ca26e2171c2e305c30a3c2f781fd03720b8410e820b146a118421080710c1200043b0826f18bd0b8e14785ef03fa06e409e800304d60b8412f8a43043e0b8c76586db1d9d0aee0c481f708960bac170813d1d3e13448b786bd0576452c2388b4688970bac09e825f086209ac74f849310a61f1c3da8919106e1a8415d87108863000c74f42eb85c207f414788630bde0ea40dc89e50aae356a159c86b0fc2269a091c1231f6d07de147818903fa07dc135821b0566) (ReplayFast.packedGroup 6 0x340174393801a0e4a21ac00d0dd910c600685a0835300340d44269801a09a2039c00d00e510be00691d0847f003411f4281801a0a0220ec00d1da9105e0068ddc8203003408043f5801a152a1e6c00d16750efe0069100822f003408b43a9801a20ca1cdc00d0c2d0e5e006908486fb003437e436f801a211a180c00d180d0bee006868a852f003414b42f9801a297217bc00d1ce90bbe006881881b7003406d42e9801a3fa214ac00d1f7d0a4e0068f428403003478e41ff801a0dba0dbc00d1dfd06c6006853c803f003400f415f82be06c40c7819118c506c66248db2831707fc3be8181031505560b1815507e20fec55d416387fa10242088ab682ab2b242038ab8827b11c4240836b07620db209dc27f1c2904b62f6808c82131ab40a5814f058603ac12e40dd8c2a0232060c661026501be084806d8752023200ec1b10119006e26f8107027246b200ac00d029a1eea006c01d10e2003410082b710a20adc00d8913018204fc0188836801b006c489852500de030400d852d01ba2d1c24c800d052a167421788ed0c36242a006c01b05ee00342968525002a122424c806d052a16742178edf1da231dc63a88c9067e180447188e903e604ea06ec2b70a4a01bc29985f70036236c46a88d111ae416c578842e80df0adc00d806f1226037409f80a10036138403782b71226037409f879301f62d1c23984f905f204d4380880681bb048c00d40c1803a243c00d82f7168e244c244890309a22d7433e82b70eca236200ec01b05ee1a4c5ae401b803a006c252886c803b01bc060800d002a137c5d9806d0a4a14b400e859d0a6e006c34b82f71dda320476c833f052623aa00ec01d0183006c03782fb056e04b406080dd11b6236446988d10d0618ac4678c0300360adc06e88db11b2234c34180c111a214dc29286970a6617dc7e488d681bb0304096806f02aa058c100862718ea0fa40db87c3027a0ba402580dc85d32abc03786271d1a022c1008acf111d04f609680c102aa058c10082e900de189c17d8c0302790ba647a804b110d04f609e88fd0c5623aa0b1c16310d10b3613f8eb482c703040aa812d060245b43e387b516aa23d44ca88451139055600d8870827b04b4180849318ea0fa428187c51f06055209dc39708a503763418888818304f417785c70716003417d84e907ea1cc406080dd0276242206ec5370a4a006c34b852d0b3a0a4c77640c187d21494296859d056e006c096830105ee030413f813b092603741748eb31da6339c01685030a021f243fd86490c02058c7468e2d03aa3b241668ad911b50c0600d84cd09a223fa09dc12d00360adc46c8ad711d607cc5dd88a6825b006c09d8903079a14dc2928697025a0fd42d288c91dd904ee09e812d889e0804479890300360f3448285370a4a1a5c29989010bee3f2206ec01b0b160ba2060c01b0736242200ec06f083a04ea00dc01d003613fc04684170891006e15b801d003601bc06e844f018210441f48c750c02189c46b888d121a134c47d40c181ba00742278121056e006c060843f1222237c15080f70f961e4445740c1856e007400d888311220a8c06040dd882e0232060c01d0036223c444889111161334159401d811a105c00e806f02720284096847320690076046829b0182006c03782fb05f208040508f2707ce16ac1f4842f06fa0c040f9801d00de0be417d80a107ce080417b800d002a072c28f806b077d007629b801d0412390471b80dd04de075c724430192122404379890c83f703ec09c8256803701bc00d80298d56023200dc43115fe113c45e8029003603c6180808c805301bc47e888f11b2161c12d88ca803710c457f844f117a01bc006801d003600540148883111a1b840db87cf0f0207ec12d887c805310c457f844f09260484366806f09f210d417d84eb099203c429d862f005231d4814808b07d20a743f38502889f17ac481443189fe2bfc218844990b221b40a38836886301bc29b853b05f214946d58e3a882f17d417743f580de0bdc17d84e922ed0e9e719918d02fd0df603788d311aa237c2668f7511060f4479388c085df13a475342b984fe06d215bc0c10119095e08390d284ab0a6c04641b5836a023211bc2c7020635b20dbc1210a0d04f603784170277189c63a4133836e023613f808c81231f3c3c09044811b04cc4ac80911292023409d89511df61f147c1852b12ad04ee1fb813c826702444a4813d01f613f404684eb02761b3457f883d046e2544219813312ae255424981f3089e1f243fd82550dde171c7a48bf30892162c4a54255846e1a4c4a84237811a13fc04884eb0642023409d86cd09d603243f8867d0dd50246048895b1f5204f20fdc29f0a1104f60468957092620f44208917027607ec4a390e30b922abc4aa87c3074e04f20fdc13b122e07ec4a4808d12ae000c15b41fb811a255c001883d108200c4150895909461b341d3894f12aa115c3d784a68277256c048c13b0122254404681fb0932252c5e18b9c83f702444a8813b011a400c177413b8276245a09ec85312b104ee04883f712a1048e13f8d828123023424584cd0a0a1f0c7ca809112922d7c4ab409188760b241be809102460ad448b41238246278c0464123827602344b48efb011a13347ba89dd01f607ec2f389590246294a09dc08d027a11544ee80fb0572))) (q (q (ReplayFast.packedGroup 6 0x129621b8439094914de57b80ab165514ce57e80ab165d14b627d8213043a14b2028c05106d514b613f82b7076614162828bb08a4b13ec109827f067606940d58b79116e13362928bc7099a2c62292c5250a5309d45d34525899a141a28fc47708f209645f78bb5174e2d845f586db046a1acc53d4509856e24ca283c2751629141613a8b9e8a0314040f681f11525140651481f3148113ee13f887889e7139c1cf84f197de1b6c5e344e796321b6c59144cd8a8e0e7c1e244a98292130425e843708ea11dc23c84b108d60adc1de827f082e28d410e8213099a0dac02884a8899b11dc23c8575095309641d98bc08917066427844638a8601aa229c03b0219108e23c84750872108a224c10d13fa00d410040c1818206ba1a3c40f068d095612a8448889b00cc37b4447829e19cc0d842bb84ce1c7a039c14b00e50406075810083eb07d408384ff0576137c7f281fb020e13fc223806702c1111e0f684df1fca01c40fc8c5a83eb137c7f2807103f6245448e81f903e9110e3ce844305963022220c5390d2e08ba211c05f003d041e2118fcf0936125c0838753087f119c1dc443b8386072402f4107820e119c0fc81b887672d0432a897c85eb2d9c5b586db16b50bb625f84bd05ea23945e6425184a232d467e80a91c710b26033881c815f0a4463b80af05da3062148c29105910e9606a80d1003d0dd606880d50029081e03e814d002a0bbc1034301856e28ba17dc2f907710bd65fe8bfb09910bb6600865a85af38a4658839f1c450a5614a870c830f061c62c40af815e02a46074291815a0a42164cdbd016e195a0cbcb73032e06446ce42bd87663c8214dc6ad04b9065e0cb8b72852330046de80a51975044e13f81128517151c2eb408d857a0a2c321829080f7075c14040298afe06c200bc017011a270401484df09ca26dc4d7848b05ea1a0c4df402980520a6c4db4029811a270415b897b00f6249c01489c30272006c3fc80c9137e25a4131918f22910a6e03d892701f60a6c4b482c9022b09fc08a42c980f6249c01489c3058603ac792809701f6219c26980731bb50a6e15b897b011a270403d8927002e00a44e183dd134a3be43e7878105ae26fa142c27f1d41035e13f8bca811b0adc03d89270052270c12a8b3d01ae0234064856681af116401489c3137e005c03d8927167a26dc15b897b01ae266440787cf0f0213ac36680fb10ce0b5c4b482c5060203ac85f843700fd023612a8029138601ec4938b3d136e0adc4bd80d71332203c3e387b509d61b3443386ef137e19f424987f11ffa26bc046896881af095401489c300f6249c59e89b709d61b3407d84fb10ce114c51a82f90cfa03243f889af188a0bb406b80d3088e0e041c182e90d320e5c1d24017850a01ec49380fb1c7a26bc03d892701f60a1401489c30536270436682c9027226dc00b84531ae228d200bc9af0052270c03d8927050a0adc14d89c1059204e44db8efb0f8a3c6424584cd09d61b344cc837505f6159c06487f1220a110433e898b05fa1bbc162886708f600a44e1845905d2005c366807b124e03ec38683dd077e36ac215847309061b8c1b2437580f6249c27580fb09a50bee15b807b124e0a1416481390052270c4bd89b71df61f1c3da848b09d61b3407d84fb10ce0e5c16283dd077e26fc2948dad0c5216dc84486ef1a6a25a2164c07b0ac2249a14dc2b7050e25ea08dc27f1ad101ee15b897b053626dc08d89c105920a1c07b811b138226fc17d807b0cfa1a0c5ca89ae85f7099c49f42c9854225ea14dc2b7023613fc08c897b027e113208dc8670052270c14d811b136e0bec2ec411b8536180401489c30236368a14dc029138609fc43383f50c3900a614d892720ea00a44b4429b856e25ec36382a30536266416484cf23ae203c1e887c312d21e847ca80eb09e6118c79382bf134a3abc79242c983f626da15ac0d105310a6e07d829b136e041c09c89fc85370adc4bd82a3053626bc6ba89c11f4e26fa14dc2b712f613347b389be851f03ec135c27f13f9047e17c8dd4805300a415b897a805326fc08f843b023209ac2268029087e19fa135c9bf0592047c21d8dd3023204fc00181070cfe09ac4e08029a14a20c47b6802904222692135c6c306ea0a3c415411f853609ac4db82b7138226bc4bd8497137e3e84493867f05520dd45b68f0b105e20c44d2898b0f4e3db404990310952047a135c29b138213444df826b1ece25ea135c2b504d50a6e6ba89ae800309fc000408d85360232176c2ed01190036006808c89c71d0404640e181c2023220bc41701190fd61fa808c89c346ac04644d59b020232269c84301190e6e1cd808c895b404c04641b3836602321bec37d011912ae55a808c8827104c0464297852e0232185c30b0119129e706808c85ef0bdc04644a58a8a0232251d18b011906de0db808c891f178c046447b8bc202320d5c1ab0119056e0ad808c834b069404641a7834e02320d0c1a10119067e0cf808c88d3177c04641f983f20232233c5ef011906e60dc808c88bb17cc04644598be2023222bc5e9011905760ae808c835f06bc046445389ce023217cc5f501190a6e07d86cd09f62154219829b09d61ab485f82c301d601fc51a85f5156a0e0c17c84470d31113e06d8f3c88931e5c046411184fe044209bc4eb0ddd00360068136805f) (ReplayFast.packedGroup 6 0xed415880b10a3d0ca615b8441080e0ca20aec46902b917c656383a48bdf0a8c6ae8d7a8bdb03ec08a45eb898a04522f4c4b5098e044a294c2cd0a5218d42c345778aee18c22eacce91a46029463f427f84fe1752290c27f0a41146613f8518818309fc060415d84fe0572086c27f021911ae13f846a8bcb09fc5a842df84fe0b7a1c4c27f0711178e13f8808860709fc18145e184fe454a224c27f0891114e13f845281bb09fc06e45df84fe28d2251c27f0945177613f8e04895b09fc256432184fe0c82036c27f00d9062613f8188801b09fc00644e384fe138a2c1c27f0b05059e13f816684d309fc13445db84fe31ea2ebc27f1a81135613f84d48b9f09fc51945cb84fe40222e2c27f1add0c2e13f830a8b7f09fc42f45b784fe385a2dac27f187d16ae13f8da8852709fc14945a784fe33322d0c27f1d59167613f8eaa8b2f09fc374459184fe343a2c3c27f1d6d15d613f8db8826709fc099401d84fe00722b5c27f18cd159e13f8e3e8ac309fc665454b84fe30422a3c27f1b69151613f8c648a7b09fc65b453b84fe314a29cc27f1c2514de13f8e188a6709fc742452d84fe3ac2294c27f1d65149613f8e868a3f09fc634451b84fe3442283c27f1c81141613f8ea889e709fc72086fb199d13c61c1901e89cf47fc90041af84fe06ba270c0ff0fe513361fe8f0285cf2be41738d66898309fc30341ef83f607ba160c2c1053512c634b908715e90ece13f84b085a709fc1d982d2896313748a9438d8d860e320c2c185110906e613f81b888470cec372402988ee00a209bc27f026d006613f80188307060c2584197832e108a258cd870962310c61a44b183221e6a254c33f1c590fb61f685cb104d0ffe87483fe868b0ba41a241b5836a3bac77486391cc106d628d8e650c6a190c733415d82ba06d2086ce0501b60432252c1d9043511d6344868f036111ae10089fc84b3096454c43d789f20f5a014c475086e00a2220c5971501060e6c3818f030510e666d8cd90c6a337221aca1f1d1510a68088f9c884731845ba8c34879f0f3c320863b1ba10f3e6e286351b8d01ee0ec807a877f055459443b584fe333a1cbc397077d0d161a2870485370bbc14d43998ab2045c1749066872b07540ec870a867b0bbc12e430389c20be424842f58b6a1b5a176cbdf17ca18d45f142df8292053400e42cf845e1774104428b872646cc00f4259800627d211ac0e70431088e1c98b56843303ec1e641dd99e202a465241b7829e11020d9c1851a6106666e78d93030a30f20c1c183033230c20cac3cf153505ee13a8c4c82bb16fc33240e1837e108a011c43300a21d4c01181ab086612f425883bd04462652016c85d16362c841ca8b1c804706ac011821309f5008e13f80e1086601443a9802303762de413f84fb02ba06dc11381bb16f200b41cf819517ad008e13f817b09f606945bc8227004605762838b18804712fc0d28b7902ba12f4258843300a21d4c1de86ef004606cc0dbc529178d06ce23b847904b200b41cf8195085229aa011c1a5086601443a9815d16f2133403b84f305ea0b3c01184f1032a06cc4638bb08367008c25884c1034a2de4028833f067a06541768bcb17a6198c412417b89f612f4258843300a21d4c1de84bf04fe089c377815d04fe05ec113843300a21d4c0d28b79099a0c0c17f81b3032a141a0d9c47708f209640288bb117462d6c11a83b4832b3ce4393871d051609d436d8bac82f7089c03080c908ee11e412c843300a21d4c58d8bc7174e2fbc5b08bb50a3e1b6c11a8581133a299c1cc8b7682bb130425882188203060441d4083898212c4089405184fe020c02884331de2130410e8a3481070144041843304263bc42608a348107020c0d18b790a0a066c21980511de2020c0a48437082e11dc23c82de810710cc0288ef1010612f425883bb06ae2c340588b24810701440418101170a2df45c981a302f5040657580e1834a2f440bd8baa81072f0415b85c700a200fc2198ef1098212f423b8b9b034a03844fe83b3020204fa028c4a904fe13ec113852500a2020c0ae8b8b172e26741cf8b1282f709d45bc415d895209fc27d821d044e084c2928051010606dc2e3815d0292130421b84b1086a06cc0ca819302f60bb417a857503620b3c0ee81a10b890b3e4628b0883bb485c0ee8c22836710d404182b709f6089c13f84a9036613cc51341b3886a0cec254827f09f60874113852500a2020c0db85c705a20b3c5e38bc50a8e06cc27984e7060e01d40ea8b2e886b12a413f84fb043a089c2928051010606dc15b843505a22f1c58c839f147510d62e38a85145e06540c9843516362fac581836310b910d61ca839f163a2c7c1b18ae8836f0adc5d88b81176a2ef436d8b17073e28ec542405189f6084c113821d04fe12fc25886ef03462de428284fb04260874028847708f209640cdc2b70765014625f84fb04fe089c25886ef029210dc0db847508d615d4028408389f6084c10e847708f2129461182590106073c5bc408389f6084c292827f118613ec109827f043a129401d852d033611dc23c82591846130425e843903b6020c21a85328a5b00ec13a819b08ee11e412c8c23098212f421c81db010610d429b44a5894a14b45bc44a58a4a057415b84fb0426087401d827f03462f445c98bb917560b4425288b316cd)) (q (ReplayFast.packedGroup 6 0x2de05b84d2816b14ec2a280b50a95032662a8cb9014a3402041c1b90ab2116a017c44b005e00d45938f7e80fb067c1d2402f832600bc37a844b00fa08741df407d805e1bd42f4813700da112c06480d1043a035411081b9035e00542dc807d03a2076402a873b0106040414d826c8203040c27390b30d5e05f41cd84171fe903262d6802e81071c3412e8102805f0abc064825f0896035404180d101b2078c12986f50bd200bc036818904d613a423584f100ae0c2c0ea839309aa0ae40d7846704260b5408082e9027a0ea42e9410184be08fc0cd40c98896035406886f500da0e4c080844b04be035406882530dea17a401781d505720e5408d82d106522ca406484268327112c06a80d10dea01b414c410184be094c37a8c25193a07540ed81df1a8e34fc0808d548193112c06c80d508ce34dc23484310426089c09b802f019201b4178867b06de179415783011aae064c11242f188e21204178443184a61bd41dfc1d5035d094e2258253035e084c7774253889603642df86f5026e00bc064837500ae094c109879506030c04347863f0fb218f2129c6f500ae094c0cd82ae826f00bc22585e7098e03f42188453044e12ac09b812d072a10c422985e700da0efc1004431805e179c07e80ff00da112c25186b3094e0e941ca83bf809a3dfa1cac06d0dea0e4c21583be84af0ba41ca402f89be320c038825701fe01b422583a504ae131c2b481af037207ec37a81d103b2075439d802f0a4615642a887d109ce127c19ec26d0c4100be0368257000a15a40d784df0dea075439d81d903f6074407f844b0a2210c42388103005e083419e45698ad216bc24dc49b00e116be26f85108ad3112c2298257043a01b41008213055e1bd402b84df0a2209940cd42318ad205e48db422f845e08c22d3c40907fa28da144c4fd09ee04fa117c243045d082e10586bb1959082e0d28cb3035633842d385af0eae1d6435c85790eea09c413a8c9519a6330402481cb042a082c6718ce5198e15b48fa86db02d2098414446bb8b4e069465981c304e2334a35cc1a51966169c13886b88b5f16bc2d387d504e2325435cc1c919a5035e5bc8bdd04e2035a35bd0a100611ace17c81b888b706e422d81ae8d5706ac1dc402f894e00ba197c32f00611a9627580e68d47126c018469f9eba00c234dc1d9039a06ba140c14b000a003c02b828089973a540ba8df685a7362416980a9016a3412169c4cb1a3d00b6028802c856f0adc1694259856e0962280c2b70a01065615b8194846f0adc11b4321856e0c82116c2b70459040e15b810289cf0adc2734699856e1d22326c2b70c990cb615b832c8ba70adc2e94143856e050a34ac2b70de11a3e15b8a2a8d170adc4404689856e225a09fc2b7027d19fe15b884e8ce70adc425466f856e2982334c2b7117d198e15b8a808cbb0adc546465b856e2a4232cc2b712e9195e15b89ea8cab0adc5444651856e25da324c2b71529191e15b8a8e8c8b0adc5514641856e273231fc2b7145118f615b8a2c8c770adc5184639856e25ca31bc2b712f918ae15b89788c530adc4ae4627856e260230ec2b711b9186e15b8aa68c2f0adc4f94615856e27ba309c2b713bd184615b89f48c1b0adc4fb460b856e246a163c2b7058d157615b8aa48a670adc52f4443856e2a5a102c68d036107d60fd82b7020e13fc0fa832c818f08141108447018d06ce6a181910365104e68280a91cb1014621980510ea5078e15b81e2821b139408642a5843e0a921b4c369006106de2938149036d0fce0e881ae86ef444c0184309853e098c2994109881e186a048c2b9035e012e2ae85f6806300c402583f301222632018c03102120c2481c898e86132474025c04b0213042400b404b806203c4184898907e6263c025898c8613041c27f877082130c2408481fb131104261f98109053e1dac4c64309923a0fcc0f9810901c6263413184a08213257c084803180622642084c3f3131a04241c7893482130c2448e813902110c263fc891c85bb1744166411f8b8e04ca084c2d901160fcc319844313121adc4c28309085a07cc16e811f07e607cc31986b7085a110c16c82c30d9a29140848e4485bb0b742b3825f038a2bba08fc3f3050e263a084c3f303e618cc35b842d08860b643569089072a073470382710acd00c608f841316720ddc0fd841307e6263c08483f30062183408d437787e60ddc305860d87e60a1c559460b8826046a2bec2870a591416143800089a702c42b0444393120fec793898488270fcc08f81390825058615f8504823f047c1f9816108270ddc4c6416183ea005a08fc3f3123a104c27f816103e608f47d28985023e263a209c45513110fce15b8970879b0be453a437796be20c47d6898917ce3d9c77d84cf131e261c2098982852f13ac14b410993fe02461bb8091021227e44fd83f317cd042615b84e506ee0364190409186ee262404881091f4e2642084c09105462642048c377012204244af40e781ce03ec1e64109821208d607d857d096a08d21e6c4d3079902464c4809117cd0dde1bb919d130e2474341801b027203242218be113223c643fc880b1ffa257a1bbc377123908d6269823487b703ec27e90bf07b60b62304c2b712fd181e01b81b884db0adc136460388ce06e22fac19f035d17ce07d8280812f025c0cf8f168883) (ReplayFast.packedGroup 6 0x7ec44f813186da0ca408784e681ab00fc0dc40d386e201ee170801680af0044069829280a3121c26486ff01a9013e20c8016807f013c7788563007e009c1d180510fda01ec09885931bae0e4c06c801b205a1a3410a87fd03c605240c985c500ae06941058dab04a3045c38281c903860472105c097058e07240e180ed023a0a9202bc0170436016402b87830416139c22082590a121d8413a81f303aa3822105c6ad1b56066c806419382920a4a098c07b0ac600fc3f6804f1de2009c1d1850c80f7013c77883f7009e3bc409f8122809f00fc2b1804f0b3201ec0988323053501ee027829b009e041c1b68563007e0c8c03d8693042a013c0838017113e019409d819300ce250c28481f3050e0ac20c9c107002e318c2b58c5905a207c4284413b820e005c2c7813a80cb227c0838017071606ac0d280e900ca04ee2c5894080cb227c105817b0ad60b3409d80651fb905ee4a182870a1103a62c7806718ba05ec2b5407b8ac600fc1918b95009f013c03d81ab034a00fc2b187ed0642158c01f87ed03c601440a480d9064603a425b8461072a044c0ed813f06660264094843a81d3158c01f80d90646084c10e87ed02920d2404b81c9038613840ed805f01da03a40cd813f0e4501ee027802f027e03ec2ef807d0256086a027c563113e0d5c1ae81e300a20d6c01f806b0a86013424e807b009e108203dc1490356119c247801705d215dc170404f913e0d5c01f806b009a013c0f1800f06ba0c3490f8563043a089c10987ed04a212dc1dd8461070206240c9813f056e066c03d8a771cd509460d581a30b06094401782b503360afc09f4199843e0c3a03dc07b0f6e0232098c21f043a3eea085c0d92115035633a85c08103028404040c38bd6000203ec0d501320534074807c8133020406a80e9029e02641d24081818607e40404097856a173a040c09703f610ac0aa808101aa03a480e85bf0bce049c6bc40c3810206bc06a802f024e084c15a84f281030354074837503f6025c04080d501d203ac061847901f613f4098810b099209f431081f90c5904060cc81008c5b05542158cdf1a3e029480e8c768c4313cc310826f0c59025e06a80e9029e025c1d2462d9d1e3352310cd091c6e029c66145eb865209bc6848cc3014a317a2f4cc770bcf04f405885e584e209322f1c3fd082229b22f0c3fd0822268a2e1c081238a0ae22dfc155085631da2ddcca9187a02cc6e442b58b7e1d7206ac0d51e4a0ad40a7c14f029a173c2dd85bf84e209bc70745bb829e05343ae85ce8b5f3a6c74c86351d3916b681f8e908b4b33546df8ecd1bc63b22201ccbd0166316a1bcc76104de09620ccd09d0332100c1bc459b9a0e029465f45998d46125c19145979a3a346431a8d1a8b2309040c141f583ea005a2b4c1bf164e00dc09944c38966130c84f40c983ae0072058c0c90161152e20681988a8b06d433280168237046c017453d8ade21ea08dc42d1af2103c2048411174a0ff408d8ab7065e062489981dc8237046c6bc84e9051e32940c481dd0bba0edc05981bf185e3524026834d04e2028c8bc8d6c8a770cbc89a4519863a1a8a288c1f9005d13c63368016895f150c82e408d811a199c00b4301895e0c0225ec89f065e2c9c03583e1097a150a26ac4c50312417c09f44d3896617aa255d16f002d129e26f83930d3d128e1b280710061127e1b5869e893b0dfc16743ed87da028489644998c5e0aba245c13f022111c62ef844b08d703ec09f445388ce005a09bc1eb026d03c6078801688630b1c38182ae885b07e400b442788320cbc1b2442589d61a742e182db0cfa1de47ca85bb0d823eba210c4610bbd107e19783e487db028482f43838d463e8204bc383012d0b3e19783e084bb133c1f641df83be19020d9c25d0c55018603081b280f7053403d422f845e0b3a1ccc47b07310e5627484f081bb03741ca433b867610b220dc33b09390c7619d831c86470cec191431f86760c7a1b6c33b0b4900c61b6803086cb0d94018436786ce00c218ac3150061106620d803086ab0d54018435786ae00c2186c30d00610c46188803086b30d64018435186a200c21a6c34d00610d2e1a5803086930d2401844178b3200c2189c31300610c5e18b8030879f166c018435f86be00c21a7c34f00610d761ae803086c70d8c018435386a600c21b0c36100610d6e1ad8030874712640184333866600c2198c3310061081e3548206872b13ac17c85191e16177c372859685d70cd431642af87ea1782044c0890ead06661578c76821f06641758191021d0e4e212803086df19f42cb436b883e00c2194ccd515f63452064c0c9182602a460e40c9815a02cc64840b19a2633440528c6a8157032419480ab01623242194cc13014e3072185c0ed05250c0625d811480e301c401c90a10bc5090e1e781791bf218d46fd424184860902178c1d104350b561d88d36855f3b7c19f8ed0855710241fe899285373c2c0184299883200c2132c1a1035d097614389ba84b3317c71b80b11985094e0fc879e847f096432241978d120a1c4544187832e122c5b981871871089614f82ab0c81077e14389d883b70e94149419380a242cc13283a2827b151409e859082fb103c2a2813d081e164209ec0ad014a1582080c36b006103462108030816f2ecc01840b5816a02dc2b380b30a79)))) (q (q (q (ReplayFast.packedGroup 6 0xfc0dc8467000a005c186840f020704fc6bc40ff800a00fc0d781d5015d017e01f80050192017c0e781ae819300e40d781d1015d017e02f803f035e0744002921f0161017e02f829d007e03ec03e82810b8a03240b883f320bd032614e857b02da1c34498829f055a18ea02fc05f02da0a4a02fc29d02960014006803f04ca139c1748294801b156c2aa808c800f072c0644005801a00741aa834906ae0d4c01f8007000a043c27b818302bd0016002803f0372007400683531f4200141c9801706aa00fc02f8133037a03fc27382a481ff03d407089310336089421a40ef83be03dc2738509099a0a1c51f40e181ea09b202fc005007e0704099400780be00341a9801d000a00fc7d081b9000a003400e8393002e0d5400384bf08ee36440e181c709ce0bb202fc005001a00741c9801706aa0d5c01f81f10322017c0e181bb038e0bb45bc82710a51017e006803f06ae0d540874007800a00341ab803f09f604cc01e814d033e0382002c55b001a00741b584f706920d4c26f810d03f6017c84582d5022a00140058009000e045c19c80ef090e1a9c2188283238608b2003c05f05aa001c00e81fb001a0a6400280a306d6422c086835506920d5c1a9803f01fe137c08a81fb09ee040c19485d3048e093c1144103853a040c27380970482057a07fc1a70435017e00e800d06d6156c1c9835300be068480185f680bf00fc006835306ae0d241aa801d06d60e4c086831509be07ec2ad84f7035e42c41e980d90bee092c26380ff0a6a076c12880ff03b6017c14e810309ce025c039859080bf06bc02f81c3038a0ca202fc1af00be33547668c6f1bea36fc5558e2080bf07242e9830b00bd04762d68524821b156c098410b8a3602941da40ed850e0b72060c12308d60f4a04eccf5187a029465440618b660e12012cca5185e0294678401d80c200341a4835706a600fc00e81a1004a027427180c107aa03b42ad82d5211604c401780090602171408580fb024e132424384eb045e19c434b410b83aa053412b80fd89ce1d82076c09d01a9030604e800d06ae086a04ec025003a00341a481f9037e070404e83170622042c12c409d803a07040df81bd037607e40cf814d001a0d241ab85f3013a10ac05584c70402017c08e813f01da1c3411b40ab827e09aa04ec3e7027e0622012c00d061a0274215803f06a60d5c030801d033e0c54012814d09ca03f4170409d801a0c3418a8313003a01841aa834906ae00fc0fc86330342067c012814d09ca015c00f80c10352086c04e81d509ce169204fc68d205900960a681c103ae07642f980250ca606e2012c42b0c5e139c055401d807e027c01281af039600fc145801d001a0d5c194401da34a117c329801c813f00fc15b809f007e09f40fc82eb03de0a2c8c3813f0895027e01f828b04fa07e421582eb013e07bc006801700c200941a98197027e04320cbc89b0d12228480184cf032e08ea175c00d069200fc145827d03f210ac1f384c509660d4c163810b05c340b42de811485a3005c166c13f20be09b40cd85ae858f00fc15bc55b02650a967648ecd0c6a3b2a085c4c50966461c08a4025800200fc0d7810b04e200fc006835506ae07340e38d9b189e38b467d8dd9004a0114118410b807e0a2c030800d06a609f4085852700160c948018196821700fc145810b02650a4e11289308217042c2ad81f908560a74030800d06920d4c01f82a50bee0a4c2758f3d022a0b5407d84e723ba1c2a152c55b03f20a741c281ef022e139a149c5f707ea1b9c2f684e684fb00fc0d7424b8ab61f02030c03f001a0d541ab8061021d07be0df80a1051610aa030c061001a0d240f781f9038a071c0dd824b052603ec21583e70966045212cc3e70855092e0f7800d069206ec0e381c503f20184149842b07ce12cc262848a83df00341aa8357007e07bc01f800d06a60d5c1a4835509da092a060c2f10181092e0c38183849609b2030c25900c2060c006834904fa07140e381bb052610ac0c483e6852700fc145c3b1026509f60c1802e84b3060c28841ef91ce06465c78b3f03222bca030c183001a0d5401f835700c1060e006835506ae00fc0f78183027e01f415f826c83df041401e803f03de06e41e982d483df070c0f740619a8601845ff41318866461c27d4113827e409207ec4c501fa0a2a006c113001a04c484e803f0372156c0138039007a086c22580a1027d044e0fc811283df01f409f4131822600fc0fc84e28227003401f833b0a920ec41d784e3026605340dd81bd037e07046b190ed09063c9408984c7040200e4240870d09063c940984113827e044a0c9cb25161a0294599400d807e064c2ad83b1063a009c00584df007a045426281ef0d36194c30f804705d600320f7c4df0326156c1d88027007a0454262831d0072002c003800503f609640f7836d002e009c01c81fb007e3c3c18e90b1004e00e4005845b03d60724217821509ce31ba12cc497043606b433081a7002e011c17583e710f6003424087b915ce16a478784e70652070c1058585042a313c60f8f4d189508567868943122a3e94284420b99ce34840528c7c832700fc06a81930abe108c00d8133029a07e40dd81bd037e070444f842f0261064e01f8133029a03540c981bd038210bc07a85230679064e06a81f9007e04cc0dd81bd037e) (ReplayFast.packedGroup 6 0x9340398071907201e403b8c9280b7005c207840907fa104420f8a3d156e19541c48255050e2b3202bc03d003e00340fc8017000a00fc173805700b60ff4122405b801a00140fc801718ee165c052843880af00240028056807b0024002803d00af0f941f1841f0c4611bc19b8387063e009c293855f089d00f6002850f007a007c00681f9002e001401f805703d2069c02d8071065631dc03981770bfd01ce67b80a5195501c61218edd05c63b6a02dc01f00ae07a400681a7033e00f400481f9002e0014284805b1c62200c058405b829a0a7c273893105821ab48e482ef1abe08342e2405780ae142402b800d037a00f400f81f9002e001401f805b1b8e33cc6c68d990ada012428b87570af205a4119805d1b86163430b80930cb901761b6835d18ee060402e4057801a06f401e801f000a00fc02b805b1b8e33cc6c68d990ada012428b87570af205a4119826100bb09b46d7405b807a13dc00f8009001a07e4002805b0aaa0db41a5859906ba31dc0bb818d00b9016e01f8005001a007c01e81bd09ee07e400b8d6700b6163c0c781790d460d3402ecb631bca091c136405b803e001401e8edd1bee34642658e270ada012428b87570af205a4119826c80af00340de829d007a007c0fc801703d6001401f8939122a1b7c049872b017633dc6798d1d19f22aac05e403d801a07e400b8005081e107c287801707fa19641fe893912420e3c4d3401f807a00340e2800503f2005c00f840f083e06ec0e1800900ae016c0b5814b040201cc27083d30649016e00681bb058d015e90f8017081e001402e805700b61a8c2aa803080b7001402b8017081e16642cf803080af005c20883fd0caa178c14f80b0807b00340dd81c302da09b40cd811c8043197c000401f801a06ec0e181c50012001490f85e8801300340fc8017000a00e400481c5038606ec058801f081e0c4420f82aa803f31dc2f2813c801300f418084fb0042007c2aa8039001200340fc836d0dc6167c1ac917d089604fc225812701d604a410480c28043007c00681f9000a015c26e836d0041015e00f8039001a07e400b81eb000a00fc02b805b0622103c5c8405b807e001400681eb03f2007c02b803d002e134c02d840f06960f7c155405b89be00e463b80670041015e01e80390012005c02d84df03f6015c010c3590a19007e01e8039001200340fc801703d6001401f801f09a6008418885df079a103c07d8c7700b60852010c03d001a00fc00281f9002e007c18084d30b8a112c010885501f6245449b8ff71281008601e800d007e00140fc8017003e00e400481eb0042137c03885ab0a321432038c1fb09be005c02d80570d3d016e2e291c904da183a02bc40f042a31da010c00d000a07e400b803900ae103c0108c7680af003401f800503f2005c00f803900b60cbc2d385bf004300e40108005007e015a02dc03d001a00fc00281f9002e007c269803900420f7c2d385bf00af16ec6fe81851dbd007e01e80391ace103c18882ab065e134c1ef400d800a00fc00f8057001a00e406487d0801b015c00f803f04ca016c006816d00e209b40c3407180ae007c02d803f04ca00340b7806a801b14bc002800d007e2ebc3e883411a4a00a4038857f095e0cc2038c6af04d9016e02b801f007e016c1a0826d007e015c00f805b0fa20014006826500e210dc0d7807b03ce0134103407b807e015c00f83410fa22ebc002800d01a60c9401383a3069a091a038c06d0361016e002805700f6001402b808d08ce00341928027074600fc132814b013e06c202bc01f000a003401f826500ae028c38c832500e202bc0a581b1016a036c02d8ca281b710cc0f1874a816b0ea433b867104da08aa057c03f02e501c603880a3807e028c301836c814700fc002800d0146180c2cf40a386ba00fc3c5801e80af007c002803f0072015a040c10709b60db424f4071803e00fc38c878a80bf105c00b4057819205ca02ac07108b5007e002801f00a719ac03d401f8102017c02981e1033e079c5328005001a00fc13280af01fe0d2c051843309ca00bc186831500ae007c11180550b8602d423e8571075204340ff81051e7902d602a84331e46016425d8112814700141ae80b506960034057803f0372045c84590770146015406d84b90e1a0014273875e822f001405a800d015e0c0427d84d307be028c02c80db85d20ea406d91d881ff00fc0dc808100be014c0f0819f03ce00140068117063a03fc233857310f5045e002800d00be014c0f381e1033e0204057803f14ca099427280d906023cf408a84c5021a028c1ef857304090436219805500b245f417483a90d6102be237835901fe1114057844a81ff0c741919077223502be24b813e8103017c02981e714ca0014006803f04ca13f404080fb0bbe112c09380ff015e0d641fb831c815f177c002800d011a045427580ae81ff177c002800d007e16dc192831d007206e408a84fb09d617dc3358005016a00fc0dc917d06960e6c24380db8cee0de2029c005007e0994086811700a603fc006871900e20234057c66b0bed014e272843301f600fc2fa84fd000a0a3c0d786b300da177c094812b037202bc06d8445075a014c028410d821a045e07f8005001a00e46d380d30649043607f8039007e0014006810d00e2009c22d802f094e04fa086c005103e)) (q (ReplayFast.packedGroup 6 0x9fa028c01f04da1ab45b780f2809b03ec14781230bbd007e0288093003e005c040807508220ff420781c5009a062c00c853b1479013600c804d06ba01ac01a827e803f005c03a840f07fa1044040801f00321274083c6550a0a2b3203ac051012600642968e971b92041c68f807502ea37f40dd81c30cbd01d600c838b19be00ac03a8e32820f00640498dc9071607146fe817519be38cc3a3872502fe06fc715406d820a127a028c017024a01b400c84e90a1a11bc24f840f1ab201ec2a881070ade41dc0288c0c80db049400b801900da04c409d8c0d009a11240968268827707cc0f884110d1d04c600c8e59081e100c1ae811b04fe04b6091813e824b00646c4841300321da200bc42d0032005a049c0190125048e095807c823f0344004401f85f2006400f82fb012604cc08ec1c10011007e17c801900f5005e00f8016822f18cc29e40798c6601e202ac63300a9044e31991a4821b18cc2a440478c66011a085c6330855041e319887a820b18cc1b640ff879e005a07ec427002d020e319808281eb094c00b40ef85a6005a048c633012103960ae8016809718cc02540e18c66140206ec37d002d036e096801681ab107400b40d38c661b52068c6330e290326319889881870e6c00b40bd8c663fd205dc63308a102d630c80168167205400b40b18c66455a056c6330a6102ae3198b0a815318cc82a40a388d2005a04fc661002d027632980168133189400b40778c6618c2032c457002d008e14385068033008c1b5889f00310146026906320b900660118107002e07ec20a836b000a0fa400c80510d3601dc03289150a1224e411e894501ea03841b6819b1661019634d81fb0716019461e8c15074e313c0ea81bf01f901de045801700ce163c0f880e50e5a200462d864f037e047a032c0f501c2066c63140518032008c028810706d60db400b8005013a086c04c81a7037a0704248870880a302a400c8023020e005c0fd841506d600141c5809d00a201940338c1518e6307c015844d00eb01d47f14065835a086c1c584e701de019419483a7037a313a032c06702f50146085851e8033019400284c1035611740118a1d09f6006402880dd0a160524083801706d613dc274836d0276056c0ed837b00ee1a5c0bd867100b2059a03bc01706f6142449d81f303c90196011810706d6037403b836d06d6084c032407780460dac083836d00ee0ae40118107002e12940da40778426068c01180dd020e005c1b5836d01d205ec2204051800a0142011c00500ee008c028c5cb035600ba011c47100ee04fc03e814300a22c9459980230145014604f805100ee11c409f8289020a01f4094814301560d841a88005015a0b1424380b105720af433a82f48163027c068805100ee11c409f8289020a01f4094814301560d8c0d581cb05a102ae00280d1002e0e2c10d819303561754058820b039602aa058c34f06be155c03c8486815718d429f8e2f1dae0f14675407780a202ac238809f016204fc03e8143013a00141c583631b8232a46cd8dcf00ee150418340b1815634f2028c005016211c404f84e9027e0a24082807d0252050c0de81d700a2086c1b18544815b089c256405185f20142055c0ad02a211c404f80b3015604ca059c28f08e201f40a1812901f613f4054809f09d202cc028c3ab034e0142059c47100fa05440de81b881530014181405184360d841a880a900a102c62e581a7005d02be75f85a104e23892056c13f000a35cc04f838b015902ae0a88255071613f407d807d058a02ac056c54f1f7902ae0028bf10b42389415e827505ea19e473c404182b60102054cb251666028e0538b9a813f227c0518025013e13a405185dd08960cec1ec80a9029e17c2054c1c9005d028e09f80fb0bbe01f409584e9000a027c19d837f077a0be42e38017000206b410d81ab034e027404c8581173206ca04cc38b041602642c4858f02b2335c19f8c14813f001423385cb027e001423384c103f2172c03e812b113e086a04cce250952313a049c03f0d550236351836680f703541dc40798ae2167a00fc43f08ce0352006c4e9091e07f2004c05d001a007c0df805700120a6c01f8079056e0c8a03cc005103d0176006801f037e002401f805d056e009a02ec057000a016e35184df0a19015e002811b001a007c0e4803d037e07e409f8099014204942ef8154807b003400f81bf03920014010401f800a00f400f8103003e00f400681f9002e001420783fd0822107c32a8a09147a0e3c565401f807a00340fc8017000a007c207841f0bc1007e004805700d600fc002800d0012007c00780130be606f402d8dc91bfa347c28a8e2a80b700fc002801f0012004c008821904da07da02bc03d003e00340fc800500ae016c02e81e900f235e427e8555000a04a42cf8bf71e3d01e6002810280bb001402d803d001200340a6819f037a17cc081405b80b6015c2aa803d001200340fc8017000a00fc207840907fa104420f8ab70fda0eec230813309a602ac0de807c80b700f400f800d03f2005c002803f00b6103c1fe8411083e28f402e8c1f016632140bb8c8680bb02a40568c1480b7007c00681a703d2015c0fc8005007e31dc2fd824d00e601c4033817703020d641a58b4b169236bc123805c80af00f400f800d03f2001401f8057034e016c63b8d670bf6) (ReplayFast.packedGroup 6 0x192c0074031881e003a014c58b001d008e0068638803b00344ce4019801a247a00bc64f001d0056006800f1e4e042a009c00f001a0054009801702c60f7409f4015801e0034208840f08120fa400a801702c6198c2428abf065e07cc55e801d14d2008c006866305420062011c00f001a104420480170cc6121400a8abf03e62af41438b4c803b098c47b401987da280a00bc00f081e0fa402d4015801e103c00b832f002a003400783e9081e1a8c251801709ee006404680c9023d0066007840f07d2006401b803509a60ddc34d82ce8033003c20783e9097a2c9c03c82cf0aa615442614017801a0aac0074015801e00342048411132d004e1f4811a8023003483d400f801a013c0078489002a266c20391cd0f863e542678013002100560068011001e122402780150c72133c20391cd0f863e54009401580220034027805d1ece1bcc090840d0d6d0046006805d009e004400a86090102267200ac00d001e11cc00c80fb00ba004434e804f0912005431c8407087a0a7409a808b239a1f143e187a1102e1b0c26880a10cb201d439983a3078e194413983c8802b013c26880111ece0172008c9c50c6e0a1c006804f138a017400784891336101c296838d000a171c290400f802e003c2c0801500ba07d436980110f8e1ed400e87c31f2a10b45af89c50046250200ec6090ca218dc341876c802b003400b80110f863e540fa86d3009e0484009c4eb01b6017400c842d002a0b7c00e400f8026003c88f902d0d1a10b416f80dc803b039c34c4015809e13ac02e8019085a0b7c1468b5f01ce25aa008c00d03ea1b4c1a1804e801f003402e81f50da6013c0908013003203ec21680f509e2151403186010a061f0c7ca8015001e00740808483026a076415c400f885a151430082df0c0e017400c80fb00d6003c0088397002b0a748234013801a013c02e80db0026005c2e3812103ea1b4c1f485030f8a3e0c00a80291ece2712014c00d00ba171c06d804f024207d436985030f8a3e0c00a86c3050e1dca00ac6090ca218dc3618a4a8027004c240804f002a00a444f83648053003402781f50026120400a80c11161005600681f5005200c42ad80c10639004e0278013002a00a401f80528053152c1b440158026006404f80150436048c0174015801a006400b80db036e00a4027812107d207d436985030f863e5404f801300ba03ec27e80e5043613ec22585c500ca010402c81270256121c1eb8761213a0cc406180150332080c1518698802b06bc2d180c7002900a60fa801c802f07d40604013801a005c00984e501b2447c3028af48027005c06d8013006e00d42d1803509f6006427e8029090e227c1a84029803203ac1364013802e027400c84fd01460194035801300d6487c0148542802f00340fa8077018234dc00b4077806e014e21681af00a607640774063801a101c1fd899280bb07d4060800d009e017431c84cf080e18dc24985030f8e1ed431380f10c12194403186290b9a1422031c00d00ba18e402784cf080e124c28187c51e32189c07886090d06026c1828a191f0619cc33f84ef00320b64362808b20821b7405f80f9073e032c05c872f0e1e018c284405d80ba01dc078801910de08d4006804f133a203c3e78781138a25b414f8791128501de006804f133e203c3e789c70f0201dc4b7829f0f22251203bc05d13920064275887501cd017603b8945009e024c40787cf0f021f147c1800d009e134400c82c5013201f402e82871f3a19f42558b5d016614ac8228964816725ac4d8829f0bb5024e006893680ef10b4011c1ed0045013e049804f016607d44dc8019137601dc05a89bc80ef003416183db00fa1712027c00d003202cc075807703ea26e44cb862b10c226b404989bb0d062ea429589bd1036208c35682c305b21e843d8808b0d221c4c17e804f13460fc435f91a3064e1804343409383ea13ac04980b383ea02cc4dd80f1137a18ac06a8966816700340fa899709ae26e44b386a11fa201dc3158bc9135a40b433e842915a101de079801900ee07d443080e680ef07d403b83a3135a26e425a84eb137603f400681f5132e18ac5d480b3137903f60fa84eb137618ac4b38fd113a903ce0fa89b900ee0e8c4d6862b12ce1a847e88bc9137603c44de80d58bde24f203bc01900ee0b140fa862b00ee03c44dd841b09ca0a1c4dc80d512ce09b418440d583ea024e43080e7003101de0fa841b00ee12244dc89bd012626ec05ac1f50c5600641438239054605847e84093801a07d44de89b90c5611fc151825f228a109203bc1f501b2106a02fc00d133d013e27c80fd009e0cbc07f805f016a035403b4081899e3d9a00cc1f5027e006203dc00d03f613fc19640779f3e06c203ac3ff07d501b6026861480a3195c001865c809b0034331814708850066216802e802f227c035833306c9003602684db002e003400c849f081e227c63b806702122502026c04d003213a409f805103120edc01f806d0d363dfc0ee81c1004101b6004803f0396075c0d740518012013400c813f09d206241db404d809a03ec82f8019033609b43b1401f839a0022006c00d003201d4099807b023a0ee2006c45309d201b403a8051003200342a8801f001215bc03b81170d36127200fc4e9003e00641db8189027e013426a826c80eb007c00c803f043a))) (q (q (ReplayFast.packedGroup 6 0xa008c011001d011e007804f02050086407800e802b003c70f8e528007011c08c805900a20054001806d07660402001c0530c6e000c0234015801e18dc02380211fee112a001c003001e13fc00a402180a211ec22c85c700a618dc023811900420164082805500da04042ec86cd044e085c031889f00ea01bc1a281ae80eb069c1cc80e90d11018e31785f880ab003c2678003026e032a029c0590c4e008412d80510c6e014c249804701f2014427580210cd21262029c4eb008e046401080b700d901460078637008e051c0078051008e13fc008807b0cdd01460078637008e1e94007802100b2004412d861a808f008402c80470c2e0f742ae4047801e011c02880110c2201fc007804700a201b402984cf18661f1c3da84930c260354320405180420f7402c8626808f07ec3054021808e01d40104047804204e426f8513008e0e0a026c00f06e6013c07b87a908ca436a010c62b004218dc314800f099e02e42844021801e004402c804d0042196c323865500a601540284021801e018c02d804d0022020411f82c305b2422408581d9004102060268063001e016c02a813e80c7003c026801100b2065430e86a50c3501360078081009a014c0314081801e0044866861100ff1a2c02c82970c1901ee6cb800e80f30374108405980b201e409c807480f3003c009862b099e00e47ba83d10cb2182c793862880b3003c02780590ca201ec31580f51d46182c3e180fb1f2a432c34c407589fe03fa02cc0d909ca044407d860b01ea18ac2fe8005143900e600784cf06e6031a011c5c706dd005602c810d1af1003e011800f0a0a008a008c01100ea00541438524802b004c01c89b900ea00e47e8857d002a042203ac62b007303cc01c805309ae01d44078f750f86157455790e30a661ab43a1808080eb1b1401c80530022135c03c8c330f8a3e0c36e8ff700f21b646bf80bb1ac900e603f84d700a601d461987c51f0601e436280bf0dba1a0c07d8c330f921fec1e9863f01c200e203fc4d700a601d461987c51f06004403c86d90d8a02fc36e867d0d2a139406c80c880eb01d4079861680eb014c07d880f0f861f147ca8f830d8a02cc05f83d30c9201d432e810b01e20fe42ae8273058a3b1a03acf2707ba14cc7e6855c8073026c00b40118db200e4008807500fe1a0c31b408184b6197203fc6d9002200e431b865109ae097c81684e501b20e8c02c807f07ee01b203fcc33013a1f1a03ac6c509ae01e436e88231f5a18ac0298fc31d4630cc244902d0c9100e6049825f050e39f405f401b8ab602d400440118022154c08280a901a20e8c0048b44802300e41368221041e087c008844b0026006c04185c5215a01d4273807f037e06f4194407f826616d42ac80ad0a1600142584075821e01d42eb4039841e087c110826d0072112a03bc0930132142201cc13f01f6020c15f905f037e025a008c20f04da087c03f80390492025c240889f0022137c286835700ed004644f80c100220d940858083038206fc26a83e680ff09b4826849b0156106c1b0811b027e004c76f8ee3010239642b490608073078c01c822109f500e610f8463041e00e403bc083168a02ac09981c1037a048c098826f1d063a040468e7e80eb06ec0e182b480cb156403b402b800a069c03280750056074c6ef402b8056054a03ac00500ca069c65e40658132029c66b81570e7e1d3c46681d3195d017e00c805f167a26e400c805f167a0a7c119801304c60f74162810b04da3a2202fc09300be098c73981fb1379017e0fd89b88033003c00c829f099e004c09084eb07a2271c02ec2c5003b03ec03e811480330a7c007880f0f9e1e043e18aaf024235ec7da89d6801f003c00c829f0242019200cc07500fe006402e8b3d00390176007809300be0a9c02e8d5d05b501fe007805d01c6024c250405d84c60192007c01d001e017403a807f1faa006203fc07f215e017a03fc09305520c643bc82db01b60192007c00f00b9018e0858d78801f007427f8013001e1b3402a813f1af21ebc08540558d9a13ac07580fb21120b64161807f03b2044c06b400f80be13ac00987b30032018c073400d801e003402a40ed81da003a098c2a5001d04b6166800e82270034089800e81d303a40074027801a009a086c00d021a003a023c00f001a011a085c00f001a042a093c00d06390416082800e8107003c006808281230034048800e824b05f400741238a52003a090c76b001d012e007800d00950386070800e823f0d1c0074117801a1d42084c00d1d3d0406006864c81ff0034196407f801a01fa07ec2bb001d03e62e4800e81eb115400740d381a6003a068c0d1001d03ce5aa800e81e30f0c00740ef8742003a072c00d211502f600680bd001d037618d800e8177003c00680ba81b700343f740d59a9a003a065cd61001d02c6007800d016102b600680ad001d02ae00680ab001d03260068594815302a400740c78796003a061ca71001d02fe26c800e81732e0c00740b5801e00348ef40b396fe003a051cf07001d027e8b6800e813b102c007409b8b1a003a04cc1f1001d024e0f9800e811b18d400740818c86003a03cc5d1001d01de0068f53001d01d6006899680cb00344cd4063801a215a02ec00d12c1016e1f7800e80b310040074053880a003a027c409001d0106208800e806f) (ReplayFast.packedGroup 6 0x8c00b400383f6000400584eb001a0f74008804b003a0a740018c4712d50036000800b01f613ac08a807d058a0034000800b0096027c3e18f95002600644b7401380723f344b140118002002c006c00312cd002e7ea8f2701d6042c15f80130a5a01dc72c8f25037e197a002c005023204fc000800b000a00843e7878100ee0114012800d0d9a00640208d7902161ebc02d896a801b002c03b80210f9e1e04022802501ea271c02389448017001408c8108800b000427f8065000a0ecc435845908f60fd417480010c021b340268680800b000408c84ff022e001403290b11362123402a83190f1e047c4a0400589fe00240328119022e01e44d34001800213fc00581fb0003009c000810d000e00bc02580010fae1f0c3d0806100ce00c40868d79027e00cc01a84e500b90006002800109fe002e0058065005900160fd8001800a005400680010216004409981c100ad001600a8001000a156c05a803c802b00040858005001a00446e4852d17f22fd40f58ed1002a171c0d38cdf1c560164027805304f609e43bb844d0fea1cfc8b28036802b00040858068802302c401f8068801b0004002807702163962002c0410076041a000c01f000e0a6400680fb00020cbc002801b0142072c1f3812d0311001600680a1065e003407d813501d601f426983e7000e001400d806f002a0704024827104da3842001c01100be000a00cc0110032000a007c25d001d01be290800e80db3c24001406b81fa000a034c46d001d019e077800e80cb051c007406396be000a030c0a3001d016e797800280b30214007405585fe003a029c391001d01461b9800e809f0e74007404b899e003a024c2cb0005011e1338002808b0a840014043853e000a01dc05b001d00d600889c8806700444d9402f802226a2016c011138900ae1518002804b0b6c001401f801a0284197806100ca006c0d580ad1e4e0cf200dc003001e00340508007000a04640008093065e0f0465e812f1cc23414042808700c20244032804b1cd236942a6802b0e7e0f9c39484d3012a01f402481cf1bbd00560078ecb19aa0e7c75f400d8006001c14c8093002a003c0088003001a001c14c8001035604fc652844b1afa34f4043801b004a24ac0e482a11ad9006e01a806b243e010c1188d44801b001c14c800d027e35fa006c00f001a00141cf813f1ae5005609f8d56800300540008f2704d90006001801b000e2c941b18c1506be0054652800109f233241658cd5025604a464c917d008a034c654818d00d1006e007801f000e0d541b1832f005a345c1cf801b0ba900b60508014804f00444dd401f801e001c1aa8363065e022c05281650037018405e4015800e0fa414c836306aa00542c0801f005e30bc052801a803f001c14c813e8037003c00180110126006c1cf80170fea1ffc5578fad101e2b3c509401b9a2e06fc0e480ae802b001c14c800d827e3292005c0111255001e001800f009e002c0498e59000e003420f82cf09a6072c03e400d8142002e00380470013137c05b4007800e0024007889f05922452004c0a107ba3c9c287800f009e227c63b82c91e1a24c449e8be9001d001e001800f0126013c0038009007e002c0078003000e0024027800d007e00b40d282d700360a8400a401b8392003c01d8149009e13e40e5841f07ca2d5c2378481018a12bc63b812504ea166a006c00f00060024003804f001a00fc26982a1002a07240e583e2802b003c0288eba801b000c007804f012600fc005c01519750026001800f000e013c04984f50356068c01f8567171a392c65d8e0705e60214043839d072205140048d2909a603dc13d800b0f32022c0478735059e3e0417f80df0199002e00184f501ee2b3c13d91b88013001c001800f009e06ac04981a31c0e159c13a82131c69001e00d8009000e03640724007803600242ad84d3000e0f8c16783e10b6602d4013812708de0cd400584751e79001e003801f003500260998007023a006a003c00f0006006c0278093001a0a84722800700110036001800f009e024c2ad81af001a315c14881d90011006e001800f009e024c00d8e4b00a606bc0078003009e024c01982a11c8900ce001800f0022024c0278cbb07220e742dc8da1006605042a782f3171a159c27a80f7077e1134681873f0e8a0b943f580df1f021cd455787990f8609dc36486cb013e38d428e81470aca1a1472b8559088d014e0dc801b801e013c00d8053034e015463b824d00b2072c0e1841f0bf601cc033807080b3003c02785e880ab000c02980550396071c150800f009e344c6dd8ebb1be2023c019823116de3b0202ac89f083d014e001800f009e014c15080551d75014e00182a100a601560de813280a7003c02780519d860e7c668401b8006003c02781c90116024c27a82a101ee2b3c75d8bdb050a033c39a839d07220e7c3cc8ec304f6069c70d4011801e013c007800301da000c14380030022015400780110ac2006c2ce81a7010a014402940558126159a029c01100a614e200dc6d90035014e001800f0db2067405f85a90b62208404887fb03d6030a028c0030eae3ccc0498567035611342a340118006004400280550126014415885a1034e06ac29b85750112014a02ac00f0006180404980c30fee3e0c05f40538006003c14383b50b0e02148fc4051850e)) (q (ReplayFast.packedGroup 2 0x24b40358914801300040028003124220d400482f71249002600084eb0d9a3ebc33e8005000620d415786011252003c856806c800f00040028003106a13ac00384991259001e00383e9000a000c494869d00c620b441787b50ff60024492804b05650026000800707d200140018929001200a424a80770d6a) (ReplayFast.packedGroup 1 0x8003000a001c14e804300562464803892c800f00140018929000e248401d80510012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27977 : (runProg 6 (evenMask 217) (s27977,get4 s27977 0) p27977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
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
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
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
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h29 h64 h70 h76 h78 h84 h87 h90 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27977 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3832,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u90 Z1283 90),Z5284,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2061,Z6684,Z2061,Z2061⟩,⟨Z2787,Z7558,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z239 65),Z4214,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1490 29),Z5763,(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u107 Z2238 107),(R (R Z6883 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2949,(R (R Z7729 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u109 Z657 109),Z4696,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1744,Z6000,Z1744,Z1744⟩,⟨(R Z2456 u64 64),Z7110,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3252⟩,⟨⟨Z997,(R (R Z5020 u12 12) u76 76),Z997,Z997⟩,⟨(R u109 Z1924 109),Z6454,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2628,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2628,Z2628⟩,Z3619⟩⟩,⟨⟨⟨Z35,Z3877,Z35,Z35⟩,⟨(R u90 Z1349 90),(R Z5358 u84 84),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2087,(R Z6764 u16 16),Z2087,Z2087⟩,⟨(R u87 Z2820 87),(R (R Z7611 u64 64) u128 128),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4294 u84 84),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u29 Z1575 29),Z5785,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u45 Z2300 45),(R (R Z6924 u16 16) u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3009 43),Z7770,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4930 u12 12) u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1780,(R Z6086 u70 70),Z1780,Z1780⟩,⟨(R u113 Z2507 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3372⟩,⟨⟨(R u87 Z1072 87),(R (R Z5036 u12 12) u76 76),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1964,Z6496,Z1964,Z1964⟩,⟨(R Z2677 u84 84),Z7428,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3680⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R (R Z4064 u12 12) u22 22) u76 76),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1389,(R Z5404 u84 84),Z1389,Z1389⟩,⟨Z2177,Z6795,Z2177,Z2177⟩,⟨Z2852,(R (R Z7659 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z414 1),Z4476,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u87 Z1616 87),Z5831,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2324 109),(R Z6987 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3105,Z7803,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R Z4949 u12 12) u76 76) u84 84) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1858,Z6304,Z1858,Z1858⟩,⟨(R u49 Z2525 49),(R Z7310 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3489⟩,⟨⟨(R u87 Z1178 87),(R (R Z5052 u12 12) u76 76),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1996,(R (R Z6566 u64 64) u128 128),Z1996,Z1996⟩,⟨(R u113 Z2725 113),(R (R Z7473 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3756⟩⟩,⟨⟨⟨Z141,(R (R Z4102 u12 12) u76 76),Z141,Z141⟩,⟨Z1418,Z5670,Z1418,Z1418⟩,⟨(R u43 Z2221 43),Z6843,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2882,(R (R Z7681 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u43 Z530 43),Z4589,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1657,(R Z5866 u124 124),Z1657,Z1657⟩,⟨(R u109 Z2360 109),(R Z7027 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3181 u64 64),Z7837,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z957 u23 23),(R (R Z4994 u12 12) u76 76),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1881,Z6374,Z1881,Z1881⟩,⟨(R u113 Z2557 113),(R Z7358 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3551⟩,⟨⟨(R u87 Z1196 87),(R Z5255 u124 124),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2044,Z6612,Z2044,Z2044⟩,⟨Z2769,Z7516,Z2769,Z2769⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1306 u93 93),Z5293,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u8 Z2065 8),(R (R Z6712 u64 64) u128 128),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2795,(R (R Z7577 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4232,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5769,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨Z2242,(R Z6888 u70 70),Z2242,Z2242⟩,⟨Z2978,Z7742,Z2978,Z2978⟩⟩,⟨⟨(R u78 Z709 78),(R Z4712 u124 124),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1755,Z6022,Z1755,Z1755⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7127 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3261 u128 128)⟩,⟨⟨Z1001,(R (R Z5024 u12 12) u76 76),Z1001,Z1001⟩,⟨Z1939,Z6464,Z1939,Z1939⟩,⟨Z2640,Z7401,Z2640,Z2640⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z1354 90),(R Z5376 u84 84),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R Z2098 u72 72),(R Z6771 u16 16),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u87 Z2828 87),Z7619,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4306 u84 84),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1582,Z5789,Z1582,Z1582⟩,⟨(R u45 Z2310 45),(R (R (R Z6945 u64 64) u70 70) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3041 107),(R (R Z7775 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z756,(R (R (R Z4934 u12 12) u76 76) u124 124),Z756,Z756⟩,⟨(R u43 Z1789 43),Z6112,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2511 113),Z7232,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3382⟩,⟨⟨Z1128,(R (R Z5040 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1969,Z6516,Z1969,Z1969⟩,⟨Z2681,Z7436,Z2681,Z2681⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4076 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1393,(R (R Z5412 u84 84) u124 124),Z1393,Z1393⟩,⟨Z2202,Z6803,Z2202,Z2202⟩,⟨(R Z2861 u64 64),(R (R Z7666 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z459,Z4500,Z459,Z459⟩,⟨Z1625,Z5843,Z1625,Z1625⟩,⟨(R u109 Z2328 109),(R (R (R Z7000 u64 64) u70 70) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7811 u64 64) u128 128),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4956 u12 12) u22 22) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1864,Z6326,Z1864,Z1864⟩,⟨(R u49 Z2529 49),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3496⟩,⟨⟨(R u87 Z1182 87),(R (R Z5056 u12 12) u76 76),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2012,Z6577,Z2012,Z2012⟩,⟨Z2736,(R (R Z7478 u64 64) u128 128),Z2736,Z2736⟩,Z3761⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4108 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1434 u12 12) u26 26),Z5682,(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,⟨(R u43 Z2225 43),(R (R Z6855 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2890 u128 128),(R (R Z7687 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4608,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1672,(R Z5954 u70 70),Z1672,Z1672⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R (R Z7033 u64 64) u70 70) u128 128),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3206 u128 128),(R (R Z7845 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z962 u23 23),(R (R Z4998 u12 12) u76 76),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1886,Z6388,Z1886,Z1886⟩,⟨(R u49 Z2579 49),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3575⟩,⟨⟨(R u87 Z1200 87),Z5269,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2049,Z6630,Z2049,Z2049⟩,⟨Z2773,(R (R Z7530 u64 64) u128 128),Z2773,Z2773⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1340 90),(R Z5304 u124 124),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u8 Z2069 8),(R Z6722 u70 70),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2811 u23 23),(R (R Z7596 u64 64) u128 128),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u8 Z307 8),Z4252,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1560,Z5773,Z1560,Z1560⟩,⟨(R u43 Z2247 43),(R Z6893 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u90 Z2990 90),(R (R Z7747 u64 64) u128 128),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u78 Z720 78),(R Z4728 u124 124),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1770,(R Z6044 u70 70),Z1770,Z1770⟩,⟨(R Z2484 u128 128),(R (R Z7144 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3319⟩,⟨⟨Z1005,(R (R Z5028 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1950,Z6476,Z1950,Z1950⟩,⟨Z2648,Z7408,Z2648,Z2648⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1359 90),(R Z5381 u84 84),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6779,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2834,(R (R Z7632 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u8 Z365 8),(R Z4324 u22 22),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1591,Z5807,Z1591,Z1591⟩,⟨(R u109 Z2314 109),(R Z6965 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3047 u124 124),(R (R Z7786 u64 64) u128 128),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z774,(R (R (R Z4940 u12 12) u76 76) u84 84),Z774,Z774⟩,⟨(R u107 Z1818 107),Z6140,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2515 113),(R Z7293 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3417⟩,⟨⟨Z1143,(R (R (R Z5044 u12 12) u76 76) u124 124),Z1143,Z1143⟩,⟨Z1981,Z6534,Z1981,Z1981⟩,⟨(R u49 Z2694 49),Z7448,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4084 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1399,(R Z5447 u22 22),Z1399,Z1399⟩,⟨(R u43 Z2210 43),Z6819,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2867,Z7673,Z2867,Z2867⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4560,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1636,(R Z5851 u124 124),Z1636,Z1636⟩,⟨(R u45 Z2332 45),(R Z7010 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3139 109),(R (R Z7822 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z883,(R (R (R Z4960 u12 12) u22 22) u76 76),Z883,Z883⟩,⟨Z1870,(R (R Z6348 u64 64) u128 128),Z1870,Z1870⟩,⟨(R u113 Z2549 113),(R Z7337 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3506⟩,⟨⟨(R u87 Z1186 87),(R Z5200 u84 84),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2021,Z6586,Z2021,Z2021⟩,⟨Z2748,Z7483,Z2748,Z2748⟩,Z3765⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z4116 u12 12) u76 76),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u29 Z1468 29),Z5696,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u107 Z2229 107),Z6864,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2921 113),(R (R Z7704 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z618,Z4628,Z618,Z618⟩,⟨(R Z1677 u128 128),Z5980,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3210 u128 128),(R (R Z7851 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5012 u12 12) u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1890,Z6404,Z1890,Z1890⟩,⟨(R u113 Z2603 113),(R Z7379 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3591⟩,⟨⟨(R u8 Z1220 8),Z5273,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2053 8),(R (R Z6650 u64 64) u128 128),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2778,Z7540,Z2778,Z2778⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1344 90),(R Z5310 u124 124),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2080,Z6736,Z2080,Z2080⟩,⟨Z2816,(R (R Z7604 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨Z341,(R Z4280 u84 84),Z341,Z341⟩,⟨(R u90 (R u78 Z1564 78) 90),Z5781,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u107 Z2270 107),(R (R (R Z6900 u64 64) u70 70) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2999,(R (R Z7762 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z724,(R (R Z4925 u12 12) u76 76),Z724,Z724⟩,⟨Z1774,(R Z6066 u70 70),Z1774,Z1774⟩,⟨(R u49 Z2495 49),Z7158,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3325⟩,⟨⟨Z1009,(R (R Z5032 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1959,Z6488,Z1959,Z1959⟩,⟨Z2660,Z7417,Z2660,Z2660⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4060 u12 12) u76 76) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1383,(R Z5393 u84 84),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6788,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2844,Z7646,Z2844,Z2844⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4356 u22 22),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u87 Z1606 87),Z5819,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2320 109),(R Z6974 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3075 u64 64),(R (R Z7796 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z807 78),(R (R (R Z4945 u12 12) u76 76) u84 84),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1833,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1833,Z1833⟩,⟨(R u113 Z2519 113),(R Z7302 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3464⟩,⟨⟨(R Z1147 u70 70),(R (R (R Z5048 u12 12) u76 76) u124 124),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z1992 u70 70),Z6554,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u113 Z2714 113),(R (R Z7460 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4092 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1410,(R Z5495 u22 22),Z1410,Z1410⟩,⟨(R u43 Z2216 43),Z6824,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2873,(R (R Z7677 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4580 u124 124),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5861 u124 124),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 Z2356 109),(R Z7022 u70 70),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3158,(R (R Z7832 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R (R Z4964 u12 12) u22 22) u76 76),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1877,Z6364,Z1877,Z1877⟩,⟨(R u113 Z2553 113),(R Z7343 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3522⟩,⟨⟨(R u87 Z1190 87),(R Z5206 u84 84),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2032,(R (R Z6600 u64 64) u128 128),Z2032,Z2032⟩,⟨(R Z2760 u22 22),(R (R Z7500 u64 64) u128 128),(R Z2760 u22 22),(R Z2760 u22 22)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4120 u12 12) u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u29 Z1474 29),Z5703,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u107 Z2234 107),Z6874,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2937 113),(R (R Z7717 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4676,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5988,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7101,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z993,(R (R Z5016 u12 12) u76 76),Z993,Z993⟩,⟨(R u45 Z1904 45),(R (R Z6446 u64 64) u128 128),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2613 113),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3614⟩,⟨⟨(R u87 Z1231 87),Z5279,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2057,(R (R Z6671 u64 64) u128 128),Z2057,Z2057⟩,⟨Z2782,Z7553,Z2782,Z2782⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3842,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z1284 90),Z5287,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u8 Z2062 8),(R (R Z6688 u64 64) u128 128),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2789,(R (R Z7560 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R Z244 u70 70),Z4216,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u29 Z1492 29),Z5764,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u107 Z2239 107),(R (R Z6885 u16 16) u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2958,(R (R Z7731 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u109 Z659 109),(R Z4700 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1746,Z6002,Z1746,Z1746⟩,⟨(R Z2457 u16 16),Z7112,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3255⟩,⟨⟨Z998,(R (R Z5021 u12 12) u76 76),Z998,Z998⟩,⟨(R u109 Z1925 109),Z6456,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2633,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2633,Z2633⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1350 90),(R Z5361 u84 84),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2089,(R Z6765 u16 16),Z2089,Z2089⟩,⟨Z2821,Z7612,Z2821,Z2821⟩⟩,⟨⟨(R Z348 u72 72),(R Z4296 u84 84),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u29 Z1576 29),(R Z5786 u124 124),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u45 Z2301 45),(R (R Z6926 u16 16) u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3011 43),Z7771,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z750,(R (R Z4931 u12 12) u76 76),Z750,Z750⟩,⟨Z1781,(R Z6094 u70 70),Z1781,Z1781⟩,⟨(R u113 Z2508 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3375⟩,⟨⟨(R Z1093 u93 93),(R (R Z5037 u12 12) u76 76),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1965,Z6498,Z1965,Z1965⟩,⟨(R (R Z2678 u84 84) u124 124),Z7429,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3682⟩⟩,⟨⟨⟨Z88,(R (R Z4073 u12 12) u76 76),Z88,Z88⟩,⟨Z1390,(R Z5407 u84 84),Z1390,Z1390⟩,⟨Z2178,Z6796,Z2178,Z2178⟩,⟨Z2853,Z7660,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z434 65),Z4484,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1617,Z5833,Z1617,Z1617⟩,⟨(R u109 Z2325 109),(R (R (R Z6991 u64 64) u70 70) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3108 45),Z7804,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4950 u12 12) u76 76) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1859,Z6312,Z1859,Z1859⟩,⟨(R u49 Z2526 49),(R Z7315 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3491⟩,⟨⟨(R u87 Z1179 87),(R (R Z5053 u12 12) u76 76),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1997,(R (R Z6568 u64 64) u128 128),Z1997,Z1997⟩,⟨(R u113 Z2726 113),Z7474,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u8 Z147 8),(R (R Z4103 u12 12) u76 76),(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1420,Z5671,Z1420,Z1420⟩,⟨(R u43 Z2222 43),(R (R Z6847 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2885,Z7682,Z2885,Z2885⟩⟩,⟨⟨(R u43 Z531 43),Z4592,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1663,(R Z5867 u124 124),Z1663,Z1663⟩,⟨(R u109 Z2361 109),(R Z7028 u70 70),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3182 u64 64),(R (R Z7839 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z958 u23 23),(R (R Z4995 u12 12) u76 76),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1882,Z6378,Z1882,Z1882⟩,⟨(R u113 Z2558 113),(R Z7360 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3553⟩,⟨⟨(R u87 Z1197 87),Z5256,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2046,Z6614,Z2046,Z2046⟩,⟨Z2770,Z7517,Z2770,Z2770⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z1335 90),Z5299,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2066,(R Z6713 u70 70),Z2066,Z2066⟩,⟨Z2808,Z7583,Z2808,Z2808⟩⟩,⟨⟨Z300,Z4236,Z300,Z300⟩,⟨(R u90 Z1556 90),Z5770,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u43 Z2243 43),(R Z6889 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u90 Z2979 90),Z7743,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u78 Z710 78),Z4716,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1756,(R (R Z6025 u64 64) u128 128),Z1756,Z1756⟩,⟨Z2479,Z7131,Z2479,Z2479⟩,(R Z3262 u128 128)⟩,⟨⟨Z1002,(R (R Z5025 u12 12) u76 76),Z1002,Z1002⟩,⟨Z1943,Z6466,Z1943,Z1943⟩,⟨Z2645,Z7402,Z2645,Z2645⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1355 90),(R Z5377 u84 84),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R Z2099 u72 72),(R Z6773 u16 16),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u87 Z2831 87),(R (R Z7622 u64 64) u128 128),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4308 u84 84),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u29 Z1584 29),Z5791,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u45 Z2311 45),(R Z6953 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3042 107),Z7776,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z758,(R (R Z4935 u12 12) u76 76),Z758,Z758⟩,⟨(R u43 Z1792 43),Z6126,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2512 113),Z7233,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3392⟩,⟨⟨Z1134,(R (R Z5041 u12 12) u76 76),Z1134,Z1134⟩,⟨Z1972,Z6518,Z1972,Z1972⟩,⟨(R u49 Z2682 49),Z7438,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4081 u12 12) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1394,(R Z5413 u84 84),Z1394,Z1394⟩,⟨Z2203,(R (R Z6805 u64 64) u128 128),Z2203,Z2203⟩,⟨(R Z2864 u64 64),Z7667,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),(R Z4504 u124 124),(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨Z1626,(R Z5844 u124 124),Z1626,Z1626⟩,⟨Z2329,(R Z7003 u70 70),Z2329,Z2329⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7814 u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4957 u12 12) u22 22) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1866,Z6328,Z1866,Z1866⟩,⟨(R u49 Z2530 49),(R Z7333 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3498⟩,⟨⟨(R u87 Z1183 87),(R Z5196 u84 84),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2017,Z6578,Z2017,Z2017⟩,⟨Z2737,Z7479,Z2737,Z2737⟩,Z3762⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z4110 u12 12) u76 76) u124 124),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1440 90),Z5685,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2226 107),Z6857,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2891 u128 128),(R (R Z7696 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4612 u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1673 u128 128),Z5970,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R (R Z7035 u64 64) u70 70) u128 128),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z3207 u128 128),(R (R Z7847 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u87 Z979 87),(R (R (R Z4999 u12 12) u76 76) u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1887,Z6394,Z1887,Z1887⟩,⟨(R u49 Z2586 49),(R Z7371 u16 16),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3582⟩,⟨⟨Z1201,Z5270,Z1201,Z1201⟩,⟨Z2050,Z6634,Z2050,Z2050⟩,⟨Z2774,Z7531,Z2774,Z2774⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z1341 90),Z5305,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2076,(R Z6723 u70 70),Z2076,Z2076⟩,⟨(R Z2812 u23 23),Z7599,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4266 u84 84),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u78 Z1561 78),Z5775,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u43 Z2248 43),(R Z6895 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u90 Z2991 90),(R (R Z7753 u64 64) u128 128),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),Z4732,(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨Z1771,(R Z6054 u70 70),Z1771,Z1771⟩,⟨(R Z2485 u128 128),Z7146,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3321⟩,⟨⟨Z1006,(R (R Z5029 u12 12) u76 76),Z1006,Z1006⟩,⟨Z1953,Z6478,Z1953,Z1953⟩,⟨Z2649,(R (R Z7410 u64 64) u128 128),Z2649,Z2649⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1360,(R Z5382 u84 84),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6781,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2840,Z7634,Z2840,Z2840⟩⟩,⟨⟨(R u8 Z366 8),(R Z4336 u22 22),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u87 Z1603 87),(R Z5814 u124 124),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2315 109),(R Z6966 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3067,(R (R Z7790 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨Z775,(R (R (R Z4942 u12 12) u76 76) u84 84),Z775,Z775⟩,⟨(R u107 Z1819 107),(R (R Z6166 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2516 113),(R Z7295 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3460⟩,⟨⟨(R Z1144 u70 70),(R (R Z5045 u12 12) u76 76),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1983,Z6536,Z1983,Z1983⟩,⟨(R u113 Z2708 113),(R (R Z7452 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4086 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1407,(R (R Z5451 u22 22) u124 124),Z1407,Z1407⟩,⟨(R u43 Z2212 43),Z6820,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2869,Z7674,Z2869,Z2869⟩⟩,⟨⟨(R u78 Z492 78),Z4568,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1646 u16 16),(R Z5857 u124 124),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u45 Z2334 45),(R Z7011 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3143 109),(R (R Z7826 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R (R Z4961 u12 12) u22 22) u76 76),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1874,Z6352,Z1874,Z1874⟩,⟨(R u113 Z2550 113),(R Z7338 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3517⟩,⟨⟨(R u87 Z1187 87),(R Z5202 u84 84),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2022,Z6590,Z2022,Z2022⟩,⟨Z2755,(R (R Z7488 u64 64) u128 128),Z2755,Z2755⟩,Z3767⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4117 u12 12) u76 76),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u29 Z1469 29),(R Z5699 u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u107 Z2230 107),(R (R Z6868 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2928 113),Z7707,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z631 45),Z4632,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5982,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7076,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3211⟩,⟨⟨Z990,(R (R Z5013 u12 12) u76 76),Z990,Z990⟩,⟨(R u45 Z1892 45),Z6408,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2604 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3601⟩,⟨⟨(R u8 Z1221 8),(R Z5274 u124 124),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2054,Z6658,Z2054,Z2054⟩,⟨Z2779,Z7541,Z2779,Z2779⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3873,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1346 90),(R Z5311 u124 124),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2081,Z6739,Z2081,Z2081⟩,⟨(R u87 Z2817 87),Z7606,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4282 u84 84),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u78 Z1565 78),Z5782,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u107 Z2273 107),(R Z6905 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3002 43),(R (R Z7765 u64 64) u128 128),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4927 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1775,(R Z6074 u70 70),Z1775,Z1775⟩,⟨(R u49 Z2496 49),Z7159,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3327⟩,⟨⟨Z1042,(R (R (R Z5033 u12 12) u76 76) u124 124),Z1042,Z1042⟩,⟨Z1960,(R (R Z6490 u64 64) u128 128),Z1960,Z1960⟩,⟨Z2666,(R (R Z7422 u64 64) u128 128),Z2666,Z2666⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4061 u12 12) u22 22) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1384,(R Z5395 u84 84),Z1384,Z1384⟩,⟨Z2155,Z6790,Z2155,Z2155⟩,⟨Z2846,Z7647,Z2846,Z2846⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z4360 u22 22) u124 124),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u87 Z1607 87),Z5828,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2321 109),(R Z6976 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3076,Z7797,Z3076,Z3076⟩⟩,⟨⟨Z813,(R (R (R Z4946 u12 12) u76 76) u84 84),Z813,Z813⟩,⟨Z1837,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1837,Z1837⟩,⟨(R u113 Z2520 113),(R Z7303 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3465⟩,⟨⟨(R u87 Z1175 87),(R (R Z5049 u12 12) u76 76),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z1993 u70 70),Z6556,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u113 Z2718 113),Z7462,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4096 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1411,(R Z5502 u22 22),Z1411,Z1411⟩,⟨(R u43 Z2217 43),(R (R Z6828 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2876,Z7678,Z2876,Z2876⟩⟩,⟨⟨(R u90 Z505 90),Z4584,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5863 u124 124),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2357 109),(R Z7023 u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3176,Z7833,Z3176,Z3176⟩⟩,⟨⟨(R u90 Z926 90),(R (R (R Z4965 u12 12) u22 22) u76 76),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1878,Z6366,Z1878,Z1878⟩,⟨(R u113 Z2554 113),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3524⟩,⟨⟨(R u87 Z1191 87),(R Z5207 u84 84),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2038,Z6605,Z2038,Z2038⟩,⟨Z2762,Z7502,Z2762,Z2762⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4190 u84 84),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1475 29),(R Z5705 u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u107 Z2235 107),Z6875,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2942,Z7718,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4680,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5992,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7106 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z994,(R (R Z5017 u12 12) u76 76),Z994,Z994⟩,⟨(R u45 Z1905 45),(R (R Z6448 u64 64) u128 128),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2616 113),(R Z7388 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3615⟩,⟨⟨(R u87 Z1236 87),Z5280,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u8 Z2058 8),Z6674,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2783,Z7554,Z2783,Z2783⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3847,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z1290 90),Z5288,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2063,(R (R Z6698 u64 64) u128 128),Z2063,Z2063⟩,⟨Z2792,Z7567,Z2792,Z2792⟩⟩,⟨⟨(R u8 Z251 8),Z4220,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1519,Z5766,Z1519,Z1519⟩,⟨(R u107 Z2240 107),(R Z6886 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2968 u26 26),Z7733,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u78 Z698 78),Z4704,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1749,Z6010,Z1749,Z1749⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7117 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3258 u128 128)⟩,⟨⟨Z999,(R (R Z5022 u12 12) u76 76),Z999,Z999⟩,⟨(R u109 Z1930 109),Z6458,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2634,Z7399,Z2634,Z2634⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1351 90),(R Z5362 u84 84),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2092,(R Z6767 u16 16),Z2092,Z2092⟩,⟨(R u87 Z2822 87),(R (R Z7617 u64 64) u128 128),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4300 u84 84),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1578,(R Z5787 u124 124),Z1578,Z1578⟩,⟨(R u45 Z2306 45),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3018 43),Z7772,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z752,(R (R Z4932 u12 12) u76 76),Z752,Z752⟩,⟨Z1782,(R (R (R Z6098 u64 64) u70 70) u128 128),Z1782,Z1782⟩,⟨(R u113 Z2509 113),(R (R Z7172 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3378⟩,⟨⟨Z1122,(R (R Z5038 u12 12) u76 76),Z1122,Z1122⟩,⟨Z1966,Z6504,Z1966,Z1966⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R Z7433 u64 64) u128 128),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4074 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1391,(R Z5410 u84 84),Z1391,Z1391⟩,⟨Z2196,Z6797,Z2196,Z2196⟩,⟨Z2856,Z7661,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z440 65),Z4492,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1618 87),Z5834,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2326 109),(R Z6995 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7805,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4951 u12 12) u76 76) u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1862,Z6316,Z1862,Z1862⟩,⟨(R u49 Z2527 49),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3493⟩,⟨⟨(R u87 Z1180 87),(R (R (R Z5054 u12 12) u76 76) u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2006,Z6570,Z2006,Z2006⟩,⟨Z2731,Z7475,Z2731,Z2731⟩,Z3759⟩⟩,⟨⟨⟨(R u8 Z154 8),(R (R Z4104 u12 12) u76 76),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1422,(R Z5677 u124 124),Z1422,Z1422⟩,⟨(R u43 Z2223 43),Z6850,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2888 u128 128),(R (R Z7684 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4600,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1665,(R Z5870 u124 124),Z1665,Z1665⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7029 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3184 u64 64),(R (R Z7841 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z4996 u12 12) u76 76),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1884,Z6384,Z1884,Z1884⟩,⟨Z2575,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2575,Z2575⟩,Z3557⟩,⟨⟨(R u87 Z1198 87),Z5257,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2047,Z6618,Z2047,Z2047⟩,⟨Z2771,Z7525,Z2771,Z2771⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z1336 90),Z5302,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u8 Z2067 8),(R (R Z6715 u16 16) u70 70),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2809 u23 23),Z7584,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u8 Z302 8),Z4240,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z5771 u124 124),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u43 Z2244 43),(R Z6891 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u90 Z2982 90),Z7744,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),Z4720,(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨Z1768,(R (R Z6026 u64 64) u128 128),Z1768,Z1768⟩,⟨(R Z2482 u128 128),(R (R Z7136 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3263⟩,⟨⟨Z1003,(R (R (R Z5026 u12 12) u76 76) u124 124),Z1003,Z1003⟩,⟨Z1946,Z6469,Z1946,Z1946⟩,⟨Z2646,Z7405,Z2646,Z2646⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1356 90),(R (R Z5379 u84 84) u124 124),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R Z2100 u72 72),(R Z6774 u16 16),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u87 Z2832 87),(R (R Z7626 u64 64) u128 128),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4310 u84 84),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u29 Z1585 29),Z5792,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u45 Z2312 45),(R Z6954 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3044 107),(R (R Z7781 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z772,(R (R Z4936 u12 12) u76 76),Z772,Z772⟩,⟨(R u43 Z1801 43),Z6132,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2513 113),Z7257,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3399⟩,⟨⟨Z1136,(R (R Z5042 u12 12) u76 76),Z1136,Z1136⟩,⟨Z1975,Z6526,Z1975,Z1975⟩,⟨(R u49 Z2687 49),Z7445,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4082 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1395,(R Z5414 u84 84),Z1395,Z1395⟩,⟨Z2204,Z6813,Z2204,Z2204⟩,⟨(R Z2865 u64 64),Z7668,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4508,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1627,Z5845,Z1627,Z1627⟩,⟨(R u45 Z2330 45),(R Z7004 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3134 109),(R (R Z7816 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4958 u12 12) u22 22) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1867,Z6330,Z1867,Z1867⟩,⟨(R u49 Z2531 49),(R Z7334 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3500⟩,⟨⟨(R u87 Z1184 87),(R Z5198 u84 84),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2018,Z6582,Z2018,Z2018⟩,⟨Z2745,Z7480,Z2745,Z2745⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R (R Z4112 u12 12) u76 76) u124 124),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5688,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u107 Z2227 107),Z6858,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2892 u128 128),Z7700,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u107 Z558 107),Z4616,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1674 u128 128),Z5972,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨Z2382,(R Z7056 u16 16),Z2382,Z2382⟩,⟨(R Z3208 u128 128),(R (R Z7848 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u87 Z980 87),(R (R Z5000 u12 12) u76 76),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1888,Z6396,Z1888,Z1888⟩,⟨(R u49 Z2588 49),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3587⟩,⟨⟨(R u8 Z1218 8),Z5271,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2051,Z6638,Z2051,Z2051⟩,⟨Z2775,Z7534,Z2775,Z2775⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3864,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1342 90),(R Z5307 u124 124),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2077,(R (R (R Z6730 u64 64) u70 70) u128 128),Z2077,Z2077⟩,⟨(R Z2813 u23 23),Z7600,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R Z326 u23 23),(R Z4268 u84 84),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z5776 u124 124),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u43 Z2250 43),(R Z6896 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u90 Z2992 90),Z7754,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R (R Z4921 u12 12) u76 76) u84 84),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1772,(R Z6058 u70 70),Z1772,Z1772⟩,⟨(R u49 Z2490 49),(R (R Z7151 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3322⟩,⟨⟨Z1007,(R (R Z5030 u12 12) u76 76),Z1007,Z1007⟩,⟨Z1955,Z6480,Z1955,Z1955⟩,⟨Z2650,Z7412,Z2650,Z2650⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4054 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1362,(R Z5385 u84 84),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6783,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2841,Z7637,Z2841,Z2841⟩⟩,⟨⟨(R u8 Z369 8),(R Z4340 u22 22),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1604,(R Z5815 u124 124),Z1604,Z1604⟩,⟨(R u109 Z2316 109),(R Z6972 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3073 u64 64),(R (R Z7793 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z776,(R (R (R Z4943 u12 12) u76 76) u84 84),Z776,Z776⟩,⟨(R u107 Z1827 107),(R (R Z6168 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2517 113),(R Z7297 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3462⟩,⟨⟨(R Z1145 u70 70),(R (R Z5046 u12 12) u76 76),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1990,Z6542,Z1990,Z1990⟩,⟨(R u113 Z2712 113),Z7455,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4088 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1408,(R Z5473 u22 22),Z1408,Z1408⟩,⟨(R u43 Z2213 43),Z6821,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2870,Z7675,Z2870,Z2870⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4572,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R Z1647 u64 64),Z5858,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u45 Z2335 45),(R (R (R Z7015 u64 64) u70 70) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3145 109),(R (R Z7829 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R (R Z4962 u12 12) u22 22) u76 76),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1875,Z6356,Z1875,Z1875⟩,⟨(R u113 Z2551 113),(R Z7340 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3519⟩,⟨⟨(R u87 Z1188 87),(R Z5204 u84 84),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2026,(R (R Z6597 u64 64) u128 128),Z2026,Z2026⟩,⟨(R Z2757 u22 22),Z7492,(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4118 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1471 29),Z5700,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u107 Z2232 107),Z6869,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2930 113),Z7708,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4640 u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5984,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7081 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z991,(R (R Z5014 u12 12) u76 76),Z991,Z991⟩,⟨(R u45 Z1898 45),Z6420,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2605 113),(R Z7383 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3602⟩,⟨⟨(R (R Z1223 u22 22) u23 23),Z5275,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2055,(R (R Z6669 u64 64) u128 128),Z2055,Z2055⟩,⟨Z2780,(R (R Z7545 u64 64) u128 128),Z2780,Z2780⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1347 90),Z5312,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2083,Z6740,Z2083,Z2083⟩,⟨Z2818,Z7607,Z2818,Z2818⟩⟩,⟨⟨(R u87 Z343 87),(R Z4284 u84 84),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1572,(R Z5783 u124 124),Z1572,Z1572⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z6920 u16 16) u70 70),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u43 Z3005 43),(R (R Z7767 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4928 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1778,(R Z6078 u70 70),Z1778,Z1778⟩,⟨(R u49 Z2505 49),Z7160,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3328⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R (R Z5034 u12 12) u76 76),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1961,(R (R Z6492 u64 64) u128 128),Z1961,Z1961⟩,⟨(R Z2675 u124 124),Z7424,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4062 u12 12) u22 22) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1385,(R Z5398 u84 84),Z1385,Z1385⟩,⟨Z2175,(R (R Z6792 u64 64) u128 128),Z2175,Z2175⟩,⟨Z2847,(R (R Z7651 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4364 u22 22),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1608,(R Z5829 u124 124),Z1608,Z1608⟩,⟨(R u109 Z2322 109),(R (R (R Z6981 u64 64) u70 70) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3077 u64 64),Z7798,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u78 Z819 78),(R (R (R Z4947 u12 12) u76 76) u84 84),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1850,Z6296,Z1850,Z1850⟩,⟨(R u113 Z2521 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3467⟩,⟨⟨(R u87 Z1176 87),(R (R Z5050 u12 12) u76 76),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z1994 u70 70),Z6562,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u113 Z2719 113),Z7463,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4100 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1412,(R Z5505 u22 22),Z1412,Z1412⟩,⟨(R u43 Z2218 43),Z6834,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2878,Z7679,Z2878,Z2878⟩⟩,⟨⟨Z512,Z4586,Z512,Z512⟩,⟨(R (R Z1651 u16 16) u64 64),Z5864,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 Z2358 109),(R Z7024 u70 70),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3179 u64 64),Z7834,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u90 Z927 90),(R (R Z4992 u12 12) u76 76),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1879,Z6368,Z1879,Z1879⟩,⟨(R u113 Z2555 113),(R Z7353 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3525⟩,⟨⟨(R u87 Z1192 87),(R Z5210 u22 22),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2041,Z6606,Z2041,Z2041⟩,⟨Z2763,Z7507,Z2763,Z2763⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4206,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1477 29),Z5707,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u107 Z2236 107),(R (R Z6877 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2946,(R (R Z7722 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4684 u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1731,Z5994,Z1731,Z1731⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7108,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3237⟩,⟨⟨Z995,(R (R (R Z5018 u12 12) u76 76) u124 124),Z995,Z995⟩,⟨Z1913,Z6450,Z1913,Z1913⟩,⟨(R u113 Z2617 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3616⟩,⟨⟨Z1242,Z5281,Z1242,Z1242⟩,⟨(R u8 Z2059 8),Z6676,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2784,(R (R Z7556 u64 64) u128 128),Z2784,Z2784⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1296,Z5291,Z1296,Z1296⟩,⟨(R u8 Z2064 8),(R (R Z6700 u64 64) u128 128),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2793,Z7572,Z2793,Z2793⟩⟩,⟨⟨(R u8 Z260 8),Z4224,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u29 Z1523 29),Z5767,(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨(R u107 Z2241 107),(R Z6887 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2971 u26 26),(R (R Z7740 u64 64) u128 128),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u78 Z700 78),Z4708,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1754,Z6012,Z1754,Z1754⟩,⟨(R (R Z2459 u16 16) u64 64),Z7122,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3260 u128 128)⟩,⟨⟨Z1000,(R (R Z5023 u12 12) u76 76),Z1000,Z1000⟩,⟨(R u109 Z1931 109),Z6460,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2639,Z7400,Z2639,Z2639⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1353 90),(R Z5374 u84 84),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z2097 u72 72),(R Z6769 u16 16),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u87 Z2823 87),Z7618,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z4304 u84 84) u124 124),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1579,Z5788,Z1579,Z1579⟩,⟨(R u45 Z2309 45),(R Z6940 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3037 107),Z7774,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z755,(R (R Z4933 u12 12) u76 76),Z755,Z755⟩,⟨Z1784,(R (R (R Z6100 u64 64) u70 70) u128 128),Z1784,Z1784⟩,⟨(R u113 Z2510 113),(R Z7178 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3380⟩,⟨⟨Z1125,(R (R (R Z5039 u12 12) u76 76) u124 124),Z1125,Z1125⟩,⟨Z1967,Z6506,Z1967,Z1967⟩,⟨(R (R Z2680 u84 84) u124 124),Z7435,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4075 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1392,(R Z5411 u84 84),Z1392,Z1392⟩,⟨Z2201,Z6801,Z2201,Z2201⟩,⟨Z2859,Z7662,Z2859,Z2859⟩⟩,⟨⟨Z455,Z4496,Z455,Z455⟩,⟨(R Z1621 u93 93),(R Z5840 u124 124),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 Z2327 109),(R Z6996 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7807 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4954 u12 12) u22 22) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1863,Z6320,Z1863,Z1863⟩,⟨(R u49 Z2528 49),(R Z7320 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3495⟩,⟨⟨(R u87 Z1181 87),(R (R (R Z5055 u12 12) u76 76) u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2008,Z6574,Z2008,Z2008⟩,⟨Z2734,Z7476,Z2734,Z2734⟩,Z3760⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4106 u12 12) u76 76),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1431,Z5678,Z1431,Z1431⟩,⟨(R u43 Z2224 43),Z6851,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2889,(R (R Z7686 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u107 Z554 107),Z4604,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1668,(R Z5872 u124 124),Z1668,Z1668⟩,⟨(R u109 Z2363 109),(R (R (R Z7030 u64 64) u70 70) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3201,Z7843,Z3201,Z3201⟩⟩,⟨⟨Z960,(R (R Z4997 u12 12) u76 76),Z960,Z960⟩,⟨Z1885,Z6386,Z1885,Z1885⟩,⟨(R u49 Z2576 49),(R Z7362 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3572⟩,⟨⟨(R u87 Z1199 87),Z5268,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2048,(R (R Z6628 u64 64) u128 128),Z2048,Z2048⟩,⟨Z2772,Z7526,Z2772,Z2772⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1337 90),Z5303,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u8 Z2068 8),(R Z6719 u70 70),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2810 u23 23),(R (R Z7587 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u8 Z305 8),(R Z4244 u124 124),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u78 Z1559 78),Z5772,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u43 Z2245 43),(R Z6892 u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2989,Z7745,Z2989,Z2989⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R Z4724 u124 124),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1769,(R (R Z6028 u64 64) u128 128),Z1769,Z1769⟩,⟨Z2483,Z7139,Z2483,Z2483⟩,Z3317⟩,⟨⟨Z1004,(R (R Z5027 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1949,Z6474,Z1949,Z1949⟩,⟨Z2647,Z7406,Z2647,Z2647⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1358 90),(R Z5380 u84 84),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R Z2101 u72 72),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u87 Z2833 87),(R (R Z7631 u64 64) u128 128),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u8 Z363 8),(R Z4312 u84 84),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u29 Z1588 29),Z5798,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 Z2313 109),(R (R (R Z6958 u64 64) u70 70) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3045 107),Z7782,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z773,(R (R (R (R Z4937 u12 12) u22 22) u76 76) u84 84),Z773,Z773⟩,⟨(R u107 Z1815 107),Z6134,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2514 113),(R (R Z7264 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3412⟩,⟨⟨(R Z1142 u70 70),(R (R Z5043 u12 12) u76 76),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1980,(R (R Z6532 u64 64) u128 128),Z1980,Z1980⟩,⟨(R u49 Z2688 49),Z7447,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4083 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1398,(R (R Z5416 u84 84) u124 124),Z1398,Z1398⟩,⟨Z2206,(R (R Z6817 u64 64) u128 128),Z2206,Z2206⟩,⟨(R Z2866 u64 64),(R (R Z7672 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R (R Z482 u12 12) u14 14) u26 26),Z4556,(R (R (R Z482 u12 12) u14 14) u26 26),(R (R (R Z482 u12 12) u14 14) u26 26)⟩,⟨Z1630,(R Z5850 u124 124),Z1630,Z1630⟩,⟨(R u45 Z2331 45),(R (R (R Z7008 u64 64) u70 70) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3137 109),(R (R Z7817 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4959 u12 12) u22 22) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1869,Z6332,Z1869,Z1869⟩,⟨(R u49 Z2532 49),(R Z7335 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3501⟩,⟨⟨(R u87 Z1185 87),(R Z5199 u84 84),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2020,Z6584,Z2020,Z2020⟩,⟨Z2746,(R (R Z7482 u64 64) u128 128),Z2746,Z2746⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4114 u12 12) u76 76),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u29 Z1467 29),Z5691,(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u107 Z2228 107),(R (R Z6862 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u49 Z2902 49),Z7701,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z559 u76 76),Z4620,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1675 u128 128),Z5976,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7058 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3209,(R (R Z7850 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u87 Z981 87),(R (R Z5001 u12 12) u76 76),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1889,(R (R Z6400 u64 64) u128 128),Z1889,Z1889⟩,⟨(R u113 Z2602 113),(R Z7378 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3589⟩,⟨⟨Z1219,Z5272,Z1219,Z1219⟩,⟨Z2052,Z6646,Z2052,Z2052⟩,⟨Z2776,(R (R Z7538 u64 64) u128 128),Z2776,Z2776⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1343 90),Z5309,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2078,(R Z6732 u16 16),Z2078,Z2078⟩,⟨Z2815,Z7601,Z2815,Z2815⟩⟩,⟨⟨(R u87 Z340 87),(R Z4274 u84 84),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u90 Z1563 90),(R Z5780 u124 124),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u107 Z2269 107),(R Z6898 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2993 u124 124),(R (R Z7758 u64 64) u128 128),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),(R (R (R Z4922 u12 12) u22 22) u76 76),(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨Z1773,(R Z6062 u70 70),Z1773,Z1773⟩,⟨(R u49 Z2491 49),(R (R Z7157 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3323⟩,⟨⟨Z1008,(R (R Z5031 u12 12) u76 76),Z1008,Z1008⟩,⟨Z1956,Z6486,Z1956,Z1956⟩,⟨Z2651,Z7414,Z2651,Z2651⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4056 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1371,(R Z5390 u84 84),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6784,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2843,(R (R Z7642 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u8 Z372 8),(R Z4352 u22 22),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1605,Z5818,Z1605,Z1605⟩,⟨(R u109 Z2317 109),(R Z6973 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3074 u64 64),(R (R Z7795 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z806 78),(R (R (R Z4944 u12 12) u76 76) u84 84),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u107 Z1828 107),(R Z6248 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2518 113),(R Z7299 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3463⟩,⟨⟨(R Z1146 u70 70),(R (R Z5047 u12 12) u76 76),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z1991 u70 70),Z6552,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u113 Z2713 113),Z7456,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4090 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1409,(R Z5484 u22 22),Z1409,Z1409⟩,⟨(R u43 Z2214 43),Z6823,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2872,Z7676,Z2872,Z2872⟩⟩,⟨⟨(R u78 Z503 78),Z4576,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5860 u124 124),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 Z2337 45),(R (R (R Z7021 u64 64) u70 70) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3153 u93 93),(R (R Z7831 u64 64) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R Z906 u22 22),(R (R (R (R Z4963 u12 12) u22 22) u76 76) u124 124),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1876,Z6360,Z1876,Z1876⟩,⟨(R u113 Z2552 113),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3521⟩,⟨⟨(R u87 Z1189 87),(R (R Z5205 u84 84) u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2029,(R (R Z6598 u64 64) u128 128),Z2029,Z2029⟩,⟨(R Z2759 u22 22),Z7493,(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4119 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1473 29),Z5701,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u107 Z2233 107),(R (R Z6873 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2934 113),(R (R Z7711 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4644,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5986,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7089,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z992,(R (R Z5015 u12 12) u76 76),Z992,Z992⟩,⟨(R u45 Z1899 45),Z6432,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2612 113),(R Z7386 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3613⟩,⟨⟨(R u87 Z1229 87),Z5276,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u8 Z2056 8),(R (R Z6670 u64 64) u128 128),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2781,Z7552,Z2781,Z2781⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1348 90),(R Z5353 u84 84),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2086,(R (R Z6747 u64 64) u128 128),Z2086,Z2086⟩,⟨Z2819,Z7608,Z2819,Z2819⟩⟩,⟨⟨(R u87 Z345 87),(R Z4292 u84 84),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u29 Z1573 29),Z5784,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u45 Z2299 45),(R (R Z6922 u16 16) u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3007 43),Z7769,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4929 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1779,(R Z6082 u70 70),Z1779,Z1779⟩,⟨(R u113 Z2506 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3357⟩,⟨⟨(R u87 Z1071 87),(R (R Z5035 u12 12) u76 76),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1962,Z6494,Z1962,Z1962⟩,⟨(R (R Z2676 u84 84) u124 124),Z7426,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4063 u12 12) u22 22) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1388,(R Z5401 u84 84),Z1388,Z1388⟩,⟨Z2176,Z6794,Z2176,Z2176⟩,⟨Z2850,Z7654,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z411 1),Z4474,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u87 Z1615 87),Z5830,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2323 109),(R Z6986 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3078 u64 64),(R (R Z7802 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R (R (R Z4948 u12 12) u76 76) u84 84),(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1853,Z6302,Z1853,Z1853⟩,⟨(R u49 Z2523 49),(R Z7308 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3488⟩,⟨⟨(R u87 Z1177 87),(R (R (R Z5051 u12 12) u76 76) u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z1995 u70 70),Z6564,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u113 Z2720 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3739⟩⟩,⟨⟨⟨Z139,(R (R Z4101 u12 12) u76 76),Z139,Z139⟩,⟨Z1413,(R Z5669 u124 124),Z1413,Z1413⟩,⟨(R u43 Z2219 43),(R (R Z6838 u64 64) u128 128),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2879,Z7680,Z2879,Z2879⟩⟩,⟨⟨(R u43 Z525 43),Z4588,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1656,Z5865,Z1656,Z1656⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (R Z7026 u64 64) u70 70) u128 128),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3180 u64 64),(R (R Z7836 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4993 u12 12) u76 76),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1880,Z6372,Z1880,Z1880⟩,⟨(R u113 Z2556 113),(R Z7354 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3546⟩,⟨⟨(R u87 Z1194 87),Z5248,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2043,Z6610,Z2043,Z2043⟩,⟨Z2764,(R (R Z7511 u64 64) u128 128),Z2764,Z2764⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4208,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1489 29),Z5761,(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u107 Z2237 107),(R (R Z6880 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2947,(R (R Z7726 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4688,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1742,Z5996,Z1742,Z1742⟩,⟨Z2435,Z7109,Z2435,Z2435⟩,Z3250⟩,⟨⟨Z996,(R (R Z5019 u12 12) u76 76),Z996,Z996⟩,⟨(R u109 Z1918 109),Z6452,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2626,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2626,Z2626⟩,Z3618⟩,⟨⟨(R Z1278 u26 26),(R Z5282 u124 124),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2060,Z6682,Z2060,Z2060⟩,⟨Z2786,Z7557,Z2786,Z2786⟩,Z3831⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27977 ok27977)
