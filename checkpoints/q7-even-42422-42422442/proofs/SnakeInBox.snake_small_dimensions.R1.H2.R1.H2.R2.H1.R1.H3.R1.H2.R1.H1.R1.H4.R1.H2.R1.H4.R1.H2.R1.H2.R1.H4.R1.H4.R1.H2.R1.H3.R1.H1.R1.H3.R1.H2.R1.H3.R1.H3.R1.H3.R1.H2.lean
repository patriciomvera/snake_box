import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s12806 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 1990867) (lf 3457357) (lf 1008919572671742016)) (node (lf 1225023080250834952) (lf 1013431976714698912) (lf 3892559888) (lf 846753704886501384)) (node (lf 12685058197) (lf 69826572574799) (lf 7516667932) (lf 1153051256375050252)) (node (lf 13758980235) (lf 3187075) (lf 123153758814238) (lf 114361826410534))) (node (node (lf 9463472261) (lf 974871) (lf 3440993) (lf 109959619412040)) (node (lf 10738630792) (lf 7047258181) (lf 123151745237008) (lf 846766899026231304)) (node (lf 16912982196) (lf 13724936101521842143284) (lf 1008919572671741980) (lf 103364025434132)) (node (lf 130305886822541) (lf 3457297) (lf 8456241196) (lf 12617367608))) (node (node (lf 1122439) (lf 2056403) (lf 3482023) (lf 1135030259856408672)) (node (lf 1288081172555022350) (lf 15369543845) (lf 116556688949264) (lf 7674728314962298044424)) (node (lf 125908377247941) (lf 8389615723) (lf 98959939239966) (lf 107762877497382)) (node (lf 122059751022794) (lf 3309861) (lf 918833288486420532) (lf 129754989445228))) (node (node (lf 81000834017446539126980612) (lf 16980353237) (lf 3473791) (lf 14160314406)) (node (lf 15637717129) (lf 16846266603) (lf 3892674588) (lf 846766899294666764)) (node (lf 99135164195684672269221896) (lf 141304224719037) (lf 112155286831134) (lf 1062957274937262148)) (node (lf 62127843418129) (lf 3350935) (lf 1135023662652096570) (lf 62127843418129)))) (node (node (node (lf 1597587) (lf 102762974726248130400632900) (lf 3408207) (lf 116555749425216)) (node (lf 1220629) (lf 876647) (lf 7516438544) (lf 103363219931144)) (node (lf 16443154581) (lf 62129856913489) (lf 113254932676636) (lf 12617777166)) (node (lf 59928820162573) (lf 3178761) (lf 98960341893164) (lf 17181409318))) (node (node (lf 10000375941) (lf 5973385289) (lf 3539297) (lf 1008918474234003532)) (node (lf 3959676955) (lf 7315693605) (lf 112155286831120) (lf 936823494652772360)) (node (lf 16912982196) (lf 16980549813) (lf 116556688949276) (lf 1062952876085444628)) (node (lf 8707800064226900869260) (lf 3440925) (lf 138546921832492) (lf 1044942878306795588))) (node (node (lf 2885804043) (lf 6510321749) (lf 3449251) (lf 122608164077576)) (node (lf 352291) (lf 15638257863) (lf 2953035804) (lf 1153035862943596552)) (node (lf 8412670170696942895236) (lf 16980599027) (lf 98963563118622) (lf 127554087092266)) (node (lf 44535523156041) (lf 3260711) (lf 109955995140154) (lf 44535523156041))) (node (node (lf 112159649513604) (lf 1040479) (lf 8456634435) (lf 127557509644330)) (node (lf 24741897609229) (lf 68727060930605) (lf 7516553244) (lf 103363488595980)) (node (lf 128107132035269) (lf 139104664395965) (lf 7516717086) (lf 103365099208740)) (node (lf 62128917192721) (lf 3506497) (lf 138546787516474) (lf 62128917192721)))) (node (node (node (lf 2483101701) (lf 990909030104334484) (lf 3391829) (lf 1135030259721961536)) (node (lf 14295670933) (lf 1990885) (lf 98959939239952) (lf 738678308946083848)) (node (lf 134702322458773) (lf 1657386792527921232) (lf 138546787123228) (lf 12616810510)) (node (lf 100344827939109294114947084) (lf 3326217) (lf 8456192044) (lf 127555966140458))) (node (node (lf 13221798021) (lf 761883) (lf 3211625) (lf 954876379156611150)) (node (lf 10478164980977407000588) (lf 15906709733) (lf 138546787123216) (lf 936823494652919816)) (node (lf 1614019) (lf 139104664330421) (lf 8456634396) (lf 90170691239972)) (node (lf 1695823) (lf 3359007) (lf 98963563167796) (lf 1044949475376562256))) (node (node (lf 15944059559947) (lf 6241820701) (lf 3391869) (lf 116009483894820)) (node (lf 88255274414894044026257412) (lf 1621353597059760200) (lf 109955994861596) (lf 738678309214519308)) (node (lf 13893181639) (lf 1711436586065756252) (lf 112155286781982) (lf 12617777208)) (node (lf 44535523123217) (lf 3195179) (lf 7516717114) (lf 44535523123217))) (node (node (lf 43432789811215) (lf 1843297) (lf 4295196688) (lf 116012436914256)) (node (lf 1351139264859242508) (lf 139104127639757) (lf 98963563118620) (lf 936852085981970444)) (node (lf 1044949476249747652) (lf 9335178535360133824700) (lf 954875276826345502) (lf 1044938478649671716)) (node (lf 123709085556937) (lf 3195205) (lf 109958679560256) (lf 123709085556937)))) (node (node (node (lf 4630618117) (lf 729111) (lf 3359067) (lf 138546921832512)) (node (lf 10738630792) (lf 1089999768121016514) (lf 1008905279020367888) (lf 882793497022201864)) (node (lf 172631513325594) (lf 2007157) (lf 1008918473160097820) (lf 129754989428750)) (node (lf 114912724033677) (lf 3293453) (lf 116553870213164) (lf 17181409322))) (node (node (lf 1122313) (lf 104576584825608356753915930) (lf 3309933) (lf 116556689178708)) (node (lf 1279072873654419468) (lf 15906676933) (lf 109958679560208) (lf 1062952875280138248)) (node (lf 97926681079912863791333380) (lf 1999080) (lf 116553870049310) (lf 1044925284241702948)) (node (lf 100949364644900102929465358) (lf 3522847) (lf 1008905279020466228) (lf 140751448539216))) (node (node (lf 42334217707533) (lf 15101305045) (lf 3539325) (lf 14966816928)) (node (lf 1324114368157466630) (lf 7449976939) (lf 123151745007644) (lf 882793497290637324)) (node (lf 44535120437257) (lf 141304224768189) (lf 7516667934) (lf 129754989854828)) (node (lf 62127843418185) (lf 3359035) (lf 954876376337989690) (lf 62127843418185))) (node (node (lf 44531361898505) (lf 1585320401457348688) (lf 123151744991248) (lf 17181696188)) (node (lf 64325255864357) (lf 138554371817676) (lf 112155286781980) (lf 1098981672567603212)) (node (lf 5302231115) (lf 1720444884563640414) (lf 116555749425182) (lf 140750106165284)) (node (lf 123159329734856) (lf 3424585) (lf 112157702848576) (lf 123159329734856))))) (node (node (node (node (lf 1138821) (lf 1728659) (lf 3490125) (lf 1135020364117164096)) (node (lf 1204243) (lf 1153045214564941984) (lf 4295213072) (lf 7231754255613330292744)) (node (lf 16443220149) (lf 13503521126143666995278) (lf 138546787074076) (lf 1153055654421626892)) (node (lf 15772278987) (lf 3195139) (lf 138546787516446) (lf 127555966140454))) (node (node (lf 10000343173) (lf 1728711) (lf 3473761) (lf 1135017065716875336)) (node (lf 1269787) (lf 7047258149) (lf 138546787074064) (lf 7231862342004387381256)) (node (lf 16912982196) (lf 16980549875) (lf 113257214492700) (lf 103364025466900)) (node (lf 130306960629901) (lf 3522833) (lf 1008918473160097836) (lf 134153036005432))) (node (node (lf 1646729) (lf 2056395) (lf 3506545) (lf 138546921832560)) (node (lf 1835169) (lf 7449944167) (lf 123153758814224) (lf 8560226073697495678984)) (node (lf 117111747289221) (lf 8389615675) (lf 98960341893150) (lf 129753110380582)) (node (lf 122059751022790) (lf 3326245) (lf 927840487741177908) (lf 140753327587436))) (node (node (lf 81000834017453136196747268) (lf 16980353229) (lf 3506559) (lf 14161510438)) (node (lf 1908873) (lf 15906726091) (lf 4295327772) (lf 7231862344203410636812)) (node (lf 99135754527527676485877768) (lf 141304224653501) (lf 113254932676638) (lf 1098986071956291652)) (node (lf 62128917192777) (lf 3375425) (lf 116556688949306) (lf 62128917192777)))) (node (node (node (lf 1089541) (lf 102762089264516544363790356) (lf 3440975) (lf 1135023662652096576)) (node (lf 46732801122323) (lf 106994141370981130044981282) (lf 138546786844688) (lf 936823494652575752)) (node (lf 103915996881045) (lf 62129722695761) (lf 116553870213148) (lf 107762877497358)) (node (lf 59928551661581) (lf 3211529) (lf 918833285130780716) (lf 12616925226))) (node (node (lf 11074117765) (lf 6510288969) (lf 3195235) (lf 9298167931624653324364)) (node (lf 3959644179) (lf 7852564549) (lf 113254932676624) (lf 103363220160520)) (node (lf 2621505) (lf 16443547861) (lf 123152819290140) (lf 1098981673104474132)) (node (lf 8707854109071898132620) (lf 3473693) (lf 900818886352912436) (lf 1062957276816310340))) (node (node (lf 10403029131) (lf 8389402717) (lf 3187075) (lf 1062965519932293132)) (node (lf 10773348927599370608674) (lf 1908841) (lf 98959536406556) (lf 103363488366604)) (node (lf 8412670172895966150788) (lf 16980599019) (lf 98964502642718) (lf 129753110380586)) (node (lf 62127843434573) (lf 3309863) (lf 113254932676666) (lf 62127843434573))) (node (node (lf 13691363460) (lf 778271) (lf 2013495312) (lf 14160871466)) (node (lf 59926403964965) (lf 62129722466349) (lf 8456077340) (lf 103363488710668)) (node (lf 114912455598217) (lf 9445872513900345131196) (lf 138546787123230) (lf 103365099323428)) (node (lf 114912858317001) (lf 3522881) (lf 8456634426) (lf 114912858317001)))) (node (node (node (lf 4630585349) (lf 1098999269653364884) (lf 3424597) (lf 123153758814272)) (node (lf 954862087049461892) (lf 1925351) (lf 98960341893136) (lf 87970057338888)) (node (lf 1098981675319459988) (lf 1990771) (lf 8456241180) (lf 107764756545550)) (node (lf 100344827939109294114897932) (lf 3178765) (lf 109955995140140) (lf 129754989428778))) (node (node (lf 1006706695) (lf 1007691) (lf 3309929) (lf 113258154295374)) (node (lf 1279072873654468628) (lf 15638241477) (lf 8456241168) (lf 882808890184990728)) (node (lf 1630403) (lf 9298262528114529304756) (lf 138546921832476) (lf 103365100175396)) (node (lf 61028331806735) (lf 3408159) (lf 900818886352961588) (lf 1062963873886077008))) (node (node (lf 15944059559941) (lf 8389369933) (lf 3416479) (lf 122606553661476)) (node (lf 125356406513796) (lf 1908967) (lf 112155286552604) (lf 87970325774348)) (node (lf 8486430125394151096454) (lf 1711436586065690716) (lf 113254932627486) (lf 107764757299268)) (node (lf 62128917192783) (lf 3326251) (lf 138546787123258) (lf 62128917192783))) (node (node (lf 9961593089371192508422) (lf 12986944728738600517712) (lf 109955994845200) (lf 122609506680912)) (node (lf 16241819794) (lf 139104127590605) (lf 98964502642716) (lf 1044938477039058956)) (node (lf 1044945627757707400) (lf 9445872510601273245884) (lf 112157702848542) (lf 1062952877159186468)) (node (lf 1008921229322191048) (lf 3227973) (lf 109959619084352) (lf 1008921229322191048)))) (node (node (node (lf 2483200005) (lf 679959) (lf 3318163) (lf 7600977402648716738632)) (node (lf 1310868) (lf 1876069) (lf 98964502642704) (lf 936836692550746120)) (node (lf 1414197357163397146) (lf 68727329415253) (lf 112157702848540) (lf 17181409294)) (node (lf 121510062301325) (lf 3293455) (lf 123151745286188) (lf 107764756545592))) (node (node (lf 1188959098322862084) (lf 1810635) (lf 3285391) (lf 1135023662786642004)) (node (lf 10551960965571011592206) (lf 15906676901) (lf 927853678659469328) (lf 103363220717576)) (node (lf 97926681115941660810297348) (lf 2097384) (lf 123151745122334) (lf 140748495519780)) (node (lf 100949364644900102929432590) (lf 3178789) (lf 98963563216948) (lf 1062977068025610344))) (node (node (lf 42334217805837) (lf 15101305037) (lf 3359103) (lf 129756533358700)) (node (lf 1324114368157466630) (lf 7315742795) (lf 7516438556) (lf 1044923083876270092)) (node (lf 57729259970569) (lf 139105067245805) (lf 138546787074078) (lf 17181409440)) (node (lf 44535388905489) (lf 3391803) (lf 1135020364117164090) (lf 44535388905489))) (node (node (lf 44531361882121) (lf 1585320401457315920) (lf 7516422160) (lf 140751649931332)) (node (lf 64325255864341) (lf 138554371768524) (lf 113254932627484) (lf 140750105968652)) (node (lf 99740291179273090748661770) (lf 14093884496544902529118) (lf 116556688949278) (lf 12616810534)) (node (lf 696403) (lf 3490121) (lf 1135019264605519936) (lf 696403))))) (node (node (node (node (lf 1204357) (lf 1744981) (lf 3539277) (lf 113258154016832)) (node (lf 1220755) (lf 843877) (lf 116553869934608) (lf 7674476113383164837896)) (node (lf 12148056213) (lf 62129856946281) (lf 109955995140124) (lf 90170691190798)) (node (lf 1679437) (lf 3227907) (lf 8456634398) (lf 129754989428774))) (node (node (lf 11074084997) (lf 14899888326) (lf 3490145) (lf 927853680941187148)) (node (lf 2080612379) (lf 7852630117) (lf 8456192016) (lf 7674584199774221926408)) (node (lf 2064573) (lf 16980549861) (lf 1135020364117164060) (lf 103364025581588)) (node (lf 8707854109071898132676) (lf 3375389) (lf 123152819290156) (lf 17181409336))) (node (node (lf 1006739467) (lf 2056347) (lf 3178869) (lf 116007603879944)) (node (lf 303139) (lf 7047274535) (lf 8456634384) (lf 8707800026287440527368)) (node (lf 8412670172896167502018) (lf 8523833403) (lf 918833285130780702) (lf 12617777194)) (node (lf 122059683872966) (lf 3162407) (lf 98964503134260) (lf 17181409390))) (node (node (lf 9463480452) (lf 794719) (lf 3539327) (lf 14161510442)) (node (lf 10994736873683535806474) (lf 1941613) (lf 112155286667292) (lf 1153011673955860492)) (node (lf 128107132035271) (lf 141304224522429) (lf 116553870213150) (lf 1062977066146562152)) (node (lf 53331750363153) (lf 3408193) (lf 1135030259721961530) (lf 53331750363153)))) (node (node (node (lf 872488965) (lf 102762974726248130400632852) (lf 3457359) (lf 116556688949312)) (node (lf 46732801187861) (lf 1892581) (lf 8455962640) (lf 846758102933078024)) (node (lf 134702859460773) (lf 1657386792662171728) (lf 123151745286172) (lf 103365099159566)) (node (lf 100344237589254090412032012) (lf 3227913) (lf 4295442476) (lf 107764756545578))) (node (node (lf 13221601413) (lf 761931) (lf 3228003) (lf 1135019264740130892)) (node (lf 10403070090) (lf 7852564517) (lf 123151745286160) (lf 936823494652805128)) (node (lf 565315) (lf 16443547829) (lf 123153758814236) (lf 140750106034196)) (node (lf 8707854107422429315212) (lf 3490077) (lf 918833285130829876) (lf 107764756889668))) (node (node (lf 13624254603) (lf 6510321693) (lf 3219847) (lf 140751649472524)) (node (lf 10773348923200854310916) (lf 1621357445551800420) (lf 3892559900) (lf 846758103201513484)) (node (lf 1630279) (lf 2072701) (lf 4295442462) (lf 134151156957226)) (node (lf 44535523155985) (lf 3326247) (lf 116553870213178) (lf 44535523155985))) (node (node (lf 17043571204107) (lf 1843423) (lf 2953019408) (lf 134154579509290)) (node (lf 59926403964941) (lf 68726792233005) (lf 98959939239964) (lf 140746884055052)) (node (lf 128106595131529) (lf 9445872513900345000124) (lf 8456241182) (lf 882808892064038948)) (node (lf 123709085573325) (lf 3547567) (lf 138546921832506) (lf 123709085573325)))) (node (node (node (lf 1409392645) (lf 1098995421161226388) (lf 3473749) (lf 138546787516480)) (node (lf 2080563219) (lf 1990891) (lf 900818886352863248) (lf 87970057371656)) (node (lf 171528109367348) (lf 2007283) (lf 918844280247222300) (lf 114361826410510)) (node (lf 130305886871693) (lf 3195149) (lf 112155286831148) (lf 12617367594))) (node (node (lf 2617319431) (lf 614427) (lf 3342697) (lf 1135020364251758670)) (node (lf 1279072873654468620) (lf 15638241445) (lf 918844280247222288) (lf 936852085713534984)) (node (lf 1613893) (lf 17248985321) (lf 3892674590) (lf 882795697656070180)) (node (lf 100949364644900102929465414) (lf 3473695) (lf 927840484519837748) (lf 114361826656336))) (node (node (lf 24740957921293) (lf 6241755165) (lf 3441021) (lf 14161281066)) (node (lf 161630826807302) (lf 1908965) (lf 113254932398108) (lf 87970325807116)) (node (lf 1646665) (lf 1711436585663037532) (lf 116553870163998) (lf 114361827065936)) (node (lf 62127843434513) (lf 3457325) (lf 954875276826345530) (lf 62127843434513))) (node (node (lf 9346855575561) (lf 12986944728738600517712) (lf 112155286536208) (lf 129756533588076)) (node (lf 1482805) (lf 138554371817700) (lf 4295442460) (lf 1062952875548573708)) (node (lf 1044949476249731208) (lf 1720444884832141406) (lf 954876376337989662) (lf 103365099765796)) (node (lf 114912791199944) (lf 3293509) (lf 954875276826345536) (lf 114912791199944)))) (node (node (node (lf 4630683653) (lf 974919) (lf 3375457) (lf 918844282663174216)) (node (lf 1212552) (lf 7315726437) (lf 4295442448) (lf 1044923083607834632)) (node (lf 1414197357163397146) (lf 68727329300565) (lf 1135019264605519900) (lf 87970862678036)) (node (lf 130306155323533) (lf 3375377) (lf 7516717100) (lf 114361826410552))) (node (node (lf 9740205138888510980100) (lf 2056413) (lf 3342703) (lf 1135030259722092640)) (node (lf 1288081172555055126) (lf 16443547845) (lf 112157702848528) (lf 1098981672299167752)) (node (lf 97926681115943859833552900) (lf 2056315) (lf 138546786959390) (lf 10737762342)) (node (lf 100949364644899552838074382) (lf 3195173) (lf 1135006070465888308) (lf 127555966189672))) (node (node (lf 80999653353768227677749252) (lf 16980386013) (lf 3383707) (lf 116009482928164)) (node (lf 1351817) (lf 7315742763) (lf 138546786844700) (lf 1062937482385784844)) (node (lf 57729796874249) (lf 139105067245757) (lf 8456192030) (lf 936856485370658884)) (node (lf 62128917192781) (lf 3506491) (lf 1008922871206674490) (lf 62128917192781))) (node (node (lf 1225023080250851340) (lf 141302345375905) (lf 8455946256) (lf 140753327775852)) (node (lf 64324987297813) (lf 69826572574827) (lf 116553870163996) (lf 1153029266142167052)) (node (lf 13893214411) (lf 17249050849) (lf 123152819290142) (lf 12616925222)) (node (lf 1745107) (lf 3244363) (lf 112158642372672) (lf 1745107))))) (node (node (node (node (lf 1204363) (lf 64327135043605) (lf 3359055) (lf 1008922871206674496)) (node (lf 1269907) (lf 876645) (lf 123151745007632) (lf 87970057142280)) (node (lf 16443154597) (lf 62129856946257) (lf 112155286831132) (lf 10737729550)) (node (lf 44535388872717) (lf 3252619) (lf 138546921832478) (lf 12617367590))) (node (node (lf 13221568645) (lf 6510288981) (lf 3514795) (lf 954875279644983372)) (node (lf 3959660571) (lf 7315693637) (lf 109955995140112) (lf 103363220127752)) (node (lf 16912982196) (lf 16980549845) (lf 113258154016796) (lf 936852086518841364)) (node (lf 8117504253868195217548) (lf 3391773) (lf 123153758814252) (lf 936856487249707076))) (node (node (lf 2885787659) (lf 9224371956932425629850) (lf 3252619) (lf 116011094310920)) (node (lf 319523) (lf 7449927719) (lf 138546921832464) (lf 9002947931467330224136)) (node (lf 8412634141899923931268) (lf 8255332411) (lf 927840484519739422) (lf 107762877497386)) (node (lf 1712209) (lf 3211559) (lf 1135006070600597556) (lf 140753864458356))) (node (node (lf 13691363466) (lf 778319) (lf 8456634403) (lf 116011630624810)) (node (lf 10994736881380117200906) (lf 68727060930637) (lf 123151745122332) (lf 103363488563212)) (node (lf 114912455614601) (lf 139104664527037) (lf 123151745286174) (lf 103365099175972)) (node (lf 62127843385361) (lf 3440961) (lf 123153758814266) (lf 62127843385361)))) (node (node (node (lf 1409359877) (lf 1098999269653364932) (lf 3539279) (lf 123152819290176)) (node (lf 14295408773) (lf 1925349) (lf 4295327760) (lf 7674512142180183867400)) (node (lf 134702859460757) (lf 1657386792662138960) (lf 7516717084) (lf 12616777742)) (node (lf 100344827885064449117683724) (lf 3293449) (lf 138546787074092) (lf 114361826410538))) (node (node (lf 11074183301) (lf 1007709) (lf 3178857) (lf 954876378217087054)) (node (lf 1279038238836817932) (lf 6778560549) (lf 7516717072) (lf 103363220275208)) (node (lf 614467) (lf 16443416757) (lf 138546787516444) (lf 90170691207204)) (node (lf 8707854109071898083468) (lf 3522845) (lf 927840484519788596) (lf 140750643232836))) (node (node (lf 1155085) (lf 6241820749) (lf 3375485) (lf 116008409186324)) (node (lf 10773348927598900822020) (lf 13282160193960349040712) (lf 4295213084) (lf 1153002877862707212)) (node (lf 5302198343) (lf 1711436586065756268) (lf 109955995090974) (lf 17181179946)) (node (lf 62127843434569) (lf 3162411) (lf 123151745286202) (lf 62127843434569))) (node (node (lf 17043571204103) (lf 1827023) (lf 3892543504) (lf 17181597738)) (node (lf 59926403915789) (lf 110016382146554406048989228) (lf 98960341893148) (lf 882808890453426188)) (node (lf 128107132035209) (lf 9445872513899808129212) (lf 109959619084318) (lf 936852087592583204)) (node (lf 123709085573321) (lf 3178821) (lf 927851479636181056) (lf 123709085573321)))) (node (node (node (lf 2483134469) (lf 974937) (lf 3539285) (lf 8456634432)) (node (lf 10805747849) (lf 1990851) (lf 927840484519739408) (lf 103364831543304)) (node (lf 20938432564) (lf 2056435) (lf 109959619084316) (lf 127555966140430)) (node (lf 130306155323589) (lf 3244301) (lf 113254932676652) (lf 134153036005418))) (node (node (lf 2617368583) (lf 1007643) (lf 3178861) (lf 1008922873220038740)) (node (lf 10478164980977407000588) (lf 16443613413) (lf 927851479636181008) (lf 1044938476770623496)) (node (lf 46734412161093) (lf 2097396) (lf 4295327774) (lf 936838893184614436)) (node (lf 100948774286038799349235726) (lf 3490079) (lf 954862082686713908) (lf 1098992670905106512))) (node (node (lf 42333143965709) (lf 8389369885) (lf 3506557) (lf 14966587434)) (node (lf 161635054706722) (lf 1908937) (lf 116553869934620) (lf 103364831576076)) (node (lf 57729796874309) (lf 141304224768237) (lf 123151745237022) (lf 127555966599272)) (node (lf 53331750395977) (lf 3277113) (lf 1135019264605519930) (lf 53331750395977))) (node (node (lf 44531361898509) (lf 1585320401457348696) (lf 113254932381712) (lf 17181597884)) (node (lf 31339638464533) (lf 130307833233612) (lf 109955995090972) (lf 103363489153036)) (node (lf 1663051) (lf 1720444884832075870) (lf 1008922871206674462) (lf 1098981674178215972)) (node (lf 123159329751244) (lf 3342661) (lf 1008918473160097856) (lf 123159329751244)))) (node (node (node (lf 4630814725) (lf 581655) (lf 3408225) (lf 927851481917931592)) (node (lf 1310856) (lf 7852597349) (lf 116553870163984) (lf 1062937482117349384)) (node (lf 1548468) (lf 68727329169461) (lf 112158642372636) (lf 846766899831537684)) (node (lf 121509793800333) (lf 3408145) (lf 138546787123244) (lf 129754989428792))) (node (node (lf 1188989884648439812) (lf 2056415) (lf 3457393) (lf 123153758945376)) (node (lf 1288081172555055118) (lf 16443547813) (lf 113257214492688) (lf 140750105935880)) (node (lf 117111747322053) (lf 8523849851) (lf 8456077342) (lf 12617777190)) (node (lf 999913480378728646) (lf 3227941) (lf 98964502741044) (lf 140753059151976))) (node (node (lf 81000833945388945089052676) (lf 14832804045) (lf 3408255) (lf 116011094540324)) (node (lf 1908901) (lf 7449960491) (lf 8455962652) (lf 140748226920460)) (node (lf 99135754527527676485877828) (lf 141304224719085) (lf 109955995140126) (lf 1044942876427747396)) (node (lf 53331750395921) (lf 3522875) (lf 116555749425210) (lf 53331750395921))) (node (node (lf 1225023080250851336) (lf 1153045214564942032) (lf 98959536406544) (lf 720652915320127496)) (node (lf 12685058213) (lf 69826572574823) (lf 123151745237020) (lf 8707800028486463782924)) (node (lf 15772262603) (lf 17249042656) (lf 1135030259721961502) (lf 107764756545574)) (node (lf 1728707) (lf 3342667) (lf 954876376337989696) (lf 1728707))))))
set_option maxRecDepth 524288 in
private def p12806 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2ea060c26b01810dde134837686f709a41bd41bd84ce06f20ddc267037506d613381b48373099c0dc40cf818a033a1efc3ed07bd0eb621383ac87f7109c1fd4001888e00021c6c44707190a2e226828a86e711341b943f1889a0fc21dec44d07790f86220840087ab11041ea43a188820e8211cc45d04710f6622e83d886f30f841bc43fd87c210f21fbc3e108690f5e1f083f68737106c1cd438f88360e3a1c2c43b07ad0a2e215828a8473106411c417b87fa05ea1bcc3ff02f500061c2800085f70d14054846281b7031c06d427384ca09ca05ec26b017909d61328274841f097c10742ab84d20de200ec01d0555036606480d8828b041c17d4131826205120a4c13102910a06136828084ff09b413f421183fa08420a3c131028d054e0998152838309bc0e041c584de0712408c125022503f607d80fd0ed5115618f8454901f09b412d81f10501203612b86c688a70c7c229480b88ae100e213840288ab07ec12b845490130224403c0a50165201619f825706a1200e165833888ab0d44046845490030c6419b445384ae0cc213bc26504ed11261a5834905310fe622483f8874f114c04483a70d8d0ebe1f683ae88b71174134845b06e91a3e1268345014e1a3c3ffc219042e118a3fec039013d082e0fd820a8ff70f141f247f981121fde061809a8feb0cec164c2c904490fd604680b2866302341fa42138662084a3f9c41f08a60e9c05a43a387da0e8a203c45d080d1fc601080648fdf08dc11780b28d6307f4358420f83fa083a090c1fd024110fe220843e8fdb0ca419b46b1864e1ac2109c1fd04c2084a3f5c26306dd1fa60fe821288c709a423147e7875a109c22b446388c602f21cac39502550f6e22983da8fcb07ec09b820887d70fb41f546c388c21036220840c889708d405a436d866209841b642138122084a139c22b03c609ca142c0a5067e02cc142844a8d63098410944258d86112a1d8c3e307d2117421383b1084a1ac405e458b83fa162a1dcc3ed07710e561ca845a842b07f410a47e383fa097c10947e181ee1dba3efc1fd0425083e09f820e8fbb0ac417a47db809e02d23ecc2e706a91f4e0fe820e8d93109c21246c7814e02ca362c3b10d871174360c3e302551ac610c827687eb07ec1fa46ad86860d42354c35108a3114422983e502551a96044809a8d1f09a4347444b84d2112a347c277083a1174225c3b108b6112a1b1c25706c51a2e212842707d11a1622e845a850709b4141462588a6114230fc26b015202f222ac455041a104e2248412897707ec113820d0fa61f221b1c269067e0d8c22884530766117c225c0bd04420dd21fac20d082611241d480b287a30c641a843cf86460c9414c43b7884e0eda1e2c453074d0a0e12e837d05050e5622e83e286c70cfc1a8428787620a1622e83a4819b007c066412184be04fc10840d7807a0f14225838881a30a5404380f280d300a403440cb858e035a035c2850d6a0a1c09086a500d61a14062868f0d920d8c36280ef01a20eec22583cf072901ae09086a5050a1ab403580eb0d6a1b1408f810307a2040436383c10d1e106c00d83f5000606140d082ab0d8101ae356828502421a9435480cb0d15019e15b836c8007019c001806a872b048435280c5072a1ab21e8c1210d4a031408181010d8e1a3c156801b019d0d8e1b18124850f040408f42858d62048435280f701f21a3c08486c681b30b7c30d40cb806e031414380d9050a0a2406584bb0c350a1e06283c5078e112c22683bb07a2032c143861a8213021408483148c370124072458b84b2084a25fc2d70671035e06280d689770ad41dd44b788360fd2222c42d077506560ca81a3048d018e0238062872b011c16e80e4870711341ca437387060002155c12d0556081c09e436b805e042c069423d86d608f41b9414b8262052a216c44b078906be17082e3048d048635881af0d1e048407a80fb05f61b1a1dfc3c7059b11341e84121859a1b1c09086b50d8a0afc08680d3005600c434286c10352062c2c580ed0d59048616686c70d6a04341b3812087270ad41c94321826200c4160814685f304c401882c102910b3635480c7035e1a3c06f86c3053e0b141668205040e1b040988031058205240aa82d105f210ba166c6a9059a1b0401882c1077e034a166c1af0d1e007406f86c3058a031c17c812d053e0fbc2178445027a0b34190818505ce0d340ed86c487e7031c06b43bf81fe1ad215ac44b079d06be0d7810b0d6906be01780d3056a0afc19c41a9835e08ec0d4439988360e621c3c397088e0fca18ac31501e50e0622383be81a30aa400d80d085f70afc18a80f3000a034a17cc381078a035a147c387085a0a2a0edc2f9051e0bea0e7c0c9006e03620e6c45d076107260e681db039e07640e484be839b07340e784b9039612da0e6c4bb0c3a073430f44bb83c2075430d41db83ce076c0e88624839f12ec25e81cf09691f5601a87d48faf09b40fe82248fab0b1406d47d3883e104622984108fa3094410580b1082611241d441bf84de05440be81eb037d070e13681ef02a2070a3e7c15104da07bc0df47cd84da07c412d827e88c70dd41db842708c51f2e053811885e70bc41798298860f0c2418387ba8f930994113824904ed1b8e025804d048d1a8e06280cc8d071a8c00b80110d051a8e371800d0d45) (q (ReplayFast.packedGroup 6 0x16363e1827d0f6511863ce827d0f49110e2018442861b0bac186440b840203ca0e5c30103960c32129c25308150ffe07d858c82f704bc0bd4379825e0de21b1c0a506c50f7612d8460819b0314066411182220ffa0dac301036a0dda1dbc11907ba0f6c1db845f0d9d187e36280be8437073413583430c3e02a410d8238891f123c3c746cf815219661ba8221017907fe1148330826707fc099822486ab0964108429985a60a621a7c34f045e0d52063c0c70fa90bbe177810104da1fda30dc38f00750a4e14982f68b2b09b41bf42ef8b2a196216ec2dd01c90b6616c82ee8b4311142cd426584ca04aa2cfc0350b31167601a80da8b3700dc2cc40d5885a03522ccc2c701b5138e19784e28497089c1254597843a0dd213cc7f304f1165613680c28b270fdc1e6458d81ee1dda1c3c01902720e1c02f458980221a8a25dc0170d450ace13084ba82db05b415980270291138e04887e309c608520b0c22902c114de16a833889c70ce404e8027056605b40a3445d88ba1de2247c76f01d21bc2225c48f08961ba407586e0889703b4225448f8dea1dcc074879288c7015c040446183da09fa22ec6fb08ab03a43cc444b81de1da2220c6e3089908ce053833084631b8c2208064817300a404940af815e08c405c41b5846606d2220c029005a08420a0c14102711066167803d071e10ca20ac44b0321102e173840a84ab015c12a80b488170d0c1a94405852a0bda0b0c24f026e0582200c381072d0ffe01783fb857e034a0b2c16504490f7e15d80d287a7029c12b80b487a307a413c43c3849a201a147c1370df90a161d683dc85070a3c0bd428187a6039213ac33f08a9092e1248274835300ac069414d85ce13920a0c3d70785038609b808d07fd02c612580b10506167407081410122167c094814d0b2a02c417381db0eb1063605280bc81c302c4125828301c1058610484150325053629b84e3014a168412580b104b60a040f68597091e01c44078593029e16740e383010376103c1dc80be8283026c058c0b10496123c27182850b2a015c001814d02820584109858904ba1bb419387d30e060c8407c86e48163092c24784e3050a165402b825502c205340d481c70282097429b80a503de165c0388179031a022405883a5039a101c0dbc1b70175063612a8211026a063420283af01690a160b0824b029a06a40a0821304ba0c9c3e98197023e08f20bfc6e300c905860b0808909c61664247859d029a05fc2ca805700060cec19b82d7083105fe125814104ba09fc0e384e304a214dc05281ed0b2e05fc2004161829a16742cc84e3091e05842ca800300ae1b3c27181410b3202343f6858882c3092c0a0825d04fe14dc24787cd03da164c2cb822900e205820bfc537091e073420387d082c3053c125825d04fe071c40a81bb08160fe404e803908ba0cea0a6c24b06fa0506070859f0496138c29b80a5091e16742d0833f028206a41ef81c703da1f342cb8593060201c40a781bb081e10341dc8461017608841bd4141849614dc27180a50b3e168419f859d01c2096412b848f04fa11043eb814d02820f4422b83fb075a02d4059804f011205fc108809d0b2604d401c81e7050a05820a0c24b04b2123c3ef87d3041e024404781410b26162409480d303ce114e3b787b701f21e7220cc5950b32164c09b86fd057a04c21efc59d0b3e138c231848e850b138c29b80a50ffd03862cf80e10b420c6429b84e3014a0cfc2c6842704e704641ef845881c30384044859f09c614dc14285a081c3167c27185990a6e029404e80430b2608a4229858906720384408424b8a6e16742cd841909c60934125859304e6107c1e288088497186c1258327097d106630d86b104950d46021809c8497167430d859b0b3e092c1bf84190112024404784e30b1204a440c859304e6107c1e2862510360c641a8481b8f4a0ce43e382d501f2034c3bc481985ae0cea40bc23303211066271837f0b3616742cf824b0c36205c2c98273083e189440c859508320cda40cc25f0fc60844195832f0286162409480d30e5a1e9407b8778902f166c2ce859f0496186c09084bf0b2a077420c84570d9209e2020c0410139204e03880be8357052415c81aa85b70b6c11c461b8186166c30d85930b3a16641248273083e0f1404d80891026138a40ac3010b41204e403853685330b5414c47d180e21f423ecc2c1029506de10f81b68c37166c2cc80430492089c13b841f08220274044861b04191f462d08301037606e410f823501751bfe0a881f68c370c6425f44bb864e1f4a231c59503b6000c17380570e0111761658162889b00a4032444784660dea220c59d091e16540f084e30b3a167c24785950006076c02b82e70dfd10f612e837d04fd10561f0841486a31fbc1a8443b857a051a21ac235036d10ae1598146884f095c356441b80620b040694419849a0c6419387d90b3d10061d280b28047008c0138210876305043e941a984b209fa0bfc25f027e083c0d481a7056e05fc17a433184a20cc2142c2570509099613283b087ff07ec3e843ed849212ea066c2af019909ee063861a817f09ac05f40d5818e0352133c26504f5039606480e481cf03240734139825a04e209dc12d027504f6096813c836f099c0db420d83f60832104c1fb041109e6132827886eb09a41ba40bb84d6) (ReplayFast.packedGroup 6 0x1b440178735005a1ccc3298651000601940cf817f0dc500ae017802501da04ec07f86d903021d7401580dd014100ae015810d021606920c0c0ed0db2037c3af802b021a1d8c152830b01ba1c2c34c874102ba026207fc13b00620b0407f80d2827700bc17283170ea6037406f86970eae1cfc162803502021d5421380db81b610ba093c00f007d04060cc800281330b141678593039d00be01780390142008404c802501da1b4409d8101024d05fe09283590e75049e014817f0ca604d4049812704c21f4c1ae823082ff001c0324099805e04ec04c836b02160a44202402f805e05fc06e80df0d3905fe0108691004200bc0718738805f04ec09a802501da00840c0815b02ae026c01786510ca61b4439b8029000601940cd8007040e043c0bf8126840f1f4c0808092805f042c088802f01ba19fc34d81a5800601940cd80070fa6024a0c0c2a7004a00840c08013045a0b1410381a50e09081e11682c5054e037434381a588be073a0c0c181058a0084103809e830306940c08706834b0694153802501da073c14d843107e204e40c280030da50a6e15382d0845b1a4c103c0dd0e5d069615383c70d9e0f320c0c06900421a1c06e87048277008439980dd01be1a5c3ab873f00d30b140ad8013054e1d2a012c74503021d1c153813b02aa008439882e501fe009406f80dd0e9a1d2434a873d058a10d416882070daa10c438e802b00d10606010873100620b0406980ff0e8904ee010873102761d1c160818106d61d120c0c0310582034c08381490fc60c8209dc0210e62037c3a4873d058a060414e87450d2a056c09a80ff014200bc14d82d10daa10c4034c3f10026056c09d8289040a0614049800700d1060601080dd0e610086172869f004203ac35281010e3905fe1ae836902fd008617280eb01de1b543fe8695045a008432b865b0d3e000c0328181033e1b8c09483590e9d060607580ef0daa1ff434a8003004201940c082e50d3e06941318128845b008432b865b000601940cd8007045a1b8a012c2bf07f606a40058031004a1b6c23280df07220e7c3b28743058a00d41c4c03f071210b42ce439181da1d1c3a4873d02b6196401a83d7072200fa36dc6dd0db219fc06f82a70db61b4c0ad82c50e9700d401f838b07221b3e1f883f702720bac1674317862e1b5a32dc65501d6196a34fc7df0eb1119634f80ed0d2910ce3a280e90e650a6e1b5829b057610ca22fc59305a110ce06f800d086a03b43b28761073e1d0c162803505a210c421983f1071e04e402c803c886b1d2c3a487470e7a19640ad82c50829103606f8338873f1d940ad8760862f1d640768744845b0c5c079410d821a0fea0dbc071014a015403e839d073e06dc1e2822c876b0934053827980aa09e2060c3b908ca0ed42068071060203021d9c45f07660d14367440988120ecc21a481b87d61b02408c8110495088605286c5025608841f183e50d0a0f143f783749017202c1a94817865e1f8a3fdc7e710091f6e1938336831b07340c64277874a0f14342841f06ea085c13b47bd84a21f6a1d8c32f0fd10a2615083b084f710b415a81cf051209ea341c0130d051e8e1bf8336860f1e8c18387b1060a1eca3d1c7b50f7a0c2c3e047258006098c37140fd8e4a03f43d143f584a20fd2103c00f053e056c103813b082b1fdc168440384ae015c1558457075a100c20a47d584ae1fea260c3430f95127e06187d50135121624f848509820ede1a283b6902b0b4c19d481383da0702139c34304e520460de841c86ab1f0c3bc80eb0f31008e12c802306a916862d080ce82e705cc0fc480f8d7e056c3d748098306071224bc1d3092d1b0e10185af83fa024a223c033001a01d401e4427853a0b140ae830b059d109615080c7043f04e41f883c682c7086410f8162843b0cfc0528424837b101c34280c083730e94227880d084e02242d741b7880e07340db40c1837606e410e8446817f030405f821f044208d411b81bd0d860dea32cc00d053a062c1d8c15b02710de605286c4835b093413b416d82da06b2140c37905010cae19583b0861f0754187423183fa08c2070c22901c10fae0548685039a0d1432c42bd87d610a2013c16d004e052415e833886670c7c1a742b7856e0cca155c33f06a506d6155821d03691a2e20381cd00e210d606080bf043e10d2133c1e90d16099a403c1e904cd17c640384a703d217c2403c1e503c612ba0e0c17d03811ffe1a187fb85d20d4a108c14304211fde1f88430836f01c40db47f3860214223efc0eb0e89036e21680da8fb3078c13343fd87fa0f322d7c3190b1516b62d681bf0b5d1f5e15c82b70fa51f5604483c28fa304ac3fd80b4835706ac0d347b781661dde3fd812a845b08b405a43b781520eda1f5c3eb02551d4605488128e07015405a434f85d20d3a362c6c5017908be173825700ae078405a83ab075e0f8422c822e813300e404c46a986861aa237fc0710c3d105e1f584168dfb0ae409846f587060e2a356c1e100b20bac0c840d7818e00d406b427384e61ab221dc0310fb10476064811c87bf00bc1ef4405810a03ca1aac58b08760d520c9c2910809063e0c7822d032510ae0b4842a8de30f6408c46ed86860cfc2f5417382e61bfc0ba44b9838207140a881f883af075c25c46e582b60202230c4610ea108be1a9822f102d))) (q (ReplayFast.packedGroup 6 0x10f40cf80b304a20cdc19d83190596036c046812b07c60f9434283c508221fbc030820c81b7071c09583e307ca0f9c06083c507f2036c052861f0d8a0fac05a825500ea058c2d685aa81b715042a380a703da09542a240b384a20cdc18c80b3031a15741198229103215ba059c54b014a0e4c37f80570b8607b42e0406f814e0d140c0406b83aa01aa036c01500de09441a080c306d214ec036855680df030c128806f0f92107c1e2809b06a60224363855c80df16042d38055072501b602a80a70fa101ae03e8301037a0e7200ac001002a0df40cf8337063201ac053806d068a01bc11983f5012b085c22d83a480df206c23f406d89360634246406b892206342404053811a1b1a00ac01500a30af43e4401584a2121c25080c309860ecc1d3809a8003005400080278bd2190c09583e307d6160a000c0150dda0e7c12881fb004e029c000826900a6087409587d10d520f8c1f28057063208e41e286250ae60ce40bb80510555014e11b84888003009c00084c480a30b94059400188ce11a4053825103f61614135831706f20e4c095806f00e201b404a805700a60f8c1f2800104361894149817a804f0e542f54015802a0e7c12881fb017a036c0538051014e094410285870fa21bfc30f804f00ae18d403a80770c5a07b40be87cf00d6096c01381a681b70e7c00a80bd04a217b42ad80bf0bb602943e880571026175a05ec4c70946206c245405184d20d140bf87d10256099c17e830100ae01441f183d904720a0408d4015873e036c00a80ff023a08742a8833f017a0c044098552823b03fc19f826904a207ec053817f0d521f4409582fd05fe0c0418d831d00a20f8c1ec8239023a04bc141401581b6005410e848081b70efc1cf812b07ca05b406d43bf802a1292059c25b01650afe15f819a85b7015416d87d4873f0e7c1bf833706320efc32085e502560f8c1f5857e873f0dfc19b8319073e0efe3fc83ec873f0dfc19b831904a20d741bf833706321aa42f34395843a156211bc23707650056128801486d31a941104181830204aa11bc3db098105b61e28625046d02ce1288205016602d4044804f02da02720c6c0a507ea0634198434386a602241b440158686029c09583e307ca0f641e2862502361ffc00a4391814a04ac1f283c510260e421c9c0a50fa10e4612a81d885a70b4c22186ac846f095c11b410b85d6042a1c4c0a5014e15521bbc4b903ed0dd619f831584ae1f543f3870281f71e9439680fb062a1f1a17dc3eb083a201c10c821705f506060c0811884cf01543e8426584ce029c126837504ca0dda1bac60906ea02c21bbc5790a720dd60da848486df029c381426784ce13f21a9c271093d099e24285550b9a177c052826686830af41e8432b81861d6a13cc1e904f106b620f81ac846f1c0c11b87d4857f015405741d98bea175409583e30c4e0fac2b8418f806a0b1420c4137849e0caa032c2af0b41001e0ec8137031d0016003800500c906a615f81a8862307a418842db88ae0eb40574273814e09ca16cc25f0fa506460f082e703210a4e1a082db06a50a3618282d880330a9c00c8138812703d4049423585461a8a072c28d0525011e02380e901c9035e00680d6832308d411b880b03210dae20280fc831b0e9410c818c86d31b1c2ac4285901a0a14260418187b20f8a06dc0db0632066c0c085910d52066c12b84ea8303036c18c819b03020d76228880481b70d7406d809c86bb066c044829f04ae0d7429f80a5016616441d283430de10d76044829f0336095c19f82210a6a029c36382cf850a046214fc18109d5036e071833880371fdc167400f86ba191400d865d01b60444327800f01be19843348035058a0a7c333815b07110a7e00d865d020e106a06dc35d00361974336836901be1984334829f01b60b041b5866481b719a41628645006a199c0ad80db05a10da604e835d8036037432e430d82b60c3200dc01b0cc10ab601486c28037006c07a82028037006c1dd842d07e60b1c335401b80360ab4151866d0cd20cd4337401b819e004400d86450c9e025c32a4359858e166c181c3fd060507960f281e90c390cae11487e4862f029430f40fd81fa0ffc38f80f90e55039616f859f077e039201ec00d00f600f214bc157052d0c360098424852f007c14b42ab84ae0aaa101c203081504f6157813c85bb00e434142d584be0caa169c1e106190a9611587d8827b007c09e429b814a1c0a133c6c5025608641334297855e0504066421184be0842129c2a90b110056129801480fb015403e4289878a0fd2143c345060202f2030c21706e900561a1825707a620341a98015008e01841c982dc80130a5c004813305de03ca09dc32f0275098634f8732845b13142c280710c65085612e827e840f06bc3ee41b583d20ed20d2c1d3060220420cdc19b0215067e1be87ec83370974136837d02661fb419d8337023e0b5416983cf062a11240688203035e0dba0c0c181076e13820c0c4c90a6a0d14058812b07c60f643e5417f868a02f209dc091042904360488816821714f42d480b10256042c1f140bf83aa02fa050c0a10b3d042e1f5858e81831a14203830103aa06d205fc301018201c405f40ff85ce078420140bd872a0dda050c4450b1100be05283c3050e02f2015c013051100960cc842a8043008401280ed0056) (q (ReplayFast.packedGroup 6 0x1bec00c87b903121de407784e4811b1f0c00186fb00321ee404686be8033025400c80dd0ef1006602a8271012a028c3df80030df61f0c07780c102aa027c0b580190f5d025600186fb0d7e1f0c06881550e3601d423a818b0f5e05a43df829d00ea0034223838b07061e2404a82eb031d034602a80c184e207e2051c16f03f1017605181df03c900b63bc86fb0d7e00340aa80bd00ba01ec01640bd88aa1de202ec6fb015e003402e8397071a1c6c22386fa805b1ee40b4802c8033006425b843900821f12016c7bf005a0f041cc80950e3502ee05780bb00ba0e5c1c08588817701d438d40b980f6061c1c340b782ae04e2051c0a303ba075a057c0450e35028e25e81e30969027e0c4818b0f7205ac3d7408d8312023204ac04500ea0172046c07b08e90226208813680d71fcc28940619036149a02ac0550cee19e4030825d042a04cc3f6833706760c8c19282c902ca0a64224806b030602160688246810311c4038850880c3139c28c84790006016437d405580c2076c02a87c280c3076c03087c280d707240fa87b880c30184274851b05da14ba030c06103360bac28e406185d2053202ac0550c7a042c315405580aa169417385a280af0a4414a82f4804300843ac405585d20bb4314402f8fae014a003c0070002159c017800101fd001e01780b3000e01541be80570006016c08f86fa80af10f40e3837d000207c40f6803900ae16ec24985b500e201aa02bc0a5000201842428057094d01860528001036e17fc2f78057900207fa02ac0a50002015402b8493017612c202bc0a50002015c2dd83750b79015e052800100ae182c03085d280fb021405c4057867e0c5404a40558002015425884af067e1f5422783eb0939015605e80a500020cfc18a80c10ba1001e01780b30002015c044843d038e120c2a1856500aa094404680af07520eac20983a107c210fc2b48081013e15841758007039601f42af409f83e207b42af856304520c04105815b061d022602b80010a8615ac2b2833f04ea027c10b8229089e157c342837b0ad20c0403ec1c30ac5015e01c8001025215ac12b833f00ae15a43ea8457075a026c044848300aa02dc053854c80af00042b58257090601f42b080570ad101f6000856b04b207f413682d50ad20ba416d83150112028c09080530abe079c2c6405b8002015402d84a880df1dd437b80e90f2900be05980010236184c05280010b7e01bc0178039087a0df430681c70966094405a83ab074201f4038860507ba07bc2fe80e10be500be03780010b7e029430c812904ae00bc306808d016e0ebc22c83330c2d00be000802f0c3101be0008055096500be13680a5000212cc02a802f07560ebc1ea84590c2e0ba41a7831501e203e419e806f0dd5046e000856c81ff0edc2e740bd80020edc2e940bb817a121204ac0010c12025405d40c187d606e205ec31f01771fec1fa40b3800202c204fc31f100902562dd831f0c1101be001825f046101b6196853680830a74146402d802208d200cc18b003100960168024805f095c14d40238242043c107401583660d62000c02f00020254193831900de00540118363103617a2011c3270632190c12b86a90bd500560008095005e0054193806f06320d8c05e8109017e0edc04e83510bb6204c0114015805e00040378095013e0c9c27181230b8e131c084809b013a01041a880230c4601b40f3827d08c2005406e87e0813f01bc05282570632027c25282670b21025601780010b160cdc1be808900de088400ac095002a131a04ac0a504ae1eda037c06f012a00e42c1409580de02ec2ac406f812a02cc193806e8167025419b837d00df161c037855a80db09b41ee806c812b025418c809f06ba157204fc25704e502562c58089050a1574240833f05b614d201cc37d0fb500060178001012a0df421e81c7090a027c05280390c72177c1a280b30c5e0f740ec82cf04a902ce31c85df068a01c403fc40907b6046201cc37d087a027c2428337038e00e405f83911036176201cc0a500fe18c41ee81d904aa0eac1d0803908c501fe3458071073a01fc01cc0390212027204fc37d090a15e42bd812b07c60f9406083c50aea0f740ec838904a902560008095013e178440d863a813f000404a8001043a04ac2f180b307c502562bd806f0aa900be04f800101fe046c04a86b1011200ba04ac6b1011204742c280950ab1047619383390d620acc09a8089023a025416582d70a9e08ac0f182a5083a107c2108685078a0fe43f7859702bd04761938339049a1ac4044855d0d8e0f1420f82a505ae15ba08dc0ff02361ac4044822102361ac405280890bce04ac1f183e507b20f143f7811882371604037855681ff09942bb86371036177204fc0c306fe027c06dc0e30675023e0478210805f0f0c01783c5043206b202bc057032208ba05dc1b901670f642604095849a0d1413b86c680db07f411288190fea054a029c1af05e900563bb82be80030004036843d06fa00540cf80b3066e0c6405d818d0ab2014c1a28095046502ee2a4881b0b6102ce2c285c5014a0fd41d28337039a0c641988219045202ec31081ef045901b600a806d0186094405987c9083e0f141a1809a8167030c1b4857c80db18fc2c287c9083e0f141a9405384a21564029854880c3029414483b2802b0054000806d06fa) (ReplayFast.packedGroup 6 0x241e7408584060212059c5bb000213c2058c19d013d02b6225809b81660a7a04ac5f700021462044c1d303d211da039c091065e04ec08683210045018602580ac8047008c089405b8046047a028c0f501f5008e019802300a213fc286852d10361362028c033004601cc00085cf0c260d14109860704a2029c05884ad059e0dba011c0730426008c000805b00a213f202dc0730046084c000812b07d21b243e485291036135a011c02308e213d428784cf05f6144a011c24d0162008c2a685d10182029413c4023814e093403980b10046016c05a83c5083e000c01980c30dbe1f241b083650fd20992011c24d0162022404a836f076a0f142f8841f00460182044c0b1036a02f434784b280e700cc061807281031864000853280e700cc04d810f0f4501ae29880010c2d01863e48264806700cc1388081000d00ce030806b007214a40688531087a0d34039803306760cdc18c836708fa071c136800303360164175864b02c2059428b4061811201ac21e834d00e600cc06880390a16093c28784710006066c02c82eb00c21c040f786fd051e1412054c81b0181022603580730102034419b80a906320c9c06a881b025602bc062808907c9035627b84fd026e105c09540a9887a0344136833b066e05a40b7816506ce0274156867b0cfa062c3264081833e01ae068806a80ff035428840738066141c28f84f91036134a030c50f01da1422019c033000203443e6807f00e602f4052833700c20c640918493007207fc242407f8066000406883dd0f9a01fc2e585ef014e01ac01c85ff00020cdc3f6831903fe16d203fc0d104b609fc0e38033000201fc0db80b080ff034401980010f9a02bc2a6806b007203141148001066e1fb418c82330a8501ae091806182060cda019c0d704b6034413f81c707ba1f3401984710a0a1424040806b029e06ec20783b90ea213d2019c0d107ba00cc04a847708fa0a1c237403381a20f7406b806101a2096c1ee827f038e035c01985310a46140403880a9068a01fa019c0330d81035e06883dd099e035c26d40f18a4a00043014027804e1852077c56b00021372035c06b0a1d03b60bc830105a50386000850109b6206c29840d98282033a030c00100c213ea06bc00109be133414384d481ab137440d850281a30df409240cd84b20ec2062c5650002135a060c49d000211ba05ec483000211aa057c55f00021342039c4a7000211ca017c1fd005d00f612a85fa80670754345400d8d7e00cc38d80af001900ce3c480330f7e1afc03987b902ba035c01e80030df501ce039871a80671afc38d803301be1de400887c50b36186c1e540af80f201d43dc80b90df501ce00680b90df602bc35f8075006a003406380d707960554407839b032e01cc0d881f281730674001403d830a057401a800d018e0c341e587af071e068401e86fa80bb017405c40bb8e2203a438640b7816e1a02056c005015902e63d886b502b61e9a05bc6ab01d21a82051c2f30005027e21986d68133027c34b400d81321bec3e18799001a000407680b08143026437d800d00021f0c05187788133028400680010f86026406e87790f3203ac05840998f7e0a743c4871b016e026418287c4813302643cc40b78d7e203c0ae81010f71028e07780b081431e2406f877901c61afc3e1871b0f3203ac13d83bb04a5027e36b80750e11025623d8001095d023609c80d507dd022e30780010a5501de061826080cf1aac35c80ed0d01018e3c5879f01d61daa02fc77501d61e5202ec05d0f520574359405d82ae056435b404180821eea022c6a10d7203ac355402d805a1eca00dc01b0f0901063b880eb0f2100de38680eb0e2100b63c780eb0edd006e3b380eb0ef5006616182c70f05005e16383030b3d003600c81850f8a010400b80dd0d7e00b43df878900361bec057800d061a167c3d783c7032e0e0c3dc807b00bd006e16186bf030a06740d087b90f5e203c18482a1003600aa016c0df002f1c6c3bc80450f7e1e2415180c500821f1400c8185006e166c1e3838307e2018c37d80af002e00b402f85a100ee1ee43ad81970f5e04b409e837301160172031c2a3030a06740d087b90f5e007c05b402d8f7e00640c286bf00ea00b40ae880f032e1ee2022c0450ef201043e28019030a1e243cc80e90df606740d087b90f5e019c023c2af003e00d40ac821f0b3101163bc80410032061402387bf05461e6402286fb00c6100425d4045830a06740d080450f71011e3bc804100321e643e280e30d7e1e24023859f0df60f1c0d083bd019a1eba020c7c300821e64075877900ab037c19d40418f8601543df87c5003206140208437056a1e6406c871a80c7005c031405581be1f0c02a806781c61afa02ac77905521f140508788808b0a5c3d7402d801a011422386f500bd006601680dd00061bec3bc845500321ee402a84e503be11b202ec0970e590066016805504e200640fc816703ee076c0e288090476090c03382f6805b1afc01680030df601743dc807b011a055406f87bf01ae1e2202ec019005a0aec0ed82f705c2017421d836d08350176016805504e2037c0b9402d8d7e01543bc80950f72000c37d80af00ba055401687af055e02e204ac6bf0ef2004400186fb01a200b43d782af017a02ea046c3210f5e061c0ac85148033023406e80030f86)))) (q (q (ReplayFast.packedGroup 6 0x54c0848116803b0074005815f0012053c06f8155018e056c16282a108bd0076005801d01be0024058809101520164186814c803b002c03a80a88017014405b80df0196028416280bb0152016402a805b039e0f1c1f88009028e035c0a28101003a030a004c00b001202b420d81070819002e0058003033200240548045005a01e401b400b8006066400480df02c601aa004c00b0052076c09f80af001202a40cb82b9028601ac0f3816100e6034a014c00b0012084c20d80390061005e13e803a8017002415c802905f20524098800b032e058405b806f0132005c03b80e902bd005e00b807100f602a204cc123002e0572014c009057200a40cb843b0131010605480750081026617b82e301520ddc04c827d00c900a6004809d015200a40b0409d813a044425f40bd848208fc1228104801b09fc00640098342076c0728193001102a608e80bd000202a423e40d181a217dc25481e90bf104f628d80010bf1017602e8175015d010e02180af815e04f4000851680670df43f68032815f04f400084f7027a206c057413d8abe17cc1db85c880cf050400b813c80a7091c1ad805280b7016c033406f80b601ba034c05b00d1003e02d800e808b016c022405f80b6017a031c05b00c502de02d80b6805b016c016409980b602620b1c05b060d03f602d80fc806f016c01b416180b6123a0afc05b0dcd057602d876682af016c331415580b61bca0a9c05b0df1053e02d86ee829b016c389414b80b61e6a0a3c05b0d65050602d878c827b016c3bf413b80b61e9a09cc05b0e2904de02d87ac826b016c3da413380b61aea097c05b0ded04a602d87a0824f016c3c3412580b61dd2091c05b0ed1048602d86e0823f016c3b6411b80b61a8208bc05b0d99044e02d87228217016c339410180b61a3207fc05b0e4d03b602d864681c3016c32440cb80b61ada061c05b0d79030602d87808177016c34040b380b61dba058c05b0e1d028e02d877c8143016c353409f80b61c82049c05b0f39024602d8716810f016c386407d80b61b2a03bc05b0ef501c602d86e880c3016c3cb405580b61aaa028c05b0d11013e02d86ea8047016c357401b85d20052002c00506520cdc04d801b06fa00c200dc00500360d5c19482ef0046113417880a30e49010602d80ba8063016c08d401b80360df404d805b00ed006e02d80a0800b016c00d800504c61fac018809b00b611740308677088206540438050800b016c04d801b0692117400280f2807f016c3aa402980b602dc03c80ba8037016c00d835f007e00c4229805b003601ac018835f01fa0d5c04d8041011209bc014811a808300cc04d401b80b600c4131801b06e20d24070401b80b6026c00d83350081006e02d809b007e00b400d806a807f016c04d803f04fa098402d809b007e09f4058403f80b6026c01f819d00ed00fe061803e8063016c04d807d023603b402d809b016600c403e85bf0b72124c02a8091005a066415985b7009e16d40d280710a85013e02d807d013616e402a8031092602440168199056616dc12584290746107c20882270492013c13181eb0b66024c18c833504121b94020409380b603041b8409181660b941af81a105b216dc1258423087e200c1884055816607a40f18495037e0152018c03100fb09c407f406180b619e2014c00500c200a42d7406580b6117201fc09b0077016c04f403180b60caa015c27d0185006e18580148033016c00d401580b61f0402d801501ba037c35c87bb0f0a006401a859f07960f341c783f7007600c43d582a1005500c602d801500620b0420d814b0216049c04887288077016c00a80dd0d721e1406f81850226106c02d80f50b3e0f241c281170f3d00ae0ad82d0804b0eec21680ca802f167c1e5838f05be00d401f803b03a2079c00b401580b6009435c87190056038c3d983070f0a005416f87928057016c05687190ee6000c08081850f561e7c00f82af0f0a166c2d083c701ea03dc1f8872900fa081409e402580b602b438c8773002200140018185023e009408087bb0f560a8c161815b082a00aa012c05b0f0a166c1e383bd07e2009403287ab0e520abc09e8029019e0814049411f80b61c643d981c100f206cc255800108ed019602d80250f3e1e143d580f700c902b602d80ac8217016c0aa815b028e1eaa02ec05b00b903ee02d810a81cf016c33840b580b61ee2010c05b0041022e02d8260801b016c006408583c2077c04540558166125c24c4033887a01541be8033017203ec11e405586fa0974019826d00aa039c05a80ad06b60b8c04240b5902a02d2062c5110c2203bc040868f0ba50226044800101890476241849d076e12ca08dc0c3013d01a63e187bf0f5e1e2403486be80bf017c3e041138f760c343d5410f81ae037404e410d83ba07a423a410b8ce619c40d7406180c20652044c10b01120754290410b811211e201bc0370e3102ee05d86ca820b0d5c029410381da13ba07fc0ed000e13ba07dc1a906a903b600084f30996206c27640e786fa0cda070c0f506d5035e08283de801f003c33a80eb0cbd035616f804901cd034606884ad03c2022a068c1df03ba12ba062c0c50c02075425640c583d2074c25540a38402028a035c06b01c203141db85d0818b15a400084da81830d2c1a480a381820ce2004c009014503060048298816b) (q (ReplayFast.packedGroup 4 0x7600580010ba5006606680068027002c05380a9000200f2008c027001b02a404080bf01dd002e03f80808013002c004800d01be0174008802b00410046004800d01be01a4005c00b0012003406f802c801b002c0048013003200340998137055e00440018185033a049c09a803502b20232006c0190026002c004800d005a00240a3801f055e0384076800b0006068c002802301421f741708441020203dc01280ce801b004c0058009005200340088003030a007401b80f70276030415780350b32111406740378022007407b806700220abc0ac80d8801b0064004802900ba0ac4009800b006e00e409c8003030a068c0028047001a16540ab809f017a110201cc0a900f2042c07380ff089a000c02581a3000a081a01bc13b015201e40a64029803202e40054019802601140088037002a03ac154805f00c600642d080f701f2044c08480608027002408d811f024a048c096801305be03240148015054e018c00c8035058e16641e383c9059a0a2c1c28313006e012406a837301560d1c041811907b603cc1f280f502560452014c11b0052002a016c0b900b900a601480b9016500a6043807901510076049814b0252011c051400b8052002c00e8040805301f4004814f003a0484157800b05ba057c02780290b4204ba014c0f901ee) (ReplayFast.packedGroup 3 0x6000800d000900060008010800b001400140018002043c0024001821e004c0008019000607dc0b0401986fa000403280b90169004e00c8013000600040068161006607e2009c0190002000c009816103de00c2009c0190026054415d880905ed004e0098019801a0012000c001015e02a40f3806a800300040e381bf087a02240354001838e10f405480d1010a000404a810d0279004e0018011815a003606e80088017002c00080c5004e00340e18010801b00340784011802203c41388081001602a407780a5003a0fac1d2801304b605f40f6801f0032002c000860b0f7a06aa00fc001011e182c128836f0135))) (q (ReplayFast.packedGroup 2 0x22001c00901b600041bf80090152000c035827d04b609b4138800101ba1fc4071804d0096003c04b800702c6040c0098005056e03f2007c003001e0004005806b05d201b419c80530029003e0358223001e01b40d0801d0022079c07d401d80020bd200cc00103b5004e0008056802305c40574005805e) (q (ReplayFast.packedGroup 1 0x26c002800d00d602a40f3800702c2000c01f400781360034003819d000200241bf80648013001c0ce8065000e067400b4007815a000c04540058086) (ReplayFast.packedGroup 0 0x26c000800b000601ac00c801a8007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12806 : (runProg 6 (evenMask 217) (s12806,get4 s12806 0) p12806).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h64 h72 h76 h78 h84 h87 h88 h91 h92 h96 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u83 := (R u91 (R u87 (R u84 Z967 84) 87) 91)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u88 (R u87 (R u84 Z1228 84) 87) 88)
  have u120 := (R u88 (R u87 (R u84 Z1234 84) 87) 88)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have u75 := (R u107 (R u91 (R u76 Z548 76) 91) 107)
  have u89 := (R (R (R u91 (R (R Z1410 u75 75) u83 83) 91) u92 92) u123 123)
  have u95 := (R (R (R u91 (R (R Z1411 u75 75) u83 83) 91) u92 92) u123 123)
  have u31 := (R u95 Z1572 95)
  have u93 := (R u95 (R u91 (R u87 Z1609 87) 91) 95)
  have u79 := (R u95 (R u91 (R u87 Z1615 87) 91) 95)
  have u127 := (R u95 (R u91 (R u87 Z1616 87) 91) 95)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u85 := (R u95 (R u88 (R u87 Z1176 87) 88) 95)
  have u71 := (R u95 (R u88 (R u87 Z1182 87) 88) 95)
  have u119 := (R u95 (R u88 (R u87 Z1183 87) 88) 95)
  have u25 := (R u89 Z1254 89)
  have good : Claims4 f s12806 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u109 (R u107 Z2140 107) 109),Z3675,(R Z5769 u96 96)⟩,⟨(R (R Z379 u16 16) u24 24),(R Z2483 u108 108),(R (R (R Z4773 u72 72) u79 79) u93 93),(R Z6722 u30 30)⟩,⟨(R u89 Z1339 89),Z2795,(R (R (R Z5144 u78 78) u93 93) u120 120),(R Z7033 u64 64)⟩,⟨(R u109 Z1925 109),Z3318,(R (R Z5306 u79 79) u127 127),(R (R Z7533 u30 30) u83 83)⟩⟩,⟨⟨(R u65 Z62 65),(R u43 Z2224 43),Z3760,(R (R Z5813 u120 120) u127 127)⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R u49 Z2525 49),(R (R Z4854 u72 72) u93 93),(R Z6784 u30 30)⟩,⟨(R (R (R Z1567 u86 86) u93 93) u96 96),(R Z2972 u60 60),(R Z5173 u78 78),(R (R Z7206 u30 30) u83 83)⟩,⟨Z1988,Z3395,(R (R (R Z5472 u86 86) u96 96) u127 127),(R (R (R Z7738 u30 30) u92 92) u119 119)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),(R u109 Z2323 109),Z3830,(R Z5868 u127 127)⟩,⟨(R (R Z749 u16 16) u31 31),(R u113 Z2558 113),(R (R Z4893 u72 72) u127 127),Z6863⟩,⟨Z1774,(R u45 Z3113 45),(R (R Z5236 u79 79) u93 93),(R (R Z7313 u16 16) u83 83)⟩,⟨(R (R Z2046 u71 71) u119 119),Z3495,(R Z5631 u127 127),(R (R Z7791 u30 30) u119 119)⟩⟩,⟨⟨Z270,(R u109 Z2361 109),Z3884,(R (R Z6350 u83 83) u85 85)⟩,⟨(R u84 Z1031 84),(R u113 Z2712 113),(R (R (R Z5091 u78 78) u86 86) u93 93),(R Z6937 u30 30)⟩,⟨Z1859,Z3197,(R (R Z5269 u79 79) u96 96),(R Z7379 u16 16)⟩,⟨Z2065,Z3613,(R Z5741 u93 93),Z2065⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2176,Z3682,(R (R Z5775 u96 96) u120 120)⟩,⟨Z459,(R u49 Z2495 49),(R (R (R Z4780 u72 72) u79 79) u120 120),(R (R Z6739 u30 30) u71 71)⟩,⟨(R u89 Z1343 89),Z2846,(R (R Z5150 u78 78) u96 96),(R (R (R Z7059 u16 16) u30 30) u71 71)⟩,⟨Z1959,Z3351,(R (R Z5433 u86 86) u96 96),(R (R (R Z7538 u30 30) u64 64) u83 83)⟩⟩,⟨⟨(R u65 Z66 65),(R u43 Z2244 43),Z3764,(R Z5828 u120 120)⟩,⟨(R u45 Z634 45),(R u49 Z2529 49),(R (R Z4860 u72 72) u96 96),(R Z6800 u83 83)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u96 96),(R u124 Z2985 124),(R (R Z5182 u78 78) u127 127),(R Z7261 u30 30)⟩,⟨Z1992,Z3454,(R (R Z5508 u86 86) u127 127),(R Z7777 u30 30)⟩⟩,⟨⟨(R u1 Z206 1),(R u45 Z2330 45),Z3861,(R Z5996 u30 30)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u113 Z2604 113),(R (R (R Z5058 u78 78) u79 79) u86 86),(R Z6873 u64 64)⟩,⟨Z1781,(R u109 Z3137 109),(R (R Z5243 u79 79) u120 120),(R (R Z7327 u16 16) u85 85)⟩,⟨Z2050,Z3503,(R (R Z5708 u93 93) u96 96),Z2050⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R u45 (R u43 Z2394 43) 45),(R (R Z4719 u120 120) u127 127),(R Z6430 u85 85)⟩,⟨Z1101,Z2749,(R (R (R Z5098 u78 78) u86 86) u120 120),(R (R Z6962 u30 30) u85 85)⟩,⟨Z1875,Z3203,(R (R (R Z5273 u79 79) u96 96) u120 120),(R (R Z7414 u30 30) u85 85)⟩,⟨Z2069,Z3618,(R (R Z5748 u93 93) u120 120),Z2069⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z2203 u108 108),Z3708,(R Z5781 u96 96)⟩,⟨(R u76 Z501 76),(R u113 Z2508 113),(R (R Z4827 u72 72) u93 93),(R Z6764 u16 16)⟩,⟨Z1353,(R (R Z2866 u24 24) u64 64),(R (R Z5155 u78 78) u96 96),(R (R (R Z7098 u30 30) u71 71) u85 85)⟩,⟨Z1967,Z3359,(R (R (R Z5463 u86 86) u93 93) u127 127),(R (R Z7600 u30 30) u85 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u45 Z2301 45),Z3794,(R Z5842 u127 127)⟩,⟨(R Z693 u16 16),(R u113 Z2549 113),(R (R Z4866 u72 72) u96 96),(R Z6842 u92 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z2991,(R (R (R Z5189 u78 78) u120 120) u127 127),(R (R Z7294 u16 16) u85 85)⟩,⟨Z1996,Z3460,(R (R Z5604 u93 93) u120 120),(R Z7782 u30 30)⟩⟩,⟨⟨Z249,(R u45 Z2336 45),Z3874,(R Z6234 u16 16)⟩,⟨Z908,(R (R Z2652 u20 20) u60 60),(R (R Z5064 u78 78) u79 79),(R Z6917 u16 16)⟩,⟨(R u107 Z1815 107),(R (R Z3181 u30 30) u64 64),(R (R Z5260 u79 79) u93 93),(R (R (R Z7353 u16 16) u30 30) u92 92)⟩,⟨Z2056,Z3519,(R (R (R Z5713 u93 93) u96 96) u120 120),Z2056⟩⟩,⟨⟨Z309,Z2435,(R (R (R Z4758 u72 72) u78 78) u96 96),(R Z6578 u30 30)⟩,⟨(R (R Z1121 u24 24) u30 30),Z2768,(R (R Z5123 u78 78) u120 120),(R Z7003 u30 30)⟩,⟨(R Z1884 u108 108),Z3209,(R Z5286 u79 79),(R Z7456 u30 30)⟩,⟨Z2086,Z3633,(R (R Z5757 u96 96) u120 120),Z2086⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u43 Z2214 43),Z3733,(R (R Z5788 u96 96) u127 127)⟩,⟨(R (R u76 (R Z613 u75 75) 76) u108 108),(R u113 (R Z2521 u81 81) 113),(R Z4833 u72 72),(R Z6772 u16 16)⟩,⟨(R (R (R Z1489 u25 25) u30 30) u31 31),Z2946,(R Z5167 u78 78),(R (R Z7141 u30 30) u71 71)⟩,⟨Z1982,Z3378,(R (R Z5467 u86 86) u96 96),(R (R (R Z7604 u30 30) u64 64) u85 85)⟩⟩,⟨⟨Z141,(R u45 Z2312 45),Z3816,(R (R Z5859 u120 120) u127 127)⟩,⟨(R (R Z697 u16 16) u30 30),(R u113 Z2554 113),(R (R Z4872 u72 72) u120 120),(R Z6852 u30 30)⟩,⟨Z1754,(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),(R (R Z5216 u79 79) u86 86),(R Z7302 u16 16)⟩,⟨Z2020,Z3467,(R Z5612 u96 96),(R (R Z7786 u30 30) u64 64)⟩⟩,⟨⟨Z263,(R u109 Z2356 109),Z3879,(R (R Z6260 u16 16) u30 30)⟩,⟨(R (R Z959 u20 20) u23 23),(R u49 Z2682 49),(R (R Z5068 u78 78) u79 79),(R Z6925 u16 16)⟩,⟨Z1850,Z3188,(R (R (R Z5264 u79 79) u93 93) u120 120),(R (R Z7366 u16 16) u30 30)⟩,⟨Z2061,Z3589,(R Z5732 u93 93),Z2061⟩⟩,⟨⟨Z360,(R (R Z2459 u16 16) u64 64),(R (R Z4763 u72 72) u78 78),(R (R Z6600 u30 30) u64 64)⟩,⟨Z1322,(R (R Z2784 u86 86) u120 120),(R (R Z5140 u78 78) u93 93),(R Z7007 u30 30)⟩,⟨(R u45 Z1892 45),(R (R Z3236 u31 31) u64 64),(R (R Z5299 u79 79) u120 120),(R (R Z7460 u30 30) u64 64)⟩,⟨(R (R Z2101 u72 72) u120 120),Z3654,(R (R Z5764 u96 96) u120 120),(R (R Z2101 u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 (R u107 Z2141 107) 109),Z3677,(R Z5772 u96 96)⟩,⟨Z406,(R Z2484 u108 108),(R (R (R Z4774 u72 72) u79 79) u96 96),Z6724⟩,⟨(R u89 Z1340 89),(R Z2810 u23 23),(R (R Z5146 u78 78) u93 93),(R Z7036 u64 64)⟩,⟨(R u109 Z1930 109),Z3319,(R (R Z5308 u79 79) u120 120),(R (R Z7534 u30 30) u83 83)⟩⟩,⟨⟨(R u65 Z63 65),(R u107 Z2232 107),Z3761,(R Z5816 u127 127)⟩,⟨Z618,(R u49 Z2526 49),(R (R Z4857 u72 72) u93 93),Z6786⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),(R u124 Z2973 124),(R (R Z5174 u78 78) u120 120),(R (R Z7218 u30 30) u85 85)⟩,⟨Z1989,Z3399,(R Z5483 u86 86),(R (R Z7739 u30 30) u92 92)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R u109 Z2325 109),Z3831,(R (R Z5871 u120 120) u127 127)⟩,⟨(R (R (R (R Z827 u72 72) u78 78) u79 79) u96 96),(R u49 Z2576 49),(R (R Z4897 u72 72) u127 127),Z6869⟩,⟨Z1775,(R u45 Z3115 45),(R (R Z5237 u79 79) u96 96),(R (R Z7316 u16 16) u83 83)⟩,⟨(R (R Z2047 u71 71) u119 119),Z3496,(R Z5637 u127 127),(R (R Z7793 u30 30) u64 64)⟩⟩,⟨⟨Z272,(R u109 Z2363 109),Z3885,(R (R Z6366 u30 30) u83 83)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R u113 Z2713 113),(R (R (R Z5092 u78 78) u86 86) u96 96),Z6939⟩,⟨Z1862,Z3199,(R (R Z5270 u79 79) u96 96),(R Z7381 u16 16)⟩,⟨Z2066,Z3614,(R (R Z5742 u93 93) u127 127),Z2066⟩⟩⟩,⟨⟨⟨Z35,Z2177,Z3683,(R Z5777 u96 96)⟩,⟨Z469,(R u49 Z2505 49),(R (R Z4782 u72 72) u79 79),(R Z6742 u71 71)⟩,⟨Z1350,Z2852,(R (R Z5151 u78 78) u96 96),(R (R Z7061 u16 16) u71 71)⟩,⟨Z1962,Z3352,(R Z5435 u86 86),(R (R (R Z7588 u30 30) u85 85) u92 92)⟩⟩,⟨⟨(R u65 Z67 65),(R u43 Z2247 43),Z3767,Z5830⟩,⟨(R u45 Z637 45),(R u49 Z2530 49),(R (R Z4861 u72 72) u96 96),(R (R Z6809 u30 30) u85 85)⟩,⟨(R (R (R (R (R Z1649 u16 16) u24 24) u30 30) u31 31) u64 64),(R u124 Z2986 124),(R (R Z5183 u78 78) u120 120),(R Z7263 u30 30)⟩,⟨Z1993,Z3455,(R Z5599 u93 93),(R Z7778 u30 30)⟩⟩,⟨⟨(R u65 Z225 65),(R u45 Z2332 45),Z3866,Z6086⟩,⟨(R Z905 u20 20),Z2628,(R (R Z5060 u78 78) u79 79),(R (R Z6892 u30 30) u71 71)⟩,⟨Z1782,(R u109 Z3139 109),(R (R Z5246 u79 79) u127 127),(R (R Z7328 u16 16) u85 85)⟩,⟨Z2052,Z3505,(R (R Z5710 u93 93) u96 96),Z2052⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R u45 (R u43 Z2395 43) 45),(R (R (R Z4751 u72 72) u78 78) u79 79),(R (R Z6438 u85 85) u119 119)⟩,⟨Z1102,Z2750,(R (R (R Z5101 u78 78) u86 86) u127 127),(R (R Z6992 u30 30) u92 92)⟩,⟨Z1876,Z3206,(R (R Z5275 u79 79) u96 96),(R (R Z7444 u30 30) u92 92)⟩,⟨Z2076,Z3619,(R (R (R Z5749 u93 93) u120 120) u127 127),Z2076⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z2204 u108 108),Z3710,(R (R Z5782 u96 96) u127 127)⟩,⟨(R Z510 u78 78),(R u113 Z2511 113),(R (R Z4828 u72 72) u96 96),(R (R Z6765 u16 16) u83 83)⟩,⟨(R Z1359 u92 92),Z2893,(R (R (R Z5156 u78 78) u96 96) u127 127),(R (R Z7138 u30 30) u71 71)⟩,⟨Z1969,Z3372,(R (R Z5464 u86 86) u96 96),(R (R Z7601 u30 30) u85 85)⟩⟩,⟨⟨(R u1 Z89 1),(R u45 Z2309 45),Z3799,(R (R Z5849 u120 120) u127 127)⟩,⟨(R (R Z694 u16 16) u30 30),(R u113 Z2551 113),(R (R (R Z4867 u72 72) u96 96) u127 127),(R Z6849 u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z2997,(R (R Z5192 u78 78) u127 127),(R (R Z7298 u16 16) u30 30)⟩,⟨Z2006,Z3462,(R Z5608 u96 96),(R Z7783 u30 30)⟩⟩,⟨⟨Z258,(R u45 Z2337 45),Z3875,(R Z6236 u16 16)⟩,⟨(R (R Z934 u81 81) u86 86),(R u124 (R u84 Z2663 84) 124),(R (R Z5065 u78 78) u79 79),(R (R Z6918 u16 16) u83 83)⟩,⟨Z1833,(R (R Z3182 u30 30) u64 64),(R (R Z5261 u79 79) u93 93),(R (R Z7363 u16 16) u30 30)⟩,⟨Z2057,Z3525,(R (R Z5715 u93 93) u96 96),Z2057⟩⟩,⟨⟨(R Z323 u23 23),(R Z2456 u64 64),(R (R Z4759 u72 72) u78 78),(R Z6580 u30 30)⟩,⟨(R (R u89 (R Z1305 u81 81) 89) u93 93),Z2777,(R (R Z5126 u78 78) u127 127),(R Z7004 u30 30)⟩,⟨(R Z1887 u108 108),Z3210,(R (R Z5288 u79 79) u120 120),(R Z7457 u30 30)⟩,⟨(R Z2096 u120 120),Z3635,(R (R Z5760 u96 96) u127 127),(R Z2096 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u43 Z2218 43),Z3756,Z5789⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),Z2522,(R (R Z4837 u72 72) u127 127),(R Z6773 u16 16)⟩,⟨(R (R Z1490 u30 30) u31 31),Z2952,(R (R Z5168 u78 78) u120 120),(R (R (R Z7144 u30 30) u64 64) u71 71)⟩,⟨Z1984,Z3388,(R (R Z5468 u86 86) u96 96),(R (R Z7734 u30 30) u92 92)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R u109 Z2315 109),Z3823,(R Z5862 u127 127)⟩,⟨(R Z746 u16 16),(R u113 Z2555 113),(R Z4876 u72 72),(R (R Z6853 u30 30) u119 119)⟩,⟨Z1755,(R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124),(R (R Z5217 u79 79) u86 86),(R (R Z7306 u16 16) u64 64)⟩,⟨Z2021,Z3488,(R (R Z5613 u96 96) u120 120),(R Z7787 u30 30)⟩⟩,⟨⟨Z267,(R u109 Z2357 109),Z3880,(R Z6278 u16 16)⟩,⟨(R (R Z960 u20 20) u27 27),(R u49 Z2687 49),(R (R (R Z5069 u78 78) u79 79) u120 120),(R Z6927 u16 16)⟩,⟨Z1853,Z3189,(R (R Z5266 u79 79) u93 93),(R (R (R Z7369 u16 16) u30 30) u64 64)⟩,⟨Z2062,Z3591,(R Z5736 u93 93),Z2062⟩⟩,⟨⟨Z366,(R (R Z2460 u16 16) u64 64),(R (R (R Z4764 u72 72) u78 78) u120 120),(R Z6650 u64 64)⟩,⟨Z1323,(R (R Z2786 u86 86) u120 120),(R (R Z5141 u78 78) u93 93),(R (R Z7008 u30 30) u64 64)⟩,⟨Z1913,(R Z3237 u31 31),(R (R Z5302 u79 79) u127 127),(R (R (R Z7492 u30 30) u83 83) u85 85)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z3658,(R Z5766 u96 96),(R u45 (R u43 Z2103 43) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2155,Z3679,(R (R Z5773 u96 96) u127 127)⟩,⟨(R u89 (R u65 Z440 65) 89),(R u49 Z2490 49),(R (R Z4778 u72 72) u79 79),Z6725⟩,⟨(R u89 Z1341 89),Z2841,(R (R Z5148 u78 78) u96 96),(R (R Z7053 u16 16) u71 71)⟩,⟨Z1943,Z3321,(R (R (R Z5309 u79 79) u120 120) u127 127),(R (R Z7535 u30 30) u83 83)⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123),Z3762,(R Z5819 u120 120)⟩,⟨(R u45 Z622 45),(R u49 Z2527 49),(R (R (R Z4858 u72 72) u93 93) u127 127),Z6787⟩,⟨(R (R (R (R Z1569 u78 78) u86 86) u93 93) u96 96),(R u124 Z2983 124),(R Z5176 u78 78),(R (R Z7248 u30 30) u92 92)⟩,⟨Z1990,Z3451,(R (R Z5499 u86 86) u120 120),(R (R (R Z7740 u30 30) u64 64) u92 92)⟩⟩,⟨⟨(R u1 Z195 1),(R u109 Z2327 109),Z3842,(R Z5978 u85 85)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u49 Z2579 49),(R (R (R Z4900 u72 72) u120 120) u127 127),Z6870⟩,⟨Z1778,(R u45 Z3121 45),(R Z5239 u79 79),(R (R (R Z7323 u16 16) u30 30) u85 85)⟩,⟨(R (R Z2048 u71 71) u119 119),Z3498,(R (R Z5649 u120 120) u127 127),(R (R (R Z7795 u30 30) u64 64) u119 119)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R u45 (R u43 Z2383 43) 45),Z3886,(R (R Z6414 u30 30) u85 85)⟩,⟨(R Z1065 u23 23),Z2734,(R (R Z5094 u78 78) u86 86),(R Z6945 u64 64)⟩,⟨Z1869,Z3200,(R (R Z5271 u79 79) u96 96),(R Z7388 u16 16)⟩,⟨Z2067,Z3615,(R Z5745 u93 93),Z2067⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2178,Z3684,(R (R Z5778 u96 96) u127 127)⟩,⟨Z478,(R u113 Z2506 113),(R (R (R Z4783 u72 72) u79 79) u127 127),(R Z6755 u30 30)⟩,⟨Z1351,(R (R Z2864 u24 24) u64 64),(R (R Z5152 u78 78) u96 96),(R (R Z7073 u30 30) u71 71)⟩,⟨Z1965,Z3353,(R (R (R Z5454 u86 86) u93 93) u96 96),(R (R Z7598 u30 30) u85 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u45 Z2299 45),Z3769,(R Z5837 u127 127)⟩,⟨(R (R (R Z665 u78 78) u79 79) u93 93),(R u49 Z2531 49),(R (R Z4863 u72 72) u96 96),(R Z6812 u85 85)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R u124 Z2987 124),(R (R Z5186 u78 78) u127 127),(R (R Z7264 u30 30) u64 64)⟩,⟨Z1994,Z3456,(R Z5600 u93 93),(R (R Z7779 u30 30) u119 119)⟩⟩,⟨⟨(R u65 Z227 65),(R u45 Z2333 45),Z3868,(R Z6098 u64 64)⟩,⟨(R Z906 u20 20),(R (R Z2650 u20 20) u60 60),(R (R (R Z5062 u78 78) u79 79) u93 93),(R Z6908 u30 30)⟩,⟨Z1784,Z3158,(R (R (R Z5258 u79 79) u93 93) u96 96),(R (R Z7330 u16 16) u85 85)⟩,⟨Z2053,Z3506,(R (R Z5711 u93 93) u96 96),Z2053⟩⟩,⟨⟨Z302,(R u109 (R u107 Z2409 107) 109),(R (R (R Z4753 u72 72) u78 78) u86 86),(R Z6442 u85 85)⟩,⟨Z1105,Z2754,(R (R Z5116 u78 78) u93 93),(R (R Z7000 u64 64) u92 92)⟩,⟨Z1879,Z3207,(R (R (R Z5276 u79 79) u96 96) u127 127),(R Z7454 u30 30)⟩,⟨Z2077,Z3620,(R (R Z5752 u93 93) u127 127),Z2077⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z2205 u108 108),Z3712,(R (R Z5784 u96 96) u120 120)⟩,⟨(R u43 Z525 43),(R u113 Z2515 113),(R Z4829 u72 72),(R (R Z6766 u16 16) u85 85)⟩,⟨(R (R (R Z1434 u12 12) u20 20) u27 27),(R u113 (R u89 Z2928 89) 113),(R Z5157 u78 78),(R (R Z7139 u30 30) u71 71)⟩,⟨Z1979,Z3373,(R (R Z5465 u86 86) u96 96),(R (R (R Z7602 u30 30) u85 85) u119 119)⟩⟩,⟨⟨(R u1 Z91 1),(R u45 Z2310 45),Z3800,(R Z5852 u127 127)⟩,⟨(R (R Z695 u16 16) u30 30),(R u113 Z2552 113),(R Z4868 u72 72),(R Z6850 u30 30)⟩,⟨Z1731,(R u124 Z3089 124),(R (R (R Z5211 u79 79) u86 86) u93 93),(R Z7300 u16 16)⟩,⟨Z2017,Z3464,(R Z5610 u96 96),(R (R Z7784 u30 30) u119 119)⟩⟩,⟨⟨Z261,(R u45 Z2338 45),Z3876,(R (R Z6242 u16 16) u85 85)⟩,⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R u124 (R u84 Z2669 84) 124),(R (R Z5066 u78 78) u79 79),(R (R Z6919 u16 16) u85 85)⟩,⟨Z1837,(R (R Z3184 u30 30) u64 64),(R (R Z5262 u79 79) u93 93),(R (R Z7364 u16 16) u30 30)⟩,⟨Z2059,Z3531,(R Z5726 u93 93),Z2059⟩⟩,⟨⟨Z354,(R Z2457 u16 16),(R (R Z4760 u72 72) u78 78),(R Z6586 u30 30)⟩,⟨Z1307,(R (R Z2782 u86 86) u120 120),(R (R (R Z5138 u78 78) u93 93) u96 96),(R Z7005 u30 30)⟩,⟨(R Z1889 u108 108),(R (R Z3234 u31 31) u64 64),(R Z5292 u79 79),(R (R Z7458 u30 30) u119 119)⟩,⟨(R (R Z2098 u72 72) u120 120),Z3639,(R Z5762 u96 96),(R (R Z2098 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u43 Z2222 43),Z3758,(R Z5792 u120 120)⟩,⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R u49 Z2523 49),(R (R (R Z4849 u72 72) u93 93) u96 96),(R Z6774 u16 16)⟩,⟨(R (R Z1492 u25 25) u31 31),Z2963,(R Z5170 u78 78),(R (R Z7175 u16 16) u85 85)⟩,⟨Z1985,Z3392,(R (R (R Z5469 u86 86) u96 96) u120 120),(R (R Z7735 u30 30) u92 92)⟩⟩,⟨⟨(R Z164 u20 20),(R u109 Z2316 109),Z3825,(R Z5864 u120 120)⟩,⟨(R (R Z747 u16 16) u31 31),(R u113 Z2556 113),(R (R Z4879 u72 72) u120 120),(R Z6854 u30 30)⟩,⟨Z1756,Z3105,(R (R Z5220 u79 79) u86 86),(R (R (R Z7307 u16 16) u83 83) u85 85)⟩,⟨Z2022,Z3489,(R Z5615 u96 96),(R (R Z7788 u30 30) u119 119)⟩⟩,⟨⟨Z268,(R u109 Z2358 109),Z3881,(R Z6298 u85 85)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R u49 Z2688 49),(R (R Z5071 u78 78) u79 79),(R Z6928 u16 16)⟩,⟨Z1856,Z3191,(R (R (R Z5267 u79 79) u93 93) u127 127),(R Z7377 u16 16)⟩,⟨Z2063,Z3595,(R Z5738 u93 93),Z2063⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z2481,(R (R (R Z4767 u72 72) u78 78) u127 127),(R Z6698 u64 64)⟩,⟨Z1327,Z2789,(R (R Z5142 u78 78) u93 93),(R Z7021 u64 64)⟩,⟨(R u109 Z1918 109),(R u124 Z3302 124),(R (R Z5303 u79 79) u120 120),(R (R (R Z7522 u30 30) u83 83) u92 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z3665,(R (R Z5767 u96 96) u127 127),(R u109 (R u107 Z2129 107) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2175,Z3680,(R Z5774 u96 96)⟩,⟨(R u89 (R u65 Z449 65) 89),(R u49 Z2491 49),(R (R Z4779 u72 72) u79 79),(R (R Z6732 u16 16) u71 71)⟩,⟨(R u89 Z1342 89),Z2843,(R (R Z5149 u78 78) u96 96),(R (R (R Z7054 u16 16) u71 71) u83 83)⟩,⟨Z1956,Z3322,(R (R Z5312 u79 79) u127 127),(R (R (R Z7536 u30 30) u83 83) u119 119)⟩⟩,⟨⟨(R u65 Z65 65),(R u43 Z2243 43),Z3763,(R Z5827 u127 127)⟩,⟨(R u45 Z628 45),(R u49 Z2528 49),(R (R Z4859 u72 72) u96 96),(R (R Z6797 u30 30) u83 83)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R u124 Z2984 124),(R (R Z5177 u78 78) u127 127),(R Z7259 u30 30)⟩,⟨Z1991,Z3452,(R (R Z5502 u86 86) u127 127),(R Z7776 u30 30)⟩⟩,⟨⟨(R u1 Z200 1),(R u109 Z2328 109),Z3854,(R Z5994 u30 30)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u49 Z2588 49),(R (R Z4903 u72 72) u127 127),Z6872⟩,⟨Z1780,(R u45 Z3124 45),(R Z5240 u79 79),(R (R Z7325 u16 16) u85 85)⟩,⟨Z2049,Z3500,(R Z5652 u127 127),(R (R Z7796 u30 30) u64 64)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R u45 (R u43 Z2393 43) 45),(R (R Z4717 u120 120) u127 127),(R Z6422 u85 85)⟩,⟨(R Z1068 u23 23),Z2748,(R (R Z5097 u78 78) u86 86),(R (R Z6950 u30 30) u83 83)⟩,⟨Z1870,Z3202,(R (R Z5272 u79 79) u96 96),(R (R Z7402 u30 30) u83 83)⟩,⟨Z2068,Z3616,(R (R Z5746 u93 93) u127 127),Z2068⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z2202 u108 108),Z3688,(R (R Z5779 u96 96) u120 120)⟩,⟨(R u76 Z500 76),(R u113 Z2507 113),(R (R (R Z4803 u72 72) u86 86) u96 96),Z6758⟩,⟨Z1352,(R (R Z2865 u24 24) u64 64),(R (R (R Z5153 u78 78) u96 96) u120 120),(R (R (R Z7086 u30 30) u71 71) u83 83)⟩,⟨Z1966,Z3357,(R (R Z5462 u86 86) u93 93),(R (R Z7599 u30 30) u85 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u45 Z2300 45),Z3793,(R Z5839 u120 120)⟩,⟨(R (R Z692 u16 16) u30 30),(R u49 Z2532 49),(R (R (R Z4864 u72 72) u96 96) u120 120),(R (R Z6839 u30 30) u92 92)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R u124 Z2988 124),(R (R Z5188 u78 78) u120 120),(R (R Z7293 u16 16) u83 83)⟩,⟨Z1995,Z3458,(R Z5601 u93 93),(R (R Z7781 u30 30) u64 64)⟩⟩,⟨⟨Z247,(R u45 Z2334 45),Z3873,(R Z6182 u85 85)⟩,⟨(R Z907 u20 20),(R Z2651 u20 20),(R (R (R Z5063 u78 78) u79 79) u96 96),(R Z6916 u64 64)⟩,⟨(R u43 Z1789 43),(R (R Z3180 u30 30) u64 64),(R (R Z5259 u79 79) u93 93),(R (R (R Z7331 u16 16) u64 64) u85 85)⟩,⟨Z2055,Z3517,(R (R Z5712 u93 93) u96 96),Z2055⟩⟩,⟨⟨Z305,(R u109 (R u107 Z2419 107) 109),(R (R (R Z4757 u72 72) u78 78) u93 93),(R (R Z6446 u64 64) u85 85)⟩,⟨Z1114,Z2757,(R (R Z5117 u78 78) u96 96),(R Z7002 u30 30)⟩,⟨Z1882,Z3208,(R (R Z5284 u79 79) u127 127),(R Z7455 u30 30)⟩,⟨Z2080,Z3632,(R Z5754 u96 96),Z2080⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u43 Z2213 43),Z3715,(R (R (R Z5785 u96 96) u120 120) u127 127)⟩,⟨(R u76 Z602 76),(R u113 Z2518 113),(R Z4831 u72 72),(R (R Z6770 u16 16) u30 30)⟩,⟨(R (R (R (R Z1437 u12 12) u20 20) u27 27) u60 60),(R u113 (R u89 Z2937 89) 113),(R (R Z5164 u78 78) u127 127),(R (R Z7140 u30 30) u71 71)⟩,⟨Z1981,Z3375,(R (R Z5466 u86 86) u96 96),(R (R Z7603 u30 30) u85 85)⟩⟩,⟨⟨(R u1 Z100 1),(R u45 Z2311 45),Z3810,(R Z5856 u127 127)⟩,⟨(R Z696 u30 30),(R u113 Z2553 113),(R Z4869 u72 72),(R Z6851 u30 30)⟩,⟨Z1742,(R u124 (R (R (R Z3101 u92 92) u108 108) u123 123) 124),(R (R (R Z5212 u79 79) u86 86) u96 96),(R Z7301 u16 16)⟩,⟨Z2018,Z3465,(R Z5611 u96 96),(R Z7785 u30 30)⟩⟩,⟨⟨Z262,(R u45 Z2339 45),Z3878,(R (R Z6244 u16 16) u85 85)⟩,⟨(R (R (R Z958 u20 20) u23 23) u27 27),(R u124 (R u84 Z2674 84) 124),(R (R Z5067 u78 78) u79 79),(R (R Z6923 u16 16) u30 30)⟩,⟨Z1849,Z3186,(R (R Z5263 u79 79) u93 93),(R (R Z7365 u16 16) u30 30)⟩,⟨Z2060,Z3585,(R Z5730 u93 93),Z2060⟩⟩,⟨⟨Z357,(R (R Z2458 u16 16) u64 64),(R (R Z4761 u72 72) u78 78),(R (R Z6598 u30 30) u64 64)⟩,⟨Z1321,(R (R Z2783 u86 86) u120 120),(R (R Z5139 u78 78) u93 93),(R (R Z7006 u30 30) u119 119)⟩,⟨Z1890,(R (R Z3235 u31 31) u64 64),(R Z5298 u79 79),(R Z7459 u30 30)⟩,⟨(R (R Z2099 u72 72) u120 120),Z3641,(R Z5763 u96 96),(R (R Z2099 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u43 Z2223 43),Z3759,(R Z5798 u120 120)⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R u49 Z2524 49),(R (R Z4853 u72 72) u93 93),(R Z6775 u16 16)⟩,⟨(R (R (R (R Z1566 u78 78) u86 86) u93 93) u96 96),Z2965,(R (R Z5171 u78 78) u127 127),(R Z7193 u30 30)⟩,⟨Z1987,Z3393,(R (R Z5471 u86 86) u96 96),(R (R Z7737 u30 30) u92 92)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R u109 Z2320 109),Z3829,(R (R Z5865 u120 120) u127 127)⟩,⟨(R (R Z748 u16 16) u31 31),(R u113 Z2557 113),(R (R Z4885 u72 72) u120 120),(R (R Z6855 u30 30) u64 64)⟩,⟨Z1768,(R u45 Z3108 45),(R (R (R Z5221 u79 79) u86 86) u127 127),(R (R (R Z7311 u16 16) u30 30) u83 83)⟩,⟨(R Z2044 u71 71),Z3491,(R (R Z5616 u96 96) u127 127),(R (R Z7790 u30 30) u64 64)⟩⟩,⟨⟨Z269,(R u109 Z2360 109),Z3882,(R Z6314 u30 30)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R u49 Z2694 49),(R (R (R Z5072 u78 78) u79 79) u127 127),(R (R Z6931 u16 16) u64 64)⟩,⟨Z1858,Z3195,(R (R Z5268 u79 79) u96 96),(R Z7378 u16 16)⟩,⟨Z2064,Z3596,(R (R Z5739 u93 93) u120 120),Z2064⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z2482 u108 108),(R (R Z4771 u72 72) u79 79),(R Z6715 u16 16)⟩,⟨(R u89 Z1338 89),Z2792,(R (R Z5143 u78 78) u93 93),Z7023⟩,⟨(R u109 Z1924 109),(R (R (R Z3314 u96 96) u120 120) u127 127),(R Z5305 u79 79),(R (R Z7532 u30 30) u83 83)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z3670,(R Z5768 u96 96),(R u109 (R u107 Z2139 107) 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12806 ok12806)
