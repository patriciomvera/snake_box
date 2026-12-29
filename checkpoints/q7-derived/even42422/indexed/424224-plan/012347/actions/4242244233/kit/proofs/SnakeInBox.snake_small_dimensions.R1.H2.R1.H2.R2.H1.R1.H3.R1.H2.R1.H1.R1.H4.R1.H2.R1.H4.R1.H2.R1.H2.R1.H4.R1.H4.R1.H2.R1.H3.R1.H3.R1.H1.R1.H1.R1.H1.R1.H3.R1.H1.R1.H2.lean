import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s29965 : Store4 := (node (node (node (node (node (node (lf 4650039322884967428) (lf 34560932545) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 7661177353) (lf 17475986537496) (lf 7661177353) (lf 7661177353)) (node (lf 10890807817) (lf 35694088) (lf 10890807817) (lf 10890807817)) (node (lf 27577895) (lf 17617732009002) (lf 27577895) (lf 27577895))) (node (node (lf 3938827) (lf 222127) (lf 3938827) (lf 3938827)) (node (lf 91699) (lf 14183076237336) (lf 91699) (lf 91699)) (node (lf 6020121941324106766) (lf 8174200038640648) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34019333837) (lf 34421659704) (lf 34019333837) (lf 34019333837))) (node (node (lf 10876099081) (lf 205173) (lf 10876099081) (lf 10876099081)) (node (lf 16929599868054) (lf 14177443814430) (lf 16929599868054) (lf 16929599868054)) (node (lf 32941386389) (lf 37253134) (lf 32941386389) (lf 32941386389)) (lf 30729779)) (node (node (lf 25677346447) (lf 32263430240) (lf 25677346447) (lf 25677346447)) (node (lf 8470158879) (lf 8738942876680246) (lf 8470158879) (lf 8470158879)) (node (lf 108187) (lf 25544391716) (lf 108187) (lf 108187)) (lf 34559356649))) (node (node (node (lf 9705989) (lf 209815) (lf 9705989) (lf 9705989)) (node (lf 7931188747) (lf 14591904996376) (lf 7931188747) (lf 7931188747)) (node (lf 8177645701663880) (lf 16797525927972) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 16270021221) (lf 54566972) (lf 16270021221) (lf 16270021221))) (node (node (lf 20193805) (lf 213327) (lf 20193805) (lf 20193805)) (node (lf 7664330261) (lf 16520352668696) (lf 7664330261) (lf 7664330261)) (node (lf 13040393805) (lf 14311925774344) (lf 13040393805) (lf 13040393805)) (node (lf 6597710796861000750) (lf 17623375990852) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 40709779) (lf 221565) (lf 40709779) (lf 40709779)) (node (lf 16255314457) (lf 13216713310248) (lf 16255314457) (lf 16255314457)) (node (lf 111315) (lf 8596276678510612) (lf 111315) (lf 111315)) (lf 16807930421)) (node (node (lf 49689) (lf 16512031141904) (lf 49689) (lf 49689)) (node (lf 17480567057566) (lf 33317503034) (lf 17480567057566) (lf 17480567057566)) (node (lf 58043085) (lf 15964957603876) (lf 58043085) (lf 58043085)) (lf 32298555))) (node (node (node (lf 3936775) (lf 220445) (lf 3936775) (lf 3936775)) (node (lf 28604941) (lf 17341499861016) (lf 28604941) (lf 28604941)) (node (lf 14649952781) (lf 61980268) (lf 14649952781) (lf 14649952781)) (node (lf 33481411241) (lf 31736256616) (lf 33481411241) (lf 33481411241))) (node (node (lf 10615528971) (lf 214359) (lf 10615528971) (lf 10615528971)) (node (lf 15719492117) (lf 17350626701336) (lf 15719492117) (lf 15719492117)) (node (lf 13040390673) (lf 22853735436) (lf 13040390673) (lf 13040390673)) (lf 34288291535)) (node (node (lf 28501420676) (lf 26220194840) (lf 28501420676) (lf 28501420676)) (node (lf 16794286651) (lf 13217518616622) (lf 16794286651) (lf 16794286651)) (node (lf 25473621) (lf 31714236436) (lf 25473621) (lf 25473621)) (lf 34021427893)) (node (node (lf 24203315844) (lf 11976541494288) (lf 24203315844) (lf 24203315844)) (node (lf 102083) (lf 17068231540800) (lf 102083) (lf 102083)) (node (lf 52803) (lf 15965226037286) (lf 52803) (lf 52803)) (lf 34023009005))) (node (node (node (lf 9804456457) (lf 219445) (lf 9804456457) (lf 9804456457)) (node (lf 10633247847109646) (lf 27669328920) (lf 10633247847109646) (lf 10633247847109646)) (node (lf 31864494733) (lf 5216926054750216) (lf 31864494733) (lf 31864494733)) (node (lf 62248651) (lf 16379155085362) (lf 62248651) (lf 62248651))) (node (node (lf 27824823943) (lf 201065) (lf 27824823943) (lf 27824823943)) (node (lf 93751) (lf 13215362741278) (lf 93751) (lf 93751)) (node (lf 16520780028104) (lf 14312462645260) (lf 16520780028104) (lf 16520780028104)) (lf 25303962931280)) (node (node (lf 14955017) (lf 13426109218846) (lf 14955017) (lf 14955017)) (node (lf 8740697655) (lf 17341499864116) (lf 8740697655) (lf 8740697655)) (node (lf 47643) (lf 8386957150813204) (lf 47643) (lf 47643)) (lf 65400503)) (node (node (lf 31048683143) (lf 17336668045328) (lf 31048683143) (lf 31048683143)) (node (lf 7473132551373956) (lf 17482160586828) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 27576901) (lf 31183130666) (lf 27576901) (lf 27576901)) (lf 6885977045520137278)))) (node (node (node (node (lf 99973) (lf 34560406257) (lf 99973) (lf 99973)) (node (lf 10421728490834952) (lf 13216704909336) (lf 10421728490834952) (lf 10421728490834952)) (node (lf 5911824443228325896) (lf 55384076) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62771943) (lf 46692402) (lf 62771943) (lf 62771943))) (node (node (lf 44898955) (lf 209221) (lf 44898955) (lf 44898955)) (node (lf 5516420680164066322) (lf 17069305270296) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 32132931215) (lf 35680264) (lf 32132931215) (lf 32132931215)) (node (lf 34019330765) (lf 16380765699132) (lf 34019330765) (lf 34019330765))) (node (node (lf 19498866824) (lf 214393) (lf 19498866824) (lf 19498866824)) (node (lf 7664855593) (lf 17338547093534) (lf 7664855593) (lf 7664855593)) (node (lf 8600134121530516) (lf 31712663566) (lf 8600134121530516) (lf 8600134121530516)) (lf 65924851)) (node (node (lf 15281266961550) (lf 10877012553744) (lf 15281266961550) (lf 15281266961550)) (node (lf 25954184879) (lf 14592981903414) (lf 25954184879) (lf 25954184879)) (node (lf 8811378329097370) (lf 31718430756) (lf 8811378329097370) (lf 8811378329097370)) (lf 34559349465))) (node (node (node (lf 37032581) (lf 206089) (lf 37032581) (lf 37032581)) (node (lf 31452649098) (lf 17340694551576) (lf 31452649098) (lf 31452649098)) (node (lf 5948486421909898250) (lf 55399466) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 16267907625) (lf 64022588) (lf 16267907625) (lf 16267907625))) (node (node (lf 27552717451) (lf 201041) (lf 27552717451) (lf 27552717451)) (node (lf 15719492147) (lf 28479367192) (lf 15719492147) (lf 15719492147)) (node (lf 15187877449) (lf 8319473013542920) (lf 15187877449) (lf 15187877449)) (lf 34288819947)) (node (node (lf 13906453) (lf 215423) (lf 13906453) (lf 13906453)) (node (lf 16255308313) (lf 14591102855208) (lf 16255308313) (lf 16255308313)) (node (lf 111255) (lf 8174201649253396) (lf 111255) (lf 111255)) (lf 33484564181)) (node (node (lf 25440785) (lf 5921851526102032) (lf 25440785) (lf 25440785)) (node (lf 17071677) (lf 7191381591232576) (lf 17071677) (lf 17071677)) (node (lf 49759) (lf 22860551206) (lf 49759) (lf 49759)) (lf 66975475))) (node (node (node (lf 18619911) (lf 207143) (lf 18619911) (lf 18619911)) (node (lf 89647) (lf 13768341875736) (lf 89647) (lf 89647)) (node (lf 5984586549879670796) (lf 64077428) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 32407655081) (lf 32811051116) (lf 32407655081) (lf 32407655081))) (node (node (lf 21378702987) (lf 212315) (lf 21378702987) (lf 21378702987)) (node (lf 5552520258378024980) (lf 11566103679006) (lf 5552520258378024980) (lf 5552520258378024980)) (node (lf 6056785156821784592) (lf 36730892) (lf 6056785156821784592) (lf 6056785156821784592)) (lf 8953355324476590)) (node (node (lf 14433815) (lf 26222821400) (lf 14433815) (lf 14433815)) (node (lf 31291) (lf 14179591298094) (lf 31291) (lf 31291)) (node (lf 25473609) (lf 6697282644239380) (lf 25473609) (lf 25473609)) (lf 8883537143515316)) (node (node (lf 30648912516) (lf 7050087903559696) (lf 30648912516) (lf 30648912516)) (node (lf 5840188786643076100) (lf 14045642004552) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 120549) (lf 14315952306214) (lf 120549) (lf 120549)) (lf 34021432029))) (node (node (node (lf 4758336132710927364) (lf 220471) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 32123999911) (lf 33317483544) (lf 32123999911) (lf 32123999911)) (node (lf 31867640461) (lf 9776435043336) (lf 31867640461) (lf 31867640461)) (node (lf 62772907) (lf 17623371272242) (lf 62772907) (lf 62772907))) (node (node (lf 7259957204161670) (lf 207213) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 7395364375) (lf 17475986551838) (lf 7395364375) (lf 7395364375)) (node (lf 43603) (lf 34396469260) (lf 43603) (lf 43603)) (lf 32409246417)) (node (node (lf 30235) (lf 26216546344) (lf 30235) (lf 30235)) (node (lf 8740695599) (lf 8879680097648692) (lf 8740695599) (lf 8740695599)) (node (lf 38427) (lf 8319474624155668) (lf 38427) (lf 38427)) (lf 66973367)) (node (node (lf 12530342776454) (lf 12390725860376) (lf 12530342776454) (lf 12530342776454)) (node (lf 101959) (lf 17482429022286) (lf 101959) (lf 101959)) (node (lf 30722597) (lf 67195946) (lf 30722597) (lf 30722597)) (lf 34560929519)))) (node (node (node (node (lf 75403) (lf 17695063011568) (lf 75403) (lf 75403)) (node (lf 31317117577) (lf 17477328719896) (lf 31317117577) (lf 31317117577)) (node (lf 31327621829) (lf 55388180) (lf 31327621829) (lf 31327621829)) (node (lf 64872167) (lf 49839160) (lf 64872167) (lf 64872167))) (node (node (lf 53288587) (lf 216393) (lf 53288587) (lf 53288587)) (node (lf 24474904210) (lf 14595931543576) (lf 24474904210) (lf 24474904210)) (node (lf 32132402831) (lf 31174217736) (lf 32132402831) (lf 32132402831)) (node (lf 17349179197644) (lf 15970863194172) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 27955371144) (lf 199555) (lf 27955371144) (lf 27955371144)) (node (lf 8739122713) (lf 11979762719784) (lf 8739122713) (lf 8739122713)) (node (lf 45639) (lf 8386131711779854) (lf 45639) (lf 45639)) (lf 125557)) (node (node (lf 33311) (lf 12526286286864) (lf 33311) (lf 33311)) (node (lf 34276212399) (lf 17479207796790) (lf 34276212399) (lf 34276212399)) (node (lf 32817757) (lf 12254093272100) (lf 32817757) (lf 32817757)) (lf 17144231350488))) (node (node (node (lf 39131781) (lf 206095) (lf 39131781) (lf 39131781)) (node (lf 11291149) (lf 13218315528216) (lf 11291149) (lf 11291149)) (node (lf 61710027) (lf 114232) (lf 61710027) (lf 61710027)) (node (lf 32407670441) (lf 31189946436) (lf 32407670441) (lf 32407670441))) (node (node (lf 14038137640068) (lf 211285) (lf 14038137640068) (lf 14038137640068)) (node (lf 8202250789) (lf 17483234322456) (lf 8202250789) (lf 8202250789)) (node (lf 15187877393) (lf 19900934156) (lf 15187877393) (lf 15187877393)) (lf 32409243343)) (node (node (lf 22292997) (lf 26210218000) (lf 22292997) (lf 22292997)) (node (lf 5658706694147429402) (lf 12392884889646) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 114375) (lf 6274520420209684) (lf 114375) (lf 114375)) (lf 32947153589)) (node (node (lf 22051) (lf 8455126335372304) (lf 22051) (lf 22051)) (node (lf 99006) (lf 7262025213843520) (lf 99006) (lf 99006)) (node (lf 114383) (lf 43544614) (lf 114383) (lf 114383)) (lf 16807942717))) (node (node (node (lf 52236935) (lf 212269) (lf 52236935) (lf 52236935)) (node (lf 8468059663) (lf 24452819992) (lf 8468059663) (lf 8468059663)) (node (lf 31863445189) (lf 58488888) (lf 31863445189) (lf 31863445189)) (node (lf 8460291869348008) (lf 23906512946) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 23526186631) (lf 213345) (lf 23526186631) (lf 23526186631)) (node (lf 32930883221) (lf 7259959066123294) (lf 32930883221) (lf 32930883221)) (node (lf 28105874065) (lf 31175266316) (lf 28105874065) (lf 28105874065)) (lf 8953285932850350)) (node (node (lf 41758343) (lf 28505319448) (lf 41758343) (lf 41758343)) (node (lf 16794286645) (lf 17340694577198) (lf 16794286645) (lf 16794286645)) (node (lf 23368217) (lf 19879981076) (lf 23368217) (lf 23368217)) (lf 8883537139837108)) (node (node (lf 13838868007) (lf 8457462797598736) (lf 13838868007) (lf 13838868007)) (node (lf 27567426181) (lf 16519547371592) (lf 27567426181) (lf 27567426181)) (node (lf 124647) (lf 34403285030) (lf 124647) (lf 124647)) (lf 17626208786652))) (node (node (node (lf 27022135943) (lf 215355) (lf 27022135943) (lf 27022135943)) (node (lf 25681546895) (lf 14044563013656) (lf 25681546895) (lf 25681546895)) (node (lf 8318658068976780) (lf 22047377416) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 121453) (lf 31165806648) (lf 121453) (lf 121453))) (node (node (lf 74257) (lf 209263) (lf 74257) (lf 74257)) (node (lf 5588619561984091158) (lf 7472302250819614) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 108179) (lf 19901458446) (lf 108179) (lf 108179)) (lf 32408720081)) (node (node (lf 21247108234) (lf 26219692084) (lf 21247108234) (lf 21247108234)) (node (lf 17062723119) (lf 17066620928052) (lf 17062723119) (lf 17062723119)) (node (lf 113363) (lf 8174203796737060) (lf 113363) (lf 113363)) (lf 16271069753)) (node (node (lf 15829952974470) (lf 13765120637976) (lf 15829952974470) (lf 15829952974470)) (node (lf 60658375) (lf 17483234328660) (lf 60658375) (lf 60658375)) (node (lf 61196965) (lf 8597241703982122) (lf 61196965) (lf 61196965)) (lf 34290392767)))) (node (node (node (node (lf 68101) (lf 17694793523392) (lf 68101) (lf 68101)) (node (lf 31182900360) (lf 13217510218776) (lf 31182900360) (lf 31182900360)) (node (lf 8177645701663940) (lf 55396388) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 60657319) (lf 64022584) (lf 60657319) (lf 60657319))) (node (node (lf 72205) (lf 212301) (lf 72205) (lf 72205)) (node (lf 32528492178) (lf 17344721098776) (lf 32528492178) (lf 32528492178)) (node (lf 8389164252630158) (lf 18269368328) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 17075330607) (lf 16799258171452) (lf 17075330607) (lf 17075330607))) (node (node (lf 7089683) (lf 213919) (lf 7089683) (lf 7089683)) (node (lf 16255315481) (lf 12529518537768) (lf 16255315481) (lf 16255315481)) (node (lf 60999) (lf 22050523156) (lf 60999) (lf 60999)) (lf 16808995413)) (node (node (lf 25443857) (lf 14038120542224) (lf 25443857) (lf 25443857)) (node (lf 34275683999) (lf 17480549957690) (lf 34275683999) (lf 34275683999)) (node (lf 47701) (lf 22027464740) (lf 47701) (lf 47701)) (lf 33356411))) (node (node (node (lf 51718789) (lf 218393) (lf 51718789) (lf 51718789)) (node (lf 28595725) (lf 14592710305816) (lf 28595725) (lf 28595725)) (node (lf 14649955853) (lf 58558532) (lf 14649955853) (lf 14649955853)) (node (lf 33483510501) (lf 31193092176) (lf 33483510501) (lf 33483510501))) (node (node (lf 73231) (lf 218453) (lf 73231) (lf 73231)) (node (lf 15718443557) (lf 34124382232) (lf 15718443557) (lf 15718443557)) (node (lf 15192072781) (lf 22048425996) (lf 15192072781) (lf 15192072781)) (lf 32409231023)) (node (node (lf 24198325380) (lf 26213891096) (lf 24198325380) (lf 24198325380)) (node (lf 5660817756472759322) (lf 13217510224942) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 102039) (lf 23929578516) (lf 102039) (lf 102039)) (lf 33484557013)) (node (node (lf 5263726380768838660) (lf 6766963657297936) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 131265) (lf 8458431312731200) (lf 131265) (lf 131265)) (node (lf 12391577405141072) (lf 31718955046) (lf 12391577405141072) (lf 12391577405141072)) (lf 6849877879488034876))) (node (node (node (lf 43855495) (lf 197939) (lf 43855495) (lf 43855495)) (node (lf 14910508559) (lf 17479207775256) (lf 14910508559) (lf 14910508559)) (node (lf 31864494789) (lf 32807643196) (lf 31864494789) (lf 31864494789)) (node (lf 29153899) (lf 34406428722) (lf 29153899) (lf 29153899))) (node (node (lf 27829019279) (lf 220075) (lf 27829019279) (lf 27829019279)) (node (lf 32796664980) (lf 12528166399006) (lf 32796664980) (lf 32796664980)) (node (lf 32401365705) (lf 67180556) (lf 32401365705) (lf 32401365705)) (lf 15195755089)) (node (node (lf 7656975881) (lf 32263430168) (lf 7656975881) (lf 7656975881)) (node (lf 32799285) (lf 8738255413472308) (lf 32799285) (lf 32799285)) (node (lf 65385161) (lf 16237689075732) (lf 65385161) (lf 65385161)) (lf 33353271)) (node (node (lf 23532490375) (lf 14175564766224) (lf 23532490375) (lf 23532490375)) (node (lf 30791801541) (lf 14595934693452) (lf 30791801541) (lf 30791801541)) (node (lf 124611) (lf 44595242) (lf 124611) (lf 124611)) (lf 13449173917031518))) (node (node (node (lf 11564235426948) (lf 211265) (lf 11564235426948) (lf 11564235426948)) (node (lf 16380782793894) (lf 16518473613336) (lf 16380782793894) (lf 16380782793894)) (node (lf 10892383759) (lf 8174062599686152) (lf 10892383759) (lf 10892383759)) (node (lf 32823885) (lf 67139640) (lf 32823885) (lf 32823885))) (node (node (lf 4464137) (lf 216433) (lf 4464137) (lf 4464137)) (node (lf 33201942183) (lf 8950045889560606) (lf 33201942183) (lf 33201942183)) (node (lf 6128138514200037396) (lf 11426507803662) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 16593399697616)) (node (node (lf 16001549) (lf 26894712904) (lf 16001549) (lf 16001549)) (node (lf 17062196791) (lf 24452822070) (lf 17062196791) (lf 17062196791)) (node (lf 128735) (lf 8315216164049956) (lf 128735) (lf 128735)) (lf 13237654827085880)) (node (node (lf 14103629349) (lf 21231582232) (lf 14103629349) (lf 14103629349)) (node (lf 60657287) (lf 17486992433248) (lf 60657287) (lf 60657287)) (node (lf 64342725) (lf 13079533877290) (lf 64342725) (lf 64342725)) (lf 9024755801373886))))) (node (node (node (node (node (lf 69253) (lf 34560930545) (lf 69253) (lf 69253)) (node (lf 14107824677) (lf 11979749609496) (lf 14107824677) (lf 14107824677)) (node (lf 14112033289) (lf 55382024) (lf 14112033289) (lf 14112033289)) (node (lf 31252071) (lf 8177090820087850) (lf 31252071) (lf 31252071))) (node (node (lf 19682827) (lf 200005) (lf 19682827) (lf 19682827)) (node (lf 7933291059) (lf 14595394670616) (lf 7933291059) (lf 7933291059)) (node (lf 6020685853485732878) (lf 8385306272746504) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 34020383461) (lf 34423760952) (lf 34020383461) (lf 34020383461))) (node (node (lf 19499129481) (lf 203659) (lf 19499129481) (lf 19499129481)) (node (lf 16930540702870) (lf 14589760677918) (lf 16930540702870) (lf 16930540702870)) (node (lf 32939281045) (lf 37255182) (lf 32939281045) (lf 32939281045)) (lf 64875251)) (node (node (lf 15277104901262) (lf 33337176160) (lf 15277104901262) (lf 15277104901262)) (node (lf 17062194735) (lf 8879680366084150) (lf 17062194735) (lf 17062194735)) (node (lf 128715) (lf 26349701156) (lf 128715) (lf 128715)) (lf 34559355625))) (node (node (node (lf 18094597) (lf 220075) (lf 18094597) (lf 18094597)) (node (lf 31587128971) (lf 23379074072) (lf 31587128971) (lf 31587128971)) (node (lf 8177645701662856) (lf 43558438) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 16270021193) (lf 60870716) (lf 16270021193) (lf 16270021193))) (node (node (lf 6661) (lf 216399) (lf 6661) (lf 6661)) (node (lf 15718443571) (lf 17070110579736) (lf 15718443571) (lf 15718443571)) (node (lf 15187877453) (lf 15961199507464) (lf 15187877453) (lf 15187877453)) (node (lf 6597218146260130862) (lf 17624184446032) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 47003283) (lf 210303) (lf 47003283) (lf 47003283)) (node (lf 8739115545) (lf 8457466018824232) (lf 8739115545) (lf 8739115545)) (node (lf 114393) (lf 17614236567572) (lf 114393) (lf 114393)) (lf 6705586425683814452)) (node (node (lf 33297) (lf 17061789052944) (lf 33297) (lf 33297)) (node (lf 17480567053470) (lf 33855422522) (lf 17480567053470) (lf 17480567053470)) (node (lf 66435797) (lf 16239836559396) (lf 66435797) (lf 66435797)) (lf 66976507))) (node (node (node (lf 10228231) (lf 210207) (lf 10228231) (lf 10228231)) (node (lf 20623907112972) (lf 17478939338776) (lf 20623907112972) (lf 20623907112972)) (node (lf 5984586550283113540) (lf 62498414) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 31332864681) (lf 32004693096) (lf 31332864681) (lf 31332864681))) (node (node (lf 10615537167) (lf 217431) (lf 10615537167) (lf 10615537167)) (node (lf 15717386773) (lf 17488066179096) (lf 15717386773) (lf 15717386773)) (node (lf 15187874321) (lf 11701117277196) (lf 15187874321) (lf 15187874321)) (lf 34288291503)) (node (node (lf 77335) (lf 51147800) (lf 77335) (lf 77335)) (node (lf 16021045) (lf 8950048037044270) (lf 16021045) (lf 16021045)) (node (lf 23374409) (lf 32787982356) (lf 23374409) (lf 23374409)) (lf 34021419701)) (node (node (lf 30648914085) (lf 12388858357776) (lf 30648914085) (lf 30648914085)) (node (lf 104131) (lf 17343110496320) (lf 104131) (lf 104131)) (node (lf 52771) (lf 16377544470566) (lf 52771) (lf 52771)) (lf 34560404205))) (node (node (node (lf 9808650761) (lf 210231) (lf 9808650761) (lf 9808650761)) (node (lf 5444222897720151054) (lf 28476208152) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 31867640517) (lf 18826139656) (lf 31867640517) (lf 31867640517)) (node (lf 62248619) (lf 16791473518642) (lf 62248619) (lf 62248619))) (node (node (lf 27829026447) (lf 207209) (lf 27829026447) (lf 27829026447)) (node (lf 8470687283) (lf 21231596574) (lf 8470687283) (lf 8470687283)) (node (lf 16520780028048) (lf 15961736378380) (lf 16520780028048) (lf 16520780028048)) (lf 25303962406992)) (node (node (lf 5047131659050690568) (lf 14044987168798) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8740697647) (lf 7472305203609652) (lf 8740697647) (lf 8740697647)) (node (lf 42571) (lf 8598063384919060) (lf 42571) (lf 42571)) (lf 66973427)) (node (node (lf 24607805063) (lf 17474107523088) (lf 24607805063) (lf 24607805063)) (node (lf 8036082504795268) (lf 8954175232211020) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 30726757) (lf 31720003626) (lf 30726757) (lf 30726757)) (lf 34560931575)))) (node (node (node (node (lf 71303) (lf 34560406209) (lf 71303) (lf 71303)) (node (lf 22726658697) (lf 14591099686936) (lf 22726658697) (lf 22726658697)) (node (lf 5912387942937561096) (lf 58529804) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 64869095) (lf 32795846706) (lf 64869095) (lf 64869095))) (node (node (lf 53287563) (lf 211273) (lf 53287563) (lf 53287563)) (node (lf 24609384083) (lf 17344184225816) (lf 24609384083) (lf 24609384083)) (node (lf 32132404935) (lf 35682312) (lf 32132404935) (lf 32132404935)) (node (lf 17349582640356) (lf 14319978842172) (lf 17349582640356) (lf 17349582640356))) (node (node (lf 14313150027912) (lf 215971) (lf 14313150027912) (lf 14313150027912)) (node (lf 7664855577) (lf 17475986571294) (lf 7664855577) (lf 7664855577)) (node (lf 8599858840176788) (lf 32786409486) (lf 8599858840176788) (lf 8599858840176788)) (lf 64874163)) (node (node (lf 7824008685366414) (lf 11564209942544) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 25954184863) (lf 16517131452470) (lf 25954184863) (lf 25954184863)) (node (lf 113245) (lf 31986867236) (lf 113245) (lf 113245)) (lf 9024343486091480))) (node (node (node (lf 39129733) (lf 208137) (lf 39129733) (lf 39129733)) (node (lf 61429386) (lf 17478134029336) (lf 61429386) (lf 61429386)) (node (lf 54368971) (lf 58545194) (lf 54368971) (lf 54368971)) (node (lf 6489131342348980264) (lf 131132) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 27552717445) (lf 203089) (lf 27552717445) (lf 27552717445)) (node (lf 7126927893) (lf 16521157978136) (lf 7126927893) (lf 7126927893)) (node (lf 10892382737) (lf 19095624716) (lf 10892382737) (lf 10892382737)) (lf 32409245391)) (node (node (lf 22295061) (lf 217471) (lf 22295061) (lf 22295061)) (node (lf 5622748059043647512) (lf 16515252404264) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 108231) (lf 8314939138657300) (lf 108231) (lf 108231)) (lf 33484564149)) (node (node (lf 25461273) (lf 6344063994313744) (lf 25461273) (lf 25461273)) (node (lf 17071673) (lf 7261750335934528) (lf 17071673) (lf 17071673)) (node (lf 48719) (lf 11704606938150) (lf 48719) (lf 48719)) (lf 66975467))) (node (node (node (lf 37556871) (lf 208167) (lf 37556871) (lf 37556871)) (node (lf 8468059687) (lf 14043220831256) (lf 8468059687) (lf 8468059687)) (node (lf 28105348805) (lf 23912542258) (lf 28105348805) (lf 28105348805)) (node (lf 33481396905) (lf 67229804) (lf 33481396905) (lf 33481396905))) (node (node (lf 23526186635) (lf 218459) (lf 23526186635) (lf 23526186635)) (node (lf 5552520258781464596) (lf 6415534129699870) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 6056785156821258256) (lf 25538100236) (lf 6056785156821258256) (lf 6056785156821258256)) (lf 8460704723606702)) (node (node (lf 14429703) (lf 26894700568) (lf 14429703) (lf 14429703)) (node (lf 32799291) (lf 14591908161582) (lf 32799291) (lf 32799291)) (node (lf 31769177) (lf 8315763772384276) (lf 31769177) (lf 31769177)) (lf 8883537143507124)) (node (node (lf 85543) (lf 7190825392963600) (lf 85543) (lf 85543)) (node (lf 5840189336935760900) (lf 8458294947518536) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 124645) (lf 15965226039334) (lf 124645) (lf 124645)) (lf 9024618900871388))) (node (node (node (lf 4758337232222555140) (lf 198969) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 25681548943) (lf 33855403032) (lf 25681548943) (lf 25681548943)) (node (lf 8318658068976836) (lf 19899885576) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 65918635) (lf 8601228507404338) (lf 65918635) (lf 65918635))) (node (node (lf 7259959083474570) (lf 203119) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 15988452903) (lf 7050089782607902) (lf 15988452903) (lf 15988452903)) (node (lf 109267) (lf 17620140072972) (lf 109267) (lf 109267)) (lf 34557255401)) (node (node (lf 15482395) (lf 23379074083) (lf 15482395) (lf 15482395)) (node (lf 8740695583) (lf 14042957649972) (lf 8740695583) (lf 8740695583)) (node (lf 63003) (lf 8601224480872468) (lf 63003) (lf 63003)) (lf 64868023)) (node (node (lf 15829952975015) (lf 12528165338136) (lf 15829952975015) (lf 15829952975015)) (node (lf 20746823) (lf 16521157984340) (lf 20746823) (lf 20746823)) (node (lf 62247653) (lf 12254898578474) (lf 62247653) (lf 62247653)) (lf 34560929471)))) (node (node (node (node (lf 99979) (lf 17695063011520) (lf 99979) (lf 99979)) (node (lf 22726396040) (lf 12392873352216) (lf 22726396040) (lf 22726396040)) (node (lf 28104297097) (lf 58533908) (lf 28104297097) (lf 28104297097)) (node (lf 62770887) (lf 60870712) (lf 62770887) (lf 62770887))) (node (node (lf 44906123) (lf 218441) (lf 44906123) (lf 44906123)) (node (lf 32528492723) (lf 27405621272) (lf 32528492723) (lf 32528492723)) (node (lf 8389164252632262) (lf 31711090696) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 17349582637260) (lf 16383181627452) (lf 17349582637260) (lf 17349582637260))) (node (node (lf 27955370120) (lf 201607) (lf 27955370120) (lf 27955370120)) (node (lf 16257413687) (lf 12392079583272) (lf 16257413687) (lf 16257413687)) (node (lf 61017) (lf 16374323245070) (lf 61017) (lf 61017)) (lf 16808995443)) (node (node (lf 49695) (lf 19342569488) (lf 49695) (lf 49695)) (node (lf 34276212383) (lf 8954172279420982) (lf 34276212383) (lf 34276212383)) (node (lf 49757) (lf 12254094320676) (lf 49757) (lf 49757)) (lf 17625670865112))) (node (node (node (lf 43326085) (lf 208143) (lf 43326085) (lf 43326085)) (node (lf 28595749) (lf 13768073439256) (lf 28595749) (lf 28595749)) (node (lf 54367883) (lf 108092) (lf 54367883) (lf 54367883)) (node (lf 33481412297) (lf 31726819396) (lf 33481412297) (lf 33481412297))) (node (node (lf 27418237578) (lf 212309) (lf 27418237578) (lf 27418237578)) (node (lf 8202250773) (lf 32241664024) (lf 8202250773) (lf 8202250773)) (node (lf 13040392777) (lf 10189287729164) (lf 13040392777) (lf 13040392777)) (lf 32409243311)) (node (node (lf 22309397) (lf 13422884311056) (lf 22309397) (lf 22309397)) (node (lf 5660817894048293930) (lf 12530313882670) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 126687) (lf 11702189970452) (lf 126687) (lf 126687)) (lf 34022484709)) (node (node (lf 26147) (lf 8736601314180112) (lf 26147) (lf 26147)) (node (lf 67207870) (lf 14044568262720) (lf 67207870) (lf 67207870)) (node (lf 130783) (lf 43546662) (lf 130783) (lf 130783)) (lf 13378667733375068))) (node (node (node (lf 39657095) (lf 219437) (lf 39657095) (lf 39657095)) (node (lf 14914706987) (lf 16517131430936) (lf 14914706987) (lf 14914706987)) (node (lf 27567950477) (lf 25523158076) (lf 27567950477) (lf 27567950477)) (node (lf 8741766846058664) (lf 13080607617074) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 27821153927) (lf 215393) (lf 27821153927) (lf 27821153927)) (node (lf 32930876053) (lf 7471065300229150) (lf 32930876053) (lf 32930876053)) (node (lf 32401366729) (lf 31712139276) (lf 32401366729) (lf 32401366729)) (lf 123505)) (node (node (lf 48053911) (lf 25183768) (lf 48053911) (lf 48053911)) (node (lf 33341) (lf 17478134054958) (lf 33341) (lf 33341)) (node (lf 31765017) (lf 16237689073684) (lf 31765017) (lf 31765017)) (lf 126583)) (node (node (lf 5299825134215644166) (lf 7191375148781584) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 30791799493) (lf 17481623715912) (lf 30791799493) (lf 30791799493)) (node (lf 118467) (lf 8177090283216934) (lf 118467) (lf 118467)) (lf 17419646130396))) (node (node (node (lf 22720877189) (lf 219451) (lf 22720877189) (lf 22720877189)) (node (lf 32123997839) (lf 14182002491416) (lf 32123997839) (lf 32123997839)) (node (lf 8318657665534092) (lf 11288262494216) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 16806894157) (lf 31703726136) (lf 16806894157) (lf 16806894157))) (node (node (lf 2285640201) (lf 211313) (lf 2285640201) (lf 2285640201)) (node (lf 5588619561984085014) (lf 13215371132958) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 109141) (lf 22048950286) (lf 109141) (lf 109141)) (lf 34557254353)) (node (node (lf 10765) (lf 26220216374) (lf 10765) (lf 10765)) (node (lf 17062723103) (lf 17341499883572) (lf 17062723103) (lf 17062723103)) (node (lf 113355) (lf 8385310030842916) (lf 113355) (lf 113355)) (lf 13237654830239832)) (node (node (lf 86569) (lf 14039999593496) (lf 86569) (lf 86569)) (node (lf 52792967) (lf 8954176305952852) (lf 52792967) (lf 52792967)) (node (lf 64346853) (lf 22832771114) (lf 64346853) (lf 64346853)) (lf 9024756340350174)))) (node (node (node (node (lf 3412485) (lf 199939) (lf 3412485) (lf 3412485)) (node (lf 31182899336) (lf 13767268129816) (lf 31182899336) (lf 31182899336)) (node (lf 7614145052117128) (lf 58542116) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 8671741968485542) (lf 131128) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 20191755) (lf 216397) (lf 20191755) (lf 20191755)) (node (lf 92725) (lf 17482160576536) (lf 92725) (lf 92725)) (node (lf 8389164117101710) (lf 15961199505416) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 15195741743) (lf 34421659708) (lf 15195741743) (lf 15195741743))) (node (node (lf 39660179) (lf 215421) (lf 39660179) (lf 39660179)) (node (lf 8739121689) (lf 8738253802859560) (lf 8739121689) (lf 8739121689)) (node (lf 36375) (lf 6274108103346196) (lf 36375) (lf 36375)) (lf 16808995381)) (node (node (lf 25461279) (lf 14175560019984) (lf 25461279) (lf 25461279)) (node (lf 34275679903) (lf 16519547359290) (lf 34275679903) (lf 34275679903)) (node (lf 32815693) (lf 15964957601828) (lf 32815693) (lf 32815693)) (lf 32831035))) (node (node (node (lf 51726981) (lf 211229) (lf 51726981) (lf 51726981)) (node (lf 16009741) (lf 24184383512) (lf 16009741) (lf 16009741)) (node (lf 14651005509) (lf 55418960) (lf 14651005509) (lf 14651005509)) (node (lf 32407669449) (lf 31729965136) (lf 32407669449) (lf 32407669449))) (node (node (lf 6316368399) (lf 221525) (lf 6316368399) (lf 6316368399)) (node (lf 15718443541) (lf 17074673999896) (lf 15718443541) (lf 15718443541)) (node (lf 13040392721) (lf 11288800413708) (lf 13040392721) (lf 13040392721)) (lf 34288293583)) (node (node (lf 28493292676) (lf 26216517656) (lf 28493292676) (lf 28493292676)) (node (lf 8740173365) (lf 23379080238) (lf 8740173365) (lf 8740173365)) (node (lf 126615) (lf 38826004) (lf 126615) (lf 126615)) (lf 33484556981)) (node (node (lf 24337795717) (lf 7189176125509648) (lf 24337795717) (lf 24337795717)) (node (lf 35395) (lf 14594324080704) (lf 35395) (lf 35395)) (node (lf 52837) (lf 31987391526) (lf 52837) (lf 52837)) (lf 13378666925963324))) (node (node (node (lf 52252295) (lf 211253) (lf 52252295) (lf 52252295)) (node (lf 14914706959) (lf 25786610712) (lf 14914706959) (lf 14914706959)) (node (lf 28105345677) (lf 67216956) (lf 28105345677) (lf 28105345677)) (node (lf 28628523) (lf 13080607619122) (lf 28628523) (lf 28628523))) (node (node (lf 23529856651) (lf 197987) (lf 23529856651) (lf 23529856651)) (node (lf 16791892478100) (lf 6767927609027614) (lf 16791892478100) (lf 16791892478100)) (node (lf 28105347729) (lf 34396467212) (lf 28105347729) (lf 28105347729)) (lf 15195230801)) (node (node (lf 6564361) (lf 33337176088) (lf 6564361) (lf 6564361)) (node (lf 32799285) (lf 8949361647578164) (lf 32799285) (lf 32799285)) (node (lf 33342990536) (lf 16375128553492) (lf 33342990536) (lf 33342990536)) (lf 65400563)) (node (node (lf 31050257063) (lf 14587881629712) (lf 31050257063) (lf 31050257063)) (node (lf 28642216581) (lf 16520084242508) (lf 28642216581) (lf 28642216581)) (node (lf 16661580728514) (lf 25545964586) (lf 16661580728514) (lf 16661580728514)) (lf 13449173917023294))) (node (node (node (lf 13763258682500) (lf 213313) (lf 13763258682500) (lf 13763258682500)) (node (lf 16378768215182) (lf 17068231524376) (lf 16378768215182) (lf 16378768215182)) (node (lf 14919441935) (lf 8596275067897864) (lf 14919441935) (lf 14919441935)) (node (lf 6561611630829422668) (lf 16380765699128) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 10876100105) (lf 218023) (lf 10876100105) (lf 10876100105)) (node (lf 13081309170838) (lf 13765126950942) (lf 13081309170838) (lf 13081309170838)) (node (lf 6128983214411523092) (lf 8385307078052878) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 17624595028176)) (node (node (lf 9998691924977676) (lf 27431583820) (lf 9998691924977676) (lf 9998691924977676)) (node (lf 8471207455) (lf 17341768299574) (lf 8471207455) (lf 8471207455)) (node (lf 114331) (lf 23933772836) (lf 114331) (lf 114331)) (lf 13237654558650424)) (node (node (lf 7661178377) (lf 16513910193176) (lf 7661178377) (lf 7661178377)) (node (lf 8106588688450694) (lf 17350626701408) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64342693) (lf 14316489177130) (lf 64342693) (lf 64342693)) (lf 8989227831901374))))) (node (node (node (node (node (lf 71301) (lf 34560930497) (lf 71301) (lf 71301)) (node (lf 14103628297) (lf 12529507520536) (lf 14103628297) (lf 14103628297)) (node (lf 14114132489) (lf 29966235656) (lf 14114132489) (lf 14114132489)) (node (lf 29150791) (lf 17623369175082) (lf 29150791) (lf 29150791))) (node (node (lf 37558923) (lf 202053) (lf 37558923) (lf 37558923)) (node (lf 7933290003) (lf 26868748312) (lf 7933290003) (lf 7933290003)) (node (lf 6020685853485730830) (lf 22852686856) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 32408718029) (lf 14319173532732) (lf 32408718029) (lf 32408718029))) (node (node (lf 28089589389) (lf 211321) (lf 28089589389) (lf 28089589389)) (node (lf 8668436843023510) (lf 16513910226974) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 8600134121530564) (lf 26343933966) (lf 8600134121530564) (lf 8600134121530564)) (lf 65923827)) (node (node (lf 15281266963606) (lf 33874049120) (lf 15281266963606) (lf 15281266963606)) (node (lf 17062194719) (lf 8950049110786102) (lf 17062194719) (lf 17062194719)) (node (lf 104091) (lf 27960320036) (lf 104091) (lf 104091)) (lf 34559355609))) (node (node (node (lf 9710085) (lf 198921) (lf 9710085) (lf 9710085)) (node (lf 45700746) (lf 16516057685016) (lf 45700746) (lf 45700746)) (node (lf 104011) (lf 55397414) (lf 104011) (lf 104011)) (node (lf 16270021161) (lf 61921340) (lf 16270021161) (lf 16270021161))) (node (node (lf 20191749) (lf 218447) (lf 20191749) (lf 20191749)) (node (lf 8201201189) (lf 17344989535256) (lf 8201201189) (lf 8201201189)) (node (lf 10892384785) (lf 16236078462984) (lf 10892384785) (lf 10892384785)) (lf 6597710796860988462)) (node (node (lf 7400970914441363) (lf 211867) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16257413673) (lf 8738940997632040) (lf 16257413673) (lf 16257413673)) (node (lf 111303) (lf 11427312061460) (lf 111303) (lf 111303)) (lf 6705727163172169780)) (node (node (lf 49681) (lf 17336668008464) (lf 49681) (lf 49681)) (node (lf 17480430476446) (lf 34124382266) (lf 17480430476446) (lf 17480430476446)) (node (lf 66435789) (lf 16789594470436) (lf 66435789) (lf 66435789)) (lf 66451187))) (node (node (node (lf 6036999) (lf 208165) (lf 6036999) (lf 6036999)) (node (lf 20630354285580) (lf 24442858520) (lf 20630354285580) (lf 20630354285580)) (node (lf 5984022775292528652) (lf 62504558) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 33483510473) (lf 67227752) (lf 33483510473) (lf 33483510473))) (node (node (lf 4866635141830415366) (lf 218455) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 5550549658663143444) (lf 17488603052056) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 15192072721) (lf 8315212942824460) (lf 15192072721) (lf 15192072721)) (lf 34288279215)) (node (node (lf 14430743) (lf 25786598936) (lf 14430743) (lf 14430743)) (node (lf 16021045) (lf 13767274434606) (lf 16021045) (lf 16021045)) (node (lf 31765077) (lf 67184660) (lf 31765077) (lf 31765077)) (lf 32943483573)) (node (node (lf 30645766788) (lf 12526297312272) (lf 30645766788) (lf 30645766788)) (node (lf 100933) (lf 17480549974080) (lf 100933) (lf 100933)) (node (lf 6381115388755739682) (lf 34403282982) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 34560404189))) (node (node (node (lf 9808654857) (lf 213303) (lf 9808654857) (lf 9808654857)) (node (lf 25681548967) (lf 25195544) (lf 25681548967) (lf 25681548967)) (node (lf 29715958413) (lf 9638996088840) (lf 29715958413) (lf 29715958413)) (node (lf 65920747) (lf 34406430770) (lf 65920747) (lf 65920747))) (node (node (lf 6132957785691270) (lf 209257) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 7664854567) (lf 17063668118558) (lf 7664854567) (lf 7664854567)) (node (lf 16520780026000) (lf 16236615333900) (lf 16520780026000) (lf 16520780026000)) (lf 32409246441)) (node (node (lf 79387) (lf 26213924894) (lf 79387) (lf 79387)) (node (lf 8740697631) (lf 13218323922996) (lf 8740697631) (lf 8740697631)) (node (lf 63059) (lf 17617726241812) (lf 63059) (lf 63059)) (lf 64874167)) (node (node (lf 31052357287) (lf 11566088993816) (lf 31052357287) (lf 31052357287)) (node (lf 8036632260609156) (lf 14596203128910) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 28625477) (lf 31988440106) (lf 28625477) (lf 28625477)) (lf 34560931567)))) (node (node (node (node (lf 75399) (lf 34560402113) (lf 75399) (lf 75399)) (node (lf 31317118629) (lf 22573764632) (lf 31317118629) (lf 31317118629)) (node (lf 5912387943877872648) (lf 34396481036) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 61198023) (lf 67200050) (lf 61198023) (lf 61198023))) (node (node (lf 40705675) (lf 213321) (lf 40705675) (lf 40705675)) (node (lf 32662973107) (lf 17481623703576) (lf 32662973107) (lf 32662973107)) (node (lf 27836386959) (lf 26342361096) (lf 27836386959) (lf 27836386959)) (node (lf 16524545476812) (lf 15969252575292) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 14313150027912) (lf 217465) (lf 14313150027912) (lf 14313150027912)) (node (lf 16255315509) (lf 6767379195386920) (lf 16255315509) (lf 16255315509)) (node (lf 8600133718083732) (lf 67181582) (lf 8600133718083732) (lf 8600133718083732)) (lf 65922739)) (node (node (lf 15897) (lf 11976528375824) (lf 15897) (lf 15897)) (node (lf 34276212407) (lf 17066889363510) (lf 34276212407) (lf 34276212407)) (node (lf 25475669) (lf 32792176676) (lf 25475669) (lf 25475669)) (lf 17625670871272))) (node (node (node (lf 43324037) (lf 200975) (lf 43324037) (lf 43324037)) (node (lf 31452649098) (lf 12531118139416) (lf 31452649098) (lf 31452649098)) (node (lf 61709003) (lf 55403570) (lf 61709003) (lf 61709003)) (node (lf 33483510503) (lf 31725246526) (lf 33483510503) (lf 33483510503))) (node (node (lf 19364385924) (lf 206161) (lf 19364385924) (lf 19364385924)) (node (lf 15717393957) (lf 17070915889176) (lf 15717393957) (lf 15717393957)) (node (lf 15192072783) (lf 9776971914252) (lf 15192072783) (lf 15192072783)) (lf 32409245359)) (node (node (lf 11422413333) (lf 219519) (lf 11422413333) (lf 11422413333)) (node (lf 8202774059) (lf 17065010315304) (lf 8202774059) (lf 8202774059)) (node (lf 126675) (lf 8385307883359252) (lf 126675) (lf 126675)) (lf 34021435093)) (node (node (lf 18979) (lf 6766276462525456) (lf 18979) (lf 18979)) (node (lf 17070649) (lf 13769690353728) (lf 17070649) (lf 17070649)) (node (lf 65119) (lf 6696735304340518) (lf 65119) (lf 65119)) (lf 17488635880682))) (node (node (node (lf 39654023) (lf 216361) (lf 39654023) (lf 39654023)) (node (lf 6319525391) (lf 14180660309016) (lf 6319525391) (lf 6319525391)) (node (lf 31864494795) (lf 29977245746) (lf 31864494795) (lf 31864494795)) (node (lf 8742248285587656) (lf 32811575406) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 27821153931) (lf 207763) (lf 27821153931) (lf 27821153931)) (node (lf 24340417173) (lf 11978410581022) (lf 24340417173) (lf 24340417173)) (node (lf 28105874121) (lf 26343409676) (lf 28105874121) (lf 28105874121)) (lf 8953355324464302)) (node (node (lf 41758355) (lf 27431573528) (lf 41758355) (lf 41758355)) (node (lf 32799291) (lf 16516057710638) (lf 32799291) (lf 32799291)) (node (lf 25473561) (lf 8597238751192084) (lf 25473561) (lf 25473561)) (lf 8742593090398388)) (node (node (lf 7394316839) (lf 7261194137665552) (lf 7394316839) (lf 7394316839)) (node (lf 28642218693) (lf 14183080959048) (lf 28642218693) (lf 28642218693)) (node (lf 117443) (lf 16240104994854) (lf 117443) (lf 117443)) (lf 17626208790764))) (node (node (node (lf 22720877191) (lf 210235) (lf 22720877191) (lf 22720877191)) (node (lf 32128196267) (lf 34124362776) (lf 32128196267) (lf 32128196267)) (node (lf 7754883078391948) (lf 10188751906824) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 61707947) (lf 25517652024) (lf 61707947) (lf 61707947))) (node (node (lf 7259959083474566) (lf 205711) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 5586648824694721558) (lf 7190827272011806) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 108227) (lf 17623361310732) (lf 108227) (lf 108227)) (lf 34557255377)) (node (node (lf 41760403) (lf 23379084846) (lf 41760403) (lf 41760403)) (node (lf 17062723127) (lf 14592713467956) (lf 17062723127) (lf 17062723127)) (node (lf 6237280849675981850) (lf 22323153956) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 8953906156129462)) (node (node (lf 15828877659782) (lf 21221620760) (lf 15828877659782) (lf 15828877659782)) (node (lf 20745735) (lf 17070915895380) (lf 20745735) (lf 20745735)) (node (lf 64344805) (lf 12254899627050) (lf 64344805) (lf 64344805)) (lf 34560925375)))) (node (node (node (node (lf 99987) (lf 17695063007424) (lf 99987) (lf 99987)) (node (lf 31182900388) (lf 12530312829976) (lf 31182900388) (lf 31182900388)) (node (lf 31325522569) (lf 29969381396) (lf 31325522569) (lf 31325522569)) (node (lf 62770855) (lf 61921336) (lf 62770855) (lf 62770855))) (node (node (lf 53302923) (lf 197963) (lf 53302923) (lf 53302923)) (node (lf 16654588274322) (lf 16520084232216) (lf 16654588274322) (lf 16654588274322)) (node (lf 7825252091006094) (lf 31979527176) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 122479) (lf 34414305340) (lf 122479) (lf 122479))) (node (node (lf 75283) (lf 211325) (lf 75283) (lf 75283)) (node (lf 7664849433) (lf 6767928951204904) (lf 7664849433) (lf 7664849433)) (node (lf 45591) (lf 13075775780878) (lf 45591) (lf 45591)) (lf 16271074869)) (node (node (lf 8139281) (lf 13213483675664) (lf 8139281) (lf 8139281)) (node (lf 25683648159) (lf 25795002426) (lf 25683648159) (lf 25683648159)) (node (lf 24422989) (lf 8597240898675748) (lf 24422989) (lf 24422989)) (lf 17625670340824))) (node (node (node (lf 51714693) (lf 213273) (lf 51714693) (lf 51714693)) (node (lf 16012813) (lf 14042952394776) (lf 16012813) (lf 16012813)) (node (lf 8247326714725514) (lf 114236) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 33481412265) (lf 31995255876) (lf 33481412265) (lf 33481412265))) (node (node (lf 27417449604) (lf 214357) (lf 27417449604) (lf 27417449604)) (node (lf 15719494197) (lf 33317503000) (lf 15719494197) (lf 15719494197)) (node (lf 15187876425) (lf 10189288777740) (lf 15187876425) (lf 15187876425)) (lf 34288819919)) (node (node (lf 28635900563) (lf 13426105548816) (lf 28635900563) (lf 28635900563)) (node (lf 5660817894048293914) (lf 6767929756511278) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 114327) (lf 11702191019028) (lf 114327) (lf 114327)) (lf 34022484693)) (node (node (lf 84517) (lf 8877338803584016) (lf 84517) (lf 84517)) (node (lf 67207870) (lf 8458293873776704) (lf 67207870) (lf 67207870)) (node (lf 114335) (lf 27960844326) (lf 114335) (lf 114335)) (lf 13378667733366844))) (node (node (node (lf 43851399) (lf 210223) (lf 43851399) (lf 43851399)) (node (lf 14910510607) (lf 17066889341976) (lf 14910510607) (lf 14910510607)) (node (lf 31863445133) (lf 25526303804) (lf 31863445133) (lf 31863445133)) (node (lf 8742248285573288) (lf 16241715605554) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 23529857679) (lf 217441) (lf 23529857679) (lf 23529857679)) (node (lf 24340154516) (lf 11978420542494) (lf 24340154516) (lf 24340154516)) (node (lf 28105872017) (lf 31980575756) (lf 28105872017) (lf 28105872017)) (lf 15195757161)) (node (node (lf 48049799) (lf 25200152) (lf 48049799) (lf 48049799)) (node (lf 32801341) (lf 6767930561817652) (lf 32801341) (lf 32801341)) (node (lf 56994505) (lf 16787446984724) (lf 56994505) (lf 56994505)) (lf 33354359)) (node (node (lf 5299825683971458054) (lf 7262018771392528) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 28641168005) (lf 14183617829964) (lf 28641168005) (lf 28641168005)) (node (lf 124651) (lf 23935345706) (lf 124651) (lf 124651)) (lf 17626207213788))) (node (node (node (lf 27015844485) (lf 220475) (lf 27015844485) (lf 27015844485)) (node (lf 32128196239) (lf 14594320924696) (lf 32128196239) (lf 32128196239)) (node (lf 8318658068973708) (lf 11288263542792) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 32825965) (lf 31972685880) (lf 32825965) (lf 32825965))) (node (node (lf 4464141) (lf 213361) (lf 4464141) (lf 4464141)) (node (lf 25683650215) (lf 8457464676646942) (lf 25683650215) (lf 25683650215)) (node (lf 15725791765) (lf 11289068849166) (lf 15725791765) (lf 15725791765)) (lf 34557252305)) (node (node (lf 31253) (lf 51167290) (lf 31253) (lf 31253)) (node (lf 8471211567) (lf 17478939361332) (lf 8471211567) (lf 8471211567)) (node (lf 128733) (lf 22860026916) (lf 128733) (lf 128733)) (lf 13237654830239800)) (node (node (lf 7661178405) (lf 14177439071256) (lf 7661178405) (lf 7661178405)) (node (lf 60661447) (lf 17074673999968) (lf 60661447) (lf 60661447)) (node (lf 62245573) (lf 16378081341482) (lf 62245573) (lf 62245573)) (lf 9024756340341950)))) (node (node (node (node (lf 5509637) (lf 201987) (lf 5509637) (lf 5509637)) (node (lf 87595) (lf 14042147085336) (lf 87595) (lf 87595)) (node (lf 8177095005538440) (lf 15348377084964) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 119401) (lf 49839164) (lf 119401) (lf 119401))) (node (node (lf 8717) (lf 218445) (lf 8717) (lf 8717)) (node (lf 8202250803) (lf 14596199980056) (lf 8202250803) (lf 8202250803)) (node (lf 107089) (lf 16236078460936) (lf 107089) (lf 107089)) (node (lf 17074802255) (lf 34422185020) (lf 17074802255) (lf 17074802255))) (node (node (lf 40708755) (lf 217469) (lf 40708755) (lf 40708755)) (node (lf 16257413685) (lf 13766462829608) (lf 16257413685) (lf 16257413685)) (node (lf 60951) (lf 11289873106964) (lf 60951) (lf 60951)) (lf 16271067701)) (node (node (lf 12817) (lf 14587878453264) (lf 12817) (lf 12817)) (node (lf 13219822918814) (lf 28479367226) (lf 13219822918814) (lf 13219822918814)) (node (lf 47693) (lf 16789594468388) (lf 47693) (lf 47693)) (lf 33355323))) (node (node (node (lf 6907426824589445) (lf 212253) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 28604965) (lf 16516862994456) (lf 28604965) (lf 28604965)) (node (lf 10891856397) (lf 58564688) (lf 10891856397) (lf 10891856397)) (node (lf 32407669417) (lf 31998401616) (lf 32407669417) (lf 32407669417))) (node (node (lf 10611335695) (lf 210263) (lf 10611335695) (lf 10611335695)) (node (lf 8201194005) (lf 17349552955416) (lf 8201194005) (lf 8201194005)) (node (lf 15187876369) (lf 8314800625960972) (lf 15187876369) (lf 15187876369)) (lf 34288293551)) (node (node (lf 28501420690) (lf 26218093592) (lf 28501420690) (lf 28501420690)) (node (lf 17070651) (lf 17478134035502) (lf 17070651) (lf 17070651)) (node (lf 8670640303869078) (lf 38828052) (lf 8670640303869078) (lf 8670640303869078)) (lf 33484548789)) (node (node (lf 30783394469) (lf 11564224630800) (lf 30783394469) (lf 30783394469)) (node (lf 38467) (lf 8458843629594688) (lf 38467) (lf 38467)) (node (lf 54887) (lf 67193894) (lf 54887) (lf 54887)) (lf 34560407285))) (node (node (node (lf 6977933276680327) (lf 212277) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 10629947297647630) (lf 26862449688) (lf 10629947297647630) (lf 10629947297647630)) (node (lf 31867642573) (lf 67223100) (lf 31867642573) (lf 31867642573)) (node (lf 62773995) (lf 14317562918962) (lf 62773995) (lf 62773995))) (node (node (lf 27824823947) (lf 207203) (lf 27824823947) (lf 27824823947)) (node (lf 16791892478100) (lf 12528176360478) (lf 16791892478100) (lf 16791892478100)) (node (lf 32401365649) (lf 13075507345420) (lf 32401365649) (lf 32401365649)) (lf 12955629021876304)) (node (node (lf 14955029) (lf 33874049048) (lf 14955029) (lf 14955029)) (node (lf 64061) (lf 13218315531316) (lf 64061) (lf 64061)) (node (lf 47691) (lf 16787446986772) (lf 47691) (lf 47691)) (lf 66974455)) (node (node (lf 24606232199) (lf 16512031178768) (lf 24606232199) (lf 24606232199)) (node (lf 30791797381) (lf 17069842153548) (lf 30791797381) (lf 30791797381)) (node (lf 28627557) (lf 26351274026) (lf 28627557) (lf 28627557)) (lf 13449173914926142))) (node (node (node (lf 7048438653193348) (lf 215361) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 16380782793870) (lf 17343110479896) (lf 16380782793870) (lf 16380782793870)) (node (lf 14918915599) (lf 22315813896) (lf 14918915599) (lf 14918915599)) (node (lf 34020383467) (lf 34411153464) (lf 34020383467) (lf 34020383467))) (node (node (lf 21242383) (lf 219505) (lf 21242383) (lf 21242383)) (node (lf 16930540709030) (lf 14040004859934) (lf 16930540709030) (lf 16930540709030)) (node (lf 29181184661) (lf 22854259726) (lf 29181184661) (lf 29181184661)) (lf 17624595026128)) (node (node (lf 81439) (lf 27700019278) (lf 81439) (lf 81439)) (node (lf 17062196783) (lf 17479207777334) (lf 17062196783) (lf 17062196783)) (node (lf 108235) (lf 43020324) (lf 108235) (lf 108235)) (lf 34559356661)) (node (node (lf 14107824679) (lf 17063668104216) (lf 14107824679) (lf 14107824679)) (node (lf 102985) (lf 17488066179168) (lf 102985) (lf 102985)) (node (lf 60132005) (lf 16240641865770) (lf 60132005) (lf 60132005)) (lf 34560932601))))) (node (node (node (node (node (lf 75397) (lf 34560926401) (lf 75397) (lf 75397)) (node (lf 14107824649) (lf 22563803160) (lf 14107824649) (lf 14107824649)) (node (lf 5912387943877872708) (lf 15344344246284) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 29150759) (lf 46690354) (lf 29150759) (lf 29150759))) (node (node (lf 40704651) (lf 204101) (lf 40704651) (lf 40704651)) (node (lf 15450533427) (lf 16519547359256) (lf 15450533427) (lf 15450533427)) (node (lf 6020685853350202382) (lf 6907837511914504) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 34020383437) (lf 16243326221372) (lf 34020383437) (lf 34020383437))) (node (node (lf 28089588361) (lf 213369) (lf 28089588361) (lf 28089588361)) (node (lf 8739122741) (lf 17063668138014) (lf 8739122741) (lf 8739122741)) (node (lf 7755433910044820) (lf 27954552846) (lf 7755433910044820) (lf 7755433910044820)) (lf 64349875)) (node (node (lf 15281266963598) (lf 34142485600) (lf 15281266963598) (lf 15281266963598)) (node (lf 17062190623) (lf 14043226085430) (lf 17062190623) (lf 17062190623)) (node (lf 128667) (lf 31181557796) (lf 128667) (lf 128667)) (lf 33484559065))) (node (node (node (lf 18106885) (lf 200969) (lf 18106885) (lf 18106885)) (node (lf 61430955) (lf 17065815596056) (lf 61430955) (lf 61430955)) (node (lf 20748875) (lf 44607018) (lf 20748875) (lf 20748875)) (node (lf 15194165801) (lf 62446652) (lf 15194165801) (lf 15194165801))) (node (node (lf 39437) (lf 198993) (lf 39437) (lf 39437)) (node (lf 8201201173) (lf 17482429013016) (lf 8201201173) (lf 8201201173)) (node (lf 13040393801) (lf 8316999112361992) (lf 13040393801) (lf 13040393801)) (lf 6597710796859939886)) (node (node (lf 76309) (lf 213375) (lf 76309) (lf 76309)) (node (lf 16257413657) (lf 14041347037224) (lf 16257413657) (lf 16257413657)) (node (lf 126681) (lf 7329776712829972) (lf 126681) (lf 126681)) (lf 34022484723)) (node (node (lf 49729) (lf 17474107486224) (lf 49729) (lf 49729)) (node (lf 98881) (lf 17488603052090) (lf 98881) (lf 98881)) (node (lf 33880910028) (lf 34402760740) (lf 33880910028) (lf 33880910028)) (lf 66451179))) (node (node (node (lf 10231303) (lf 197927) (lf 10231303) (lf 10231303)) (node (lf 20630354282508) (lf 13218583964696) (lf 20630354282508) (lf 20630354282508)) (node (lf 5984586550283113484) (lf 64071284) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 33483510441) (lf 32005741676) (lf 33483510441) (lf 33483510441))) (node (node (lf 4866635143709728266) (lf 210267) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 5552520258781471764) (lf 6766965536346142) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 6056784125626454032) (lf 36728844) (lf 6056784125626454032) (lf 6056784125626454032)) (lf 8953355324476622)) (node (node (lf 14429715) (lf 25787400216) (lf 14429715) (lf 14429715)) (node (lf 16793237045) (lf 14042152343598) (lf 16793237045) (lf 16793237045)) (node (lf 23374361) (lf 12251946837012) (lf 23374361) (lf 23374361)) (lf 8883537143515348)) (node (node (lf 15692244011652) (lf 19352548368) (lf 15692244011652) (lf 15692244011652)) (node (lf 11428729413) (lf 7262026287585352) (lf 11428729413) (lf 11428729413)) (node (lf 118501) (lf 13078997006374) (lf 118501) (lf 118501)) (lf 34560400093))) (node (node (node (lf 4757210232804084740) (lf 214327) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 23533014671) (lf 32241644568) (lf 23533014671) (lf 23533014671)) (node (lf 31863442061) (lf 19094576136) (lf 31863442061) (lf 31863442061)) (node (lf 62772939) (lf 17617734106162) (lf 62772939) (lf 62772939))) (node (node (lf 7258857692533894) (lf 200045) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8470687271) (lf 17338547074078) (lf 8470687271) (lf 8470687271)) (node (lf 16520779501712) (lf 16786373244940) (lf 16520779501712) (lf 16520779501712)) (lf 34557255405)) (node (node (lf 15899) (lf 17343522076702) (lf 15899) (lf 15899)) (node (lf 17062723131) (lf 8738942608244788) (lf 17062723131) (lf 17062723131)) (node (lf 63051) (lf 17618531551252) (lf 63051) (lf 63051)) (lf 66973415)) (node (node (lf 31050256007) (lf 11978407427096) (lf 31050256007) (lf 31050256007)) (node (lf 8036632797480068) (lf 16520352677966) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 30722629) (lf 32793749546) (lf 30722629) (lf 30722629)) (lf 34560931519)))) (node (node (node (node (lf 99975) (lf 34559353537) (lf 99975) (lf 99975)) (node (lf 31317118601) (lf 17065010286616) (lf 31317118601) (lf 31317118601)) (node (lf 31327621831) (lf 58530830) (lf 31327621831) (lf 31327621831)) (node (lf 61197991) (lf 30776) (lf 61197991) (lf 61197991))) (node (node (lf 44899979) (lf 214345) (lf 44899979) (lf 44899979)) (node (lf 32662447763) (lf 14183613110296) (lf 32662447763) (lf 32662447763)) (node (lf 32132404879) (lf 27952979976) (lf 32132404879) (lf 32132404879)) (node (lf 17349582640332) (lf 34411153468) (lf 17349582640332) (lf 17349582640332))) (node (node (lf 27955371148) (lf 219513) (lf 27955371148) (lf 27955371148)) (node (lf 8739122729) (lf 7259960408300584) (lf 8739122729) (lf 8739122729)) (node (lf 45651) (lf 12251141530638) (lf 45651) (lf 45651)) (lf 8813030826419378)) (node (node (lf 15889) (lf 12388846809104) (lf 15889) (lf 15889)) (node (lf 25954180767) (lf 17341768319030) (lf 25954180767) (lf 25954180767)) (node (lf 25475661) (lf 67192868) (lf 25475661) (lf 25475661)) (lf 17625670871256))) (node (node (node (lf 51712645) (lf 203023) (lf 51712645) (lf 51712645)) (node (lf 16012837) (lf 24174422040) (lf 16012837) (lf 16012837)) (node (lf 53843595) (lf 108088) (lf 53843595) (lf 53843595)) (node (lf 32407670473) (lf 32798992446) (lf 32407670473) (lf 32407670473))) (node (node (lf 14038137640068) (lf 209233) (lf 14038137640068) (lf 14038137640068)) (node (lf 15717393941) (lf 17345794844696) (lf 15717393941) (lf 15717393941)) (node (lf 13040393745) (lf 5850795049756684) (lf 13040393745) (lf 13040393745)) (lf 34288819943)) (node (node (lf 13904389) (lf 221567) (lf 13904389) (lf 13904389)) (node (lf 16524273195) (lf 17477328748584) (lf 16524273195) (lf 16524273195)) (node (lf 108183) (lf 22855832596) (lf 108183) (lf 108183)) (lf 34021435061)) (node (node (lf 20003) (lf 10877029858320) (lf 20003) (lf 20003)) (node (lf 21998972991544) (lf 8458018995867712) (lf 21998972991544) (lf 21998972991544)) (node (lf 48671) (lf 8385585177187366) (lf 48671) (lf 48671)) (lf 129661))) (node (node (node (lf 43848327) (lf 211245) (lf 43848327) (lf 43848327)) (node (lf 14910510631) (lf 14592978742296) (lf 14910510631) (lf 14910510631)) (node (lf 28105348749) (lf 16797529598002) (lf 28105348749) (lf 28105348749)) (node (lf 8742248285587624) (lf 67233908) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 21378702983) (lf 211297) (lf 21378702983) (lf 21378702983)) (node (lf 32930883237) (lf 6767377853209630) (lf 32930883237) (lf 32930883237)) (node (lf 32401366733) (lf 27954028556) (lf 32401366733) (lf 32401366733)) (lf 8953355323415726)) (node (node (lf 48049811) (lf 27700010008) (lf 48049811) (lf 48049811)) (node (lf 17070645) (lf 17065815621678) (lf 17070645) (lf 17070645)) (node (lf 31765065) (lf 17616115622932) (lf 31765065) (lf 31765065)) (lf 8883330578753716)) (node (node (lf 7394315783) (lf 13213492084752) (lf 7394315783) (lf 7394315783)) (node (lf 30789702341) (lf 8458432386473032) (lf 30789702341) (lf 30789702341)) (node (lf 120551) (lf 16377544472614) (lf 120551) (lf 120551)) (lf 17626208790748))) (node (node (node (lf 27015844487) (lf 212283) (lf 27015844487) (lf 27015844487)) (node (lf 32123999887) (lf 13769684058136) (lf 32123999887) (lf 32123999887)) (node (lf 8317833031813260) (lf 8313700577454088) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 8812479994762410) (lf 27938289720) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 7259959083209862) (lf 207215) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 5588619561984091174) (lf 7261196016713758) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 124627) (lf 17624971929612) (lf 124627) (lf 124627)) (lf 34557254377)) (node (node (lf 41760395) (lf 26218119214) (lf 41760395) (lf 41760395)) (node (lf 8740691487) (lf 16516863017012) (lf 8740691487) (lf 8740691487)) (node (lf 114397) (lf 11429460593700) (lf 114397) (lf 114397)) (lf 127609)) (node (node (lf 15829951401606) (lf 13215362726936) (lf 15829951401606) (lf 15829951401606)) (node (lf 54366919) (lf 17345794850900) (lf 54366919) (lf 54366919)) (node (lf 61196997) (lf 8386135469876266) (lf 61196997) (lf 61196997)) (lf 34291441343)))) (node (node (node (node (lf 13351210519684) (lf 17695061958848) (lf 13351210519684) (lf 13351210519684)) (node (lf 15965644998792) (lf 23369112600) (lf 15965644998792) (lf 15965644998792)) (node (lf 31329723081) (lf 43034148) (lf 31329723081) (lf 31329723081)) (node (lf 64868007) (lf 62446648) (lf 64868007) (lf 64868007))) (node (node (lf 7118946179815563) (lf 200011) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 32527967890) (lf 17069842143256) (lf 32527967890) (lf 32527967890)) (node (lf 8389164252632206) (lf 67178504) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 17075330639) (lf 34420609084) (lf 17075330639) (lf 17075330639))) (node (node (lf 13380115) (lf 212349) (lf 13380115) (lf 13380115)) (node (lf 16255315497) (lf 7471616398224424) (lf 16255315497) (lf 16255315497)) (node (lf 42567) (lf 8177087061991438) (lf 42567) (lf 42567)) (lf 16808995429)) (node (node (lf 25443865) (lf 13763241586704) (lf 25443865) (lf 25443865)) (node (lf 34275684015) (lf 17343110479930) (lf 34275684015) (lf 34275684015)) (node (lf 32815701) (lf 17616119817252) (lf 32815701) (lf 32815701)) (lf 128635))) (node (node (node (lf 43330181) (lf 214297) (lf 43330181) (lf 43330181)) (node (lf 28604971) (lf 14180391872536) (lf 28604971) (lf 28604971)) (node (lf 105037) (lf 55412804) (lf 105037) (lf 105037)) (node (lf 31333388969) (lf 67209284) (lf 31333388969) (lf 31333388969))) (node (node (lf 27418237572) (lf 217429) (lf 27418237572) (lf 27418237572)) (node (lf 7664323093) (lf 33855422488) (lf 7664323093) (lf 7664323093)) (node (lf 10891858449) (lf 5992632050796556) (lf 10891858449) (lf 10891858449)) (lf 34288819887)) (node (node (lf 28635900549) (lf 26210254864) (lf 28635900549) (lf 28635900549)) (node (lf 5660817894048289818) (lf 12530323844142) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 126663) (lf 8596688995374100) (lf 126663) (lf 126663)) (lf 34022484661)) (node (node (lf 13914661) (lf 6133644954980368) (lf 13914661) (lf 13914661)) (node (lf 67207870) (lf 14182007217216) (lf 67207870) (lf 67207870)) (node (lf 25473617) (lf 31182082086) (lf 25473617) (lf 25473617)) (lf 13378667731269692))) (node (node (node (lf 52240007) (lf 216367) (lf 52240007) (lf 52240007)) (node (lf 8468057615) (lf 17341768297496) (lf 8468057615) (lf 8468057615)) (node (lf 29717011141) (lf 29981968444) (lf 29717011141) (lf 29717011141)) (node (lf 8742248285049000) (lf 16791473516594) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 27824824975) (lf 218465) (lf 27824824975) (lf 27824824975)) (node (lf 32796664996) (lf 12390737405982) (lf 32796664996) (lf 32796664996)) (node (lf 32401366673) (lf 32785885196) (lf 32401366673) (lf 32401366673)) (lf 15195757137)) (node (node (lf 12528190825606) (lf 51167256) (lf 12528190825606) (lf 12528190825606)) (node (lf 31285) (lf 12531129150516) (lf 31285) (lf 31285)) (node (lf 65385173) (lf 34398564372) (lf 65385173) (lf 65385173)) (lf 31780407)) (node (node (lf 24607806119) (lf 14038125811728) (lf 24607806119) (lf 24607806119)) (node (lf 30788651653) (lf 8458432923343948) (lf 30788651653) (lf 30788651653)) (node (lf 120515) (lf 44593194) (lf 120515) (lf 120515)) (lf 130687))) (node (node (node (lf 27022140041) (lf 209815) (lf 27022140041) (lf 27022140041)) (node (lf 13080233331854) (lf 25795002392) (lf 13080233331854) (lf 13080233331854)) (node (lf 106063) (lf 6907425195051016) (lf 106063) (lf 106063)) (node (lf 29678157) (lf 32779565112) (lf 29678157) (lf 29678157))) (node (node (lf 10876100109) (lf 215409) (lf 10876100109) (lf 10876100109)) (node (lf 25683644055) (lf 8738939655454750) (lf 25683644055) (lf 25683644055)) (node (lf 6128983214411523140) (lf 22317386766) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 17624595028200)) (node (node (lf 31245) (lf 26222837824) (lf 31245) (lf 31245)) (node (lf 8471211551) (lf 13218583966774) (lf 8471211551) (lf 8471211551)) (node (lf 113307) (lf 11704338502692) (lf 113307) (lf 113307)) (lf 13237654830231608)) (node (node (lf 5513169417) (lf 14589757504536) (lf 5513169417) (lf 5513169417)) (node (lf 54365831) (lf 17349552955488) (lf 54365831) (lf 54365831)) (node (lf 62245541) (lf 16790399774762) (lf 62245541) (lf 62245541)) (lf 9024756338244798)))) (node (node (node (node (lf 18092549) (lf 206083) (lf 18092549) (lf 18092549)) (node (lf 15490603) (lf 14179586563096) (lf 15490603) (lf 15490603)) (node (lf 8177644761352328) (lf 29973575716) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 16270021223) (lf 51415100) (lf 16270021223) (lf 16270021223))) (node (node (lf 20193805) (lf 210255) (lf 20193805) (lf 20193805)) (node (lf 7664330277) (lf 27674057752) (lf 7664330277) (lf 7664330277)) (node (lf 10892384841) (lf 13487288907784) (lf 10892384841) (lf 10892384841)) (node (lf 17074789935) (lf 34423760956) (lf 17074789935) (lf 17074789935))) (node (node (lf 47000211) (lf 219517) (lf 47000211) (lf 47000211)) (node (lf 16255314473) (lf 22573773864) (lf 16255314473) (lf 16255314473)) (node (lf 6165082517612825622) (lf 11289874155540) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 16271059509)) (node (node (lf 33305) (lf 19352530960) (lf 33305) (lf 33305)) (node (lf 17480567057582) (lf 32241664058) (lf 17480567057582) (lf 17480567057582)) (node (lf 64093) (lf 34402758692) (lf 64093) (lf 64093)) (lf 32302651))) (node (node (node (lf 69127) (lf 218397) (lf 69127) (lf 69127)) (node (lf 28592653) (lf 17066620905496) (lf 28592653) (lf 28592653)) (node (lf 14651005453) (lf 61974124) (lf 14651005453) (lf 14651005453)) (node (lf 33481411273) (lf 67215440) (lf 33481411273) (lf 33481411273))) (node (node (lf 10615529999) (lf 213335) (lf 10615529999) (lf 10615529999)) (node (lf 15719492133) (lf 17486992433176) (lf 15719492133) (lf 15719492133)) (node (lf 15192072777) (lf 22316862476) (lf 15192072777) (lf 15192072777)) (lf 32139746991)) (node (node (lf 14592727393412) (lf 26219669528) (lf 14592727393412) (lf 14592727393412)) (node (lf 17070651) (lf 7261198164197422) (lf 17070651) (lf 17070651)) (node (lf 111193) (lf 25540197396) (lf 111193) (lf 111193)) (lf 34021427925)) (node (node (lf 30783392389) (lf 6767375974161424) (lf 30783392389) (lf 30783392389)) (node (lf 101059) (lf 16518473629760) (lf 101059) (lf 101059)) (node (lf 58983) (lf 22295900198) (lf 58983) (lf 58983)) (lf 34560407277))) (node (node (node (lf 70153) (lf 214325) (lf 70153) (lf 70153)) (node (lf 10633247847109670) (lf 27400369176) (lf 10633247847109670) (lf 10633247847109670)) (node (lf 29717011085) (lf 16386402865235) (lf 29717011085) (lf 29717011085)) (node (lf 65919723) (lf 16241715607602) (lf 65919723) (lf 65919723))) (node (node (lf 23529856647) (lf 209251) (lf 23529856647) (lf 23529856647)) (node (lf 32796657812) (lf 8949358694788126) (lf 32796657812) (lf 32796657812)) (node (lf 32401363601) (lf 13487825778700) (lf 32401363601) (lf 32401363601)) (lf 25303962933328)) (node (node (lf 7656974857) (lf 34142485528) (lf 7656974857) (lf 7656974857)) (node (lf 97855) (lf 24184386612) (lf 97855) (lf 97855)) (node (lf 63069) (lf 34398566420) (lf 63069) (lf 63069)) (lf 65400551)) (node (node (lf 31052354215) (lf 17061789089808) (lf 31052354215) (lf 31052354215)) (node (lf 8036632798268098) (lf 17344721109068) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 30724709) (lf 27961892906) (lf 30724709) (lf 30724709)) (lf 13449173378055230))) (node (node (node (lf 13766479907972) (lf 220481) (lf 13766479907972) (lf 13766479907972)) (node (lf 16380782791822) (lf 17480549957656) (lf 16380782791822) (lf 16380782791822)) (node (lf 6020685853485732934) (lf 11425702497288) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 32408721101) (lf 16799258171448) (lf 32408721101) (lf 32408721101))) (node (node (lf 4463113) (lf 199029) (lf 4463113) (lf 4463113)) (node (lf 16930540709014) (lf 8950870523287582) (lf 16930540709014) (lf 16930540709014)) (node (lf 32940337813) (lf 11701385712654) (lf 32940337813) (lf 32940337813)) (lf 17624594501840)) (node (node (lf 5155429569463331854) (lf 28505325652) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17062196767) (lf 13218592358454) (lf 17062196767) (lf 17062196767)) (node (lf 128723) (lf 43022372) (lf 128723) (lf 128723)) (lf 33485089513)) (node (node (lf 14103629321) (lf 17338547059736) (lf 14103629321) (lf 14103629321)) (node (lf 14114132549) (lf 17488603052128) (lf 14114132549) (lf 14114132549)) (node (lf 29151847) (lf 34404333610) (lf 29151847) (lf 29151847)) (lf 34560932593))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d68eaa81860678178dc180cc70680c606334c8dc23efa05f7c591e5813cb668134a132758a11816ca2a28985e5815c9d22a2826638f8b3227d5f632759f617afc9d67af60531e788dd813cffe35b8fed47cd1f647c604b2d28d0e3e55fa32c48f967e88d0e21a60473af8c5a3c560436d499ee12a9b7580fcc4a3bc4a0b1e98a0980ecb663fe8eba3fa4a1339a8a1175edb6e1039d7980dcb4a3e860330e685e542bd1f642b602f2d28fa580aceee17ec5fa48b60272a98b3e274825638c89f67fddff63bb4e8b80885b23988e8a2ed602309b826a00b601f3118819806cb463e960172158b11804cd6e40c45fb48c920d17dc5f629d85f9803d07e46c923d802cf3638da0071a38f69800d00e1da5fcf3b48b664009fcd7ffc9d238c89f57fec1a20885f2b2bb8ade7ca5ff7765920d7fcd01a1dc5fef3aa9ef17fac5e27f9c66a4329fe348c90dd431d24a4315fdf35e9fd57f6df16482517b492917a28f5fd73b18ece2ed50ff44090fd7f4d256451d1f64515fcf3d18fe97f2ce862d18f9d755ceae1869d557f1ca8a7f0cb3e2748e323da82ea27d5d731419d717efca9e3118ef17eeca9225f8b717edc1ae7615fb33d28f9d7ebc9ae24c5fab3b08f1d7e9cc722ed9fa333e8f4e3e55f9f2f883857b4ded24915ec32da87167b080960c45ec32da87167cb9ec20b6802d284cb462845f9b06c9d857e5cb0e3e750cf48590cd41bd21641b5f933af8eb62ed5f8f48c922e3db5f8b2d987263fa8b0e0c25f873d58f522ed5f8301882727dfc02205a5f7b2778f523875f772f58ca177cc9d677c5f7312a9c4d7dbc1ae24a5f6b2758b422845f672758a117d8c79a2825f5f26888562365f5b2f58d157d5c84a2395f532758a0946bd1b246b5e9f2d28cba3729e9d7d3c23e1485f4b2d9873635b8ff17b8cc727b85f4735e8d862ed5f373958e762ed4e674018eba2d98e4e3998f467cd5f434029f3f1c987697cec50672d5f373f99f333548d5e2ed5f2f2da87167cac2a60c25f270b781920c150d344090d17c8cab23228f257c7deea4595f1b4679f1749292457c4cb4a3438fa17c3c6aa7b55f0b2d68eb21b68fb5733c6ea7335f073ac86da7bc5f031f788417bfd23248b5efb48d9ef627d516b45a8f6a48592357bdd21645a5ef32d68f327b58fb67bbd22e7bad232493506b459923241a5ee73048fe5763dd8e48b5ee33ae8b663168bb63d58d523f95edf2758e727678bb541ed23241e5edb46b91b24875ed73cc8f697b4d24a41d5ecf3ae9ecb39e9ec72ab8f1d7b0c2de0c25ebf2d0879a2834c2f30c8c2e29e5ebb3b48fe9794cc327945eb72ea824614b5eb302783d97abc06205a507346c90717aac06275381597a9cbd63275ea32f68c9d7a7cbd6346416f0498b11059c166002816d7a6c3021ce5e974c59e930d294197a3c3424de5e8b3048d91168c23e1689dd97a1cec27a0cab23258f2179fcb1275388a605a5e7b05a9e7722a88d22c45e731f8884179bc23e79ac06209c5e673058bb5798c7e600b5e5f2e78baa0f8801a14c5e5b00580220f88ba214c5e572aa8a79794c0b60f74f2b38385253c6cf1a2938f29793ccba3455d6730a80aa7595e4b2ea852d791cbaa3645e43334844d78fd0161d95e3b13380aa1149e372e783e140dd0360005e332fb8d1578bc1121155e2b0449df5480ccd62c447cf1df88ce1f350b323188a22c44fab48890b13e6cf9a2ba8fa902bc0ae29e51db1df87cd443c0b629e4e4b3048ca11e5c7761e58e4a44391da4805e27331838a788c00a1155e1f0198381781c0aa0f651bf0f483d60059e05423d22242350432e2904246f5e1b0198391785c06e784cbf60e449231e080ae2488c261fd5e0f32f8cc22c45e0b0aa8605781cb9e1145e031df80762fe87c577fcfda40b5dfb1df80762fe87c977dccc61155df32ab8a1577bcb4223548eb0058451237c8ea2b988dd77ac85e238510b4819109779c0762fe8389778c0660565ddf336812a1155ddb383852d775c52e349c00e0e44d1f3478b9234943630d8808e12683a5421d24a4215dd33048c99076cbde32641d70758016076540b19286261939409773c62e194948d772c08630083a5771c11e770ccc61165dbf484921643e5dbb486912347d912132bcdea32accae2e38ca976dcb627605db31349daf3348d9576add6a0c59da70b7802d211c7e21f983e120ec8462928839768cfd640b5d9f3338cca2c45d9b4689d9748c9165764c2de04b5d8f48c91a1762c84e222514b2198935411d0464525d872d887de215899a24a5d831f7893175fc8562355d7b63e99120fe9921367ccd21164d9b3678b9e3665d773b4874575cc2d21a2866975bc126115499720087922659106489915175ac29a0b68315759c4e60f85d632f68c99757cd023448bb5756c60e1b09d5714185e119dc50619d858d754caa618c8eed5b3c30a0b682715acdd525ac970218596cd754d4f652a860e51f56b318d86225ac5d4f04381162c45d4b01b8391) (ReplayFast.packedGroup 6 0x887ceb28514c833208bb5886cbfa476621745191a9884c9427e9620f30e8ee5882ccba34662070278429872caaa2d18d0e26c9ebe1e6a1c9880c7320c25ff77fd89f587fc06a1f15fd323f9fd23ec61fb29d830987dc2a63b4873217f61f32c188e587bc3be3b58c3587aced21cc8ff5874ceaa87461e70068271878e0d62c461df34c8fb9876cf323ec61d728e8eed874cd2e3ec61cf29b8f25872c8d6237885e871c06205661c32168bb586fc72a83a61bb757885a23561b73b2851a38761b32b38fb186bc7aa20d61ab2ed88623558925869d24e7bfa0f1868caa6190a0d9867cf32866ceaa3ec61970088271864cba23a3424b0a78249863c01603d618b3cea1873aa8fb5247dd9e2478869828c63282861831f78929811e0468358f9d85fc85e236617b294831585dcbe6345617303b8c92089822220e806a85bc10a05a52230aa922185ac0ee2ac8c9684961670c38a762c38ff5858dfd223f593b0ad9939857c73680e615b27c9d964688b71855cada49651fb23f8dba411d04647e61531f5a01d853c29a00b614b3aaa1473cc8fb57c3cab23259f0e20f424b1458249850ce223388f7184fc8562494ea31f589053a5cea22e58e9584ec29a092613745e9161462cc2a0f8503f40f9189840ced23fa60f72f787c583ccb3e3cd869a3da60eb0eb8605782c3ba78260ab0448169827ccd2115603301d8bfa0e45fc33d18fe57ebe1023f95fa721388fd7d5cc962109f0f29b8f217b8df527d9826e1f15edf21589297b0cd321c18fbd773c89a2c45dcb325883976acec23c856cf1f78831492c0560178a0d028c0a229e52331ec9f51489c06e28552230a7802d485cf5e83d52132d59f55481cc5a7e951f73949edd265d00683a47771dd8995478cb227f051cf827a0a92f3c2a67b047972f38795472cb6a76a51bb2da96cd46dceb280c51b34019ee119dc60e19d519b160a0f1440cb627eb4fc32cf9f0d192c64a77345130ff9dc90d9c36614443a70d783a51e4c7761e449032d5890127dc9d227d49ef27489ed2dccb522dc4fb72d68fb50bfcb5e0bf4fbb2d68fb93eccb5a3ec490f2d68fc1242cb5624349072d5890923fcb5623f43732d589050d6c35a0dc50eb44090e92b6d1b22b6512f46c912d41fd1b241f512746c9125000d206000503b489903940dd22640d51074899105465d226473513747d9135426d1f6426517f485917d464d21648450bf48590bd460d232460513348c913142ed23242e50a348c90a1461d24a46150db49290d942ad24a42a50ef43b91e1463d0ee472515f43b915d444d0ee444515b4669159418d19a418505346690512e2d2222e2485348888512e2d1b62e2518b46e8b892b6d1962b651874638ad9460d1922b64a3f4618a3d45fd18228f512f4628a3d44ad17e28f485344a885140ed12e214400340e80010eac35e0ea5fbb2d49fb97d8caaa2d09f613efcb5a3ef5d533ab9d51282cb462825ee72d99ee5813cf468135db330a9db1452cb6245247bf1df87bd1f2c77e1f24e1f2778e1d092c9e20924a1b2758a19283c9d62834a172758a1521ac78621a47c31df87c11f1c77e1f1492b2d889291fdc7821fd492f2d8892d249cb6224949332d8893124dcb6224d4ff72d98ff53f9cb663f94fef2d98fed0c4cb6a0c443072da83050c2cb6a0c24feb2d98fe93fccb663fc603b3d1a0397f3c71a7f35f7b3b19f7975acb6a75a61333c78f1a8118eb67e9612f3d58f523579ee27cd8f190c5cb6a0c5612b1f88a79849c7de26a8841848cab2404a11f3228f15846cf463fe8f9d0c3cb6a0c361177f68eed844c05203c610f1cc9f29842c9b620d61072e88c9d282c9d639f8a097b9cece7b9610339f8e5a7cc60ff33e9fd583ecb621f78a7983dcfae3cc902a3da8c8a3888f2183cc5761619b317c9cb6a7c9608f1e28835623c9ea6235efb3909ef9447cdc2823911d44ed1b244e5efb2748b3e1ad9ef983bd17248f5efb3da82667be60eb3c78f263959ee1839c192067802d838c83a20d8bda3068c9d7f0ca967f060df18b8eae3bb60db3aa8f322cf86b638d9fc380a8f6948bd20e3b951673aa8f322a28e323bb920e48c916648b9fc176fddbe1d760d73d38f4a2ed60d326888d5833caee2c38fa5832d2164476077404a0763c660c7341a0c5420d10242060c733e8bb5830cf461cda04d82fce5e3a09f3182ecef248292474928b5a4918fb582dce6e3c75eeb3ce8b5a1bc8eb23ed50df7ba90dd82ccf3a1bc9d7182bce6e3c65f5736e88fe3389f5582acb6635a8fe63fb8a6e3b4873a06c9fad7dbcb6a1f789aa7db60a718ba0a33ab8ef17aecb6a1cc9eb9827cb6a35a81ae3f98a6e7eb5d832da9d81826c15600b5d830719d8127cc9d227c60971f58819824cdc6484a08f48591ed284caae2845e9f7a78f99822cffa821ceba3c7608301b827581fc5ae81c85b140fc002466903d81ec9be08860773728f9981cc06e0e2517346c917144fd24a44f606f39b8f9d81ac0520566063)) (q (ReplayFast.packedGroup 6 0x28c8b7288588fd93ed256496914646b88fe2888b7193dca9225f924593cd9926bf847e71264ef331a4eb2fb8d19939c06605a64e30d093d58f3c3425005b830d093f56cddae28f3960d6b8c3260d093f9640c6165c658f36409b366b883f663c59036e083ea10099016e0d9360fb9b81499d2664b4835249d51db2d18b4a47664df2fa8bf23e6649f927840a0fc98f9927e49e63864db6c7847666c64d7711a4d36c3845e6f062d7334a2d56fedc4666884766c35b472d28d123e85af301580fd6bbc5be662c23e14c59776629aee661846665d5aef11c9aed662d9ca6d184626fe597b65e846a11d9af165ed98a1179979933c00a0088275932c0060068275931ca9625ca31d930c3f26bf64bf009801205a64bb4c18c464bc64b76ed9b021179c3992ccbee0e264af4c092f225492f992acbf60e15aef11f9aed706ccd278b5a8b7069c36151854214f9c9e6a29e166c764a775b8b11627d89e3bc64a39068225927c3fe6b6649b0d09429925dd4e9068159924d3820ce9445923d0021db648b00a9fd5921e3a606b8d95920cbee0e1647f018827d91ecb3a05382f591dcc163b6634f3eb989a8d364735348e3653563e78f98b71917ca720a682a2917892991bcb1e2dc646b1c9a0e5919cb1e25c8b71918c1c2917c1ba00b645b01b8a19915c06e01d8a0d914c79a8d95faf3e89fae3e74ac72b188fd913c3122c28a7224d644b2f98e91910df529109f65911df667d4823e910c07209c643f26f8c92210643b26f9e0190dcc2e0f8643329c82a224a886600b642f2c283157afcaaa7af642b2aa8841909cb9e32664232bb8309907d00e7cf641b018806a283616334f87d6213a16224360e78f4a0e5905e14e0c160ff64282b66975faf3d1a0fe7eb641310f9bb1903c3b213b60e78399da78f483120c382a2769640b7f58ff1901c196068802d900c0e6036802d8ffc0668ce63fb3cd8f698fdc10a07463f323382258fbdf867f7cfea7f78fed8fac0ee08863e77ee8972262895a519946a4c79fb651b63e33ce92458f7cb0623563db2948a7220f63d71fb81a624a636703ba3658f4c2da0a6830984ec2da84e63830b5868e3cda3813ddceee17e8f758f3c31a55a63cb0ce93bd471d4ae14194d5414cc56035c0d641491c585cc9be85c63c782c90de7ba63c30b68b118efc91227163bb250a3b721383714e2c33a0d093898ecc34252763af0ce83424ed614f0a8a14d8eac1aa0c3638314186ee7f9a3818e9c71e06a83118e8ca4e2949f8989fe27e3bc639f1c98fe98e6cd6e37b63973cd8ce63db6393071830d8e0c2928e0638f2ea8d198e2c5061bb868e72d63873909ac58e0c6ee755637f2c8a0298decada48f63771ba843e70044df1128456137a3733d58ff5430c9f6430858d8dbc4de112636b33c8f6d8d9cc9226f883980ace3680a636338d8e325b6635f8d7a3626ec847666063631178462664635f6bf997211a9ae98d6c45e1199c498d5dc5266b846a6f3482f2a5882d8d4c1b2088634f3ac94a98d2dfda3bc5f1b3ef9f1a2dc482f2a28aa6554481f20b881e29e63473068c1629e4a872a08a8e2a195092a6d55a2a697d98cdd5668cd96098bbcbda8bb63430cc832e4c7633f1179bd1491d2462dc633b2fb83918cdc32a4ee633306b83058cbd38656b832a51d632b2da8b661d2632783b9ed5845ce363cca1163ed632346b8b718c7ceee627deda2dc589b3aa8eae52c58433aa8eae5c8583f002845160ed83a62c983e156989960ed842627857e60e5843154854a61050d3434925d430d172430631b38f8e36557602b80aa0098c5ce823e6631335b8ff175fcd0e75f630f3cc86fe83c9eee3ed630b35b8fed491d24646742832d28d0e235427b0a0800e09e630738c8eed8c0cab2322883184bceba3faa12e3fc62ff00280f58bec7121d962f734c8fbd8bcc11e00b5e3b0479e398bbcbd63e662eb07189358b9cf327be62e33319e318b7cf3a1be8fb58b6d19275462d704484518b4c99e24b62cf1e18b113a8d13e3a862cb2fd8e8d8b1d01e7c862c335a89258afce4280162bb1c88d8a3fc62b73b0900a8a5871a3c98fea3fc8e763049f858accfea3fca2968abcf263d58f523048bda2ed62ab1bea1dd8a9c11e11462a30eb8429321cc6e3218bb58a7cbe632e8bb58a6c3ae10c6297402a085801cf3680162931398d958a3cc963c94d8371b89ea6a24d773608d762ed628b2fa87c58a1c2de06e83058a0c7f629e627f44b921d89ecba23a462772fc87bd490c66a43ad0ea49062733828e9189bc10a056626b1868eed899c9aa898c7de249625f2b3888d83fcd0683f625b2139185895ceb6387625334389ba37f47c301a87c1893cb0a23860af323a0ad892c06a2fc87c9891c7d67e962433238f25856cb1a2a089661e3a15988fc1a600b623b3238f1984cc7ca2fa88e106fd01284c41b706d81be00b6237314a0a588cc1ae0885d7f2679d7d88bd00688aceba3c949973ae8995889cffa3d1a2233ae8fe5) (ReplayFast.packedGroup 6 0x2c467332d99dde0448b123d584559cbc3ae13b672b383a6c19c9cbe62fa8a1964ed93a6a967231c687619c7c84e2508d3e93e8fbd1f9c7e6210671b331844d9c5c94291b623f4038771069c1a6088419b066a23d9c4e7121bf870e59d67135d286f65a961173aaa115589c64219496258b6e2da48d670f26b892d9c2cbe63a3670718c8eae46490ce75485e29c0ce2214085b19bfc7ee24d66fb35c81b224b5e572d887de79566f704784fd9bcc43e6f4620788184354d5c3524d566ef1f88c359b8e6e61a5843e9b866eb1be92459b9cf369b5620788180f59b8d0ea19b66df1bfa1899b6c71a80066d71a5a369050ccf2050888d9b4c9425dc66cf1c981ae0c366cb1c990219b1c7de219626b3aba2699b0cbf63a466bf24b89361f789cd9aecaaa83e66b71c8a48d1a1c6869acc43e19b65572fd8fa53bac5fa3ba56fb1b586ca5be55bf95595be57466af34da3b5824e0923bc625f2afa25d182c52e18266ab3188c7a7e166a76c4a35a6f166a31e089da29e669f6c69c921199bcd66bd9ae27a99619a6cb922e78ca59a5dc3e6c1847a71965ef1f9a5ed741e4820e18bf63e55c2370f9c5227a9a791d5dc361d69c551d4c7521d6875670e475370887527075cfb7419aae27a9cf956fc6ca56f66934939fe219a4ef72748b2a4604eeb3ba8a263bd668f16f85aa38385314b3d2ce00b668b06ca68726aa1819a0ceaa3ce8d2e7f4667f19e875d99ec2a61ca831199dc1b236289318fac9be8fa66732c2830556fc6c21b395bd99bc1a203682118e5cb368e544df04784dd29ac71229a65970c8a595954c6da95457975e39795947c95a947652b101a5297b0ceb27b060af0a68305159c5761594a9b20b8a99828caa68284853404a0ad1dec77a214503b1de90395b3cb1a5b35f0b3cc9f09939c11293962030a9a201385ce162ea8ba23658e1a3fd5e171699e15282caaa282666b3ce86ce86166677ee897e46a91f237166633b38ec67e19f323fb5e572759e55247c94e1f588fd048cb12048891d997c5be16a8e0e3a346831a0a395996c93627066574058e6e3e66653407877145ace4245a63238c8923d45ad16a27d4f674939efe3d9664f1c484fd992d00a1c8876d991ceaa8f86643364893598fceae186a4c72c7a4c592ee4ba4c05ceb0c99ce998ecc8e10c66370c692c998cc33a49b662f0048026056816a0a0c9ba0a0662b0ce92ad989c36a65d847a65e42831df87860a0662326ba619987c77e1e18b4a34388e5986c7861e0a2c18c0c77e1e0a301985caae28366130d09291927c33e4ab5ceb0c692ad6e7dcea1729b9d219c19a219892963cd00688856cf2a08b712b5c9a65b3466792798f1198c6662b58661320cc6a320660f3048cca2ed62af3fca2ae3fa636f047a36d29ac3ae29a581f615988a12a981d982e5c66209e2a60dd86a60d845e615658b005815962ccbda3c18ca5620d86a60d847a62047cf01a8bea1f358af4e7976625b9759356cd663568bb560ad82a62c89ea62b5863618a589981cb622daa603001800a07765ff4079b3597ec34a4c465f7112844e002a5dd97cc11277043374fb833655445130838df10d7c35e14465ef0ec80b997ac20e05665e71158bae00b65e3019a4b1977cb920e265db0448449975cbe2974c0660e265cf0cf834e4fc65cb30783d5971d81660d847661a65c32d9902696fcc8e40a65bb2f8842295ec05a0e2441f107a57996dcb9e34665b337a822196bcc1e7a9580f0bb82ea60365ab0d093fd969c32655b65a3584831a55b5ea73779ea5967c7121d8659b4bb83264b0658b962a5970c6832653b65932e983ce00b658f30783dd618d86261a658b2daa58757983424f76583578878e575654f95395f195fc6fe5bb657b307a57702783dd95cc34253e656f30a83d529aca6629a860595ac0aa0f4567f1c39731568cd2e568417b59f817a4df656730783d9958cade291859a1679f65957c6be1d8655b0d383464d765571b986da1b395b1563c32656365531c286f2570654f1bb9731952cc2a0f665470d295e50eac0860ea65432ff8c5594fc0aa13881dd94ec08e12ca539618c75a618653b30383a594dc3265e2535304281cd463d18e425432b0ca95924f283524d4432b0ca832e0cc93150cad41a0ca937994bc31a94b65330d093c994bc326506638730a9e05717cc4a18b9c25159c56615b9b49129dc5e6f384a672645df099a385176c5de28e85d994ac40a644652716b8a0616a652304784ce114629332e8c2a37489128a463ab78087c60178435209c82678060b71c7a3a95ebd01682d579f34f8fb90cdc32e0cd94e95e5d79e5e5894e5eb5af715b85426bd578f25c978d947c94625497915e3c95a25f978d5e7c942259979d6bcc09a6bc651b2ab8b4639a9f51358cd621fa8925945c7b223561e32d2a1e1944c82a2f7805e1f2650f2a4894e2dc650b08e811a00b65072a48b222dc65035379f6253862ab3cea2a993fc2a61c58311885c95a34ba4fa3ec8a26))) (q (q (ReplayFast.packedGroup 6 0x97bdf86a084c7f31f8c667e1630b2c8a85148cce722ab923182bc0e297b56fb251a6ad56fd6fa56f5e5f1c8a30927bca8227b4cdb0b6a0ad04accda04a5e5b17a84ca7969e5e1165fa38b39fa1925c9d6925520740492056a2c5366a2616324fa16190cc29a90c612f401a12d1ddc03e1dd46832cd8681a19e86623667833ae900a9e069571c8a30a35ba3123d58df63429fd5a54cdfa22c8deda53c85a337694b39a9f61a51caaea514e9f1678e0e3a769474058e6a7ea61cf292a1cda50cdea37788dda4fcc661f8883118dc6361859705a4ecd6e63c693734aa8e5a4ccbf63a7692f7ee94dda4ac94e5376667313a6651acc6b27c869273318d15a48de169da8fa51ecde121ec8391a47c7861df88e5a46cf323db6917362a8e5814c9b681466ff401a0855dcc7ea24a51b718a91b55d7c8569bf517745d97725d7517725f9175a44cc8210d630b403a3097c8ccea3db52177c88ab2485690f2ab9f691c3c70e5e7690b00780261e081ca24a6907407876538ece3a40f56ab5aa9462186948da40ca72181667726aa6759b1c9aa9b14c5f31d8c5d5bbc6f65bb68ff2c8a009317cc5e2ed68fb217812d8b3c9da8b368f311a9bd18b2e2ca16a5393a3c9392262975da3dcc4636e68f3260897e4e868ef2c89ed5a3acd0e26c88d5a39c1b2a38c9a289ac85624b4b1b754a26a518464f193948927bcb1a27b68df27889de14c681b215a81a24d68533cd8ceaa1468db215899e23862d3215a2d1805cb6280551c31ed8a0d441cc561e49106470481b0318819a35c856266a2618b0c856267a2c1a34c9ae8b068cf1f79db9a31cd36484577325f9771a29c6925ca5757a29924d45dc95a5d5508345d9082a3168cb1fa8a79a31c6ae91e68c301c88359c7cb1e9c766d325ca6d1829cc4a82964c7388a4c57c4cf463ff9f1182fcf463ffa88282f8fe5a2fc25627d68bb25488fd240c13224051cf3d191cda2de4467de61bb7538169396cb4a26d80ee7d8879a396883a31ba1ba32166639988fe9a2cc7b628668af215a3d5a2ac97e25c9751a29dfe219b57732539771a28c06e09f689f189864e528689b24e821da25c3ba02e68333ab9fbd1b5c6d6a0c689343b909582eceaa82e688f01b8381a22e1b6a21dd5e3e94903084822605c893a24056fb1b996f999dc7de99d601b3a1a019a20cffe3d1a04976ec1b235c9101203c80e435ddba7ef46574358655204c7d624f8811a1fc0aa0f766d77bfa6d5a1ecbea2f99f51a1dce3689a687334d9045a1bc06209d686b02fa095a19cbea345627f2a986323aba27d7b7c9a27b756871bd9685a18c34252d685f2e78d15a16ccc675b5f1f8529f1e7ff5d3333a9d31a15d1ae94368531a58f6d096cb2e096684f26d879a236684b48f91ae7ee6847398a1b5a10c09600b63072a2a30588dca9e88d683f26e822584ce13223665df01981129778451a0ec9ba23768373b4872e80468331b796651ecc7b2286682f3988e1d2b6cada439682b21589a2238682703b822501ec7aa492a41a9158079891c93e89168237d1a7e1a07c3ae3b4872e1815fff2cb9ffda06ca562c468171e68aaa79880de20d68131e68839a03ca9e31187d6274a27da02c10a089631f2a5a31da01cd6e9f85047370904624161d728aa1d5a00c9be37f67ff550a24654367fb1e2883995fc62618e864e51657371c2a57d58ed63a31297359fce7f235a8d6e5a467f35f38d8a5a663639fca3625b9612b3b5a129823c93a82367f72fa87bd473cffe47367f314da36238f97dd9fbce823978bb57b9dee632667eb311a0a1798c78279856ab19086325aa67e71c3a0619f8ced21cb8ff59f7ced21cba3119f6c3ae10967d733b888d28bca2e460516b3248df1096c25a45a57333cc8f365cc67d33ab86263bb67cf2f58c999f2c84e3bd66e72cda6e5997c5be2f9a65d99bce323da41a306883b299b9e2a13d67c73a08e5e7d160133faa0123fd66e33cd8b369b867c31fc8c359efc9aa76d67bb03b88419edd14645b67b3213913e461a7af28b9fa5244c226244821189ecb8e89e67ab73b857a6ce67a7490a0059e8cb9a2ec8e919e7cc2a10c679b30b83dd9e5cb9a2e98c999e4e34632666432e987822eb8786990678f18b96ad7fdca8a7fd678b5c887025a9678713284299e0c7228c445f718185f63b2852d886c076886677f93787bd9decb922e78c9d9ddc06e0e3677333b8dc59dbc0ee10c676b01ba3396bbdaee16b67672e48b963d6634b3aaa186312a3499d8c3d20f580b230b412b04a84598e3cb968e3675f7778b119d6e75a1bf86ee5c8675b5d2870a5bc593b63799399d4ca4e294860158be752194863258b67571dc87621c6902183dc82283d5fff2a29ffd5ade75652186325ad6757190861a52c6753505862e527674f3828f599d2cb922ea8e916b4d8de96e82ba6b4673b3cca739840c71a84067472e48baa3a358df0ae82c26375627589947618f94199d0ced23fc673f3cd8f325d2673b3d9a1499cdca46) (ReplayFast.packedGroup 6 0x34b8a2e866637b8dea3957dfc30a0c181aa1cf4a2f9a08a2e49349030189f7e09d481320480be24061bf0a98ec286f64571cca7418a0e456784510f443a281aa7c34a4ce63c3278a3c182ccec229e50df3ac8f3a82c90de2435d7f2d29d7d337caea3374c5b3af8c5a3c963a33af8eb68a7cdfe8a78df946dc28a46d62af4319d5906fcb462ab8e6a06f60871c9a3a28aba085aa6cd5233769633a1a961aa5c01e00a82ae9a86a931c6860531fceba2ac8c7e3c958ff68e98fdaa3c9b62386a8b6d99a061269bb1937cb6695ba7622bfa221811e51a39a8b46937a04587ec7267979f4a2c3a1f97f9dfe61766a870c4830e29d8b0e8e76a830f5a56a0f48ba60019da58b3c02600a82e28b36a7f269a261a9ecba23295f67920a4aa3e651bb2aa9f527d987aa46e506b41a82c57cec6c27ce5faf2d18f467eb6a773949f31a5dc302046a9760755e7f22da0f5412c06a79f4c5741280cd0d8cc02315918e0d8436736b8c0e23d818a35190ee41940d3020803e2f288021e481f6034422f08b8365a9ccb429166a6f04e814e4cc6a6b2ea8d21a99ce229116a6306d91c99acdde6285467b19ea6b188acffa88a628f2ac8ec28a3645b01da459a97c33a51d6a5b8808b0e87a6a5706aa679a94e14e29e49031f5884e2409d89a93cf3a3ee41432138141a68e9a25b36a4b617985a1729849a91cf4a86d636b2cf86ba8da61b39438d3e467913e7c5a1b2247571709589f1529d7165296a4306aa0e6906924a08457170d09715a8fcaae39ea295a2fcb32a2f6a3b09b8079a8dce7aa436a33325aa057a0ceba7a06a2f8089f65a8acb462c4681b2d2a819803e00e0bd6a271beaa23493aa1f7f8a9c1a86ce5239c9f45a85e8d613a9d85a84cab283e69b72c78942a6d6817a838b0a2bb89b67afa84e08ea95e054a8168086a0f2c28aee26d87a205588d9a82c6fa34f8f3a2436a072ac88419ddcbf69dd6a031669f4d4dbd36e0d29621a1ccb421e688d56e8dd3a6ff849e6e85ff71cd81c63fd8b062c3893629c831538fce3e7fd65bf7b1a5be3c867df403a7dd929c1b6135a3d156cc0aa13383d1565ddde331a4a5444d0161dc505705fa8711b2c6ca41595b21b19595415c6c21b49599034d11241580d11b5c1f207a98c51b2c6ca1b5685f2e3a85da7fe74685d69fb63381fe655566b59c959e1bb9669a7dc8c234769f3a5a9e423f969ef6bfa35a6ec60ef06ba4fd7ffce3283ca0ee7ff69eb0b78305a79c00e14c67ab1c585316c9dd3e3b89d2d68ec4020fd9add466da3a466a7a96c8c57e6c845531549b39156c55a15185726c9455b6cc855a72869e356a831a5116317341a315355cd5689869df44f9f167e98a323ec69db3b085fd7c8cb3e1ae9f214eddeee8e5533b4ce93b51d9c71e1d969d71bea9be437a2dda74c71e1d869cf2a489669b9a46f763a46da72c7161d8533b0d09339a60e9824936693141a6927ba69c71c98761a70c2d21a4a6b1a6fcf361a5a6b1a6ecf361a682d219a61df3cca1dda6dcd3e213a4fa5e769b37aea9af2c3a201a6ace2216d69a702d83d98dfceae8df52433cd92423da67a73cd85061a3a7a5a68e97e467699b7329b4e14f9cf19c9c4666ff5fc37f59fc1956c14e67465473428bb5731ce762f58f196d2c2a60c25b2b250a46ea59919d68dceba3fc597b9c98a1a7d988ce2aaa1fd65dc4ce3079e051e4c876200879165bcdae23d898d161cc1e160de520f780b229e457b20aa999153c54e0c8831e0c9939d153e55a951935903ec01600280f9152c54e15e858615f854a6a6454f65b854e6d2855e6c9454f15385826ca596f68d9a3e1549a41161c57a6a3855a6ae457b161857a1559cc503cc01600280f10d6d97665e848211b996d012cbd2161804a0d6699f00283890d9c5ca0d9699b2f78ca58e4c71e8e469975968342507648f1c9a48da64d19e7c5a2a98fdc0968fd5aaf0b68305380ce024cf834653b4e030d2834e4ca479738087956a7da9e15b855672c5a9f6ab853e6a7698f2ac89cda62c01a00881d1627c23a0b8508f36384f93eaca9662741a726a81a52dfc43610a83ab02783e10d9d08e3ea83aa2df83657b6ca963119fba7b68ee5a61d1a2a60defe8c2629304784490bfdc8a3b89c9d0b5c8da239a2923798ff640842930b582921bb82fda5ccf463ff9eb99ddc5a69dd66f72ee8c022028db631564f393ca97173bc44e9bd845501ecaaa01e5caf33584556cedb3a6ca9cc61589cad6cedb3a6d2853e73b5b3b14e854a6ce697f44f9f160dc476b1c58769a5edd8e83c62b31c68ed24028aae8ac6977249892e1fb81c993ce976669847693c697711e847e66469736c49972120a4f18a0cc2e8a0657f1d3a57e5ac696f3ac85e5a5accd611369672d58b1e89669632d18f463e5695f08e8271a56ced23fd4373241837228ca1b1a55ca720c168e735ca8e5a08d00ea555e4b79284559abc1e24e4975a261977d68edaa26aa857e68e5ef32899ef18dfca968df62cb8b285b1)) (q (ReplayFast.packedGroup 6 0x6d792fe2d0a6324c2877e1e18bae2e68ef634588d53bdcb3e4c0893a26da79692e92f23bd813208388c27c88cea48f995241f82b60bd4ef71f58aa61df87862398ce23db922a48f923648e913e449919247ca096828921202f80ca4b98d364b4a29a4b7488f4ab82d24c092f621389462ce8ef64c384a64c2869a339a39648f913a053888d3bdcb563cea681129e48e98d42834be84c64a78b5612992ae0b4831a0ce92ca49b82824bd884e4a5901a923930e3ce8eaa4a092764bf8ef6493aa0a1d992dd4a5d30a3cd8b3a4ab833a49b831a4b29296907930e852a6d649342831df87860a089ba4c286923cd8b3e4a68b424a5a41e235930e338a14a7bb8f6d4a6d30a4ab80122ec802a2e682764bf8e8e38c82566a152971af9282800930d4a0c6f21be92e6a9592dd49ddece8de8a524bca3a685892dd129d2fa131929e92784a60a08b262a583260d092724a6a48e25092be3ce8eaa491a2ce1bc927aa959281129cb262a583424ae8f361a684a64a6a7169b591a1129c32649c92ba2c98a961df80122eb8bb20098b9a26e845677b920e468a50e4a5a36649d838a7a98e8e4a88e32837a69e4a0aa561c5927a1db8dce1295ea71df87861e08ba62aaa87220c9ea61dc5def1df87867659efe3db9fc63389dee4a8649f0d283424985a239239a218decaaa7b3cb461df801200a8a0e7b39f518c1ceaa8b3ca963cea6e989fc39a6d4526719992656f7dbde423c34e42361a70a9a81d4b5d2d64685f3f0a2a27d7b3ce8609c5cf73cd8b56213a37973ac73606a84f96f7dbde4235beb927908d6f7c34649b45fb38ca30617ea0f16dde9862dc5b5f0959ffd688cf468b3522f3da9efe48b44c7131a62a0d284c71319a224af83424c359f7402801200a99f67b38271688d2fa6889f4273d5a234be83424ab900a0c69f3e4b259f73ae900a2d9877e2ab8a0e2ba8fea8e7871aaa552fb9a8908d131e6a2131908f98492ed131d2fa0d09cea1318fae2eb80262e9926e4b292de28f81aa1db8456407908d4bec4c63eb8bae2e9926249e92fa3639cf640787654bed27a2eb802673a927228f81aaaae50af0c99271131cfae4a78bae2e9849234f8da268892ae73d8b6a67d817213182a64bea1a62ac92a24a5894ea6844c734f86fa2ec802a14c92823acaa0a49590ae10f8bae009849211684c66fa9bdd67dcbae00984921168bb200a8ba6007a4fe14c92820f899f66dd9bde6d79beb1729be96ddc49a6dd5cf773a9271688cfae2e98bae1248da24a79a220d09ac373a92c9688cd3e1be9a222da801200a82a61c5a1a673d82760ae9ac1688da223acaa0a6c0d24e7f89a271be8f3aa705a230d092e567dda2268985ca67d435b9898359353cd4e6c067071d287616c8db3a9c19b2215667076ce856a1565a374029a3598bc69a8e5661f98ba61d9a8c34e9276693187875d926c73280e5f4b3ae90067d25ca714186c2729649339e8271869caae3b0a6a1850c27228652fb3b0a1414a7d29e4be61432da82a69a8529f0d0929d845cafe2bc8a79811cade2b8a3457b4c15603a8225353d9961189bb5352d6a61b197492decd4a2de8d4d5a2cb467d4436732c83653a7cbf63a75407a609ee94b6d24e4b5defea14512b0bd9ed285251178528e328694a3f28f871e924834241b5097811877e946506f0d2931938bd98e0fa9971389cc8e37b4b2b3c6a14237b4a3f1c794062ca8a3e994969d28fc7261c794065a996763cea49a1c5966e0a292d64b68a3e1af8aa618ca18682ea11649392525989fe27bf919241b90ce754a96e38b8e263008b3e1a682d23db866e32d9042425835e0b1824e9c14b2b1c794065a694061c796761c5966e1c996a628f9eea4939efe3ce9f2128fd4061c787265a296a5204c93e1f589d22ca878e44a917a28f91324459146204568b501871e59d94061c7968a44496a15a2cf3a92694061c5871e1af966e5a796a20a28eb27ba86322a9925282e91924338c3aa5b83961dc901a5a69fbe312968a9db9621926d4061c79445501d406926871e1c986be0d0942e515a69250960472aba045501d4061c7a232926871e1c986be2c8834250b94563cda21e493907a7f89efe0b4869aa6ea0f219b8f6e1408e2216c824e8d2c4720bd62330d09451501d1121c79ff2501aabe1c787268d2a49a1c786be2a58eae2c9834250b944a3cea4f6491943624e895a03ba23250f54077fc9112501634b0d09455501e49a1c787261afaabe8d29405aafc34251354070d094058d2ca9618b834250b94565128f3a8d2649b1c5871e92658db2a09245160c5826a882c263645830ae82b664c44ef2da81aa82da3a613b8b020b78a5229d85822e78c2aaaec45613e44ef06aa0b613b84fe0b7a09daadc1ae7db8b0a0c36ab32d2a0159a4c2d23ce868a9a46aaf3238dfd9c7c7069c76aab210883a1e89e61aa9c3ea7096a47397aa45890cec28906aa32c288d5a0dc00a0e467431cc82a60c28b0ea0d4c7f1c68ed24028c7e3fa6683) (ReplayFast.packedGroup 6 0x5d14b770d38f522c3a2021498f461a78b76141971d2ddcb0e8808f465c78f563d18f2e18386c275c9cb64388fde1cd90ce73085da5a884b21279a1e8a99bd92dbc3fe7114b5f0a981aa0c54adb1419ca1264c01678d498f135a29123dcf360b48ada19b4823133a291205e65e3e185bd1e4cafa2758ae28869dfa20888e11dec9de2768cc62fb8bb51ddca5a29784d21368605119ccba2f98f8634544631059eb10d9c9d6278827508cc9d62958a4220f884222da219063c9d6278a8a1062ccba365410303b8165034c05227689e2042a841024d8220af9805022ca429cd40031248dea3778dd665b80026699c8e71d9a1204081ee23d808a719a4f296e9de664983e610680824189b71022cdd63778dea65b80026849c7672388f666981ee1e2887aa50808a96e9b121189dde24b821e4ea408b6699c7621e9a1272388f607b821a64993aa2009db64e9400337a800200cd99e1209c41000cdde37a996e000995611c847e67e99e61329dde96e99ee08698ce0808032682a9424dd83f668040332f88089000cdd63778dea369800266a847211f9bca6c59dde2f8a5ba64a803271a808b77980763249a421f2403307b887e36980d22f283421dd40031248366000997e132998211999722f8a5ba1069de60e298c6666803207d9155000c8f632c849230e86be11c847e21f810207b8092417905a4198792465903a45790ee4939252264898e2db8d462dea0ca2d48b762e08b863028c0633d8b223cc818a45f91820228232000804600d8815062d846132984d024c1ee040887e23d818a0638082024808a442877a38b91dd1decb5e21f8cb23518b7a2dd8c064248b6e45391521de919633d8b3e0b3a1463cca155424cb5e44b925a424510b60ba5ba600509321fa14633d91d238bd15a0c989912dbcb6e264479332c905a419919643b8d462de8b76301a14633d436723d8cb2303909235191d6442879207b83651e4c3e638b8be296e9de60e298c666680321e45a437808b42238515721d9155424cc0e94ea892351506394e909241881894ddc80221e937632493a565bc4d6466d19a65b998211b999165bc48211c9bb1466d9a66f1846a7124567249a976159491b2e38b9236445731598925072c01e00981c9159cb62295891a2c445635e18e325e0455b46685621599a3e15c9ab9154c5521569b39154c5526c845634668566158856a690473b75d87390d9c08e0d951571e48802442915665b436712c81020d95e673b29e65989c23e09d662398694ee0ce939d986c33e38059af66b99994b7df16867521348492dd59ac6ca59a64af92ba82182fe61e82f41432cd8141131cb3e131509740490957b4c9b67b450df1bc90dd984cf56aa661fb403a1f997ac726aa157172a39715973ced2a7c47932f287918dfc61a8df41a703781a5961ca8ea2f4d572188d55948c4da367637b1e1a37993ee6420a052332d0923192be61a0a0649f98882818b1c4ce7818b9e94852178b19215924cb4aa224b1b9f48b1990fcb569ec47b32d087b190ac97a9dc63872d2a8e98dee90a0a062bf2cba2bd8b3c0ee90f5ffb0369ff98a2cb42a1357371b9973588cc05289b446311f84626f16217014811297a61df1cf8a3e1d2616301a87ce233a42a8a244e7139a3857addeb676753c30ce93c17a4d33a0d295514eede924ee833a5595e937a4834a4d05e930d49e91852d57a0d097ed727e2325a853c30d093c14e1dc9e4e183424c75c9f0d2aa5d470cb424704d833609c9d850c1aa8a45d7b36b94a56dbdb6e75e9b626dbdb6e64483fe7095b6f0fe83f664843f36db83f26be83fa6c35b6f6b69b621019b6d0fcc3f2aa9610700280260479da5788c3860e08b9278860978a4844a0b7830d800d49652fa3c654d5ff74d3a3c64c85e930d093b9050c94a0505e8f7a3833a7a45e8f7a393157c1d97e66a84b26555ecf6dc9c8e12c9a1117dc2a617d5ea706a84fd77be596973a5856ddcb968415ab71b8a1dd688cd8a7fd59532a09ef9129c4a64c258bf7d485a628352f3166859e28652e79e8a1414b4c77e004802a09ca7a228552cb4678b7148ed23a4b252971aa9f050a0d2960a092e94b0c33e49852bf10198e14aecb1e213a4faa778fb24678a262dc52b73748dce71f52b32ac883d4a7cb1e2138f32885529b34b8eb23ec52970a083424a15283313a09549cc34249c527b1df801200a8aae2d09f5292492772d0a61548ec34e4b052130d09279131c6aaa4642831318282449d3060d092b50acc95a6dd42834a792fa0ac8a962c982822568b724679f1622391260d092be92390ad449d29e0ac828225691260d092b9449cb262a59b753bdcb66688488f3cea1d10a0c2820ac83424ac44a738c92fd0accbae0a093024be84c64a7801200a8ba64ab888e1298d8e4c38f3a3aa8d2e87492520aca37a09d92fe09586926ad42b383291922a9929e2d5a79692ea4ae4bc98be8258ef21f582b245f488f4a792fa0a0888e4ab82d2131930a3cd869a)))) (q (q (q (ReplayFast.packedGroup 6 0x2ab8a792b0cb4a2364a9b2ac883528ec282365a3ee36346ef2a6882e2a08a8e55a468f0c69565163c58e0c887221d846872c18aea9454637163a64a0c845933d48f567d1a409163c3223da86363d48f2e2fc858e16483261a185260d099524fba3b251087268df955a40290c91a1c5921638bf218d8f2e65483260d08b0e177e2024fb4593163827a2fc83223da86361a185de0c6955252882663908f2e16445df0c6871a3d1944655486f609985de3a5900a6b246872c386861a3a2024fc468f2fc868616386363da869a2c3868e88096051a3cf2e0964687163827a2fc832218d8f6a1a182523d485261a68f2e69c85065c4825b2a3825919cd0da19c46873d485264fc944652895521c985061ba82666a4458f353858e1a393f21a3858e2fc832218d8f6a0b48b3e3cb8aea1bb8a3a511956a1bda00a48a90da1a146ef1a3858e2fc832218d8f6a1a682d22cf94a214186ee8e0956a2b08e22490468f1638d4e2fc832218d8f6a1a682d22cf868e57b8ac238883264f593ce14186ea490468f1638d4e2fc8f720c886363da869a2cf8f563d18b062ba8a3a0c993f64fe8a96a3f8c0a48f93e646b9fba2dc93e224e8d45163c3420c88aea163868e28ecb868ac468f18d8f6a2fc831a0948d4e3dc869a2cf868e38d86422a9a00a48f92363baa02a41c90be30e8a3a0b1859602f836a10d98051a3c31a353960d163cd4e2fc8f6a18d8f2e163831a56e95aa1a3960d163cbf2353832218d8f6a2b08e22163831a56e458f094869a141861616390be48da0f1353e9c60c84bf30c88aea2d9936a1c98bf23ae900a68d905a0c88bf2402936a1c98f6a2c3827a353947659896da0959aca1baa2025ab4d4f0d0936a60b86363da8b3e51c8a824b5a3e52fcd36a60b8f6a18d8b3e2fc8d4e0d0947e51c8a9638ca97a8f94d4f51d96e26d796d92fcd3860c8936a2fc96622ba8f464b987263da8f523d58b0e880a46a0c2830e41796ae294a2a69b086ea9068d4d2fcd36a0d283422ba8f464b9982e0c8872618d8f6a1a68f522c38b064c7947e91a8a960c2905e3028a529128e922fc946a90688e560bcf725b7d47a0d096dd4e9d3a64fc58070d0960e582959238d863e3128ee9600c3420c69609416cb8641657073d48f567cca40957bd5ee4fc93fa8df93d557bdb360c9a38252852e700a80121df92e54ddc61214190e14dad3764da55af001a1e54eac31a4e9c3260c7933d4ddc31a0c994754dad3d20d095ad4d7c33a4d753670d29365438c6ea0e69fe53dce23e0c84eeb3baa0f1164c69a0b48b3e14186ee19a90e243990da42f907e48a85920bd847e3dc50676cf85426cb4c0b25ca46e8e5432330283222c3936a419948d4dacc0a0c88b0e77b834288096fd477c3be18151971ba9431302cf6a4778f5217085264658eba18d869a0c88f562c38f2e2ba8c0a3f28fce4da85061a69cb61baa38a0d099524a493de50c94ea0c28aae29c829a9108f0639c9ca22ed861230d83b65044c0b3d485c214986363da869a30291dd4dacada53b51df0c891d5465c32246591d751883425b2519747583223d48b0e14985c246551d718d8f6a1a683222c391961418ada728861a53d51d3099825253a519777ba20252383425bf515f002a195456c32657b51570d094cd454c31a571514f0ce938d442c7820a0a49e0728d6a24d4f6b3da832644b8f6b3da8322442972a7d095c5442c34244293da7d08f69442c32252d4f6b3da96be0d0945d3dac63644286b62cf8b0e3cb974238d8f6a48d919244b94ca75496f288095c544bc31a532510b4428342534510b1ad8b3e2c38f2e38d83422a58f6a0c992364f69192880a87652250ef7bfa6e52b6c6162b650cb1419ccd2b0d00a3ae9ec51a3c68e1908aa60a285063ab86ea80a8ac27fa5093403a399419e20277b505f2c38aea0c2a3d2294a44138be87a37b8bdf2f78bda7d44637417834218d905e3d18cf70c6961118dd05e33d83223d18e2e5cb868a3d1972e3d48b0e88085265c186362b64e2f33d8e2e41783423d18b0e3cb872668d97465fd868a0b48642419a0b6880830a727971e0a186ea1418eae7fa50673d193c1417ce2e33d83223d18b0e53594fa41993fe1c99a3655b958242494ae41790ca0d2830a4d2828682d9d561ba9451417cf4653590664ff956e2c38f2e7f8905e75c50933d19066a6b93fd419cf4696950630c993fd417c6ea514a0b60d29349416cb0e2ba8aae7b18f2630491f538bcfde38b8fca1db4e2f38b83223d194f940ec33a0c6936938bc3423f28fde0c88f461db9785351e87285d9f6133dcf4652083425b943230c8833e0d39475302c50673243230c886a30cf834e53243230c886a23d48b0e301a202149833e0d38c0a7ce94a1302c33e0d38f522c3a20214986a23f39cca2c3a20214194a1301c74e77b4bcb2cf82d2803a0f12e1c02a004877e09ca6152ddc34253143232dd8f460c84b836d984b271343230d383225844b7ba198d1d2ddcb763d1834e) (ReplayFast.packedGroup 6 0x5f9c5de5f99e3f0d083269a793ed5f9de3e2dd85de7fc97e60d09c9d7a2c9baa3982827a25c9f1bb8b264a8949e558a34e72786f20d2871e491933a24e9e8b83981aa9025e3f1778c7f0d0901e0c987664fb45df94ea06e2dd85de5489e3e31f83423b492a272982a6aa49e8aaa74c7f1c6900a18d83423b4871a4028fea3d59a3634a8b264a895568ad8c7e2949506aa4897e7ee8c2a46a9f3647c8f1a30e8dc178fde3e0d0944178fc34270057e73ce8f365f95c032c99556558a2aa72986fa493925a0a987167f891ae70086ee2dc834a25683124ce81ae54e5c03a768502a6e9e3e55745df81b8b760d085de94c46f72d2a61e82f45df990a70e0d0900e9738ed21c68fea2c3944210f9c021bd85dd9c3c3429bad442558955a1be8f3aa88a185990c3428ecd01e0c9876a4fb60bfa918e6e990606f2dd952282fa53a81ba3b20d0a6a30b48b26510949e55586ea729a48e557a5a7a1490eaa6f63b30d086ee2c99442527956255586ea729a34e3cea4f6491834a541895a969933981be3b20d0a6ea4028b2651095569a8a06e5578f36a1490ea9b566a3402a6a19bac3425109562555a6c31baa5eb8aa8f3aa88606f2d28f4681b60bf97aa5391cee8823978e823d18b669878d0e2d2a0be9989f322969fd61ce885aa538b120b7844951cd4729b066d71baa9c197acb76aa7a6d68ec900e0d09ca697a94421c9a1428dd66d78ec83427fca6a655866c30d095619a9c2d20d08eb2510a9d655766a39a894730d0949e8f194719a8c342729a52e558669fa95aa9d1dbc7121db62fb407a2f99a0c58e63c667331ea6aa7cca959951ccfe951516b26c9169992c62e707664340492063c6619f34fa19d7a2ced20a98b6a91aa0ee880aa0e2c09e8998cc95aa5f662b0b29f2d985ceba3fd609b054a0993dad00a3ae9a363fa8d8635e8f523da65b77b4a0e5969dfb654e653b0d0a5330d394e994bc72618d642f0d0955d5ecc1c690ba6bd548d7b254865171c59e3d3dadf363da64db401a12e18d57b30d097b1928e85649650d725486524358aa1781c4e278156d31c5a0e517bc5ee17c910d4a0de0262f4edb4438c2e3b64aa32a880ca4a04a2f223884e28b56c35b096d191fc52a152646f2868ab55b0c6aa19f96c15b4d6ba1a696d18f3c1ae7e289ae8f3a40b088805208763ef7e2a4020885c338f588564145c0f69d9c321579c0d8f9cd6a440c1ae26b892e4408b0aa5563cf06b802e90ca6728f5639b791a47d8e2ceae3ea63836ef9b0a1179c418cfcb96a9e62b38ce9e123e65053001801605a4c030218c0241462a7645845e6425c372928a4e30d42ff0bf9c357e2c7867e2628370f999a11a9bb96dede7a13c441f6c7a2821079c360fa9b798a0d92e1009c35879dc568cf9b1d865c7821e189260a05aeba7ba1966c4846e6ba6197a7b847a9a96193707998e1209c29836c7821e1828226ba0d9855c11278a9cae3e8611f9d695ba57186f25855e370449e35836c9268db8d7204a8929834c11e087605f79e9e41803c31a5815feb7079bae1179af97f9db661179b517e2c7826fb82817cee4da7155f0f7e099797a2cab64435e7b35c82823565abb6aea71256a86fa58558572d5a7c9605d86a605846a6155e47008800e05a5e37014816976dd41a0c6959175dc9d6a8a5ccf0c69551729c342727c3264fb460b2e88ed61825c270c9a3cd6fbc9ae24a5be344b95c56f6d5726f5c31a585508309990828155bc7044a5e56d7c31a55c5b3f0ce93c56cec34255f5b2f8f396156c8c97e3ea5af741e82f56b2d5c60d093d96aee7125715a9f056a26e043830d4c5c1b676945f74c5863e4d143af0eb85f51dbd01a1db5a930b49a6f3ac9755699c1ae9c35a630b49a473aa9755690c2d25d55a1f112a292684c1260c157573ce843e1be97568b75a032d18a1967ed9fa6999bee1579bd567ed9fa69b85426f859fb15d854669859ef113844a2e4a83565fe2827d4597332e8dca7a25067003824679e456f6a79066691455765c856e69d8556703456f15b853e69c59736be9af668c596f008800e056584f2fd9e1905bc16e11258472e3a19160bceae7b647af1eb8839601ced20a986065e4ea5a1398311381cf523818ff55bbc1ba45256db2e89e45490c2d2490566b0a98ed27e246373ae86363fa56632d08aae7d4564b70984026c353b77ba869a4ed5637186a0d958ac26627d55ef94ba53256447c77f8a9b9085c7c6285405f2c28aee05589a206b88da0178215575caaa03a89be928541f215a0d1502c0ee7c3531f8178db94b9c60e72952d709ea62616b47039ad844d1b2c6ca59a92d61ba870257052d75bb95b5417c622502905d432c33e55a50bf7539ead417c64618794a9416cd122394f732ac8eba401a11d3dacc823c64e03380834298841d304781d1188c622504940a5074623188962a18c9649188c62250296353bacb8e96d4e930c995d5393c34e5e44d4f3938e1d351cb4a238424309082ad2fcc51e3874b87)) (q (ReplayFast.packedGroup 6 0x81d49972658c052cac786442499738e8f0e2658b2a0cf84413c3d0061cca4569368d6a0a0499738e899638e8b2b39ba076889461f506861e52849974b096523ae833e0d3956e51194a253289960b48f362928a524388e763958f0e7cc98f22ca8b0e7e1830695a8c35438d0063c6a23a46c941a7de861e14090e12cad8f22c18f2e3ae90063238f262928b3227494ca4cf82d2a348dfa2ca953e26e922a2d5a25a54952c392792c159ac33e55b56531d39f4a77b553b2e8953958bdf8688850c31009afd28ac74e1a796c119dc50619d90c242d8a2a289a2ad4ffd3fe0c7934938ece3a581c74e380550f253950d558c43e69a553b2ea8d9538ec34e301833e38e9566532953a55b8ffa889a15e5119e429bc553b52894ca1b0953a4249445557c1aea38553b52894ca1b0867e0b492ae3ae8b322748736688953e73d952654e82e6839815666e555b2948311555ceba39d8e567d18ff613f83b67e1553b06a86c24ab83120c3a0e6a83815608480e66bc9a7d541c1ae7b74e3b0d3833e532873280e956e559aa5651186c64244bd306b83112a8c9522a84b7730a8605048cb4e048444319f86aa535428f5de834e5f5425f21389462ce8d322d682d28aa8f3a2dd404301085da1988f3e3d0828e0a5a1d609783a21108e39162c39a816a0a5010c67e0b486d21419d5a75c858a19d85da198828e0a58abe3cf8f422f483a211082f6010903d527c19e02e54733d190314bfc94698b8d364bf4a2f3ce8b5a28b53b70719d852b1cb563ab863231189527ef87d64829f3e44f8ac54bfe43e48a52a3069a53a06997760cf9551030caa6030a151415c7d641550a73b285fd427e80a08847c71f1924d3ddc9ae9be4f6b053869233b843e122909e42990da44ea25e9b54c7f2a58c092ddd24e4959182451a7ad271ceba8ae471b3aca71d107e6be27141a71c68b7654181a61c691121079ca631f8f7651c4c7f402a52d107d55e4a8841e5489ca63da95623dd949e4ed955631fa6a53dde3b27008f753daceba40287268e792fe68d8f563da8a7e58b55070d0871b06991121c6476b2b98b063e7471b5ce81a61c687694bfc72684b476b5c497de554841e548876a59a97d51dad2fe10795224ed97e24029e891c6c1a65f7973a554871a5f5901e1daa00d1c6c69a554841e548a39648a913e0ce933a7a4a00d069c71a0698b754fbc14e9f54f779a79441069cf761c681a67fca42d3ddc71a06986ee10795223dd955a555955e919919e7c5950655883263ce9eea862a2aa874a19a4fb949e1af944254e8d2a0a9aa565ec55077f3a6b69a84f770d08719339c516900471b069973a5f7871a7fc97d5069cce62dd8f76339841e5488b361bb834a3cd933a581900e5949ca60d092a2556949e558989a5f986f25109246a6d893a259953a54181ae069a6c6336a40a00b56530d0a6ea0c9aa564fb56071bb8f693ddcce61bb8f7610795225818b760d0949e7298f369b9922a4369f169b59eea510a1fa55856071da9ca53ddc41e5488b763dac69a30283425554ce71079522554973a339a06e5549d02339900e3da869a0b4a3ae5f697e23aaaa567314ce7740869a5f695524bf841e5488b363d786ee5f59022339a39648a923644f91920ce933a73396067a4a46a5c48632828a0a63dd8c3a59483760398435740d7da554841e5489d020c696061daa06f5c4966b9b9922a7c5966a7ba97e1740c69a55495223d797d6339a39648a913e0ce933a0c696067a4971218c8d1e7405e93a95a0ee93f96965f281725be5e8b8038eba821562f3aea2963c98c127cd441f58b886e10797393ddc82e3aba3623dd5e3f36c9c45736ca3e1d85cc75d5969558bd62e21b841e5f5a65221b841e55482d273197e258b97d65f68f6a3aa9e3e40697de8eba9d67365e3f3ce87665a5aa268b75cdb5a58a3e7a25cc721b841e554962e5f5966b59a8726803566b403831a581a1fa5a5a0968dd966a5c457075c1a661727c1c60c4562f21b841e1c650930b48b3e9694feba5aa2211c6d5521c68fea5c4a00e424a9c65f8509355497da18c82d21a48f6a1bc9a6e28f9cd93fad62e424471b554871a3fa831a7d096053fad7125f88f3a7ba924e7bf9f2244497dd1c6c6923698ec258b97e21c69fce40297de3fa863633a8f5674d9cc6345562f3cea59e5a59417a89a2a945ed0221dc50939c897e13dae00e5544ea71c5a9051f6caca3d0903e0a587da45e405f0b6805e00b4a3b3aaa9d5177c2068d7441f0d0a5321778b765488ea60d09e3eaa795564a8962e2c9a91654e895a10786ee5569ca62dca46a06a90924698156541a0ca0848c46a1a441f4a887224029a3618d8d7a3618f6a7cd8a3a5058f1a2f8841d58bc342555962e55857e75588f3a727562f0c993ee2c9962e527aa567a4562f3ce92a21bc8eb293d95067a490931c7a5b53a9c5de2c995225f98342403872235b8ff229ba2c20a08ece3a99e5e3d4a7829f7955a92ba54624e909230ea6aa58b8fa9) (ReplayFast.packedGroup 6 0x53282d219e86691a7c33e0d394461d39dee1a095721b88f3298686a24939fe29b594c91a0caae4aba6fe143d0063ae8e7239e8e527cca681131c34e0cf92ae01f955209884c606fc1be55b44c70d3833e1d39dee0989f4a55c94ca3ce867e0b4a61aa9586f652881aa4a992aa01f95522cf9f0a4a597e28f1924e495907a7f89efe451866e19a84c632d850e2f18e4647f8b8a1a0821e04c82f6093aa368da95251a0c9ba26f89ae549950a54f8d3a891426301f8261085e90e085460f06ba7bd098c34e0cf874e0989dee98695524ab860ea9594ca51186c61a0a5ea55c46830a99f26a958ec22758b6a1ccaa5a84383122dd819e06b97da3659eb6a76460f0d3833e528860e55c869e1a094751a7c34e0cfa3c65324683098834e0cf860e55c94a253286da3ac834e0cf92ae1d3a61a77b82d219f8f3a7ba924e495907a7f891f219b868255b8a12093826e91e9526a52950a1a7953e2688856917a3d67c9a0211a7cd2e1f589527f48dbe2aea3491a0cb3e4b6460f3ae833e0d394a22ab92ae1d3a61a77b826269f94461b49aae18394761638fc21a7956e2cf875e43c90f644f9efe6ad8f9654986825325ab755b8e228fe94c93e5cb422758b6a9109f627da82da08d950a2c4a01629e884a54f87d23e55aaf0d3833e4ab8eba2ab9eca3fe956e528874e77ba61a69f94461b490925325a7f06a87360c38aeea905a6b163a939684c2aa0ee8601490cb3e49059bb03b9dc947eceba401a68247e8f71646ceba401a6829bf91fba9d8e732ab8e7231c8f1536ecdba47e91ea2b39f8d63edf3688e57e71348da15f8c33e5f7e3c651d57135c497454a5cb3e4a557db2ab8e7aa8b503726c903559ac7aa28556533b08aae96f5563219a3cd4ebc92a0a0522780c9225481d74a10f96a5413ddda9115037322a8113f0caae39aa0893e5cd36a2e4d5b26da93d301df623284b5b7838d152a1df1685148730a0a40501fc07e26548136aba3cd1efd5c68f195b901fc07e30146f71b686ce5bc467b140834519dde7a1e1a2ea0a0448f05393ad110cb020c543235c8965e0e696a501fc07e0c884420d3833e40489e6532867e1bd848e19d8e6e09e947609987be8a3867a50647bf279827a549950a89d878e6b346773b09526279874e848950a1e3a61aa9594463b0a1220a994ca4049a1e3c6843e31c87be6ee448f0cf94ca19f8b3252886761d3833e12394ca1bd952698694a23ac86ce4ab8b5a404a23a05388722048c8a84889bea008dfa3ad8d06356487350694a253294461cf843e0e6aa828259b59204d526542878e50692ae4048b6a27981aa20488723e5a7f6666986e978a1ba6c1a40a0148de2646840a71848734048b0e3d283064818a5229d8f15204c1aa5428a862b98aee0c1828629c88126fb953d1bdc33e532867e279874e21c82a61bd827a51d8266986aa567c99446112956121cc67e2cc94a221c86773888e6e19d947521ccb4a4ab90121d3a04a3d29206894a61919edf660db9a3d110c322110848e0cf834e55b947653286ce594444301f83221d38442123833e986834e52894ca55baa563cd86ce51186a219e924d1a8cfba5e78d2a440953d19ec6ce3cd82d27f8867916dc6e21b39675123c33e0f144432cc89d21d3833e986834e59a94ca55c8f324a59f0a0b486ce2d68eb2493918241e9fe27bfa9ba1318502110a9d6511444338894ca0b484422cc81aa12382f609385b1123c13221c821e26e95250f1c34e55c407f01f82610d1d77a180407f01f83220cf834e55c94461b8a5ea532407f01f82630cf834e559407f0d1807d041c4ca10940cf1ca85fe18185160f1aa6101fc07e19f86a101fc74e77b8fc20c8874e0cf807ea95a61901fcb32274874e0d394ca55c94a20b486c23cea3c62d69eea51d924e4978e6e41e90a27f8918243f866a19b884a9a48502142843a041a67e172a61a50692ae4a992aa2cc81aa5f581320bd824e098a13a16d836a1238cee549a09a01f80da0ec903663e904e03357d70849d92039a4028539aad5eccb4a7d7479f23788e21e7a1c15deca7a30ba9a55cedf923c84fc31d38fc298657138f196e53f0c3222cc874e40a833e0d39dee110956e559957253292da5288ec2a9594466ad8d3249392567bf91f23f0a39638895263c68f1e30e8a4a2ac8dc2541950a254953d4b6d2da7c256c31ca9b49594c6aa2cc8e427bca2e551ce32627d52c32d28f466d18fa23e78d029f19fc10c8c3222654ce717f8ce610d51b3a678451442c736438a3d20a09315438c73668881c629d83113fcced21cc8ff1432c3027834ff33fc94723fd4e676819f726ec4b832e09a0538ec73613e4a2b2979d4d265c34e43248bf367a36e684489f22788be2c4461f6baa2d693c43230d18e3a401899618d874e0c8873277b43232658e3a2cc83220cf861e388834e51d94a25328677183826619d460f51d860e528461f0cf89e609e900688e834e51d861e0999a750c8c74e0c898f235a828228a8e66))) (q (q (ReplayFast.packedGroup 6 0x48a9f1669e86828768fba3ac86be4e2a3d20a99f2aa7685a2910468334a8d3234b93821a093b119add4a93ca9268d7425b01282520109786409978a40a8b3e3cc825a5dda62269e915e77b866a5d99f820538cf26728de69da896119ad15e98880424bb92327528abe04c8062a57a0e685386be0c1817206a81ae08196825db90365e78d3e5d6924e495882e41e914619a82f52afc9ba93c8963087a35e06a9dc1242c14e672488f4f093c63cc82591b1c31a4d7467f34b9691178dbd60c69b368689611050c04a0ce9b3e4f0a1a24ef404b050903e55c85e2012956aa7293f296794ca1bf8f3a511a9c27f8924e8aaa652559404b5328eaa012aa561c493f21bf9c39197e59e51145db34b953d165cb96a9a431f093a47906dc36e18f8595050d33e0c781b6549903e4fc814217686c655a45db51d903e55c8eaa17681a6420a62a2af45db55c8eaa2ce947640f8b4617894ca01287167cb82d299ea3d22c381c60eb953e506890a0db85da55941434fc81b6549933e40f957255b8f328da923e44e814254f85e21c582a6727865d06dd33e0c7933e40f93f206d867e55b86c794585e119fc13a51d903e19f81a60998e422f294c919fd03e2ab8b4217887161b141b74cf956a06d956e2d295723aa947640f85e201294ca1c59f2e99ea3d22c381c60eb953e506836e17695662238d2e2588c4a81945db4069d066c741b755c8eaa04e94764ab903e2cf85da38d86be19f923e45ca0560698b428f4904252882a601294ca0c481b60eb8bca1ed9626093a02a29f8a0d410c5c2178503f01094ed3ddcde693c4f433d0957a33c95293d0ccea33b95313cfce428c695813bcc04204e814e4e54eef7838d19350de166d34c430c793bd2afd4760cf94a12a1db661259bb128bc9527494a231909901242c94628b48ff407a23917fc2a61c58ec27caa3d241385fd23ed84280a974923dc1a609e82566af482f1f487d6541976d1d7d7fa5d096e28f197191cec9a62429e551b1c2a6a76a4468f49dd91b0cf367be43af1c783ad1a0c71e8e481c6913467f2cf9ed5197c04253b9572532956e51d93f251186fa19782a61c585da069956a2aba9da140a9ba4909fe2388924e7eaa2aa4079565197e2e68af8a262a19229178d57252897de53245db38d858b2cf9fed0cfc61a38f40430cf8041142ced647744c3163a805123d89e2c4448b3aaa2f67f6a0a5121d7125c743c70a081ae7e2a4f90e9c2de0c543a30e9a892350439f3b89c450dac13a123434f0598b42925429737a8435060c39a176407f7da9e01010c74e77b834e581807ea9594ca1a980421b3868299a925e43fa89e1d741473cc9f2101fc6820108eaa1a9834e012d44669094c9010d606010aa560128da6010807e0d3874e55c944653287323fc86c610f9e426ed404b01f86a6010834e1d395725598732a5ca74251194ca1b19c39010c36a0f1834e010873658181aa75a86821a9a89e52894ca4738eae1b082d299f90f243d90fa43190a24649fbe542a67654f910a0c383122bbaa0e0a1aa3a54985e24a898561978145010c6821a996060d392aa4a9a89e52894ca5118eae1b082d210f909299f956e43c90f643e90aa43190da44f907a42890ba464858a9b586620109fbe2af8ace3d08f3e14294765428296012953e05181ae7619525051c14e122404b1a08eae7ef950a4a992aa34d84be13083a2060804a288882e23f8e867d88946549404b1a08eae1a990563bc8c4240f9042051908a0bd804a12142970e78295122ccee122436b0d386a6581957255994a253286c20da81aa1cda0c235b859255b9d1210e9dde2cf98aa6299a2a3dd88fa23d436b532944610f82d252886c21a08eaea2792a64aa86a601f874e1d790f243d90fa43190da41e90a242e9192a6f8662010956e14094763ff873a549814e91e848a121824e338836aa5886eea6a8eed18ecd2e98c40431a0863a1b1867e3ab8506755804275c51cf52894ca51d85224b948fb23e953d339c2a67c98ce50a5c296179505f09b8b42a2c47af1398605193c0ea1eb4627189864d416c3b66de50571899dbe9f44f972588c464154e3f2cc826638f4e73a078d55391c9424ae46a305486a1355c7326014d4f2d29059352c74e41744ef1c784ed08bc54208b4d3b0ffa6f532ddff247344df26384dd19dc78219d49c740289c52f7ceb63534bc7081a2312d7c72a2d7446737384652e2c59e9ca4b772cc97152b4c06a79f4abb2698d5501fcede01f4a6f3578d5235a82822ed44efa9584ed16dc5b6352422f0fd822d265cb62a06490b29b8eca86a46f79d28d951b6c73606f46d32f78c991aac132338a8d91a8c9ba77a469f2d88ed6a32468301f899519dcb9a2ec867519ec73299c466b2b48909164cd6e73a44c77e18ff5098cffe7eb41bf1649fdd01fc2620d3833e01f95524ab84c606f833e0d394461d39dee1a095721b88aae2758b6a9868f5e1aa8b3e3cc86a24939fe27bf9ed6388869e5288ec20a99652) (ReplayFast.packedGroup 6 0x3f942b32c882b15c5ccf20538b3e2dc91a244c9efe897a3695c4e5ca6d853670c993655c2c6ea424505f3888e3241781a559ac26e2aa96692cdcb3673d570306b950629c831138bd3ce9b593d506fd00e35b9e5e1c8a31206f8aea38b433f3ab833d41dd0760bd55bf3cd82d246155b756f95b55bdcfba3ef8f323ce8eb25bd56eb3ce866d5acdaf649355e301095e15aaca9e807569382688dd594d6aa5ac53ff192862a5c0511f52d9eea5234aa3313911e2a8503b40e93fd1b5c6d6a7e559f1bf86fa56756472e4a425589d4b61bc948d56dd5b6953970956dd73656d55df2d5a80d4c5e3d24c554173ce941556de55256d48932b3a25e82388911e9c7a61ce4347145834551ccb2e51c4203080995556bc64a18855932cba66d4e6c00e018a47d422d08a4e653c32e393c138bca4e38b55530c4854d4f0cb9e34851b33318bee46c53bf00984594dcc0424dc53b3010925d4ebc2068fd493f5e597a25ed893e5f353a701682254e6dd226508806745467f5e3867d4dfd37e664538b2ab8e523c553831e087864eb537f68181ee710535f005a2fd4d6cbd63239e254d0c71211352ef65a99be27a99cd4b9d916664820271052e30d094494b6e56a95b8e654aedc46707840e6454f773dd99154aac6fa5e24cb33b08b8523acb8e2e488ea0f642bf0af9ce512cc00696243a312c8cb20e847b3019996e09c87b10afc2be6ac52a70449de14a5d6e218c9475497c34253c52430d093293ddcf7671052030d2a62147fc0424df40a303f809b02680a1195c5ca08b8655477caeeaa841eb07a995a07c98c9473c3860e08b9260f51c32ab8ab277e518f2baa1f1451caee893490b33c890944ec04259150ff010977d43ec73615350f7010968143cc9ca5d789cd392cbe239243334d083324fd50bb3048d9a364891a333a18239243ef6bb85250fac3ea63f9b7d0fac3ea0fb9a3a6cc43eb63a83ea64c50a302a81d1420e1cea8c5043410908273883ea6d0508b4289d1a202993d125c49642250a31ff8802651449742899f212599fd428c4ae1289b55422da2a6e3849a6fc5083930904141fd07e6d098ea1039b3141fd07e1008406651507f738840a64c41eb07a81fe63450570f583d22e380060e24fe7a5a8fe52e1c9d62e150436e59ade1019b7d40fe56e6d950370e694a53ddc1f66814eef005800a03f4e433949ec5384cf5a9d3a76638685b27864d432daaa5134ee14e0c54c0f384a1152f3ce1a14c4abf3348c2a5f9496348886010e8cc0e0e841cf019807623940af04781ce25880ad288cbaa115496302981cd23ec6b27ce435f0d7918e34e48f70479df5223cdd2882482f36aa5411f1cbea87f47bf5bf96820e696411e5d7665dd878e5d6467f947979a25a97a905fc17e34c867d05fd7d234d96a505ec17e05e8176061939905fd35a577817e56746c704a92011a1c6c64e9466b2e58baa34546173358f5911fe10677d425b96595c1094e582576407353a8e3253d404f7ba86f21f1404b0508f5e01c98ba62d825211f804a09e95ae2798b464b8825a7e0806221ba09a8aca95e08f9b4e73286162339e767478f82013879674f461774da1569c9404b0948072050804a6af82561858b4619a86868ff86b378aa1e51a1cf9a855984e879466b6af82e6674461701088f65b1447f4e1825301c814201282526af825a01882728ac823ea66425b674825a9da9f39096dd363e6847e350407301c825908dccee6724073050882e09e915e2758b4608da51a39a90122aba03201ca446a57983a1858fa6190dcae6ba4237050864220b827a2d182363df8f8619a9f0e01888ce22aa95e022968919ac82e19082369da915e2234237050804a09e8b4645786b27e0806209ca95e08d866aa489d4a0e08be21a1820e08283060c688fa585a29a1ef48fb012831a6cda9e25859a62571466b6209aea7779cae75d46173df8bea18546430128142988901619a827a190466b01281422d1866a457a1c61aca76a223ddf68d746b3466a4f272ba92119ae62240586430949aa2190a3c9185d0b23bb453f2469e4d121c0528638159050dc56050825b5ba936a01096caa7287625ab8eb201096ca28f9a425af41430128252050827a69e41430968486407853e45781427e08d1e19a919a2e48455050c04a0c6853e121825a4078142094927a48c8616584960a5858b3e3cc86b248f907e19a81320bd82d2571475fa4d9601185dd4a2d095ae2758b6a19a8062826a95e3368b5a8509ae914fc25a121901e01282520c6853e3479ab2178c5e28528cee5ef453f2ab927a49da90e470a0323c19a3e6a885820db853e1859a8e1d7959256e842a17a87611d7cbce3ca45e333a8cf25ed4487050825a012902220b85e2223a95e1d79f2e12197fd223c062015806e3dd82251d7c27200a8b3e5b48a221d78aa686888f920bc04a0949a791a0c062015a83d050c25a0128142069833a2234143096804a09481424078aae0ce86c64f093ba4f18b3e3cc86b2)) (q (ReplayFast.packedGroup 6 0x2d28e6e846464b87d8732140a03a53e97a23cd867248a439b24391560e683421924a133a19a0277985bd192c1822c9804253c941252397960c794f61928c4a3ab983e3ea431f060804252d86920b4948e2c9a15e39b94fe5898f3a4478eb2493925a93d907a46b983a2a094ea284831e940439b455890e060834201094f2504943252394b65c491660e6869240fa225455d1560d08182010aa565e5515706091561cc92870d091670109aae52d5157060834212dc04250c84b652d50a71a4972d12dc69210f9bb212d9e42713490f0d080420608b2653e94f250486ba0d28cea4caa66671294de34789b66019c41060e9d24559ff20d08182455a41e562a9ca243451b14690a5433d9b63b899dd41bdb2673c4e4777992f1134d42a526949634f8e450a5c71e8e998a682d4183a7481810a1d4aa1ba944d060d15690783424558182a728286536942e5228f323ac8706851924e7659efe99494d27f19a3a5318f324a18b261aea36a3db94be338a4522d094ba86c906e53042870d2a9ca1d88a3e0a1869a0b4932269b934d0a1c4d2a72876228f86be0f18f361a682d22c982862a58296a6fa6e243990da54d91ae48a8b7283c8f6e5648e2233881a67d88b42546894e553906f6ad81ae33642971a6829645542871a691560a59585060d15690783420d2a9ca13481824d393264c699424c841831d88a3e1af83c6a728b6a56f8a96626906e536940e5228f32861862e0e69252459a0ba46490ce5318c3a314a0de06085e627594ba38885020a18aaa16c9f269d8a0220379b6d41be9ca1d88a3e41b95bd46fd1be4b6506f1a6906e508a64a52c55bf56194d265094a9134e65245544b712da2926ec44c70ed84d213144b770e84b66815157a7191553cfcb3e56f49e72798f3d4ffd38290c464719193fd24fe57e594467f19f893d480c1e2480482f2ee882d578c2aaa254d5b2ac8d594e2dc3212c4e7f1cc97911eece7e1ee50a306995e1419c4ce4284eb73ad9389390ceb63904a6b29a98611f1c8ce1f14bdf3d28bdd3bfe56298247db2d587d91e7e91e1e74c030089065159c56624b49873bfa3a10ffc3fe30040c326180c16d5dfe66b64bcb1a68bc96d3e35e77da4f16d1d382902a0e56cec172071863a4cd5157a7483421dc9b3a6d19155060c62e0605b4755f901655d8eaa6d15b4b25095416d1d44a55f94ce5d5c2d21a497556cec7720d09156736a9ca6ce94b250e8b6a53684be1a4843e54d8b4a6eca71aa5a812a976aa8e1f25b438259bf16ced156a729cda6d09b39122c7061225b434059cda2c994166cfe34e34c94d25228a961c19f1a256897225f94c252f9fb652e5b3b5059a396cccd325bd508332590816c8d3264d394164c65b075339a9255f59430b4869269b5157a7299426c191560d0990353599025365b071a482d26bd92e269b9b396bddaf650586ea42491856bdc342514940651559436509af30d094a652c941650a57930a997911f2cb4a777a71a1f2405f21589a28f5a0160b7805d1f2c44e112a5da04988e62e4800a75d87c91eec7ba6805aaf6ab94fd35ccd724405adf928911d60ee46660e5acf3119b216adc856268a82a8f5a09912fc9723da44bb12f84ba34d8172a3894e55c4d43252394f65049c5e0e6864a5c45aaf3ec941650c490f53594ae51499fe3ce8eb29b59fe2493aa0a243954a34a834a4409349310cc42583514f45394c96a8cafa3585a8f01096fd23fce2223f5a632329049104c39a1045a437bba19d68ec34a0d0932568ac6fa162559f3688df150ec3420d2934d0e9e2920e984491d9e71694395367b495191b3c6ce56742978d39a4228f906e0a5834a8d39a4228f932249893461bc9eea4c5858a493905e7bfa6e64cc42971d981aa13b8676769a40a03983760a5506f8d39a4228f99fe484944e41b858a851a0e6493905e7bfa6e650e59ff1bc86fa50a59f34f39a624fe55e701095e5673d80255959bf7c5a6de6cd595b56e831a52858bb01097294b7c14634c92de48a51870d095893ecc04253c4b232c8a30a48f91ae7ee922a7c5a2aa3cc8b520c982d20d0834a4f393e24c498ba2878a264618fb22128d2a34ba2664fa58bb30298ba651df9a4f959430d09489640ceb23cc8b22051834a48a923e7c591ae4a69ec23ec9fba0d094c234a94ba4c989aa640593f0c9a4e164cc2d28d296e960ed4e260e94dd5f3c3425f35903530942e76094b963fc65280f58d36a09c6627a9c91632e2f247258bb4fd82b24fa58ab3f6830d629caee294aa41615d0063fade423fa583f25c94e2601c97e2569806537583b0d28b724ca895a601dfb653957e739e8aae76a57e3395a1b55f7c34297e57ab0d097a95f3c3264fd50630d090615eac3264f6570b0c993ce4fd970a4f557a32c8a30a8fe94f2388979b401a2395e5c34a4ca52ff0b48f362cf92fd5e3cdf23f68dfd5d7e50e537524348092415d4c7360c383122c38a7680457378b6a0f15c7c98225d97513f9de426878a76) (ReplayFast.packedGroup 6 0x5218662a958cfa51648937b49465198c072521825e50986625169ff22b29a9251748637d884b5198dff25208f3283b945e51b863b1be85d36c0979d097c34209742cb2d29506295a015097c2ca01c804251894fe0acaa5601082ca53f8072518825e0acd48e8f194b5097c0420b285d2a1882a6010943253c94fe2c982b28aa8ec249691ae0609fba2a094de53aa94a79594e209794e5174c2a601082ca53f80725188b6a53e8f3265494ea52d85d232c82b1174c2ca010807251894fa1ad902a53c94fe50c8d322c994b68aa9d3a4968d9a24591ae7dba92d0b2c342a7482ca01c88920b285d201c8b2618e94b2521886206b86624058cda56196b63ab833e0698b466b384b67618aaa54da4c6910466301c85d20b2863a21894da52194b219286625b685266a2466306b868a14186ea01c8b269ef9d3a12d9fba46790da19884aa686486353694861a294b219286ea2c98d9a5538d362569d3a40595862a596b63ab833e2dc8faa8c781a64678c4638890c644f84b67559f6228da21254d463b01c82ca19283c62c98b5218e81ae3f9a34e6cfa2de0b499fe3ce924e93d84b67db87de9b1a7be2b98afa2128b0a21891820c18d922748a5229d8c120698d42492a1253f9c63a06b80720b2864a0f18b26505948a7b0925a46b9fba12d89aa2aca16a7dba6c69ef90ba7c08b0a03aa41518ec0720b2864a1748b2618e90966cfa3c65268fe652a463b366864a405941634c8b26530948a256871a3ac9d4652fa1b226d84b50b2c3427cb82caa95a0ee36685d2945807218e947a55f944a53395761a29a4518ee4fe05caa560f1a5167cba0ee01c863a2c99456521954e5618d362568a962dc919e468913e76596fa241a05654d87d6069a816546463b93f8172945a0eea9580722c99096429868a534863a53050a72c9aa5683ba51693f81724298d3271350a750f944e18ec95a18e8a964b25097509945e51b947e3f9c95a8c1489322494a5192c64a50a4d7338d86b668a45d30d085d133eceb21c781aa6d1893a49f945e0a586f23ce98da0694acb517869a52048f356286b6521489351e957e8f194cd192d426515a3c650b45d3a72a9d2192807222485d26bd9901224c6921ab945d192daf252245d36c192e112dd46654694928f194b90e6c04252d869a53e431f05c81ae8ee94e50accb2601094f653f94f250c8a96a6481837ee983901cc3420c782b2010818252d869201ca0c23ff9f120e694e2976a55901cc04206094b612d831e0ac94fa0d2932a174948e01c943206a975101cc0420b4834a4ca8f362c9a6d61ba90e6436a6e246b922a83c8e2201ca3e6940a50e53945d3060804212d94f652d94fa0d2932a1a492920c782b29d0943210f85d253aa9b252d943210f87324a4aa5a843a096839a3e6376aa3a539a92a6fd45d31cc86927ff82e6a6caa5a825a0e637399860199ae912dc1820ac831e7d2900661583420e6c04252da6f250c431f0d085d20c782b201081822c994b653d94fe2a58f3a3aa839a49084b635caa5627494e65899ade53a92463a1894294044b7060804252d8f3a1a482d20ac8b262d4924235caa5606a94e644796266b79b2a493924653794e27f8918224ea3ea2d28d0e19b884a23c88d68d69de667a439b060804217494f653f831e0ac94fa0e694ea01094b60d2932a1a484b6a958e225898589174c3420ac831e19d80420608b2652d94fe3ce864a53e901239b90968c58f9a17494ea33e8d0e5b08a827e494e252396268488eb24918966537464b0108182192839a53a464b06082b239e84b701094b62c9924235caa56539911e6b7924e43ba5010e6ca82274804206094b61a48f3a0b482b22c98b524908d7206aaa56539948e44796263ac924e491918223c9a050c7c3420ac8042060943252d94fe6898f3a1be9fe24938fba5e78d2a539910249042b312d839a060831e0ac834201094b60b4979606a804253d8a964a494f21cda3d22c990e244283126d194e600180e62948a7224e821269f8b7204ca09a4a8919e46894e227089d244c8cee224a9650acc3423ae9a220a08182857873601094f252d94fa53997960ac81aa2a495567a094dd0c7c3420c745d32bb9f950c7c1820c7902e01094b612ec692715431f010818249781820e684b686f84ba0d0831d12fce6e3d28f4e6bb8c820de973912ed3b2010834252d94fa53f940652344b706093b20d09156429864a01081822c9943252d94f610f86925e58a9612d948e1ba84be6d094e26018b7246790da9b586622b284ba3f99bfd12ec50253d8a962dc919e42a91a62d28eae4a48f462d49da277f84ba0e585ca1748faa8c7917e30e8e221f48c363e99f7a75744b71cc84b5455c1824a150a706093b20d0864a060903201086722c9943252d94fa10f82d29699bfe1afa09540fd0da689490f3d18ffa8898f9e7a78f19192c39a0d0864919cc0421ae90a5192c1822c9804253c943252d916610f82d21a4864a52386ea12fa5a653894fa))))) (q (q (q (ReplayFast.packedGroup 6 0x945a3d24d18eaa8158e3e45885f67c583ae8b79319052c13601c938504dc34209980420a182d6523831e53d833e53a8eae2a5929201c893e0978b2652da37e53e8b4604d81ae32d94f20609ace46994de4648aaa282a7be2c68d76388a8b504dc26601082860b5948e0c794f60cf94ea52da37e53e8b4614189d601c893e097858e2da94e604d8fb23ff9cb21488f2a00882da7e8413709980420a182d6523831e53d833e53aa37e53e8b4614182d23ab8a964a3928a01c893e2c981826b3895a46791a25378faa8c791322aa8bbe30f8e2238a968a911a442940878a625822a2139b2a222813605287d90c7c3420978eba0b5828609980720109292523839a68894320c78fc212d94fa53c94b61ad8b2601082d23cd86ea4dd9d7250490e685a91aea4b439b097804209980724a4831e12d839a53c44b72ab99190e6c26601080720b5825e0c78fc253e94b60a1948e14182d21ad8aae5398eba2c9871a5388b420e684b614186be3f6a7a6a999cc912dc04252d8aae52392928f485229109cb6a8691950e6c5060b486b616380423fd86be1cda7a650c8e2234da446730431f0a18266097807201094ea2a0827a01094ea47494b61a286c253e8ffa6af42d70d082d609787320a9826601094b60e6831e2f494e50c7c26601094f60a18a962c9825ea5c94f206091a2765a05653a919e44f8072163a1ea1cc82a63b4895a0c4929234a82a605c831e1eb89065388e5a1f594dd0e6c26601094f64a4825e1cc8072163a1ea7ae82862c9903253e8d6a3cda00a539995248f94ea839a10e57591ae5d742d70d0825e92687320a98286099807201094fa0e694b63cd995253a8aae0b581ae0c59d6aa768aee41342d72da82a60978ed209980420a1a49a53e8f3665494ea2e182d201c858e7ae900653c929287a94e61c694e21cc82a68808312a0589210a1c26601080721344267097a41e0d082d612d807209787260aca3d2923852209989d60a1a6ce06b8aee2c282de0c48a5229c8a764b48d4224da41a49289110a1c072097872692382b212d82d68f48522099863a2c98282182828619286f6198861a53394d291ca63d186c4b601c825e1c982b29238b260b4868a18695768df9579186caaa1c982b28f4a48e1c6958291a861a3ab87aa03a8faa8c78c3a388a3da908a4411c6cb362878c091bdd4a652b94aa52286b631f463b09787265c082820b584b601c82b28f4a48e14882660a19ebe1e68aaa26d82720158836a058a720c242870a082d612d807209787260aca48e2c9863a0a1957655ea37e533428701c825e1c9a48e0ac84b68f485220998b260a194d291c982e52e428712d807209787260aca48e2c986f67ee919e46990da4648286560861aa0c428712d850601c825e1c982b28dfa9ba0a582851bdd5128df9515198d4c2552a37e551463b52994ae52a948a524a84a802453b14e895a543453b550897e54042672c981a609e8cfa3a582662799ef66aa9ac66a6923614e85c6471a3fa52242d712d807209787260aca48e1638b6a2c9aa560a99eba3b4a202843aa5a93fa0ee2c082d6182863a19286622aa91ba84a86f5198c17234a8b262488a7a29f8b7246791a244f9efe8eda7fe530a62e552464b52f952e54c8a968c8a00918ec1a633e9d9a5b3460b18289726d2460b54a895a54742d783b82820a996d293f819e2c28b028f48b6a826aa0e2488a7a2ad87b623982d632e860a92144b701c825e12da41e51e44b701c84b6516825e92394821c982b251f8a9649fa46a001a3d21638b262b2945e302946a826863a06989d61ed8b42017946e2568b7246791aa7b4829644f91f2519942631187d6a31463b2a58c0a51a8eae38c9eda22444b701c825e92394821c982b251f8a9649fa46a2c9a202a96a4fe83b8d2a2b2945e05c946e302895a51a8b72a83919e3a894650acd00a18d425f12d825e01c863a0d080420ac94fd18ec042134c342518425f0d084b601094b653f8f3a0978812a9594e618e943112dc34201c825e204828219884d21c781aaa9582966d181a626f89ba09984b6856a001134c66201c825e20483c61d99ff22c9864a134958a53694b223c8f360b486ea8df93769e9958623f9421134dff2134871a52294d65348a9658d481326b881229c829a558481306b9f26204471b407864a7fc8b2624584d252294d63ac871a3cc995286c94be06984b626e8c8a7d8879a3ad8d5a8a744d3192891634f8b2667f8f3a43796f613494ae493925a6549efe46b81a6801a50e3888861245d49a8f194c11d9c3c6198825e7fc8b2683b8ea6245958a536958655396d22a5a00a7638765245cea683b9ff22458cb235c94d691c94d21ad9a42a3b4d733a987167ca9ff22c98f3a1be979e493925a7659efe46ba50e33e8d7257596d135cd512802951533ecb2606986ee279962932cdff283b8ea624587167ca8b26514944e50b96d23cc995280281a648f95d646ba50e50d491750f954a5308d72551466301c8b26) (ReplayFast.packedGroup 5 0x1a682d22c99eea1bc924e491907a7bf894e0bd8f6e1aa82851c6c1364f5a37e4f4824e1c6873b88f9c251c6c69a1bc804e9c085890e6c1361a68ede9b6940296799f10b5debe9149f62093a7763888bca04ca28a777a35d0acc1365ea813641882d60528ede04d83429d587621c89709052c71a17d81365ea83260e682d2198aa3e0ac86be402858e8408eba04d8b260d0936a4f5814a9e94197065821d1c6c2d699485f51bdc44e6ba46c34f693ce500a2aa4fd46630d2831d192cb4aa21463b04d9369134ce3218e431f069831e134832604d864a88f95d1192c1367fc95ce99495ca38c87621af863b7c782ea16244d30c79ff20c7a23e13481a604d9c266cd90621d886be44544d3994831f0c784b50e6c13696a431f17f832618e831e04d839a13485fb4008771134c1a604da75696a8a8204d8b261a683423cd8c0a4fe93d613493e638c8eae48f85fa7b6922e45c862e4f88c3a27b93ca03b89b69fe463b0c7861b402877117fc1365f3431f0c784b517dc1366b8431f0c98136709831e04d839a0698a8217f8f3a04d8b260d097ce17da34e4f586f28f8a4f625689724f899460a145ff96785f704d83425f394164f344d304d869a0d095924fe44b704d97a90ebc1360e6c3424c4433f04d9b810c7d1120b5c1365ea81364188136709834204d83264fd869a04d8b210a1c1360d083264fa4267259a505097d032715422b1c7931506dcdaa71e4137010813649080730d08071060e1e68559f39052ce227b1407304d9a3a06d807206087260aca48e05281360d2934a4d1a37e4c841b704d9a3a01c8182163a1024038ed20a98136052a48e1c982b206d89d62c9834a4ee934a4d1a00a2a5923e46b8b727ee895a4cba6ba4cd41b70698cfa7bd92360d29a3a8af9349060c13668e814a04d82660d2813608a93462a5934e3ce92620a9818209782d22758b6a7cb8b0e0a1932e2aaa12a28281b6406873a872834e4cdaa6e4cc981a6ca41b704d93ba060825e2d182a601c871604d934e08a93460a1932e46e8e220c4a3d2498814a1a29b224c583ae6ce807a7a590b609381b50a1c2a61c583123aa81362c982864ee97561db93190a1cf3a7eea4f646786fa6ce9319097c14a04d825e099c34a7fd425f08a834a1c5814a1a2813601c934a4d3934638d8f363aa91e216285f61bea3d20eb931908ac1822ab814a04d80720d2943a8f185fe4c84183069813668e8a82052813601c86c20d2943a4d2a3c64c88716)) (q (ReplayFast.packedGroup 3 0x4c48c0a4fda6e6a73971648a93e225090da4faa8ce38b42d72a583421a681364f98c0a96793f69b699f250042670bd82d605284b60c98f36198aa3e163900a18d86be840813667d833e0d093d64f49d7247e90e646b82650cfcf3604d833e0d0936a4f593e675c90ea98b42d712d82d60bdc13641842d70c9834a052a6520b542674f982664f842d70d0869a04d8b520eb833e70993e6302a62e4a78a1e2a4922a4fa8f3e4f89f16212a68a1b0414b0d281490accc5258e414b04d97aa0d0813641883260ac814a04d93120e681364f58eae19882d64f88a962d0871a1ce8f36) (ReplayFast.packedGroup 1 0x1a142f714a85510b5c5be0b585b101fc59a01f8a150b5c59a9ac426704d814b41884b60c9826605283420d285f60b58a961a68f3604d93e6))) (ReplayFast.packedGroup 0 0x34b5f399cd0cfd7de)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9058976343613068),(12,27954043472),(16,65),(18,34138538044),(19,8744166256178),(23,2309813579856415899281),(28,50675297),(30,15146926024837),(31,4403127724824422053),(34,17209454072986),(36,14519709495833),(38,8670640303837831),(40,2272956331817728807556),(43,1163753641891089874493583),(48,5912987796056060433),(51,2272450765578961759364),(52,28357499529),(53,6505733887642307588),(60,22586398345),(62,13766481745545),(64,14045795392137),(65,6732263973013640),(72,1192346509959135426065551),(74,53304491),(77,81505),(80,17488617193532),(81,51036093041),(82,33873542241),(89,53551245),(91,4511425704497863851),(94,3717733470827479055),(95,8951010106334816),(96,34426173604),(98,8460705126259886),(99,28367211157),(101,14317177346187),(102,7296516234747524),(104,8390190605607559),(105,55673428),(109,8388189403533904),(111,8988604915876527),(114,13423693340815),(115,8318657665518213),(116,7259960828305030),(117,14179607584911),(118,8742248285573317),(122,9776991860753),(128,5005812439456777),(133,2301023187322036889732),(138,13357528465028),(139,13690644608068105),(140,8177301155289736),(141,8313147726526476),(144,12528191876742),(146,12599998097555),(148,1959036859198928617502),(150,25811255354),(151,17350657146940),(152,17557486938818),(153,66159201),(158,55666837),(160,105667),(161,54051406),(163,16521178964052),(164,19661703626254),(165,7507628783386257),(172,4330504077833434153),(175,8313696806777353),(178,4566453168409228433),(181,8599858832560276),(189,4404040385506124853),(191,34423820409),(193,21381065870),(194,25543128214),(195,25543128206),(196,25543126158),(197,13078081645710),(199,28504801808),(200,4582072756899201063),(202,22590070824),(204,8455126335406616),(205,14594340333592),(207,41492510),(209,595841864647429464531217555),(210,62995568),(211,8811377792983181),(214,31720032396),(215,3842322986454537),(216,1034912703362023575055),(217,55388804),(218,27418214413),(220,6893260553058295310),(231,15959189649465),(232,1164166402237867499014),(233,13080099372694),(234,15829952974473),(241,17480965242513),(250,11429480527913),(251,16800080815780),(252,31182112809),(255,1034912703361480397316),(260,5335924989188919816),(263,4331843912636899470),(272,14525352717454),(280,15828877396617),(281,34558303981),(287,31859496607),(289,26881366665),(290,2292093696853433897),(291,2309849960702902086282),(293,6696735325321263),(297,8881056499690080),(300,37821063),(301,49722),(302,131131),(303,2338043515128281393833),(304,17555861104815),(305,1206476516774534385062567),(308,8744182524478),(311,34290095759),(313,32122162831),(315,13286391234193),(322,15899748553366),(323,8989158978988738),(324,4349860170315405961),(326,16724382280342),(334,8458432382542360),(335,8954180093729454),(338,16791486146613),(339,50412688),(340,32795871285),(341,23933823029),(342,32792193077),(344,4548367358535707200),(345,1182790753762456314403984),(347,17616119867445),(348,2310138190942297470095),(350,8741766837915785),(352,19899906073),(353,2273154701721228365991),(354,4477021460659260),(355,66975412),(356,8988599809293969),(357,33886689996),(360,64317077),(365,17478126174783),(372,4476809650927151),(374,7256723219595288),(375,11704360836745),(376,17349573925472),(379,2051487105161052909223),(382,66976449),(383,62972001),(386,8458432919413272),(387,16383071305361),(389,17488635880619),(390,66974401),(391,32139992228),(392,8738942889259560),(393,12523202180153),(398,47235636),(400,33750599818),(401,8738942860153369),(402,4566455716014561986),(403,8178539054834309),(405,302758125655637505354249),(407,13287446043672),(408,55673441),(409,15965241806889),(410,33886691565),(412,66158653),(413,32397680287),(414,2356327849308660257439),(415,16520376848465),(416,16588947661445),(419,32241664031),(423,8142461599575702),(424,8495681051632267),(428,34421950605),(433,4241209726848292506),(434,13218612853823),(435,6767377869733435),(436,2291727934576021056200),(437,19095687185),(438,9024753373896351),(443,65120345),(445,31736814756),(448,17557485093547),(451,13449173906775583),(468,97345),(469,131137),(471,1893949356404425923614),(474,34426185931),(477,16452322942635),(478,16317441463973),(484,8319551822711436),(485,3826243865606654528),(487,2236315538518929937036),(489,1140215542303947743653526),(492,7508382950170765),(494,17416819386501),(495,3465180049303437351),(496,14595962014349),(497,31862131341),(498,4566454199212137643),(499,31865277069),(505,8177645701632135),(509,15833181032070),(515,293118331709358220108138552),(517,4638442456232577172),(518,3027142627265470812689),(519,4439755275993715350),(520,44912271),(521,14389802781321),(523,12674016471191592),(526,15970888681608),(529,13839371951271),(532,17419511098025),(537,14321486209675),(538,16108059989642),(540,7260026192600708),(547,16455824417484),(551,4511425017169654925),(559,16447353732758),(567,16245767637132),(570,15760158970023),(573,62215823),(574,67230372),(576,28507712141),(578,16236619799100),(579,34291970804),(582,17487022115502),(583,11759152459977801),(585,16383207118022),(586,14321487285390),(587,16383207117966),(588,16383207115918),(589,16383071587470),(600,4438380401116386436),(609,4620463933734887618),(611,50157199),(612,16173550358155),(613,4566455298993501326),(625,17556941144751),(636,11969020535539732),(637,11970670340647444),(642,34017225417),(643,15147331848340),(644,17414663524500),(646,16797136160916),(648,63788682),(650,8811378313599627),(651,4294752974736757308),(654,4477021445709338),(655,25954172462),(666,29978615465),(667,17556010557156),(673,11704607733807),(678,8775229331048584),(680,2039502820681732633),(686,32408182473),(687,17486879217319),(688,8915967357323404),(689,2183725623458164249),(692,31327619725),(693,8495405637407428),(694,6266949333707289),(714,17555864247454),(726,2328621563323759043738),(727,12599194104977),(731,15950982434313),(733,45656344601),(734,2328621563735804318860),(735,8178604277584548),(736,16377552861231),(737,8777843493670038),(738,17350658451109),(753,37558921),(755,33736451730),(756,14250474810513),(759,34022483634),(764,8813030826404499),(768,4511953607512106637),(769,2254834446429674904232),(771,17281260293270),(779,8142874722520726),(784,17063674441824),(789,6990995647979850756),(790,17625669553880),(791,8531210907521730),(800,8777570231616681),(801,8530729728574633),(810,17074703667368),(811,9059457384681640),(822,41756302),(823,8390129952855210),(825,595888885037785379316514449),(829,17338547093529),(839,33885903564),(841,30648912531),(846,3501489288640009348),(848,2272848033494997996676),(849,8917891906114700),(850,17066901930553),(851,8917410466334860),(853,34273579167),(856,16592452820682),(864,17624986626133),(870,17487022103726),(871,32123737738),(878,302766098836366164282346556),(896,98448),(897,17556413734078),(900,4584540963213748365),(901,4602237942708659886),(903,17212950832818),(905,9024342813431977),(910,8988393650863758),(912,34425136853),(913,7755223448506533),(914,8460704581505189),(915,14045636759617),(918,4565151208675299985),(921,16378089732143),(924,17548074368662),(927,17548072537759),(930,2162419875908371944582),(932,7050089789165632),(933,17350658468020),(935,17350247147173),(950,315037542049191405510224072342),(954,32274501324),(955,26887657097),(956,27430821901),(957,17557481424577),(959,29986482867),(963,17556950052511),(966,34425137384),(970,32931145907),(976,17349573925400),(985,13484220849641564),(986,3981341954436655),(988,17556950868681),(989,14312745760785),(997,4265084945980945),(998,34426185964),(1005,26267917806654),(1006,26267917802558),(1007,26267916753982),(1008,34291970773),(1018,17626476928171),(1019,17626477223102),(1020,4602413868864597663),(1021,17557085609150),(1037,8456771290812967),(1038,33864360060),(1039,55465244207),(1040,15965241767977),(1041,2039504470084979726),(1042,4511425704496542861),(1044,53549703),(1045,12530342776485),(1046,2236405646243181450409),(1047,3699754734366028405),(1048,33864349793),(1049,14179207291023),(1050,6146009968129091592),(1051,17624996049468),(1052,219929),(1053,14502291552348172),(1054,213789),(1055,15964965992489),(1056,9024338374513288),(1057,211743),(1058,8177094318133820),(1059,51216481),(1060,8605117478447),(1062,217897),(1063,27955369608),(1064,28495620126),(1067,26213925400),(1068,4511953607518947994),(1071,4511425704498375309),(1072,11278062211593),(1073,211767),(1074,2190180382461434609295),(1075,9023985629319692),(1076,196407),(1077,2183901751477031449),(1078,211771),(1080,34279874207),(1084,4331843912084823175),(1085,25815466030),(1086,17549286530704),(1087,32262643808),(1089,529875341137587553456132),(1090,34271477380),(1091,2272956331818542517910),(1092,66450113),(1096,217929),(1097,65111672),(1098,600895647812502336055308),(1099,25195551),(1100,213837),(1101,217933),(1102,16518488317992),(1103,211791),(1105,16245767616140),(1106,16383070510219),(1107,37797946),(1108,21231596569),(1110,8738939655471680),(1111,47262347),(1114,8495820638098089),(1117,4330717392616596032),(1118,17488635093185),(1121,17488603052129),(1122,16448428265094),(1123,17280317884556),(1124,215929),(1126,61953164),(1132,16309914783909),(1133,10915890115400217),(1135,6415535501506607),(1136,33477200549),(1138,3501489288103136388),(1139,12392904609957),(1140,14594315676181),(1141,25817022516),(1142,17416687291012),(1143,16245767637147),(1148,217969),(1149,1178133293932505732580506),(1151,13217531190288),(1152,98321),(1153,17478134054955),(1156,51207214),(1157,1796800323162938719647804),(1160,13356179985540),(1161,8599858832296581),(1164,33480354509),(1166,26222869534),(1169,1173570163732780195902),(1177,4186212973952442504),(1180,26213925406),(1181,17139791923348),(1182,33476156099),(1184,3970782161138707109),(1189,8738106683715124),(1190,13449173915704887),(1192,108628),(1193,22994559117),(1194,4582419226525726255),(1196,8776878598490248),(1197,32409246288),(1198,31174195241),(1199,5779596979229192),(1200,4620675446903237295),(1203,2327141174671534258206),(1205,16796049549956),(1207,8744182538799),(1209,14312477325329),(1211,4402419562538366988),(1212,7755225462302373),(1214,100032),(1215,4405822435391023),(1223,13483394603208784),(1230,28491950096),(1232,16106311741099),(1236,7258857692535430),(1237,3248160771134209049),(1238,8777501914781349),(1239,26881365641),(1241,17063674441825),(1242,47266868),(1243,11979775302696),(1244,13216725880848),(1247,14312746809361),(1248,54625934),(1249,47259700),(1250,27971623559),(1252,4330505730185798208),(1254,2254868677379134655029),(1257,14315835168901),(1258,73759),(1259,14179603651209),(1261,14252499099295),(1262,62988400),(1263,31458155691),(1264,33885114060),(1275,11688989203405386),(1279,7332595706436740),(1282,8777703231672977),(1285,17075303983),(1287,8318657934755985),(1308,2292234640508090388),(1319,3572702457211719815),(1321,32260022326),(1345,14252498304657),(1352,28507678796),(1358,16731107859630),(1364,13219680297102),(1365,1206504493135420416938638),(1366,29175135886),(1367,16383072353937),(1379,6766965545009192),(1380,13378667734673980),(1381,8812409392309419),(1383,1201708178956937035095214),(1384,1903154712806092987422),(1387,8738942889292345),(1388,12529940123279),(1389,17480564685887),(1399,1118157697169370673174),(1400,6979104057921671),(1401,25811271710),(1403,44121128),(1409,73793),(1419,4620675176463976642),(1425,17074704208584),(1426,15964957594121),(1432,17143954774724),(1434,16796193483397),(1439,4582417027366936095),(1441,2346201392622937601567),(1442,17418833472196),(1444,2180470021879071580806),(1450,5912987796190301192),(1452,13481944761772044),(1456,24607800986),(1460,6839055647842948),(1463,32259498036),(1466,5660993815908733978),(1467,16383070518923),(1473,9024755127649470),(1479,3681987377532010513),(1484,17480549725760),(1485,4406377152540185),(1493,17076614703),(1500,15902170780814),(1502,2272956331814239162006),(1507,8988608012853439),(1510,17556950868649),(1511,13449173906783279),(1514,41468474),(1515,8918790362464949),(1516,8915898636247692),(1525,1866621937733729590412),(1526,4493340454054859910),(1528,17213353193141),(1529,17142344150709),(1536,32253730841),(1539,29969422397),(1541,58545292),(1543,16385210653743),(1546,8600337578502716),(1549,58545316),(1552,17479206497888),(1553,17350658477780),(1555,32930613901),(1560,114368),(1568,61980324),(1571,16795894581781),(1574,17479206497816),(1575,21247109770),(1578,9059939213194382),(1579,3681987383844184640),(1580,9059251231756456),(1582,50380858),(1583,7755433906367141),(1586,1792762938340823075972),(1588,8601230931712085),(1591,8313700577473049),(1596,17557086397166),(1598,2365677322208635611817),(1599,6777679272675922457),(1612,1485444804949573144442388),(1614,16237696440345),(1615,24469094966),(1622,24469094454),(1627,38609037),(1628,17486887375534),(1629,16034633436815),(1630,8601302889474189),(1631,7755433906366629),(1634,32528492181),(1643,8598475708082700),(1646,8775229330510481),(1647,14548209342641695),(1659,24204891813),(1660,2290536338346866392088),(1662,8597241712372266),(1664,17418832677012),(1668,16929599869575),(1671,23398792854),(1672,17556538482335),(1677,17556949271230),(1678,37798458),(1688,4511425016630686861),(1689,8495816744976017),(1690,17556950050991),(1691,4472546357173786),(1699,25817563190),(1703,13078079019652),(1704,16592453607631),(1710,17478142443583),(1712,51199072),(1714,41448478),(1716,4257213654637769241),(1722,61953188),(1723,16800080816804),(1739,34132786206),(1740,6890379216408575023),(1741,65092728),(1747,43063434),(1749,22860613670),(1751,34124382239),(1755,31182098473),(1757,17075108172456),(1767,8385302769987123),(1768,9023577350764591),(1777,11770663341188),(1782,34132786272),(1783,51216528),(1784,41467962),(1786,51216480),(1787,8493685769052814),(1790,31181576296),(1795,16791481905205),(1798,62740109),(1800,16793897839164),(1801,34132786273),(1805,16386434642598),(1835,65885834),(1846,50675246),(1851,16386692306598),(1854,9023993152580152),(1868,8601221393867324),(1875,8811378329066123),(1876,25854794034713),(1879,8918308121844418),(1880,8742592823282888),(1881,32125832847),(1882,25543124622),(1883,61429403),(1885,8918855859934362),(1886,8456771172868662),(1887,17418428455620),(1889,27836912270),(1890,5984022775561750540),(1893,213845),(1895,8425243860378778),(1897,13357121608836),(1898,17143959761079),(1899,8460704180427947),(1900,16524806543015),(1901,22590046248),(1902,16589228957329),(1904,31855302282),(1905,31855302287),(1906,8775229330510472),(1907,2310120247737570400922),(1908,8742249091680456),(1909,16660762289829),(1911,104107),(1912,22183746186),(1913,51728549),(1915,98462),(1916,17143954770068),(1917,62215818),(1918,28506688165),(1919,9059458332065983),(1920,27432946341),(1921,15831159361167),(1922,16930540704391),(1923,8354875116201114),(1924,32930613892),(1925,64309909),(1926,30648912525),(1927,24203315853),(1928,24204103845),(1929,16317162541221),(1930,62215821),(1931,61429389),(1932,17349582640293),(1933,27425315465),(1934,24472538767),(1935,15958114345532),(1936,62741675),(1937,53552781),(1938,12393575687306),(1939,17349583166180),(1940,26757124263),(1941,16933634019990),(1942,25682597543),(1943,17557084275375),(1944,13839362495620),(1945,8706651596096695),(1946,24198325389),(1947,24206191245),(1948,8178677569393288),(1949,4511953607518925965),(1952,17556950848169),(1953,17143951617705),(1955,44113960),(1957,22586347544),(1958,6768549334431375),(1960,8742592823282856),(1961,8386960789421713),(1962,4511425704483954829),(1963,27419548298),(1964,15828877659785),(1966,17626477194911),(1967,28642218644),(1968,26267915415087),(1969,17625670871253),(1970,17625670855349),(1971,8390120671074351),(1973,13378805574973500),(1976,2254617815286635663541),(1977,2365785726222466402504),(1978,51304494647),(1983,213885),(1985,8385307085921804),(1988,34291966669),(1989,211839),(1993,21380014731),(1995,25952075418),(1997,8777776389260469),(1998,67192972),(2000,34290893471),(2002,17556950048415),(2003,24474904213),(2004,16797136956100),(2005,4494185087027729032),(2006,17349582640361),(2008,32805067465),(2010,16796599294612),(2011,14252096437905),(2013,8460567150432424),(2014,34289608370),(2015,4582425149175311505),(2017,17557215627458),(2020,17144362944706),(2023,31320002725),(2025,11759150178277958),(2028,17626207217372),(2034,17626208774837),(2035,34291942071),(2037,17556679805122),(2040,213819),(2042,44648504),(2044,66446017),(2046,14317183640199),(2054,17419644021429),(2056,7507627165947014),(2057,4406377427791897),(2058,1155105404916419293237),(2059,17419646130381),(2060,51734693),(2061,17626208786637),(2064,8385585185578534),(2065,16042700419222),(2067,17557486927023),(2068,8319276140536460),(2071,16662522611883),(2072,2292093699007478831),(2074,19364385929),(2076,30645766805),(2078,16588409740424),(2079,16798201504936),(2080,28497488530),(2084,1118157698753278025784),(2085,25547069087),(2086,7226147490568838),(2087,62740106),(2088,25854790888985),(2090,27425315460),(2091,7084107420474503),(2092,4493411031109430934),(2093,13286388872337),(2097,8918308660563138),(2098,215881),(2099,34021169307),(2100,14316640475275),(2101,17419776673986),(2102,32397678225),(2104,1173410944970488760324232),(2105,13357121610372),(2106,8668436842238614),(2109,16039743163012),(2110,8670227180917398),(2111,11702210941977),(2113,25546276491),(2114,3898336713567707784),(2116,11564236477062),(2117,17281662946454),(2119,17479216185407),(2121,8177645567419016),(2124,2032968233056112547972),(2125,6147068119103343638),(2126,23932512403),(2127,16383207119558),(2128,22992986767),(2131,13352958760068),(2135,17557489016479),(2136,4277589541349825160),(2137,8988395661241998),(2138,17138985554577),(2139,27417975428),(2140,16588827087505),(2141,17350254516970),(2142,14937669579918),(2143,7754883076790411),(2145,26267917808190),(2146,26267917515835),(2148,61937720),(2149,62496963),(2151,13449174320455215),(2153,17548074373791),(2155,3898618669983928453),(2158,4511425704498371204),(2159,17135757513375),(2161,20036262538),(2166,26267918593134),(2167,17480430476334),(2168,1196884210842746260915354),(2169,67196068),(2170,17557083483807),(2171,8389854532038313),(2173,34273584287),(2176,34273574554),(2177,8176540945817732),(2178,16524814698700),(2179,13245351814817880),(2181,28096404105),(2182,28507736741),(2183,26267918564407),(2186,17557489045720),(2187,17556950077656),(2189,25854782762537),(2190,17625670345385),(2191,66970305),(2192,9024342807637673),(2194,16864778488461),(2197,17213353486002),(2200,16383207118025),(2202,16383207119502),(2203,19364911748),(2204,8883743705385140),(2206,17350658477748),(2207,5992758082556969),(2208,26351310916),(2209,27824827531),(2212,45700751),(2214,15967526408840),(2216,15967526408868),(2217,22852684296),(2225,22995357327),(2226,4548370807282558100),(2227,8494304110138001),(2228,16593392081550),(2229,32123737741),(2232,17349582608037),(2235,34426180325),(2236,6837538849098884),(2238,17143546867375),(2240,17143550808771),(2243,4477021058004511),(2250,29980716206),(2251,12390750011444),(2252,14246312750225),(2253,16513918623840),(2254,31856872068),(2255,17075106320552),(2256,12388858619935),(2257,8213862748890262),(2260,14321480180360),(2261,32793761908),(2263,44648588),(2265,16588423123601),(2266,51035567181),(2267,62740111),(2268,17556546639550),(2270,14319869312144),(2272,27961935952),(2273,8918235100058308),(2274,2183408072502833207),(2275,32677944012),(2278,14595956746893),(2282,8178469798251177),(2287,8460701361315983),(2288,8811378326978195),(2292,49888915),(2293,14321487258247),(2294,15969947823752),(2295,8847524773337796),(2299,4348800023405075594),(2300,8353017402565256),(2303,31856872077),(2304,6837401410671753),(2306,27955371141),(2307,6697079466695815),(2308,22832772655),(2311,34288796319),(2314,25303961344529),(2317,2051487103508289498246),(2318,8493823476189841),(2322,8883537143519924),(2326,16797136145029),(2327,3754291962408939140),(2328,7296517979840132),(2330,8985372406915716),(2331,4476170964603865236),(2333,8953906156130998),(2336,31856873637),(2338,17556679805075),(2339,34291942047),(2340,2338025325771463683765),(2343,34288797329),(2344,26332602867273),(2345,6837817086647940),(2346,32930615461),(2348,31853726340),(2349,25546016830),(2350,8742243847164512),(2351,53577357),(2354,55650951),(2355,55650955),(2356,15965778661437),(2357,31183161448),(2358,17556950058174),(2359,2365785688831270932647),(2361,27425327757),(2362,16524545464485),(2363,16524537583269),(2364,61950092),(2367,25952075406),(2370,6836439740124292),(2371,24202299088457),(2372,31328406153),(2374,34022468292),(2376,32128194186),(2377,14663736976548),(2378,18281157157),(2381,17480549957663),(2383,7261128526208650),(2385,8531211309390530),(2386,16447352950406),(2389,8918857743186085),(2391,98879),(2393,16035036089990),(2395,16448428265639),(2396,17343110496832),(2397,15829951401609),(2398,30645766793),(2401,45664479769),(2403,16036109831814),(2404,8139638313653380),(2405,98335),(2406,26222869568),(2407,50687663),(2408,33864349792),(2411,9059457927827623),(2412,9058976331537544),(2414,61164169),(2416,9059732266254505),(2417,58542220),(2418,16036111405223),(2420,30645766797),(2421,31316855437),(2422,45700749),(2423,11980184308365),(2424,31853726349),(2425,11770662554756),(2427,4602202074095644335),(2428,31855302285),(2429,23398797477),(2431,17693302668408),(2432,14179607584389),(2433,29976239749),(2434,114340),(2435,8847939646900418),(2436,8988608013636778),(2437,17557086395582),(2439,34020367043),(2441,28501158532),(2445,26213924889),(2446,17143540567176),(2449,1173551410118320487483),(2451,8387168023956622),(2452,65397441),(2453,17419509793461),(2454,2217904083270107237518),(2455,4548370463685167252),(2462,24607800974),(2464,17556950080692),(2465,14252096430734),(2466,14252096446097),(2467,12531281242258),(2469,31726848068),(2470,17074032578728),(2474,8989295878964393),(2475,8458018987737105),(2477,34291942063),(2479,4331843775197945998),(2480,8742555643439),(2481,27835835019),(2482,4638583953396432543),(2484,4330716830105901632),(2489,51035544123),(2491,8671741968487078),(2492,34404333103),(2496,24332266035),(2497,17480698911902),(2498,8883537143519956),(2502,62217387),(2507,6697629893874318),(2508,8987161398162573),(2510,2292234987869616190),(2511,34124133984),(2513,17350658479828),(2514,17350658479796),(2515,17488635882218),(2516,29173310630),(2517,17350657147575),(2519,8811378329081498),(2520,4006810749039628455),(2521,34157491941),(2522,31856872085),(2526,17074704208552),(2527,9024613790093509),(2529,8175923277681316),(2530,4582072751254175263),(2531,3284962043658266665),(2532,1173364702432691474763926),(2534,2051487103507484191878),(2535,16455154094728),(2538,8527906587098770),(2541,174927),(2542,4186954599251923601),(2543,16383071298190),(2544,8671741968469127),(2545,4602590134457166511),(2547,8742248823246024),(2550,12599196731528),(2552,17557083483823),(2553,2292093699007471135),(2554,13237654147853849),(2555,8918513877615797),(2556,8988453895183406),(2560,9023792384938641),(2561,17557084270255),(2565,7508385776350865),(2569,14320673301132),(2571,8813030684322482),(2574,8495679036007052),(2577,17212540022453),(2580,26130208045115),(2582,62215835),(2583,33885903591),(2587,28493292685),(2591,15829951401615),(2595,24203315861),(2598,19498866769),(2601,25795002429),(2602,3681987379683697216),(2603,14321488044679),(2608,3898442266671648901),(2612,8988604112669841),(2613,31998188233),(2615,55405747),(2620,34404334093),(2621,6633563740605292617),(2622,7224499296082059),(2624,16931750506150),(2625,33483489982),(2627,17143954774676),(2628,4494115953346693256),(2629,17551303466641),(2631,16247378249356),(2636,8883330574543013),(2641,17419503764151),(2644,9023792653376197),(2646,17557083487415),(2647,24199899780),(2650,65887403),(2652,17557486923423),(2658,14179604701327),(2659,8777430504675472),(2661,33330098216),(2668,34426678943),(2670,21594709194290),(2672,21594306541103),(2673,66945695),(2674,50687647),(2676,50683551),(2677,4477021043056154),(2680,23395352622),(2681,32528492165),(2682,21380013195),(2685,17349582627469),(2687,8883537142995668),(2688,24474634901),(2689,8776879538801800),(2691,14114511200901),(2692,8777841881485974),(2693,14252499107503),(2695,28672412644911),(2700,8775229331034760),(2701,17139791915668),(2705,34020880053),(2706,28366687287),(2707,26267914632251),(2709,24607800977),(2710,34288004767),(2712,1792763079078311431300),(2716,16796194523781),(2719,16593392080073),(2722,11704628443183),(2725,8670640299928734),(2730,2143720755092259411080),(2731,9024342812893353),(2732,8918854247750298),(2733,14251959336593)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29965,get4 s29965 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29965 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e6c1b65a6aa8a06d86925cf42b35d095c659d973e5d282b29f94b2b1a496f12b0c4ca0f648eb13288e9144db6e36885112a4ccc6379a0d211549e729c8a52842401f14d801d1f6c5361f649db01095d91b3c6ce5a195f1267d1765d6976e254977d242d3929ab939d224c042563478761b988e60847832d092769128a191dfc0425d646e78cba3424d593d1186c98e186455f1b9877e72a855e73f477f1b985761509cd51b9dad66a585466a9463b18e947519dca022d3461b084833d0f1c31a57e431f04d832657f4057015a8c10a0caea8f74237004a2f1072c04247541c792089e60e0415f6419b861009ae504ec04a1a496bd00adaee81fa9e60e240279a3838a2e58e821b940130048326004813649c40130049ac1007c6ae0124013072813a00a8b464be8ef64c38eaa05782820048026007831e4ba815a49b97561a4823648489da07180f607a415f00a9ff296587820a08786057a8d276e83c600a9ff248e415f05786762eb93bd057c012009802a987815e6f7802a40689c500ad2fa186802a2eb8b9a348a4be4c292f61ae8909186c02a0a080121e080261df815a5419ac100ac01200a8026007861a04d83264b3477f04e82821df87862eb8b9a224461b04e82821df80122eb80262e6861a92f815a2d089a2507a1962a48d15186c13a0a0877e1e18bae2e6861a224cb42267461b04d86ba2eb8b9a348832624292c5072c1ca449413b186813a423461b04e9be9129cee2724413b186813a198930a1ae81ca4c184a62ec8b9a3a38bae74f900e4c08d1674c461b04e86624c286ba07293060698a8a129889251c82564ab413b010813a966813a18649db0a08bae2e9a8d64ed8d9104ec1ca0a0877e00487860098ba62e689da0c7815a04d926e04e823675f8ac24ba899a1a4a4ba32699c508dc13a04d8bae2e692f64ba8692674901a4c08d1a08d431f0a080122eb802a1e080262e6801e5419ff20c749db04d9be9271cd5a715461b1989ac10c7cd1a92f8619072c1ca92f831e2eb8b9a346801200a8026007861b9799199072d2fa0728282268a1960c78bae2e9801200a938206c861a364431f1e082820729dba92783c60788042276a59a7fca0da271927a0c7a635276d2ae1e082820729dba92783c642b49c72eb8b9a92f8d2246641cb07289c60109291271c1ca0ce804249a456f11e9b1d072d1122e681ca2eb8d162eb802615b845200489c515bc012009802a007a5e60cf81ca2eb8b9a2768d16004802a1dfa51a09d828240581c61c78bb293f831214c8a5229d97ae2e680120e4856e4e149db0048026271c15a46641cb072867719d833d072c012009815a0a087862eb878211489c68de81ca2ca8935271e9062eb802611489c6004815a2e98b9a00787160f889da2caa30203da63a0e2919a65c92652cacdd246649db004802605682821e18b9a007aa7e03da63a0e280266d349c70a08bb22e689c62768a6e2ca872668d49db0a089c63ae8b62276802a0098d729238f467f382e28deaab2a63aa9535cc0260a089c611280120568bae2e68d164664d5ba3c99b1267e91e236899e3454d477159bd211b9c951b9c53216c46e32169e0e23546df1b7959a59e86e659c46df1b886de59f46e357486e25704cfb06c82112a5ca96991490f39b890d32dce2250244d31c284d132cd0fe33b8c7f010976531ad5ea0c9977d310d6ca1a2972930fc1522178d45302c04258641b706d9c727208dae72141b706d8db636c9c8d06dc1b671d4c070efa7512f2c46a2efda5e27a9bb9052e9ca0524b736279e752d4c71297d414b0528662a519fce5ea9c260d08326967869267c448f2d189d68d79aea60d81523e18f7e22a848e65e414ba7281492cdc4827254b2309e85592c6c46a6ed4acb83f993a11b85812a4cdce1dc4a1f93c8a179769ae91ecc7b205949ef0e0a48278889e701991991b1c11e1b1496780c89baa0e8dfe31e9e1901fc59e01f49436baa4f2044a5da1159cae35ea7e124fdde662f49232f89dd1182e03265f453b1829ebe14e491748c8c05244c3c210949074a596ad21cd70e5a3863659343471e689b666e41b306c8871013d3f255b9572532804e528429f278829e0d1404f3ac804e9c0a30d23fcf328878fba5298d3259b48f331a8431149cf2a7ec8525224c6624c3488b2bf8af28d1a0d5218c136528484b04d9721204c13655c476f04d956518fcaa663f435319893c50cce3360cc832e0d4461318f96e218497191adc6b61db46c71b184591f9cdb671147db1549f4e15647af03887e51eac5be08f85ad1dbc26605047671d987061c295a91d9e78a585417759d938e05d95c518fc63e9e3448b506848a55a43530d493611cec3264f5471b12d94c91b0c2661b042b30f982b11b0c04a1adc6b65d1868a5b946b71ad869a5af448b559957212294a11aac0ea084822626aa6011a1ceaa80943d30f583d22e8801a14a463746d8706434a21d17dc6b605043af4d98c410e6c136596433f4ea833d) (ReplayFast.packedGroup 6 0x1dc90163e38f7e3e185b20848226981841e9ea8302a379dce8e3441f08995ee1aa8cae6db43df0bb82ea659995e0fd98c10dfc662a7840fb0cf86b61d88a3e10fa0fe218a27e7a5402705884920098bee920a5e295e80fa736833d03edff213b91121dc876208495ee3e184e200a9b766db402711c802692aa0ce4e1a0b64da40271d8a6561dc901a9ad8162779871e157861a2e38b922e58be20df802678b80fa778816a19282826cd95ee08392ba0f7834a70a8c4a1d743df18b86521ce8b2903ede2e1c78016045810a0f784f636380fa9a295ee3bb9b6d03ec32a0599b6ea8580f9009cb921c7a656466a192777845626384da353802200987660ca83ae107862e06d94a51d9c02208482762828eed186c38a974802a0028a22466455f2fda57a974861a46641630588bee0e2800a77d806e95e814a7f39ff296787621c5a9e20e6a0fe10f91510e6d3f20e695710acc76e20494ca5059445058c1622fda5d20ac416305882b34668b521d841630aca0ce7cb8f9a4069fce04280169748b9278b8b8e9758066052833e57ba59e0548d920f68b9a0589b6d0ace5d22e49e2e2e380668339f2e157aa463e6901a405814a7f39de6778816a967864a0a095eea788d9224e820a26d8e661a482b11d7c46e6f0416308380f2058455f4da847314d83860e0a88e2e5800e1ee81a614b853692aa88e787a4827799e2215799fa11b84724bb46ff0558dad1adda3a453468f04d9379197c4b28444637091a68e14841c747381c5162ccd2050453f3b08e8218142930a59b5e0a4839b0be9be2505868d0a4c2960bea9e244b82fa96886fe0be831a0e6922a96782910e6d56e05195650a5c39a5fe97fe585a9d299496a65fc82961d8439b14f858a0e6a6525fd439ba748d72994a9ca5c6956a5a7870a18d8399162e652583453f14fa9d2584960a051922a7c5858a96795b9162cf323aca1da4a6875d14fc58aa72865e58295aa1ae8cea34c9c4a14f9c4d162c58a584960a56e81461d9829248a458b1d886be28f866e16297ed19bcf3223f924e7f89efea7081465cf465f5fb96a2162d4165d140cb0c7826603244d35d594c9032c0ca3aa84d2162831a5329756197458b1ad866e22280ca28e824e95786ba3cc8eaa3ed858a4938e227f885b2140a9ba5714a3b032866e1ae888a2cf8f323aaa55e3ed924e41e9fe27bf8f6e64c95c5134c66e1ae888a13493f228e95b9134c66e22280ca1ad8ede134870b0139179134c6ba0c694a2506870a134829216281a64828e2288d9f62542488b032866ea728ede1d88d7628f466f0328eaa968866e1d840130048889192c01219250ef004a46108ac01208a50eb004a5ed439c012632405f004805d131c01213144bf00484bd06fc01206f47a700487a5258c0122584d430048d4134ec01234e50df004962d434c01263e4ce70048ce51b6c0121b6467b0048679143c01214350bb004aa6142dc0125f540cf00480cd42bc0125f650ab00492c1429c012555509b004a099425c012951508f004a4d9421c0127e4504f00497053f9c012799498700489853ecc0128314fab004a401098c012098419b00481993cfc012a054f3b004a7ed3cdc0128534f2b004a4a53bdc01291a4c5f0048c5d3adc012a444ea7004a7c53a8c0129244e5b0048e593a2c0129aa4e83004922138fc0129834c830048c8138bc0128784e2b004a509374c0129174daf004a0e533dc0127694c870048c852edc01283548730049f35212c01280846870048e891a0c01247d44eb0049fd5104c0127e143c700491c90c8c01275741430048bb500bc01200b40cb03291865ff40cb00483c61ae8ede0509572032917a01386820c6961608a96d25a9832246f9b650a5c6be4249749032c3c61ae8ede050957203290226af82ba73c40cb3b7804e59780caa72a59e13a40cb55c8652610972280981a67af97a6004957218ca23631480ca486831a426961610482965a943c70d08812709431f0f1831e5f043c736b884a36b8cf637497b60f1801200796d63b7a9ca5c386321a181a60a5804e21c4dd30d08daf54981360c993e533dcda63b79179212c3425ef404f7fc8762013956e5fd97fe3aa8cf619bca3e5d59745013c7621ae804e13a871628f8d7655c884a5fe920618c9be69c6866d35dc6ba35d82d269ba9d63aa971935dc6ba53296f25d08a3b18c9c1d19be5da86444eb6f69be20b49b3628ea9e10a4df168879959013c7727fc87621c7a59e6f8866e0a481321ae9be21af82d26cd8d760939c1e0ae804d0a4cf361c78b3e1ae86be087800205c84ea37c8ce23db922a4219f166568292887961519bc7727fca59e1d8871e6f88f360b486ba1af8de637a89ba36b820e466843a19b9fe2436924e48a995a9b9a21e5f04daf6f882d21ae86be10c84ca46681326cd8d7609385820134d772cf912a6f64d731ae8049129dc821299c29356dc466c3847a7204ba770a8ba67204bb37209c4612099a12ebc0125a44ba70fe9b71)) (q (ReplayFast.packedGroup 6 0xb78b123df85d230f438f0139dfa40b91c240a8bfa2da8f360e3a03277986aa01f84be2f7a01a0c88d021fc8561174c8b24708b6a80c9de680686aa12f438f77e804e40a902e39aa90e4708b422758bfa2da90ae00b838e0b6823e2f785a618b404b3108049169cb9e2168e2d158d0862e1429b2d29de60e28282955412f05482dea3e404f26e804e04b8152087412f26e804e04b8f3608780720c1a5e277991dd01cc9ba087815201c412f019805a0864073336a3ed013c1aa0648072770804e2348cfe2fb8b422d28aea26e829a089805a96e84163ea83922e6a356158812e373a23a1dc8b5104bcdfa04b90861868bf22928c360504563907979a158429b01380722348bee26ea57a089407326e829a01c9de623786fe975978d01cc04e2d0819e2d2829a01c8ae62b881ae0648b6a0de83763cd802e36b8b9a263979a466a6122f188ca922a3662ad8d4244387f681184310a6c04e2d089ba0a688ca779a82677e429b01c89ba0138b4a2d08aee06b81aa2378bc61bf829a974a5d62e38b92567429b1af81ae06a829a8db85a610c9d667cb86860109732174468701081365e145a73758d450a6cdf237d8c8e04bd026198870901cc04e2bb89ba80c88de7869e1e2e48be20a68df1013c04e01c800e92c82da27881ae06a89ba2da9de60e286e22e38be237c8dfe2848dad01cc9ba067909a06493a600b404f064819e26e8072013802e01d8bad013c07226e868637c8be2349807226e868637c8c622f881920678b6a0dd802e27882da0138e2e2ed885a3ce8fa5013c19e064812e01c868645a89ba37d8df22f88c6206b87f60dd802e0b681aa2da89e21b1919a169804e40945a73cd802e0b6830a2788b6a3f584127c48d4241285a62ad884a286468704b807206b81aa064819e26e8686236837a0dda36e00b919a2f18bc2368814213a84127c4851e1698e1d2f0cc629e748db26e868601c88da2c2829b06b81aa06789ba80c89662378bae786829a2e3830a284cfda368412f01c81ae06a89ba323aaae37c900604b86863688b8e80c9e1a23748db26ea0322354687064819e3338cca282412f06b81aa064819e2da83768db802e46689e20b68bc6767a79e368407306b81aa064819e2da8d0e01c8a422928a4e29486862ab8c8e4708a120dda65200b82da2e6979a3c68dce0c286be04b9e763cb85d301081365a0972a5db85d25e2412f26e88da0898b06105812d284c9ba284468726e8686284e3fe4e9a3391a1c07233f8192067837600b8a123188c92425851e1a18ab5284cd0e064819e0dd802e169807228488ce8d9a46e09a8ab5284c9baa0980723438192067837600b85a62fb89ba284841608945a71698b8a84e4a13064819e00b82da2938a4a2908cfe3438b6a2ad884a84e8a1a14790b20508f5a3578c3504bcc362fc909501cc1aa0649dc233f8d0e2fb819e26e812e28288aa22884e2284805a96e8faa0e48b9a8d5861a01ca41e158c04204d85624a840732d4804f01c804d2e6c5a63a7a1392d4d0262714a13067812e06489ba2848a0a22a8225284c9ba2348225282cb6a8f0891b00b909a284412f26e812e03ba3f28d9412f26e8a3a2c1812e372a5ba3189a662468f360548192086412f26e8a3a04b8f360548192087412f2fb8b0e343812e8cc891904bc9ba28e8b0e2c18afe2ba8b6a2e88c2e282815206488da04b831681786163f3a95128ecb062ba8066284c0762364a0b2c38b062ba839200b8432282a1322f18305282c84a01fa139246d0961fd8c0d23fcbc21ff8bfe441488b3a28ded21ac9da0c98c7d1eec326576476f95c97851d9c3f66d942d72ab8e7a0b585b216f8c9601f45ff17f82bd1d7c04231a873b04d82bd1aad23239e8aae27582a65f980128d18ea119bc1b213d42bf43f82be529a9ca0d242bf17086aa5fb90fe1ae95660d293ba1ce97b634785e205399ca0af8dae3bd822a1af8a3e19b97f10afc05201882be652473b43f86aa5fb834a4ee95660c682963bd973e7d097ea5cd8e3641796dd0a5c86e03282951bbc59e16681611aac6aa5cf44f373b84f11aad56660090fe92397f20b490fe1a4a9caa7494a669b9699197cb127838869194e9ea00b462f320861b4218f2117ed852619845e60c455f35688c26fe44ef65b89b679144e362f8609122db36312834911cc6925d0441f11b9bb50f7c75e720439f069837f0df9c21058e3560589c210dfd8d212099ad058cbca66b40fb12980fa11b9c520e79c1d03edbce6eb8ee26f0402705880fa975802697d9199058c772009837e1d8a5f628fa48e03e8162415901a466a5d224683de1979b6e7a343df0f79b6e2f1820e81081b640d43df04d963258f96569b0965d0dfc0fa0dfa57a2fd8f9a4008162009a7050dfd5ee0588026415837e01b838a2f89b6d0dfc02611c936a03ea65657b8162415837e9759b6d0dfc5fa284837e1bb9ff257b83de160866212240fb05880264158bee920a5e246c838a95e806e1d880fa7fc800e) (ReplayFast.packedGroup 6 0x123daea8d788de3a7848e17e98361d886e67aa8b0e3f38f7e9d98ec939adbca39a9c4d3b2ce9e7838b5a3468f7e79d4e6b1179b15237daea123a35e0598cfe234901a40385fa60d8e6a16f85ae2379ea939ace4a3174b7316f855a317448f39a85be39a85fa8d798366ba876216b848e403901a3778b721659aee17a814a10a83f276d4b730548cfe2dc448f8d780624b59aea60d85fa3a988ce5988e6a123866a9d59aed2dcc8de2dc4ea73a78d1e3dfa1b939ace6a4da4e9f3e388d23474e6b8d78e4b14d855279b8559391c86e28e4e3709982912c8cb224da4e2f93388161569369122c48a57b46e715686e537bc24614c4dcb3d0834217846e716f86e500ac4562e48baa00a4d972928a5202e4d8f2fba071361d0ce67646f71f68c5e6bb8baa16586f507cd9e607c98e135dc5969c2416f04aa96a05b4d73a17a7cd349cd268794d4f044a069352ddc2002a33934ee71a2874b377158b3666c4d3304d96c9317cc5e0724d27351a3fe2714c5f7fc877240386c12b5e1e678689c51e9c5fa8ff8c3d1a7caba2758aaa795869e3b287a63178ad5333df263368fa9332c0e636b48ff36c88fd169cb9216942172ab8215312c066312493f24f860932bce1a1854c6b3838141312c5364e64c032788c01310c2a603349873be89852f0cbc236846478a998e1188d5ae35286461884c3f614986611b987d1e7cb9e2ea8cc61e74c0f019805a4b94bff4669de26ba464719194f52f7cba22e3905917dc53617d4bcb466a76a8d74baf166a7692e6e98a2a841f760c986611e987d079c1e664781f663342032e69c75079c1e60804b876498b866384b9b11e9b092e1c47a6454b2b09185b12a8c10a02a802d2a1d78225e915928ec0ca6cd458b3048589284ce6e16f43871ab86920e1491b24690bd27bc1365bf49e704d939d267e36e087497b04d978125dc8f6086494b72b8b11246cb468e648df3868f590f4c5ea0f448db548933a25d894a5f248bb373a1ea40946df401904d07dc1ee63141e707d81e5080c20268346cf1b386dd226c58e7ae47f725a9759102d64a1029af91cfc1b215346ff22e9dcd0afc6fe4e7897a0af46ff25d89724e846db04d832627646a736980421a946ab010899d1a9e6d22569761158c2be9b4976912fde0e2fa8d21125cb2e7b5441f26fa8250e1c0425ae41e768381e666743172f89e1a46642cb70e841e71642b33eaa5790a8cf36527802d04bc136007804e0ac81aa1cda91635e9d6a0af82a204b804a0c5903286f82ca76c838678ba1910e1da8e01097861ae8cea74385ce6e642cb466a40e426412f0078f462d28d8604b8fa62fd8ea60e4984e0739dde466412f0078f462d2873606a9d6a2da8bee0c886da2778f867de812e14895969cb412f0078f462d2873606a9d6a2da8376565812e903802d0a8c01e0ac8d862da84960a88b4a3d19de60b2864a3e99f7a277a482978aa02391959605892a10b2cea692a42a30c589ee013804a779801e0ac873606a9d6a35e8d863f4903221c84be0b28aee0c28a520a88bae26d838512fc7362c2885e34e806611591990b2c01e1cd81aa0b24497a9582b10b2c1ce33d42b3007804e0b2953a0ac84be3f690f612e85628db84960c88c2a18bca8670e45637909a0670e84a26ec44978db849512fdc5612ec6a6a2943170e39c550acc2b2007804e3f683160648d9e01284971bf91990e1ce4a3c843170078fda0c5800633d43170078fda43d9d6a01382ca426831636786721258c2a3658cba46643170078fda75a909a0b7a106a3e42cb00789a206b8856541a3d629c82ca0ac8fca3f683162bb83850e3c0425ca869a5e142b301082b21a142cb21589a28f5801e2d28f460b283870b78a090acd72a1a69c55012cbee793401f012801e1d5404b04d804a00784ba5ca41a393385b1012c772007c04a01382fa04d85fe007829600990162d28762a72871e0ac813a0dd81a2366817e7139c2e11c86322ca41a326881ae215a3d64ffa2863368919012c1a2013838640a807601997b217f804204d899e53b978a5d6976e34b804a2a89641012c0420dd80490e1c04e40a81a201d805a003800626daa0e2798a3a2eb883a40b8bee3198c960c883865f89f7d068c04e40a81a226d902e2ac838e39b84be77980ee7d544bf26d838e39b8562502a4b10e3e03266e8381068c04e0e3902e06885627848b4a12f45632d28e6e12fcfa68338282463820a054824b3cd8305068c04e0e3902e12f8bee3408f863dfa33a0e2856206888aa217889a092802e3ea819e086424b013a33a2fb838a340908615881a22fc8c820928619174c1365dd41a32d28b6a0688b120b782da00b456329089de18b41a33408b4a2da819e93280da16c8562068a8de2c441a30068b0214c8ba236b805e1cf8d8e06845633a887f2578424b2fb838a8ce8a527c98a4e36b8b0a0c1819e06a802e2fc8322092a626301873d092c24a1cf44bf946902d0e3c04e2da9dfa2758b4240a902e0e3885e))) (q (q (ReplayFast.packedGroup 6 0x1208a0a6044de3378a4ed2dfc1a677b4a0b239a4e5063c78627592a1040c9d6040818e2df805a784a33a2824b7f2908a5620f8be2063810223989de2759f9e11a8c9232598523a6a4ee282c37e4a841032398a562909e1e7868be2040883d239cb7e26c899a2be8a562968ae22908ed62398bee3d0883e95e846a10598521de8cc68b8870330d8a0a1c08d9a13687613d0cbee11a98521de8c6e7894ed72df88c226d92a630f4ea7614846b604846a6194b7f2958a4220d8b2b96e8831282cb022bf8afa2978ae23809dee26d9f260c1819e2824617069804253a41bf275a71a56581be185487b2ed9595011cde63778dce2ca80466ef9bc221e9bc92cac04611a9c42713887a7114a976f0846a711456b663856a15d99691bbc6ee8d744ab11a9bad08fc1365fe414f2dc87aa08f855231740ff12a8d1e03f814e2a58de69c69df6002811e08a88ff087833d21ec87a23f4a970538cc612a8d222fb80fe7ce4937418a5a112ac7720538cc67fc8d1a2f5a4ee3ba80fe4059bfa12a848a11fc47e1bdc71e9c644ab2f58cc608cc7624d0a7862df414f08c9ff2053431f1ae9039053c2321dc8de612a8bee03f86f61dc901e88f8266664836a053831e5ee46f71dc901e88f8572089805a95e8392099870915cc6921ad427738ca35508cc2323baa38e34780fe8d789c62fb80263e38f7e3e181428828cc20cf86f6237827615c48df8d7a45a01d806e1c6c16206942770cfa35e0e4871a09d824608e85b109de35e21981a609d8161219c19a138471b209a0f6084843202a85d9066ca4a2aa89c206689351bdc0fe605a38e3baa35e2fb81423308d1e7839d7627881a6886a08205845738e38eea8d78bee0508cc2882821e089809601680ee0e485da219857219f45db0468e2a165cb2a0b844ab03fa35d0a1c5fe34d828605f42333478b6a3baa38e03fa35e2fb814288287721d88f8e28f82323999866432423308c82ee66042332da846a60499aa78384aa0c0995503fc16608c805205a80fe1768b6a7c98a5e16545db059823208380fe3478eea8e3805205a810e78d86f617680ee97890351bde3822fb81421dc8f8e21945db08c805205a8eee03f9e4619f88de2d88a56165cea61dc40ff08c81662f19e367fc87724038dce407876203fa3fe97884161c284f605281361d240ff05982320149e361dc87624078dde7fc85964f0816a0839e4641483321c5822a7c9a7aa2df86f62948a7203fa70a912a52620c42331dc8ed608c8166019816a379909d08cc1663b5a5e2019816a85b8bee9398d1e88291121dc900217f876208886be24e8fd241689c23d084f610682323a9988a17683420c993fa2c983261c68a9650045db41785da55c505f41798a20b09809417c692454505b0438b6245290572958ec93f4c10e2da9f262978ec93d0ced6019a16e3478bee3baa20a1dc90022ed816a0438116939a706052839a35d890275d981ea78439b0e694453b5de2a3d08d1e3f4983617e87723e38f7e3e18ea642f997a392806a20581a63b586393f4cf424448d1d3d0e6527fc93c21658fd23d0a9ca40dc3321dc4fd3331a0aa05080622f98b713d0dff20599e4660d85fa1dc8332379909e1d882227ab83022dca68e36c43ff20283fd3cfc54a4da445f3cf845e68c82b66384f3f3cfa2a60ad9a793cfda3e0ad98e93b5dc223b5845f117a0fd3b5da320ad98f627a98ed35dcd7669d82c26354d770ad82ba6444a672968a663b2486761d987a783448f3b5a90230d426f2d69e4e62140f70cc837a4088e862d1826a09b89d6123886610c8a4a29887f25a29ee200b80f6054919a3df90b222c8e2a0874867123843209a83327858b9e0cf9b363ea8866054a4ea03e486712384320cc9e16166826a0cf8faa1d8902217f83762e78b8e4668d1a219874a35d81b2a2648672e78b8e3468c0687ba59e5a28d9a22c886535dd19a338833e1d886be6cd83320dd874a06c821e13d89a234a8d766108f3a55c97225f48ac65e94f3b3ef925647ca8f6542831a57d4d7770997aa2c98a95237c93a1218faa219815219f448f0ed83be9c143336ba848e3e18332403901e35d88de4f0886e3a5ca3a0cf4e6b10392bd35ddaea0cc901e403848e2f98f8617ea35e60d8e963a38d7638288d23919eaa99748df6ba8332407848e3e185fa8d798362378db239890966ba983617e848e3e18332237901e4038be63888ce23489e0e2c58e6a3ce9bda968a73a6cd4f3b6aea59e8474e6b6ba848e3e1833240798368d785fa2378db22f98d227919e0e280814a9a34db32f9a44a89c9e7616548df0cf88de8d7810e79182e1237c332407900e6ba848e3e18e450ccdaea1238be63e185fa8d79836347a85e3b283322378f067588f3ea7f48df8d79aea1238f8634788c28e0846693586e60d243338d79aea1238f8634788c28e0a17632fa85e3a7846617e98367aa88dea7f9ebe7588331237daea123a35e3e18d1e230a3821198f060cce4d60cc86e736c8e69) (ReplayFast.packedGroup 6 0x6058ea612f82469d585310eac76201781627798dce0ea89de386851e77e841e0f286f60cf43cb03f88c6605833e12f83ca28f451f0ea8e1a011851e277805e03f81be16681621d88dce40388b222888c67da8efe022959604683ef28f801e0f2c3020ebc572399411b0b8811a23f43ab01780fe06f8046166816277987623778dce22c88a24258d620eb9f6a70d841608983a90ebc05e7799dfa10783ab0cf871e9eaa98a3364353a8d9e8677e430b2c69995058c05e03f80460c7859a06f8bee0698162331a2e20c28142373835233193429c683ca13c435314c802277d431f2d092f10c2c66a379901e40380fe3389df60478e162c58b4206987621af86f608789360eb831e38ca73a4df8351011c05e03f81be80ca76a920a33a0f9800a0c2866a3179df68d5856a011a2810c2c0fe01781be8ceaa72003a76a80c852a1c6a33a016a482337a29a35241bf7858e0e1678f86a4ca0321e0405f017830a8d7a4f23318f8603f8be685d8c6a4078de661181be2d08e1677d430b0178e0e0c28f861d8a60a78a83321c9a7aa2108c010c2c7626ba811207d98820178e0e78b9e5a263a522335a5da168a64e18d85327918cd22168b922c485a62278b423a38f064078a0906fe85a33180fe2d089d623388a222ca5c62c48f7e38681be2de405f2d380fe0fb8b422758f160178332331830a7d48a463ad8e1a565430ba1688ce22888b29718b120cfa0d272b405f03f8b42017a85a1bd830e0c2a0963ca8a521ed9f51017cb6a03f9f622d089d621ba35e22a88ce230997a7d4a38279b8062a72822a66287622e88baa386872628f808a75386260c0884a017822236883aa0368e668cfa4d20fc86e6a6580ca17f43ef2d38f163d087623929e2a0cc9fea1c583ee241851e3ece86e16f4f433c58b4e8d7876277d86f638b490719889053c5cb4e405901e19a87620fb83323318eb50fbc7160fb4eb71d893420fb4e1f2bb9595385c11285f4d8b7249b1a11e9c5135ed0c27074b4f6baa4f234e9e2e2eaa59e0fb490f2678df1116c45a367a371217cfbaa9397325cb44bf42c84bd1fdd93694a98e5177ce1e21845b72179d7514bc12ea56801d0f1c9721fd412316d96824aa9729039cdaa66a40d303980d20dd8ef6048852d039c1aa17740d324380d22d3861e19aa85e7d68eb6062842a03680e606b83c52d3d00635790d1177c52e1cda15e7d2a1be35e90a66bb8b963459aea15ddc1a93c452f0dd8ef6243852e1cd9f4a362812e19c90a67a085750f1d18a1cc82a60f1452f790890e0dd8ef604b867236b890e0dd8eba2da8fda3f79eca62d8b4e86e89c5048c52e3ae8b6a06781928db9d66177837604b802e36b890e27882da3f68fde7b28121177c5de109452f1cca1f686f82a636b908e8f48cca0c481ae385852e0dd80d23ad4ed734380fd032dff2032480f3118a9e2034e9b04d94ed387c3566a34ac30068ac275a47bf04d87bd337cdde8b84cbb005801a79246033f98e821808e1e30781412a1c23a2c44a5b579897227648e38f49ded150c54270348930108a8519fc8e2119889115dc9c219f9c41151cc5e5b7454315185761509c15151da861519a71182cb421824a436139199282c1b617f48e73ca8cd9238c042590484332f8f5902dc0b602ca0b29d84837105a575080c20271047af3e98f9e3ec902d1e7d31e3ef47932d98be61b78b591dec55616a8c5d1ddcf7a3d642f705382f6317476729d95511c0cab23c5a6ee21c465b2b98cdd189c0627aa8b42989449f044a1c62dc429b019829911dc5ae317446b5c798ad119c1365904367160809108de4ce8b2418f645876670740e3604986611d9831034ccd232e9ae9024c0924c483264cf409304d933d01dc18e01d809280c862616780d261f407712784662958a42210809201d89d68868bfa2be89de2788a5a2b89de60d980e2105846a08d92a61e79d8623881423438701119ca56290849e210818e02489d68868bfa2be89de2968ae23a38f267798366105846a4a9879e23881421198c35127c092275a21a22d88b2040418f127818e02489d68869de60d98c3e4a98101063c49e06389d6024a21a2958a5a29088b22109de611a84161dea71a1dd8c35127c49e189c092779846a31b8779127c9e2063809201d8a5a297879230fa5da7799bc682b898e83a446b275985230f87ce11a43672958a4226da7b9063c9e22778532024a03216c80760d940d30249de63388076275a21a2fe89de2788a5a2908c3e034981222d811261d802e68487ae324841a162aa4a75e9885040d812034d866120987d024c09201b8365024c1022398a562968a5e290818e2fd859e034883e619849e282a5d26148c3e617985a1068c9603f80921968602534862652d449f6198a4229580d220d883e239981211a84826148de261f40d3040818e1678e9a61698662fd88e62958a5a2978a4295ea5ba10588326128602a92888e6218c361de985211a865a12780d213d96653a6d86661f8c3e)) (q (ReplayFast.packedGroup 6 0x11b9bcd011c0fe012876203d9df693386f6331813a011833e06f877a85d826d03fc76203d86f677d804a04e90163e1833e06f8e2d03dc76204e80fe8d780f60689016400901a6cd85fe28f823e00794161ad41a303d813a8d7876203f886e0688266403901e0138a39099c1a203f82324028e3508ce6ca6cd41a3068833d03dc13a8d780f603f87621c9801e068ca3e05fc57290486b503dc17e04e876201280f60cf8ede06980fe21b80ca24da9fe09d40f78d78bee03d804603f8f8e4008f7e3408f86237a3568ce8ee216c81a293386021d2417f3b7813a1d880f63a998168d7804a03f886e01187221c78e960cf8f8e3df8f86237a3568ce8ee216c81a2933a5ba62786fe08940f766384aa707404b0a480fe2d0813a0128cc677780f605f8d16a178b7a7d69232157847e08c848905fc13a03da5c603f804a2d089d63df959503dc0fe01282922d089d604e81be8b8833e3df8b6a565404b0a4813a03fa35e2fb804a8ce860aa9c8aae3e1a74a345404b03f813a8d78bee60582922d089d621b80460a5834a0cf804a089821e01680961d880f62d68e2aa8d8e961c883ad03dcf7e3e185b217685b6212404b03f813a8d782960cf82920d28bee2d089d60118ce224e88b226d89a262f8a4e2ab9b3601290023df8d023e18026680a82e237876209a81421af80f63018c3a96e8cfa0ee817e0a19c25012db360d2a35e2fb981603f886e2d6804a3a58d722c38ff6068872231183aa09995f50a5c13a8d780fe0a5900200787621ad8a3e10f99820bb9bb10a5c13a8d78bee605829203f8b422758b5aa71813a8d7804a03f83ee1d8429304e80fe21b900e407901a3778de60a4a35e3a5801e1ad85720a5a9ca0b3822a1d8a41287742cf01683764ae9e8d0a5e35e8ce8bca0168c0e0d9429303f886e11f8e95068ca96668413b78a82920b381a204e901619a884203f830a019817601282950c2c0464058b6a03f88ce17e9e760b6830aa1b85aa1b0430b49d966239e9e6904ec13a068e9c60b3413b0b38b6a0a480fe22a88d201190223df8f860c2813a275997a75d9eaa018a95e00785ad04ecf863df82ce01181a604e81a209e413b2da80fe23488ce011878675383ca00781390f2dde204ec5ba15281390c2c1360b341a316b80fe019817606881590b3de2a03f88aa23488ce04c80460cc833e8ff81521d886be0c290164008f7e3e185b2093989e02298be06983ca0c982ce0c68b3253295721a499be41d43cb0699b3619895c658582d22cc86925aca1890a1ceaa1e78286568417f610961657d817e58089523ce43bb3669b360d28326a78817e0c69c6a5429572818880264a430b03f833e0a4830a4028ede38d430b0a489361d886be0d290221c883090eac3aa24d43af24d86be0c2c30a0eac2661afa9e2424912d0c2c93609995c6424a9e10a4c0fe21b900e407901a3a587623739e2a03f829201981760a5e26e0c742930119e2a407901a2da87160a482fa03f8cfe40388d217e877a16ba74e7aa82660a542931e9a3fe317877a1f68062a578db109bc5ba3cf40cb40380c906fc04603f9dde2a4a2e23e38f7e3e181be22c826e0eaa33909bc5b277da4ce049808a62f41bf23d821d06cc14a1c241633778dce9f09095011c162091805e0118066043802e03f84b20b881773bd801d058c04601780fe06f8bae234997a23388aa8ffa5e22fb8162145817606987863b28b12783900e4068e1105dc0fe234997a2338b6a2d98a6a05d80160ee814a12c8faa10c8d76377839905dca6a2d88b6a426935261a81a6052830a1a48175058c04601780fe06f8bae234997a2338bee069878606c8eca403816106ccb66058c05e03f81be0119e2a2eb88d265e88aa019a5e22fb81b20588ede405901e0128a6617f9e3232f808a3c88662106826e13d829289b426f05f988a09b41b303f804623088aa0178bee2d881b289a892a373905506cc0662f1a26e007a3529c1416301780fe06f80462eb88d265e81a6233806697883ae0428bc689b801e1d8a53e10c8dde4088f7e1d2816206c43af0119e2a011805e03f81be2eb88d265e81a60eb83ca406841d058c162300441f03f8046233805e2eb81be2fba8de0588ec90f2c05e03f801e39143af0eb9022373831d0ebc0460178bee406833e2daa8de3b2431f0cf87620eb8a3d0c2da1668289ea6784163609989227a9871011c0461d8411b0c29c39011c0463df805e3e380fe06f83aa8ce83ca6058ea605885161c5831e22c811a42c43cb01780fe06f80463e38bae0eaa33a3408f7e1bd898e4d0a8de5658efe06988fe22c980e60a43ab0029df623741630118f8e01780fe06f88de8ce81620c7c31e1bb81a5058c05e03f80463e3901a4008ea66058d023df88a222c90b209185322e8811a1c78a3e0078d9215981620d4c2866f2416310f86b5011c05e03f81be011859a05888c677983aa407835278c866a8b88cbe6058ea637b84bd0eac05e05880fe23183aa78c866a8b88cbe) (ReplayFast.packedGroup 6 0x1d8817602495ee01180f693c80121d89e2e2e78b922e18d7a052847a6be8e6a3568c9e263a5b1024cb860ca8d7a052847a6be82c2024898e07c417701180f6405901e2e1893605d814a57b417733a85fd052dc2a1009b1103dc0121d8814a03d898e08440f705280f61d8801278b80662e48b9e0e2843205d8722135871e0888dea05f89b63268ede40581be24d417f939801105de5da004414b00492a605286d60118092006e1920b0801a645414b004898e1d8413b1c7833d006c2c200680ff12098c503dc762004898e03d821200487620cf84ca1c5844a264844d03dc0121d884ca97640db6ef846e71040a711b9a5d00edaea466a5d29758bf603e401b64982c270a40130119aea004919a6138762785859e019801a1c58a3e84e80da00e8086aa2846e6979baa6d49bae0ae85ca2184087042a26e067802d00ec0466ba919a0049e16006876228f87161c98bf697484162b288122188eb204d84d1006c0464669aea0048bf697483e66139e16167801a106a5ba2b2833e07880f60299ce66ac9cbe6e6994a08b803a0218c5503de5ba2fda5d210683e66138536785859e1d380f67049c1e6d99a7a195991503dc46e6d49bae697990a1959ba9012d01a0328cf224d401b011919a6ba80122fda5d26138e220cf80da01280f60d2900e407901a391801903dc08a0f7846e36d9bbd022c7e6710404b036833e01280466ba8012466984e1d88bf69749e1630f820e10c8aca02280f603f89ba268834a33a893640590023de8e5e2ad986a22785ee3b680b209040ff011919a30f9aea004804a0cf80da0228bf6974984e388806603f801a4078dc903fd01a3de8f8a2708b6286e408b083806626d89be8868dca05a81160438f7a3e2808a86e8a6220f40db01180da00440f70f786ba24d90164069b360d28c461989509036dc4a6ba9e16029c2ea6a0404b0119aea004919a6138bf69748e2239e8e86006886e0cf893628e900e03d401b24d87621af81666cd801a40380ca1c28b1e33ca73a709401b24d804603f4013011919a6ba8066004801a05a804a80c915e0c59df203e80da6cd404b02987621af80464669aea019801a05a8116043a16e791804a004837a04e8c3a106a5ba427893a37a8ad205d814a1c9871628f830617f9022aa28a7232586ba27096ee34a8dc24799f166cc97c65d38f6a5c941778068b463d28e3e219414b04e80464669aea019801a05a804a96e909e37a80a60de87620459e46414801230f8936052a75640882ae2d98fd63f6881e066a791052d19a2b48dea6baa5ba106837a019a16e4028aae23c8c9662f89c201f8aea89586ba050aa8a1968d7ea78814a1d2413b011801a03e80da6cd9016407893603fcdca04e40db01180fa02987624669aea019801a05a810e85b90521c7871628f83062948a763c880fe10c918a0368e6503fc06685b8416aa280db04d8471029c762011919a6ba8066006816a045810e85b804a974802697580fe2e38b9203e871e1c987160c183d62948a7229d8f2208ca9966fb8511006c04a00480464669aea0198176006a0320c5966203e9b35006c0122d080466ba804a466806605d81521d8801a03fa5ba03680fa42b9b35006c04a0119aea466806605d801a6cd900a405901e38d401b0119aea012919a01981761d880fe0de86be05f82220049f622d0815221b8c3e3b780ca03e834a3268c1a248a13e08f88a60299f6a16c8aca2918a7e006802e17681de145808a1c88f2e099953e5429572532869234b8a2d099d89a14e9c262c99245006c0466ba919a01981760548c3e0069ffa09982e269842673f3874a0528399029c37a3268c16106859a21289fa2589ffa029a32a9e4423f0119aea21b804a0328012466806605d834a1d880fe2d0815228682822128fa67fe83ad05fc0122d080466ba804a466806605d815222d820a62f96622869b36212876236580fe10680f9012c012011919a0599f62011919a121833e0119aea46687b2778811604381662d0806689b8c3e2da9a9e1c7872628f830629498be24f88b637486b610f804a3668351012c31e7678bc1004c0461d8801228f817e069919a6ba806605d89028869c22634804a11b8bbd06fcf5e38d401301180126cd901640781a324d80f70d28cea04e4013011804a0cf80f61d881a66ba919a03e8e3296e8936400901a0d28012240a21a2b298d233b93e60c99525004daea46680fa2f8841a3b780660548b4a0688fa62c18bb631b8ab677e80122358e8208284f61d2404b714804a72441a36ba8ede03e8dd62f88c124088bb680b40f70119aea06980f61d8919a9748b8e97580fe1c787160f581a26db806624081767a341a32f18cdaa1b40ff4669aea9748b8e975802657b893603f813b1ae9c4903fc0fe11b9c1e71192ba0fe9b6695d871211840ff6ec8f626f340f70119aea4669de600980661d880fe2ff816a05d80f503fd19a6ba80660e085b29748b967798026008a7aa03dc9366349c223d8804b)))) (q (q (q (ReplayFast.packedGroup 6 0x93c9aea044808e07d9cae797804a43e8d6e0449cae9f88b6613f8ff62938a7612ca799012cd6e6baa4f20449cae9f898f2012808e2d995b2135a04e3fd8a4e0d3a74613c408f2d9a4f22878d6e06f9aea044808e13384d6813804a72b8e063fd8a4e0778c7a0d38e8d077cbc610b408f2879aea35b8fae71281de1329c4e68183e63699b6602383a1077ca1e35b81de2228fed077d00e2878d6e0778ff62c3830e15341df403876506fd00638941b32f68c69069c0121d7403b00b811200e41a396e9e366ba419f01688361058b8e0e2417f10f9bb29c69c4902dc0121dc40b378580b28d78cc602da1767ce8de62f98d226d3a4ce2818a023854163771821d02dde1602ca35e038a5c63e08f9256540b37858be601880b20588f823e4817e3ba8d1a02d8cc660da1b9066c112043983617e9e7505fc1623408f867859e2e879416302c80627858be678a8d1e85d9e4ea7d983617ea38223388d232f86e2753823a00ba1e617e9836004813a3be8f0a3c19fea026a4d639a84361b9913902dc9de17e8cc605040b302c9e161ac40b302d8f867859e2a60d85fa067819a05f8be634888ce3778de689e984627f81622f98f860678d2200480b1058c26a17e9836018909a0588c3230b8832881a7620a98332153416310a83f27a340b73e19e2a785983617e819e066817e02d90069d340b72e88f862f9819e34888d20189e76753823a004802e02c8efa3c281620f080b502cc7f22e88f862f9984640989fe13a8a7a02c8161067cf8632f8cfe19d90bd066c0123e19e2a7858be634888aa17e88d260d81423828b127aa9d4e0669026067823a3738dde379806219c989e02188ba399a3ee0f583f2302419f164989d066c06205088723828e522a1827d05fcb9e05f93c22348ba22e78dce7859e2a17e98369c2a27a09a819a018a1c6964866d066c10a75384fa3f38f5905fcba22f98d2223488aa3799e1678a85fa60d8062261900605f87767538b1208e802d05fc3ce05841776189d75053cd0e019816a0438ed661881669788d0601d8c928d980ee26f91da858904a1f88bb504ed03287941074078e01033e3d214c404b012a4f102bc55211d404b1279ae9006ca2214c400332380029758b72053801a3c098826ba81f6a1b811272b8c8e9758b72018814e00b804a3178cba154404b04480627ab96622d09a620b8802a310816d006c002323a5d60069ec63908ec26bb82f5006c002323a5d62dc814ea1b400393c8c72323838a01b801a7e782d62f8838a0029de6864919a0dfa5f600a9cae115a09e3b0a7e22e780022ac8c8a3c781a630e902a3a895220a3861633b9ad1000cb362f8801a0e2800a7e7919a00a84562e78ca297da2fa6188ec28279dde779837e04082d696e8dea3c4800201288221818a720a9892608980ad006cbe2325919a04e9dfa0df801a2778baa115800a0e485b2386839e96e919a115811e0128126008800a1138c963238cfa4ce89ce27281eaaac8671012c1e60869339006cc9604e9dfa0df801a15085b201096c60128b35006d19a3208cd62f8858a325813a77e837e106a5ba2cd8f02033900a98584de041817614c80221128736006833505dc7321cb95a6510832e5a540cf96e8c8e325813a4668c822cd8cd605d8fa60128be277581020dd8f024668c823359dde970816e2c48446091a5e614c82aa03382e105dddfa0dfa19205d8b4a54885fe1858cee6374177012902904ecbe22ab82160b5922503dc40a1fd40f38db831213688bd032dc4278f9c4d024c5b21508c5d017ea122bea685011d5b6010813627b978a1bc98b9009ddde252401300480920098d4e011a4f2024804a95e8b92009801203c8455009c7620128046004805e93c809201680ca57ba57a2e4802696e845623a811e3bb821e81489be3728ba5032c22a97d405f01280920048046083876278b8b92334a57a78d805e1c78d39017c86e017900e407901a3a5405f2e7834a06da77a3c1891603d404b02480120118762017a5ba032871e136813a05d804a0838df20d2404b05f85fe012a5fd05fc04605f417706d820e2ec817e039cdaa7138482039413b1d8813a032c05e0329e160048046976817605fdc4a0bb99a505dc17612082e669e417766482ea65841077b38b821209f05032c012024805e016a5ba97699ee05d80121138b92a5a844a01180ca0688fa6476a01a04140cb004844e2ea844a008a96a79080468648762687a7aa17f8a5229d85b22ec8f2293380ca806823105dc0121138baa1128126008a96a01799ee1d8a5da04a900e407901a05d8b6a687a7aa29782362c48b4205f857204d836a664417f04d870905dc74a06c833d041e4ce0e740cb3b884a636a9c99017c01234e80121d8804693c9e2e2e7809201481121c784ca10a805e3c1815a05a80ee21b9b360329d61017c7621c7805e16b85524da40f701785ae2c8409300480f6024810600480f634e41070418761024c09200480f6a748d39024c04603d8012) (ReplayFast.packedGroup 6 0xd38ce262a8996273a6be24c8ae62be8a4a29c87ee1fa8fa690d9d627019ba61269a2d0d3c0b601082621ce83323fe897a08a812e242817227b8eae2a78c460d3401302d81ba01082621ce80c20c283323fe897a08a812e2798f96085890a05c89ee3ab8a9e31182da0b78012338834f82481cf18c8e99004c0b62c28aee08a8a9e311a0ce3888ee648691f23708d2a24ba6be43c8012073802d06ec0b609883323fe80421ce897a08a8c46030817204b830a2798f96085890a0d3921a47c8dc633881ba8a48bfd0d3c0b61ce822a27b8c460d4412f01080c20c283323fe8172098812e08580b608a873a25e89ee34d834d0d4e0a23a6412f02d8042098873a0ca80c204b81720d489ed04bc0b6557812e79080110d4c0b60c282aa0f18f69030c0b60cc8ffa010897a05c89ee3ab822a098873a4388216030831e4358e99030c0b6010822a4388216098873a0cc8ffa25e817227b80c234a834f2b18e990cdc37a6bb40c302d80420cd89e61cd83323fe897a05c89ee3ab822a2a782621ce8c463d18ff63b18ece030a0ca44891ee4868ee6388864a90a82a9030c0b609890e20cd8042279822a08583323fe897a1ce80c23a6433702d822a01090e208587d6098827e1cd83323fe897a05c89ee3ab873a3d18e9a8f486329fa828a2b1880e48695de34a878a44892a23fd9ea65aa8b462938a763b383b202f8a0e1b490ba01b843505cc0b609883323fe8ff2010897a08a873a311833609f82161f58d2a1cc82a60c48172411433702d80421cc82a60788bd2279433302d82623d1832a08a9eba0cc8fc22d19fca0cd81d2149804202d89ee1ce897a1418c4673443330cc804202d82623b783363d1832a2d9822a1ce8c4674b834e0e190aa0c287ca10f9c090d3c0b69df9d420d2c1361e543373d1a2ee7b9433302d832a010897a857830a3faa6f1098c13602d832a7c48ffe098a77e01087961a49d1d085c0b6085432f02d8e990cac0b604d98b90c9ceba1cd9a222729d090c8d0e6002845908ac04202d832208a8e910c8c0b61df425f02d825d00dc0b67aea1ea40c88ba00d431f01080b619f431706a82210c2c0b604d96810b9c052016a4f10b5c0b61a1422b02d82290b3c0b68d7a4f233180e29718aea0b3816e115800a7ce8f7e44290250b3e4f223ea35e93c90124018cae02bc0ae1de42bb8e0a4d6202864508de4f278b9ae9071c1c609141e302d9201071c1c68ce800a77d8d25071cd262cda4e64a9896678741b307890063ae8c5e9a09a6a3578d5288b8f1e32381b2143827a0718555078c1e24018755078c0b62ab9006317827a47486ae6af40d73dc8d5e3548871020cce293c403f64581e27119c4a37c9c4e26f820a7809a0670f808200f880608d80d620b429793c829646642af01080b60ab8c7e0ae87b90abe4f221b82ad0aee4f201382aa0abc87e02ca43a00c42ab02d813631f4297089a5ba243429316f96624b5428f02da8aa25c897e393428702d8cb212e9c4909fc0b61aa427702d8e0109cc0b6965426f02d84b909addae0d6426702d9ded02cc8821209c3d02bc0b202b424723e8243715856e725423f3c68f263af887108dd2ba07e83de1038231029c0a669e4233649846e64240a70299a8103fc0fe649403300c9c7507edbae11b9c2907ccb4a2ed81f23978f9d07ccbb60c8a035066c0b6004c0120668e6e1eaa35e0049aea06688ce9468e6e3ec419b6ba8d1207c8012380a1e63e18f7e066a35e23088ce055815207e823220e80de00b423300481f26ba8d128798f863dfa35e07e8e02230a382426938a1aa41fb98289e207e8ec908bc9e20b68ec908ac1365d6421701081365db419b6baa1e63df8f8638081f2004a60a8d785fa0669e7607e909a0858caa9f38faa24442173e18f7e07e9f62a1b881507ee60a08e8c0216e41eb2ac8c6679c41e72159771004c01207c85fd004e1e68d79aea004815636981ea3448f863df983617e81e63b241f33439ae9004c01238041eb0728013004a1e5079c1e609c8559079cc0208e8549077e3d22a88cf5075c0421b341d30108d3106fdc7e05edc6e200992d025dc7e71b87fe722408f2ed8412409404b010813627b90f61ba98b900dcda635b8d6a06f900e3758dda012a2d67118036681937e010817900ddc4a2ee999271090660259b6664592e600d83fd012c1be3f68dda375900e0238d6a35b804a3699c4a46680667119c422ee81d22e6809618b9b660d79915074dbb270e9c420f99a0612891fe3dd84166d9836225589829fc41bf35b8b368b58d45023cd6e012808e4038b369778d45023cd6a35b808e06f84e60259c566d999163758b6d06fcd6e0129c563768fda6819c4270e81be6d984ae07e91fd06fcd6e3579c3a68184629528f7600591fe1288d9e6ec417b2798179023dc5635a8d5e35b804a3768fda02384e606fa5de18b936d06fc09607592e61a3409702593ae0749199023d3724df8f769778462aa2961e588895e710404b93c8a16)) (q (ReplayFast.packedGroup 6 0x27b43b702d86210e1c0b60e143b302d85d10ebc0b662e43ab02d89d90e8c0b6579439f02d85610afc0b60af439b02d86a50e3c0b60e3439302d89090e0c0b631f437b02d90f50dac0b66a3425b02d82590d9c0b61e5425302d82510c9c0b677f432302d98610c5c0b659042f702d97690b3c0b65d942cb02d93950a5c0b65db423f02d977508ec0b640c421b02d94ed065c0b652d415b02d9025050c0b640a411f02d902d046c0b61d140bb02d93dd02bc0b65e2408f278816d01fc66610b831d01cceaa38c8b2e3cc8f66876402f08ea86d000c08e2bb8b022bd8b0e00088ce00b95968d7402f0008cfe2fa88b280c9de600b8c8e470823e42183823738e7a21c9dfa1f89e721058c3500bc0b60008d0e233802a0238b0e2bd8b022bb95962d44003023800245189ba09d40030238af62c08aee22d802e6ba827601c807e37c8df6099816e08d8b9e0c5882a15e98b2000407f6ba810e827407302d808e09d806a77b80720c08dad00bc08e01a807e043815900adf120238b0e2bd8b022bb802e77980ae93c9aea22d810e75b8d5263c8df29a6879a9d1816e2c38baaa01802a0bd40af00b9de602388ce33f9d6e8d7402f02d802e33f8d5245a801277b407f02d804e77b402f00b8d0a0de402f0239d6e00b89c62338d4500bc08e75b9f1240180ae01a88b6233810e6baa03200b8dd629b8d6e3f682ca01f80b6012832101fce82146402f02d808e75b80ae2339aea80c810e22d806a13a8b0e37c916a3fd84221068c6277e8142398a82ea118bf201f802e2928a5202e83021cf9e9902be35e099804e09d408f02d8326065829622c8bea33f8d0e0478dce37780ae0d982ce02390263f3821a2f780b60468392105848e0da439302d811a10c83be0dac04a1b242cf80c91c20e08e7a21c9dfa04180ee79c421b3f38fc69c684c673b40af065829604783260b3a35e377a71a77da2a20088bce02b411f0a5811e086836702d836a61890b1086c11e0c982cd047c29623e80b60a588c63438bea22c81960c982760d9a95232384223a28b52086811e72b436702d8af20e6836677e83922678b510e4d1c288e8c5a1a0436702d80ee086a36e4208b510a5c0b60d9829626c832606589ba22b836a61888962c483922cd439b3f7904d0e4cbfa37a919a04180b6023a96a72b83b64d784310a5c3260a582750d9c32693c41970c99de606588b293c4197779832606582cf971a4f203890b1065c1960c99de602d82ce15341970659de60c9a35e2bc8afe2ba86c608741970c981967799b4e0c9c8ca233836609d86a20c99de6190432723383262e4837b2fe82350c9c27623288ce1a8836619080b6233827623286a20d988b680c804e0c991c20de8dfe37c808e3f28d6672b874607582c90c9c0b62bc8afe01a83920de8dfe37c808e7678c263598c228458e823f284520c9437b72b83790e4cc8e37c9d9e1868e7a21ca24a309a2cd0e0cc8e186437b02d8c620238d450ddc0fa06e4367233836607d836b275807677e436702d88a623298622c4434b02d83490d8cc3a323881a0c7435f928979d0d6c0b694d435302d81365e2434f02d86da5d9433702d876d072c0b6072433321c9da90aec2ba20e82290c9c0b656d87420b2432302d8dfe37c90263f68d6e1b282c90c3caaa03aa1ad01ec05601e4263898822906ec0b62244037274828a84d8b75004c0b6004867200d80ce06e900671541bb06e8172707417f02d85de27b417302d804205c403703380120a987323c381ba0738036355817e098403700d801203381ce163889a87a8dd6711403702d822a00480ce3c381ba073873230e8c520c7826216384c2226a1ea00d88ba3768cca187908a14b9e01098c0b60a987321428ed28699e0a87d85160c88f0e0988b8a0de906e03e841222e42630a98732146850a3b4a1a6782a1f614583228d78942339909605941cf02d867106ec0b6010897905fc51a19e412f35aaa59033c04202d80120ca812e0c2873605f89ee07380ce0748e9a8f485222b640cf02d873a08a8262313846630e832a004812e0c290e209f81ba05f81ce27b87360cc89ca0c9830e73785ce6e480ce3ae8f523958ff63c89d6655643331cd80d20cc8f52985430f43889ca0c39cdd0ccceba1cd81aa0348e3a7a990a60cd84c50c3d0e227283261719cb9098c32a08a873a00482d604b830a438827e06e81ce2cf8eba08587d61cd82621638ff634a8cea36e426300482d608a832a1ce812e0c290e209f81ba05f81ce2cf82161f5873633a9c4a36e866a34aa6162ba8afe2c38f561e49e326bb41cf1a582d506ec0120b5832a1a5825d05fc2a604b8e720c2412f00482d61ce8cea124812e05f832905cc1ce27b412f00480c30b586960ca401302d8042030830a08a83323fe897a098873a2d9812e2798f9608581ba004812a05c8aee2c0816d05ccf460c38fda265a6bd004c0b606e8042098873a030830a0cc8ffa25e822a04b89e63e5821624281723118f462d98012) (ReplayFast.packedGroup 6 0x95ea4ee88e82fe06e41d33e380a604c8b462d2a21a7ce41cf0298f8e04c9f3a0298f8e00c81322d29c6e0738de227141cf0298f8e00c81322d289c664b9c8a93b880608a89be07f403307480a604c8031029cb4a01081ce09980a60368042073826602981d33e39c7d029cb4a0598b462bb820e0828306240832e0298f8e3e49e2a1f382a60ee832e240816671ba1e60d2a5e250281ba4a8863273e40a702a8b4a0288f8a074a4e608c82b602941d302a8b86362801a0ad81d215f9a31036c20293980d9073c1ce2d28b46010a4f2886999a07585fe0769c4a035826d076ccee0d341d72d18276073803226f80422d2834a09c8251073cb4a3e38f9267589c67ce8de293b817e36181b9036c0da71d41c70108335018dc1e0189c4506dca8e41a89f105fd01205f8e6e071417f4048f9a091817e271935a3c6417f8ff8852978411b075811a92d414b0d69b2d044e35e6ba88c23e1830a3a78c4a0f1826628481d103dc30a87940f310d831e03d8e6a5929921031cfaa336826501fcf3603c402717f82720f9401b6baa4f2044801a2e182e678da2162f1802600091de0928265009e4f20068b866baa21617f802615d81b5009e4f20068b866ba811281aa2160808bc678d82e603180260a48241009e4f26ba801a2e1a21678d91de93c9aea0068b8678d81f601f80262d2a731031e51220a88ca09fa8ae07990ae076401b02f80aa00681cd01fc23a090401b6baa4f204480c60069eae791a68d006c0be93c9aea01f801a08d8b9e2e49dde07d832200081f216991de9a5a38637a822a2018d59031c0be93c9aea01f801a777a5da08d81f60c8a7da0c7814a00085a6477a38626e822a03182bd052daea93c816697680be9f6831e01f801a08d8b9e2e480aa052847a6be8e6a0fd8d5a6b68ca6133a07901fc11272b8e6e80b9eae16f401b00680270478241006c2362ea8b9e2e4a4f26baa5da0449cae43a802680b9eae791801a16e402709082362e48baa2e7a4f26baa5da43a81ba0449cae07d83223e2802601f8c3a9de96460ed827602a826e088893a13b82e22c981728e2817d0edc4ce109407f08d8b922ea8b9e93c9aea97690ea044a09e01f9e3a1328ff629d8312099439b2958076996416397c81610dbc80a1ff994e11b990d0cfca722949de62ca42f76e79cc10a8de620a842d70509c5507fc1fe0af413b3478eea2ed817500bc02e04e4297099822f3a7822e0218222230a9f6414816a3df8a2a0b2421317e983606690be11780c9072ca1215681c9081c39a0e08946077c0420a5413b3e18595037c066427816902ac0aa032c27202ec0420cb80b902ad9160b09c1d028c2469398d45026cb4a72b8fa5022c2121b582bd00fc01604282c900ec2760c7803a00f404f0b2826500ec03a02a82e6019907e0fa9aea37a9976902403f02a804e022905200e816a85b81126ba8c3e975832209982ca2948a7229d809a0838dda00f409b4278832028408b779806a82a9ae9013c03a02a8276054815626e826600091de013831e6ba8f360c18bc68b183e9018c3fa6d9403b09d85fe00e80aa712831e4ae820e022403b09980aa01881ba32a809a01482060378cda00e409b97580620c780aa0268a52047825e0fa8c1e39f9ea2a1fa0ce0c1409b0c798660328a7602683e9032c31e61980626dd80aa6ba83ea65d809a0c485f23f5a475026cb6a16182a6a959779018cf023c48b6a02a80620818cda96e81a207d809a42640633c180aa975831e6ba83ea39299763078ac20189e6a1608639018c5be16b806279681dd02ae5e202a80ca0998b6a0c783ea96b8f123c18f0239281d216f85ae01892d607789d617a8585032c2f602ac27601480aa0b5a5e2083833e0c785fe6bf986661a836e04e80ca4108c2a95d9eb299e826504ec8ce9788bd63b28b0e09981d2387819a04e82933c182910cfe5e20b580520c2e0aa05a8e9e347983617e8f7e75340ab09d82d6978820608280aa08a87c64229f76307833d02ac206978830a02a833f0fa831d02ac206082883a02aa58e959aa56099430b081a5e201a82f60c783ea3078aa278183ed0bde5e241f831d0b5cdde9789afe711831e1019c1d0b2ccda19442bf0cf96060ef426324e896a09841ef0af82ce0b2898a0bd41b3a5c8265035c136099402b004832a17f802a01085fe04d81ee1cd830a0ee83ce06c80d60ed82d60e391be6df42d73ff869273c41b30c7854606c86121a285066df83d272840d732290063dc8eba2aca4de0358e761c08b9e437402b85c802a8d941ef010813617f836a07b81ba3ab83fe4138ffe0b58b3e36b821a05c8aa680983ae4a8973680a8e2259a85450ffc5fe26f8c761938dad07bc1b23dc8e761b740b766c92b607b9a19012c0b601243f302d8469075c0b6075404702d8045074c0b6074413b02d813905dc0b605d43ef02d88e10f9c0b6296412302d81210f5c0b621743cf02d87bd0f2c0b621a43c702d87ad0f0c0b63bc43bf02d89e50eec0b6))) (q (q (ReplayFast.packedGroup 6 0x778d360018042086823e0958a8e2d5801203b8c96a8c9dca07a8a721f488461e28b7600d9162436800e015a13a00f850217583aea6e802d015c0123258ab23ae827a9898f2603482f63fe838d00fcda66949a5a6938db60629a55003c01203b9f260a8400704d8042086823e095806607780122ac8da6002800e03a803e1f480063259dcaaaa878a0aa82062dda7b67e94007001801207a83e20038136010821a08f82560c583ce18a9a4aa1b806e057818a09a403f00181ea0f881360778ab2010aa320158a9a0f39a4e1e8803d019c0122ac8eba04d804206b89aa1f79f6e85aa7be0178ae60c583ce95b93fe01e821a015823e18a8256692404f1ae80a900ece3200bc0160714027010836a0ee993d005c01609d40232aa84e1005c022005803a009820e01380a9009c06a008801600e9aea019802e05a909e036807617f817e06e81a26ba806630f80260998b6a03e8f7a86e4077029a6c6081406b00b8016028802100ec016008802e78da4e602a801a0e1402f00e89ba26d801600b80b6006403b00e8022055822201a8086099406b008803a08880aa0c88156009806a02388e613587521a4825901ac03a02a8016013c23207e82c21d68692065403b005802e0068022054820e2f180c60a6402f0088152005802601a9cae0138fa200b8faa0e1803901ac02200580266ba8a4280c8fa60a0838608380a9013c02205580262788016054809a784988205b88e6099402f0e180a9005c02200b815277d802e00881520058bc606680c6978402f0088016083805205aa0aa00b8bee97880ee96ea3aa0c8810e04590527918bc6009804e3df8f867538176297a86e0b287862df404f025822900bc02660d85fa7538f7e87940170089e2a008802e1f180160138d0e05a80660918dde37982b9013c02200b87c608a804e23081be013802205583223448295013c5fe005802e02a802205a9eae3ba80668798f86072822a06ea7ce311a4d1005c022002815200580f60088152005909e043810a04580262fb832293a888e0e69e0d005d09e008810a054800a005802e1f1822a0098d063798ad68799c6e09c804e01a90a21e383c901ac02205480420d2404f4a08a52013402f008802e23387ce01a8bea05a8116043909e26f813900bc02278a808a008802e3d38f4a3dfa1e6321a5e100bc08a2f5802200980ba019a5e28ff814e01d809231b83220549e7639681f208b802d02ec026084802102cc2fa02e408b009802220ea3da08288c226f8eea022a5f202c809203c40b32c38f462ed83062fb8119022c02220e88c226f8eea8f69e2a0228f7e2ed8bee879408b00888c226f8eea8e38026022809301d80b1022c02226f820a009983617ea1e642f82660c4a67a1cd8111008c0de466810203380260998b6a0088fa62fda75e04982da85082b2022402309980de2cd919a03380262c38f46a5a9cae3de8b5e007a1420089f262f3821e0228a5220984e2933837e18580920a183560ec40df03380e20378d0e26d80b702d8265037c0ce2fb80de09980fe03ba57903fc0aa039c13609b40df03880de09980ce2fb80e63798d1a93b89c233081ae42da57a02240e79c689c5038c0de0338bee00982260878162016a57a03b98162718ea60998f7e06b819236b80120c0801e19740df09980ce2fb80262da81aaa95821e022819e96e805a95e910a333801e2978a7229d888e30d887a13d40cf038a5c693ca35e00995963df818102dc0ce00740b3019832286e407f297844100fc39e25689460b3403301081ed009cb4a00c80b600982762b9803e466893a243821e01f85fd00fc0b62d2803202c8b46886802603782e609d893a05a80e608a80ee0cf803e09940e72d280b60288f8a02ca4e600c80261fe80a617f817e0dd40df24e80aa20e822a039a4e60db83dd009c27602d8b462d280b2886803296e802608a80de039c0aa039880203f40e7666848271940df96e893a037402702c82762d18b4a88680322b980e68d985fe0819f6e00940e702ca5ba02a8be202d8b462d2a21a00ca5d60e28b3601b8f8a0df81d2548999a21d99a502dcb462d280b200c8ae63e38f9203982be059817a08a82be886893a271a4ee02d8dfaa9f8c923638d8223640b7271a36e02d417b260896e0e040e702c8f923e38b4a00c80e6271a4ee05f81ba05ea5ba0bf417b271893a25d40e702c8bee3e38b462d2a21a00c8ae6019a16e039814e08a893a05ea5ba02540e724e85fe882892e08140b300c893a2d28aea2b98ae22b780b293c82420069aea0598f8a2469e36088807e2dc81a502ccf8e23e40a708a828e25a838101fc2068db81ae09883c900cc0a604c81ce93c8b462d280a607381322cd80320758f8a0b9a5ba17f8132466a21a2ec81da02c80e60f2952201fa4ce0df41db0bb9c49075c0a60bb80a9074c4820bc9a8100cc0a604c81ce2cd8f8a2d2803205f81ba04c8b3637a83c20ab84a5073c0a604c8b4a3e38f9207481ce7ce8bee96e89c6) (ReplayFast.packedGroup 5 0x780264a88f5e0018f3203585f6317826600a81ba006a19d00acc8a5f940270108022009802a2a38a82086402b3228ab23cc8d3e0019daa388802a3ee870e1be832a6b240330aa83a900acb3e4939d967bf89f60ba8495009cd3e3d781ba0568a8a38c8eaa86780724948ce2464a20ea004023010801f0d48149001c01e0998006010835200a8275007c02e099804207882be0018fae17f83ba1c181363d785f63cca21e317801b4939efe003cb3e3d780c28da8f6e0aa8ce20078019001c026369826604d800606e8022004800e09d80320108e2200e9f6208f403304d8042086828a06e8aa605c801226d9d52483921e7659072961823e2aa9ebe1e69f6209382c602f83ae838973639681c5003c266010803600c826600880120018da6012803eaad8326003403f47a91320aa8b3a04d803d012c03247a913209982aa2ce80220048136183803f077820621393ed00cc266008801200c8d2a34d8216183827500cc042099803200dc2be0ce832d00cc0324839d96099802200481360108036388821a961803e08f81ae1f7a6c626aaab62758aaa0c3a7be3f88d4100dc04209980220018da600d832e00fc20600c920a44f82660aa81360779fa628d90c6009800606e8eae124863200f804a179403f0998022004849201083960f380ee3708c3a10c4037004813606ba6869efaab60c9803d00cc2660088012009800606e8eae04d8da600d803208181ae9a1a7be2c280b2754a0a218f8e2230e831e03b803e849832685e403f1da838e0974037099800606e8136010802600d803e0158f9a3889d520cb405736985e20e39c4900fcce236f403736980060058239008c2660018da6047800f0399c55001c026099804200183527b0924e7bf80420d4801605181c5001c276124802609980660048ab20108b6a00189d63f080360f3a7620038b421e6802205b9b55003c1c604d800e07740373f081c60998136124802601981de0048346003c2aa4bf83ad001c26604d8042086849200980660778d36004823e001893a26d82aa00380ee32580364ac87d27e991427658cb696140372138b321e2a21a2dd916e44d9d8a2218132020400f1248266010813607782aa0f38026086831618a800e0048ab20eb92fe88a81c5001c26604d8042086823e0958b32009828a124801200183160f3862a00d803e003e5ca003403f2acaa0620c80be1e281b500dc0420f38136794800f6e28ffa0e39b7d001c492009826604d8066)) (q (ReplayFast.packedGroup 4 0x381360778006124804204b83523cc83ae048aa1e04d81c600381de001812e17d8c5e007838e124812200680420d48f32446924e3ed83d62898a3234a802200a80260aaa13e2928856358a2d200a8ec2124802e00c810689040330708b6a124831e0f6829e018818e6e890ee37782e500be2928b4402b12481ae699812a399402721b822a01082be0fc836204f97e667083661f09d15008c13601089ae0af833a086401f0038136077800604b81ba07180420d48f32124801e4939fe20eb8122a70401f3cc812e008401b071813600381de001812e17d8c5e01083523cc82a6124869e006924e00781ba008c122861401f2698aba3b08ab232283326a8a0f9006c1c63cc8b3e04d9efe007838e006401f7bf804204d823e07181ba0e39591006cec2485400f09d80d6010800e17f8d3623b800612482660eb8016071838e4bf801a0b380121cca202a838dad006cd9a0509d39003c00e03582660eb800606c81c61a687320a984920e9a411003c0220038b26006822a943919e7c5913e25387d623b8d3e0dc891e7e981862b380320d789ba007400f099804202b801607185f63cc8c5e003922a40f83ad006c01a00b401f12884ae71e9bbe2af9b69006c042) (ReplayFast.packedGroup 3 0xb49eea4939fe27bf96ea9b9a8523db843a0d385fe3388002006919a477800e09240270a980061ca90ba027853d001c0060de402312d83ad007c0120078736859401f1cd80120c4401b26e82bd004c1aa0af400f05482bd001c266005804200181c6006873a00381ba00492de0d4401308ea9b1003c042006873a0038136077800600783ae00494160d440133b082a600487321f78ab283e899a26aa11601fa3be87a401f0018ec2006800e04d81de0a9838e00781ae01780120b5401f04d838e0018ec2006800e07782a60078ab2619a0f9007c04200483920509d29006c1c6))))) (ReplayFast.packedGroup 2 0x328342005838e0ce9c56001831a0e88002005823a0568d6e007400300581c6013831a0e88006000836a1ca96c28f482de0028025000c002002c05a014800a6d34003170801607186ba2cf831a0e8804200181e244280229cf80460048352))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z264:=zu 5 0 [1,13,21] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z316:=zu 6 0 [4,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z476:=zu 9 0 [13,1,25] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z622:=zu 12 0 [13,14,44] (by decide)
  have Z628:=zu 12 0 [13,28,44] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2073:=zl 39 0 [38,37,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2333:=zu 45 0 [44,47,13] (by decide)
  have Z2336:=zu 45 0 [44,41,13] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2339:=zu 45 0 [44,61,13] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2453:=zu 47 0 [43,39,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  intro h14 h16 h22 h24 h64 h76 h78 h81 h88 h92 h93 h94 h112
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29965 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(zu 63 1 [62,61,31] (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1003,(R (zp true [11,14,62] [] 0 0 (by decide)) u76 76),Z1003,Z1003⟩,⟨Z1850,(R (R (zp false [3,23] [40] 0 0 (by decide)) u24 24) u88 88),Z1850,Z1850⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(m.conC 11 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1254,(R (zp true [11,35,38] [] 0 0 (by decide)) u76 76),Z1254,Z1254⟩,⟨Z2018,(zp false [3,18,51] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2768,(R (R (zp false [27,53,63] [] 0 0 (by decide)) u64 64) u92 92),Z2768,Z2768⟩⟩,⟨⟨Z366,(zb 57 3 (by decide)),Z366,Z366⟩,⟨(R Z1410 u92 92),(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2200,(R (R (R (zp false [6,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),Z2200,Z2200⟩,bk49.2.2.2.1.1⟩,⟨⟨Z764,(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),Z764,Z764⟩,⟨Z1589,(zp true [26,31,59] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [17,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zu 59 1 [58,63,51] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(m.conC 5 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1056,(R (zp true [11,22,41] [] 0 0 (by decide)) u76 76),Z1056,Z1056⟩,⟨Z1888,(zp false [17,57] [46] 0 1 (by decide)),Z1888,Z1888⟩,⟨Z2639,(R (R (R (zp false [23,29,39] [] 0 0 (by decide)) u24 24) u88 88) u94 94),Z2639,Z2639⟩⟩,⟨⟨(R u22 Z263 22),(zb 38 1 (by decide)),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1310,(R (zp true [11,38,55] [] 0 0 (by decide)) u76 76),Z1310,Z1310⟩,⟨Z2051,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z2051,Z2051⟩,⟨Z2809,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),Z2809,Z2809⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(zb 61 5 (by decide)),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨Z1429,(R (zp true [19,31,47] [] 0 0 (by decide)) u112 112),Z1429,Z1429⟩,⟨bk107.1.2.2.2.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R (zp true [7,11,55] [] 0 0 (by decide)) u76 76),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R Z1621 u93 93),(R (R (zp true [28,47,59] [] 0 0 (by decide)) u93 93) u112 112),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨bk109.2.1.2.2.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,bk45.2.2.1.2.2.1⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 13 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u22 Z1115 22),(R (zp true [11,25,61] [] 0 0 (by decide)) u76 76),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1962,(R (R (zp false [23,53] [46] 0 1 (by decide)) u24 24) u88 88),Z1962,Z1962⟩,⟨Z2669,(R (R (zp false [23,51,53] [] 0 0 (by decide)) u24 24) u88 88),Z2669,Z2669⟩⟩,⟨⟨Z316,(zb 42 2 (by decide)),Z316,Z316⟩,⟨Z1326,(R (zp true [11,59,61] [] 0 0 (by decide)) u76 76),Z1326,Z1326⟩,⟨Z2067,(R (R (zp false [5,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z2067,Z2067⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (zp true [11,26] [32] 0 1 (by decide)) u76 76),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1523,(R (zp true [22,31,47] [] 0 0 (by decide)) u112 112),Z1523,Z1523⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp false [9,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨(R (R Z930 u81 81) u86 86),(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [31,47,59] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.1.2.1.1,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,(zu 61 1 [60,57,53] (by decide))⟩⟩,⟨⟨⟨Z159,(zb 25 4 (by decide)),Z159,Z159⟩,⟨(R Z1172 u24 24),(R (R (zp true [11,28,38] [] 0 0 (by decide)) u76 76) u93 93),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1985,(zp false [3,5,9] [] 0 0 (by decide)),Z1985,Z1985⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z344,(zb 51 1 (by decide)),Z344,Z344⟩,⟨Z1360,(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),Z1360,Z1360⟩,⟨(R Z2096 u112 112),(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(R (R (zl 55 0 [54,51,63,39,23] (by decide)) u24 24) u64 64)⟩,⟨⟨(R u16 Z582 16),(zp true [14,31] [32] 0 1 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1573,(R (zp true [25,28,61] [] 0 0 (by decide)) u93 93),Z1573,Z1573⟩,⟨bk45.1.2.2.1.2.2,(zp false [9,30,54] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z972,(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),Z972,Z972⟩,⟨Z1779,(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),Z1779,Z1779⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [20,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zu 63 1 [61,59,55] (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z1014 u24 24),(R (zp true [11,19,31] [] 0 0 (by decide)) u76 76),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1859,(R (R (zp false [5,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1859,Z1859⟩,⟨bk113.2.1.2.1.2.2,(R (R (R (zp false [23,24,29] [] 0 0 (by decide)) u24 24) u88 88) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 33 5 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1278,(R (zp true [11,35,59] [] 0 0 (by decide)) u76 76),Z1278,Z1278⟩,⟨Z2032,(R (R (R (zp false [3,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),Z2032,Z2032⟩,⟨Z2777,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z2777,Z2777⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(zb 59 2 (by decide)),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1415,(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),Z1415,Z1415⟩,⟨Z2204,(R (R (zp false [6,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z2204,Z2204⟩,bk113.2.2.2.2.2.1⟩,⟨⟨(R Z775 u80 80),(R (zp true [7,11,14] [] 0 0 (by decide)) u76 76),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1603,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z1603,Z1603⟩,⟨(R u109 Z2328 109),(R (R (zp false [17,23,53] [] 0 0 (by decide)) u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zu 59 1 [63,51,43] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 3 4 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R (R Z1091 u81 81) u86 86),(R (zp true [11,22,61] [] 0 0 (by decide)) u76 76),(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨Z1913,(R (R (zp false [20,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1913,Z1913⟩,⟨Z2648,(R (R (R (zp false [23,29,57] [] 0 0 (by decide)) u24 24) u88 88) u94 94),Z2648,Z2648⟩⟩,⟨⟨Z277,(zb 39 1 (by decide)),Z277,Z277⟩,⟨Z1314,(R (R (zp true [11,41,47] [] 0 0 (by decide)) u76 76) u112 112),Z1314,Z1314⟩,⟨Z2055,(zp false [3,51,53] [] 0 0 (by decide)),Z2055,Z2055⟩,(zu 54 1 [55,52,62] (by decide))⟩,⟨⟨(R u14 Z471 14),(zb 62 2 (by decide)),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1433,(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),Z1433,Z1433⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,18,51] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨(R u16 Z795 16),(zp true [7,14,19] [] 0 0 (by decide)),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u16 Z1628 16),(zp true [31,35,37] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp false [18,20,23] [] 0 0 (by decide)) u24 24) u88 88),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,bk109.2.2.2.2.2.2⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 18 4 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z1148,(R (zp true [11,26,35] [] 0 0 (by decide)) u76 76),Z1148,Z1148⟩,⟨Z1968,(R (R (zp false [23,57] [46] 0 1 (by decide)) u24 24) u88 88),Z1968,Z1968⟩,⟨Z2673,(R (R (zp false [23,53,57] [] 0 0 (by decide)) u24 24) u88 88),Z2673,Z2673⟩⟩,⟨⟨Z328,(zb 44 1 (by decide)),Z328,Z328⟩,⟨Z1332,(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),Z1332,Z1332⟩,⟨Z2073,(R (R (R (zp false [5,23,29] [] 0 0 (by decide)) u24 24) u88 88) u94 94),Z2073,Z2073⟩,(zl 54 1 [55,52,50,62,22] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [11,31] [32] 0 1 (by decide)) u76 76),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u22 (R u14 Z1527 14) 22),(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),(R u22 (R u14 Z1527 14) 22),(R u22 (R u14 Z1527 14) 22)⟩,⟨bk43.2.1.2.2.2.1,(zp false [9,24,30] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zl 57 1 [56,59,61,49,25] (by decide))⟩,⟨⟨(R (R Z934 u81 81) u86 86),(zp true [7,31,35] [] 0 0 (by decide)),(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨Z1754,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z1754,Z1754⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zu 61 1 [57,53,45] (by decide))⟩⟩,⟨⟨⟨Z163,(zb 26 5 (by decide)),Z163,Z163⟩,⟨Z1187,(R (R (zp true [11,28,59] [] 0 0 (by decide)) u76 76) u93 93),Z1187,Z1187⟩,⟨Z1989,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z1989,Z1989⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z349,(zb 53 4 (by decide)),Z349,Z349⟩,⟨Z1374,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z1374,Z1374⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 55 1 [54,53,39] (by decide))⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1577,(zp true [25,31,61] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk45.1.2.1.2.1,(zp false [9,51,53] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R Z983 u81 81),(R (zp true [11,14,25] [] 0 0 (by decide)) u76 76),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1784,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),Z1784,Z1784⟩,⟨bk49.1.2.2.2.2.1,(R (R (R (zp false [20,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zu 62 1 [63,58,54] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1031,(R (zp true [11,19,62] [] 0 0 (by decide)) u76 76),Z1031,Z1031⟩,⟨Z1875,(R (R (zp false [9,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1875,Z1875⟩,⟨bk113.2.1.1.2.2.1,(R (R (R (zp false [23,27,30] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 35 3 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R (R Z1301 u81 81) u93 93),(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2041,(R (R (zp false [3,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z2041,Z2041⟩,⟨(R Z2785 u86 86),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(m.conC 0 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1419,(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),Z1419,Z1419⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,24,54] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R (zp true [7,11,26] [] 0 0 (by decide)) u76 76),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1607,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z1607,Z1607⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 6 4 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u22 Z1101 22),(R (zp true [11,25,31] [] 0 0 (by decide)) u76 76),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨bk109.1.1.2.2.2.2,(R (R (R (zp false [23,27] [46] 0 1 (by decide)) u24 24) u88 88) u92 92),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2661,(R (R (zp false [23,33,51] [] 0 0 (by decide)) u24 24) u88 88),Z2661,Z2661⟩⟩,⟨⟨(R Z296 u86 86),(zb 41 0 (by decide)),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1318,(R (zp true [11,41,62] [] 0 0 (by decide)) u76 76),Z1318,Z1318⟩,⟨Z2059,(R (R (zp false [5,9,23] [] 0 0 (by decide)) u24 24) u88 88),Z2059,Z2059⟩,(zu 54 1 [55,50,38] (by decide))⟩,⟨⟨(R u14 Z477 14),(R (zp true [7,11] [32] 0 1 (by decide)) u76 76),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1487,(R (zp true [22,25,47] [] 0 0 (by decide)) u112 112),Z1487,Z1487⟩,⟨bk107.2.1.1.1.2.2,(zp false [9,20,24] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [7,14,55] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(zp true [31,37,38] [] 0 0 (by decide)),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (R (R (zp false [18,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zu 61 0 [57,53,29] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 21 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1162,(R (R (zp true [11,26,47] [] 0 0 (by decide)) u76 76) u112 112),Z1162,Z1162⟩,⟨Z1975,(R (R (zp false [27,29] [46] 0 1 (by decide)) u92 92) u94 94),Z1975,Z1975⟩,⟨Z2677,(R (R (zp false [24,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2677,Z2677⟩⟩,⟨⟨Z332,(zb 47 1 (by decide)),Z332,Z332⟩,⟨Z1343,(zp true [14,22,38] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨Z2079,(R (R (zp false [5,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z2079,Z2079⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1532,(R (zp true [22,47,61] [] 0 0 (by decide)) u112 112),Z1532,Z1532⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zl 57 1 [59,61,49,41,25] (by decide))⟩,⟨⟨Z954,(zp true [7,31,55] [] 0 0 (by decide)),Z954,Z954⟩,⟨Z1770,(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),Z1770,Z1770⟩,⟨bk113.1.1.2.2.1,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨Z177,(zb 28 2 (by decide)),Z177,Z177⟩,⟨Z1191,(R (zp true [11,31,37] [] 0 0 (by decide)) u76 76),Z1191,Z1191⟩,⟨Z1993,(R (R (zp false [3,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z1993,Z1993⟩,⟨Z2734,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z353,(zb 54 5 (by decide)),Z353,Z353⟩,⟨Z1383,(zp true [14,31,41] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp false [6,9,23] [] 0 0 (by decide)) u24 24) u88 88),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (zp true [25,47] [32] 0 1 (by decide)) u112 112),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1581,(R (zp true [25,47,59] [] 0 0 (by decide)) u112 112),Z1581,Z1581⟩,⟨bk109.1.2.2.2.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨(R Z988 u81 81),(R (zp true [11,14,35] [] 0 0 (by decide)) u76 76),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.1.2.2.1,(zp false [20,24,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zu 62 1 [58,54,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨Z35,(R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112),Z35,Z35⟩,⟨(R (R Z1040 u88 88) u92 92),(R (zp true [11,22,31] [] 0 0 (by decide)) u76 76),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1884,(R (R (zp false [17,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1884,Z1884⟩,⟨bk113.2.1.1.1.2.1,(R (R (R (zp false [23,27,57] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z247,(zb 37 1 (by decide)),Z247,Z247⟩,⟨(R (R Z1306 u81 81) u93 93),(R (zp true [11,37,61] [] 0 0 (by decide)) u76 76),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2047,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2047,Z2047⟩,⟨Z2796,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z2796,Z2796⟩⟩,⟨⟨bk1.2.2.2.1.2.2,(m.conC 7 (by decide)),bk1.2.2.2.1.2.2,bk1.2.2.2.1.2.2⟩,⟨Z1423,(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),Z1423,Z1423⟩,⟨bk43.1.2.1.2.2.2,(R (R (zp false [9,17,23] [] 0 0 (by decide)) u24 24) u88 88),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨(R u16 Z786 16),(R (zp true [7,11,37] [] 0 0 (by decide)) u76 76),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1617,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),Z1617,Z1617⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,bk45.2.2.2.2.1.1⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 11 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u22 Z1105 22),(R (zp true [11,25,41] [] 0 0 (by decide)) u76 76),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1953,(R (R (zp false [23,33] [46] 0 1 (by decide)) u24 24) u88 88),Z1953,Z1953⟩,⟨Z2665,(R (R (zp false [23,39,51] [] 0 0 (by decide)) u24 24) u88 88),Z2665,Z2665⟩⟩,⟨⟨Z300,(zb 41 4 (by decide)),Z300,Z300⟩,⟨Z1322,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u76 76) u112 112),Z1322,Z1322⟩,⟨Z2063,(R (R (zp false [5,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z2063,Z2063⟩,(zu 54 1 [55,38,22] (by decide))⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1491,(R (zp true [22,28,31] [] 0 0 (by decide)) u93 93),Z1491,Z1491⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [9,23,24] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨Z907,(zp true [7,19,31] [] 0 0 (by decide)),Z907,Z907⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(zp true [31,38,55] [] 0 0 (by decide)),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94)⟩,⟨(R Z2456 u64 64),(R (R (zp false [18,23,53] [] 0 0 (by decide)) u24 24) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(zl 61 0 [60,57,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 24 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1167,(R (zp true [11,26,62] [] 0 0 (by decide)) u76 76),Z1167,Z1167⟩,⟨Z1981,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),Z1981,Z1981⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp false [24,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z336,(m.conC 10 (by decide)),Z336,Z336⟩,⟨(R (R Z1356 u92 92) u94 94),(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2087,(R (R (R (zp false [5,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2087,Z2087⟩,(zu 55 0 [54,51,39] (by decide))⟩,⟨⟨Z573,(R (zp true [11,55] [32] 0 1 (by decide)) u76 76),Z573,Z573⟩,⟨(R u22 Z1537 22),(zp true [25,26,59] [] 0 0 (by decide)),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z968,(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),Z968,Z968⟩,⟨Z1774,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Z1774,Z1774⟩,⟨bk113.1.2.1.1.2.2,(R (R (R (zp false [20,23,29] [] 0 0 (by decide)) u24 24) u88 88) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩⟩,⟨⟨⟨(R Z188 u76 76),(zb 31 0 (by decide)),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1196 u88 88),(R (zp true [11,31,55] [] 0 0 (by decide)) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2000,(zp false [3,17,51] [] 0 0 (by decide)),Z2000,Z2000⟩,⟨(R u22 Z2754 22),(R (R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u92 92) u94 94),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u16 Z358 16),(zb 55 3 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1404,(zp true [14,31,62] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨Z2177,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z2177,Z2177⟩,(R (zl 55 1 [54,53,51,39,23] (by decide)) u88 88)⟩,⟨⟨(R u14 Z688 14),(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1585,(R (R (zp true [26,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1585,Z1585⟩,⟨bk109.2.1.1.2.2.2,(zp false [17,20,53] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(R (zl 59 0 [58,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨Z993,(R (R (zp true [11,14,47] [] 0 0 (by decide)) u76 76) u112 112),Z993,Z993⟩,⟨bk107.1.2.1.1.1,(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.1.1.1,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zu 63 1 [62,59,55] (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1004,(R (zp true [11,19,22] [] 0 0 (by decide)) u76 76),Z1004,Z1004⟩,⟨Z1853,(R (R (zp false [3,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1853,Z1853⟩,⟨bk49.2.1.1.2.1,(zp false [20,39,51] [] 0 0 (by decide)),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 33 1 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1255,(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),Z1255,Z1255⟩,⟨Z2020,(zp false [3,18,54] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2771,(R (R (zp false [27,57,63] [] 0 0 (by decide)) u64 64) u92 92),Z2771,Z2771⟩⟩,⟨⟨Z380,(m.conC 2 (by decide)),Z380,Z380⟩,⟨(R Z1411 u92 92),(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2201,(R (R (R (zp false [6,23,29] [] 0 0 (by decide)) u24 24) u88 88) u94 94),Z2201,Z2201⟩,bk113.2.2.2.1.2.2⟩,⟨⟨(R Z772 u80 80),(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1590,(zp true [26,31,61] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk109.1.2.1.2.1,(R (R (zp false [17,23,33] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zu 59 1 [57,63,51] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.conC 10 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1084,(R (R (zp true [11,22,47] [] 0 0 (by decide)) u76 76) u112 112),Z1084,Z1084⟩,⟨Z1889,(R (R (zp false [18,23] [40] 0 0 (by decide)) u24 24) u88 88),Z1889,Z1889⟩,⟨Z2645,(R (R (R (zp false [23,29,51] [] 0 0 (by decide)) u24 24) u88 88) u94 94),Z2645,Z2645⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),(zb 38 3 (by decide)),(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,⟨Z1311,(R (zp true [11,38,59] [] 0 0 (by decide)) u76 76),Z1311,Z1311⟩,⟨Z2052,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z2052,Z2052⟩,⟨Z2810,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z2810,Z2810⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 62 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1430,(zp true [19,31,55] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R (zp true [7,11,59] [] 0 0 (by decide)) u76 76),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R Z1622 u93 93),(R (R (zp true [28,47,61] [] 0 0 (by decide)) u93 93) u112 112),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,bk109.2.2.2.1.2.2⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 14 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R (R u22 Z1116 22) u24 24),(R (zp true [11,25,62] [] 0 0 (by decide)) u76 76),(R (R u22 Z1116 22) u24 24),(R (R u22 Z1116 22) u24 24)⟩,⟨Z1964,(R (R (zp false [23,54] [40] 1 0 (by decide)) u24 24) u88 88),Z1964,Z1964⟩,⟨Z2670,(R (R (zp false [23,51,54] [] 0 0 (by decide)) u24 24) u88 88),Z2670,Z2670⟩⟩,⟨⟨Z320,(zb 42 3 (by decide)),Z320,Z320⟩,⟨Z1327,(R (zp true [11,59,62] [] 0 0 (by decide)) u76 76),Z1327,Z1327⟩,⟨Z2068,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),Z2068,Z2068⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨Z512,(R (R (zp true [11,28] [32] 0 1 (by decide)) u76 76) u93 93),Z512,Z512⟩,⟨(R u22 Z1524 22),(zp true [22,31,62] [] 0 0 (by decide)),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp false [9,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨(R (R Z931 u81 81) u86 86),(R (zp true [7,25,47] [] 0 0 (by decide)) u112 112),(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [31,47,61] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.1.1.2.2.2,(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),bk49.1.1.1.2.2.2,bk49.1.1.1.2.2.2⟩,(zu 61 1 [63,57,53] (by decide))⟩⟩,⟨⟨⟨Z160,(zb 26 0 (by decide)),Z160,Z160⟩,⟨Z1174,(R (R (zp true [11,28,41] [] 0 0 (by decide)) u76 76) u93 93),Z1174,Z1174⟩,⟨Z1986,(R (R (zp false [3,5,23] [] 0 0 (by decide)) u24 24) u88 88),Z1986,Z1986⟩,⟨bk113.2.2.1.1.1,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z346,(zb 51 4 (by decide)),Z346,Z346⟩,⟨Z1361,(R (R (zp true [14,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1361,Z1361⟩,⟨(R Z2099 u112 112),(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),(R Z2099 u112 112),(R Z2099 u112 112)⟩,(R (R (zl 55 0 [53,51,63,39,23] (by decide)) u24 24) u64 64)⟩,⟨⟨Z589,(zp true [14,37] [32] 0 1 (by decide)),Z589,Z589⟩,⟨Z1574,(zp true [25,31,41] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk45.1.2.2.1.1,(zp false [9,30,57] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,bk107.2.2.2.1.1⟩,⟨⟨Z979,(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),Z979,Z979⟩,⟨Z1780,(zp true [37,61,62] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk49.1.2.2.2.1,(R (R (zp false [20,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zu 62 1 [63,60,58] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zu 63 1 [61,59,31] (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1018,(R (zp true [11,19,41] [] 0 0 (by decide)) u76 76),Z1018,Z1018⟩,⟨Z1861,(R (R (zp false [5,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1861,Z1861⟩,⟨bk113.2.1.2.2.1,(R (R (zp false [23,24,57] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 35 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1283,(R (zp true [11,35,61] [] 0 0 (by decide)) u76 76),Z1283,Z1283⟩,⟨Z2034,(R (R (R (zp false [3,23,29] [] 0 0 (by decide)) u24 24) u88 88) u94 94),Z2034,Z2034⟩,⟨(R Z2782 u86 86),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R Z401 u80 80),(m.conC 8 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1416,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),Z1416,Z1416⟩,⟨Z2205,(R (R (zp false [6,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z2205,Z2205⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Z776,(R (zp true [7,11,19] [] 0 0 (by decide)) u76 76),Z776,Z776⟩,⟨Z1604,(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),Z1604,Z1604⟩,⟨Z2329,(R (R (zp false [17,23,54] [] 0 0 (by decide)) u24 24) u88 88),Z2329,Z2329⟩,(zl 59 1 [58,57,63,51,43] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 3 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R (zp true [11,22,62] [] 0 0 (by decide)) u76 76),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨bk109.1.1.2.1.1,(R (R (zp false [20,23] [46] 0 1 (by decide)) u24 24) u88 88),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2651,(R (R (R (R (zp false [23,29,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88) u94 94),Z2651,Z2651⟩⟩,⟨⟨Z286,(zb 39 2 (by decide)),Z286,Z286⟩,⟨Z1315,(R (zp true [11,41,55] [] 0 0 (by decide)) u76 76),Z1315,Z1315⟩,⟨Z2056,(R (R (zp false [5,6,23] [] 0 0 (by decide)) u24 24) u88 88),Z2056,Z2056⟩,(zu 54 1 [55,52,38] (by decide))⟩,⟨⟨(R u14 Z472 14),(zb 62 3 (by decide)),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1434,(R (zp true [19,47,55] [] 0 0 (by decide)) u112 112),Z1434,Z1434⟩,⟨bk107.1.2.2.1.2.1,(zp false [9,18,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨(R u16 Z796 16),(zp true [7,14,25] [] 0 0 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1631 16),(zp true [31,35,38] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,bk109.2.2.2.2.2.1⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 18 5 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1159,(R (zp true [11,26,37] [] 0 0 (by decide)) u76 76),Z1159,Z1159⟩,⟨Z1970,(R (zp false [24,27] [40] 0 0 (by decide)) u92 92),Z1970,Z1970⟩,⟨Z2674,(R (R (R (zp false [23,53,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2674,Z2674⟩⟩,⟨⟨Z329,(zb 44 4 (by decide)),Z329,Z329⟩,⟨Z1333,(zp true [14,22,26] [] 0 0 (by decide)),Z1333,Z1333⟩,⟨Z2075,(R (R (zp false [5,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z2075,Z2075⟩,(zl 54 1 [55,52,50,38,22] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [11,35] [32] 0 1 (by decide)) u76 76),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u22 Z1528 22),(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨bk43.2.1.2.2.2.2,(zp false [9,24,53] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zl 57 1 [56,59,61,41,25] (by decide))⟩,⟨⟨Z936,(zp true [7,31,37] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1756,(zp true [35,37,55] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩⟩,⟨⟨⟨Z164,(zb 27 0 (by decide)),Z164,Z164⟩,⟨Z1188,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u76 76) u93 93),Z1188,Z1188⟩,⟨Z1990,(R (R (zp false [3,9,23] [] 0 0 (by decide)) u24 24) u88 88),Z1990,Z1990⟩,⟨bk113.2.1.2.2.2.2,(zp false [24,53,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z350,(zb 54 2 (by decide)),Z350,Z350⟩,⟨Z1378,(zp true [14,31,35] [] 0 0 (by decide)),Z1378,Z1378⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [5,39,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 55 1 [54,51,63] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [22,47] [16] 0 0 (by decide)) u112 112),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1578,(R (zp true [25,37,47] [] 0 0 (by decide)) u112 112),Z1578,Z1578⟩,⟨bk45.2.1.1.2.2.2,(zp false [9,53,57] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R Z984 u81 81),(R (zp true [11,14,26] [] 0 0 (by decide)) u76 76),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.1.1,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zu 62 1 [63,58,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R (R Z1036 u88 88) u92 92),(R (zp true [11,22,25] [] 0 0 (by decide)) u76 76),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1876,(R (R (zp false [9,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1876,Z1876⟩,⟨bk113.2.1.1.2.1,(R (R (R (zp false [23,27,51] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 35 4 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R (zp true [11,37,47] [] 0 0 (by decide)) u76 76) u112 112),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2043,(R (R (zp false [3,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z2043,Z2043⟩,⟨(R Z2786 u86 86),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(m.conC 1 (by decide)),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1420,(R (zp true [19,25,47] [] 0 0 (by decide)) u112 112),Z1420,Z1420⟩,⟨bk43.2.1.1.1.1,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zu 57 0 [56,59,61] (by decide))⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R (R (zp true [7,11,28] [] 0 0 (by decide)) u76 76) u93 93),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨Z1608,(zp true [26,61,62] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 6 5 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u22 Z1102 22),(R (zp true [11,25,35] [] 0 0 (by decide)) u76 76),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨bk109.1.1.2.2.2.1,(R (R (R (zp false [23,29] [40] 1 0 (by decide)) u24 24) u88 88) u94 94),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2662,(R (R (zp false [23,33,53] [] 0 0 (by decide)) u24 24) u88 88),Z2662,Z2662⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(zb 41 1 (by decide)),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1319,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u76 76) u112 112),Z1319,Z1319⟩,⟨Z2060,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),Z2060,Z2060⟩,(zu 54 1 [55,50,22] (by decide))⟩,⟨⟨(R u14 Z478 14),(zp true [7,19] [32] 0 1 (by decide)),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1488,(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),Z1488,Z1488⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zu 57 1 [59,61,49] (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,14,59] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),(R (zp true [31,37,47] [] 0 0 (by decide)) u112 112),(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (R (zp false [18,23,29] [] 0 0 (by decide)) u24 24) u88 88) u94 94),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 21 4 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1163,(R (zp true [11,26,55] [] 0 0 (by decide)) u76 76),Z1163,Z1163⟩,⟨Z1976,(R (zp false [29,30] [40] 0 0 (by decide)) u94 94),Z1976,Z1976⟩,⟨Z2678,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z2678,Z2678⟩⟩,⟨⟨Z333,(zb 47 2 (by decide)),Z333,Z333⟩,⟨Z1353,(zp true [14,22,41] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨Z2081,(R (R (zp false [5,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z2081,Z2081⟩,(m.sepC 55 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [11,47] [16] 0 0 (by decide)) u76 76) u112 112),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u22 (R u14 Z1533 14) 22),(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),(R u22 (R u14 Z1533 14) 22),(R u22 (R u14 Z1533 14) 22)⟩,⟨bk43.2.2.1.1.1,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z959,(zp true [7,35,37] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1771,(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),Z1771,Z1771⟩,⟨bk113.1.1.2.1.2.1,(zp false [18,39,51] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨Z179,(zb 28 4 (by decide)),Z179,Z179⟩,⟨Z1193,(R (zp true [11,31,38] [] 0 0 (by decide)) u76 76),Z1193,Z1193⟩,⟨Z1994,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z1994,Z1994⟩,⟨Z2748,(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),Z2748,Z2748⟩⟩,⟨⟨Z354,(zb 55 0 (by decide)),Z354,Z354⟩,⟨Z1385,(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),Z1385,Z1385⟩,⟨Z2155,(R (R (zp false [6,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z2155,Z2155⟩,(zu 55 1 [53,63,39] (by decide))⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1582,(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),Z1582,Z1582⟩,⟨bk109.1.2.2.2.1,(zp false [17,18,54] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩,⟨⟨Z989,(R (zp true [11,14,37] [] 0 0 (by decide)) u76 76),Z989,Z989⟩,⟨bk107.1.1.2.2.1.1,(zp true [41,61,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.2,(zb 0 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp true [11,22,35] [] 0 0 (by decide)) u76 76),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1885,(R (R (zp false [17,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1885,Z1885⟩,⟨Z2626,(R (R (R (R (zp false [23,27,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88) u92 92),Z2626,Z2626⟩⟩,⟨⟨(R u14 Z256 14),(zb 37 3 (by decide)),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1307,(R (zp true [11,37,62] [] 0 0 (by decide)) u76 76),Z1307,Z1307⟩,⟨Z2048,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z2048,Z2048⟩,⟨Z2797,(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),Z2797,Z2797⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 61 2 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1425,(zp true [19,26,59] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨bk43.1.2.1.2.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨(R u16 Z787 16),(R (zp true [7,11,38] [] 0 0 (by decide)) u76 76),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1618,(R (zp true [28,35,55] [] 0 0 (by decide)) u93 93),Z1618,Z1618⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,bk45.2.2.2.1.1⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 13 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u22 Z1112 22),(R (R (zp true [11,25,47] [] 0 0 (by decide)) u76 76) u112 112),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1955,(R (R (zp false [23,39] [40] 1 0 (by decide)) u24 24) u88 88),Z1955,Z1955⟩,⟨Z2666,(R (R (zp false [23,39,53] [] 0 0 (by decide)) u24 24) u88 88),Z2666,Z2666⟩⟩,⟨⟨Z308,(zb 41 5 (by decide)),Z308,Z308⟩,⟨Z1323,(R (zp true [11,55,59] [] 0 0 (by decide)) u76 76),Z1323,Z1323⟩,⟨Z2064,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),Z2064,Z2064⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (zp true [11,19] [32] 0 1 (by decide)) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1520,(R (R (zp true [22,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1520,Z1520⟩,⟨bk107.2.1.1.2.1.2,(R (R (R (zp false [9,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨Z923,(zp true [7,19,37] [] 0 0 (by decide)),Z923,Z923⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.1.1.1.2.2,(R (R (zp false [18,23,54] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(R (zl 61 0 [63,57,53,45,29] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 25 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1168,(R (R (zp true [11,28,31] [] 0 0 (by decide)) u76 76) u93 93),Z1168,Z1168⟩,⟨Z1982,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),Z1982,Z1982⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z340,(zb 48 0 (by decide)),Z340,Z340⟩,⟨(R Z1357 u92 92),(zp true [14,26,31] [] 0 0 (by decide)),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2088,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z2088,Z2088⟩,(zu 55 0 [53,51,39] (by decide))⟩,⟨⟨(R u16 Z576 16),(R (zp true [11,59] [32] 0 1 (by decide)) u76 76),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u14 Z1538 14),(zp true [25,26,62] [] 0 0 (by decide)),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R (R Z2294 u76 76) u112 112),(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,bk107.2.2.2.2.1.1⟩,⟨⟨Z969,(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),Z969,Z969⟩,⟨Z1775,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),Z1775,Z1775⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (R (zp false [20,23,30] [] 0 0 (by decide)) u24 24) u88 88),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨(R Z189 u76 76),(zb 31 1 (by decide)),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1197 u88 88),(R (zp true [11,31,59] [] 0 0 (by decide)) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2006,(zp false [3,17,57] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2755,(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),Z2755,Z2755⟩⟩,⟨⟨Z360,(m.conC 9 (by decide)),Z360,Z360⟩,⟨(R Z1407 u92 92),(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2178,(zp false [6,18,54] [] 0 0 (by decide)),Z2178,Z2178⟩,(R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88)⟩,⟨⟨(R u14 Z696 14),(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨Z1586,(R (zp true [26,28,61] [] 0 0 (by decide)) u93 93),Z1586,Z1586⟩,⟨bk109.2.1.1.1.2,(R (R (zp false [17,23,24] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(R (zl 59 0 [57,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨Z997,(R (zp true [11,14,55] [] 0 0 (by decide)) u76 76),Z997,Z997⟩,⟨Z1833,(R (zp true [47,59,61] [] 0 0 (by decide)) u112 112),Z1833,Z1833⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(zu 63 1 [62,59,31] (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1005,(R (zp true [11,19,26] [] 0 0 (by decide)) u76 76),Z1005,Z1005⟩,⟨Z1856,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z1856,Z1856⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 33 2 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1266,(R (R (zp true [11,35,47] [] 0 0 (by decide)) u76 76) u112 112),Z1266,Z1266⟩,⟨Z2021,(R (R (zp false [3,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z2021,Z2021⟩,⟨Z2772,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z2772,Z2772⟩⟩,⟨⟨Z383,(zb 59 0 (by decide)),Z383,Z383⟩,⟨Z1412,(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),Z1412,Z1412⟩,⟨Z2202,(R (R (zp false [6,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z2202,Z2202⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R Z773 u80 80),(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1591,(zp true [26,31,62] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [17,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zu 59 1 [57,63,43] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 3 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R (R (R Z1089 u81 81) u86 86) u93 93),(R (zp true [11,22,55] [] 0 0 (by decide)) u76 76),(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R (R Z1089 u81 81) u86 86) u93 93)⟩,⟨Z1890,(R (R (zp false [18,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1890,Z1890⟩,⟨Z2646,(R (R (R (zp false [23,29,53] [] 0 0 (by decide)) u24 24) u88 88) u94 94),Z2646,Z2646⟩⟩,⟨⟨(R u14 Z265 14),(zb 38 4 (by decide)),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1312,(R (zp true [11,38,61] [] 0 0 (by decide)) u76 76),Z1312,Z1312⟩,⟨Z2053,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z2053,Z2053⟩,(zl 54 0 [55,52,62,38,22] (by decide))⟩,⟨⟨Z455,(m.conC 6 (by decide)),Z455,Z455⟩,⟨Z1431,(zp true [19,31,59] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R (zp true [7,11,61] [] 0 0 (by decide)) u76 76),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R Z1624 u93 93),(R (R (zp true [28,47,62] [] 0 0 (by decide)) u93 93) u112 112),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨bk109.2.1.2.1.2,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,bk109.2.2.2.1.2.1⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.1,(zb 17 5 (by decide)),bk1.2.1.1.2.1.1,bk1.2.1.1.2.1.1⟩,⟨(R (R u22 Z1119 22) u24 24),(R (R (zp true [11,26,28] [] 0 0 (by decide)) u76 76) u93 93),(R (R u22 Z1119 22) u24 24),(R (R u22 Z1119 22) u24 24)⟩,⟨Z1965,(R (R (zp false [23,54] [46] 0 1 (by decide)) u24 24) u88 88),Z1965,Z1965⟩,⟨Z2671,(R (R (R (zp false [23,51,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2671,Z2671⟩⟩,⟨⟨Z323,(zb 42 4 (by decide)),Z323,Z323⟩,⟨Z1328,(R (zp true [11,61,62] [] 0 0 (by decide)) u76 76),Z1328,Z1328⟩,⟨Z2069,(zp false [5,20,53] [] 0 0 (by decide)),Z2069,Z2069⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [11,31] [16] 0 0 (by decide)) u76 76),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u14 Z1525 14),(R (zp true [22,35,47] [] 0 0 (by decide)) u112 112),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨bk43.2.1.2.2.1.1,(R (R (R (zp false [9,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨Z1731,(R (zp true [31,47,62] [] 0 0 (by decide)) u112 112),Z1731,Z1731⟩,⟨(R u49 Z2505 49),(R (R (zp false [18,27,63] [] 0 0 (by decide)) u64 64) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zu 61 1 [63,57,45] (by decide))⟩⟩,⟨⟨⟨Z161,(zb 26 1 (by decide)),Z161,Z161⟩,⟨Z1185,(R (R (R (zp true [11,28,47] [] 0 0 (by decide)) u76 76) u93 93) u112 112),Z1185,Z1185⟩,⟨Z1987,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),Z1987,Z1987⟩,⟨bk113.2.2.2.1.1,(R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z347,(zb 51 5 (by decide)),Z347,Z347⟩,⟨Z1362,(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),Z1362,Z1362⟩,⟨(R Z2100 u112 112),(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),(R Z2100 u112 112),(R Z2100 u112 112)⟩,(zu 55 1 [54,53,51] (by decide))⟩,⟨⟨Z618,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),Z618,Z618⟩,⟨Z1575,(R (zp true [25,31,47] [] 0 0 (by decide)) u112 112),Z1575,Z1575⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z980,(R (zp true [11,14,19] [] 0 0 (by decide)) u76 76),Z980,Z980⟩,⟨Z1781,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z1781,Z1781⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [20,23,54] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zu 62 1 [63,60,54] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zu 63 1 [61,55,31] (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1019,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u76 76) u112 112),Z1019,Z1019⟩,⟨Z1862,(R (zp false [5,63] [40] 0 0 (by decide)) u64 64),Z1862,Z1862⟩,⟨bk113.2.1.2.1.2.1,(R (R (R (zp false [23,24,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 35 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1284,(R (zp true [11,35,62] [] 0 0 (by decide)) u76 76),Z1284,Z1284⟩,⟨Z2035,(R (R (zp false [3,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z2035,Z2035⟩,⟨(R Z2783 u86 86),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R Z402 u88 88),(zb 59 3 (by decide)),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1417,(zp true [19,22,31] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨Z2206,(R (R (R (zp false [6,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2206,Z2206⟩,bk113.2.2.2.2.2.2⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R (zp true [7,11,22] [] 0 0 (by decide)) u76 76),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1605,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Z1605,Z1605⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [17,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 6 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R (R Z1094 u81 81) u93 93),(R (zp true [11,25,26] [] 0 0 (by decide)) u76 76),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨bk109.1.1.2.2.1,(R (R (zp false [23,24] [40] 1 0 (by decide)) u24 24) u88 88),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2659,(R (R (zp false [23,30,53] [] 0 0 (by decide)) u24 24) u88 88),Z2659,Z2659⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(zb 39 4 (by decide)),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1316,(R (zp true [11,41,59] [] 0 0 (by decide)) u76 76),Z1316,Z1316⟩,⟨Z2057,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),Z2057,Z2057⟩,(zu 54 1 [55,52,22] (by decide))⟩,⟨⟨Z475,(zb 62 4 (by decide)),Z475,Z475⟩,⟨Z1471,(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),Z1471,Z1471⟩,⟨bk107.1.2.2.1.2.2,(zp false [9,18,54] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,14,31] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u16 Z1637 16),(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [18,20,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u93 93)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 19 3 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1160,(R (zp true [11,26,38] [] 0 0 (by decide)) u76 76),Z1160,Z1160⟩,⟨Z1972,(R (zp false [24,29] [46] 0 1 (by decide)) u94 94),Z1972,Z1972⟩,⟨Z2675,(R (R (zp false [23,54,57] [] 0 0 (by decide)) u24 24) u88 88),Z2675,Z2675⟩⟩,⟨⟨Z330,(m.conC 4 (by decide)),Z330,Z330⟩,⟨Z1341,(R (zp true [14,22,28] [] 0 0 (by decide)) u93 93),Z1341,Z1341⟩,⟨Z2076,(R (R (zp false [5,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z2076,Z2076⟩,(zl 54 1 [55,52,62,38,22] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [11,37] [32] 0 1 (by decide)) u76 76),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u14 Z1529 14),(R (zp true [22,47,55] [] 0 0 (by decide)) u112 112),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨bk43.2.1.2.2.1.2,(zp false [9,24,57] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩,⟨⟨Z941,(zp true [7,31,38] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1768,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),Z1768,Z1768⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨Z173,(zb 28 0 (by decide)),Z173,Z173⟩,⟨Z1189,(R (R (zp true [11,28,62] [] 0 0 (by decide)) u76 76) u93 93),Z1189,Z1189⟩,⟨Z1991,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),Z1991,Z1991⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z351,(m.conC 3 (by decide)),Z351,Z351⟩,⟨Z1381,(zp true [14,31,37] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zu 55 1 [54,63,39] (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [22,47] [32] 0 0 (by decide)) u112 112),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1579,(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),Z1579,Z1579⟩,⟨(R u45 Z2312 45),(R (R (zp false [17,18,23] [] 0 0 (by decide)) u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨(R Z985 u81 81),(R (R (zp true [11,14,28] [] 0 0 (by decide)) u76 76) u93 93),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zu 62 1 [63,54,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(R (zl 63 1 [62,61,55,47,31] (by decide)) u112 112),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R (R Z1037 u88 88) u92 92),(R (zp true [11,22,26] [] 0 0 (by decide)) u76 76),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1879,(R (zp false [9,29] [46] 0 1 (by decide)) u94 94),Z1879,Z1879⟩,⟨bk113.2.1.1.1.2.2,(R (R (R (zp false [23,27,53] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 36 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R Z1304 u81 81),(R (zp true [11,37,55] [] 0 0 (by decide)) u76 76),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2044,(R (R (zp false [3,23,54] [] 0 0 (by decide)) u24 24) u88 88),Z2044,Z2044⟩,⟨Z2787,(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z406,(zb 61 0 (by decide)),Z406,Z406⟩,⟨Z1421,(zp true [19,26,31] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zu 57 0 [56,59,25] (by decide))⟩,⟨⟨(R u16 Z782 16),(R (zp true [7,11,31] [] 0 0 (by decide)) u76 76),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1615,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u93 93) u112 112),Z1615,Z1615⟩,⟨bk45.2.1.2.2.1,(zp false [17,24,57] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92)⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 11 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u22 Z1103 22),(R (zp true [11,25,37] [] 0 0 (by decide)) u76 76),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1939,(R (R (R (zp false [23,29] [46] 0 1 (by decide)) u24 24) u88 88) u94 94),Z1939,Z1939⟩,⟨Z2663,(R (R (zp false [23,33,54] [] 0 0 (by decide)) u24 24) u88 88),Z2663,Z2663⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(zb 41 2 (by decide)),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1320,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u76 76) u112 112),Z1320,Z1320⟩,⟨Z2061,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),Z2061,Z2061⟩,(zu 54 1 [55,62,38] (by decide))⟩,⟨⟨Z495,(zp true [7,31] [32] 0 1 (by decide)),Z495,Z495⟩,⟨Z1489,(zp true [22,26,31] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zu 57 1 [59,61,41] (by decide))⟩,⟨⟨Z883,(zp true [7,14,61] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(zp true [31,37,55] [] 0 0 (by decide)),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp false [18,23,39] [] 0 0 (by decide)) u24 24) u88 88),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 22 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1164,(R (zp true [11,26,59] [] 0 0 (by decide)) u76 76),Z1164,Z1164⟩,⟨Z1979,(R (zp false [29,30] [46] 0 0 (by decide)) u94 94),Z1979,Z1979⟩,⟨Z2679,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z2679,Z2679⟩⟩,⟨⟨Z334,(zb 47 3 (by decide)),Z334,Z334⟩,⟨(R (R Z1354 u92 92) u94 94),(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2082,(R (R (zp false [5,23,54] [] 0 0 (by decide)) u24 24) u88 88),Z2082,Z2082⟩,(zu 55 0 [54,53,51] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [11,47] [32] 0 0 (by decide)) u76 76) u112 112),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u14 Z1535 14),(zp true [25,26,31] [] 0 0 (by decide)),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,bk43.2.2.2.2.1.2⟩,⟨⟨Z960,(zp true [7,37,38] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1772,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z1772,Z1772⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [20,23,24] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨Z180,(zb 28 5 (by decide)),Z180,Z180⟩,⟨Z1194,(R (zp true [11,31,41] [] 0 0 (by decide)) u76 76),Z1194,Z1194⟩,⟨Z1995,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z1995,Z1995⟩,⟨(R u22 Z2749 22),(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u16 Z355 16),(zb 55 1 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1397,(zp true [14,31,55] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨Z2175,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2175,Z2175⟩,(zu 55 1 [51,63,39] (by decide))⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R (R (zp true [28,47] [32] 0 1 (by decide)) u93 93) u112 112),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1583,(R (zp true [25,47,62] [] 0 0 (by decide)) u112 112),Z1583,Z1583⟩,⟨bk109.2.1.1.1.1,(R (R (zp false [17,20,23] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(R (zl 59 0 [58,57,63,51,27] (by decide)) u64 64)⟩,⟨⟨Z991,(R (zp true [11,14,38] [] 0 0 (by decide)) u76 76),Z991,Z991⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [47,55,59] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.2.1,(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2.1,(zb 0 2 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1042,(R (zp true [11,22,37] [] 0 0 (by decide)) u76 76),Z1042,Z1042⟩,⟨Z1886,(zp false [17,24] [46] 0 1 (by decide)),Z1886,Z1886⟩,⟨Z2628,(R (R (R (zp false [23,29,30] [] 0 0 (by decide)) u24 24) u88 88) u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(zb 37 4 (by decide)),(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,⟨Z1308,(R (zp true [11,38,41] [] 0 0 (by decide)) u76 76),Z1308,Z1308⟩,⟨Z2049,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),Z2049,Z2049⟩,⟨Z2804,(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),Z2804,Z2804⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 61 3 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1426,(R (zp true [19,28,35] [] 0 0 (by decide)) u93 93),Z1426,Z1426⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zu 57 0 [59,49,25] (by decide))⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R (zp true [7,11,41] [] 0 0 (by decide)) u76 76),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R Z1619 u93 93),(R (R (zp true [28,41,47] [] 0 0 (by decide)) u93 93) u112 112),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,bk45.2.2.2.2.1.2⟩⟩,⟨⟨⟨Z87,(zb 13 1 (by decide)),Z87,Z87⟩,⟨(R u22 Z1113 22),(R (zp true [11,25,55] [] 0 0 (by decide)) u76 76),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1956,(R (R (zp false [23,39] [46] 0 1 (by decide)) u24 24) u88 88),Z1956,Z1956⟩,⟨Z2667,(R (R (zp false [23,39,54] [] 0 0 (by decide)) u24 24) u88 88),Z2667,Z2667⟩⟩,⟨⟨Z309,(zb 42 0 (by decide)),Z309,Z309⟩,⟨Z1324,(R (zp true [11,55,61] [] 0 0 (by decide)) u76 76),Z1324,Z1324⟩,⟨Z2065,(zp false [5,17,53] [] 0 0 (by decide)),Z2065,Z2065⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (zp true [11,22] [32] 0 1 (by decide)) u76 76),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u22 Z1521 22),(R (zp true [22,28,62] [] 0 0 (by decide)) u93 93),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u107 Z2241 107),(R (R (R (zp false [9,23,29] [] 0 0 (by decide)) u24 24) u88 88) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨Z924,(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),Z924,Z924⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [31,41,55] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.1.1.2.1.2.1,(R (R (R (zp false [18,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zu 61 1 [60,63,57] (by decide))⟩⟩,⟨⟨⟨Z139,(zb 25 1 (by decide)),Z139,Z139⟩,⟨(R Z1169 u24 24),(R (R (zp true [11,28,35] [] 0 0 (by decide)) u76 76) u93 93),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1983,(R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94),Z1983,Z1983⟩,⟨bk113.2.2.1.2.1,(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z341,(zb 48 4 (by decide)),Z341,Z341⟩,⟨(R Z1358 u94 94),(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2091,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),Z2091,Z2091⟩,(R (zl 55 0 [54,53,51,63,39] (by decide)) u64 64)⟩,⟨⟨(R u16 Z577 16),(R (zp true [11,61] [32] 0 1 (by decide)) u76 76),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u22 (R u14 Z1539 14) 22),(R (zp true [25,28,31] [] 0 0 (by decide)) u93 93),(R u22 (R u14 Z1539 14) 22),(R u22 (R u14 Z1539 14) 22)⟩,⟨bk45.1.2.2.2.1,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,bk107.2.2.2.2.1.2⟩,⟨⟨Z970,(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),Z970,Z970⟩,⟨Z1777,(R (zp true [37,47,59] [] 0 0 (by decide)) u112 112),Z1777,Z1777⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [20,23,33] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨Z190,(zb 31 2 (by decide)),Z190,Z190⟩,⟨(R Z1198 u88 88),(R (zp true [11,31,61] [] 0 0 (by decide)) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2012,(R (R (zp false [3,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z2012,Z2012⟩,⟨Z2762,(R (R (zp false [27,33,63] [] 0 0 (by decide)) u64 64) u92 92),Z2762,Z2762⟩⟩,⟨⟨(R u16 Z362 16),(zb 55 4 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R Z1408 u92 92),(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2196,(R (R (zp false [6,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z2196,Z2196⟩,(R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨Z724,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),Z724,Z724⟩,⟨Z1587,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z1587,Z1587⟩,⟨bk109.1.2.1.2.2.2,(R (R (R (zp false [17,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zu 59 1 [58,57,63] (by decide))⟩,⟨⟨Z998,(R (zp true [11,14,59] [] 0 0 (by decide)) u76 76),Z998,Z998⟩,⟨Z1837,(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),Z1837,Z1837⟩,⟨bk113.1.2.1.2.1,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zu 63 1 [62,61,59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zu 63 1 [62,55,31] (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1009,(R (R (zp true [11,19,28] [] 0 0 (by decide)) u76 76) u93 93),Z1009,Z1009⟩,⟨Z1858,(zp false [5,9] [46] 0 1 (by decide)),Z1858,Z1858⟩,⟨bk49.2.1.1.1.2.1,(R (R (R (zp false [23,24,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 33 3 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1267,(R (zp true [11,35,55] [] 0 0 (by decide)) u76 76),Z1267,Z1267⟩,⟨Z2022,(zp false [3,20,33] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨Z2774,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z2774,Z2774⟩⟩,⟨⟨Z392,(zb 59 1 (by decide)),Z392,Z392⟩,⟨Z1414,(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),Z1414,Z1414⟩,⟨Z2203,(R (R (zp false [6,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z2203,Z2203⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R Z774 u80 80),(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1592,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),Z1592,Z1592⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [17,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zu 59 1 [57,51,43] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 3 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R (R (R Z1090 u81 81) u86 86) u93 93),(R (zp true [11,22,59] [] 0 0 (by decide)) u76 76),(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (R Z1090 u81 81) u86 86) u93 93)⟩,⟨bk45.1.1.2.2.1,(R (R (zp false [20,23] [40] 0 0 (by decide)) u24 24) u88 88),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2647,(R (R (R (zp false [23,29,54] [] 0 0 (by decide)) u24 24) u88 88) u94 94),Z2647,Z2647⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(zb 39 0 (by decide)),(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨Z1313,(R (zp true [11,38,62] [] 0 0 (by decide)) u76 76),Z1313,Z1313⟩,⟨Z2054,(zp false [3,33,53] [] 0 0 (by decide)),Z2054,Z2054⟩,(zl 54 0 [55,50,62,38,22] (by decide))⟩,⟨⟨Z459,(zb 62 1 (by decide)),Z459,Z459⟩,⟨Z1432,(R (zp true [19,37,47] [] 0 0 (by decide)) u112 112),Z1432,Z1432⟩,⟨bk107.2.1.1.1.1,(zp false [9,18,39] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zu 57 1 [56,59,61] (by decide))⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R (zp true [7,11,62] [] 0 0 (by decide)) u76 76),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1625,(R (zp true [28,61,62] [] 0 0 (by decide)) u93 93),Z1625,Z1625⟩,⟨(R (R Z2381 u78 78) u112 112),(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,bk109.2.2.2.1.1⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 18 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R (R u22 Z1121 22) u24 24),(R (zp true [11,26,31] [] 0 0 (by decide)) u76 76),(R (R u22 Z1121 22) u24 24),(R (R u22 Z1121 22) u24 24)⟩,⟨Z1967,(R (R (zp false [23,57] [40] 1 0 (by decide)) u24 24) u88 88),Z1967,Z1967⟩,⟨Z2672,(R (R (zp false [23,53,54] [] 0 0 (by decide)) u24 24) u88 88),Z2672,Z2672⟩⟩,⟨⟨Z324,(zb 44 0 (by decide)),Z324,Z324⟩,⟨Z1330,(zp true [14,19,31] [] 0 0 (by decide)),Z1330,Z1330⟩,⟨Z2072,(R (R (R (zp false [5,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),Z2072,Z2072⟩,(zl 54 1 [55,52,50,62,38] (by decide))⟩,⟨⟨bk43.1.1.2.1.2.1,(R (zp true [11,31] [32] 0 0 (by decide)) u76 76),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1526,(R (zp true [22,37,47] [] 0 0 (by decide)) u112 112),Z1526,Z1526⟩,⟨bk43.2.1.2.1.1,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩,⟨⟨(R Z933 u81 81),(R (R (zp true [7,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1742,(zp true [35,37,38] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.1.1.2.1,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zu 61 1 [63,53,45] (by decide))⟩⟩,⟨⟨⟨Z162,(zb 26 2 (by decide)),Z162,Z162⟩,⟨Z1186,(R (R (zp true [11,28,55] [] 0 0 (by decide)) u76 76) u93 93),Z1186,Z1186⟩,⟨Z1988,(R (R (zp false [3,6,23] [] 0 0 (by decide)) u24 24) u88 88),Z1988,Z1988⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z348,(zb 53 1 (by decide)),Z348,Z348⟩,⟨Z1365,(R (zp true [14,28,61] [] 0 0 (by decide)) u93 93),Z1365,Z1365⟩,⟨(R Z2101 u112 112),(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),(R Z2101 u112 112),(R Z2101 u112 112)⟩,(zu 55 1 [54,53,63] (by decide))⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(zp true [14,61] [32] 0 1 (by decide)),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1576,(zp true [25,31,59] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [9,33,63] [] 0 0 (by decide)) u64 64),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z981,(R (zp true [11,14,22] [] 0 0 (by decide)) u76 76),Z981,Z981⟩,⟨Z1782,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),Z1782,Z1782⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [20,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zu 62 1 [63,60,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zu 63 1 [59,55,31] (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1025,(R (zp true [11,19,59] [] 0 0 (by decide)) u76 76),Z1025,Z1025⟩,⟨Z1869,(R (R (zp false [6,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1869,Z1869⟩,⟨bk113.2.1.2.1.1,(R (R (R (R (zp false [23,27,29] [] 0 0 (by decide)) u24 24) u88 88) u92 92) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 35 2 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1290,(R (zp true [11,37,38] [] 0 0 (by decide)) u76 76),Z1290,Z1290⟩,⟨Z2038,(R (R (zp false [3,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z2038,Z2038⟩,⟨(R Z2784 u86 86),(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(zb 59 4 (by decide)),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1418,(zp true [19,22,38] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R (zp true [7,11,25] [] 0 0 (by decide)) u76 76),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1606,(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),Z1606,Z1606⟩,⟨bk45.2.2.1.1.1,(R (R (R (zp false [17,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 6 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u22 Z1100 22),(R (R (zp true [11,25,28] [] 0 0 (by decide)) u76 76) u93 93),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨bk109.1.1.2.1.2,(R (R (R (zp false [23,27] [40] 1 0 (by decide)) u24 24) u88 88) u92 92),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2660,(R (R (zp false [23,30,57] [] 0 0 (by decide)) u24 24) u88 88),Z2660,Z2660⟩⟩,⟨⟨(R Z295 u78 78),(zb 39 5 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1317,(R (zp true [11,41,61] [] 0 0 (by decide)) u76 76),Z1317,Z1317⟩,⟨Z2058,(zp false [5,9,18] [] 0 0 (by decide)),Z2058,Z2058⟩,(zu 54 1 [55,50,62] (by decide))⟩,⟨⟨(R u14 Z476 14),(zb 62 5 (by decide)),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1484,(R (zp true [19,47,62] [] 0 0 (by decide)) u112 112),Z1484,Z1484⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [9,20,23] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zu 57 1 [56,61,25] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R Z1647 u24 24) u64 64),(zp true [31,35,55] [] 0 0 (by decide)),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [18,20,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(m.sepC 61 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 21 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1161,(R (zp true [11,26,41] [] 0 0 (by decide)) u76 76),Z1161,Z1161⟩,⟨Z1973,(zp false [24,57] [46] 0 1 (by decide)),Z1973,Z1973⟩,⟨Z2676,(R (R (R (zp false [23,57,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2676,Z2676⟩⟩,⟨⟨Z331,(zb 47 0 (by decide)),Z331,Z331⟩,⟨Z1342,(zp true [14,22,31] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨Z2078,(R (R (zp false [5,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z2078,Z2078⟩,(zl 54 1 [55,50,62,38,22] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [11,38] [32] 0 1 (by decide)) u76 76),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u14 Z1531 14),(R (zp true [22,47,59] [] 0 0 (by decide)) u112 112),(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨Z953,(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),Z953,Z953⟩,⟨Z1769,(zp true [35,38,55] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨Z174,(zb 28 1 (by decide)),Z174,Z174⟩,⟨Z1190,(R (zp true [11,31,35] [] 0 0 (by decide)) u76 76),Z1190,Z1190⟩,⟨Z1992,(zp false [3,9,53] [] 0 0 (by decide)),Z1992,Z1992⟩,⟨Z2731,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z352,(zb 54 4 (by decide)),Z352,Z352⟩,⟨Z1382,(zp true [14,31,38] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [5,57,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zu 55 1 [53,51,63] (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1580,(R (zp true [25,47,55] [] 0 0 (by decide)) u112 112),Z1580,Z1580⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(m.sepC 59 (by decide))⟩,⟨⟨(R Z986 u81 81),(R (zp true [11,14,31] [] 0 0 (by decide)) u76 76),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.2.2,(zp false [20,24,54] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zu 62 1 [60,54,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1038 u88 88),(R (R (zp true [11,22,28] [] 0 0 (by decide)) u76 76) u93 93),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1880,(R (R (zp false [17,23] [40] 0 0 (by decide)) u24 24) u88 88),Z1880,Z1880⟩,⟨bk113.2.1.1.2.2.2,(R (R (R (zp false [23,27,54] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z244,(zb 36 1 (by decide)),Z244,Z244⟩,⟨(R (R Z1305 u81 81) u93 93),(R (zp true [11,37,59] [] 0 0 (by decide)) u76 76),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2046,(R (R (R (zp false [3,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2046,Z2046⟩,⟨Z2795,(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),Z2795,Z2795⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 61 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1422,(zp true [19,26,41] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk43.1.2.2.1.2.1,(zp false [6,39,51] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zu 57 0 [59,61,49] (by decide))⟩,⟨⟨(R u16 Z784 16),(R (zp true [7,11,35] [] 0 0 (by decide)) u76 76),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1616,(R (zp true [28,31,61] [] 0 0 (by decide)) u93 93),Z1616,Z1616⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(m.sepC 60 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 11 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u22 Z1104 22),(R (zp true [11,25,38] [] 0 0 (by decide)) u76 76),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1943,(R (R (zp false [23,33] [40] 1 0 (by decide)) u24 24) u88 88),Z1943,Z1943⟩,⟨Z2664,(R (R (R (zp false [23,33,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2664,Z2664⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(zb 41 3 (by decide)),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1321,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u76 76) u112 112),Z1321,Z1321⟩,⟨Z2062,(zp false [5,17,20] [] 0 0 (by decide)),Z2062,Z2062⟩,(zu 54 1 [55,62,22] (by decide))⟩,⟨⟨Z505,(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),Z505,Z505⟩,⟨Z1490,(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),Z1490,Z1490⟩,⟨bk107.1.2.1.2.2.2,(zp false [9,20,57] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 57 1 [59,61,25] (by decide))⟩,⟨⟨(R u22 Z894 22),(zp true [7,19,22] [] 0 0 (by decide)),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u16 Z2453 16),(R (R (zp false [18,23,51] [] 0 0 (by decide)) u24 24) u88 88),(R u16 Z2453 16),(R u16 Z2453 16)⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 22 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1165,(R (zp true [11,26,61] [] 0 0 (by decide)) u76 76),Z1165,Z1165⟩,⟨Z1980,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),Z1980,Z1980⟩,⟨Z2680,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z2680,Z2680⟩⟩,⟨⟨Z335,(zb 47 4 (by decide)),Z335,Z335⟩,⟨(R (R Z1355 u92 92) u94 94),(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2085,(R (R (zp false [5,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z2085,Z2085⟩,(zu 55 0 [54,53,39] (by decide))⟩,⟨⟨(R Z559 u76 76),(R (R (zp true [11,47] [32] 0 1 (by decide)) u76 76) u112 112),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u22 (R u14 Z1536 14) 22),(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),(R u22 (R u14 Z1536 14) 22),(R u22 (R u14 Z1536 14) 22)⟩,⟨bk107.2.1.2.2.1.1,(R (R (zp false [9,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,bk43.2.2.2.1.2.1⟩,⟨⟨Z967,(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),Z967,Z967⟩,⟨Z1773,(zp true [37,38,55] [] 0 0 (by decide)),Z1773,Z1773⟩,⟨bk113.1.1.2.2.2.2,(R (R (R (zp false [20,23,27] [] 0 0 (by decide)) u24 24) u88 88) u92 92),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(m.sepC 62 (by decide))⟩⟩,⟨⟨⟨Z186,(m.conC 5 (by decide)),Z186,Z186⟩,⟨(R Z1195 u88 88),(R (R (zp true [11,31,47] [] 0 0 (by decide)) u76 76) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1996,(zp false [3,17,33] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u22 Z2750 22),(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z357,(zb 55 2 (by decide)),Z357,Z357⟩,⟨Z1403,(zp true [14,31,59] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨Z2176,(R (R (zp false [6,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z2176,Z2176⟩,(R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88)⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1584,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),Z1584,Z1584⟩,⟨bk109.1.2.2.1.2,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(R (zl 59 0 [58,57,63,43,27] (by decide)) u64 64)⟩,⟨⟨Z992,(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),Z992,Z992⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [47,55,61] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.1,(zb 0 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u22 Z1044 22),(R (zp true [11,22,38] [] 0 0 (by decide)) u76 76),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1887,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z1887,Z1887⟩,⟨Z2633,(R (R (R (zp false [23,29,33] [] 0 0 (by decide)) u24 24) u88 88) u94 94),Z2633,Z2633⟩⟩,⟨⟨(R u14 Z262 14),(zb 38 0 (by decide)),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1309,(R (R (zp true [11,38,47] [] 0 0 (by decide)) u76 76) u112 112),Z1309,Z1309⟩,⟨Z2050,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z2050,Z2050⟩,⟨Z2807,(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),Z2807,Z2807⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 61 4 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1428,(R (R (zp true [19,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1428,Z1428⟩,⟨(R u43 Z2225 43),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R (R (zp true [7,11,47] [] 0 0 (by decide)) u76 76) u112 112),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R Z1620 u93 93),(R (R (zp true [28,47,55] [] 0 0 (by decide)) u93 93) u112 112),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R (zp false [17,27,63] [] 0 0 (by decide)) u64 64) u92 92),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,bk45.2.2.1.2.2.2⟩⟩,⟨⟨⟨Z88,(zb 13 4 (by decide)),Z88,Z88⟩,⟨(R u22 Z1114 22),(R (zp true [11,25,59] [] 0 0 (by decide)) u76 76),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1959,(R (R (zp false [23,53] [40] 1 0 (by decide)) u24 24) u88 88),Z1959,Z1959⟩,⟨Z2668,(R (R (R (zp false [23,39,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2668,Z2668⟩⟩,⟨⟨Z310,(zb 42 1 (by decide)),Z310,Z310⟩,⟨Z1325,(R (zp true [11,55,62] [] 0 0 (by decide)) u76 76),Z1325,Z1325⟩,⟨Z2066,(R (R (zp false [5,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z2066,Z2066⟩,(zu 54 1 [52,38,22] (by decide))⟩,⟨⟨(R Z510 u78 78),(R (zp true [11,25] [32] 0 1 (by decide)) u76 76),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u14 Z1522 14),(zp true [22,31,38] [] 0 0 (by decide)),(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨Z2242,(R (R (zp false [9,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z2242,Z2242⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨Z929,(zp true [7,22,31] [] 0 0 (by decide)),Z929,Z929⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [31,47,55] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.1.2.1.2.2,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zu 61 1 [60,63,53] (by decide))⟩⟩,⟨⟨⟨Z141,(zb 25 2 (by decide)),Z141,Z141⟩,⟨(R Z1170 u24 24),(R (R (zp true [11,28,37] [] 0 0 (by decide)) u76 76) u93 93),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1984,(zp false [51,54] [40] 0 0 (by decide)),Z1984,Z1984⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z343,(zb 48 5 (by decide)),Z343,Z343⟩,⟨(R (R Z1359 u92 92) u94 94),(zp true [14,26,62] [] 0 0 (by decide)),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2094,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),Z2094,Z2094⟩,(R (R (zl 55 0 [54,53,63,39,23] (by decide)) u24 24) u64 64)⟩,⟨⟨Z579,(R (zp true [11,62] [32] 0 1 (by decide)) u76 76),Z579,Z579⟩,⟨Z1572,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1572,Z1572⟩,⟨bk45.2.1.1.1.1,(R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,bk107.2.2.2.1.2.2⟩,⟨⟨Z971,(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),Z971,Z971⟩,⟨Z1778,(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),Z1778,Z1778⟩,⟨bk49.1.2.2.1.1,(R (R (zp false [20,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨(R Z191 u76 76),(zb 31 5 (by decide)),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1199 u88 88),(R (zp true [11,31,62] [] 0 0 (by decide)) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2017,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z2017,Z2017⟩,⟨Z2763,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z2763,Z2763⟩⟩,⟨⟨(R u16 Z364 16),(zb 57 0 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1409 u92 92),(zp true [14,37,62] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2197,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z2197,Z2197⟩,(R (zl 55 1 [53,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨Z750,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),Z750,Z750⟩,⟨Z1588,(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),Z1588,Z1588⟩,⟨bk109.1.2.2.1.1,(R (R (R (zp false [17,23,29] [] 0 0 (by decide)) u24 24) u88 88) u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨Z999,(R (zp true [11,14,61] [] 0 0 (by decide)) u76 76),Z999,Z999⟩,⟨Z1849,(R (zp true [47,61,62] [] 0 0 (by decide)) u112 112),Z1849,Z1849⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zu 63 1 [62,61,55] (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
