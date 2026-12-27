import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s24471 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1179664) (lf 155653) (lf 155653)) (node (lf 7046832167) (lf 950350790370050062) (lf 7046832167) (lf 7046832167)) (node (lf 1026937276964839556) (lf 855771900063236116) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1908841)) (node (node (lf 10403045515) (lf 123157382692916) (lf 10403045515) (lf 10403045515)) (node (lf 4228259855) (lf 14161313828) (lf 4228259855) (lf 4228259855)) (node (lf 100949364644900102929465414) (lf 936849888300892216) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 136905641320661)) (node (node (lf 97317584773257) (lf 100066161770526) (lf 97317584773257) (lf 97317584773257)) (node (lf 1098979476296204436) (lf 1071979319612260414) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 2023635) (lf 8560118003799113007142) (lf 2023635) (lf 2023635)) (lf 139104664527069)) (node (node (lf 6789122479188201341064) (lf 123158724870216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 532533) (lf 114358336749576) (lf 532533) (lf 532533)) (node (lf 16980353229) (lf 104465550524466) (lf 16980353229) (lf 16980353229)) (lf 3260741))) (node (node (node (lf 9463472261) (lf 123154966773776) (lf 9463472261) (lf 9463472261)) (node (lf 11544125578) (lf 14966439950) (lf 11544125578) (lf 11544125578)) (node (lf 99135754527527676485877828) (lf 8707655917696434176020) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16846282987)) (node (node (lf 112711552868493) (lf 113262583201856) (lf 112711552868493) (lf 112711552868493)) (node (lf 532529) (lf 1098994318696153126) (lf 532529) (lf 532529)) (node (lf 53331750412305) (lf 91270471270436) (lf 53331750412305) (lf 53331750412305)) (lf 9150688575524852891828)) (node (node (lf 46732801155093) (lf 136350046027806) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642841239) (lf 1071984269629177960) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901705) (lf 6789203553321033809962) (lf 8120901705) (lf 8120901705)) (lf 1148553160883421374)) (node (node (lf 105014166282395) (lf 950350789967396872) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523358271) (lf 6493992581253686394892) (lf 8523358271) (lf 8523358271)) (node (lf 123709622460577) (lf 127556503011396) (lf 123709622460577) (lf 123709622460577)) (lf 3424599))) (node (node (node (lf 11208302727) (lf 86871619387416) (lf 11208302727) (lf 11208302727)) (node (lf 3288703013) (lf 122606956314666) (lf 3288703013) (lf 3288703013)) (node (lf 8560262142083443769480) (lf 855774099891798052) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 130307497500845)) (node (node (lf 113809185431687) (lf 1671244) (lf 113809185431687) (lf 113809185431687)) (node (lf 100067639189650) (lf 950367285326413872) (lf 100067639189650) (lf 100067639189650)) (node (lf 1008921229322190992) (lf 6789203550022498926628) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 9372063017957968363702)) (node (node (lf 954862087250813060) (lf 9298086853637220974644) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3825655833) (lf 81372987424776) (lf 3825655833) (lf 3825655833)) (node (lf 680011) (lf 8560226092389193351210) (lf 680011) (lf 680011)) (lf 3375385)) (node (node (lf 123708011454617) (lf 1071972718918615048) (lf 123708011454617) (lf 123708011454617)) (node (lf 105565935550622) (lf 96766418878476) (lf 105565935550622) (lf 105565935550622)) (lf 7852597349) (lf 3285391))) (node (node (node (lf 110510650499205) (lf 1294366) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318390243469) (lf 1004393987374891044) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947140) (lf 1044928582776586282) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1144045712696983758)) (node (node (lf 10035389090457605750792) (lf 139653010145376) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3557072917) (lf 1098994319501459506) (lf 3557072917) (lf 3557072917)) (node (lf 9002984002601856041108) (lf 134151425392676) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1121531563521802424)) (node (node (lf 31337759285257) (lf 9298167919530025418806) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719513) (lf 8560036922513145774088) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056395) (lf 8707746005082144538672) (lf 2056395) (lf 2056395)) (lf 3227955)) (node (node (lf 125356406513796) (lf 1004403881369075724) (lf 125356406513796) (lf 125356406513796)) (node (lf 106115221553312) (lf 10738581518) (lf 106115221553312) (lf 106115221553312)) (lf 16443547813) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 8264852992934283558928) (lf 1204357) (lf 1204357)) (node (lf 3825606693) (lf 950357387439915022) (lf 3825606693) (lf 3825606693)) (node (lf 13893181639) (lf 6493992585651732906004) (lf 13893181639) (lf 13893181639)) (lf 1117020816129425608)) (node (node (lf 7453250302387237781643) (lf 139650057355316) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2886000655) (lf 1004399485067329574) (lf 2886000655) (lf 2886000655)) (node (lf 131405666967751) (lf 12751994942) (lf 131405666967751) (lf 131405666967751)) (lf 139104933028069)) (node (node (lf 6493974569610265067656) (lf 7822284265248361283614) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 34638307680295) (lf 1044951125180874820) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826967) (lf 8560172046994641551398) (lf 1826967) (lf 1826967)) (lf 139105000063196)) (node (node (lf 7969822190145161576584) (lf 123159127523406) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1024053) (lf 7674485122781442850828) (lf 1024053) (lf 1024053)) (node (lf 1040479) (lf 8707718987882426777656) (lf 1040479) (lf 1040479)) (lf 3424585))) (node (node (node (lf 10000375941) (lf 100065759117336) (lf 10000375941) (lf 10000375941)) (node (lf 15704875146) (lf 950356288330924052) (lf 15704875146) (lf 15704875146)) (node (lf 128107132035271) (lf 97866467393556) (lf 128107132035271) (lf 128107132035271)) (lf 15772246187)) (node (node (lf 7527046280383705464964) (lf 138551351017536) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 1004403883382341674) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750363153) (lf 7010528450110397169700) (lf 53331750363153) (lf 53331750363153)) (lf 8523817079)) (node (node (lf 10182981059645284720644) (lf 109962706092076) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9076653869361651925142) (lf 1071986467847127148) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368585) (lf 8707664936990316838954) (lf 14564368585) (lf 14564368585)) (lf 3318163)) (node (node (lf 8191210140627843104918) (lf 1004399483054063624) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341879) (lf 8707601870102859120652) (lf 8523341879) (lf 8523341879)) (node (lf 1013431976714698912) (lf 130855843250256) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375457))) (node (node (node (lf 11208417415) (lf 9150404799263056248856) (lf 11208417415) (lf 11208417415)) (node (lf 7315267629) (lf 122607895838776) (lf 7315267629) (lf 7315267629)) (node (lf 7181279307) (lf 1098968479770247204) (lf 7181279307) (lf 7181279307)) (lf 1067481769849749676)) (node (node (lf 711647915559436422) (lf 116562057658446) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 133053122240658) (lf 1062972119417978928) (lf 133053122240658) (lf 133053122240658)) (node (lf 1745107) (lf 97867541135396) (lf 1745107) (lf 1745107)) (lf 13872496543863466164312)) (node (node (lf 3691241495) (lf 9150593965840568942644) (lf 3691241495) (lf 3691241495)) (node (lf 66524816023605) (lf 828750301493657608) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825608356753915930) (lf 9003074050948594499626) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522841)) (node (node (lf 1008911880453079192) (lf 14966390792) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1581121) (lf 101164465455116) (lf 1581121) (lf 1581121)) (lf 7315693605) (lf 3309941))) (node (node (node (lf 900799099506311300) (lf 98967589650476) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062946280693907620) (lf 950357388916310052) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886871693) (lf 801737501433020464) (lf 130305886871693) (lf 130305886871693)) (lf 16846315699)) (node (node (lf 114908697059469) (lf 138555109113976) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702591025331) (lf 1004417078461595704) (lf 134702591025331) (lf 134702591025331)) (node (lf 729111) (lf 93469628776486) (lf 729111) (lf 729111)) (lf 8523849851)) (node (node (lf 10330573028832560988168) (lf 109964048269376) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 136902151184565) (lf 7674611221371986198536) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810525) (lf 8707908134668730171440) (lf 1810525) (lf 1810525)) (lf 3506487)) (node (node (lf 127005875298439) (lf 1044957718492545036) (lf 127005875298439) (lf 127005875298439)) (node (lf 11953940565910847266820) (lf 97866064740366) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 7449944167) (lf 3539327)))) (node (node (node (node (lf 80273610948740) (lf 9297969740255699828752) (lf 80273610948740) (lf 80273610948740)) (node (lf 7046897701) (lf 1004407180038225934) (lf 7046897701) (lf 7046897701)) (node (lf 13893165191) (lf 90169885884436) (lf 13893165191) (lf 13893165191)) (lf 136355080077512)) (node (node (lf 81000834017446539126980612) (lf 116560447045686) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449436175) (lf 1004403883113906214) (lf 7449436175) (lf 7449436175)) (node (lf 8781650092566125297806) (lf 15839002732) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 136905641205941)) (node (node (lf 1204243) (lf 112160789856286) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 14161576004) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002143725928598) (lf 8707908129171172032550) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 14093884496544902398014)) (node (node (lf 10671579275) (lf 1004379691844468744) (lf 10671579275) (lf 10671579275)) (node (lf 1564735) (lf 81373255860236) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 127555697705016) (lf 2089183) (lf 2089183)) (lf 3391821))) (node (node (node (lf 13221666949) (lf 113259898847256) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 1062965520469164052) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906181) (lf 114359142055956) (lf 128107668906181) (lf 128107668906181)) (lf 13429788191944845590572)) (node (node (lf 1171471) (lf 116561655005256) (lf 1171471) (lf 1171471)) (node (lf 12886352016) (lf 1071979318270083114) (lf 12886352016) (lf 12886352016)) (node (lf 114912858284177) (lf 6567833613938326896676) (lf 114912858284177) (lf 114912858284177)) (lf 17114800375)) (node (node (lf 99516071190661) (lf 7822284277342989189172) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515577) (lf 1099009165123027054) (lf 1515577) (lf 1515577)) (node (lf 16711950553) (lf 7231979454286396899370) (lf 16711950553) (lf 16711950553)) (lf 3293453)) (node (node (lf 88521357598865) (lf 950363984107126792) (lf 88521357598865) (lf 88521357598865)) (node (lf 4228309023) (lf 6567806579146423091212) (lf 4228309023) (lf 4228309023)) (node (lf 1925349) (lf 134156391448686) (lf 1925349) (lf 1925349)) (lf 3490145))) (node (node (node (lf 1677860873) (lf 9298275989428408090648) (lf 1677860873) (lf 1677860873)) (node (lf 59926403915789) (lf 127558315409512) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772278987) (lf 801732003874881574) (lf 15772278987) (lf 15772278987)) (lf 1957999)) (node (node (lf 927828394254614662) (lf 138552290541646) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3557187621) (lf 14161412144) (lf 3557187621) (lf 3557187621)) (node (lf 64327135043605) (lf 9002839860469435924516) (lf 64327135043605) (lf 64327135043605)) (lf 13872496543862660726840)) (node (node (lf 12282175639) (lf 7379562420672666271798) (lf 12282175639) (lf 12282175639)) (node (lf 4362543129) (lf 10738532360) (lf 4362543129) (lf 4362543129)) (node (lf 2056413) (lf 97868346441776) (lf 2056413) (lf 2056413)) (lf 3473695)) (node (node (lf 1351717) (lf 122606285062156) (lf 1351717) (lf 1351717)) (node (lf 106115691389089) (lf 114358605185036) (lf 106115691389089) (lf 106115691389089)) (lf 15906709733) (lf 3424633))) (node (node (node (lf 1138699) (lf 116559775957036) (lf 1138699) (lf 1138699)) (node (lf 1062946280693858444) (lf 1004407181514620964) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886822541) (lf 1044931881311469616) (lf 130305886822541) (lf 130305886822541)) (lf 68727597867061)) (node (node (lf 97317584773263) (lf 6715425577628246376478) (lf 97317584773263) (lf 97317584773263)) (node (lf 101716973625493) (lf 1062972119954849848) (lf 101716973625493) (lf 101716973625493)) (node (lf 974871) (lf 7674638259462424887334) (lf 974871) (lf 974871)) (lf 16980599027)) (node (node (lf 88520954929289) (lf 8265096213702441074752) (lf 88520954929289) (lf 88520954929289)) (node (lf 1116998273120780468) (lf 7674638242969750470664) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6241820749) (lf 130853695766576) (lf 6241820749) (lf 6241820749)) (lf 3195197)) (node (node (lf 126456052375686) (lf 1098994316951322636) (lf 126456052375686) (lf 126456052375686)) (node (lf 117111478853765) (lf 104463134605326) (lf 117111478853765) (lf 117111478853765)) (lf 16577798375) (lf 86871082516496)))) (node (node (node (node (lf 2483134469) (lf 9150485859658302554128) (lf 2483134469) (lf 2483134469)) (node (lf 7046832137) (lf 1062965520066510862) (lf 7046832137) (lf 7046832137)) (node (lf 57729796874309) (lf 7010528441314304147476) (lf 57729796874309) (lf 57729796874309)) (lf 16040960235)) (node (node (lf 112709673787531) (lf 138550679928886) (lf 112709673787531) (lf 112709673787531)) (node (lf 7449600015) (lf 1044951123167608870) (lf 7449600015) (lf 7449600015)) (node (lf 53331750412365) (lf 6789149506826970382372) (lf 53331750412365) (lf 53331750412365)) (lf 139104664330421)) (node (node (lf 12013707411) (lf 9298086841542593069086) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 14966980688) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973385241) (lf 7010555475006696325162) (lf 5973385241) (lf 5973385241)) (lf 140204578824383)) (node (node (lf 10551960982613777399830) (lf 116009215262728) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 882793497290637324) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348696) (lf 114361960628286) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375445))) (node (node (node (lf 2617368583) (lf 138548666662936) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964965) (lf 14966489108) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769540) (lf 765702107344224292) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 139104127639725)) (node (node (lf 5301854223) (lf 139651399532616) (lf 5301854223) (lf 5301854223)) (node (lf 7717969971) (lf 950360688256548912) (lf 7717969971) (lf 7717969971)) (node (lf 123709085556881) (lf 8560081973902582349860) (lf 123709085556881) (lf 123709085556881)) (lf 16577880247)) (node (node (lf 810731505810817156) (lf 9298059832039456702516) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279136309) (lf 76974940848136) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711884953) (lf 104465013653546) (lf 16711884953) (lf 16711884953)) (lf 3457297)) (node (node (lf 123705863954577) (lf 1044951121154342920) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115691372703) (lf 7231916387398939181068) (lf 106115691372703) (lf 106115691372703)) (lf 1990891) (lf 3309923))) (node (node (node (lf 84122371432583) (lf 112160789856286) (lf 84122371432583) (lf 84122371432583)) (node (lf 130304007577771) (lf 134154579869812) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162629) (lf 801734202898137130) (lf 59928820162629) (lf 59928820162629)) (lf 139654017663206)) (node (node (lf 26939175854089) (lf 138552693194836) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825639461) (lf 950373882530496562) (lf 3825639461) (lf 3825639461)) (node (lf 134704470204565) (lf 8560226089090658467876) (lf 134704470204565) (lf 134704470204565)) (lf 136905641238713)) (node (node (lf 12282224791) (lf 9150503894947532996662) (lf 12282224791) (lf 12282224791)) (node (lf 94300641436780481776877592) (lf 8707601867903835865096) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 1826971) (lf 8781505959779352690736) (lf 1826971) (lf 1826971)) (lf 3309861)) (node (node (lf 125906229502117) (lf 950356287794053132) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115624272048) (lf 134149814779916) (lf 106115624272048) (lf 106115624272048)) (lf 16443613413) (lf 3219847))) (node (node (node (lf 9597722763) (lf 105565196386356) (lf 9597722763) (lf 9597722763)) (node (lf 7449485355) (lf 1062965521542905892) (lf 7449485355) (lf 7449485355)) (node (lf 8707800064226900869260) (lf 1044932980823097394) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 112434676557187077582389300)) (node (node (lf 114908697043081) (lf 98966650126366) (lf 114908697043081) (lf 114908697043081)) (node (lf 828761849185206420) (lf 14161477688) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1777863) (lf 6789203551122010554406) (lf 1777863) (lf 1777863)) (lf 1144052860663513322)) (node (node (lf 101715631349909) (lf 123158187999296) (lf 101715631349909) (lf 101715631349909)) (node (lf 417835) (lf 7010591485112017682440) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 101167015591986) (lf 15101305037) (lf 15101305037)) (lf 3506497)) (node (node (lf 2617548809) (lf 116009215311886) (lf 2617548809) (lf 2617548809)) (node (lf 1026937276964864197) (lf 765699907515662356) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 16040911015) (lf 109960827043856))))) (node (node (node (node (node (lf 1161938600137375748) (lf 136349106503696) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 3825524745) (lf 1004393985898496014) (lf 3825524745) (lf 3825524745)) (node (lf 1630279) (lf 1062937482922655764) (lf 1630279) (lf 1630279)) (lf 8121032777)) (node (node (lf 11476787339) (lf 1474612) (lf 11476787339) (lf 11476787339)) (node (lf 7449600049) (lf 14966620196) (lf 7449600049) (lf 7449600049)) (node (lf 100948774286038799349235726) (lf 1062950677867495480) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 136905641320629)) (node (node (lf 114909770817673) (lf 9150404802561591132190) (lf 114909770817673) (lf 114909770817673)) (node (lf 1499191) (lf 14161526846) (lf 1499191) (lf 1499191)) (node (lf 1728663) (lf 8707691956389057855526) (lf 1728663) (lf 1728663)) (lf 1139548161054703836)) (node (node (lf 7969714099905612644488) (lf 113263388508236) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 532525) (lf 127552476479496) (lf 532525) (lf 532525)) (node (lf 1135030266232471756) (lf 114361155321906) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3293509))) (node (node (node (lf 10000343173) (lf 138548129792016) (lf 10000343173) (lf 10000343173)) (node (lf 15704883371) (lf 116009215361044) (lf 15704883371) (lf 15704883371)) (node (lf 99135164195684672269221896) (lf 96766955749396) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040943819)) (node (node (lf 112711552835717) (lf 123158187999296) (lf 112711552835717) (lf 112711552835717)) (node (lf 401425) (lf 14161330214) (lf 401425) (lf 401425)) (node (lf 53331750395977) (lf 6494019616045590200356) (lf 53331750395977) (lf 53331750395977)) (lf 9298262528114529304756)) (node (node (lf 10182836929063844724740) (lf 138549069316126) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802505322675) (lf 1099005866588143720) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973286937) (lf 7010564482205951082538) (lf 5973286937) (lf 5973286937)) (lf 9408965512754617893054)) (node (node (lf 105014166282391) (lf 1004393985495842824) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823350956063) (lf 6567779557548658819084) (lf 69823350956063) (lf 69823350956063)) (node (lf 1013431976714764496) (lf 129755526299716) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3473751))) (node (node (node (lf 13355786375) (lf 8264952076524132401176) (lf 13355786375) (lf 13355786375)) (node (lf 26941055082509) (lf 116010289201200) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443753096) (lf 936838893184614436) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139104127393965)) (node (node (lf 113810124972175) (lf 136353133035596) (lf 113810124972175) (lf 113810124972175)) (node (lf 133053122248883) (lf 1004410480854859824) (lf 133053122248883) (lf 133053122248883)) (node (lf 1008921229322158224) (lf 7010564478907416199204) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2039929)) (node (node (lf 1237015) (lf 8265096207105371308084) (lf 1237015) (lf 1237015)) (node (lf 8120639543) (lf 738678308946083848) (lf 8120639543) (lf 8120639543)) (node (lf 679963) (lf 114360618450986) (lf 679963) (lf 679963)) (lf 3408153)) (node (node (lf 123708011454609) (lf 1071979315988381704) (lf 123708011454609) (lf 123708011454609)) (node (lf 139650863194270) (lf 8707664920497642422284) (lf 139650863194270) (lf 139650863194270)) (lf 7047258149) (lf 3482023))) (node (node (node (lf 110511187370117) (lf 136350046027806) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577765) (lf 1004396186398179364) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344237589254090412032012) (lf 1062942981286101034) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7852679219)) (node (node (lf 79724190736521) (lf 2031736) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852171301) (lf 14161428530) (lf 7852171301) (lf 7852171301)) (node (lf 9003002017000365523092) (lf 6494019617145101828134) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9187586568371679461560)) (node (node (lf 10330428896601853558792) (lf 9371954895824997842998) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 136902151184567) (lf 9002758780282980319240) (lf 136902151184567) (lf 136902151184567)) (node (lf 1663131) (lf 107763951239216) (lf 1663131) (lf 1663131)) (lf 3359031)) (node (node (lf 1026919682631049348) (lf 950367282910494732) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1613893) (lf 6493992582353198022670) (lf 1613893) (lf 1613893)) (lf 15369543845) (lf 3441023)))) (node (node (node (node (lf 1138823) (lf 86871082516496) (lf 1138823) (lf 1138823)) (node (lf 3288637449) (lf 950360685974847502) (lf 3288637449) (lf 3288637449)) (node (lf 15503794375) (lf 6567779561946705330196) (lf 15503794375) (lf 15503794375)) (lf 136355080093924)) (node (node (lf 1155085) (lf 109963377180726) (lf 1155085) (lf 1155085)) (node (lf 7449436199) (lf 950357389050527782) (lf 7449436199) (lf 7449436199)) (node (lf 131405666967695) (lf 13154648132) (lf 131405666967695) (lf 131405666967695)) (lf 139104933028053)) (node (node (lf 7674566190327676371080) (lf 9150449838557864919070) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93694038668630720082395158) (lf 1062965523690389572) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023623) (lf 107763280150566) (lf 2023623) (lf 2023623)) (lf 1139548161054703836)) (node (node (lf 7969822190145161560200) (lf 9298167936022699835476) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1024045) (lf 720657313635139596) (lf 1024045) (lf 1024045)) (node (lf 778271) (lf 104465953177656) (lf 778271) (lf 778271)) (lf 3457353))) (node (node (node (lf 11074117765) (lf 105563317338136) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 950360686377500692) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 9002839851673342902292) (lf 128106595147913) (lf 128106595147913)) (lf 9224444023324234301610)) (node (node (lf 918828891648401546) (lf 139650862661696) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12886352044) (lf 1004407181917274154) (lf 12886352044) (lf 12886352044)) (node (lf 114912858317001) (lf 8560054952304818077732) (lf 114912858317001) (lf 114912858317001)) (lf 8121147447)) (node (node (lf 99516071190675) (lf 136350985551916) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076626847213796245654) (lf 1099008065611399276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885013) (lf 97867943788586) (lf 16711885013) (lf 16711885013)) (lf 3350935)) (node (node (lf 8191210140627843104910) (lf 950357387037261832) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 516127) (lf 90169349013516) (lf 516127) (lf 516127)) (node (lf 1013431976446263456) (lf 129757942218856) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3408225))) (node (node (node (lf 13356032135) (lf 109961363914776) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416781) (lf 122608298491966) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893214411) (lf 11007164452) (lf 13893214411) (lf 13893214411)) (lf 1135037413930401964)) (node (node (lf 927820697673220230) (lf 123159127523406) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1482805) (lf 1071972721602969648) (lf 1482805) (lf 1482805)) (node (lf 1990867) (lf 7010591500505180471332) (lf 1990867) (lf 1990867)) (lf 13872496543863466164280)) (node (node (lf 10268893331) (lf 9298167918430513791028) (lf 10268893331) (lf 10268893331)) (node (lf 3825639449) (lf 936836692550746120) (lf 3825639449) (lf 3825639449)) (node (lf 1827037) (lf 129753781469226) (lf 1827037) (lf 1827037)) (lf 3359007)) (node (node (lf 1008911880453079184) (lf 1004380791624548364) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4362543153) (lf 8707718963693170966540) (lf 4362543153) (lf 4362543153)) (lf 7852564549) (lf 3252619))) (node (node (node (lf 900803497552822404) (lf 100067101294636) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707655931444491223180) (lf 950360687451242532) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323589) (lf 828759099197292592) (lf 130306155323589) (lf 130306155323589)) (lf 9224480056519836713138)) (node (node (lf 88520417992841) (lf 139654620758136) (lf 88520417992841) (lf 88520417992841)) (node (lf 99517816152213) (lf 1044951124375568440) (lf 99517816152213) (lf 99517816152213)) (node (lf 778263) (lf 6567833615037838524454) (lf 778263) (lf 778263)) (lf 1024123)) (node (node (lf 10330573028832560971784) (lf 112163071557696) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 136901614280857) (lf 8560054936911655288840) (lf 136901614280857) (lf 136901614280857)) (node (lf 6510321749) (lf 127555160834096) (lf 6510321749) (lf 6510321749)) (lf 3522871)) (node (node (lf 12215181446) (lf 1062965519932293132) (lf 12215181446) (lf 12215181446)) (node (lf 11953940565911115702276) (lf 7010591488410552565774) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 7449927719) (lf 83572547584016)))) (node (node (node (node (lf 1089541) (lf 9371765723749927010320) (lf 1089541) (lf 1089541)) (node (lf 7046733833) (lf 950367283044712462) (lf 7046733833) (lf 7046733833)) (node (lf 15503777927) (lf 6567788569145960087572) (lf 15503777927) (lf 15503777927)) (lf 1925227)) (node (node (lf 9887797121270128132100) (lf 123157516910646) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4228177935) (lf 950363986120392742) (lf 4228177935) (lf 4228177935)) (node (lf 8781650092016033906830) (lf 6272640672762163413028) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 136905641074869)) (node (node (lf 3422724115) (lf 9150503881753393463326) (lf 3422724115) (lf 3422724115)) (node (lf 105015777091763) (lf 1044957723055947856) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510288981) (lf 127554489745446) (lf 6510288981) (lf 6510288981)) (lf 14093884496544365527102)) (node (node (lf 86871821664394) (lf 950337595827666952) (lf 86871821664394) (lf 86871821664394)) (node (lf 4362592311) (lf 738678309214519308) (lf 4362592311) (lf 4362592311)) (node (lf 1826975) (lf 129754720993336) (lf 1826975) (lf 1826975)) (lf 3359055))) (node (node (node (lf 13221798021) (lf 123155503644696) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416811) (lf 1071972719723921428) (lf 59926672416811) (lf 59926672416811)) (node (lf 128106595131529) (lf 8781695095570539806740) (lf 128106595131529) (lf 128106595131529)) (lf 13429720636300764741676)) (node (node (lf 2080514063) (lf 123158724870216) (lf 2080514063) (lf 2080514063)) (node (lf 105564995944592) (lf 14161362986) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085573265) (lf 6789194542823244169252) (lf 123709085573265) (lf 123709085573265)) (lf 16712130791)) (node (node (lf 117108257235077) (lf 9150449850652492824628) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953558581) (lf 15973736558) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101272217) (lf 8560145027595900534826) (lf 15101272217) (lf 15101272217)) (lf 3326221)) (node (node (lf 106113677910169) (lf 1004407179635572744) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523341879) (lf 7010528436916257636364) (lf 8523341879) (lf 8523341879)) (lf 1990885) (lf 3514795))) (node (node (node (lf 40133852274697) (lf 98966650126366) (lf 40133852274697) (lf 40133852274697)) (node (lf 7315234829) (lf 129756533358700) (lf 7315234829) (lf 7315234829)) (node (lf 13893197963) (lf 828753601639153702) (lf 13893197963) (lf 13893197963)) (lf 8523735119)) (node (node (lf 1187857) (lf 123159530176596) (lf 1187857) (lf 1187857)) (node (lf 3557187605) (lf 14966718512) (lf 3557187605) (lf 3557187605)) (node (lf 102762974726248130400632900) (lf 101166076067876) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 13872496542763149099064)) (node (node (lf 10671546515) (lf 7822284278442500816950) (lf 10671546515) (lf 10671546515)) (node (lf 8120705081) (lf 6125057697579801018376) (lf 8120705081) (lf 8120705081)) (node (lf 1810587) (lf 8560118009296671146032) (lf 1810587) (lf 1810587)) (lf 3490079)) (node (node (lf 3557138469) (lf 1004392886252634124) (lf 3557138469) (lf 3557138469)) (node (lf 106115691323553) (lf 127552744914956) (lf 106115691323553) (lf 106115691323553)) (lf 16443580645) (lf 3449251))) (node (node (node (lf 1006739467) (lf 123156845821996) (lf 1006739467) (lf 1006739467)) (node (lf 3288686631) (lf 950367284521107492) (lf 3288686631) (lf 3288686631)) (node (lf 130306960629901) (lf 1062946279820984368) (lf 130306960629901) (lf 130306960629901)) (lf 66528306045013)) (node (node (lf 114910844559503) (lf 7527082316872943042590) (lf 114910844559503) (lf 114910844559503)) (node (lf 134702591025317) (lf 1071972722139840568) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038938879508502) (lf 8560081975002093977638) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16980599019)) (node (node (lf 101715631349911) (lf 9150539929242110165056) (lf 101715631349911) (lf 101715631349911)) (node (lf 1116994424628740248) (lf 8560081958509419560968) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 8389369941) (lf 134152230699056) (lf 8389369941) (lf 8389369941)) (lf 3309885)) (node (node (lf 126456052375686) (lf 14161117196) (lf 126456052375686) (lf 126456052375686)) (node (lf 125908377247941) (lf 114358739402766) (lf 125908377247941) (lf 125908377247941)) (lf 15638257863) (lf 98965710602256)))) (node (node (node (node (lf 4630618117) (lf 112159850332176) (lf 4630618117) (lf 4630618117)) (node (lf 7046897673) (lf 1071979316391034894) (lf 7046897673) (lf 7046897673)) (node (lf 44535120437257) (lf 93468420816916) (lf 44535120437257) (lf 44535120437257)) (lf 16846266603)) (node (node (lf 112711552835723) (lf 139650191573046) (lf 112711552835723) (lf 112711552835723)) (node (lf 11142328850567661961254) (lf 1044957720237375526) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 44535523155985) (lf 7674593222366639472676) (lf 44535523155985) (lf 44535523155985)) (lf 9298276040563618513108)) (node (node (lf 12013723795) (lf 9150593953745941037086) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 1062977069569114216) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288969) (lf 8560081977201117233194) (lf 6510288969) (lf 6510288969)) (lf 1148555360443678942)) (node (node (lf 10551960982613777399822) (lf 122606285029384) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592311) (lf 1098966279404814348) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348688) (lf 130854635290686) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391829))) (node (node (node (lf 4765048839) (lf 139648178307096) (lf 4765048839) (lf 4765048839)) (node (lf 3020251149) (lf 122606553661476) (lf 3020251149) (lf 3020251149)) (node (lf 7969930299079227113608) (lf 792723705108496420) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 130307900154029)) (node (node (lf 87420906365067) (lf 113263388508236) (lf 87420906365067) (lf 87420906365067)) (node (lf 11289920813158069854226) (lf 1004403883784994864) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 123709085524113) (lf 8707655926492527198244) (lf 123709085524113) (lf 123709085524113)) (lf 17114783975)) (node (node (lf 954846693886673028) (lf 8265060178308352278580) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362543159) (lf 5460875831733246869512) (lf 4362543159) (lf 4362543159)) (node (lf 761931) (lf 7674728333653995716650) (lf 761931) (lf 761931)) (lf 3178773)) (node (node (lf 123708011454623) (lf 1044957718224109576) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200686117047) (lf 8560081960708442816524) (lf 140200686117047) (lf 140200686117047)) (lf 133056612319460) (lf 3178861))) (node (node (node (lf 110510650499207) (lf 113260301500446) (lf 110510650499207) (lf 110510650499207)) (node (lf 95119232770189) (lf 1728672) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 828755800662409258) (lf 44535388872717) (lf 44535388872717)) (lf 131407344877774)) (node (node (lf 26939175837705) (lf 1835104) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825639445) (lf 1044951123972915250) (lf 3825639445) (lf 3825639445)) (node (lf 9003002018649834406084) (lf 8707908128071660404772) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 136904835801273)) (node (node (lf 12282159239) (lf 9298077847537477845046) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719541) (lf 90169080578056) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728715) (lf 104465416306736) (lf 1728715) (lf 1728715)) (lf 3326245)) (node (node (lf 98967590576260) (lf 1004399483322499084) (lf 98967590576260) (lf 98967590576260)) (node (lf 106115624272032) (lf 8707529813608332689422) (lf 106115624272032) (lf 106115624272032)) (lf 15906676933) (lf 3416479))) (node (node (node (lf 10403029131) (lf 109963242962996) (lf 10403029131) (lf 10403029131)) (node (lf 4228259879) (lf 1062972118612672548) (lf 4228259879) (lf 4228259879)) (node (lf 8707854109071898132620) (lf 1098976176351641650) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 112434676543674628493180980)) (node (node (lf 97317584773261) (lf 9297969747952281223198) (lf 97317584773261) (lf 97317584773261)) (node (lf 1098979476296319140) (lf 14966784056) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 2023641) (lf 7674647266661679644710) (lf 2023641) (lf 2023641)) (lf 2072701)) (node (node (lf 119307817394325) (lf 9298276011418640646208) (lf 119307817394325) (lf 119307817394325)) (node (lf 1007667) (lf 101164197019656) (lf 1007667) (lf 1007667)) (node (lf 16980386013) (lf 7674701316454277955634) (lf 16980386013) (lf 16980386013)) (lf 3522881)) (node (node (lf 7046750245) (lf 122606285078542) (lf 7046750245) (lf 7046750245)) (node (lf 954875284611965060) (lf 792721505279934484) (lf 954875284611965060) (lf 954875284611965060)) (lf 16577781927) (lf 112159850332176))))) (node (node (node (node (node (lf 1106053) (lf 138548129792016) (lf 1106053) (lf 1106053)) (node (lf 7046897703) (lf 1004396184921784334) (lf 7046897703) (lf 7046897703)) (node (lf 5302198343) (lf 1098966279941685268) (lf 5302198343) (lf 5302198343)) (lf 136904835915977)) (node (node (lf 11476885643) (lf 136351522422836) (lf 11476885643) (lf 11476885643)) (node (lf 7449485327) (lf 1004396186532397094) (lf 7449485327) (lf 7449485327)) (node (lf 100949364644900102929465358) (lf 1098979474886524984) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104664576213)) (node (node (lf 114910844559497) (lf 9371765731446508404766) (lf 114910844559497) (lf 114910844559497)) (node (lf 31339772796967) (lf 14966833214) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827015) (lf 101166210285606) (lf 1827015) (lf 1827015)) (lf 139105000128748)) (node (node (lf 7969822190145161576596) (lf 9298113888429124780108) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1024065) (lf 129751499767816) (lf 1024065) (lf 1024065)) (node (lf 794719) (lf 127555295051826) (lf 794719) (lf 794719)) (lf 3293511))) (node (node (node (lf 11074084997) (lf 86871619387416) (lf 11074084997) (lf 11074084997)) (node (lf 128654404575370) (lf 950349691261059092) (lf 128654404575370) (lf 128654404575370)) (node (lf 99135754527527676485877768) (lf 6789203541226405904404) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040943787)) (node (node (lf 774698310208405636) (lf 1572928) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362477585) (lf 14966636582) (lf 4362477585) (lf 4362477585)) (node (lf 44535388905489) (lf 6567806592340562624548) (lf 44535388905489) (lf 44535388905489)) (lf 9298276040562678857908)) (node (node (lf 10182981044251920580612) (lf 139648580960286) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7010591510958326464662) (lf 15570985064) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901657) (lf 7674647268860702900266) (lf 8120901657) (lf 8120901657)) (lf 3162371)) (node (node (lf 105014166282383) (lf 1004396184519131144) (lf 105014166282383) (lf 105014166282383)) (node (lf 516151) (lf 6789140486433576091660) (lf 516151) (lf 516151)) (node (lf 8302034753247350751392) (lf 130855037943876) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3391835))) (node (node (node (lf 10134610055) (lf 9297969744653746339864) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416805) (lf 122607358967856) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663051) (lf 1044925284241702948) (lf 1663051) (lf 1663051)) (lf 1135037413930598604)) (node (node (lf 113810124955787) (lf 138552156323916) (lf 113810124955787) (lf 113810124955787)) (node (lf 1089971177462849682) (lf 1044957720908464176) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1008921229187940496) (lf 8707664933691781955620) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 66528440295481)) (node (node (lf 2080579607) (lf 116560312827956) (lf 2080579607) (lf 2080579607)) (node (lf 66524279136281) (lf 765699906710355976) (lf 66524279136281) (lf 66524279136281)) (node (lf 614427) (lf 8707908131370195288106) (lf 614427) (lf 614427)) (lf 3424537)) (node (node (lf 864779649745617040) (lf 1098994316682887176) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1144019871287656606) (lf 97865930522636) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 7852630117) (lf 3178869))) (node (node (node (lf 110511187435657) (lf 138549069316126) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739076749) (lf 950356289404665892) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323595) (lf 1098971778305130538) (lf 130306155323595) (lf 130306155323595)) (lf 16443662515)) (node (node (lf 88520417992845) (lf 2064508) (lf 88520417992845) (lf 88520417992845)) (node (lf 7852171285) (lf 1004407182856798264) (lf 7852171285) (lf 7852171285)) (node (lf 729159) (lf 6567806593440074252326) (lf 729159) (lf 729159)) (lf 1121531562716496056)) (node (node (lf 10330573028832560988180) (lf 136351656640566) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 136901614297241) (lf 91268592222216) (lf 136901614297241) (lf 136901614297241)) (node (lf 2056347) (lf 8560226095687728234544) (lf 2056347) (lf 2056347)) (lf 3408183)) (node (node (lf 1368103) (lf 950373879980359692) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 7010555459613533536270) (lf 46734412161093) (lf 46734412161093)) (lf 9003074085041038983332) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 9150296708473952649232) (lf 1204359) (lf 1204359)) (node (lf 7046832165) (lf 1004403881503293454) (lf 7046832165) (lf 7046832165)) (node (lf 13490512007) (lf 6789140490831622602772) (lf 13490512007) (lf 13490512007)) (lf 128108541542600)) (node (node (lf 42334217707533) (lf 112162400469046) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228210703) (lf 1004400584578973734) (lf 4228210703) (lf 4228210703)) (node (lf 8781650092566125297862) (lf 13959954512) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139104933028021)) (node (node (lf 7674638256168252850312) (lf 9371810767442782191646) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 93696104730989123407855654) (lf 1071972722945146948) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1630359) (lf 8560226090190170095654) (lf 1630359) (lf 1630359)) (lf 139104597410012)) (node (node (lf 253979) (lf 9298276022413756923988) (lf 253979) (lf 253979)) (node (lf 8389140533) (lf 6493920523659648335884) (lf 8389140533) (lf 8389140533)) (node (lf 1843423) (lf 107764488110136) (lf 1843423) (lf 1843423)) (lf 3539273))) (node (node (node (lf 13221601413) (lf 109961363914776) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 950367283447365652) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035269) (lf 101165002326036) (lf 128107132035269) (lf 128107132035269)) (lf 1941613)) (node (node (lf 918828891447050372) (lf 112163608428616) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879678096) (lf 1044957720505810986) (lf 11879678096) (lf 11879678096)) (node (lf 123709085573325) (lf 8707628904894762926116) (lf 123709085573325) (lf 123709085573325)) (lf 8523800631)) (node (node (lf 117108257235091) (lf 8264961099116549947444) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651826838) (lf 15839420524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368537) (lf 8707691958588081111082) (lf 14564368537) (lf 14564368537)) (lf 3547567)) (node (node (lf 8191210140627843072142) (lf 950360685572194312) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1040447) (lf 8560036924712169029644) (lf 1040447) (lf 1040447)) (node (lf 1594336947366314084) (lf 134155988795496) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3440993))) (node (node (node (lf 7305658333200028598407) (lf 9150485864056349065240) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3020201997) (lf 116011631378500) (lf 3020201997) (lf 3020201997)) (node (lf 15772262603) (lf 765703206855852070) (lf 15772262603) (lf 15772262603)) (lf 9298226494919463764140)) (node (node (lf 927828394321764490) (lf 1687630) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825639475) (lf 1071979318672736304) (lf 3825639475) (lf 3825639475)) (node (lf 1728659) (lf 8560118002699601379364) (lf 1728659) (lf 1728659)) (lf 13872496543863466033208)) (node (node (lf 10671562903) (lf 136351522422836) (lf 10671562903) (lf 10671562903)) (node (lf 8120639541) (lf 1044923083607834632) (lf 8120639541) (lf 8120639541)) (node (lf 1810643) (lf 134151828045866) (lf 1810643) (lf 1810643)) (lf 3408159)) (node (node (lf 8265006124671624741008) (lf 950340894631034892) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1441187619047669808) (lf 8707745985290935238668) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7852564517) (lf 3375481))) (node (node (node (lf 900803498022609030) (lf 105564659515436) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1062946280693907596) (lf 1004403882979688484) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912724033677) (lf 855780696961564720) (lf 114912724033677) (lf 114912724033677)) (lf 2007157)) (node (node (lf 97316511015049) (lf 139654889193596) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702322573477) (lf 1044957721445335096) (lf 134702322573477) (lf 134702322573477)) (node (lf 974919) (lf 6789194543922755797030) (lf 974919) (lf 974919)) (lf 1040507)) (node (node (lf 88520954929301) (lf 9298077853035035983936) (lf 88520954929301) (lf 88520954929301)) (node (lf 136902151184537) (lf 93467615510536) (lf 136902151184537) (lf 136902151184537)) (node (lf 6510321741) (lf 9003074054247129382960) (lf 6510321741) (lf 6510321741)) (lf 3211577)) (node (node (lf 15436529831) (lf 1062972117002059788) (lf 15436529831) (lf 15436529831)) (node (lf 117111747322053) (lf 8707691943194918322190) (lf 117111747322053) (lf 117111747322053)) (lf 6912794663) (lf 83572547584016)))) (node (node (node (node (lf 4630585349) (lf 105562780467216) (lf 4630585349) (lf 4630585349)) (node (lf 3825606665) (lf 1044951121556996110) (lf 3825606665) (lf 3825606665)) (node (lf 1035941177416278150) (lf 7010510426915794632724) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 7449976939)) (node (node (lf 9887797121270329483268) (lf 1490998) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7449600039) (lf 1004407181648838694) (lf 7449600039) (lf 7449600039)) (node (lf 1712209) (lf 6494001601647080685604) (lf 1712209) (lf 1712209)) (lf 139104664461525)) (node (node (lf 10134659219) (lf 9298077834343338311710) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 1062965524495695952) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385289) (lf 134151559610406) (lf 5973385289) (lf 5973385289)) (lf 14093884494345342271550)) (node (node (lf 1302559) (lf 1004380791356112904) (lf 1302559) (lf 1302559)) (node (lf 532543) (lf 765699906978791436) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 130854232637496) (lf 1843297) (lf 1843297)) (lf 3440975))) (node (node (node (lf 7231862348606289805445) (lf 1245208) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3020251173) (lf 1098994317488193556) (lf 3020251173) (lf 3020251173)) (node (lf 128107668971721) (lf 9003056024455457079316) (lf 128107668971721) (lf 128107668971721)) (lf 110016824868412175078228012)) (node (node (lf 43432789811215) (lf 1638472) (lf 43432789811215) (lf 43432789811215)) (node (lf 1466419) (lf 14966669354) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 7010555471708161441828) (lf 123709085556937) (lf 123709085556937)) (lf 16712130743)) (node (node (lf 117110136316053) (lf 9298023803242437673012) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825655861) (lf 16376291444) (lf 3825655861) (lf 3825655861)) (node (lf 16711885001) (lf 8707718980185845383210) (lf 16711885001) (lf 16711885001)) (lf 3375377)) (node (node (lf 123705863954585) (lf 950367282642059272) (lf 123705863954585) (lf 123705863954585)) (node (lf 69823216672799) (lf 8707628891700623392780) (lf 69823216672799) (lf 69823216672799)) (lf 1925351) (lf 3539297))) (node (node (node (lf 4899086345) (lf 100066161770526) (lf 4899086345) (lf 4899086345)) (node (lf 97318390292645) (lf 129757338665068) (lf 97318390292645) (lf 97318390292645)) (node (lf 1053955576194228362) (lf 11141382182) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 140203773485263)) (node (node (lf 26939175854093) (lf 1736788) (lf 26939175854093) (lf 26939175854093)) (node (lf 7852171315) (lf 950360688390766642) (lf 7852171315) (lf 7852171315)) (node (lf 102762089264516544363790356) (lf 8707718976887310499876) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 136905775554793)) (node (node (lf 12282159251) (lf 9150449851752004452406) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023577) (lf 6493992579054663139336) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827019) (lf 101166881374256) (lf 1827019) (lf 1827019)) (lf 3522847)) (node (node (lf 10773348927599370608644) (lf 950350790235832332) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 106115288670369) (lf 9003074034455920082956) (lf 106115288670369) (lf 106115288670369)) (lf 15638241477) (lf 3506553))) (node (node (node (lf 2885787659) (lf 1409068) (lf 2885787659) (lf 2885787659)) (node (lf 4228259883) (lf 1044951123033391140) (lf 4228259883) (lf 4228259883)) (node (lf 8707854109071898132676) (lf 11812470832) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 66528305913909)) (node (node (lf 88520417976457) (lf 7600869293167915466782) (lf 88520417976457) (lf 88520417976457)) (node (lf 134702591025301) (lf 1071979319209607224) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777875) (lf 9002803832771928522790) (lf 1777875) (lf 1777875)) (lf 17114816755)) (node (node (lf 101715094462601) (lf 9298113881832055013440) (lf 101715094462601) (lf 101715094462601)) (node (lf 516147) (lf 8707655911099364409352) (lf 516147) (lf 516147)) (node (lf 8389369933) (lf 8707691962986127622194) (lf 8389369933) (lf 8389369933)) (lf 3375425)) (node (node (lf 3288653861) (lf 14966423564) (lf 3288653861) (lf 3288653861)) (node (lf 117111747289221) (lf 134149948997646) (lf 117111747289221) (lf 117111747289221)) (lf 15638257831) (lf 100065222246416)))) (node (node (node (node (lf 2483200005) (lf 113259361976336) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 1098994317085540366) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 7010555462912068419604) (lf 57729259970569) (lf 57729259970569)) (lf 15906726091)) (node (node (lf 95117487743109) (lf 109964048269376) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450033) (lf 1062965521677123622) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 8560036937906308562980) (lf 53331750412361) (lf 53331750412361)) (lf 9298276040563618513076)) (node (node (lf 7748434236364146507923) (lf 9298167906335885885470) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 1062977070374420584) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120967257) (lf 8707655929791062081578) (lf 8120967257) (lf 8120967257)) (lf 1148555360443547838)) (node (node (lf 10551960982613777367054) (lf 950349690455752712) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356211743) (lf 10738565132) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401457315920) (lf 134153170223166) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473749))) (node (node (node (lf 9597689991) (lf 7379409281792660979736) (lf 9597689991) (lf 9597689991)) (node (lf 7315234859) (lf 116009618112550) (lf 7315234859) (lf 7315234859)) (node (lf 8560226109437932765320) (lf 801730904363253796) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139104127590605)) (node (node (lf 113809185431691) (lf 116561923440716) (lf 113809185431691) (lf 113809185431691)) (node (lf 100617462112403) (lf 950363986791481392) (lf 100617462112403) (lf 100617462112403)) (node (lf 1008921229322191048) (lf 9002803831672416895012) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17114783927)) (node (node (lf 954862087250813074) (lf 112162266251316) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35737953558553) (lf 7231763262812585050120) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007709) (lf 8560172049193664806954) (lf 1007709) (lf 1007709)) (lf 3277077)) (node (node (lf 106113677861009) (lf 1062965519663857672) (lf 106113677861009) (lf 106113677861009)) (node (lf 140200686117023) (lf 8707655913298387664908) (lf 140200686117023) (lf 140200686117023)) (lf 1876069) (lf 3244397))) (node (node (node (lf 110511187370119) (lf 116558836432926) (lf 110511187370119) (lf 110511187370119)) (node (lf 130303739125925) (lf 1826976) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 882798996190953514) (lf 59928820162573) (lf 59928820162573)) (lf 139654017663182)) (node (node (lf 44533509398541) (lf 136354475212896) (lf 44533509398541) (lf 44533509398541)) (node (lf 7852204085) (lf 1062965522482430002) (lf 7852204085) (lf 7852204085)) (node (lf 8117540287063797563540) (lf 127554355527716) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1121531563521933528)) (node (node (lf 6715326495144419672198) (lf 9150512902146787754038) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107974297) (lf 6494001586253917896712) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056403) (lf 7674728336952530599984) (lf 2056403) (lf 2056403)) (lf 3457327)) (node (node (lf 125356406571173) (lf 950357387305697292) (lf 125356406571173) (lf 125356406571173)) (node (lf 106115624206496) (lf 792721504877281294) (lf 106115624206496) (lf 106115624206496)) (lf 15906676901) (lf 3359103))) (node (node (node (lf 11476770955) (lf 112162266251316) (lf 11476770955) (lf 11476770955)) (node (lf 3288653839) (lf 1071972720797663268) (lf 3288653839) (lf 3288653839)) (node (lf 8707854107422429315212) (lf 11946688562) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 112434676557187076642734132)) (node (node (lf 114909770817677) (lf 7084369466302363254814) (lf 114909770817677) (lf 114909770817677)) (node (lf 1098979476296319124) (lf 1044951124778221630) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1777815) (lf 8560090982201348735014) (lf 1777815) (lf 1777815)) (lf 8389566573)) (node (node (lf 101715094446217) (lf 112163608428616) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228276267) (lf 104462731952136) (lf 4228276267) (lf 4228276267)) (node (lf 14832804045) (lf 8560145031993947045938) (lf 14832804045) (lf 14832804045)) (lf 3547567)) (node (node (lf 3825606695) (lf 950349690858405902) (lf 3825606695) (lf 3825606695)) (node (lf 1026932878649892996) (lf 801728704534691860) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15503777959) (lf 113259361976336))))) (node (node (node (node (node (lf 1138821) (lf 139647641436176) (lf 1138821) (lf 1138821)) (node (lf 7046750217) (lf 1004399483456716814) (lf 7046750217) (lf 7046750217)) (node (lf 12027736546106405347334) (lf 10738630676) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 136904835899593)) (node (node (lf 13624500363) (lf 138550545711156) (lf 13624500363) (lf 13624500363)) (node (lf 4228210727) (lf 950356289538883622) (lf 4228210727) (lf 4228210727)) (node (lf 100949364644899552838074382) (lf 12349341752) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 139104664576181)) (node (node (lf 114910844690577) (lf 7379562407478526738462) (lf 114910844690577) (lf 114910844690577)) (node (lf 34638441930791) (lf 950373883738456132) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023647) (lf 104464745218086) (lf 2023647) (lf 2023647)) (lf 139105000128732)) (node (node (lf 7969822186296669536392) (lf 123158993305676) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 434221) (lf 134149546344456) (lf 434221) (lf 434221)) (node (lf 778319) (lf 134152364916786) (lf 778319) (lf 778319)) (lf 3408201))) (node (node (node (lf 13221568645) (lf 98966247473176) (lf 13221568645) (lf 13221568645)) (node (lf 128654404575370) (lf 950350790772703252) (lf 128654404575370) (lf 128654404575370)) (node (lf 128106595147973) (lf 9002812830075578630164) (lf 128106595147973) (lf 128106595147973)) (lf 16846250155)) (node (node (lf 918813498284261508) (lf 136352327729216) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4362477585) (lf 1004399485335765034) (lf 4362477585) (lf 4362477585)) (node (lf 53331750395921) (lf 6789167521225479897124) (lf 53331750395921) (lf 53331750395921)) (lf 2023543)) (node (node (lf 10182981059645083369476) (lf 98967589650476) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651925158) (lf 15571083368) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 8560090984400371990570) (lf 15101272277) (lf 15101272277)) (lf 3227907)) (node (node (lf 8191075032088930599054) (lf 950356287525617672) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228309023) (lf 8560027917512914272268) (lf 4228309023) (lf 4228309023)) (node (lf 1013431976714764448) (lf 129756331606096) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3318163))) (node (node (node (lf 11208351879) (lf 7084369463003828371480) (lf 11208351879) (lf 11208351879)) (node (lf 3288702989) (lf 116010826072120) (lf 3288702989) (lf 3288702989)) (node (lf 5302231115) (lf 1062939682751217700) (lf 5302231115) (lf 5302231115)) (lf 1135037413930598572)) (node (node (lf 113810124955783) (lf 139651667968076) (lf 113810124955783) (lf 113810124955783)) (node (lf 133052988022930) (lf 1062965522348212272) (lf 133052988022930) (lf 133052988022930)) (node (lf 696403) (lf 9002812838871671652388) (lf 696403) (lf 696403)) (lf 66528306077753)) (node (node (lf 3691192343) (lf 123157382692916) (lf 3691192343) (lf 3691192343)) (node (lf 35737953542169) (lf 792721504474628104) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007643) (lf 127554758180906) (lf 1007643) (lf 1007643)) (lf 3490073)) (node (node (lf 1008894837821472912) (lf 14161084424) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 139650796011678) (lf 8707691942095406694412) (lf 139650796011678) (lf 139650796011678)) (lf 7315693637) (lf 3277173))) (node (node (node (lf 684626317392527492) (lf 139648580960286) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 792728653582860428) (lf 1004399484933111844) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082829) (lf 11409817642) (lf 114912724082829) (lf 114912724082829)) (lf 16577880243)) (node (node (lf 97316511015053) (lf 2080894) (lf 97316511015053) (lf 97316511015053)) (node (lf 101716973740197) (lf 950367285863284792) (lf 101716973740197) (lf 101716973740197)) (node (lf 974937) (lf 7010528451209908797478) (lf 974937) (lf 974937)) (lf 1121530463204868280)) (node (node (lf 84628054252196339615170568) (lf 138550679928886) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115288703129) (lf 7231889363602151653384) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224371956932425629850) (lf 114361021104176) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3424567)) (node (node (lf 450599) (lf 1044951121422778380) (lf 450599) (lf 450599)) (node (lf 11953940561512800755716) (lf 96766553096206) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1892455) (lf 3506559)))) (node (node (node (node (lf 1204363) (lf 98965710602256) (lf 1204363) (lf 1204363)) (node (lf 3825508361) (lf 950363984509779982) (lf 3825508361) (lf 3825508361)) (node (lf 15503843527) (lf 9002749779680795328532) (lf 15503843527) (lf 15503843527)) (lf 136355080093896)) (node (node (lf 9887652990688889487364) (lf 113261912113206) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449600043) (lf 950360687585460262) (lf 7449600043) (lf 7449600043)) (node (lf 8191291231262545068174) (lf 15570567272) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 136905641205973)) (node (node (lf 7674638256168252833928) (lf 109961766567966) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 93696104730989123407855638) (lf 1098994320709419076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023575) (lf 114360350015526) (lf 2023575) (lf 2023575)) (lf 2089087)) (node (node (lf 10671579283) (lf 950336496316022792) (lf 10671579283) (lf 10671579283)) (node (lf 1423205656265392172) (lf 8707529812508821061644) (lf 1423205656265392172) (lf 1423205656265392172)) (node (lf 1827023) (lf 114361557975096) (lf 1827023) (lf 1827023)) (lf 3375437))) (node (node (node (lf 11074183301) (lf 112160387203096) (lf 11074183301) (lf 11074183301)) (node (lf 3288703019) (lf 1044951121959649300) (lf 3288703019) (lf 3288703019)) (node (lf 114912455598217) (lf 104463537258516) (lf 114912455598217) (lf 114912455598217)) (lf 68726792233005)) (node (node (lf 918828891648401540) (lf 113263120072776) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105564995944592) (lf 1062972119015325738) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085573321) (lf 93469494558756) (lf 123709085573321) (lf 123709085573321)) (lf 16712130803)) (node (node (lf 117110136283283) (lf 100067638165556) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 15839518828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272265) (lf 101166478721066) (lf 15101272265) (lf 15101272265)) (lf 3244301)) (node (node (lf 8191210140077751713934) (lf 1004403881100640264) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 6494019602851450667020) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 134156257230956) (lf 1892581) (lf 1892581)) (lf 3473761))) (node (node (node (lf 1122313) (lf 138548666662936) (lf 1122313) (lf 1122313)) (node (lf 7315234853) (lf 127557510103144) (lf 7315234853) (lf 7315234853)) (node (lf 13758980235) (lf 792724804620124198) (lf 13758980235) (lf 13758980235)) (lf 1135037413527748780)) (node (node (lf 927828394321764486) (lf 136353267253326) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 31339638579237) (lf 1098994319367241776) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 8707691955289546227748) (lf 1744981) (lf 1744981)) (lf 113643491687329514818043960)) (node (node (lf 10268893319) (lf 9298276004821570879540) (lf 10268893319) (lf 10268893319)) (node (lf 66524279119897) (lf 1062937482117349384) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810635) (lf 8707664940288851722288) (lf 1810635) (lf 1810635)) (lf 3440927)) (node (node (lf 1008911880453030032) (lf 116009215295500) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 106115691389105) (lf 107761535320076) (lf 106115691389105) (lf 106115691389105)) (lf 6778560549) (lf 3408249))) (node (node (node (lf 900803498022609028) (lf 112161729380396) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1062944631225090188) (lf 950363985986175012) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323533) (lf 936845490254381104) (lf 130306155323533) (lf 130306155323533)) (lf 68727597867093)) (node (node (lf 114908697059465) (lf 9371720695450234617886) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322573461) (lf 1062965522885083192) (lf 134702322573461) (lf 134702322573461)) (node (lf 581655) (lf 7010555472807673069606) (lf 581655) (lf 581655)) (lf 17114833147)) (node (node (lf 101715094462613) (lf 113262583201856) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845495992472) (lf 7231916385199915925512) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8389402717) (lf 129754184122416) (lf 8389402717) (lf 8389402717)) (lf 3391803)) (node (node (lf 15436406918) (lf 1071972719187050508) (lf 15436406918) (lf 15436406918)) (node (lf 125908377215173) (lf 101164599672846) (lf 125908377215173) (lf 125908377215173)) (lf 16040927463) (lf 9150269686876188377104)))) (node (node (node (node (lf 1409392645) (lf 109960827043856) (lf 1409392645) (lf 1409392645)) (node (lf 7046897713) (lf 1044957718626762766) (lf 7046897713) (lf 7046897713)) (node (lf 1646665) (lf 8560036929110215540756) (lf 1646665) (lf 1646665)) (lf 7315742763)) (node (node (lf 95117487743115) (lf 136351656640566) (lf 95117487743115) (lf 95117487743115)) (node (lf 7449403407) (lf 950367284655325222) (lf 7449403407) (lf 7449403407)) (node (lf 44535523156041) (lf 6567788577942053109796) (lf 44535523156041) (lf 44535523156041)) (lf 139104664461493)) (node (node (lf 10403094675) (lf 9150512888952648220702) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 14161674320) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901717) (lf 6567833617236861780010) (lf 8120901717) (lf 8120901717)) (lf 140204578889919)) (node (node (lf 10551960965571011592206) (lf 950340894362599432) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 828750301762093068) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 134152767569976) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457359))) (node (node (node (lf 1006706695) (lf 136349643374616) (lf 1006706695) (lf 1006706695)) (node (lf 24741897609229) (lf 14161182740) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035209) (lf 130851816718356) (lf 128107132035209) (lf 128107132035209)) (lf 139104127639757)) (node (node (lf 5301739535) (lf 138551887888456) (lf 5301739535) (lf 5301739535)) (node (lf 3691421747) (lf 950357389721616432) (lf 3691421747) (lf 3691421747)) (node (lf 114912724066449) (lf 7231916400593078714404) (lf 114912724066449) (lf 114912724066449)) (lf 17114783987)) (node (node (lf 117110136283269) (lf 109963242962996) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772813337) (lf 16376389748) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564270233) (lf 9002866885365735079978) (lf 14564270233) (lf 14564270233)) (lf 3440913)) (node (node (lf 106113677910161) (lf 1004417075240370184) (lf 106113677910161) (lf 106113677910161)) (node (lf 8523341855) (lf 93467883945996) (lf 8523341855) (lf 8523341855)) (lf 1990887) (lf 3162467))) (node (node (node (lf 4899151881) (lf 109961766567966) (lf 4899151881) (lf 4899151881)) (node (lf 97318390292621) (lf 130856850292846) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 792727003643379754) (lf 1679437) (lf 1679437)) (lf 140203773452495)) (node (node (lf 44531361898509) (lf 136353669906516) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987412501) (lf 950367285460631602) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632852) (lf 104464611000356) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905641238745)) (node (node (lf 10671546503) (lf 9298059833138968330294) (lf 10671546503) (lf 10671546503)) (node (lf 8120639513) (lf 8560027915313891016712) (lf 8120639513) (lf 8120639513)) (node (lf 2056415) (lf 8707718983484380266544) (lf 2056415) (lf 2056415)) (lf 3227941)) (node (node (lf 99517413499013) (lf 1004393985764278284) (lf 99517413499013) (lf 99517413499013)) (node (lf 869299194036617376) (lf 129751768203276) (lf 869299194036617376) (lf 869299194036617376)) (lf 15638241445) (lf 3187075))) (node (node (node (lf 2885804043) (lf 100067638165556) (lf 2885804043) (lf 2885804043)) (node (lf 3288686607) (lf 1044957720103157796) (lf 3288686607) (lf 3288686607)) (node (lf 8117504253868195217548) (lf 828760198708920370) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727329169461)) (node (node (lf 97316510998665) (lf 8264952079822667284510) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702322458773) (lf 1098994319904112696) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827033) (lf 96768163708966) (lf 1827033) (lf 1827033)) (lf 17114816747)) (node (node (lf 88520954912905) (lf 9371900858127027437632) (lf 88520954912905) (lf 88520954912905)) (node (lf 516139) (lf 96766150443016) (lf 516139) (lf 516139)) (node (lf 15101305045) (lf 9002839868166017318962) (lf 15101305045) (lf 15101305045)) (lf 3440961)) (node (node (lf 3825524773) (lf 950340894765252622) (lf 3825524773) (lf 3825524773)) (node (lf 125908377182341) (lf 738678309751390228) (lf 125908377182341) (lf 125908377182341)) (lf 16040911047) (lf 105562780467216)))) (node (node (node (node (lf 4630683653) (lf 9150512881256066826256) (lf 4630683653) (lf 4630683653)) (node (lf 368683) (lf 14161133582) (lf 368683) (lf 368683)) (node (lf 57729796874249) (lf 8560081965106489327636) (lf 57729796874249) (lf 57729796874249)) (lf 15906726059)) (node (node (lf 112709673787525) (lf 112163071557696) (lf 112709673787525) (lf 112709673787525)) (node (lf 401453) (lf 1071979318001647654) (lf 401453) (lf 401453)) (node (lf 44535523123217) (lf 9002758795676143108132) (lf 44535523123217) (lf 44535523123217)) (lf 9298276040563618382004)) (node (node (lf 1220629) (lf 9371954882630858309662) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 1071984268823871592) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288921) (lf 96768432144426) (lf 6510288921) (lf 6510288921)) (lf 1148555359906676926)) (node (node (lf 86441664369572064459407374) (lf 1004392885984198664) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592287) (lf 6272631652368769122316) (lf 4362592287) (lf 4362592287)) (node (lf 123709890896033) (lf 114362363281476) (lf 123709890896033) (lf 123709890896033)) (lf 3359063))) (node (node (node (lf 10134560903) (lf 8264852997332330070040) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964941) (lf 122606687879206) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262138234951729288) (lf 828752502127525924) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104127590573)) (node (node (lf 87420906365063) (lf 123158993305676) (lf 87420906365063) (lf 87420906365063)) (node (lf 133602945179827) (lf 1004407182319927344) (lf 133602945179827) (lf 133602945179827)) (node (lf 941365585509941392) (lf 96768029491236) (lf 941365585509941392) (lf 941365585509941392)) (lf 16577781943)) (node (node (lf 954862087049461892) (lf 113261777895476) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023607) (lf 9002650693891923230728) (lf 66524816023607) (lf 66524816023607)) (node (lf 761883) (lf 107763548586026) (lf 761883) (lf 761883)) (lf 3293461)) (node (node (lf 123705863905425) (lf 1062972116733624328) (lf 123705863905425) (lf 123705863905425)) (node (lf 140200551833759) (lf 9002803818478277361676) (lf 140200551833759) (lf 140200551833759)) (lf 7315726437) (lf 3342701))) (node (node (node (lf 84122371432581) (lf 123155906297886) (lf 84122371432581) (lf 84122371432581)) (node (lf 130303739125901) (lf 950350791846445092) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 936842191719497770) (lf 59928551661581) (lf 59928551661581)) (lf 139654017630414)) (node (node (lf 10035389090457605750796) (lf 138553498501216) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 31339638464533) (lf 1071972721737187378) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406036) (lf 129753378816036) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1121531563521933496)) (node (node (lf 1253401) (lf 9150593966940080570422) (lf 1253401) (lf 1253401)) (node (lf 136901614297269) (lf 7674593206973476683784) (lf 136901614297269) (lf 136901614297269)) (node (lf 1728667) (lf 8560172052492199690288) (lf 1728667) (lf 1728667)) (lf 3162419)) (node (node (lf 125355869642884) (lf 950360685840629772) (lf 125355869642884) (lf 125355869642884)) (node (lf 869299194036617376) (lf 828750301896310798) (lf 869299194036617376) (lf 869299194036617376)) (lf 16443547845) (lf 3383707))) (node (node (node (lf 13624254603) (lf 116560312827956) (lf 13624254603) (lf 13624254603)) (node (lf 7449485351) (lf 1071979317867429924) (lf 7449485351) (lf 7449485351)) (node (lf 8707854109071898083468) (lf 855785095008075832) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104933028083)) (node (node (lf 114910844559501) (lf 8264961087021922041886) (lf 114910844559501) (lf 114910844559501)) (node (lf 1098977826827436180) (lf 1044957721847988286) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728711) (lf 97867675353126) (lf 1728711) (lf 1728711)) (lf 139105067245805)) (node (node (lf 101715631349897) (lf 113263120072776) (lf 101715631349897) (lf 101715631349897)) (node (lf 11585104751532353863706) (lf 8560226073697495678984) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 16980353237) (lf 8707718984583891894322) (lf 16980353237) (lf 16980353237)) (lf 3227973)) (node (node (lf 3288653833) (lf 1004392886386851854) (lf 3288653833) (lf 3288653833)) (node (lf 1026937276696404100) (lf 828750302298963988) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 9076870068535266164902) (lf 123154966773776))))))
set_option maxRecDepth 524288 in
private def p24471 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33277dc5330b4d3a4e2a9854b1d253be60328dde9def37743e7405980be01640084ef58cea1b323b7c7db0edd3bce26383e509a51d8e3ef87629de33a243e6479f880a1f7c3cf84f29ddf1adc35d85ba9d1f3a3c1e64eed8a8e3a1a26fc52d09bd1df61688c3e8ef71df43bd4eeb854a0f323cbc7c30f2d3ba6377871c9dcf014c0b44ee58d323b8e2bf87069dc30ec46db4dbf8d560ce46df4edf8b0a1aac37683a91dbb1c4474585989db704d426f40df8116037a76cc5f50c193b5e03f801094af197452b4ed58de21c1a768c6e91d0d3a862c486ad1da13a162eb81dc8f6715fc26f47b18eea1de43ef87b30e961ec475081989c7b132471e47559d0a05143da81990efa1d52769c57909721692768c3b30e213b3e2b287069d9b0b8c6644ecb8e9e0c3c764c7d30ecd3b1e3d687458fa61d12762c6b30d5e16ea761c7750ef21f7c3d9874b0f62066429f85989cbf397c3ee4ec18b220ef40d485650e393afe0a383a71d793a5e74b874a9d7b147c2c2818d1d56066275dc6f70dea16ea75cc4cb0dea19aa75bc4c90afa137a75ac4c909bd3ace1f684da9d63132426d4eaf8f661ec2756c11905813aae6e7816480df0514740406d80da00140374ea98af61c1a753c5ef1d4b17443064ea38b1602cc0ce4ea189d2166274fc35f07813a7634186910b753a6e2c583ab03313a6619b830e9cef162473b4e978fbe1ea274ac59307723a4e0ac81a89cef16643d487df0e961f7473b4e6f8a7239ba741c58d1d053a460c880bb034d1e6e1a3879a9cf714642638e7a8ed71df43b54e8f8f621ecc3bc479b898e14640a2812102ca1d043a187df0fb61d2c3cd81990a7e135a73ece7d0f353a363748db91d0e3a2e3d48e898fbe1f72743c5890d5a0ed43884e858a3e1662741c52b0aee169a6c0c3a51b0139d62c68e749d03162c1cb818d03311e1e3cd87db0f0d39ce29c836d1ce539fe263851309ae1eac6dc4e7d8fb61f8273dc4d702ca39e63cd87db0e8539de0cc84f10e2139d62988e689ce706cc0a681849ce317bc38d4e6f82a20612736c67f0d1216ea3a9c7b30ea539ae35a86e09cd315ec2d34e678a1e1b82732c6cd1cc71ec43d987d49cc31d2c72fc7df0ee939760a886bd0651396e2c886b10e39193e2c6864e9cb306440d44e578afa0fb426e4dd586aa14940b4445388a637526fbc07d1bed17f62fe85fb0a21395635e871c83e317f40f846e78dce0c7471dc5110bfa38ea373c1ed06e21acc3734e538b6a394602081ee9c9f1f543a3c7b30e8d393603e80a49c9717443054e498ba6182a113c61f00fa097c11340af810a159a055c0ab000e02ba723c5350a21391630f82229c8717d47074e418bde196271fc11905de37e271ec57709bd38ee02581ee9c73020c1124e37800a0322162c66505891e0e3d3878288e711a423985669c6b046401481389c67095c718c07d044138be30b86349c5b0f3c1584e2b84ae089a714c40d00210fa626883e89c4f16d42dc81f3001a0b22712c00b001e07cc2db82c89c4701cc06a808e9c4314a42884e1f8ba6183270ec03109b204fa0f8c04b03e11b9e2fe85108c4700c431146df8dbe13ec3734e1b8c32191a70cc5810e0d1c9639280029c2f17743234e158f961ef23ddc47108010fae2e584d107d51ede29484de8ebf1f5c3af474982d21cb639687488e53158423d41278cf6049c39487c88bd318542f4870d8c6216b43dd87d70f6d1c1638285510e19384e02585109c2317bc30647c78f821f1a707c04703dd1efe0f581ed001616d4114472b8e561efa706c0330bc6078230ec61b0c3a159a705c5bb002207a42dd80110d7e056c1964e098bc219940f18009058911fe70481df0b5e16c423f4e09800a001c0f785b50449381e30f82249c0b00cc2f183fc8e7f00cc2f183fe8e531ca439f4e038c3e192223fc1ef0016089223cc47f0a9e11e2398c7a70e6138063978dff8f961dfa6fec0330bc6077a3abc7cb0ead00762e4801d03a937ee3148087044d37e633282c69bef1894112464f8aee149c2d2464b8c9616c43274df58fbe1d2a6f9c5ef0c11033e2ed8702819b033400580ce903b199417686a08937126c6f9881b092e207224dc81712fa126c4bf484786860d5c4234df3894a127c4c14df1810637be30f8228921f0f343e887d30eed1846308890e8f171f0c3c54ded8b1a14bc25d85a48c23180c490460f8c2216bc3074deb8b1a1324293851096af08040fa8b569bd3163429885a6886301f412b80a4884f10c421385109bcf189432d4ac395862b0428843238cce0c8c1644de58c4e08926f1cdc5035e110e0c88010887b110c27c843c8c4713642ef84008c43188c31085669bc314dc0c34ddf8a6e06223d5c7ab1bbb1f6c3cd4463888e118a6edc5910a221c5c2b34dd98a5e16342578dd50a9e168a275c4f109d61c426ebc58f0812112c255848e9bab10242c684af091d374e2c684b50af2168a32fc6250451197632f85b50cb937460b48dcf8e961f7c3a04dcd86ca14e40c44dcb8b160634376819b1b931c440c5c7530f661f9a0c0c18b09fa06026e3c085044d37160a9818f035d18de31b8dc38c7a16ea439c38310e5370631c863f0b7536fe15b830e9b7b14941a286cc9b770e746db4db98b0a144c2b585989b6f05240cc407f80f601fc2b34db582320b126d9c029014d) (q (ReplayFast.packedGroup 6 0x2d5a7eac0c100213f4e3018f409fa31ac43724fcf81ca123a7e6ce970b2d3f2e3778fc98d621c6a7e3c4f90a1a061a7e2c6ad1f093f0e2f184009f83143c0c44fbf829a06227dec49916ad3eee31b870a9f730e9c0c68f7e9f6f186432447d78a4e1f5a7dac5791bd13ece1df81a89f630d3c3664faf8bde196a26bcef709ad3eb601683fc9f571d143ca47898a1e06a2212c405016a1e543c484249f5315cc090867709ad3e9e2b0847c8f5706343d54fa5801a04e2242c71d0e360e44328819d090a3e8e3cb87509f4315ec2d14f9f805202927cece7902c53e6e35c82bf0cd53bb62a385889b6f37d47448eed1b6d13ce279878b0849062e05983b7033a062c2c44f8b801e04e2396c72d0fd13e062db869a8f0f1e1c26947cb82aa3e023cac74f0f2a1f2a727cf911c9e36f2743c3b51f163a1a7ccc4ef08453e5e3768f958d52162279fc3451e7d3e4e204848e9f23051c1a281689f1f1aa41934f8d880a120a3c7c5d90c8d056e0ad878e9f171f9c3a9819c9f1314c42d14e8b9d1616627c3c6a91f0b1ba42c44f838a3e16727c0c2bd02393dd62ef83fc9e53112c24646a58af616a234fc6a50b661a7a76fc5310b551eae37683a71b9115162a284828b5b15ac33785970f56135a203c4070b593b0e35e871c9d3714bc2d1473b8aee149c2d147258e4a1cea73fc66f1b79378e01985e303c5372e377871a96af111c2404847828a3a6a3edc5790b451f662ea83f88007000c39747d78aee169a3e9c023004e1372021c0430a211f461f98eb08f1f0554008446188c212040b5878e8f97161c7ba44db8992136a3e1c5851d851ec62c287b08f83164c6f146eb831a1baa3dcc6ad1e511e9e2b58e7e8f37162c3cd47a58a3a3b7a191c00f06451e8e1d78dca8f430d4c423471183fe2d5a0cdc58b033516762c2859c8907161c24144d7898e135a269c4c709a5166e2c2859a8b131624388419f8b16067a0cbc58b032d06762c5819c8e27162438944878b0e121a240c587090112162c3848480071f2c00147718fb21dc239cc7c30e711c9e3e987268f231f4c3e845498fb615223c2c7db0f21101e3d384068e7b1f0439e47258fae1c922d6c7b90b5915263d2854889e71e8c27947278f4213ca203c785080d000e39380029e271bb40c68f129eff05240ccc58b0331165e2c285969d6714a42be8eb29efb05340d447158b121c526dec6ab1b7936ee2c58dba9e4715fc7914e718b2239c2769c58d1da53d0e29c8f429e9714dc7a54e598b263962737c3651cdd0fae00f83ea903b178440e4e0985da3822335c4cb0cd50476266811c8b5316342d445a78b1a169a2d2c58d0b49168e2c685a289c7132427144dd89921372270c4c909c1123e2c7848e8b5716342d544918b1e1242246c58f0919124e2c784928e471644391471b8b221c6a38fc5910e3d37360a88dcc835b164c0d641a78b26069a0d4c593035106ae2c981aa8e3b164438e47218b221c8270ac52f1c293dee3778e5a9e1b0eec7864eb98d6e3ae223fc25508fd374e2978dd29b8b164c6e24f798296060a0d7c593035d3dde20585109eeb065c2a284829ee7147c7b78db89ee3112c23d4f6f8e921ed275ec1451d793db674880109ed73bc43664f698042019a7b3c10300d93d960a383109e47132434a8f229ce31aec7384f638dde39527b0c3b3064d3a462c98e909ebf10ac2884f5d89a22b3a70ac58d0af212d42d2477f9c2a1dfa7adc5d70c1902ee05d8f59817e00427abc43d0876174c2f9860a9eab019421d45998b0a1662375c1450dd53d4e1ae81351e153d462c5814503313d3e34686e09cbf397c1e6474b89d21d2a7a6c6f30de216ea3c4c7d30f113d2e0a681b100ca060a1cdc39b07991f7e36887cd0fbb1f7c2c487dd0e2139a62c68e688ec31f2c3b04f498fbe1f747504f478d6a1a341af86e09d431bb47504e779cee3d1627484e71b913d0e35a83650dc93c462c486ed0d521b4478887cc9e830d0c79fc6ab0da13b6e2968eda9cab164c1df8e549e1f1bb42c48f0e9e03027c00844d5898e135226dc4db1d660fbc32447778b163c023a5c58b079a1dd43bb87df0fa61d2c3e8819909e21b423b3c74f0fa61d9c78c4f3d8c323bba494c60312511ece29587b29e771b942f985109e731ac43704ee38d163b8a79bc2fb1e5a0bf23aac58b0ea93b6e34c8eda9e6b17442dd4f33828a059226fc4c90afe137a798c05102d136de2c583b51b6d3cbe10d8b5a9e5b00bc0ef43718302060c0a883709dc3162c7704f2b8a1a060a3c9cc2302f235520b5c7df0f25058e0b584e902c53ca61d98f189e4f15ec77dc58d036a3bea3d9c4c90f653c9627484e706213ace2648eb29caf132472b4e6789fa399a791c3ef09b51ede264857f0d321eda790c2a107420f323d9c68b0f653b6e264857f1db53c760a685930362069c0c4818501763c7278fc5810e113c7609580589e370d4c78b4f1983ce0c4278bc2a107991d763e1875c8dd71bac3548f129e2b132476d4f13875e37262c48dc89def3bdc3664f118fbe1f74787c3ad0e213b7609680109ccb14746dc86751cc90c9e2c2856f0dd23b72192c3250a1e0c9a6e4cdc903313c3635e8ee89e170544784c52d03093ba62c88ee89e0f0ee41b083da9e0b0d6c1ed4f03898e19bc26b4f018332398673083cc9dff163477d4efd8916) (ReplayFast.packedGroup 6 0x10c47778ff70c4a09a413782a90052008401684c105f23d5c24d829a88631bbc38f843104d209c4407c62520f910c611b87050d2e1bbc38f8ee9055210c413787c18c4a3bba218cf0d1dd21aec0f68f7b172a08dc38286970b0215fc200857b0d6e142c27d86ef0e3e10c405380791fee130421c849b0982350c687828917e50a6e1ea837918bd08de14d8ee90d763dec7868b950eba1f0411b475d86ea0de469942379ef63c3411b8f0d1ef624bc77486bb172a0a6c79e85810af615fc2a990bf0d6e142c28784fb0dde1c7c4938dc10c061c1449b86a10bbe178421f843904d2041484281af0eb90b3e0d981a885373cf42c0857b0afe3dec786829b07ba0f64802837303660b3c3e0c2b711291d764a6880f128e24f44a2875d11f10b3e167880f128e24f44a288f9125e1d76253851d1f990b3e7bd82368537087479e857f0dde1c7c3288ee90a1e3c3414e8ba304aa197c0058007001e020c09f87c1059e2fdc14d42cf9e1a0a74377871f0ca20f5414d82b710aa0eac167429b90ee23e47dc83a50ea21d740f3829aa18b12b42d150c3838239a2860c5e103b92e566c3860a97272e5411a8b92a17f1bbc38f822b17463ba435d8f0d03da42fc1d2821f03ce339a85fc38710ed42f601581daa00b0f741ec81bd06e53cf677484fb0dde1c7c7bd90050e12033c79e4f9f9dd2140427d86ef1ef61644055858121764012731c3a710c5371e03f8f9e819f15fc34a80cf1d61353e65f8bab0496337a68bcb9d192208fc633437d86fa319a167cd8b059e335a662cdc70acd2f0e73186d097471894111496583ce3412122c207192908de4b282b7129908ce1198245047208dc5e14245998a08fc5d142339a5232941288bb0845b09141198d4f045a3312119c233047232c2122cd291a2e091465250bb80fe06ac05250b99d6204fa85bc5dd03b942d6014813e8d8317c436050b38a3a1662858cf490b3142be38f87210d763aea856c56d0b2d42ae1de80baa15319b475950a7805e00cc26e50a58b62196a823c1490d5614741da8f49208e16627a4cf490f5140a68148598a147406c3e645418ea21e5c3a7858b016a10143938541090542862928164a13b3ac484e8eb4a13f37043844669858619a4333871ca13b00c409c509b800a029a84cc5fd03e5395e2948e56a12f14a4220444387a231d20d5c029005a137205dd08b0176055e84581ad0356055c22150598056416284ac0790195424e28f8598a123158423a508f8106197a846c4fd0a1a10fa74bce971efd23d620880c1091d23ce479849911e92fde1698bf6a117063c0a981a8a1130e9c0a48dbf031a1da43a9819e9b8718646e150878b02190c384508589161302841c021014d4206134907f84e241f603e8228a0f736fc83cd0671f7139ee0908e7aa0ef15ec802cee90dde1adc38390050e1141b62bc906ca0eb12cc2d45073828e051442a50718d561aa444d47898f12169c27d84fd1d811e262a98551077a1e241de871c8f3f161c3cf4ef78cde3bda837c52f097616aa279c587080a13ca836c4b90b513bde77b84d29b7f05246df502f824240ba835c5b90c9141a622a8566a0cf1d4c3b44bf785a22fda6dfc3a71b7d39ee2b98e7a9d5705247558f7ea0cb08845d04df184ce37c413850638ce219bc4a14ba19742090411a824d175d2e868318ba10476328a831c22f048e2e7a830c02f03c717840f1505f80621002778c7151de21b4282ecec90fc63a8282dc53d0b3140c621a84290a213b362f985f10a21361e2e9903099c3338416a8ecc99c3361c670416382c6165a82cc5dd04ca078a82bc5930b220f1a82ac56b09ad414e0a38164a0a33b1c2cc504f8a2e19d42b884d6966f2cbc37e8b3689ab0f9426a504d8ce23dae3748f6b0b11412e3668e639cc6165a4b1c6a90d56258a824c007044940be2b9902ea08f14fc29e8dc89b0f0b446c3476b8ed61fa2822c5170cde15cc26b50438a5e169a811c3572075403e0a4900e8fbb02cc81141638fba1ea20a0c05102c504f60a08009027941063d48e891e1d40be0a38677205d40fe1a08d8aa07b1aa43d1c0b30f4540ee1d68d8aa07314c4735c3631cd540762bd8531203940de01580a4a06b020c00850338d1a1b7a818c5d10e09385e30f8e16a05f0cdc73d4f3186ae3cc2816c07d044940ae6dc90299b6e1ea2813c7630e813ec63388fb0a04b178434d502387562fc2805d00b0b3139fe73f8e631b713a8e1db8ea2a04315ac2cb4e979d2e36e280fd01b0e81407637786b11ef61c6c1e88f390dca1c24344867f0bde40027e6c56b1f9a3ee27b0c6ad1ec1406e6fa8fb8a0331ad479c83bb0dca1c7439090178d2240562f78ebaa0271c743908f390dca1bdc37a90118bde174c2dd500f87623a8a806cdb920170e9c0c687a91bea3dfa804c3ab033539de0c683af0dda39da803c02b03c540162ec86a0a0071764800c6190b753ffe1d88d8a9ffb06540e34ffb816a065a423c7a91bea06344234ff984163552611cd6309a2308a7fbc6570caa16ea7fac5db07f93fce35583390d9d3fc60c880c5034d3fbe0b58482882b105428847ab82921eaa7f6c5b70d393fae2ef83f89fd3053c0344fe780f202927f2c3390d993f8e3c886cc9fc305440c44fdf8dde1c2a7eec40909193f6e31b8f4d0e053f6628781849faf177c1ff4b57880a))) (q (ReplayFast.packedGroup 6 0x2814023807901a132d62c88593078532ae0208010994b0a545448ba70532281a64bc28f156931e60668a2081cf039c0664c5186ba0622620c63b0b752eee2c785910c4a2eea612c58f0b2218942f78660980f0d6c1964bf7830e07225f4c51320412eee2fc86609767163c2c8865c975b17e47074ba78b1e164c5d34ba98b1e164c13a82811562286c5d3c083008e0342186c30d15da2aec1068a6c96bb14e4372430d861a2b141088a66861b082410b8a7686170c34278830a96a7187c12c8e38930714cc0df8ed292ff14cc0e08184925f24bc4be849d130524be24c84a312fd24ae30c8644891b123424980ef09890b7e6038c4b05be321a494c52b0afe1a2c758480f8866175401383fe8fcb17442ec86dc8103045c04080108bd3146c2ce45bf8b7e17a2318c159077206dc0d644818fca1f9c3cb8eaf090213942cb45c18a5a017c0998182853741fc1114287804e175421983fc848b187c2ee825d0c9108de12d802b015908b616482fe818b176c2ef8704803b0074106820104322d4a00ec245042607ec5ae40138dde08b42e085b11ef61c7c77486b70d76004c1ec8287172a18c41ee850b0a1e007440787070e0a153c2a9857b1b82176c32d823706ce21d4062829b1bee1d763ae8928848b09145aa4929997e09345e0475d8482091c5d540c5838e1d740d780c5044908de1ec83dd1dd2142c27d8f7b1e1a40141b9823702fe10fa407c6ef0b8216c41ec83dd1dd21aec285850f09f61c7c7bd8f0d0bb21a5c2ef870920ee40141b9854f0aa60b3c0bf843f0cb61314247823704d209c403e8e37014d08de377871f1ef63e7c2de8ba3174108b67bd8ee90dde1c7c00983d9050e18c411b86b71dde1864312870504d21a8443a82e9045918c635b86310e0a18645fb46318bc20bcc350401d80263ba435d86b70dde1c7c00e86311b82203c13446318dde1c7c6fb8875046708cc1178241195508ce65c82351a35007600983d9176608dc77486bb0d6e007411987051b8221d4183c307177609045d34307849a091c65c42878dde15fc7728f3c84671bbc38f869705d23bbc3128286803b08dc77486b71e1a0b0c6c24013976608dc77486bb0d6e1bbc786801d1b0e004c2e082331b821c1434b85df0bc20c1c3098cfd175a32746888d091b6a117c60b82e110f9184e0f38894860f08dc7868669060e0f543098c97042233e2309c1fb040a3302119c233055917062c0863d0e1108ce1198c40850f349c67e82871af916f6494892a860f30f462881fb18f1004e11986ef1dd200746c385bd0b622ecc35d86b70a161c7c2e087090e0a153c34b85e10c260aa412b865b0026122c7868669046e34ac7868669046e33fc1448be8802708dc78686ef0e1219a42c085530a9e3ba4285850f091e01e46528005002600a406481a907aa3324183863105c20b6461246318df6075465a83770eb6185c6be872b0c610c1e6908d2319ca0c1c16c892e8b8316c431f8dc30bb202ac38380e701fe153c247865a846700742d88ee90d761adc28586ef0e3e08ac1198dc30bb21c1c2a78ba90b8202aa5d4c2330bba2ea4665ccc3195e09345db4cc3847608d45d54c198602304e08c82c897531bbc1158ba30e3d08ce11585b1046e1bbc38f8f0d0e121c142a786970bc2184c5d186690465184e77486bb0a161bbc38f8f9f0b83170432d401d976608dc77486bb0d6e142c27d86ef0e3e3dec78686fb1dde3fdc30986190c4a1c24382857f0af61604350860b1832007417482c907b6003c0048ca501f631045cfcb9f175208ec1268cac97532ed411a8ba8973f304c11e824f173d329615680a704dd310615488749827022c129826f10e900763508c19188236141658cb50c621ef43ab8ca5003a07ec1088c1305ea33e2652ccc306ee329265acd7f06ee34a2318c5bf0c61310611582330eba03ec63e4c1985e620741ed8c19055203ec43a8bc504a608ec6944c19855a13040eb84010872126c6bd8cfb050e34925d9cee90d763c340f647c18bba1c123aec0ab055a2e822e0c0e701fe123a14dc3dd174203f47e742378dde1c7c3e086191dd23bbc377871f0f8218643ae82371dca0a6c15a8ee90d763c3434b85dd05fe0bec1b38bb303e617041128bcb800e003c09d4bb3800a003409d47c18dde3c34774871f046e1d7438286970f822ecc2e0c3790b812ece35d81ec8ebb0dd43ae49279a8e08d466e475d924e2ecc377871f05362e8c77486bb1ef6392c3ae4bb385361bbc11b87050d2e249c77486bb0e3e3dec5d183790c1634ca5bccb791a6a08ec5e54b79847a094c5d949278536249c11b87050d2e081410381fb19ae0bcc0ef802516f1249e4938ee90dde1c7c30c8bf7040a07ec66583d5188125160bb8066924f3ba414d823707b21bbc4a2871f0c32249c5fbc5dd1ddd251638282f310ea2514120824919a9251665a824f1aad24f62ee81de85373ba435d86b70dde0a6c84f492783f6080465a45c186ea339a218c3751a710a6e11b829b08620bcc1ec825506ea0de469c4431846e0a6c77486bb03b216042bf81d708020b2c7bd86fb0e0a098c12e82651c960f64178875d08620dd42e0866306f22ecc6988c19002e044c268812688630dd41bc8d3685371bbc38f8ee90536186431f8eee85370ad411b85810af63ba435b84fb0dde1c7c7bd87050d2e) (q (ReplayFast.packedGroup 6 0x9341238a66938717d479a47cb8f962b4a4dfc18d1ea126ee2eb89b2936f1634284859309ee2fda4d9c02503bd268e12689a2935f3b4c53689af04262bb24d4c5b50c91268e1298a7a933f134446c462b8c5626ec1058a768c570834315490d950607d41068aa50ab22c9a3e5cafb042e2c9a3b9ca671352084c562475b8eb62aec53381f715111d6e3ad8a6104122a423adc1fd03ea29b22e4c66302260aea2acc5f5078b01040f9425784ae17241e281ed03d61dcc2fa804120ae2e9a1e2c5590eb60b9c2e482570b22164c1e287cb152a080413f827315fe2c046128aaa8f9709ec1ba8a8c8ee70a0c2aa8ba88eb7370c12b43c5994a0f122e4c2570b920d6c6e145c98b921d6c2ac81d904ae16442c983c30a0e14241948289057e2b9410b821515fe26cc7298d848eb71d6c2e4c35d0b911d6e2838509196a0cb22e4cf3d14b9156612b8bb30ab217240fa8d36839b03d40e645c984ae2a942acc55903da07ac2fa80410b9229dc315c219133d1726106820b1c6d156614e830d06b60c5c1448a71041a082c2e4425784ae32d42ac45c995fe35f44d9455984ae2c14144c5910b26243212bc58f0b22095c1448ad307aa295a2aac5f903d90a261448256857b0bcc533428995a6163c2c982a9079e0f5406689fb0532292a140c38f011e1cc43b9425795a60a244d182810596163c2ac85550b220aa432e82570b921d6c57a8a7f03ae098415e80891642086c4e1804103d6019c008812b0f950af62fa81ef001600140f6858f0b2219742ab855503b2098c305862b1d3a16ec70582bc8eb7268c14482cb0502095c2c785910cba1d6c5028d3114751d6e16582810512095c14c829115560f4c52045c985960a0412b858f0b2219740e889950b921d6c4db821105222ab23adc58f0b2219742e485f503de01043ad820f136f0a44554475b852226922e4c75b15e9095e2c785910cba0aa4115825504b2095c2e48af514fe1d6e108820f164235f44e145c99506163c2c689b715e2278430a85c9003207543ad872b0c6a115c22e84c115d126de2c7858d0422083c4db804103de17d44f48b1d003218542e481d50eb61cac31a845708ba130458949b78b1e16344c889bf003218542e481d50eb61cac31a845708ba13044db4995941a27fc108820f142e35f44ca42899346163c2c88a210cba0a2251dc9fb07a62842144ca3b150a286c54f828915612a16542829705162812542ca0305222a1251dc25514762a9414b8a0d03ee27fa51dca9f15ea07dc53f4a219346281c55d8a89040a2b1414b8289159a309455349a38b1e164c05880cd05522aec4d18a2115110a061408c789443080c673428199fa28847ab828094432c1451d8a210502268c2c785910cba355a603c5070a12301a140c58f0b2219741408cb51666325c5824fcd808e07aa7abc35b20ad382e2ab85910b263e6c1e34d5784f60a0c54f4cfd9442382a4d1c58f0b26268c50380cd008e383c0f585f506b62b1455d821b19cf26a40758a449347268c6738a170bea07b40f7835b0082283410a899499cf085c10c8a0d132a0d6c67d49a38b1e164c06680471c1e07ac2fa835b134603ac52882171491268e4d18f5713752e9e4d9821915fd268e10c821515d90a0663c8281174e020c6738d57134531e65108ad29777268c54489a903f2299a4d1c9a303ea07fc4cf49a39346082c5304281944228ec65a8a07142231e413d82811776280a63cca1104ea2812510ca3b18f20ac451080f114b931e62c78593055231e251dca3b19fa2c127cfc6150c6533f62c78591053233f27abc217043226ba79ec58d0b26072251dca3b19693b4e769821b041e29da769c9bb0422267a6c2c5f50b750c361868d851da62aec0fb820f1f9936161868f5714cd28ee6c28f3d14760a741868ed31eaf29b40fe821514c235f44cf4ed383ea08241058a911afa26ba51dcf3d1b0a1bec7698f9f1f9e3d5c53383d314753f3e55d83d314913d5e0fb820f1f9a0aa41e98a3f0a0e0c7c17c82fb0bb2266c020802303de3d5c0334fcd861a2a246be89a89f3f2bec5418f9f05522b4a7cfcb370df6141c0fb820f154a0c7c17c89c90082008c0f780670b5e3d5e2db85f516ba04d434d4ed39eae0f4c5248a3b042207dc1078ed29eaf0c345338abb0c0207dc1078e3715113cf66c283cf06b60f445228a3b03ea08341058ed3947e38de0f681eb0bea01044dd4cfb808207aa672cce519f536162c885931b0a0d6c1e34d859b0a098c705cad31b872bec10a821703fa27245938d7d154936162838509166e0bb482b832b15f6361456983d314b9355e12e82551aae2a9459b82f315a62bec6c2c215042e272402081ef0bea2c9a6bec0411af717d40f74d5795a607f459b82f315f52a6e6ab8d7b14c2083454d4d7b840207d453b4d5794ce2b140fd8a889a6f298413f8a7e9a6734c45028299156134c6147828d1435346e1b48f4e994b0f4452e47ab8d5a1eaa15ec5070a120ca415e82bf1c150a061408d1b0506329268dcd1b157d0a0650d8b0105022b32693c56f1ced34961ca8b049a4702e40cd4d2182fe072268dc28504fe28445d38a94921b0e541d583ad121934460208d098bf207ba67fc58f0b2603b40664cfd8cba2cca67dcab104ee286a4ebcbbb13ad339e2c78593007a0342672c58f0b2609e413f8285150a) (ReplayFast.packedGroup 6 0x41aa699d0a31b7934c61698d789a53145c7814d258bba0782690c61f0c8933fe2e98fed0c1533f62da8644890702d4241428d875e0a32673c03d00cd320e1dd8ec2969f2d3c6414ce58b6216e434d4ca58bc2300e13089e8969f300c0b08b4e992f0c7c1644155864a0cb40aa82c698f309a42d8829a8bbf177c016840098a31af439044f789ee159a38ac5911bf601f42b386f7044919ce2d985b90c89121622384848903111c24c865309021c52203c673080d3096060810c815301f405440bd817a3f52603c3b7177d2fde2f081e0977f1aa48264ba9868a1aac3c88ec91b7a0c3c33682b505f92e9e68f8241195d2e363a7874514a11046208849296c3407c5284b378dde1c22597c6a915912c9e1e98d8a88c712642314aa995523512590c3af1f2d2c4e1dd83da82c71ba40b14b018d563f9257dc02107ae0cb407b804100d12bd6248849308121312578c6ed0946058a576c4a3102d136e29484da95d315b48494ae59e663b1c84945478a8e066a566c7d303052b260a28f12958b001400380c8957702cc1cf8e6103391d2e0c683970e962ac60c683970eed0cbe163832e955f3e542a38f50955b0e6472f89ca92eb0e5c0a289bf1b9e375249accbb046a3472498c9350ce219bc4984935926a19d44ba4aab955634d41bc8d7e95570ddc1ba8d28955334b43638d48954f180c45a4aa5812e02740084a9f8a5a04b47bc4a959c9617444d44a91977e13445c64a8d89f63f62544c14f00991c0e2f08702950b0f943018da094ff13e47954a7b9b2e30b42688d8c94ef10340264a6d888210ec2ea840094cf00f40108068941b145c77a4787941a282c28844218f0e1082369c15118a11b2e36584e70da5298e18082f90cca0b22530c14f00ba060a52ec4b11f2515d62ba83e51ded295e25985a509f213f42478563034d13562b884d494ab19dc73d4a518a4a3cc2525c5251c9d29260a48e868d9f149436749098c3e24224a2c023128929162928f3e948314947c847cb8bbe1f2a51fc57921890b3e0a682ce846f01f411b4a1b804a076a508c0830441281e2988f38940705647d949ff8a323ea24fdc2591c89204e293881293b714cc861478983761e224ebc2f720c1274e2bd8f8893a314a479149cb8dda0e647ca497f86c205444bf49c9a03a39d24e1c4c91c4111862238460936f0c0417c86650d351b3e35583450d9d01660d8814d03123a4402c49af8d1a1c124d2c5270aee3ac24d1c5790b4d266e1b686b116b925561b685391e711c462b28708803b00744aa8711193a082c5b045898a6e10fa278d08d1bbd06661d7858909e206624bbc2a907c1243635e890c92e3019429b843a92ab00745b98cb903f233ca4a9c5391e8d254629584dc921b0544288490b82b20cb2484c2590c91241e346853906d63ce2482c2630e0923be03e8e2a91470d54850486d9256191430d871a902715dc26e47cb89b20ffa3ddc5310d62404a2d6c51d0b5914f629e85470ea918ae6728aa7159a0a4450340e781ce18ac330ca831392082c569462b839a18ac1ad80e7121a2b4a315c0e70619141e4f0862a857b00b42ed87ba839b039c12b8a3b10da07344ed82bd14ce08d41278aa7044e2b2215ec0e704ae28ec43681cd13b60af4117824914c6089c53d42bd84ae28ec120886c852b2a0c1208ad2839b095c51d886d01ce37f414a850705e20bcc3e581df0b62177415e8661039a29141248a54839b16342c9817f039919862c685931a42198215ec257147621b4073822500fa19842a58257147621b407382bd09ee13744098b3712e91f2e27b82571bfa152c28382f109ba28ec43680e70b1a164c01580250cc207241b5835d0f96204e2c6859303920d741b583311476164445188ab0ad6144c2c98813121640a44aa48a38b1a28ec45148138a2e1aa4282859309ee36e43d687910da2180421f8813208e180c4a848138c06241a3e5c5910b1a164c4bb89711212254c82389728a0f095c51d886d01ce141c0ef802b005e00944db8661948a091c4e845078bae1f2a14ac257147621b40738ad3045e2ad2146c3a71025039e12b866101ce0e44144890506b6301c4cd85070a120ca415f88ef052a26541468aa914c6083c5208211134a2ab472989c2852b1984073839104ae0a24482835b180e266c14a8d32933733fc4cd8e0f1c8616bc0ef89ae920b0eac482499b8b1e164c002800701a1198633089a3139632d41e989fb149233fc4cd821b040629447218a3e9397163c2c989ca934719842c785931346272e50880cd01e2292a4d1c3cf196919860738bb316660a4455a42958b1e16442fc81ef0cc2001450b40e784ae391459780e713a623bc12b8253049e0a52073c9d311de095c2c78593010638e406880e70b6200140ef89a2852b275c4ff89cb08fe37dc50182951435275e14c829314ae37dc4eb4a5794fe11fc54f49d393a62c12477c2570b22164c1d583ad11dd24162c88593074a0eb448249ed8442088c0038a1693a716442c98a5d07a60f0a4d1c9a313a6093c4f640e78b1e164c0734a41846a093c55742bd8aae152c38582f305791dce02080668c5718ac3b942bd857a09241208a7a94770f242c8859307863492510c02b1279285e2d881de857b155c2a58ac90e16093c15e4a058bae27a601581de93c317d40f649db93c2276c12089d293c3)))) (q (q (ReplayFast.packedGroup 6 0x139629584e48a8f0bb433286a28a771ea4241c3b7090513963458e6a833306347448df50dda0662241cdf50a8e3f720cdc0b5094240342ce853f0a7613940cd8fa30905151e05985469b6f36dc7e7501b895217a2806c4a10b3606743d4500b8bc21a8a804c26d1a4a099a7eece891bea0edc2758ea29f9f1ea42cd4fc18c0a1b927ddc5d90d453e4e66983d5197d3e4619d83cc873f02e41cf4dc98e821d146fa87ad1b913dd61a087b88823112c208416980a205a27a8ceaf0ea63726849853f1ea114f628f8145076a1ab4814853d0a7e3722572c52b1d6d151628f8ae482d30d040b4419d82d637d405a819d033613bc2a24f57828a067278bc56d201539866fa8d0c86f714741bd4aaf8a7a051428e86a9155e3e42054c02b01510e7e1cf819c9b77409417c440d8d4e10324b4cdbb12d111e623e84790896130a6ddc4a910291f0e02e8de08923112c248439d8c861c2a188c51d067e0e740a487c3079a1aac73085990a7e36ec3a787911d921b441008310914705144514ed78e7a1e021fac3f509b9364e6c9823d1a5d3b2e036860f0039113622682249a1b06346864ebd889612ac7ee4eb58d7a0eec3904d0d8166402266cc1211d792dfe5bf8cd903f234326dfc503029e3b5a506c40f0a2112062b6848092cf13ec7e048918f223f3a439c6ab06863c62435c07f015910062ed840090d3319c11e8c90807700ec452484f805e04fa3e5c0310f951ede1c088828eef22441f2888c86f71f341bd87d48e9713747ba8eb4807700ec20b901c8da700bc0ed45ed9f363eea01dc03b109e15ec6f688b48b17042408784b101a1101e28e8406889314dc0998f92880f1dd43bc837b9d123abc4b342b98d5628346df403b8f6e3c5c3a5884f0da60e5c0c680650b16224c0a486ab067e3ee483d87770e9a1d3c440829d10e61e447648edb1f120c3c18888d3117e0dec15c84c70a2e15c42a487271d56112422385ed0076101a369c53700ca1b4c434474b8f6e3c5c427874b201a1474032901b0ad615b44358edb1eae0d24765486b90d60cfc448501b8b3239dc3d4901b1135403629b806502a21b4c77c8331201a15ac2b68ecb8702222443f887d21523b2a806ce77070222223a5c7b7109e1d2c80683811eaf147480f856b0ada21fc43b887d21523d5a80fc5990f5237d47dc8876a01b019476d901f10d60cc419f8ef902863a046fa87a91b722242435c18d201a21ac7dc8777070637d414e87a91f1236e4438486b872e0634448856b0f620f341c1829d1f1221aa806c88d201a22f280fc51d0ada1664809c7a91bea3ee444a474b8f6e14dc03281510da63be4198859114b62d443738c550542081c3a54f17a0260d4c3db884f11660e5c0c68edb116215ac3d88f168f6f213c3db857b1bda40763618ab18c1e2a9c64747b78f6e20cc0a2835505422ac24bac1d704cd21a61c088808f6f20d445a8355028a1edc1c0897507063a04558804f10d237d414e8f890f522ba443e47b786aa0514427839712ea0e0c7408ab11d7a013c6fa829d023e1ea43db8ae91b7222f44388f89896e3e22809c38110f540162a8871c8847101424b84229fdb2a7c0084f1982920ec478c4ee18bb617647584b018ce22c023b3c14907621d9c7704fe5805204ea63ec5db0c8d213e42788a486fb0df463e4fe3874e3f527ecc5b50c8d39f67ec87d48d931f8c3c886c88ae73e1c73e85729fb33abc6944197828a37440cb4fd58ade1d52572c56f15c9211e2b7884721253f4e01e80108aeb14842ba4fcf8a423f4a7d9c8d9116e0f944624967a0b63e52427c84f070a3f3c150884f031a0e143bb8966909f0d4c7898fb3070a0a845588145109d1dde1ce81490eed3f3e19f8898942f00ac03e825b142e08927e1c1e718a939863d487631bea39827d9c35d190d170e2e181d49f5306ac0534f9387e21f4c0d590a700692d5e24b8b569f231ea479f8dc89a53147479e45738ae634a27c4c0a1021d3de625d864e8b4b14cc2d243f387e626927abceab0f9a1f546fa8eaf1b763cfe29f85989e7b15bc2cc4f338ade3cc628e904a891312242884f2b870a221a730c6ab067e3982791c39f03353c4e1c28381110d3bae1a98eea9cc30e740a48e609317262c831894a9e071afc7bb40a984b602a277bc7d3030d3bd62ed83f8941b1d8c5064a6d881212c4536498b8596418c33a898a941b1f3450646099ce218223efc6a9075e1bb43ef8f950fc61e4416e86c89d971aa44e58f130fc613a47f143fd9c0a3b2c1fe490f921e1b32776c62908a92aee152833f02922aea1d1c3a31f0d3b4e2d7865a9c7b149c71e4ecb8bb609a2763c527035635126c2c3550a4a1aa41d18d849d873fdc38d48f5896623d2755c6ab067e1b324dbc3010bb226da743c6bb0e4539ee1db8f869cc30674188827d07992abe6fa8e89155d397e0a28eab1efe0b4c7654e5380562fda727c5af1fd938de1708cd099fb16bc67e4e2b9d9a1822710c5af20bd135e28b84d69c1700f406446b9865a0c9435c82c69bef00cc7e14dcf8c061f7a6e1c0c507f11f7e35486ed075e1f7a5cace711729365e2d885b50c15363601781e09b0b1b343e68df51d123bb47a84c1998320bea6bfc079019135e608c82c69aaf3b347254d4983d607b402485fc9a8b149c71e8f751025270e0438228881b10344e14d378b66) (q (ReplayFast.packedGroup 6 0x124a068c00d001e032a060c005001a04fc4e14035a0aa0d9c13580d1037a0aa40328f89018200d404e82b9023e41bc49d89430ae20d8449689490d5614dc09f800d03e213340b789490662411426b894b0cda1c1482c8d5684d706f483780d100ca0aa47c488bf037a00d482a80c10572047c068836104d50ae603285371386060c0a58aa484d741bc198826b11ba258c82788d284d741bc04e90ab11ba224c42f82b911a500d60de82a907ba01940de82a920aa0d9c1b08109006a0fc413583c687e314dc3778b951aee3f3453f83f082370b04756811b03050fc621f8e0d003909ae15481bd00ca04246bb8f4a806b01940de82a9021e042482a836106ce3e2429b84631e96270c53f8183029600d482d80070b1500d601a81eb003900d621683f1006a40d4135446380ca06f4154810920aa0d9c6bb445584ce37bc138440d87e209c20f8c1f31c4207c208bc11703250fc667e8e4a81a3238c28e81bd00ca0aa47c480c101a2053c0a58aa507de043c24a8151029a165c3d4876310c221cc44a43ef8ad615b445e40d1837a019415485370306034404e802f04e2019429b81bd0306034401782a9013a001c6f7826683e307c40f985f5087d03460de8ef906c20d9c060806505523e2429b80d107de1004692843f09fe07c46ab43ef87de16c40de806505523e2429b80c114da060c08f8ef906c20d9c1548f89081a10a41f886fb09da16b2214c38911091036214840d11d110a6198840d08c633fc44c440d8e0a333484040d1837a3be41b3836100ca14dc0c183ef0b6616c42d782a91f12030453685d70ba2174c09f800d001e133408b81f308aa2eec20684290e0a043422a85950b06159c37c90ab01a113b623184998712220a206c5370306045c26683610a221b0438284cd0b2a160c6ed83dc87df06f477c836700ca14dc0c180c105523e2482f81e107de102c21f85f5081a2eec766440d899a04fa1f7c1bd1df20d9c03285370306030409f8361001a07cc0f083ee87e30e2443f43ef80ca0aa4305801c81d31aac3b340c1837a019454f84c905523e2429b83ef013a025c5528e291386053c09a8ef906c2416c06089d10afe408431183f104be103402380e8881b053c03284c90a6e355a1f8c2690e161bcc11440e99a92155431540c180ca06f41548a9f07de2a941f8814f1df20d8419889c3026a3de47c480c101d2103446d84990ada147467f8899111e21dc05c84470ce2165c79987a909da3fba258c51d17851266462887d111a19c43558f32881b03a40608065037a0aa454f83ef154a0fc429b89c3026a027404b8e29029e3be41b083311ef23e2424a810d088202c4300840d0a3a126435586d10f9a1d8c4394499911e12644464463918a1264468440da09a224a074c0c100ca06f41548a9f07de2a941f88537138604d404e80971c52053c77c905b06c23de42648f890c8a03a424a810d0876011c311840d11fe23dc48e81e70ce233d464f820b16c5103647983891232126448a43f189623092074c85f1222248c28e90ad0f5a1e444808b0111f1030629b8065037a2a7c1f78aa5138604d404e80971c52416c1548f89037a053c77c83610992019429b864507e2141c0a78ef90662022c032853714ee02c407480c10876193c1f1853f17761034231453f92b2257c4ae8499188631bc1058b4a88c705241d88f190eca1da43c28753033e14fc46788dd08c6230a322c593017e352454443f1837a053c77c83610992019429b89031226079c1f885078a0e35221f8ca7701d203043278917123612645af8c9b041633c21f7c1bd00ca2a7c1548f890a6e04246f8905506ce0fc480480831c52416c138861f0c8a0fbc67e8e4b087d416e70681e10bae10fa67fc8e50d563ccc338888287e3019429b83f10b8204cc2708cff211941560de8976a09b42244404df180ca06f4154810913a215fc2248edb03c237c26abcbbb1aae0072810c0650a6e10ec21f80e90c1617d45444f45837237b2783cf07077a21dc7a290209d8306cc0a686b11d81412e29c836d010306240c2803d00460202814c025204b175c0f0502183ce0e94683501f83ce24b27efc4cd099204fa49bc603126d3d1602381eb1e0f06cc7834acd8a5a04cc5664f158cca0b0a1cdc2a50735389e17b8d8c9aef37c40178d2503c209b42d880830451353e7138d4e99f314b478a4cd199a2331c16c8d7699a30b341688cd0866b0cd40f382b719f1167628e859c9e4719bc6c246cd8a4a0d543664f0587723c1278ec00b03dd254629c86e08d3b1a8c4a8869c811f005c0474ccd85e62fda659ccb3199a080464c4e278482093c1268bbc882b17f420a47258dde3aa2313c6270445049639281248b3715b4253859a985715fc7ef4139822e04e252bc4c909961a8a391c6bd0e4514360618a570372153c2a9848f0a1a069a4bcc3611df125a64b48978981b30ac1718c0c9c4b0db45ae4d7d86da14e40a88dcd1cde1ad47a18e6b1c7e35f4195405986d63c740c780589b7736ec17e4a67831a3c8a530c6070c0a3aea0cec18d0dda3d142ce419b894206743d4819a8fa31a3c29587d094af06e452b44d58a2a1352071c0e314cd270e29b8a608c5318a44e1431f863e38947138228a03b132485d4541893e150280cc51720a940361b4901898fb31f423b4fdd8c0a1b727e7c68b1d65) (ReplayFast.packedGroup 6 0x397e2968e5e9d873b0c76b4f75836e3c147ba4f9d8aba155c2884f9b8a9615347664061813e018408747118aa61c427c8c57f1d6110960a284249f1f14c436e45478bc2151a7c4c2551365059e28a816709a93e1666686dc9ef301e484d90949e1304d478444e79e7a139c7c247c185e61f040ef4f7586d21a344d7897711f2317c7b5cc131e6d3cce1b483e09e33082467b4eff83ce344a73cc3a91cf13b3e2a98ece9cf31ab473c8ea09de314c47a34d5383ee354a6dac6871b693b4e1ab8b7a9147047c4514e998756322273cc76b1cc3051c15b8e989cbf04d42704e199cc21ea219cc6750d560ce480c4ae586c23f82393c13515c9150e67587088a83150439385431ff5384e1df8c509a6f02d424f8405028a3eac2c14d018af21432676c4b3199133ae30c8ed31f6d078e85381e2884b148c0298424882b384c20a44218a2a0f9424b840508410ae633282b898c3051c7ba42bb866e0aea609cc1305920c0400481de98bf1bc470c8d3698a72d2467d8c528efb1df463b42c78b6e1afc163832898b70eec1964c598d6214d453086e498af34041068cec989b12dc23d4c398d62223c80a871c971b16442aa8d490aba3f225a2cce306f233aa3e4c3170aa90aee1da86ad05751f1e28f8169828e05a23e2c1471eea419c75147839e321d9e833900e8ebf06343b346e783da15542fd872081d30634074467d83da155435d8dca861f052483c830e82af3f340f5800502ad19e61e880128c9f42dc860870487d32e3475143c5838641d20b3ce7902cd065e028818d032d0aee0c68e5e847314b47584001843e08e4316822b1872193c20b867d18ba000462d8d170056092462b83e903b60bc45fc40018c5a08e461c864f082e19f462e85c70f8e31941158d170056281412482dd0dfa077c0ed8c6118ae16bc36383e917f20bac62c86630cf21f143e4875f0f06081462686e707ce000400a82bb168a0c0c1e246e78c5a19f462e822b1a2e092462b845708b21b9c62f43e9940a318400f83e88f8f08ac2f081df0056345a33ec239187219ee1158dfc8c9f08e461c862d0456193c6308a051a2d193e3278b45047230e4115867b005e076c178821b18b519ee3278b45047230e41158dfd18ba107400a8ef10c5a2fe468b83e99bfa31742e3802b194a076c63282cb09a20fa43c087c70dfa19f433d86c70cc6316c1738c588c9f193c778c24918ad193e11c8c39045600943168d1701ee193a094c3eb003e13440944175807e05d40334ee780160292327c64f014908e611c8c669daf30e411e8c469d87093c11a8c629d3708ec1268c389d1708ec6334e87900602344614e47973a31d41188c6685af08ac05541299dae04a2093c1130cc60b5c0934e37854e3e42713cdfd09c1389672186de8f331e6426a4e218d6a14e47a18e1f0dc137c61b086bd065937be28b866f0d523daa6e8cac71b7f1bf45674db58de23e6a0e4c1c9007535de82090b296af1bbc77247998f3205ac5ab4d57838637a269dc1c30fad343e0db83e099ff06dc1eb4cfd8a561a4c67cc3691e712b963498ae4814f002c0534cf1837e39d266bc53906d6061a02cc53900b133260df8784998f0d9c4bb4cc58d661abc6e04cc18d2633e2318c68b0c61327e29a860c993706347ea4c6f86d214d43588f390dca1a443418a611d85310e2ea86dc984f16bc2f786a30db930961d68bbe982317847134c0d8a2210ac0c44bf38d6240146f44b7f97e6326c1038b7e97e707441098b7e96d334ec20e8b6889630d4c30186a909610a5e687829717e5302e1d086530d523bc2602c1ed0aaa3a1a5e1cdfb0c3e3312324c6990afe1cec4d287050e0e176c23586f30c912e5603d80a696c7132c163497b8d5605241d38521016a06342a0819e92e73804049490d8b222432499c14f008524c62d78fd88f1f33943c74677926225ec4b98677126517c60a8814d0781109e0a58dbe87ff17c4766842707fe14ac3074b5f8c1a182c35a8e468c6314ac2bf89108187030c3184b4b80a214646e889be960302ac2c0807e953f1aa43648b2095131bbc5ca4a77981a0b9471b49ff85c633024e8c2d519a1258e71285d312a91b6e36d8d4892bf0d8c35a832892bb147c193495982a20ca24a5c3b7155d25266c582d905b6335c7138c2e928714c41b4857b135e1a3447c8910810313ec040493ba09606b2491c53902a21ad42c69039038214343c28e250a9a40c448ec5d312373b3430649199606352468349158a3a3e3a489c51d1d16272a488c7070dbe1b842f88f4c9207053c02e8dde82cb051c1a28164833b06740cc87a892031f4c3a548f98d2223de2e886de91e7026c0518010911f1ac4390487f90fe2ffc16e8c0490ff0b6c1728c848f0b14cc2d547658456192237cc22b04411b9e07f80aa8db70c6c37346c1814a01ec0d3464f8016001c03442d18c9e0b8417182d1184d193e32782d305ca331a327cc0b05aa303a322c00b000e019a21ac6db086a183a15dc663057518ae2b281ae8c470cf482945ad837241ba2cbc4bb1d35162e0df8efe8b07148c773453f877a004a286c1c11dfd13b60908f9d13fd135e259850c88c7053c0d880bf034d11460c28fe903010df61be8c888247044c09143f183f2082c67b42ef85de30441698cc885df0b841688c2885730bbc6da426b8a6a14c426241f188a2))) (q (q (ReplayFast.packedGroup 6 0x22c2ad84c90a9a01c4140899d14f2203c23e8a7308be09c44374071803207f413d807104fe2bca038c2470032080413d82e705e601c458f8adb164617ac331809080e3022c2a6855b048611f42ae870b165a01c413f8b3080e31bf42e288c508be2c3456b85eb0c2a198c38640199546000e00180190bea01c467d807314ea085c5358315062e29a41ba8a6e80e708241068aeb062a0c5c56d837515f901c6038820d041626e2038c99d043229d200cc00304f609cc5598e5103da01c400c8317063e0be2038c071050629f2038c20b0506270200cca6f041626c2001c273156601c400c827b00063c7403989c11c1e0a144c94073899a009465540378dfa2c8a001c0d5042a086401b8247002e0bb41798ad515d6044c7218003141500de1238017006e2bdc59182e71c862b8450e8113000500de2a6855d0e16022c2ad84c903aa390c121847d006e2b9c577904d0dfa117c4c2403789920b9c01b8add15ae1bf44cf4037802e044c01b84d10b96049c5964037848e284c001c073006e000c71142438ab613242a68df70e7e10b423d41d596361bf447240d58996187c2ee85ba80e3006413d8273156613242f385f500e2085410c8aeb163e0b9c1798adb1646198c123809104ba37f443884d1161102465918b1b0c2a1bf42e2870c80e317d400c827b04e62acc03889c11372085c4d6824705ce0bcc4d589c50cc6024412e89bd0dfa16fa048c4c91bfa21c426889b4811f0a1450c407184e62acc01284cd008200443df80830bea01c450a821714160b9c18b8a0906ea283a038c5f504f601c41428b1e80e309cc55985af004a077c266804100221efc038822b003209ec10b808f050a2bca047c30305960b9c17980d5011e1cbc3b0828515be1724598401984f609cc55982cb099a28cc00c81d50bea28bc10c8997004a010400880830121075613d8a331ca2265c10c8a2f1c86024614289f68033132c2648019144a090c106820b145e265c72185f5101e27dc516807301aa173c0ea87590e620244571861f1e6909ee1398ab3211e09ea140c1f5209509ee13d8247050211744fe8a01041617e4728899288bb09ec00c829d0116388c397875708ba09c42e1445d9a5e117480185f914be083454c445d85960bfc180845d14be0c542aa45cd800e08a213dc273156609ec847828184fa287a13dc5cd04f61f241398ab305e6289c8478017048e0b2c5478ba30cbe2a84500825d00e2035454e86fd05420a0213dc5cd05ce09cc559908f151e09ec549837515152a3e31284cb202117361398ab30c4a3bd42e68aeb09962e8c0ec85bb0bf20804547504f84562e8a77ac4cb0bde175c2dd45cd8b9a09cc559862509963bd4808c5f90b7607645d14ef58b9a09cc559862509963bd42dd85d7192d3bd62f78c9684f709ec13e8a0e992f07f410b8a988b9b0a74198827315660c042e1808b04e2400c2fc908f04121732581c5f903de002c32f4ae39462117c51645cd93fa09f452f45c384e62e8c559427589964042139cae304e609d45818c97154511762e181d50b9a2c8a00cc019002e2892200c4c909fe13d42008ef5004e110222dc45b08b92b8e1bc8ae2a09b2bdc2688ae6992f132c2668c96a007132c801504b840229d2822c27713ed268613989a0a0832bcc1458a8e959709e45794a8795960a2c54350359dda1b9435040eb81d6339a810c4c909fe13d421f844108da37da7e9c161104d3bce26484cd109d34be2f78d2e9b4f041c2d14da3899613242e986d90d4134be26585d12001347630c865a80d7008427f84f500d6019c07c8438977b132426680231779310e01084cd00f23f4a5dec1770275269e5148161134d13de27a84f6975f2ef4129823d175d2ef65de823b1a392c1e22f8b068cb316bc2d8865888bb1174585497d895225f2607c1d904dd145628a8ef28a7714ec6dc4bd197a22f3c6cf845d1b452f465e88da708b62f5a5e8c45908be2f425dcd02103950326006800f019127fe60d8b6d02c234ba4e8c9d113fd29de53b82db05b20b7460746358e5618d2495c5790af624aa548ca9117710fe61fc8feb18853ec67fb8fca872f06dc855419d872e06720b2c52502c9018625b8060884315c42104df182a237c24b1c6b112c5385e12e8e169f1f1ac47c74eed804a3332763c261140928861328a20810f021c77647d18afa1f4271cce0f0b6a38e22f6c5810bd92ea60a38ba89b1314947d84d758aee3b1a6a9c6b30bea2d72679c0211fcd049e37e8126996701d44b94c9d805e0bc40ed4c99805a0af423890971fe90fd62be83f49847308c6b943099aea0c246c44c5798ae354c65981fd040a32e262bcc9918ae08241088cf29933326464a82171939354e0fa81fb1aa507e65bd81f919a507760ee81db0b62412235cc1590d7140c60f388769f7f0db429c81b31f7d40862bd85a91f4236c629981c49b4b13ec6e54c379b6230dc6d250199d620bdc26e4b9189a22e4261bc4d1186d40560e1906ea013000463946238e8a188a7fdc1c320d93fbe1de82ce969705145a54fe98362053477c4fe18a6e24322c1c33d0b05348e1cb8d22832f14941ab81969fb3204c4eb89a49fab0efc72a81590c55398632189ae99a31ab41d48e6093ff33444ff82dd19a13eae10a820319ed3d261df8f7a9daf3d246dc4e5f8d26397a6bbc6a91aed) (ReplayFast.packedGroup 6 0x33cc77d47979a4602e43a8c7970ea130ae83d88948f831f040ed42818d6a0a02609c6bd18b530361dd8c8480bf0d9c02f497988be25e2335c6af0cd51c9e296872681e703cc77e4b0598260b0a48cc53718190ffe2d783fe8a132c1448c44278a12109a5bfcc5f0e09013e0278b7e884b127c21247978f2e30aa48bcde31fb10fd605980b7122d04de09b83f4941b163c35f8a0c9857111c72f491b8632246a495c6b10a621f94495431f8f661a2c2bf852b0d623f2c3778c2b063e1b7430c8e711d5a19ac2dd4e5f892e3e32143c36b0d260a1a393c13307e90a1e733828681a303446e242878d2604d472f836b0e4e335c14386de9dc71ad41af86e29a071bbc77143098612340a30ec61d0c8d39ae1a88f209cbb1eac44a49598d6a2562720ce3b065538962c08fda9c3f04c40eb83009c271b8470f86e4988316fc72a46418c82310251ec579095a3dc2315ce1302b20efc35e890b0bf218aa485c6bd077e242a0d4c4fb09fa06a24fccdcb0c723bba13eca3d148609f44fc4e2384d22c2c1364e1984d2394c13641a98e3a15940d44df18af62cda65ec5b7197936960f38cf681ab03547e44d8d9d763f226c0cff7019934862af81a699e7154c0d34ce39ce215747664cc7a14a183265ec5b90cb51e3625c87da84f73bec2a9827a818f3fc40638010817f02fc026427384e6410a3a4c7490f1932ee0e083da995b08647a04a6d8a6e0194536405f8262017a64fc1bd198d32561dc83da99270d845894c8586c23972053c005014d31f60e1897690db1ac43f2886c98f72f5c11e8bb682830d2c0a04c7795ea1302631c54f18b315843834c5382d2409c6304c51a0ba3182624c5ef0dc930fe1dc835b07ad30f65d186271f9130a61b489b097ff0d6c4dc4b2b9f7205943a74a039656280a5fec3650d6a2542315c71d1c1e18aa5dac5810c862cda5d7c5bf1f912ea61dd8539201a26c25d3c5d70bc21b8a5b1c75d044e2a3a4bac1e706863412051c0a312e92cc60368b7a9657159472a48f986b61a3473388f89647026478048f986b61ad47a3868d135e1b7c196853511f23b6258fc36302b20ee435a832d12be3a540c781ad1e0a37e47124b1589d21d4c751441584e2099c7708d20863b38c46a7431b863a0c6c20a41838a6606d40a68182961b3cac43c4b0b805640922f4c4a30bd12c1e60482e519792406296817d12012bf6115902d12692bae16682db185129ce7e68cfb021102b6002800b015915662ac8a731a3d15661178247176d082657582090ab22bcc6aa81f51a092bce0fb8f1895d7334c65f821503fa2d6c2ac8ca084132bac5bd820916ed2bae1078ff8926b24d4575822f049232b2575ccbb047a328a49ac241049e24d2465c85f0172232a571c07d044e37943844adf86d240ca551d04903bd14562b8851495330eb41d2889a952739143138708951f087c5d34a7d8afe1bc4342870694f3324c1178c9494eb090411a8ce2923f0eac1d6891e94e708ec5e04a6f975e08bc124824717690cbe2db86bf065d29ae29681e294d33b143704a5f8002318a360c02119e61b02110c221142202140d341e38afe378c0f18f9089c715fc2714a3383c63ac2518cd1f051e35c2517c6191c8102960078009014928962f090069433140c2808328942b267c29c8e6a8c2b16bc7c041398c2a04e48344a0f85e643023bec5f51ca21df2505c3bb1be128062f78c9e93833694734487f80a20d04629477d82a237346ef860e85c700f406680cb03220b3c32242d9852e36a215cc2d90572280443f800905890ae616c8d79057216cc6c682e283171ba40a4818a85bf0b643be82e31c7e0b7a3bec9c105b31df41668a0b05b20b7461e8c1118f51df663b877d05a60b545ff8c111909282e63b82db17f9280643f8bf705bd27f660890290dbd0b8e4fe82e305ba30fa4fecc8505b231221cec581073927064e0887f1bf200244c249c1805e35e42d981e08d73422c0ac81ad0d720b1c70749b98b7e320a4d8c6b10b7e1c723e1c36700d9017e0de805f0301053e0a787c2935315f42958eb088f3190c2c08478927706cc0a6893b1ef9267e1618f150cce25424cec1b91ce905963a28ba9023e059247ec381110921261ca83a5075623f21a9c35306a20cec42449938a720dac7a7498585da2fda4bcc5c700360f9a478c2631bf921c62d789a88cd719fc335486f8b0211ea3b0c5d70c151d662c084768eaf14d421d4731874a0eac478472f94ee35e44e8470d868a362a347c0051f49065e05981968cc7028423d41d59822075230ac0071f1517fe2318f6c8bd735e4195431f8a560c7c34786dc8bcf15442d345d59c3234a22e9c38910a5173e1c48826862b0eec18a45cb856e36022e4d0311a0d171602b8f728b8706347f145bf91060e242df428186c60a0473545bf8dde239222ec0b711a1116e83d8864863f17542e98eb0862b0d8c3dd42f9837a05444bc428583460f02141c6b10a62281c140c5d30dc909ee0a681b5035109ce2cb81c483ab38342f0869c824f2eb4628411398fa192a06ac55d0b2205441b285391e8631647668e20812313345b1408b85ba0b6c3d3407388b62c1c58a407184fe2b7a00cca3116561344585400384f609cc55984ff0a02000c00c81ff00e201cc06a825d0bfe26ec4e34073803207d45404071848e00640ff81f5053a)) (q (ReplayFast.packedGroup 6 0xcc44a68867104a214c43286a9126d25364a688ed1297252c41c494d8ade34a43d48e891cf620ec4a688068a0f33ec283420b82ba08341058b4c8d97235428b8db90f5a1e447a086cb0cde2262710c89310e6217a3c1c8d51cca21dc42987830fe536263098d149a6f23544728e7f1069317e2b7894d80a2317a0c5c825031620e249bce7d1b1110567d4841485fb24dc4a64135826a14b434983011a6e0bf26d2c1e70762341a62fc51f028a3dbc84944e185d6317c2704d3785d6389a690c35b05f934460f98186998b25446628704960b1e9c16e8c2c8bf71a344d78369060217ec7994a6d94da0f4c6be4a6d82a21ad41b38959065a29b471f8bfc94db05440f98cd68c170eec69b41939bae29b2005c60f1af617d43058e4b1bae002c05385b1032524f65bf8b04863f3d2418f45ff829a06c42ff406980d206023e5c73f0f960bea095cba1127a29ba05fc0651fd23d2c29b814d03623a44098812b06ba2a3405f496f9a923692250c4a112dd02fe0088e29017d31e61a18c86987f3c240c08069001a298c4d985b3059236ea171c1ad018e0b8a4fecc8718aa27f40fb8c4a88c705340f581ed151a118c2d785b70a5a1a847674b95a0b2394c3824069830a14dc0348009004a298a482c2f71209069e7e687bf034e099c134864317292bee00e8ecd1c9631e43054a8d8b263f346908d488d5f3044706802f2171086e59c8bc904362f4a2b1cf331a3626bc34686af1e9e3062246c6b31eed00f60d983b906c21ae2013c1b3029a0ee472c81ad1d2a30fc098856306c20614546818109f214dc1968afb007a34440408069055a12340138478974706cc1dc836117461ae20f2c1e5103135b65478ae30eb9040e0818438990b38146424cad8e8a1f1a607c2a31aa9242e5208a451216081c67b490b995a2902227c3d9036e0ab2093c3bd1216049c7ea41938452303a03dc07b03251136227844c9ac300ac7d24d3798520f6a5d1c1b71745118624b846090330d1440c43f78d2a0fda4acc36512b129ae76d8a6a996711c4790466b8de219aa09ccfdf027121fe181887e85730b2c15c477d8efa2782615c6b31e7508fe11f8cb294f30d947104a7594ea29e216fc2cb05bd30867b0889480c714dc03143f787ee138a5a0d0b111290f7e0288b4081970d9c1ef40818196011c040832c97470ee402f80ba928339dc43049399936215248ecc211ac213446b6479583ce087c674478b8d2614ac77141c9832a07223a4c38911d115c6615886088c30f942b88460893f127c1e046c5937e20d22c3cba31fb5018e1ae81510262018c0c34541905e276c46245239fd61f6436f449f8b1615340df906f0a6216347a18bfd02a22472211c3e506a2015c2918749084511862028460884b1e2c7cc40b592722504202849f0b0e14940a280b51a6e10943ca86c50a8132ae6558f90a09b05845a3504b90c23d965978834909b0e243f9416780ae059a0aecb4718e2084c61d4045808a057240cc6ab1ec91fbe3f7805100aa21323f7c81900ae1fba7fcc25d1bf917ee13182ac83e739442fd80411af633ec1b181f31ff13f1e2158fc6a093183429a8a68a067187c12e85dd154539b647b8d8c9313132c37a8c590e3924be4978981130e125c4c44193814a064a62cc5910e323caa534ce6d14d11d662c08c590eb1409e281818696ff19fc5bf48f78bb223da4fcc63f13f14096312829aa03b2d7c4f04d5396063ad43df4b5f8bea35ec0258b5e83e73d0c6a981f29dcf00147734f5f80fa096c81b4f2b8ace021432f448b8bde122a36bc02517ed1b5636a86d71ebe24ca261c3d5056110460128f6d086e130c0348f2b08211ca62a887289f4f15447d350118c8a08a25afc04916bd403621b806c9ff31b9429a806c9fe3344475a8cfa9fdb07b40f585af000a077a7f1c6270e353f6e313871e9f5f18947d74fad83ce2262700c45f1c0117365fb85cd1c31331e2598cc685430a844524b99810e2e627d2ca0503b6077c1b486910dbd309e2db8c26844708ac1114f859f0a1b923b9c0250ee53e460ad832a9f1b00ac019847c9f1714042ae871a98b706d462d4f81913e2274450842111a900fe01f8066926701a4036853912653df615188009ee7200415288a49ee30ee41ec409380ea08fc0494f2b807a3caa7b6c43715d9206e40d897d894e25f27a7c5dd04c626ca700c01b12e60f9a04ac01b0496117c4bc8e0101293cd608382ac9e5703bc0344aed8bde3d6a40dcaed10353c862ed8fac917722ec05c8858811b02344604053900222d402988349e3b377428a448b8916379a78cc0b7114122ae1ca88aa98b7053462d4f01807620da41ec05100aa20f23fec0b301721ff277dc85910ae0f9442e4ef58c7239b2777c7ab112d2e6e59788328c53187c3148b99815e08a2455c3ad115518be43a88c10c5e23925c5cb8b173213445cd45b98b6616e432342af84560aba48bc22b122e149c2bb873b0fae1e3407e81071429399e0ff8ca09c07286c0ed802f030133fe1dc8cfe861b0c3471d4a158456353c5d08ee11c05078e1b685390d16078c50a89d09cbf06f41f04d238ed631823dcc7e31d921ee249fc653127d33ce0dd83dc92770ee449d46d18d560cfc36845c18b823fb2055c0ab0afa4072642cff504e1317e75b8e048307047c0c1490f8cda1aac19f890e98b7) (ReplayFast.packedGroup 6 0x69a0c7c2a30fe90386471818f07aa0f3c029829306e60a4474a908b1d9e1c446fc80e08527055c0c783d5079e0d8454c8c88831f238c0c782cf02ae0dcc1858292859f063c16783730772055c4738f7d0ce10b3e0c781c7059e200c43183e9106d0b3e0ab818f0527412c47342198fd62cbc3f841a99dde23aa0cccdb90f52239c0cc8860831f0d847be8219031d05d67be8bfb189e40c40f381211051055e02981498cf2004c1e7817481c309641be405380a6163419880e106d20d8c1b6853102ae0f3c1ea8c291d0638a446a813d0292221c41c8fad1532048460a414989da05220abc05301c20d8c1b4858d0a6238a40ab414982921faa0abcf7d059d05263fa902f0fe5038602981a9079e0f5447182930fae2354198837701c205241ad81571532341c1d783f183ce226a0a4c3731d26410c55840e181c20d6c0a443778fae23542c6836706c214cc286827b0d3e15346a488e70e6e0eb433a8d9c85271e241498e9910c50a4e3c482910f121f5c46a836706c21e142df869f180a1c7c39b8efd0cea2fd46ce82931a290a464008835032e21820a4c14910aa219c3f888251d4241cc396414982922cbc3d588288293201c44d883b02922d820d4c29106b6014c1988f7d06ee06a41c883d10fae086446a8cf703ce225c44d83af9bde3eb20d4cd5b075a06a21bbcf7d05220ddc2218d5a86ef014c1b3837706ea347c6a88d5305ce10346e98eca874b0ebc1d48854835306a444d429180a60a441b089b901c20c2e1dc8cf281c30cc458a894d01c22194429886310ce14946124291882a16341b9853315a225bc16a41a9874a0a42029c8db00a60f541e7833103520da41b1836d18520c2c84582c10b9630a41b6836306d21b2a0d4c61306ce0d6c21481a907e110a647287bf112906a63fa842903ce0e940d485088c27239430989b90cd212642e5c8990b96221a3dfc8e30f2734a43d68cad10691b2e2b783890d5f21dc41388890d4f147c85846739076147c82887c6854739e43f5405380a60a8c1b1836106b60cc446f88811066237429289b9184a2382151c36306c20d6c15183b9077624da151c36306b60cc45ff82e90546184c4768671875a356a309c56f071222146bb888885d3201c1d682e88523079c14845558546086467b429199de1efc2aa8fcd1a3235641488be48afb2014403876b0fd50b5616a8898885320143f885c30fd51056151884d10090fc662f87ea85eb0a8c3fa42e9900a201c4018c070fe50b8e1d2889285ab0e2443b405380a6236a0c7c61319ed014e0298f7d031e0b8c2218f7d05aa0da478a8d5106ea356a171c36706da393c0f682cf99ee3eb41c49030831f3df40298331031e0b3c1de8c290dce0dcc47182f505d20bcc76586a71f2633dc20681fb1cae1b2a167cf7d038e31d20c7c36706da3c5434f8e4f03da392416783bd1fde06cc0a68553031e2b341718ccd00390b3e7be844306ce3df419887370d4e1e4c1698d508323238446f88930ed620ca029cf7d0886014c7be82cf05aa0da46ad81910f7e155451841919efa35cc67b8fad0dfa35bc1f88673058606421f8c63b082a383423883f12022099a20ac9a911aa04f461142d591c61da447342cf86ce0db4167842911d10b3e6b9821919ee3eb4338903084331efc2aa8fcd1a3e35c41488be680a7014c1e881759efa31d2029cc2900a605d43738f7d06e6356c20682e703230dd46a8417580a630a419883670b7e301416a82cf0aa6064420a88d5043205d435788dc843306cc0a681ad1e0e08640b78800882b14b411c8e0d08290b562df8c050e6e200415186691ae60b546a84219843223520b7c4a71181014e0b78c290afa3acc0298783954e238a029cc2906e63acc3e1860f00a62e0a2becc2911aa15f40ba8d731ab61e0c33788dc8f070e944b046af91be224c33781e719e915f6614857d11c51a9e636837518d115f669b889482df30a42c8833106ce16fc602816f07ba1c740d986a711c61e0c4c58d88843315ac3a486751e621aac44a416f899214b42be8eb7025a1abc0be816f15f5082e0e183dc82bb05741058b43043231123dcc03119091cde43b8da510a50fc67138c6107e2399a207c40b081e12fa39ac7ef16a10fa60288a5481c3051407088ed07d223a2070c3310f72235439d8495028a014415180b301c21cd439b8df50e8a3a8c52888ea94ab0a8c0598b4700ce2f723dcc14514aa1ee41db8888929b1fcc40188070fe225344024b15904e1fac41b8839104a20ec73d83b70fce2c545df4e2983da27846a485af0d66295c36e4e2798c22d6c0fa8b6498c32ddc1f88cbe881b33dc65f83f103f62ddc6b5864521061032276c8350a322d34028851909da21dc629888898bf20143fa880318be201a3dcc887110a37bc4444769906a239462f889482eb0a8c41040678c8a382a021c507003a2a6c0ba804300cd1cb63968a508daf1b5c65f454587122222185c30b10ce2094630886486170c2c44c88ed0a7a20e2185c30b0f722252185c89b107622240f383b10a8a3d4416987690615318642a876b98c20ecc3b58fc48f7305243dc8ed098bf31841d98ec90fc63e1a4a5c8e911da252c4324c078a3a2efa5a6c899100a23b46298838926f24dc46e833111d2200c4318c5f106d24de19889371066220442f88df11c225362928c06926f))))) (q (q (q (ReplayFast.packedGroup 6 0x201444c886511be3ee41d3818d033637d474b88d10f52235480d859b0a5a22dc46284091cae0fb4255817708750186030889681af1fc43fa80d71005033601181b30b2200d406689551336258c4f08f7d02e20f4c61c41719aaa08245688fab16ee05c401286d481d3396c447901713610336066889310be237406bc34301d103364718861202634a2011c0cd004600d412b8c95100220d402880d71dbe14c435a86e5201a2d4206bc8e300a20d5c5a4806d0c8a382c70a8bdf21062e5c06b8861190212bc3fe425784fe095c0668035192a0a8c46d88e50a3e3cf414987a885471fc440287ff1a4e201a149c8e70906218213fc257019a008c01a883b106620e42b78e77192a209212bc0cd006a2c4a105c35706962212066c0cd112905060f3887e819b008c01a8c87068220d2011c1410046248c066402391b6050406680350c1624ec7be820b04ae29b45218e6f1b9a008c35a81510a7238ec720893312320bac62b420b91ca15bc2e98e7705be2222066c8e50282033429c820b029a2a347e188948417082c47340cd82823b044308141100202cc29c8b8d1d8200d479c82df18aa05245f0903103ae30440668c6f08a1082e4008861033f1ba40598a4911290506471820b028200d40cf88d519760eec4bf88e50722047c2b988e6833f1f5c0a0418591ba23a44318d2711d505060a0803504162374474856f192623ac73b8c9510c505061058035192a082c14983bb05460e441dd8151006a09fc42f87ff11c206347c380b30fce1d4c0cf84e9056e22047a988d50ae6050408f8603030a14dc45942b7869a2efa13fc03504fe1754430427f8a3a0eec1c88151100e09fc7a988d50ae6050408f8603030a14dc3fc42a390ca201481e88ec852700d41ed427f8fe60d34174420b91c6059e01a8166834f1ffc3b38e2082cf31e444a414998aa312c0fb8c8682831aa433786c91f0d030e31c8dc11d8a3f7204ec83d170501860f3855480a71d9c43940498e92014c1c4845a808720d444a8e7911cd00d602180491a76070c01a83691aae39d42988fb51dbe40542a884b3013a3b7c24a836d06d23ed473a836311aa0cc441a80610a32030c02b83e5034e13540b384250f39030e45c888b1cf221ea04ec2a910da1ac47e48c271bce09b41348e23013a3e12030c8c5111a40bc43e403591c600d41ad83670086012469d88d5098e070c28b80610df615ec7fd8e690d4a37b41e28dc3092a10d455380c3028241c40a4888b150a22320a4c147116a015c27988cc8283070c73486a5086a13d42bd835b0b1a0aa437787250cfa2cdc1798629003a03e413340c38a822a144164061906a34ec46a81c3202a41b455388e50cde225446088b500c21b3a01ac04300920aa401a88e306e634ec09e88351a76235428b8bff03860cc4061857b041639a43528ded078a0c2c18b8435154e19740a081210291050660f8c1704fe30ca061cd3b11aa1a7c80a860f154e12644438675024230d201ac043009234ec46a815f06c200d44ed898311061d2428b8aa70cea0b541c48ff3116e1504030cf1d0f9d012646d8043028201241b182a906620a4c0db83b90186239c47188cd0176147435483ad1e221204553806111810a4e0a0804906c20d8c0f2c8e702af21847b288e2809322540a0804906ce20d462888e6809322540a0833102ae079c024888311ce39e441a4049808606dc024836d006a183c23187831a25055e47388610d5a1d7a0a0c8db00923c3429f833102820da444a88e301d221820a0c04900260e44786853f066205041b9815302ae21dc4148cd910a9055e41a8157034f048444141579d7e21820a0c04300923c3433e836d006a2a2444a88e3154e3bfa024c15706ce0d6c1b480491532050441c889911da23a40c7cd231f2d05060ab835b00920da41b38141112e1da444d41418092055c1b388350ed6239a024c04302ae012415481408093055c1ad836906ce010c154818f1072237c44c88e910ca01247dc83a70e9e37243c88ec903ca242a0c7c8db06b60d9c41a8175108e21520bac5c310c1055e24c88e4829322244298dcf10f505060db83bd0176001c0eb809d08a9014e1c488988087010c1b4836700a6200441a88e306b60522029c05300860504473857b06d20d6c1b380130cf219f439283cf20860bcc76541498a4a03820a0c04300a60da41ad83670292239c41a88010092038662988948093147c29288dc8087014c198815701c20d8c1b6811511aa04f40218e7507a20f540dd88e7074a050402487f31696214a024c519074a04840248c1c82830e944138829104a1ab415b830e8087014c070836d02a60d8c0ab88e700860f3c1ea814082a7235408ac4c90a5615fc34589290f6629f43838705213a00c46e085570c863fd408a848c82830eb441a851902ea133c09e81211801010e029815701c20d8c1b688e70086071c2c9814111aa1324295857f0d1624a43d98a7d0e0a4274706868f128a00c46e0815321320ffc00e4141906a14640a081758fe6314c43b41418242063c0a087410ec6334444a404985ea0aec430404380a603841ee815706c60db41e39057009205d4070836d06c6014c46a84c90a5615fc34589290f6629f43838705213a031470680311b821bcc0a98ec507fe010a0bac4cf027a05d2024c1ed03d616bc002804903c2) (q (ReplayFast.packedGroup 6 0x6ec42040a791c6029c063852518a6020447340c780aa029c04087ff0016201c1d9837b1b7a19b4382864302d215b43fd40a780aa20d2040c05300aa009c00580350a7e004c5da83d301021c9433688250fe2218c1a28a4b1aaa036c06c8bc917de029c6bf4081804e002c29f8055038d014e44a88e300aa00d40408053032a0f1c146870d0fd502060ca8055004e002c0408ffd0e4a19b469980ea8103009c0058195038e1c943368d330fd9015602a800b13b62374013800b13b606cc44981a710bd015602a80270366218202ac00b13b601540058bb5010234346fa87a90b360a4c46140818fea200c3fd851d1e2d01561078894804f002c01a8149004e0f6c0408055077239d442f4055806a002c0138e75010201540a480cd018e1ffc15c892d0282210a066c809107e033447f4081804e067c04080c7801600d458f83e10d1a26bc2fd8adf120a18fc31c809d983216dc8244081804e0154005819f0a7e2c7c04081530ad61aba040c0350571015600580271afa14e401a819f029a39cc7df8a8d0ac627f2013c055004e23740638055013a002a02ac081006a3254063800b004e200401a889511b615ec821806d04ae0d0c5bd80551095031e005802713b6236a04ec57b208601b439a4081900205240058081018e15ec821806d0c1e184404e40c78292009c42f40818016009c0a489db10bd009e2ca80350016067c04088e302ce0ee41d686b9004e20d41ab8c7e804f05641dc8e59035a422c0138e948103067c005853f11cd009e0408027018d067e43081499002002c0ca8149056e00d41ed82bb1cea239c0cf80b3078e35f45f0820b01922b14673813b16a217ec0288842857713941e342b791c6200481e814911cd0a4e0b7859c841f239c46d904711c5052601a800b1e1a0f8433e820f0af60522107c00b006a2ed41074149966e098c0a4420f9e1a0a4c10782b70a6a09ac646829192fa0a4215bcfcb032a3ce433f86891b020a8e0598be0841f3c34149867d054614d429c88170fda083c44a42a38d623c3479c8d1b1e2a1fcc19a87f4852719f45448c8f190e081462a4291930212944c3427f85c2334a12bc15f006a08661a080511661083e1a080571661082e01a82de841334145b2820f194107de1a7903a833f14ec46a419785863c5433386e0832327447568a7683172bac6988c2c82e32cd458884d1146d05a63fa88070d4e1faa08cc30102320bea093c5cd210103ae41b882900a6209206bc1bb03822dec6ca806d0c8a382c6ec865c819b01441a08b7b19f62592033c0670406083c68987611941019e5b28b8303ee1d845ad404b8d6614d47e0403f806a0f62011c8070432200a005c023009607042c6803f001600d47be80cd024e1ad429890390dca0a0403383d315a235545af8fab15e62ddc65f864503ae0bb47c84067819a00fc01a80230016012c09390390a621ad437281bb038220d4400805100ce035c5628e4301d60c945b28b7b05da053e0fb8b5a81af21841db8b7d01ae2fc2033c86701660eac5be806717e1049e0e081bb1002049c4718051037607041ab814f02d22dea093c83b104a40f441b40cd8046012c01f800b006a049c0664169958a03aa093cf7d037607042c683d315a2355409386b50a6240e4372828116be3eac57986d716ed049e1058126819b00d4011800b0096163401f80cd0d6a14c481c86e50502295c5af83250cca0552066c0cd03760704473812700a205a456280eb04162dea0b4c1c10376049c066814f10c622141db80b306962faa0a7c051037607041ab8bef16f601b46ec87fd10c1049e4138837069a2c52066cf7d037607043f888070fd61fcc1db834b164e3552025c04b0046033401a803f038e0ee40ac8801024e1ad4196883500a20eb40f98b7c824f239446d856f1aee238a066c0350046002c01f81b30096054406683d3024e14e435a895f1e862ff4140832d1db235ec71f814e824f218446d88e5076e245447140cd9efa06cc15180cd0d6a14e40a88ad315a23d0c5fe8281185639042888e3f1f8e1832074cabf157a38ea066c3d90722238c3768f950fce3abc3a98d0d10be34a4432404b8016239a01fc00b007e008c0dd81c1112a15f402586ad03161dac06640d78ffa376403640cd8f8a2192025c83b10ce0fc41a083b1201e1d3c3a28ec91e4a05a201fc03f0016064406b8895019a012a06bc8390a3e2d32066c76b1069012e40388ed0ade19ca01fc0230366002c473880110c2067c472400b804600d401f83bb00161e2464181c11d6a154402584fd0b463bf418a80cd05221f74431404b99061bdc2b0855d1d6a1af42c88c13175a34242fc8e3b0096196c2d0848e819b1fc43f5880306ae0eac6c5400b807e008c01a800b024e071a005c03f1752282c606803511c626e475a8c831fe20afc5d68d090bf2157437b804b0cb616ec7f0800b03b22a9c030ccdd1b22083c5c1403f804600d406681c10f1216447be80610a621ac450386e5171a03a41e98d5515a208247d58b77004a00fc36a40619efa05c41e98d5501ae01841a18357105105c606b86e702e2215444b8197105105c64ba883710c60d047ff40cd804603340e383bd11ca00d40b889b119fa235412b889305c640fc41942579b721eb43a28801106a1f1c44a417191c6236c40087931129033601181b3019a) (ReplayFast.packedGroup 6 0x37d40538165137e215206fc8c115e222d2068c0431105014643b88530a7a209a021c2cb009202dc0218153022a04f4005803512ee06dc2b585130b322c143d481211bea0144053cf0d014e20a2021c8e300160aa401a804319fe034405b904a81b739e444a404381a21c3c05b804281a3012406880d79e1a239a068c04911c6239c29f8570816f002c01a905481670ce444a404980160aa401a8d0f001602dc0e188db001602dc0de80d111ca002c02480b7037a02cc67e80d711a902ce00580b7037a173c28f80b31e79035e0598db881a303242b788e48193014428f859901671ea46fa80b280a3209473b883a80930144024805303090126005803518fa032402880490016238442f88df193e1bac41940c980a2012400582a9006a0f641c8800b193e252c48a883b1936219a028c05300a102de005803512ed014e005803518f90146024800b055200d464f83d90776014446e80c9106d014600582a9006a0f641dd83910092327c028885f10662cac449405180160aa401a83d907760e440248c9f00a220e444c80b710c901460298050819323a443185c3112d02de01a83b10a3a05943a787ad1e7e3dfa059c86107561b12053cfb91049014e0ba883480a324e441440499106002c154803507c2070c028804903090146024800b055200d41ec839107c2070c0de805111da219446f8aaf1071014600582a9006a0f641c883e1038606f4430805117362382028c9150a8901264dc804880970a4440d8820808b1acc62440278c7e2802011c0b3016e216a007c57b0d4a410c25f400d8b8e3802005c00b0046009c01a800d0b1a14c400786b51de240e414086e50cfe01141e98050808b002c011803507b2003400790390cfe13944ed8ef1027a14c4140857b0b1a0524190809118560332007c00d0016008c4a18023001a009c0dd800f00160f4c009857b0a62276c01a8115027a065c33580530d12062c06686b300961b9470885f302820114384825911120eb40aa8508808b15847ce849301920112029c00b004614c401a86df0e0a1b846c386391d89003e298800b0af600d41ec83c71f961c9459b8fd10bde3bd2006c8010016008c013803500a6139435a88d5014e0a741e988f901b6071c09e859302b20cb419481f3012238ec27c853501d61b7c33686891bf20034007800901a237140f78d0903c23f5c05885b50452059c06b80df098a0a446cc8da9051e350a06fcf2908f2125406f40d78e721ebc06b416782ce1e9c045827e82cf20cc09083de81d7361c76c40db91f21ad429c815117fa2564196867f1af23442053c053004e00d47b881c70046002c5fe867f0a720a047a1815112a6057c01a830310021b0c37d822b0792027484380a7098a0a4406d8d8f06b21db43b8838e814f14e40a88f43050202745fe867f12a600d40258dc1014e1c2206dc4c50522363c16682db1b0635e461840a78a9a14e435a81510a9614447a18f9b1c8229e46bc842b1bc102762ae85571d9a3d32029c00b004600d406d80530d1a26bc56f863f0c72098c04e4053804e036c1e980a71002002c011803500a606cc08a813d02ce3c54075804b03da062c44483ad0b91059e36f8705145e278412c8263032222241d68d0702ab366c1458d3880a7009c06d83d3014e20040058023006a071c29c81550d161a24029891f1292407c284405380a621820aac00b004600d4662414191120eb449f8d9a81d73c5403680eb03160eb46c58c2f1fa62df2075c83b0432226a06dc027014e002c011803507b20f1c0d2880101b603ac34689af15be318c31f8639145e3b1463b8d1b13c214d414882d881d7002c06d8027014e008c01a83d9078e06cc08a813d11aa03ac0a0863f0c721c0476286e10a6a148c44a883514f60cdc4414141806a002c01180a707b20f1c01381b3022a04f40aa870481d700d40058023014e0f641e3802703660454473813d01b606940d1905701d618fc31c814104d613140258a688283235409e814102ab3c540a4c18b1105050636f8c630e0e24445178f4d0a6a2bd42fa852309360a5c61b40eb8e0a1c243448f150aba15847a6818b009630ac26284f9091e197449f849b1b51036e01380a70016008c01a83d9078e06cc3218e61210e1c1408a86f30de21a2484085bb00961cfc5ca847881af36e44a340a78016008c01380350a7e3c3400986ef0d62071c1e98993133e25445ae89630cd639c405387011f961bbc73886b113263ec46f38e18814f1bbc84f405391aa36e43d48df50906403c44d4051806a05545af80911431008e471800b006a014c05380270376276c786802307a6050406d805106ae362a028c1bb00a203ac1ab80d70c8a382c14c8bee8283276c3f683571b160eac40540eb80a23b4a011c023006a002c01380531e1a029c4ed81bb01d60d5c60740238016009c0298f0d014e276c0dd802281d71fb406dc825207a20ea053c8e3014e236a066cf4d213d029e02980a70016009c0d98f0d100220d406688e70d5235dc787856d0ad61f9c46088d51d5e1a6480d8eb31169033601a83b91e1a239c0fb8882818f14b470690a717ee08e2053c00b00a63c3447188e70d5220043d188608103429c0d5827080a7014c44a40559daa3062029c08100a6015401380a70376248401381bb006a031c1a2892507660f1c6c540c7804e))) (q (ReplayFast.packedGroup 6 0x244734005800a05341b3813100be01a2004c6c3029a00fc005853f00120d9c098805f187d00260a68fef0aa62b3446a83bd035a002c29f80090d8600fc1608f070d3e19d4059811f05a23a145538dac8177002c43a80bb02ea05340058875077a06b41c38f068177002c1b388e7077a02ec15683d682a300fc44a413387221c7435e8848825b29bc082c26d10e9013e0278d1f047a35ba076c46f0fb503a61378b9f10e903761a885c480c7018c0c940d78ade058a067c33f0735031e1d18d850fc619b43a288a31c79013e11782491a95012e0258cdf047a32ba025c235049e352a013c6ef0d7a372c2968027019e15fc3848a7d2001009e013804b009e0be4042c00b0559013e76d803d8f6e2292013c03d004e0ac4025403d8016009c156804a804f0544025852d0992283435f85b71db615fc0638027007a0d844ed81bd007e2b9478580ed0bd617f44658994804f3b6c296804b009e1ecc06e80270afe1d2c35f815101ae1c247ce80850e51037607d80f706e1013e76d857f02a2009c29684c9025a03a402780dc81d31afc48685f71b95013e025804f01af190c155404f8afe162c29684c902a2283476d84bd125e2c640a884c90a5a1afc28884130bfa04b42db8d79065e035c1e18901009d037638487110aae17fc2fe83c3065d035e35f8e41196a0b1a042c105020e29fa027c1b11d221702025c1510a5a13240258a6b009e021406b8ecd18ad035e0a884c90a5a1d6c042c6bf0619013e0258a6b0d7e054429684c906c2013c2fe85f5062e0a2453880e9041a2bfa027c365009629ac296857f009e02145dd8a9b02fa10cc26e408594d6183c54d404f809629ac02780851a9e21d2042c04f00960d94264852d02a23c0c7668a6b0afe2b8c49a85bd19ba35ac0fa8d12809f009c02584c90a5a05447818ecd0d7e1444209804f0afe1bfc0428cb300fe3b7426e40858096132429681511d9a013c37f8a6b0afe13245e18ba110e9013e53584df02fa0072025c04b0b6a420476d857f018d012e76d857f018e190c01381510a5a15fc264804b04be013c11c808507f9013e02586430d7e009c0a8852d0afe132437f804f00fe3c0c288874b082604b45528db2809f097c5698ab5176609e4599404b8afe009c321826701ae1bfc025858d0a5a13240a88a0d009e130425e80650cc1035e32181510a5a15fc26484df04721ee4042cf030aae1c1a027c52d0992054450680271db615fc37f8fa1009614145698b19150627d449780dd009e28e41708882809f14b426c8f551001012e29684c902a2283404386bf1e0614442b3874b0826021476e402789923b6c29681510afe009c853813307ee0d8426f868501ae055c36d87b3089238ac3e98acd0e4e012c00e804f020e033450684be809f013c5c0404b82a21c9c2bf8449159a059c0da81b10095059e2bf8151004e0d845668167092a2ee20b3c52d02a21c9c2bf813307ee137c3428157159a11240df857f099224bc50680cc82af15fc0a8802706c214b485381ab159a1c9c0ab8875037e0acc50a41578e4e04cc1fb84df02ce1ecc2bf844902a214b40138361214e002476d8df902ad059e342857f0dde1af438d8ff70a85055e1778881111221f443c888510f615b425184b081bf2ce45d5821317a5035e2bf84490e4e163c2c684bd125e2c62065c68b17f900fe0058875007e0d6c0c2403f82a63c3447380cb007e0ee4005844f163e238a065c03f0772032c811883481970ee40058ba303660ab406586b8807f054c0b380df007e055c06b403f9e1a00fa06bc0d702a5037e0de80de82cf01240a98f0d02ce061476d8168830b0e1c4414175870e22220b4c19911a9059e0058595038e0ab41f040df9afa238c43081531e1a239c0c6815305f22a9c28e80490016161437683ad0d521f7c54f8b210cda1f843f3876f1d5e220c76d821f11aa0dfc263856b17d20ad42a480df092a348479b87cb088a160431e847482cb093411d8cae82ab40241178a5e82a7040c4724149829209041278c72829330ec1248c468283094c6b740278a5a009a08acd4f1c9a24d2081c38b009103ae081843e81a30bb427040c9863a24d205bcdfd2031029e2eb8df280a7378c51940519d362e4a024c00b10e9010e66e824d17a500d66258c9104a22e72013c1331ded002e02988db008603440058049055200d40138cff1e1a1394730905507de0322021c0eb11c500fe272814111a9009e013803f008601240058051014e39847ba8859104a21542b686a6814f009c01f804301d620dc628889680a3009c01f870f01d601240d48e611cee1eac2b6888c808703ac00582a9037a3ccc471403f801600d401f81b712ed00fe05b802700860142013c0eb00860124005803f014e009c4338f7511d5009e07580490a7e218c34689af15be3f2c0138cf8814f222429f8852807f03ac0248115016e029c41d803f072226fc6fa87a915d223ac73088c6807f002c154803e814f065402480130dde0e4477288d51b721ea46fa89bf014d04560218049016e04541c88827137e37d43d48ae911122ed443e411580262222075c00b055200d40758cff10c2052408a80b7155e20d20a4c3ad022905062b580c8822b03ac06b804881d702dc075883518a22252075c8e7016e034402480350dde3b9446a8013072214fc6dc87a90f5a) (q (ReplayFast.packedGroup 6 0x33443a40c5818a1a544d2403b8076236c0ae88e71002031c4ce88610702220c7788e5c82bb053c45240c7870a239201dc801018e236c01d81bf0372079201dc8db029e238c01d815d11490286050887482bb15ec6f688e710c2054c41a88b509ae23341aa8521154e302a0a9cf2710c1031e0a788db11ca200447188e7018e054c0df883482a7031c01d8153106a1e14430827b18b60e4407781830ae5031e35480c720de41b40a988a506aa23042ba88b482a71f5c46a40c78372054c46a88a5018e21820a9c8a51e4621820a7c8db0013054c473800913b620d44a188e30d522b2443081bb1e0a01a444a412b9ee60f3208dcdb90b36406c46a88c11f9e22d2088cab3045e08d4532410f87162142005c5f50ec1001e08480070016043c2f090c113d21a64346881d10ea044411d8c671a560f4c2184111976e0de45e240078016043c2f081df000e27a443a81111c0e1562088c00b021e17844f4812a821f043c0058dfd0e0a17740ef802f09c6001c510887511aa381c0cb410f80161c142ee810f1e9a21d46fe8a2103be00bc0038e0709c6235408888711e6a1d62087c10f02361c142ee800b1e6e21d46fe8a2103be00bc0038e0709c62354088815d0e0e16040a7800b0bba26cc5108a95043505761e9800b11f224f20a7c4e311aa002c43a823b0329042e08588d4825727b4096411b8016193a085c10b048e09245e68bd509a22e3a087c00b193a37f450784e310ea043c003802b0e0a381c46a819707aa04465c5823b18ba2fe42688c64821f002c3e0410b923a094c54840df847a094c1ba8bb0815b275c2f089b3030101de005816680cf18942dd40618386002c80a8ffb00c212cc76f86a50c1e1e0c317864b1b5501867fd901511ce018469d88d50386002c43a80771cea1a94307878301fe2f4c129806680ef3fec80a88e71a762354005862f00cf22d446088cd0ca61182030c1c3001621d40308e751f6a18bc325829f1add018680a87830386183c638800b053e21d202fc1c307c1010e76d800b03c500e6005804300720db40de85390302259c0308ba71e5900e603b836700be010c01c81bd001621d403081df0b5e17742eb80ad1b56364411e806708fe351a056c1bd001601dc1b3804300c237f402f81df0bae13c43c140778016037c85e803901be03fc03b8043037a002c43a80ad0a6e0be421e844114fe38c408d804b057a13646708882815b01dc3c180ac81bf01dc0568043007206f4005887501be002c6fe86d314fe16243c140df81be330c0b4824d13f632ba03bc043007206f400588751d0a183c03b8cc302d22a5425b88830216074c5a98cae80ef365c01c800b1d0a21d403b88ef009502b601c800b10ea02b408790bd19b9043e0e8824f124e36ac30f88ee81c7089c5b540ad801621d45e98253049a36ac85b8cdc808700e4005887501ee0194056836706da286c071860f008502b601c80f7037a002c43a80ad006a345c084c00b13d902b601c8f4f037a0f6c07b800b1c8a02ea030c14f0efa0184056821104262dea056cf2f19a500e672f836d037a002c056860f00ca00e403b8a95096e043a01cc00b0072397c1b380ad1d0a21d46a7807d06da365c11240ad8072397c1b3800b03ba397c1b6800b10ea0424056811100ca1e0c092c1250482093c6b4412599b6092465c4111837a0572084c0391cbe0db40de800b10ea0c1c071801d1c720422071c0650f0502b611380399cbe002c43a803906c206f40564039801621d472f836702620db45d0816300ee08cc53a8201007101de7258a950c1e102c238846f12e100e672f8367001604c443a8a7502c62e841b6836102be08cc00e81fb00ca05f409580e3194632cc6048b0717c632dc169801f0bb200e403b8cb1058a199408886a1099e0492056ccfb0159069e005875d10e9069600580c910e9067e1278253174906665608f5d1451065e611819504622f645c88bce832b353460d84d11a7d064e568823113e506461308dfc829f08240fc8203029d063e005817510e9062e49886470c32363205dc00b017621d20b4c1691756094c66f4169849e05a20bacc4b046a319a0b4c24d17ad0236046880082cf21a443a416384d224d443a41578c461f8a0a8c5af214905362a89090826342dc0ed802b025902b60f58a731fda011c056893508de0432095c06514360bf4307823281bb002c72240d7807e002c346836915be26bc5bf85d11ed502ee1e9805081671a3438288f70c62235405988db0ad6239c41a85190176236c01f8b4081771a3438288f70c62235441a85190166236c2b588e7114a16643d48e89017614d445a88ab0dda13ac06e40bb8d1a1c1447b863111aa146405988db0ad616643d48e891e8e3a8444a40b38e0a23dc2bd8531122101a61d4818e800b0014004c069110500160d9803f000a0d9c05d814d01ae3be41cb8009016623aa06bc1b300160534110803f000a0d9c43a80d71bbe0ab4360812a81af06cc05d800b10ea002405988eb071614fc47440bb807e002c43a853906da3efc05d85630716239205dc0bb029a002c7df836d01663fa43608e0310ea0ab43ae40bb9d82002c0ba88748167002401f8895116a238c1d486ad0a3614e41b68fbf00d2220c2b1805911ca200425480d680d3002c1c38874801300240a888b51d4222443f140098176) (ReplayFast.packedGroup 6 0xc2e0d6825b0bb21c9432c430382a6012217dc57b05f5093663d825304762aa205bc0490a4e15dc05b422b845601220f7c21b0ab1067e0cf8bc7049a333a0b2c16519862eda0b2c165009102be0f78221015e1be217cc2f9060615ec137430780c206c2181c05103f2345a127c24f047a08d466a424f9952093c69a414182822f0217dc2210e1104c609882de85f30e2c44340b5908a204447d80b5129d0b6616c88ae81971bdc06542f585961cba14dc29b02c502b611580ac816f02dc02942e996ae0c7a14bc29700910a46148804885c7088c024425584aa0122170c6b713110b7e2ac817c81af0f9406b42d5918a20e446888b701720b5216cc3e511910b563a88f568353353c0d442d387ea207c05c880c85a315dc4098d751a8a38146a7808080b31e8402c4287956608bc11e8ac684970f2c4158357114d0906096826502c5083e1c2880483573e8c243419d809a00420cdc07f04c905660ac8ca7049e34b20acc235047a333a08fca9d0dfa2a8201bc55d0ab600dc08f4157970e1bf45c2415385ae05a20a7c5a31b6216a209bcf01104904d659f8b3b09a22cf2097c12f0492093c5aa412f96ea09045ac404780f2011c008412b931e26442b3411f963a2c6c2b3411b973a32441258c7481b713d481340678bde019a06bc4971b3d032e2c886211f9103160bb81ce8187164418983191d72338c14740bd803625cc1f540b38b1e122204ec0b3013a25a2059c8db094e205204ec8db013a3af44b5409d89422052045c383114901a61c3838310f101661a988a680872c347898389115100f62e38e2e8077160433d81b5029a1c0a01ccee10355001601d814f007e2254473803911aa00f4002902b10c100f601d803911aa239c0a7803f112a00f44728e8d00b2218201ec03b029e00fc44a803911aa15ac473803d1106035c3d288e2807b00ec0a788e7008620d201cc03b029e00e44308005106a00f444188e7008700fc06d40398076053c01e8883007e225447386ad0b2a0ed41078069106a00e4400804311ca1ba42b783271b6e066c524851b02de23340588dd7116901a601d814f007e225429e88e6807b239c01d814f007e22542ca8049007a21841078369026a14f441a403d807a016601d814f11ca239c00288350a3e00fc610403d8076053c0028835007e225447380d700d2238a01dc8a511ce00f4400803b0f6e022c02c88350a3e02cc04e85990f6a1dec7358834813b147c51d856b0ade15b446a88e511821ecc08f809d112a055c750409d8fa21a4c29584c902b21e2c04e8ecd0bd902ce02c88350dda0e844308941033a3d4464d856b0ada12543f388e511aa2304389852b0f6604dc7e78651025e22d424e88cd017a124202cc05910c239dc2b4856b19822352045c8e7007a0e8401d88e30116239c01e803b07421edc47180c513961f9c75787e30f221aa44ae86cd11ca0e0c859866d0ada1c1407088c081172454472403d807a030c0598883068e0ccc1a48835112a238c1c688e50196022c46a40b391ce0e84061803d11ce02cc471891506aa2394062c8351db623542b589128167030c01e88e70166225419e8835050e3b5c46a40b381860cc41c288e512a602ca061c03d11ce034c1d080c511c6030c09540c581a6101c09540c38eea1de47448eaf0236139c472403d91ce236c01e80c7018622541c088831db6031441a40c387323a843f4877b1c6d00f646d88e711aa0e14472803d112a1eac1c08153110620d428c80c2807b0e1447288e7007a20d41688152807b00f4062cef101890b4601e8ef1207a238a115c22b141d02b611580ac859f08ac81642cd84563daa163c22b1c35062e115818a826308ac09842c5845642f2064c22b01910b0e3318874857f08ac83240b7845602da040c08110e9049e093887480a708ac02941158456045209ac22b02690aee4798874857308ac61e42b7845635b215ac22b0b0d0ace1158930855b08ac77342ab84563f8a154c22b13d101ee115807a853f08ac7f64299976a21d214bc22b08990a4e11585b8852308ac6b040ab845602aa147c64110e90a36115861c8517387c43a428993f221d2140c22b154509fe711887484f7421c43a4271845621aa051c0a310e909be1158a9284db08ac580426b8456371a134c22b1fb1099e1158a2484cb08ac81b40a584560292131c22b1c61044e115811284c308ac70341dd8456077212fc22b193909761158cea84b708ac7db4259845626ca12bc22b1bc50956115864884a308ac742423984564302118c22b0f1d08961159006844308ac313421b8456391210cc22b0e29084e5528874842308ac54a420d845626ea105c22b1409082611589ec840708ac7f341fb8456286a0fcc22b216d07de1158a1083eb08ac4eb41f384563cda0f7c22b1bf507ae1158e0883cb08ac6f241e39b8221d20f0c63b10e9077e132887483b7098c43a41d783ae21d20ecc25b10e9074e130887483a3097443a41bd84aa21d204dc09b10e906d611581de836708ac15541b184560ab20d6c22b0c9506ae115864c835309c443a41838c7e21d20c0c1d910e905f6133887482cf08ac3234097812e21d20aec39d10e9038632188748187030c062c8e306aa034c7b98aac81873bc407040318e7615dc29387b30d1624a453e80c51d521c1401886f308d63fd406184da819b)))) (q (q (ReplayFast.packedGroup 6 0x94006801f05da105c559821303b607ea00bc01f004a003417680171e9e2adc09181d1041b0de45594123801a178412c4017801a178412c801f004a003417982ed0596005420b8049041a2acc0de8189157228a45608ab7158e276400b845f12f2227c3c083510e7a048a106c025001a007c176820d194a084e1bc8ab6841b105c0fdc0d903f607fe1bc8ad683f7011c0ccc37915b9011e00d845f047e25e200fc025001a0bb4023801f156606646218379033f09dc5044199804a0034176801f1566000c06c401f808e0094001800d05e617840c489df139a007c4f5825903a1007e4f1801f082e132c27f84f50492171c0cc843913ca019c22c89ef07ce1dfc7cf4199886e085c4f34047804a000c00682f30abe15742ad854d008e06244ef82150255011e012800d05da2acc001804701b30de44ee4047804a2acc11781d7001a0bb417984cd01b2011c4d0821501ef0de456a40d9804a00341798ab3138e13fc280850309ea09dc10a878680d70854523400d81ee03640068189159e009403589c503320b9c10a8af683332acc0bcc37915c101ae07b80d9001a06245598acf188601aa07bc00d002a13fc27a8ec703a610fc07b82d681b300340c480d9033205e4510828682f31574264854d03be1c2c1908ac681b300340c48ab30056036413b8a13099a310c02389b503fe2a5a02dc4cd09fe13d421d8439041a016a06cc00d03122acc015855d0a9a08bc0ef81790e16006426886fd033e0364621904481b313344cb882301b227dc02381ff144d067e26684ff09ea016c21d80fd033d062600a823680b7016c10940c593e2000c567400d82f213d427f81fb087e175c0128015082e06240628015004a13d427f81fb087e175c21d825103320a740778049037a00320c4c251033227c414e80ef0312006214ec90903b608ec5594251853a09420fdc02503f63d3c0bc819904a3094400189f084a3066400180c483f700542ae854d0e1613240b888bd11b22cb40ce845f0dfa2c3a0cec6fd13e1062658789f1003625e422f8003047e06640de8ab281df05e400c80ef04a627c20bcc4c911a903be00c8253018b273426889e2804b03140fd802480eb157c2ad84cd00b603bc0448010804b031481484cb0992140427a80250bc240d2012c0c5004a34942ae854d0e16012427a80c52052132428086dd1e2601d2062c0c509ea13fc128843e818b13d427f843f0bae132c264854d018a295c35086050199031677980c502bf220c0af8a3505b62bda0afc2dd05ca28aa062c4f509fe10fc7798da3099205c446a400d9566003408382b080eb19dc59a400d882e273c5298a4d00ea0032051c70914ad01ae13b8a1c802b005403582c500d600542ad854d03f211f2035c015062e12dc2ad854d00d611f405182af033a02f6559823b13e5028e2ee81931566187c140406b802a082c18b846f0146005425b84ff09ea10fc0358a17050d01ae015855d0a02153427a8ca50e160abc7c280bd06ce0ab403540bd89922cb457c8b25166a05c436386fd1319028e00a8317096e028c05e846f03620a1a05ec2eb05e200540fa855b0a9a11f42ee81f28147005418b84b70ab615347af803508f900560518ef30ab6153400a847d01c2132426580a31f7603140e88ab308ae273c5268a59144601d405e40a3818a156c2a6801508fa076c0e88317096a12dc05180c10992133428184f502760bc40c4841115a22be4094c217164903162ad854d002a11f40ed8049062e12d425b81cf025203140bc8ad115f208544e34129862e12dc02484b5039e057c2ad854d002a11f40ed84cb01c2115c26480c11f763dcc5148ac1159e0b9409440c195a2000c4f9401588ae105c2ae84c9099a140c2a6802b03be0aec18e805d018200546f08ccd0e1605c459a8b2d06431bf446c401583b22acc0e981df0992133427f85010a0613d485a82eb02f20c7c00a8ac3136a085457340158b8e005218fcac715de08544de4015863e1ef46ff83e7002a0de44d5431f8c2e18ca060c9c312060bc4060431d80920c5c25a84b70633073c52d43178ab613fc2a684f508ea11dc21d8439041a077a18aca4714460b6c44141ad844e08d20c7c0dd031e01240d6800719950c3e0da8048861b001c16f418f9442089c0248a8f00920b5c07d818e846b2acc11a8a80860f01ec23942fd85ae012212ec25d1fca3da4180843d05f9097616589d11c6a29da102c0510091044e15986191a3a112c089400180022d3a0d3cd170091067e5268a2309a229620cec0071c2d05a657782051539056628184ff099a0672026c4f909fa013201ac5dd005e06d2007c049006a003c0e182d6801f00d412e800f0092067c0d380491c6605a40ac419f806a097402483cf033e06c407f83038b5616a427d9004833f09741838048806b097400780490606067c1ea803486171c8438f84fb0bcd05a602481ad00260f4c0b4430380920374665425d80921d7402482d700c301240e18061034a06b42bd89c1078a09720d3c06105ad003e0248331001e069c02f82d6834f003c0d341f18b1a13242bb80ae801f012400781c300c205940d68169861627020b2c16904c6012a007c049060606b400783d30026001205dc1650091003e024833106060b5c0d683db1cd2003c18584f90176124c0f88c630bb21d9205dcb530175) (q (ReplayFast.packedGroup 6 0x140c195855f0aba156c2a6801f006600dc182882904a627340b0812a806f094c4ef403384a6277200fc25313a9006600c8ab3033208f40e9401983a600ac23f807d11de07dc2d8825902b1005e00b81d31442329412f84c900161cfc00f801911a9007e00b81d3005606d42d882cf047a2aca00bc017003e13242668035109e00ca01ac55d0a9a17840514033802e007c048800c803f07e40ed401785e20b9c179800d03b640cc559823b01b100362a684c900161cfc2ae855b08fa1c2c07781bd1566005c264800b0e7e3ecc0ff400b801a000e005867b0005005e0cc80158dfa05e2001c00b002e00d417980330bc60c3c00a84c91bee000c15e80a11ee63742001c035002e0bcc173801f002a002c06286fd00062b1c55b8ff90419000e00b803505e6007c06280150dfa002c2648df70996000c4f58ff9051e2acc13c89ef0bde17e44f3820113a900d6706800a803f002c019801709921334178813e802f002c01984c91bee132c33d8e0d0092003400b846b1ff20a3c559801f086600d417580a9099213342fc813b0a9a05dc03285a5162e2b4457c83cb013900d6264800b002e0af400680c11c19007e00580171ff22acc2648df70cf6132c147846b001a383402484ff0a0613d42208d2f0bea1814820801f1bc2092c543401f85d600d200bc00d001619ec02484c91bee005c050801f101e00dc02081cf133201ac52140418016132400f880f0cf6005c6fb80a1001a012400a80db18220c7c7b98dbe806f002c2648dd31bed007e005867b002e13246fb84cd0576028400680492042310c020805d04fa374c0e740178016005437d84c91bee178c2ad85010a9a13d4626824308f610bc25a801718221b8c00f8036802f002c33d80490a06378400b400d801619ec02484c91bee156c2a688f10322003201bc4cb09921a6c59a401f8dfa2cb200bc1cf0992002c01984cd0276291c4cc8a2302c220d200ac4c9001637dc2f1855b0996140c2a684f5002e007c407842d002a012401b86a30d360bdc3028cd70fb60a3c1618318806f002c2648df70aba09ea00fc017003e002c01984c91bee156c26684ff0a0213d401b844100b6005402480e110de076415d809b1566017472989850d1a32ac02c80f680b713d400b801f001613242f184cb0a02016a01bc017003e132400585e30996140427a803700b71b9434d40378992002c6fb846b0aba3c7a012c00b003e133470e800b04ae01242648df7096a12dc21785031bc2073c18a401f801600cc6664017801619ec00584c91bee15740ae88e4802b19ec005400d989a0ac2005c015004a003417b82eb002e007c02d800b006e2b0455b8dbf118a117c4ec81d9041900de20b8015004a003417882f705d6005c00f805b001601c4316855f0a9a01cc10b821503fa00dc08f85f51ca21bf44e24073882e0054012800d05e20bdc1758017003e016c0058071009201cc0ec8ab30092085c10a83cb12da0de456b8adb1356116421b8ad880e70f2c316896d042e085403a89e3161226d421b807280eb116422f89e513ce10dc4c7407180922ae45738af715aa1bf41bc8ab303b2277c22f896d054e025202dc017004a003417582f705e215742a6870b03a22acc07b8017004a003417b855d0a9a1c2c0e88ab3003e0bac109855d004a0034175801705ee153438581d1156601c40fe805a80e31574012800d002e0bdc2a6870b03a2077c26581e3005e13fc27a85f5087e10e403a877302ee085c527400b803e005c0828ab303a22b1c012800d05e22bbc280850305d601c41958b031652023c10b800b1635023e00f8017020a2acc0e88ac7004a003417882eb00e21404281832b05ee13d43718e43011d04162808503004a003417882eb00e20cac00f8017005e0874568810515de077c0918d2f15950416012800d05d60bc40388379020a085c56d41058a02140c19585f51c1e067a038c025002e00341758105156601c40ef8198820b007c0128017001a0bc40e88ac715de04140fe8a9c820b13fc27a89e119f610fa038c01f004a005c00682eb05e200bc10e8071020a2784091c4ff09ea10fc21c8075008225145234105804a003417882eb002e007c038810513c204a2082c025003e0034175821280e301c4054c0f7192e084a038c21d020a34bc01a405b86f22a2a01ac379156e01c4545401f804a005c00682eb082e074c0de81db03f62aca00bc025001a0bac17b82f109fe13d400f80a9087e3d3c01a8253004a003417882f705d6007c054801700b60b2c23f8ab28153175c0f9405b804a00341788169163500d6012800d003e005c17582f10a02140c4ee89df05962acc23f832b13aa0c1444a401f802e003401a801f13d609244ec401f848e094c5634017802a13fc27a8017003e0a1c054805b01f2082c21f401f802a13fc27a8ec7087e10e407c82d6802f00d4006c02509fe13d400682ed003e005c21f812303123b1c12841238246007c00a827713b2064c1298ab3048a2b1a13bc123001a005c27a84ff0876178400a8277055e041c4e78253053a294a13bc4f509fe005c21d8123002a09dc0d842cb847a08ec4f54277831e041c5298253139d048e012800d003e0bb40918189194a09461098ab28247009400682f30a06005c6f0801f002a048c0de81d115722b0456389d9134e08fe22f882e8247) (ReplayFast.packedGroup 6 0x3f247368ecd034616fc0e280d5029605b453140598a621ac437285911ba6298404380479e563f22012c01b0a6201046f486b10fca005c0088591004a1b943dd80471d763b340d180578be20712023c041004a14c435886e51f9239c468e40418aa224ac7e44025802a0bcc0128d030d020752012c5310b46005417980190d621f94008802510da3eec0f085b70cb63632012ceed0db20a647e5867f03c637dc25f85f7087d006e00c85310d621f9400880150a9a13242658f8b2006168c7fb804500360bcc8058025053212fa00dcf8b0a62005480180450d621f942a68de90bf234bc00c801b10da005434680110a9a37a400b804102fe0072020c36f1e92071200dc5310a9a168c0708dd314ae0dac7b3801c803314c435887e5002a062c7e5868d04b603b410d8130802f1ac429880491392005c3f2818a802f012415c81a5052204b2008c0150a621e3400b80190022017c1158060803314c43c6801b10da005c00a85910aee1cec34985970b16006425985bf122e0b440968fc90102189409c40118a621e3400d886d002e005435880110b5a06e426b8de90aa23f2465e81510d46007c17980470dc9007e019829a803314c46f480fd0b450046298878d003621b400b8015003e006467684b30b46153c2a8855311ea3f2432b86551d3a04f41e0829b0a8e0104096802b04ce025c008815b0239010682781268033007c24f801f0722006441a401f8a621e3400d886d002e005472d87bb13621bdc179829a803314c43c6801b002e005433680191dbe168c2a885691f922294328801f10c2054465e865110da051446a88cd00b614641cf84030e9a377426983e30eae03ac07a80670259007e46688b5080a016a00cc5310f1a1ac424a84bb07f2007c6f4855110c2051464580191182121416c401f897614c43c6801b10da005c00a866d0d62167c07e81a9025a021c00f82f30dca18047c0804110b6216442b842110b901061c282d4803f006c00a900b0b7e0b847e4401b8a621e3400a866d0af6272401889d30d1a2674678827309663f2c3288f7b07222294441801b11aa20d43cd812110b61e6442c401b90ae22c43cd882c802f14c43c6801710da39d408389d2802f37c400a86b10a62164400d873b1dbe168c0e180f101f606e42a6854f0aa2154c72d8fc9002e297465e81510d463a7c372901d00ce06cc04480e90a8e075c7c883c0802f14c400d85a30aa2396c7e48edf01f6070c00a801f002e01041798042802f1ac439d85310f1a0fe42d185511f92194476f81b90386332432b801700ae016420288cc80833b7c07d80e90c4a070c664873b1d3a0dbc189813d006f0bbc441401f8d62006c29885a30aa23f241418e110dc9006e358853101fe041c25d84b31bd215447e48cbd02a2006c372804500ce3d6c074401b802a12cc0838de90aa23f2465e87d702a21a8c2a68bf3097603fc35885310b220f3c17980e91bce17dc2888143002a32f40a886a306d614c43c688a5106a235446088b50846233200ac5311f1e006c01b85511f9239c400a85ab20de331a00ac0370aa23f243288a07002a396c1e78f8f1ce215dc2a7801b0a621c943c6886d020206fc08380f101f606e4020801f14ba03a46fb87570806229402cc05900b7218446088cd028a0e7c05c8447035501063ec8057008201665e8882e80af2f44456404191ca015c0ab4037802a006c2988da71bd1005600d8725002a3f242a88d57018e229200acf8f140e006c29887250f1a21b401b8163025a2bb42eb8291002a16b474f8c38806f3e3c2f78037003e2bb201bc5310e4a006c3c6886d204900ce312861902c5006e019801b1f1e011c019801b1f1e1bdc01b85310aa237a437b85650aba00cc00d8a071f1e1c942c8871907a2016401e804080b30f442c8886d0ba20a3475280c3050a3b32023cfc91c223a9c57685b10535010614d83c10bae246a01ec59103460a6c76685d71b1900de4478ea715da0a6a019ca07006615442618de8806738b472d402f86d616fa00dca071f1e181c61c8e2d1f1e181c3028c391b1a007c50387c90a621c946e9886d02c604b400a82910035007e6f3865f0106114a00dc35f05ce22947b98b45070a3eb200cc8bb1df602e416c40179142227c46a80d7113900567298b0b1f1d003626488d5001a288400681db13f602f2006c4c9099a003400a800d0992002c39f801705da05c200bc4c9002e15340af855d001a1c242a34015805e0bac09f400d965a0064006847f15660b2c2ad854d0992002c39f847d01b21324005873f03fe012430b85c70036117c049889f0e660e1431a400d801a006400f81bd156600cc00a80d8806700bc26484cd05ee04fa00ac1bd15661324005873f03fe006c22f8014803f00342808503002e0cac2ad854d0992002c39f801908fa157400f8033006e07d4182870b04a61324005873f13c606744ad83e512ad005604987330e56005401e400d8ab61534264800b0e7e006423e8017008200342f082591f122acc0ff804901b2117c2808503065603dc44f833b1119010600c8041037a2acc06c80190ab61534264800b0e7e11f402081bd1566005c2808503065601640238a2d136a05845734047837a2acc024801708be011c44f888d00ae0cec4d640598a9a036c2ad84c900161cfc23e823f03fd010600b80db0a02))) (q (q (ReplayFast.packedGroup 6 0x402487db0b5213d427d83d507a21c742b2814d0e52178c10c8162801b00040248003031e34042bc800f0e4a0a4c00881c307aa0f440068bff0bb617741f9837300361f6c27d871d0ac211dc05282c91fca0bfa00dc049031e11bc3ae4011831e012400787250af200042d385a909ea13ec237801d0bba0044390904f00a100460248591079e02bc16f400f831e15e400080490006176400687d70b5211bc11885790b4e13ec000906d00923ba41378e2d06190036024867907a20b1c85740018092000c00084fb0d6e1aec35e800d031e03b43ed846b0436003c05d85d90af207ac0fa82690c6e36ec34e400f801a012400084fb031e28fc35d8d1d043615e42d387db08d6000c6e98d0101da004435e86b70a021e242c88725134a235400785dd051a42bc1e981971796045a007c04918320bd41c580b4801b004400084fb0a16140428787890092003416b807b0af21f6c2338ddb003d0036001804900021adc006800f1be21af409680e903d6006c3eb83d316f2037c555400f85f6098c0f8801a801b003400880010d7a1adc28084fb0f1201242c88c1905ea06943988025015e15e40074025809203a412782d707a6268a006c00109f600342bc85a7002214040248591015e00941e98717025a01fc12040258092004400fc1b107b10036000804900220b5c39286b70006007c0e0802507b204b437c81dd03e20c8c0064025809200440d8401f8022012416b80248023000427d86bd0d6e0124001805f038634ec3c68e690b56063c008801b003e00961048d16803f306417a82f88037339434d82230bc203a2000c0010036070c836818f003d006e02481b10035007e2d882e300ed006e00d80010b620b8c2d98049000616441ec83e102c604b414383bb0382178413285e3014a0b2416b8725134a00342bc85bf00fd006e024821b000217640c783f31a0217442ee85db0092000c00d82df04660ab4052846f04b9006e00085dd0bb2063c1f985790c7a34043c480030036063c0248591014a11a40d6807b1fca159c4db85be8037063c2bc80010c7a17742d885af009208141e987210cb612b40894001809200042bd8b371dd2063c10d801b07a61a942378b9d1d16012200dc0010af62cdc0c78ffb0092086c37787890b22006c00f82650ab1007e15f8111060d006e0248007022209b416f40018092164400e800100be0f641f083bb0382069400d904f0e3204b4143824105ae15e403f401b80061c6c15585510dea16fc096824105ae02941648031001b2f2c6dd400180920074000801b001a300c00f400d8092006c12c80011ba615e46808017003a1e2400180a7001a1bd438c80251fee0f6c11281c31b02099401780318a4e1cec2369018805f012439f869b11aa2f2c01782d3026a043c0188bdb02c22fb2018c10f047a27fa017c02f047a0652017cd931b5e1b1c6d5400d8002006c024800d0af2005c00e85910e3a0f4c83680490336069a012c0030002374c00d8049003a007c51e85791a02005c3c485610aca1c6475d87291f4e3e341ed8b790bee17e425c80f30e7e095c2d08deb011203440ad8c7b004a398c44a4025804a1fac4188829104a25ec4164025912a0d141298308803f374c390871b07a63e9c3eb873e8037005c024801d003603a200ec167058e1bdc38d401b800215e400b804900360f4c2d4846f0095006e02483db038606c2000c001001d006607f81b08003005c00a8000802f012482782aa802b0aa40244001802e149c024800300021c6c75a86f50d360b342df40018006005c29780a7031e0124000824d0f120064743801507a6168438e86f51fee360424d82d31711006602481c31a2d00060248259002e149c299818f000618540fa8ebb0e3a0f4c0008834802f063c024801703860f4c16b82b5011a31ea00bc0490b4e16ac2a8871b00220056024904f031e345a008c0ff05ad000e0088003010a000c00882b08007004400a86b10a62005c00c8df1000615442bc8fc900361a0c3488ff7003e0bcc00e86e51f5e04b47bc8f7317ce11741c28f18803b083c3fb401b803237c400b804280070064001801f0032000c0b181a900fa3f2437b8228800714c400a86b100361b941798baf002a14c4358801b0dca0bcc00185a31bd2005c0088025016605cc00e4025802a14c4358801b0dca0bcc00c8df1197a075200ec9b10346071200dc01b002a178436c85310b4600646f886b103aa08e413f85b71b1a384c7d7848b1bb1006e00a86d90bc21a0c2988011002e00646f485a300060bdc00d85bb187217bc01e859100ae3b3200dcc390b6a1bdc0658d8d03423db4033812d005607142138186800700547c5801b04ea00cc0018aec8037006400a86b10a621b9400d82f30069006e7c5801f0033007400d85310082168c00880ed097e21b43778019002a19fc35887e5019a39c420780310bbe10fc6f485911f9600945de84cd008a05fc34681df002e07147b182c1006d009603f9082803b14c435887e5002a28fc436867f1f61006e00d85310082168c00c8591004a05f402c805b08ca00740178046803b14c400a804100360064012817d00b6374c02c86d90022007202dc61f0b2221b43778b98803b1644036801d0636141a02cc019004a05f400d85310082168c6f486b1002e00442c886e50f76016425f846518b2) (ReplayFast.packedGroup 6 0x44015804d16e100ae20c841f16dd004621e80111169006e02a800e802335945b9841b1abd003e014800f00220056014804e80230024008809900a10046014804a801b00a4029815500a6015c0068029046e0522006c05300ae00a404c81850192003400884b7002a006c015401180560034014810d00a6015c04f803d0022061406480990037011402c868d05e607d4024803b003500f60298029030a032402b8041001200f4015c05310d1003602980290192015c07c800c800f00ac003405380ae014c02b8a2102e9015e0148057023501660048221015a1c2a02bc0290436391a02ac02903dd014e03e8260802b0054002405183ca1c22004c0170012160416b81b1001d00262c08009002e0b5c0d8805080131604029801705ae0022029c581002e054a028c2450ab101366ae841d1ac9004e11380128097001c11b804e8073154430d8f4d007101162c081e50e15006e00d8834807709245a740379d1e3e0a013c801002f00bc02588db006a001401b8f7b11c6147401d88c10ada1bbc2cc87a91bea05ac02687230ca2014443080451d02299c1c0802709de02c44418fbd1b6a0d744668ff700c60e0c00b4051800a00d47b1804d809600ec46088db0ada00d400280371ef6238c28e85990f5a1d143c887a90ec600bc44a838106220e4c368888310c2005405f88351482081c40c4037806200bc1c8803b1182012c46d856d006a00140268861002a0efc05f8895106a051c19e851f0b3200dc3d487ad11c61d8c3c88745103229141038dd4809b0e4401d88c10096236c2b6818d0f6201343aa8834809b0e440178035000a241c78d88e2809700bc00280350af6165c45a858b106a012c43087250cda00ec460818d00de1e5c3a688cd1bba12cc28a873b11a900ee0178005070a00ec472404b9e8a0052000c001029d01260008136808f0004099404580020722021c00104e5010600081cc807f00040e5403d899a02bc0ec4015802a00d6063802e802b1bbc00a8ee50063220c1c0802e802b1bec01886ef1caa00540178aa7006900ee3778f1f0706038201ac6c3006a22d429083830532370c6d087770da21f5475788c107ca17a446940358dde361c3044031807600ba00ac02f00021c946f885d90af600c400a87d70e7629f414c8289037200d2018c8d5098e1c9401e8f271ec622d4290866d112a20d43558eab028e1f343ea879f0e8e233401884d7100100f61c2803b916a00ec01e88e911ba3d8c6f88f27112e18b441b803f100606e483684d713821f5c46188cf0ca2118446b403f8e4a19b40188743070623f46ee82990d32230c28a88d6807b000c46f80031e92224c17488d30dde22d43db868d0e0e19f42c081e7117e370c1f28d0a8077238c01d88e51e92225201dc03b116a146c4728907006e0ccc441403b916a146c4728037067a20d201bc0010dde0e4c1c088830d1a1c1c2b485990f6a1dec15083cc806b3fdc25f40178d2e060c0c0828b07f6005a019c001039d00c60a38582805f00044524029800206ca012c5590436003a003cb63019100060008049043e009401481030092001c46f803f053e3eb467440298212009601281650091009601280dd0206237c01f889900920acc0f68794804b001c024818f0436004a010c5811e9a0084343870680433d3431b8f1e8027004c0ba8020802700846658021002600cc01280e70b0200a401880a5005e0f5453180550dfe08d4135403180620082014c021005200c607d8a8e80530084019802500260d6c018802901ce08d41834031836e06c47b84029802636d4019835b0042009401884710c7a039c2c0855d0aca1bfc08c83011c4a00a401a8fe51d6200dc27e8203038e0ee40d740379646039407a81e9009900d635f816d02f617f454783d3065900c6234858113b63fec12a81bb01da029403d84f71fca1bfc018835b060100ce045802080631bc437f822c8027004c002402580960082009c025002600bc01083d302e900be5478020804b01a4010c0e101d202840b180490561007e00f802108362db41178b768043358c1178d3e803f359c1178d42802b2cdc10d8014803b132c088861f0b75006e5fd904d18d5006625388da8013086c66540018002002200bc60f0bc90056293857b0b1a1bbc772891700a602ac15782de801f003c0a0401180f23d64101400f848e09245eb400d805600ea000c049001e005400c80010092003c1ea83cf0616003400b80110c4a345a00bc0490362003a008c0010022012400a800f07aa0f3c18584b302a20a040068001001e0f540d340158002003c1ea83cf0605003e0008049002202dc12f800f1bee08ac006810b0022003c00680150b620bf40e1801d0091004600681a5001a000402483cf07aa0c2c00880e9002e13ec35d85ab1bce12cc0d8401180420002007c00d000600440078015004a006c00f40258002004400780150043003402483d51c663b0a00fcffb0022003c00a800d022a012200dcdd31a02012404f8021025e183c3f78aa7024900466e98579001a00440d4812d016e1cfc14b847c802315e4006800100920f3c1ea830b0b4e413c27d80e90e3a19ec7d3400f801a0004024800f079e0f547198ec300920b14173837c801f003c006801b0021007616781548037012425c8f5f009d00462d8800d15fa0122007c579001a)) (q (ReplayFast.packedGroup 4 0x2e0008005001631041ae862a8017000c46d802f004e22541c08883070a239476d88d51b721ed43bd80ce800700bc0008003106a3c9c0634003800a000c4718525005e009c00082a5072a00d47b18725121e2252000c02f0002031a003c0d3006500060178861000e000438280e1002e009c00288c10e4a0a2400c803f191a42141514001800a0e0444186870d2e1a3400688e311b6218400b8027157622542bd8001000e0a6400580cd1fee17dc0118d81097e287c7f08042801b1bbc77280070532238c1f780270a3a16643da877b008e3baa005c00705122cda004c299000f001c0148009056d001e003800b1ebe00a4012400b805215645108014800f006c0078007196622d400680f501fa00a4113801e800f003c00880070c0a28840098210800f003c00885d1000e002c01090588017001c009800e800f00a400780110ba2002c01680070082416414a400b80160072003c029000e00aa016c00f002217447a6402b801209c2008c00f001a006c07e80f5002232cc23882bd005a176c64c84010a0a102c2948009007209c2008c00d003603d401480fd002208bc21e88b5001e00ac01d803d0836089c6a0403d844e34f201dc0f5045e038a015c0f5045e03f421e88b50056106420f822716cd00ae07a80fd044e2da2008c43d116a) (ReplayFast.packedGroup 1 0x2802f004e000c46d8001001620d40038a03112a0e1419e839311ca00240b782a5006d002e018802f000a002c4718907018d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24471 : (runProg 6 (evenMask 217) (s24471,get4 s24471 0) p24471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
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
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h29 h30 h56 h64 h78 h84 h87 h93 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4173 u14 14) u56 56) u78 78) u120 120)
  have u81 := (R (R (R (R Z4174 u14 14) u56 56) u78 78) u120 120)
  have u33 := (R (R (R (R Z4175 u14 14) u56 56) u78 78) u120 120)
  have u97 := (R (R (R (R Z4176 u14 14) u56 56) u78 78) u120 120)
  have u20 := (R (R (R (R (R Z5084 u14 14) u56 56) u78 78) u84 84) u120 120)
  have good : Claims4 f s24471 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z4764 u14 14) u56 56) u78 78) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z996 20),Z6114,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1782 u97 97),(R Z7180 u16 16),(R Z1782 u97 97),(R Z1782 u97 97)⟩,Z2628⟩,⟨⟨(R u65 Z231 65),(R (R Z5122 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1156 23),(R (R Z6346 u64 64) u128 128),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2017,(R Z7356 u16 16),Z2017,Z2017⟩,Z2975⟩,⟨⟨Z396,(R (R Z5254 u56 56) u120 120),Z396,Z396⟩,⟨(R Z1359 u94 94),Z6620,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2233 107),Z7526,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3201⟩,⟨⟨Z612,(R (R Z5807 u56 56) u120 120),Z612,Z612⟩,⟨(R u30 (R u29 Z1520 29) 30),(R (R Z6873 u64 64) u128 128),(R u30 (R u29 Z1520 29) 30),(R u30 (R u29 Z1520 29) 30)⟩,⟨(R u109 Z2363 109),(R (R Z7711 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4894 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R Z6168 u64 64) u128 128),(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z1089 u81 81) u87 87) u93 93)⟩,⟨Z1858,Z7234,Z1858,Z1858⟩,(R u113 Z2718 113)⟩,⟨⟨Z289,(R (R Z5150 u14 14) u78 78),Z289,Z289⟩,⟨(R u23 (R u20 Z1206 20) 23),Z6394,(R u23 (R u20 Z1206 20) 23),(R u23 (R u20 Z1206 20) 23)⟩,⟨Z2058,(R (R Z7410 u64 64) u128 128),Z2058,Z2058⟩,Z2996⟩,⟨⟨Z475,(R (R Z5307 u56 56) u120 120),Z475,Z475⟩,⟨Z1398,Z6680,Z1398,Z1398⟩,⟨(R u43 Z2250 43),Z7578,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3262 u128 128)⟩,⟨⟨Z753,Z5974,Z753,Z753⟩,⟨(R u23 Z1581 23),Z6934,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨Z2479,(R (R Z7826 u64 64) u128 128),Z2479,Z2479⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4933 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u30 Z1106 30),(R Z6244 u16 16),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1888,(R Z7299 u16 16),Z1888,Z1888⟩,Z2779⟩,⟨⟨Z333,(R (R (R (R Z5168 u14 14) u56 56) u78 78) u120 120),Z333,Z333⟩,⟨(R (R Z1301 u81 81) u93 93),Z6466,(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨(R Z2099 u120 120),Z7434,(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3047⟩,⟨⟨(R Z511 u78 78),Z5636,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u20 Z1421 20),(R (R Z6763 u64 64) u128 128),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2306 45),Z7618,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3432⟩,⟨⟨Z822,Z6018,Z822,Z822⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z6981 u64 64) u128 128),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,(R u49 Z2524 49),Z3823⟩⟩,⟨⟨⟨Z180,(R (R (R (R Z5069 u14 14) u56 56) u78 78) u120 120),Z180,Z180⟩,⟨Z1133,Z6296,Z1133,Z1133⟩,⟨Z1964,(R Z7327 u16 16),Z1964,Z1964⟩,(R Z2839 u87 87)⟩,⟨⟨(R Z378 u16 16),(R (R Z5186 u14 14) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u30 Z1324 30),Z6526,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2205,(R (R Z7488 u64 64) u128 128),Z2205,Z2205⟩,(R Z3101 u128 128)⟩,⟨⟨Z579,Z5700,Z579,Z579⟩,⟨Z1445,Z6801,Z1445,Z1445⟩,⟨(R u109 Z2325 109),Z7669,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3557⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6064,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R (R Z1677 u94 94) u128 128),(R (R (R Z7067 u16 16) u64 64) u128 128),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,(R u113 Z2557 113),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4779,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1000 20),Z6126,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u107 Z1815 107),Z7190,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2675 u120 120)⟩,⟨⟨Z244,(R (R Z5126 u14 14) u78 78),Z244,Z244⟩,⟨(R u23 Z1160 23),Z6356,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2028,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2028,Z2028⟩,Z2983⟩,⟨⟨Z400,Z5271,Z400,Z400⟩,⟨Z1371,Z6634,Z1371,Z1371⟩,⟨(R u107 Z2237 107),Z7547,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨Z616,(R (R Z5843 u56 56) u120 120),Z616,Z616⟩,⟨(R u30 (R u29 Z1526 29) 30),Z6895,(R u30 (R u29 Z1526 29) 30),(R u30 (R u29 Z1526 29) 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7744,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4909 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),Z6186,(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,⟨Z1869,(R (R Z7247 u64 64) u128 128),Z1869,Z1869⟩,(R u113 Z2726 113)⟩,⟨⟨Z296,(R (R Z5155 u14 14) u78 78),Z296,Z296⟩,⟨Z1241,Z6412,Z1241,Z1241⟩,⟨Z2067,Z7415,Z2067,Z2067⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z485 u14 14),(R (R Z5477 u56 56) u120 120),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1409,Z6690,Z1409,Z1409⟩,⟨(R u107 Z2270 107),Z7584,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3326⟩,⟨⟨Z773,Z5984,Z773,Z773⟩,⟨(R u29 Z1585 29),Z6942,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R Z2485 u128 128),(R (R Z7841 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4999,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u30 Z1110 30),(R Z6256 u16 16),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u45 Z1898 45),(R Z7305 u16 16),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R Z2783 u120 120)⟩,⟨⟨(R Z347 u87 87),(R (R Z5172 u14 14) u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1306 u81 81) u93 93),Z6480,(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7443 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u43 Z531 43),Z5644,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1426,(R Z6769 u16 16),Z1426,Z1426⟩,⟨(R u45 Z2312 45),Z7628,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3439⟩,⟨⟨(R Z826 u78 78),(R (R Z6028 u64 64) u128 128),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1625,(R (R Z7000 u64 64) u128 128),Z1625,Z1625⟩,(R u49 Z2529 49),Z3848⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5089 u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1143 u94 94),Z6306,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1979,(R Z7332 u16 16),Z1979,Z1979⟩,(R u113 Z2937 113)⟩,⟨⟨Z383,(R (R Z5190 u14 14) u78 78),Z383,Z383⟩,⟨Z1337,Z6548,Z1337,Z1337⟩,⟨(R u43 Z2214 43),(R (R Z7500 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z590 u16 16),(R (R Z5757 u56 56) u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1452,Z6812,Z1452,Z1452⟩,⟨Z2329,Z7678,Z2329,Z2329⟩,Z3578⟩,⟨⟨Z982,Z6084,Z982,Z982⟩,⟨(R Z1755 u33 33),(R (R Z7127 u64 64) u128 128),(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u49 Z2576 49),Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4836,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u20 Z1004 20),Z6140,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u107 Z1828 107),(R (R Z7201 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R (R Z2680 u84 84) u120 120)⟩,⟨⟨Z270,(R (R Z5132 u14 14) u78 78),Z270,Z270⟩,⟨(R u23 Z1164 23),Z6364,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2046,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2046,Z2046⟩,Z2987⟩,⟨⟨Z406,(R (R Z5288 u56 56) u120 120),Z406,Z406⟩,⟨Z1385,(R (R Z6650 u64 64) u128 128),Z1385,Z1385⟩,⟨(R u107 Z2241 107),Z7557,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u109 Z659 109),Z5956,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1572,(R (R Z6916 u64 64) u128 128),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7762 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4914 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1098,Z6218,Z1098,Z1098⟩,⟨Z1877,(R (R Z7282 u64 64) u128 128),Z1877,Z1877⟩,(R Z2756 u56 56)⟩,⟨⟨Z300,(R (R Z5159 u14 14) u78 78),Z300,Z300⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),Z6440,(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨Z2082,Z7423,Z2082,Z2082⟩,(R u107 Z3031 107)⟩,⟨⟨Z499,Z5611,Z499,Z499⟩,⟨Z1413,Z6702,Z1413,Z1413⟩,⟨(R u107 Z2274 107),Z7605,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3378⟩,⟨⟨Z808,Z5998,Z808,Z808⟩,⟨(R u23 Z1589 23),Z6960,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2507 113),(R (R Z7852 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u20 Z158 20),Z5054,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1114,(R Z6276 u16 16),Z1114,Z1114⟩,⟨(R u109 Z1930 109),(R Z7309 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2787⟩,⟨⟨(R Z352 u87 87),(R (R Z5176 u14 14) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u30 Z1312 30),(R (R Z6490 u64 64) u128 128),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2175,Z7451,Z2175,Z2175⟩,(R Z3077 u64 64)⟩,⟨⟨(R u107 Z548 107),Z5663,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u20 Z1430 20),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2316 109),(R (R Z7642 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3464⟩,⟨⟨Z883,(R Z6040 u16 16),Z883,Z883⟩,⟨Z1657,(R (R Z7026 u64 64) u128 128),Z1657,Z1657⟩,(R u113 Z2549 113),Z3860⟩⟩,⟨⟨⟨Z194,(R (R Z5096 u14 14) u78 78),Z194,Z194⟩,⟨(R Z1147 u94 94),Z6320,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1988,(R Z7338 u16 16),Z1988,Z1988⟩,Z2959⟩,⟨⟨Z387,Z5235,Z387,Z387⟩,⟨Z1347,Z6556,Z1347,Z1347⟩,⟨(R u43 Z2224 43),Z7506,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3137 109)⟩,⟨⟨Z596,Z5774,Z596,Z596⟩,⟨(R Z1461 u84 84),Z6823,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u45 Z2334 45),(R (R Z7686 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3599⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6094,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1772,(R (R Z7151 u64 64) u128 128),Z1772,Z1772⟩,(R u113 Z2603 113),(R (R Z4751 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4873,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1008 20),Z6154,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1849,Z7219,Z1849,Z1849⟩,(R u113 Z2708 113)⟩,⟨⟨Z277,(R (R Z5136 u14 14) u78 78),Z277,Z277⟩,⟨(R u23 Z1168 23),Z6382,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2051,Z7401,Z2051,Z2051⟩,Z2991⟩,⟨⟨(R u65 Z440 65),Z5296,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,(R (R Z6672 u64 64) u128 128),Z1392,Z1392⟩,⟨(R u43 Z2246 43),Z7570,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3252⟩,⟨⟨(R Z747 u16 16),(R Z5966 u16 16),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1576 29),(R Z6925 u16 16),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7807 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4919 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1102,(R (R Z6232 u64 64) u128 128),Z1102,Z1102⟩,⟨Z1884,(R Z7294 u16 16),Z1884,Z1884⟩,Z2769⟩,⟨⟨(R u23 Z320 23),(R (R Z5164 u14 14) u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u29 Z1267 29),Z6454,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2090,Z7429,Z2090,Z2090⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z506 u78 78),Z5623,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1417,(R (R Z6730 u64 64) u128 128),Z1417,Z1417⟩,⟨(R u107 Z2278 107),(R (R Z7611 u64 64) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3395⟩,⟨⟨Z812,Z6010,Z812,Z812⟩,⟨Z1604,Z6975,Z1604,Z1604⟩,(R u113 Z2515 113),Z3773⟩⟩,⟨⟨⟨Z172,(R (R Z5065 u14 14) u78 78),Z172,Z172⟩,⟨Z1125,(R Z6286 u16 16),Z1125,Z1125⟩,⟨Z1955,(R Z7321 u16 16),Z1955,Z1955⟩,(R (R Z2835 u87 87) u120 120)⟩,⟨⟨Z359,(R (R Z5181 u14 14) u78 78),Z359,Z359⟩,⟨(R u30 Z1318 30),Z6510,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2201,Z7474,Z2201,Z2201⟩,Z3093⟩,⟨⟨(R u107 Z557 107),Z5684,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1436,Z6789,Z1436,Z1436⟩,⟨(R u109 Z2321 109),Z7664,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3495⟩,⟨⟨Z927,Z6054,Z927,Z927⟩,⟨(R (R Z1673 u94 94) u128 128),(R (R Z7036 u64 64) u128 128),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,(R u113 Z2553 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5117 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1152 23),Z6334,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1992,(R Z7348 u16 16),Z1992,Z1992⟩,Z2968⟩,⟨⟨Z392,(R (R Z5243 u56 56) u120 120),Z392,Z392⟩,⟨(R Z1354 u94 94),(R (R Z6566 u64 64) u128 128),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2228 107),Z7512,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3153 u93 93)⟩,⟨⟨Z603,(R (R Z5779 u56 56) u120 120),Z603,Z603⟩,⟨(R u30 (R u29 Z1471 29) 30),Z6840,(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,⟨(R u109 Z2357 109),(R (R Z7696 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3618⟩,⟨⟨(R u20 Z992 20),(R Z6106 u16 16),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1778 u97 97),(R Z7175 u16 16),(R Z1778 u97 97),(R Z1778 u97 97)⟩,(R u113 Z2614 113),(R (R Z4759 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4765 u14 14) u78 78),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u20 Z997 20),Z6116,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1784,(R Z7184 u16 16),Z1784,Z1784⟩,(R u20 Z2648 20)⟩,⟨⟨(R u65 Z232 65),(R (R (R (R Z5123 u14 14) u56 56) u78 78) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1157 23),(R (R Z6348 u64 64) u128 128),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2018,(R Z7358 u16 16),Z2018,Z2018⟩,Z2976⟩,⟨⟨Z397,Z5255,Z397,Z397⟩,⟨Z1360,(R (R Z6626 u64 64) u128 128),Z1360,Z1360⟩,⟨(R u107 Z2234 107),Z7527,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3205 u128 128)⟩,⟨⟨Z613,(R (R Z5819 u56 56) u120 120),Z613,Z613⟩,⟨(R u30 (R u29 Z1521 29) 30),(R (R Z6877 u64 64) u128 128),(R u30 (R u29 Z1521 29) 30),(R u30 (R u29 Z1521 29) 30)⟩,⟨(R Z2381 u78 78),(R (R Z7722 u64 64) u128 128),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4899 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1090 u81 81) u87 87) u93 93),(R Z6170 u16 16),(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R Z1090 u81 81) u87 87) u93 93)⟩,⟨Z1859,(R (R Z7237 u64 64) u128 128),Z1859,Z1859⟩,(R u113 Z2719 113)⟩,⟨⟨Z292,(R (R Z5152 u14 14) u78 78),Z292,Z292⟩,⟨(R u23 (R u20 Z1207 20) 23),(R (R Z6398 u64 64) u128 128),(R u23 (R u20 Z1207 20) 23),(R u23 (R u20 Z1207 20) 23)⟩,⟨Z2060,Z7411,Z2060,Z2060⟩,Z2997⟩,⟨⟨(R Z480 u14 14),(R (R Z5308 u56 56) u120 120),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1399,Z6682,Z1399,Z1399⟩,⟨(R u43 Z2251 43),Z7580,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3263⟩,⟨⟨Z756,Z5976,Z756,Z756⟩,⟨Z1582,Z6935,Z1582,Z1582⟩,⟨(R Z2482 u128 128),(R (R Z7829 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4986,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1107,(R Z6246 u16 16),Z1107,Z1107⟩,⟨Z1889,(R Z7301 u16 16),Z1889,Z1889⟩,Z2780⟩,⟨⟨Z335,(R (R Z5169 u14 14) u78 78),Z335,Z335⟩,⟨(R (R Z1302 u81 81) u93 93),Z6468,(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R Z2100 u120 120),Z7436,(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3052⟩,⟨⟨Z512,Z5638,Z512,Z512⟩,⟨(R u20 Z1422 20),(R Z6764 u16 16),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u45 Z2308 45),(R (R Z7622 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3433⟩,⟨⟨Z823,Z6020,Z823,Z823⟩,⟨(R (R Z1622 u87 87) u93 93),Z6988,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,(R u49 Z2526 49),Z3830⟩⟩,⟨⟨⟨Z182,(R (R Z5070 u14 14) u78 78),Z182,Z182⟩,⟨Z1134,Z6300,Z1134,Z1134⟩,⟨Z1965,(R Z7328 u16 16),Z1965,Z1965⟩,(R u49 Z2902 49)⟩,⟨⟨Z380,(R (R (R (R Z5187 u14 14) u56 56) u78 78) u120 120),Z380,Z380⟩,⟨(R u30 Z1325 30),(R (R Z6530 u64 64) u128 128),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2206,Z7489,Z2206,Z2206⟩,Z3102⟩,⟨⟨(R Z586 u16 16),Z5701,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1446,Z6804,Z1446,Z1446⟩,⟨(R u109 Z2326 109),(R (R Z7672 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3572⟩,⟨⟨(R Z934 u81 81),Z6074,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1731,Z7070,Z1731,Z1731⟩,(R u113 Z2558 113),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4780 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1001 20),Z6130,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u107 Z1818 107),Z7191,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R (R Z2676 u84 84) u120 120)⟩,⟨⟨Z247,(R (R Z5129 u14 14) u78 78),Z247,Z247⟩,⟨(R u23 Z1161 23),Z6358,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2032,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2032,Z2032⟩,Z2984⟩,⟨⟨Z401,Z5274,Z401,Z401⟩,⟨Z1381,Z6638,Z1381,Z1381⟩,⟨(R u107 Z2238 107),(R (R Z7551 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3209 u94 94)⟩,⟨⟨Z617,Z5855,Z617,Z617⟩,⟨(R u30 (R u29 Z1528 29) 30),(R Z6901 u16 16),(R u30 (R u29 Z1528 29) 30),(R u30 (R u29 Z1528 29) 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7747 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4911 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,Z6194,Z1095,Z1095⟩,⟨Z1873,Z7255,Z1873,Z1873⟩,Z2731⟩,⟨⟨(R Z297 u78 78),(R (R Z5156 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),Z6420,(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨Z2076,Z7418,Z2076,Z2076⟩,(R u43 Z3009 43)⟩,⟨⟨Z488,(R (R Z5503 u56 56) u120 120),Z488,Z488⟩,⟨Z1410,Z6694,Z1410,Z1410⟩,⟨(R u107 Z2271 107),(R (R Z7587 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3328⟩,⟨⟨Z774,Z5986,Z774,Z774⟩,⟨(R u29 (R u23 Z1586 23) 29),(R (R Z6945 u64 64) u128 128),(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R Z2486 u128 128),(R (R Z7845 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5025 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1111,(R Z6264 u16 16),Z1111,Z1111⟩,⟨(R u109 Z1918 109),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2784 u120 120)⟩,⟨⟨(R Z349 u87 87),(R (R Z5173 u14 14) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1307,Z6482,Z1307,Z1307⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7445,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u107 Z542 107),Z5645,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u20 Z1427 20),(R Z6773 u16 16),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2313 109),(R (R Z7629 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3460⟩,⟨⟨(R Z827 u78 78),Z6032,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u30 Z1636 30),Z7012,(R u30 Z1636 30),(R u30 Z1636 30)⟩,(R u49 Z2530 49),Z3854⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z5090 u14 14) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1144,Z6310,Z1144,Z1144⟩,⟨Z1981,(R Z7333 u16 16),Z1981,Z1981⟩,Z2942⟩,⟨⟨Z384,(R (R Z5191 u14 14) u78 78),Z384,Z384⟩,⟨Z1341,Z6550,Z1341,Z1341⟩,⟨(R u43 Z2221 43),Z7501,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z591 u16 16),(R (R Z5764 u56 56) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1455,Z6813,Z1455,Z1455⟩,⟨(R u45 Z2330 45),(R (R Z7681 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3579⟩,⟨⟨(R (R (R Z983 u81 81) u84 84) u87 87),Z6086,(R (R (R Z983 u81 81) u84 84) u87 87),(R (R (R Z983 u81 81) u84 84) u87 87)⟩,⟨(R Z1756 u33 33),Z7129,(R Z1756 u33 33),(R Z1756 u33 33)⟩,(R u49 Z2588 49),(R (R Z4733 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4848,Z35,Z35⟩,⟨(R u20 Z1005 20),Z6142,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u107 Z1830 107),Z7204,(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2681⟩,⟨⟨(R Z272 u14 14),(R (R Z5133 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u23 Z1165 23),Z6370,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2048,Z7398,Z2048,Z2048⟩,Z2988⟩,⟨⟨(R u1 Z414 1),Z5289,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1387,Z6656,Z1387,Z1387⟩,⟨(R u43 Z2243 43),(R (R Z7560 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z5958,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u29 Z1573 29),(R Z6917 u16 16),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7765 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4916 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1099,Z6222,Z1099,Z1099⟩,⟨Z1879,Z7284,Z1879,Z1879⟩,(R Z2757 u56 56)⟩,⟨⟨(R u23 Z308 23),(R (R Z5160 u14 14) u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z6446 u64 64) u128 128),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2084,Z7424,Z2084,Z2084⟩,(R u107 Z3033 107)⟩,⟨⟨Z500,Z5614,Z500,Z500⟩,⟨Z1414,(R (R Z6708 u64 64) u128 128),Z1414,Z1414⟩,⟨(R u107 Z2275 107),Z7607,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3380⟩,⟨⟨Z809,Z6000,Z809,Z809⟩,⟨(R u23 Z1590 23),Z6963,(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u113 Z2508 113),Z3763⟩⟩,⟨⟨⟨Z159,(R (R Z5060 u14 14) u78 78),Z159,Z159⟩,⟨(R u30 Z1115 30),(R Z6278 u16 16),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u109 Z1931 109),(R Z7310 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u23 Z2807 23)⟩,⟨⟨Z353,(R (R Z5178 u14 14) u78 78),Z353,Z353⟩,⟨(R u30 Z1313 30),(R (R Z6492 u64 64) u128 128),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2176,(R (R Z7452 u64 64) u128 128),Z2176,Z2176⟩,(R Z3078 u64 64)⟩,⟨⟨(R u107 Z551 107),Z5666,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u20 Z1431 20),Z6779,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u109 Z2317 109),Z7647,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3465⟩,⟨⟨(R u20 Z894 20),Z6044,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1659,(R (R Z7030 u64 64) u128 128),Z1659,Z1659⟩,(R u113 Z2550 113),Z3861⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5097 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1149 23),Z6322,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1989,(R Z7339 u16 16),Z1989,Z1989⟩,Z2960⟩,⟨⟨Z389,Z5239,Z389,Z389⟩,⟨Z1348,Z6558,Z1348,Z1348⟩,⟨(R u43 Z2225 43),Z7507,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3139 109)⟩,⟨⟨Z597,Z5776,Z597,Z597⟩,⟨(R Z1463 u84 84),Z6824,(R Z1463 u84 84),(R Z1463 u84 84)⟩,⟨(R u45 Z2335 45),(R (R Z7687 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3603⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R (R Z6098 u64 64) u128 128),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1774,(R (R Z7162 u64 64) u128 128),Z1774,Z1774⟩,(R u113 Z2604 113),(R (R Z4755 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4879 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1009 20),Z6160,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1850,(R (R Z7226 u64 64) u128 128),Z1850,Z1850⟩,(R u113 Z2712 113)⟩,⟨⟨Z283,(R (R Z5137 u14 14) u78 78),Z283,Z283⟩,⟨(R u23 Z1170 23),Z6384,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2053,Z7405,Z2053,Z2053⟩,Z2993⟩,⟨⟨(R u65 Z446 65),Z5304,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,Z6674,Z1394,Z1394⟩,⟨(R u43 Z2247 43),Z7573,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z748 u16 16),(R Z5968 u16 16),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u23 Z1577 23),(R Z6930 u16 16),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7816 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4920 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u30 Z1103 30),(R Z6236 u16 16),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1885,(R Z7295 u16 16),Z1885,Z1885⟩,Z2770⟩,⟨⟨Z328,(R (R Z5165 u14 14) u78 78),Z328,Z328⟩,⟨(R Z1278 u17 17),Z6456,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2093,Z7430,Z2093,Z2093⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z507 u78 78),Z5627,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u20 Z1418 20),Z6731,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2299 45),Z7612,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3412⟩,⟨⟨Z813,Z6012,Z813,Z813⟩,⟨Z1605,Z6977,Z1605,Z1605⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3810⟩⟩,⟨⟨⟨Z174,(R (R Z5066 u14 14) u78 78),Z174,Z174⟩,⟨Z1127,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1127,Z1127⟩,⟨Z1956,(R Z7322 u16 16),Z1956,Z1956⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z365,(R (R (R (R Z5183 u14 14) u56 56) u78 78) u120 120),Z365,Z365⟩,⟨(R u30 Z1319 30),Z6514,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2202,Z7479,Z2202,Z2202⟩,Z3098⟩,⟨⟨(R u107 Z558 107),Z5685,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1440,(R (R Z6792 u64 64) u128 128),Z1440,Z1440⟩,⟨(R u109 Z2322 109),(R (R Z7666 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3496⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6056,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R (R Z1674 u94 94) u128 128),Z7049,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,(R u113 Z2554 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5118 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1153 23),Z6336,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1993,(R Z7351 u16 16),Z1993,Z1993⟩,Z2971⟩,⟨⟨Z393,Z5245,Z393,Z393⟩,⟨(R Z1355 u94 94),(R (R Z6568 u64 64) u128 128),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2229 107),Z7516,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3158⟩,⟨⟨Z604,Z5786,Z604,Z604⟩,⟨(R u30 (R u29 Z1473 29) 30),(R (R Z6847 u64 64) u128 128),(R u30 (R u29 Z1473 29) 30),(R u30 (R u29 Z1473 29) 30)⟩,⟨(R u109 Z2358 109),Z7706,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3619⟩,⟨⟨(R u20 Z993 20),(R Z6108 u16 16),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1779 u97 97),(R Z7176 u16 16),(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R u113 Z2616 113),(R (R Z4760 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4766 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z998 20),Z6120,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u43 Z1789 43),(R Z7186 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2662⟩,⟨⟨(R u65 Z237 65),(R (R Z5124 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1158 23),Z6352,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2020,(R Z7360 u16 16),Z2020,Z2020⟩,Z2978⟩,⟨⟨Z398,Z5257,Z398,Z398⟩,⟨Z1362,(R (R Z6628 u64 64) u128 128),Z1362,Z1362⟩,⟨(R u107 Z2235 107),(R (R Z7530 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨Z614,Z5826,Z614,Z614⟩,⟨(R u30 (R u29 Z1523 29) 30),(R (R Z6880 u64 64) u128 128),(R u30 (R u29 Z1523 29) 30),(R u30 (R u29 Z1523 29) 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7726 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4904 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1091 u81 81) u87 87),Z6174,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1862,Z7238,Z1862,Z1862⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z294 u78 78),(R (R (R (R Z5153 u14 14) u56 56) u78 78) u120 120),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1209 23),(R (R Z6400 u64 64) u128 128),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2062,Z7412,Z2062,Z2062⟩,Z2998⟩,⟨⟨(R Z481 u14 14),(R (R Z5309 u56 56) u120 120),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1407,(R (R Z6686 u64 64) u128 128),Z1407,Z1407⟩,⟨(R u43 Z2252 43),Z7582,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3317⟩,⟨⟨Z758,Z5980,Z758,Z758⟩,⟨(R u29 (R u23 Z1583 23) 29),Z6936,(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨Z2483,(R (R Z7831 u64 64) u128 128),Z2483,Z2483⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4989,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1108,(R Z6248 u16 16),Z1108,Z1108⟩,⟨Z1890,(R Z7302 u16 16),Z1890,Z1890⟩,(R Z2781 u120 120)⟩,⟨⟨Z341,(R (R Z5170 u14 14) u78 78),Z341,Z341⟩,⟨(R Z1304 u81 81),Z6476,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2101 u120 120),Z7440,(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z3061⟩,⟨⟨(R u43 Z519 43),(R (R Z5639 u56 56) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1423,(R Z6766 u16 16),Z1423,Z1423⟩,⟨(R u45 Z2310 45),Z7623,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3434⟩,⟨⟨(R Z824 u78 78),Z6022,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R Z1623 u87 87),(R (R Z6991 u64 64) u128 128),(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u49 Z2527 49),Z3842⟩⟩,⟨⟨⟨Z185,(R (R Z5071 u14 14) u78 78),Z185,Z185⟩,⟨Z1140,Z6302,Z1140,Z1140⟩,⟨Z1972,(R Z7330 u16 16),Z1972,Z1972⟩,(R u113 Z2928 113)⟩,⟨⟨Z381,(R (R (R (R Z5188 u14 14) u56 56) u78 78) u120 120),Z381,Z381⟩,⟨(R u30 Z1326 30),Z6540,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u43 Z2212 43),Z7490,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3103 u128 128)⟩,⟨⟨(R Z588 u16 16),(R (R Z5702 u56 56) u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1449,(R (R Z6805 u64 64) u128 128),Z1449,Z1449⟩,⟨(R u109 Z2327 109),Z7673,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3574⟩,⟨⟨Z936,Z6078,Z936,Z936⟩,⟨Z1742,Z7110,Z1742,Z1742⟩,Z2574,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4781,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1002 20),Z6132,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u107 Z1819 107),Z7192,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨Z263,(R (R Z5130 u14 14) u78 78),Z263,Z263⟩,⟨(R u23 Z1162 23),Z6360,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2043,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2043,Z2043⟩,Z2985⟩,⟨⟨Z404,Z5276,Z404,Z404⟩,⟨Z1382,Z6642,Z1382,Z1382⟩,⟨(R u107 Z2239 107),Z7552,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5860,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u30 Z1532 30),Z6905,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7753 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4912 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1096,Z6206,Z1096,Z1096⟩,⟨Z1875,(R (R Z7256 u64 64) u128 128),Z1875,Z1875⟩,Z2734⟩,⟨⟨(R Z298 u78 78),(R (R Z5157 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),Z6432,(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z2077,Z7419,Z2077,Z2077⟩,(R u43 Z3018 43)⟩,⟨⟨Z489,Z5593,Z489,Z489⟩,⟨Z1411,(R (R Z6698 u64 64) u128 128),Z1411,Z1411⟩,⟨(R u107 Z2272 107),Z7593,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3339⟩,⟨⟨Z775,Z5990,Z775,Z775⟩,⟨(R u29 (R u23 Z1587 23) 29),Z6954,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7848 u64 64) u128 128),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3760⟩⟩,⟨⟨⟨Z139,Z5026,Z139,Z139⟩,⟨(R u30 Z1112 30),(R Z6266 u16 16),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u109 Z1924 109),(R Z7307 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2785⟩,⟨⟨(R Z350 u87 87),(R (R (R (R Z5174 u14 14) u56 56) u78 78) u120 120),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u30 Z1308 30),Z6484,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7448,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u107 Z545 107),(R (R Z5647 u56 56) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u20 Z1428 20),(R Z6774 u16 16),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u109 Z2314 109),(R (R Z7632 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3462⟩,⟨⟨Z828,Z6034,Z828,Z828⟩,⟨(R (R Z1650 u16 16) u64 64),Z7018,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2531 49),Z3858⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z5092 u14 14) u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1145 u94 94),Z6312,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1982,(R Z7335 u16 16),Z1982,Z1982⟩,Z2946⟩,⟨⟨Z385,(R (R Z5192 u14 14) u78 78),Z385,Z385⟩,⟨Z1342,Z6552,Z1342,Z1342⟩,⟨(R u43 Z2222 43),Z7502,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z592,Z5766,Z592,Z592⟩,⟨Z1458,(R (R Z6817 u64 64) u128 128),Z1458,Z1458⟩,⟨(R u45 Z2331 45),Z7683,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3582⟩,⟨⟨(R (R (R Z984 u81 81) u84 84) u87 87),Z6088,(R (R (R Z984 u81 81) u84 84) u87 87),(R (R (R Z984 u81 81) u84 84) u87 87)⟩,⟨Z1768,Z7133,Z1768,Z1768⟩,(R u49 Z2591 49),(R (R Z4747 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4864 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1006 20),Z6150,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1833 u97 97),Z7207,(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z273 u14 14),(R (R (R (R Z5134 u14 14) u56 56) u78 78) u120 120),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u23 Z1166 23),Z6372,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2049,Z7399,Z2049,Z2049⟩,Z2989⟩,⟨⟨(R u65 Z434 65),Z5290,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,Z6658,Z1388,Z1388⟩,⟨(R u43 Z2244 43),(R (R Z7566 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3236 u64 64)⟩,⟨⟨Z724,Z5960,Z724,Z724⟩,⟨(R u29 (R u23 Z1574 23) 29),(R Z6919 u16 16),(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨Z2435,(R (R Z7767 u64 64) u128 128),Z2435,Z2435⟩,Z3683⟩⟩,⟨⟨⟨Z87,(R (R (R (R Z4917 u14 14) u56 56) u78 78) u120 120),Z87,Z87⟩,⟨(R u30 Z1100 30),Z6226,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1880,Z7285,Z1880,Z1880⟩,Z2759⟩,⟨⟨Z309,(R (R (R (R Z5161 u14 14) u56 56) u78 78) u120 120),Z309,Z309⟩,⟨Z1254,(R (R Z6448 u64 64) u128 128),Z1254,Z1254⟩,⟨Z2086,Z7426,Z2086,Z2086⟩,(R u107 Z3035 107)⟩,⟨⟨Z501,Z5615,Z501,Z501⟩,⟨(R u20 Z1415 20),(R (R Z6710 u64 64) u128 128),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u107 Z2276 107),Z7608,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3392⟩,⟨⟨Z810,Z6002,Z810,Z810⟩,⟨Z1591,Z6967,Z1591,Z1591⟩,(R u113 Z2511 113),Z3764⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5061 u14 14) u78 78),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1122,(R Z6280 u16 16),Z1122,Z1122⟩,⟨(R Z1939 u97 97),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z1939 u97 97),(R Z1939 u97 97)⟩,Z2827⟩,⟨⟨Z356,(R (R (R (R Z5179 u14 14) u56 56) u78 78) u120 120),Z356,Z356⟩,⟨(R u30 Z1314 30),Z6494,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2177,Z7464,Z2177,Z2177⟩,Z3080⟩,⟨⟨(R u107 Z554 107),Z5669,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1432,Z6781,Z1432,Z1432⟩,⟨(R u109 Z2319 109),(R (R Z7651 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3467⟩,⟨⟨(R Z908 u17 17),Z6046,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1668,Z7032,Z1668,Z1668⟩,(R u113 Z2551 113),Z3863⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R (R Z5098 u14 14) u56 56) u78 78) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1150 23),Z6330,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1990,(R (R (R Z7342 u16 16) u64 64) u128 128),Z1990,Z1990⟩,Z2962⟩,⟨⟨Z390,Z5240,Z390,Z390⟩,⟨Z1349,Z6560,Z1349,Z1349⟩,⟨(R u107 Z2226 107),Z7510,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z599,Z5777,Z599,Z599⟩,⟨(R u30 (R u29 Z1467 29) 30),Z6825,(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,⟨(R u45 Z2337 45),Z7693,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3614⟩,⟨⟨(R u20 Z990 20),(R (R Z6100 u64 64) u128 128),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1775,(R (R Z7172 u64 64) u128 128),Z1775,Z1775⟩,(R u113 Z2605 113),(R (R Z4756 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4885 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,Z6162,Z1042,Z1042⟩,⟨Z1853,Z7230,Z1853,Z1853⟩,(R u113 Z2713 113)⟩,⟨⟨Z285,(R (R Z5148 u14 14) u78 78),Z285,Z285⟩,⟨Z1201,Z6386,Z1201,Z1201⟩,⟨Z2054,Z7406,Z2054,Z2054⟩,Z2994⟩,⟨⟨Z455,Z5305,Z455,Z455⟩,⟨Z1395,Z6676,Z1395,Z1395⟩,⟨(R u43 Z2248 43),Z7574,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z749 u16 16),Z5970,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1578,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1578,Z1578⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7817 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4928,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u30 Z1104 30),(R Z6238 u16 16),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1886,(R Z7296 u16 16),Z1886,Z1886⟩,Z2777⟩,⟨⟨Z330,(R (R Z5166 u14 14) u78 78),Z330,Z330⟩,⟨Z1283,Z6462,Z1283,Z1283⟩,⟨(R Z2096 u120 120),Z7432,(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z508 u78 78),(R (R Z5628 u56 56) u120 120),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1419,Z6741,Z1419,Z1419⟩,⟨(R u45 Z2300 45),Z7613,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3417⟩,⟨⟨Z820,Z6014,Z820,Z820⟩,⟨Z1608,Z6978,Z1608,Z1608⟩,Z2522,Z3813⟩⟩,⟨⟨⟨Z176,(R (R Z5067 u14 14) u78 78),Z176,Z176⟩,⟨Z1128,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1128,Z1128⟩,⟨Z1959,(R Z7325 u16 16),Z1959,Z1959⟩,(R (R Z2837 u87 87) u120 120)⟩,⟨⟨Z369,(R (R Z5184 u14 14) u78 78),Z369,Z369⟩,⟨(R u30 Z1320 30),Z6518,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2203,(R (R Z7482 u64 64) u128 128),Z2203,Z2203⟩,(R Z3099 u128 128)⟩,⟨⟨Z559,Z5690,Z559,Z559⟩,⟨Z1442,Z6794,Z1442,Z1442⟩,⟨(R u109 Z2323 109),Z7667,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3540⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z6058,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z7056 u16 16),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,(R u113 Z2555 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5119 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1154 23),Z6338,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1994,(R (R (R Z7352 u16 16) u64 64) u128 128),Z1994,Z1994⟩,Z2972⟩,⟨⟨Z394,Z5248,Z394,Z394⟩,⟨(R Z1356 u94 94),Z6610,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2230 107),Z7517,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u30 Z3176 30)⟩,⟨⟨Z605,(R (R Z5792 u56 56) u120 120),Z605,Z605⟩,⟨(R u29 Z1477 29),(R (R Z6862 u64 64) u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2360 109),Z7707,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3620⟩,⟨⟨(R u20 Z994 20),Z6110,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1780 u97 97),(R Z7177 u16 16),(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u113 Z2617 113),(R (R Z4761 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4767 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z999 20),Z6124,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1807 u33 33),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z1807 u33 33),(R Z1807 u33 33)⟩,Z2668⟩,⟨⟨(R u65 Z239 65),(R (R Z5125 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1159 23),Z6354,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2022,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2022,Z2022⟩,Z2979⟩,⟨⟨Z399,Z5268,Z399,Z399⟩,⟨Z1365,Z6630,Z1365,Z1365⟩,⟨(R u107 Z2236 107),(R (R Z7545 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨Z615,(R (R Z5828 u56 56) u120 120),Z615,Z615⟩,⟨(R u30 (R u29 Z1524 29) 30),(R (R Z6883 u64 64) u128 128),(R u30 (R u29 Z1524 29) 30),(R u30 (R u29 Z1524 29) 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7732 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4908 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1093 u81 81) u93 93),Z6178,(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z1866,Z7246,Z1866,Z1866⟩,(R u113 Z2725 113)⟩,⟨⟨(R Z295 u78 78),(R (R Z5154 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u20 Z1218 20),Z6404,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2064,Z7413,Z2064,Z2064⟩,Z2999⟩,⟨⟨(R Z484 u14 14),(R (R Z5439 u56 56) u120 120),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1408,(R (R Z6688 u64 64) u128 128),Z1408,Z1408⟩,⟨(R u107 Z2269 107),Z7583,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3321⟩,⟨⟨Z772,Z5982,Z772,Z772⟩,⟨(R u29 Z1584 29),Z6941,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R Z2484 u128 128),(R (R Z7839 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4992,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 Z1109 30),(R Z6254 u16 16),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u45 Z1892 45),(R Z7303 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2782 u120 120)⟩,⟨⟨Z344,(R (R Z5171 u14 14) u78 78),Z344,Z344⟩,⟨(R (R Z1305 u81 81) u93 93),Z6478,(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7442,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3067⟩,⟨⟨(R u43 Z522 43),(R (R Z5643 u56 56) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1425,(R Z6767 u16 16),Z1425,Z1425⟩,⟨(R u45 Z2311 45),(R (R Z7626 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3437⟩,⟨⟨(R Z825 u78 78),(R (R Z6026 u64 64) u128 128),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1624 u87 87) u93 93),Z6997,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,(R u49 Z2528 49),Z3847⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5072 u14 14) u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1142 u94 94),Z6304,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1973,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1973,Z1973⟩,(R u113 Z2934 113)⟩,⟨⟨Z382,(R (R (R (R Z5189 u14 14) u56 56) u78 78) u120 120),Z382,Z382⟩,⟨Z1335,Z6542,Z1335,Z1335⟩,⟨(R u43 Z2213 43),Z7493,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3104 u128 128)⟩,⟨⟨Z589,(R (R Z5703 u56 56) u120 120),Z589,Z589⟩,⟨Z1451,Z6811,Z1451,Z1451⟩,⟨(R u109 Z2328 109),(R (R Z7677 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3575⟩,⟨⟨(R u23 (R u20 Z941 20) 23),Z6082,(R u23 (R u20 Z941 20) 23),(R u23 (R u20 Z941 20) 23)⟩,⟨(R Z1754 u33 33),(R (R Z7117 u64 64) u128 128),(R Z1754 u33 33),(R Z1754 u33 33)⟩,Z2575,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4834 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1003 20),Z6138,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u107 Z1827 107),Z7200,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R (R Z2679 u84 84) u120 120)⟩,⟨⟨(R Z268 u14 14),(R (R Z5131 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u23 Z1163 23),Z6362,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2044,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2044,Z2044⟩,Z2986⟩,⟨⟨Z405,(R (R Z5281 u56 56) u120 120),Z405,Z405⟩,⟨Z1383,Z6646,Z1383,Z1383⟩,⟨(R u107 Z2240 107),(R (R Z7556 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3211⟩,⟨⟨(R u109 Z657 109),Z5954,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 (R Z1545 u14 14) 30),Z6913,(R u30 (R Z1545 u14 14) 30),(R u30 (R Z1545 u14 14) 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7758 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4913 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1097 30),Z6214,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1876,(R (R Z7271 u64 64) u128 128),Z1876,Z1876⟩,Z2754⟩,⟨⟨(R Z299 u78 78),(R (R Z5158 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1251 u87 87) u120 120),Z6436,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2080,(R (R Z7422 u64 64) u128 128),Z2080,Z2080⟩,(R u107 Z3028 107)⟩,⟨⟨Z495,(R (R Z5594 u56 56) u120 120),Z495,Z495⟩,⟨Z1412,(R (R Z6700 u64 64) u128 128),Z1412,Z1412⟩,⟨(R u107 Z2273 107),(R (R Z7596 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3375⟩,⟨⟨Z776,Z5992,Z776,Z776⟩,⟨(R u29 Z1588 29),Z6959,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 Z2506 113),(R (R Z7851 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3761⟩⟩,⟨⟨⟨Z141,(R (R Z5052 u56 56) u120 120),Z141,Z141⟩,⟨(R u30 Z1113 30),(R Z6274 u16 16),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u109 Z1925 109),(R Z7308 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2786 u120 120)⟩,⟨⟨(R Z351 u87 87),(R (R Z5175 u14 14) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1309,Z6486,Z1309,Z1309⟩,⟨Z2155,Z7449,Z2155,Z2155⟩,Z3076⟩,⟨⟨(R u107 Z547 107),Z5650,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1429,(R Z6775 u16 16),Z1429,Z1429⟩,⟨(R u109 Z2315 109),Z7639,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3463⟩,⟨⟨(R Z829 u78 78),(R Z6038 u16 16),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1656,(R (R Z7021 u64 64) u128 128),Z1656,Z1656⟩,(R u49 Z2532 49),Z3859⟩⟩,⟨⟨⟨(R Z193 u84 84),(R (R Z5094 u14 14) u78 78),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1146 u94 94),Z6318,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1985,(R Z7337 u16 16),Z1985,Z1985⟩,Z2958⟩,⟨⟨Z386,Z5221,Z386,Z386⟩,⟨Z1343,Z6554,Z1343,Z1343⟩,⟨(R u43 Z2223 43),Z7504,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u109 Z3134 109)⟩,⟨⟨Z594,(R (R Z5770 u56 56) u120 120),Z594,Z594⟩,⟨(R Z1460 u84 84),Z6822,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2332 45),(R (R Z7684 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3591⟩,⟨⟨(R (R (R Z985 u81 81) u84 84) u87 87),Z6090,(R (R (R Z985 u81 81) u84 84) u87 87),(R (R (R Z985 u81 81) u84 84) u87 87)⟩,⟨Z1771,(R (R Z7136 u64 64) u128 128),Z1771,Z1771⟩,(R u113 Z2602 113),Z4748⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4872 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1007 20),Z6152,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1837,Z7210,Z1837,Z1837⟩,(R u49 Z2688 49)⟩,⟨⟨Z276,(R (R Z5135 u14 14) u78 78),Z276,Z276⟩,⟨(R u23 Z1167 23),Z6374,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2050,Z7400,Z2050,Z2050⟩,Z2990⟩,⟨⟨(R u65 Z437 65),Z5295,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1391,(R (R Z6670 u64 64) u128 128),Z1391,Z1391⟩,⟨(R u43 Z2245 43),Z7567,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3250⟩,⟨⟨(R Z746 u16 16),Z5962,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1575 29),(R Z6922 u16 16),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R Z2457 u16 16),(R (R Z7768 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4918 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1101,(R (R Z6230 u64 64) u128 128),Z1101,Z1101⟩,⟨Z1882,(R (R Z7291 u64 64) u128 128),Z1882,Z1882⟩,Z2768⟩,⟨⟨(R u23 Z310 23),(R (R Z5163 u14 14) u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u29 Z1255 29),Z6450,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2088,Z7427,Z2088,Z2088⟩,(R u107 Z3037 107)⟩,⟨⟨Z505,(R (R Z5621 u56 56) u120 120),Z505,Z505⟩,⟨Z1416,(R (R Z6712 u64 64) u128 128),Z1416,Z1416⟩,⟨(R u107 Z2277 107),Z7610,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3394⟩,⟨⟨Z811,Z6008,Z811,Z811⟩,⟨(R u23 Z1592 23),(R (R Z6970 u64 64) u128 128),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u113 Z2512 113),Z3765⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5064 u14 14) u78 78),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1124,(R Z6284 u16 16),Z1124,Z1124⟩,⟨Z1943,(R Z7320 u16 16),Z1943,Z1943⟩,Z2830⟩,⟨⟨Z357,(R (R Z5180 u14 14) u78 78),Z357,Z357⟩,⟨Z1317,Z6506,Z1317,Z1317⟩,⟨Z2178,(R (R Z7467 u64 64) u128 128),Z2178,Z2178⟩,Z3092⟩,⟨⟨(R u107 Z556 107),Z5678,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u20 Z1433 20),Z6788,(R u20 Z1433 20),(R u20 Z1433 20)⟩,⟨(R u109 Z2320 109),Z7663,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3491⟩,⟨⟨Z926,Z6048,Z926,Z926⟩,⟨(R Z1672 u94 94),(R (R Z7033 u64 64) u128 128),(R Z1672 u94 94),(R Z1672 u94 94)⟩,(R u113 Z2552 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5115 u14 14) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 Z1151 23),Z6332,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1991,(R Z7343 u16 16),Z1991,Z1991⟩,Z2965⟩,⟨⟨Z391,Z5242,Z391,Z391⟩,⟨Z1353,Z6562,Z1353,Z1353⟩,⟨(R u107 Z2227 107),(R (R Z7511 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z602,Z5778,Z602,Z602⟩,⟨(R u30 (R u29 Z1468 29) 30),(R (R Z6828 u64 64) u128 128),(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,⟨(R u109 Z2356 109),Z7695,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3616⟩,⟨⟨(R u20 Z991 20),Z6102,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1777,(R Z7173 u16 16),Z1777,Z1777⟩,(R u113 Z2613 113),(R (R Z4758 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4886,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 (R u23 Z1044 23) 29),(R (R Z6166 u64 64) u128 128),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1856,Z7233,Z1856,Z1856⟩,(R u113 Z2714 113)⟩,⟨⟨Z286,(R (R Z5149 u14 14) u78 78),Z286,Z286⟩,⟨(R u23 (R u20 Z1202 20) 23),Z6392,(R u23 (R u20 Z1202 20) 23),(R u23 (R u20 Z1202 20) 23)⟩,⟨Z2056,Z7409,Z2056,Z2056⟩,Z2995⟩,⟨⟨Z459,Z5306,Z459,Z459⟩,⟨Z1397,Z6678,Z1397,Z1397⟩,⟨(R u43 Z2249 43),(R (R Z7577 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3261 u128 128)⟩,⟨⟨Z750,Z5972,Z750,Z750⟩,⟨(R u23 Z1580 23),Z6933,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨Z2476,(R (R Z7822 u64 64) u128 128),Z2476,Z2476⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4932,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1105,(R Z6240 u16 16),Z1105,Z1105⟩,⟨Z1887,(R Z7297 u16 16),Z1887,Z1887⟩,Z2778⟩,⟨⟨Z331,(R (R Z5167 u14 14) u78 78),Z331,Z331⟩,⟨Z1284,Z6464,Z1284,Z1284⟩,⟨(R Z2098 u120 120),(R (R Z7433 u64 64) u128 128),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z510 u78 78),(R (R Z5634 u56 56) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1420,Z6746,Z1420,Z1420⟩,⟨(R u45 Z2301 45),(R (R Z7617 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3418⟩,⟨⟨Z821,Z6016,Z821,Z821⟩,⟨Z1617,Z6980,Z1617,Z1617⟩,(R u49 Z2523 49),Z3817⟩⟩,⟨⟨⟨Z178,(R (R Z5068 u14 14) u78 78),Z178,Z178⟩,⟨Z1131,Z6294,Z1131,Z1131⟩,⟨Z1962,(R Z7326 u16 16),Z1962,Z1962⟩,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨(R Z377 u16 16),(R (R Z5185 u14 14) u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1321,Z6522,Z1321,Z1321⟩,⟨Z2204,(R (R Z7485 u64 64) u128 128),Z2204,Z2204⟩,(R Z3100 u128 128)⟩,⟨⟨Z565,Z5699,Z565,Z565⟩,⟨Z1443,Z6800,Z1443,Z1443⟩,⟨(R u109 Z2324 109),Z7668,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3553⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6062,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1676 u128 128),(R Z7058 u16 16),(R Z1676 u128 128),(R Z1676 u128 128)⟩,(R u113 Z2556 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5121 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1155 23),Z6340,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1995,(R Z7354 u16 16),Z1995,Z1995⟩,Z2973⟩,⟨⟨Z395,Z5253,Z395,Z395⟩,⟨(R Z1358 u94 94),Z6612,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2232 107),(R (R Z7521 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3189⟩,⟨⟨Z608,(R (R Z5798 u56 56) u120 120),Z608,Z608⟩,⟨(R u29 Z1492 29),Z6869,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u109 Z2361 109),Z7708,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3635⟩,⟨⟨(R u20 Z995 20),Z6112,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1781 u97 97),(R Z7178 u16 16),(R Z1781 u97 97),(R Z1781 u97 97)⟩,Z2626,(R (R Z4763 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24471 ok24471)
