import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s37623 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3490079) (lf 1098975076840013872) (lf 155655)) (node (lf 128105521225897) (lf 1008919579315667022) (lf 128105521225897) (lf 128105521225897)) (node (lf 8560262142083443753096) (lf 113262583201856) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789388457) (lf 8560036922513145774088) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10403029131) (lf 3375457) (lf 8707664933691781955620) (lf 10403029131)) (node (lf 1466419) (lf 900822184887795740) (lf 1466419) (lf 1466419)) (node (lf 132506252353737) (lf 9150512904345811009594) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773452495) (lf 7674584201973245181964) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46732801187861) (lf 105564055535644) (lf 104465013653546) (lf 46732801187861)) (node (lf 1116998273120764072) (lf 123155906297886) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 14564368585) (lf 1135043453861691468) (lf 14564368585) (lf 14564368585)) (node (lf 139104664461525) (lf 134149814779916) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 123158188531870) (lf 13826023502) (lf 134152767569976) (lf 123158188531870)) (node (lf 106115691421873) (lf 8265006128515753967656) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892581) (lf 1062972119015325738) (lf 1892581) (lf 1892581)) (node (lf 1711436586065756252) (lf 6789203541226405904404) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 104466222415934) (lf 7158066364012550996100)) (node (lf 2885984269) (lf 1135039060579942512) (lf 2885984269) (lf 2885984269)) (node (lf 59928820162573) (lf 14227767372) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960491) (lf 855787292420718600) (lf 7449960491) (lf 7449960491))) (node (node (lf 9463480452) (lf 3342697) (lf 104464611000356) (lf 9463480452)) (node (lf 64324987412501) (lf 1135012667535654940) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632900) (lf 8855337980866691924032) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107217) (lf 8707628891700623392780) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 86871553228934) (lf 756694358199435294) (lf 8781478938181588418608) (lf 86871553228934)) (node (lf 103916399648939) (lf 7822284265248361283614) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056413) (lf 9298276022413756923988) (lf 2056413) (lf 2056413)) (node (lf 13798732086666477846630) (lf 846773496498749454) (lf 13798732086666477846630) (lf 13798732086666477846630))) (node (node (lf 125906229436549) (lf 16912769148) (lf 114361960628286) (lf 125906229436549)) (node (lf 614467) (lf 105565196386356) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 1540179) (lf 1876069) (lf 1876069)) (node (lf 2089087) (lf 114359142055956) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 1099005863165591656) (lf 13221601413)) (node (lf 12819243151) (lf 810740295393411100) (lf 12819243151) (lf 12819243151)) (node (lf 131405666967751) (lf 139652204838996) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389533805) (lf 78074720927756) (lf 8389533805) (lf 8389533805))) (node (node (lf 1006739465) (lf 3252619) (lf 8560118003799113007142) (lf 1006739465)) (node (lf 103916265447589) (lf 1117005965339246620) (lf 103916265447589) (lf 103916265447589)) (node (lf 680007) (lf 9298239982621621616704) (lf 680007) (lf 680007)) (node (lf 16846332147) (lf 97865930522636) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671579283) (lf 1008913529518686238) (lf 134152230699056) (lf 10671579283)) (node (lf 105565801365684) (lf 9298113863140357341214) (lf 105565801365684) (lf 105565801365684)) (node (lf 6241820701) (lf 950363984375562252) (lf 6241820701) (lf 6241820701)) (node (lf 13872496542763149099064) (lf 801728704534691860) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 57727112241189) (lf 1116999922454822970) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026937276495052932) (lf 7822320306140008218676) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676901) (lf 7010393326728413020168) (lf 15906676901) (lf 15906676901)) (node (lf 3195139) (lf 882795697656070180) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122313) (lf 3440975) (lf 6789167521225479897124) (lf 1122313)) (node (lf 1450033) (lf 1080962874132037660) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 9298023806540972556346) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574799) (lf 792721504743063564) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 82814444134824463330082835) (lf 3506557) (lf 6789203553321033809962) (lf 82814444134824463330082835)) (node (lf 1515577) (lf 6862945487022662680606) (lf 1515577) (lf 1515577)) (node (lf 2023623) (lf 9298239987019668127816) (lf 2023623) (lf 2023623)) (node (lf 112434676557187077582389300) (lf 12617613324) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10551960982613777367054) (lf 900818886352863267) (lf 936852088934760504) (lf 10551960982613777367054)) (node (lf 17114341567) (lf 102265856147496) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 129757338665068) (lf 1843297) (lf 1843297)) (node (lf 8389615675) (lf 90169885884436) (lf 8389615675) (lf 8389615675))) (node (node (lf 57728185999369) (lf 1080973874818842696) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877828) (lf 8855446060660679245876) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642313) (lf 801728703729385480) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375385) (lf 801734202898137130) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 882803394237464626) (lf 1204357)) (node (lf 8560118005452542083208) (lf 1135023667417153620) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7181295691) (lf 136352327729216) (lf 7181295691) (lf 7181295691)) (node (lf 136905372803241) (lf 846770197561163784) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624270987) (lf 3490145) (lf 7674674287159932289060) (lf 13624270987)) (node (lf 133603213615283) (lf 1008908577555300380) (lf 133603213615283) (lf 133603213615283)) (node (lf 131956429430990) (lf 8855392020763685584954) (lf 131956429430990) (lf 131956429430990)) (node (lf 1974385) (lf 6272640659568023879692) (lf 1974385) (lf 1974385))) (node (node (lf 98966046916740) (lf 5100560412) (lf 9003074050948594499626) (lf 98966046916740)) (node (lf 1116998273120764072) (lf 139648580960286) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 16711885001) (lf 9150539936938691559502) (lf 16711885001) (lf 16711885001)) (node (lf 9298276040563618513108) (lf 738678309348737038) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 319523) (lf 14228676692) (lf 1062953978281427006) (lf 319523)) (node (lf 106115691323553) (lf 9150485872852442087464) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876131) (lf 14966718512) (lf 1876131) (lf 1876131)) (node (lf 139105067245805) (lf 97866467393556) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4630585349) (lf 3309887) (lf 129754989854828) (lf 4630585349)) (node (lf 7315267621) (lf 1144052856904466556) (lf 7315267621) (lf 7315267621)) (node (lf 100344827885064449117683724) (lf 16912449612) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726091) (lf 1098981672299167752) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155204) (lf 3285391) (lf 129753378816036) (lf 1155204)) (node (lf 64324987297813) (lf 1080973869248479260) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330671253) (lf 1008911876090331200) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057856721) (lf 6789194529629104635916) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3825377289) (lf 837759151492251678) (lf 936852088397889584) (lf 3825377289)) (node (lf 102816351084699) (lf 9150485867354883948574) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728667) (lf 9372081019704308629600) (lf 1728667) (lf 1728667)) (node (lf 17114783987) (lf 855787292823371790) (lf 17114783987) (lf 17114783987))) (node (node (lf 8412526037914533249156) (lf 17046683715) (lf 114362363281476) (lf 8412526037914533249156)) (node (lf 1613893) (lf 116560312827956) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 14161576004) (lf 7047258149) (lf 7047258149)) (node (lf 14093884494345342271550) (lf 8781713109969049321492) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 7231862348606289805445) (lf 3424585) (lf 15839002732) (lf 7231862348606289805445)) (node (lf 11476983951) (lf 900812289282998300) (lf 11476983951) (lf 11476983951)) (node (lf 8191291231262545068174) (lf 139653010145376) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110016824881924623630630988) (lf 6493920523659648335884) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5435940873) (lf 3424633) (lf 1044938478783889446) (lf 5435940873)) (node (lf 134702591025317) (lf 1117009263874179100) (lf 134702591025317) (lf 134702591025317)) (node (lf 581655) (lf 927851479636213832) (lf 581655) (lf 581655)) (node (lf 9224480056519836713138) (lf 8560117989505461846028) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550627467) (lf 1144021518340046878) (lf 101167015591986) (lf 12550627467)) (node (lf 138551351550132) (lf 9371954882630858309662) (lf 138551351550132) (lf 138551351550132)) (node (lf 15101305045) (lf 1062972117002059788) (lf 15101305045) (lf 15101305045)) (node (lf 136905641238713) (lf 882793497827508244) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 31338833174537) (lf 107215269232704) (lf 31338833174537) (lf 31338833174537)) (node (lf 4899528711) (lf 1080962874132234292) (lf 4899528711) (lf 4899528711)) (node (lf 9003074085041038983332) (lf 720654014831771656) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326211) (lf 1098968479770247204) (lf 3326211) (lf 3326211)))) (node (node (node (lf 598025) (lf 3391829) (lf 93469494558756) (lf 598025)) (node (lf 532529) (lf 12482723868) (lf 532529) (lf 532529)) (node (lf 62127843418185) (lf 8265042167208377647162) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503584177088541573222) (lf 882793497290637324) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 12013756563) (lf 3408255) (lf 97867943788586) (lf 12013756563)) (node (lf 3825639465) (lf 810734799445983262) (lf 3825639465) (lf 3825639465)) (node (lf 1777753) (lf 1008919572671742028) (lf 1777753) (lf 1777753)) (node (lf 139104933028083) (lf 9002866868873060663308) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 105014166282391) (lf 954870335466537012) (lf 1098981675520393272) (lf 105014166282391)) (node (lf 140200551866527) (lf 116559507521576) (lf 140200551866527) (lf 140200551866527)) (node (lf 1585320401457315920) (lf 1004399484933111844) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 16980599019) (lf 846770198366470164) (lf 16980599019) (lf 16980599019))) (node (node (lf 128104447402149) (lf 1144024269602144328) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 105565599039546) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487820872) (lf 1044923083607834632) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490073) (lf 1044928582776586282) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 11946688562) (lf 1204359)) (node (lf 10994736881380117200906) (lf 1117015863829921888) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13893197963) (lf 113263120072776) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579048063144) (lf 8560081958509419560968) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1946263563) (lf 3195235) (lf 101166076067876) (lf 1946263563)) (node (lf 8929061900174174208146) (lf 1144016568389681180) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 942163) (lf 9298167921729048674362) (lf 942163) (lf 942163)) (node (lf 62129856913489) (lf 91268860657676) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954862087049461892) (lf 123156241842204) (lf 8560090987698906873904) (lf 954862087049461892)) (node (lf 34638576050203) (lf 8264979101420431556638) (lf 34638576050203) (lf 34638576050203)) (node (lf 680011) (lf 9298167932724164952142) (lf 680011) (lf 680011)) (node (lf 9298262528114529304756) (lf 103364831592462) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1368227) (lf 15033983072) (lf 1062963873886077008) (lf 1368227)) (node (lf 106115288670369) (lf 7822347321140702724136) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892515) (lf 1098994319501459506) (lf 1892515) (lf 1892515)) (node (lf 139104664395965) (lf 9002839851673342902292) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 1098982773421408318) (lf 4630683653)) (node (lf 1351139265060569100) (lf 864777994168942620) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 1695823) (lf 131955220676686) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 114358336749576) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961593097067773902854) (lf 3457393) (lf 846770199574429734) (lf 9961593097067773902854)) (node (lf 101716973740181) (lf 113254932774940) (lf 101716973740181) (lf 101716973740181)) (node (lf 8117540287063797563540) (lf 7822347334334842257472) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919587536) (lf 8560081960708442816524) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1261056277933637640) (lf 878307491057238046) (lf 12617908272) (lf 1261056277933637640)) (node (lf 9224227824150620029082) (lf 1116979577060163614) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956932425629850) (lf 1004384089891045384) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440393833) (lf 107761669537806) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1324114368157466630) (lf 107214866579514) (lf 129756331606096) (lf 1324114368157466630)) (node (lf 97926681115941660810297348) (lf 138550545711156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 5460866824533992112136) (lf 7852564517) (lf 7852564517)) (node (lf 140204578824383) (lf 134150351650836) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9597689991) (lf 3244363) (lf 6494001601647080685604) (lf 9597689991)) (node (lf 16040419471) (lf 1080956277062172700) (lf 16040419471) (lf 16040419471)) (node (lf 1712209) (lf 138555109113976) (lf 1712209) (lf 1712209)) (node (lf 1135039063399416036) (lf 7231790286609372577804) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5436219405) (lf 3539321) (lf 6567833617236861780010) (lf 5436219405)) (node (lf 134702859460757) (lf 1117024657037197340) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827033) (lf 1144024264971223112) (lf 1827033) (lf 1827033)) (node (lf 68727329415253) (lf 101164465455116) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1279072873654468628) (lf 837761900606865448) (lf 104465550524466) (lf 1279072873654468628)) (node (lf 69823350956063) (lf 9298275992726942973982) (lf 69823350956063) (lf 69823350956063)) (node (lf 794719) (lf 87970863112212) (lf 794719) (lf 794719)) (node (lf 1121531563521933496) (lf 1098966279941685268) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 26940786647049) (lf 1116999922857476160) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503843527) (lf 7822347327737772490804) (lf 15503843527) (lf 15503843527)) (node (lf 7449927719) (lf 720657313366704136) (lf 7449927719) (lf 7449927719)) (node (lf 3375377) (lf 801732003874881574) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110512261111941) (lf 3539285) (lf 7010555471708161441828) (lf 110512261111941)) (node (lf 62126769446953) (lf 13825064988) (lf 62126769446953) (lf 62126769446953)) (node (lf 7583965261) (lf 927843783054819386) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735783) (lf 1098966279404814348) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46731190509587) (lf 136352529055779) (lf 8707691958588081111082) (lf 46731190509587)) (node (lf 66524816023593) (lf 9297969747952281223198) (lf 66524816023593) (lf 66524816023593)) (node (lf 729173) (lf 1144027563506122828) (lf 729173) (lf 729173)) (node (lf 139104664576181) (lf 107761535320076) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8191210140627843104918) (lf 1135014320561684532) (lf 107764488110136) (lf 8191210140627843104918)) (node (lf 35738356228145) (lf 138549740404776) (lf 35738356228145) (lf 35738356228145)) (node (lf 8302034753247350751392) (lf 1004403882979688484) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 17114816699) (lf 6567833605142233874452) (lf 17114816699) (lf 17114816699))) (node (node (lf 128104447402121) (lf 123158389325900) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906181) (lf 116560715481146) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751488355205487591464) (lf 6125057697579801018376) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3440925) (lf 801737501433020464) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335435) (lf 3162419) (lf 1044936279357980728) (lf 1335435)) (node (lf 1053944578863022218) (lf 1135030259721961539) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 42336231399437) (lf 136352864600136) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052578913616040) (lf 8707664918298619166728) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5167620109) (lf 3342691) (lf 1062952877159186468) (lf 5167620109)) (node (lf 31339638579221) (lf 954868679756480540) (lf 31339638579221) (lf 31339638579221)) (node (lf 1990867) (lf 9298276008120105762874) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510795824) (lf 846770197829599244) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 253975) (lf 138549404860444) (lf 97868346441776) (lf 253975)) (node (lf 11585104749883086422042) (lf 9371783745845017919518) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1007643) (lf 9372081009808703979598) (lf 1007643) (lf 1007643)) (node (lf 8523817079) (lf 10738581518) (lf 8523817079) (lf 8523817079))) (node (node (lf 3557105701) (lf 16107724912) (lf 1099008064067895404) (lf 3557105701)) (node (lf 869299194036617376) (lf 9298167911833444024360) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1990851) (lf 1062972119954849848) (lf 1990851) (lf 1990851)) (node (lf 1139548161054572732) (lf 1098981673104474132) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 13154648132) (lf 11074084997)) (node (lf 16040468651) (lf 954849988058529820) (lf 16040468651) (lf 16040468651)) (node (lf 100949364644900102929465358) (lf 123159530176596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 6493893502061884063756) (lf 1941613) (lf 1941613))) (node (node (lf 10671480967) (lf 3195253) (lf 8560081975002093977638) (lf 10671480967)) (node (lf 134702859460787) (lf 136347495530524) (lf 134702859460787) (lf 134702859460787)) (node (lf 729171) (lf 8855392024062220468288) (lf 729171) (lf 729171)) (node (lf 1085498367650955440) (lf 6789203536828359393292) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1946378259) (lf 927831144039825438) (lf 114361021104176) (lf 1946378259)) (node (lf 106115557187765) (lf 8855364983772758523934) (lf 106115557187765) (lf 106115557187765)) (node (lf 8389402717) (lf 116009215295500) (lf 8389402717) (lf 8389402717)) (node (lf 13872496543863466164280) (lf 738678309751390228) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1384489) (lf 1008913531397734458) (lf 134156257230956) (lf 1384489)) (node (lf 1026937276696404162) (lf 7822284277342989189172) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638241477) (lf 6493884492663606050824) (lf 15638241477) (lf 15638241477)) (node (lf 1148553160883421374) (lf 801730904363253796) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 11208351879) (lf 3457357) (lf 8560036937906308562980) (lf 11208351879)) (node (lf 1071953479747289230) (lf 864790088797028380) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 5436465229) (lf 864793388137316410) (lf 5436465229) (lf 5436465229)) (node (lf 138554573168868) (lf 81373255860236) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1225023082331226124) (lf 3391869) (lf 7231916403891613597738) (lf 1225023082331226124)) (node (lf 9002857885867424759956) (lf 1144050653250650140) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728711) (lf 9371873840927309676616) (lf 1728711) (lf 1728711)) (node (lf 66528306045013) (lf 1044938477039058956) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1302559) (lf 12080021539) (lf 9003074055346641010738) (lf 1302559)) (node (lf 12953575611) (lf 810740297004122152) (lf 12953575611) (lf 12953575611)) (node (lf 1843423) (lf 14161182740) (lf 1843423) (lf 1843423)) (node (lf 1121530463204868280) (lf 6567779561946705330196) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 57727112224777) (lf 109956263641123) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 8855392017465150701620) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 738678308946083848) (lf 15638257831) (lf 15638257831)) (node (lf 3490065) (lf 1062940782262845478) (lf 3490065) (lf 3490065)))) (node (node (node (lf 109962438189190) (lf 3391835) (lf 9002803831672416895012) (lf 109962438189190)) (node (lf 16174686377) (lf 16643981340) (lf 16174686377) (lf 16174686377)) (node (lf 7584096337) (lf 1144016568389828666) (lf 7584096337) (lf 7584096337)) (node (lf 17114734831) (lf 6567779557548658819084) (lf 17114734831) (lf 17114734831))) (node (node (lf 5704491029) (lf 107214463729692) (lf 936852087995236394) (lf 5704491029)) (node (lf 136902151184565) (lf 109961766567966) (lf 136902151184565) (lf 136902151184565)) (node (lf 8120901705) (lf 1135030259721961548) (lf 8120901705) (lf 8120901705)) (node (lf 139104933028021) (lf 127552744914956) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 123708011454623) (lf 12886237248) (lf 127555697705016) (lf 123708011454623)) (node (lf 175926223028272) (lf 8855274917277769089064) (lf 175926223028272) (lf 175926223028272)) (node (lf 843877) (lf 1098994318561935396) (lf 843877) (lf 843877)) (node (lf 2072701) (lf 8707655917696434176020) (lf 2072701) (lf 2072701))) (node (node (lf 101716168319113) (lf 138549404860492) (lf 101716168319113) (lf 101716168319113)) (node (lf 7969930299079227113608) (lf 138550948364346) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835915977) (lf 8707601867903835865096) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359007) (lf 882802294725836848) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 11812470832) (lf 77978150488493595035746308)) (node (lf 6789194545579406164104) (lf 1008922877850550356) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1663051) (lf 116561118134336) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 91268592222216) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476770955) (lf 3408225) (lf 9002812838871671652388) (lf 11476770955)) (node (lf 11289668610479358230546) (lf 102259682131996) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1080987069898670280) (lf 9298086856935755857978) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17114718439) (lf 8707601870102859120652) (lf 17114718439) (lf 17114718439))) (node (node (lf 83418980840616371454885892) (lf 107215269134364) (lf 8707746001783609655338) (lf 83418980840616371454885892)) (node (lf 136352328261812) (lf 131951999451166) (lf 136352328261812) (lf 136352328261812)) (node (lf 16711885013) (lf 1144050653250650188) (lf 16711885013) (lf 16711885013)) (node (lf 139104664461493) (lf 720657313769357326) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 123158188531870) (lf 14227767331) (lf 882809993186279486) (lf 123158188531870)) (node (lf 106115691421857) (lf 8855301938875533361192) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925349) (lf 1004400585250062384) (lf 1925349) (lf 1925349)) (node (lf 1711436586065690716) (lf 846774596413046804) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1089541) (lf 3391803) (lf 107764757299268) (lf 1089541)) (node (lf 7315218469) (lf 1144046259834699888) (lf 7315218469) (lf 7315218469)) (node (lf 59928551661581) (lf 15033172044) (lf 59928551661581) (lf 59928551661581)) (node (lf 7181262891) (lf 882808890184990728) (lf 7181262891) (lf 7181262891))) (node (node (lf 9463480452) (lf 3309933) (lf 8560226089090658467876) (lf 9463480452)) (node (lf 31339638464533) (lf 1144019866924613660) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762089264516544363790356) (lf 9150485886046581620800) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107185) (lf 9002776796880513089548) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1543675913) (lf 878294296917508126) (lf 9002839867066505691184) (lf 1543675913)) (node (lf 103916399648923) (lf 8855301933377975222302) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810587) (lf 9372081013107238862932) (lf 1810587) (lf 1810587)) (node (lf 16712130803) (lf 7674638246268285353998) (lf 16712130803) (lf 16712130803))) (node (node (lf 810740302977712260) (lf 16913031292) (lf 129755123646526) (lf 810740302977712260)) (node (lf 1614019) (lf 109963242962996) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 1728700) (lf 7315726437) (lf 7315726437)) (node (lf 14093884496544902529118) (lf 8707908119275567382548) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 15570567272) (lf 11074183301)) (node (lf 16040583345) (lf 11274616860) (lf 16040583345) (lf 16040583345)) (node (lf 131405666967695) (lf 131956428636256) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194637) (lf 720657313635139596) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288457229) (lf 3277175) (lf 8707691956389057855526) (lf 3288457229)) (node (lf 103916265447573) (lf 1135020364117164060) (lf 103916265447573) (lf 103916265447573)) (node (lf 679959) (lf 9372026958916594040896) (lf 679959) (lf 679959)) (node (lf 16443662515) (lf 846777894411108364) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671579275) (lf 1080971123556745246) (lf 846777896961245234) (lf 10671579275)) (node (lf 1135012671898730676) (lf 9371900839435329765406) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 8389369933) (lf 1004407179904008204) (lf 8389369933) (lf 8389369933)) (node (lf 136905775554793) (lf 828750302298963988) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31339370061863) (lf 1135009371618508858) (lf 31339370061863) (lf 31339370061863)) (node (lf 1630279) (lf 8855337974269622157364) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 7674476113383164837896) (lf 16443547845) (lf 16443547845)) (node (lf 3252619) (lf 1044925284241702948) (lf 3252619) (lf 3252619)))) (node (node (node (lf 73735) (lf 3457359) (lf 846770199440212004) (lf 73735)) (node (lf 4362477609) (lf 1116991671687872540) (lf 4362477609) (lf 4362477609)) (node (lf 6510223439) (lf 9371810782835944980538) (lf 6510223439) (lf 6510223439)) (node (lf 69826438324303) (lf 828750301762093068) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10134659219) (lf 3539325) (lf 846774597889441834) (lf 10134659219)) (node (lf 35737953542185) (lf 7084306415907579953182) (lf 35737953542185) (lf 35737953542185)) (node (lf 1630359) (lf 9372026963314640552008) (lf 1630359) (lf 1630359)) (node (lf 112434528969722038816768052) (lf 7231979437793722482700) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 88521357615247) (lf 900827139937992756) (lf 1044938479991849016) (lf 88521357615247)) (node (lf 140200686117023) (lf 105564391079976) (lf 140200686117023) (lf 140200686117023)) (node (lf 12986944728738600517712) (lf 1310803) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8523833403) (lf 6494019607249497178132) (lf 8523833403) (lf 8523833403))) (node (node (lf 97318121824421) (lf 1117002671837872200) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135164195684672269221896) (lf 9150593965840568942644) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642281) (lf 828750301493657608) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408153) (lf 828755800662409258) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 1044932980823097394) (lf 1335429)) (node (lf 8560118009301034123400) (lf 1144030864524427348) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5302214667) (lf 138551351017536) (lf 5302214667) (lf 5302214667)) (node (lf 132506789159081) (lf 8707628889501600137224) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11476885643) (lf 3514795) (lf 8560118002699601379364) (lf 11476885643)) (node (lf 837768498751226002) (lf 1080966172666970140) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1080987069898670280) (lf 9371900854828492554298) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946281) (lf 6789149493632830849036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 116558232961156) (lf 13086851100) (lf 129753781469226) (lf 116558232961156)) (node (lf 1531963) (lf 7084387480700872769566) (lf 1531963) (lf 1531963)) (node (lf 761931) (lf 9298113889528636407886) (lf 761931) (lf 761931)) (node (lf 9298276040563618513076) (lf 747685508603494414) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 352291) (lf 15033172003) (lf 12752224318) (lf 352291)) (node (lf 106115557171377) (lf 9371846801737359360040) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925351) (lf 950360688390766642) (lf 1925351) (lf 1925351)) (node (lf 139105067245757) (lf 846777894947979284) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 134153036365940) (lf 2483134469)) (node (lf 7315267597) (lf 756691601501437980) (lf 7315267597) (lf 7315267597)) (node (lf 100344827939109294114947084) (lf 17046683724) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 12617580552) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 3342703) (lf 134151425392676) (lf 1171471)) (node (lf 11363716797751741415444) (lf 1117002666804314140) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 134705007206549) (lf 1080969471202000960) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507057856689) (lf 846773496364531724) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1261038683465875464) (lf 878304192522305566) (lf 1044938479454978096) (lf 1261038683465875464)) (node (lf 138001260109995) (lf 9298059819944828796958) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056395) (lf 9372081028500401651824) (lf 2056395) (lf 2056395)) (node (lf 17114783975) (lf 936852086116188174) (lf 17114783975) (lf 17114783975))) (node (node (lf 1026919682161262724) (lf 17047249022) (lf 127556503011396) (lf 1026919682161262724)) (node (lf 46734412161093) (lf 123157382692916) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 13959323728) (lf 7852630117) (lf 7852630117)) (node (lf 115457101795695841518534718) (lf 9003074038853966594068) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1006706695) (lf 3457353) (lf 1099009161700474990) (lf 1006706695)) (node (lf 16040419495) (lf 92364077334556) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092566125297806) (lf 136355548954736) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091627) (lf 6567707499954620760076) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5436219407) (lf 3449251) (lf 1098981674312433702) (lf 5436219407)) (node (lf 134702591025301) (lf 1135023662652096540) (lf 134702591025301) (lf 134702591025301)) (node (lf 974871) (lf 1080973869248512072) (lf 974871) (lf 974871)) (node (lf 2007157) (lf 8707691942095406694412) (lf 2007157) (lf 2007157))) (node (node (lf 837756402512576650) (lf 878300894658461736) (lf 1062952878098710578) (lf 837756402512576650)) (node (lf 1564735) (lf 9150666011339979096094) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 9395920908) (lf 16980386013) (lf 16980386013)) (node (lf 136905641107641) (lf 1044923084413141012) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 57728185999399) (lf 954870336271843392) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893181639) (lf 1116991671688069172) (lf 13893181639) (lf 13893181639)) (node (lf 7449944167) (lf 6493893499862860808200) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 11007164452) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4899282953) (lf 3424597) (lf 6567833613938326896676) (lf 4899282953)) (node (lf 7583834161) (lf 12885426204) (lf 7583834161) (lf 7583834161)) (node (lf 5436448841) (lf 8855337977568157040698) (lf 5436448841) (lf 5436448841)) (node (lf 13503521126143666995278) (lf 936836692819181580) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 846777896424374314) (lf 7748434236364146507923)) (node (lf 66524279119913) (lf 7822230222052832739358) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510288981) (lf 1080977167783411788) (lf 6510288981) (lf 6510288981)) (node (lf 136905641320661) (lf 104463000387596) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 105014166282383) (lf 1008913530995081268) (lf 12617973816) (lf 105014166282383)) (node (lf 17114325151) (lf 123156577386536) (lf 17114325151) (lf 17114325151)) (node (lf 123709890896033) (lf 950357388916310052) (lf 123709890896033) (lf 123709890896033)) (node (lf 16980598971) (lf 8707628896098669903892) (lf 16980598971) (lf 16980598971))) (node (node (lf 101716705222823) (lf 116559171977292) (lf 101716705222823) (lf 101716705222823)) (node (lf 128107132035271) (lf 109963645616186) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487820840) (lf 1062937482117349384) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522841) (lf 1062942981286101034) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335431) (lf 3162411) (lf 103366442352696) (lf 1335431)) (node (lf 12550758539) (lf 1117015865977405536) (lf 12550758539) (lf 12550758539)) (node (lf 1053955576127045770) (lf 116561655005256) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8855486620552901755048) (lf 8707655911099364409352) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5167489035) (lf 3228003) (lf 855787294299766820) (lf 5167489035)) (node (lf 1089973376418857106) (lf 900825483422728220) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 679955) (lf 9371954898024021098554) (lf 679955) (lf 679955)) (node (lf 62129856913457) (lf 6494019602851450667020) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 116560313360516) (lf 123158389325852) (lf 8707664940288851722288) (lf 116560313360516)) (node (lf 67624193450027) (lf 8855274911780210950174) (lf 67624193450027) (lf 67624193450027)) (node (lf 679963) (lf 9298239990318203011150) (lf 679963) (lf 679963)) (node (lf 9298276040562678857908) (lf 936836692953399310) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1400995) (lf 16107044899) (lf 13960183888) (lf 1400995)) (node (lf 7121298999747529801888) (lf 8855364989270316662824) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1990891) (lf 1099000916571226162) (lf 1990891) (lf 1990891)) (node (lf 139104127525053) (lf 101165002326036) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630814725) (lf 3473729) (lf 12751994942) (lf 4630814725)) (node (lf 11879669927) (lf 900806791724777500) (lf 11879669927) (lf 11879669927)) (node (lf 61028331806735) (lf 136353267253326) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846250155) (lf 127552476479496) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671480971) (lf 3482023) (lf 8707628905994274553894) (lf 10671480971)) (node (lf 134702591025331) (lf 116553870311452) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002018649834406036) (lf 8855365002464456196160) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367919587504) (lf 8707655913298387664908) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1261056277933621256) (lf 900809546275553310) (lf 104465416306736) (lf 1261056277933621256)) (node (lf 9224227824150619963546) (lf 1134993975838081054) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810525) (lf 1004400582565707784) (lf 1810525) (lf 1810525)) (node (lf 66528440295481) (lf 8707800029585975410702) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 11342766215) (lf 927843788759089210) (lf 130855843250256) (lf 11342766215)) (node (lf 97926681115943859833552900) (lf 139650057355316) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 720652915320127496) (lf 6778560549) (lf 6778560549)) (node (lf 1148555360443678942) (lf 747687708834709540) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 10134560903) (lf 3375437) (lf 6789149506826970382372) (lf 10134560903)) (node (lf 16040386703) (lf 1116985074618007580) (lf 16040386703) (lf 16040386703)) (node (lf 44535523156041) (lf 139654620758136) (lf 44535523156041) (lf 44535523156041)) (node (lf 131957302051044) (lf 7674512144379207122956) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5436219401) (lf 3187075) (lf 6789194546121779052586) (lf 5436219401)) (node (lf 134702322458773) (lf 1135039055815114780) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777863) (lf 8855365006862502707272) (lf 1777863) (lf 1777863)) (node (lf 68727597867109) (lf 855787292689154060) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1279072873654468620) (lf 900827139132686376) (lf 8707908135768241799218) (lf 1279072873654468620)) (node (lf 69823216705567) (lf 9372080983420424912926) (lf 69823216705567) (lf 69823216705567)) (node (lf 778319) (lf 122606285127700) (lf 778319) (lf 778319)) (node (lf 1121531563521802424) (lf 10738630676) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 57727649128485) (lf 1135012670153392192) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486430125394151096454) (lf 9150512901047276126260) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 6272559592575707807752) (lf 16040927463) (lf 16040927463)) (node (lf 3408145) (lf 828753601639153702) (lf 3408145) (lf 3408145)))) (node (node (node (lf 92368171745412) (lf 3359063) (lf 7674638258362913259556) (lf 92368171745412)) (node (lf 7583703081) (lf 14227767324) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192777) (lf 1080966172667117626) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058063) (lf 10738565132) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 46732801122323) (lf 89620801110044) (lf 9002839863767970807850) (lf 46732801122323)) (node (lf 8120705081) (lf 9371756724247253647390) (lf 8120705081) (lf 8120705081)) (node (lf 6510288969) (lf 1135023662652096588) (lf 6510288969) (lf 6510288969)) (node (lf 134706483601589) (lf 8707800028486463782924) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 8191210140627843104910) (lf 12482723875) (lf 114361557975096) (lf 8191210140627843104910)) (node (lf 1441187619047669808) (lf 139649252048936) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1013431976714764448) (lf 950363985986175012) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 16846315707) (lf 6789194534027151147028) (lf 16846315707) (lf 16846315707))) (node (node (lf 101716705222821) (lf 131954482479180) (lf 101716705222821) (lf 101716705222821)) (node (lf 128107668971721) (lf 123157785346106) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807751488355205353373736) (lf 6493992579054663139336) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473693) (lf 828759099197292592) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597579) (lf 3326259) (lf 1062950677867495480) (lf 1597579)) (node (lf 3288686629) (lf 1135030264486920288) (lf 3288686629) (lf 3288686629)) (node (lf 59928551710733) (lf 138551887888456) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449976939) (lf 846777894142672904) (lf 7449976939) (lf 7449976939))) (node (node (lf 630797) (lf 3178857) (lf 1098981674178215972) (lf 630797)) (node (lf 64325255864371) (lf 1008911876090232860) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728659) (lf 9372062984415078187066) (lf 1728659) (lf 1728659)) (node (lf 13577312605488242360368) (lf 7010528436916257636364) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 188423) (lf 138551552344092) (lf 7674674293757002055728) (lf 188423)) (node (lf 94905178124557991190806554) (lf 7379562407478526738462) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608356753915930) (lf 8855446078252865290324) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121147495) (lf 846766899428884494) (lf 8121147495) (lf 8121147495))) (node (node (lf 88255274414891845003001860) (lf 16644333688) (lf 15839232108) (lf 88255274414891845003001860)) (node (lf 869298094524989600) (lf 9150666016837537234984) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1990819) (lf 1098994319904112696) (lf 1990819) (lf 1990819)) (node (lf 1139548160517701820) (lf 12617678868) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 13959954512) (lf 13221568645)) (node (lf 12819243175) (lf 1080950779503951900) (lf 12819243175) (lf 12819243175)) (node (lf 100949364644900102929432590) (lf 131955623329876) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722712141) (lf 6789041407241773760524) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13892706439) (lf 3277173) (lf 96768163708966) (lf 13892706439)) (node (lf 99517816152213) (lf 138546787221532) (lf 99517816152213) (lf 99517816152213)) (node (lf 729159) (lf 9150539929242110165056) (lf 729159) (lf 729159)) (node (lf 1085497268139327664) (lf 846774595876175884) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1946378251) (lf 954852741804097566) (lf 127555160834096) (lf 1946378251)) (node (lf 139101174472891) (lf 9298086841542593069086) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510321693) (lf 122606285062156) (lf 6510321693) (lf 6510321693)) (node (lf 13872496543863466033208) (lf 747685509006147604) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 26940786663461) (lf 1080966176089964602) (lf 26940786663461) (lf 26940786663461)) (node (lf 954873085387358340) (lf 9150449850652492824628) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638241445) (lf 6567671468958578475016) (lf 15638241445) (lf 15638241445)) (node (lf 9408965512754617893054) (lf 828752502127525924) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208417415) (lf 3490125) (lf 91270471270436) (lf 11208417415)) (node (lf 1071961176731369614) (lf 900818886352863260) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 53331750412361) (lf 7822284280641524072506) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 738678309214519308) (lf 1957999) (lf 1957999))) (node (node (lf 1225023082331226120) (lf 3416479) (lf 8707655929791062081578) (lf 1225023082331226120)) (node (lf 9002839869819446395028) (lf 1144052852273938460) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2023635) (lf 8265096218100487585864) (lf 2023635) (lf 2023635)) (node (lf 66528305913909) (lf 1062952875548573708) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10551960965571011592206) (lf 12080930868) (lf 129754318340146) (lf 10551960965571011592206)) (node (lf 106115691405471) (lf 7822230227550390878248) (lf 106115691405471) (lf 106115691405471)) (node (lf 1827023) (lf 116009483894820) (lf 1827023) (lf 1827023)) (node (lf 2056315) (lf 6789140490831622602772) (lf 2056315) (lf 2056315))) (node (node (lf 31339370061833) (lf 109964249628744) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729796874309) (lf 9150539922645040398388) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 747685508200841224) (lf 15503777959) (lf 15503777959)) (node (lf 3522833) (lf 1098969579281874982) (lf 3522833) (lf 3522833)))) (node (node (node (lf 109962438189188) (lf 3440987) (lf 96768029491236) (lf 109962438189188)) (node (lf 16174817457) (lf 16912449564) (lf 16174817457) (lf 16174817457)) (node (lf 123709085573321) (lf 7822347331036307374138) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194319) (lf 6789140486433576091660) (lf 16175194319) (lf 16175194319))) (node (node (lf 5704425477) (lf 1335324) (lf 1044938479052324906) (lf 5704425477)) (node (lf 136901614280873) (lf 10603823134) (lf 136901614280873) (lf 136901614280873)) (node (lf 729161) (lf 1117024657037197388) (lf 729161) (lf 729161)) (node (lf 136905641205973) (lf 9003074034455920082956) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12886220958) (lf 13087801408) (lf 8781713129760258621496) (lf 12886220958)) (node (lf 1441187619047669808) (lf 7379562412976084877352) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 942183) (lf 1099000915631702052) (lf 942183) (lf 942183)) (node (lf 68727732084845) (lf 8781442893991406600212) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 128105521160357) (lf 138551552344140) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560226109437932765320) (lf 139650460008506) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835915945) (lf 90169080578056) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408159) (lf 1044931881311469616) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 1106053) (lf 3178789) (lf 828760198708920370) (lf 1106053)) (node (lf 8560118009301034123428) (lf 1080980471888609364) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302231115) (lf 123158187999296) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899561) (lf 6567806576947399835656) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624254603) (lf 3440993) (lf 97867541135396) (lf 13624254603)) (node (lf 11289920812058490978322) (lf 927843783054671900) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 123159329751240) (lf 9371873833230728282170) (lf 123159329751240) (lf 123159329751240)) (node (lf 17114718415) (lf 9002749775282748817420) (lf 17114718415) (lf 17114718415))) (node (node (lf 117110136283283) (lf 109962102112284) (lf 107763548586026) (lf 117110136283283)) (node (lf 136351858458792) (lf 136350046027806) (lf 136351858458792) (lf 136351858458792)) (node (lf 15101272265) (lf 1144052852273938508) (lf 15101272265) (lf 15101272265)) (node (lf 139104664330421) (lf 846758103335731214) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15033958561) (lf 14228414548) (lf 936853188714823742) (lf 15033958561)) (node (lf 106115691389105) (lf 900812289551695912) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990885) (lf 1004403883784994864) (lf 1990885) (lf 1990885)) (node (lf 14020088513050675347548) (lf 8707664924895688933396) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 872488965) (lf 3162431) (lf 114361827065936) (lf 872488965)) (node (lf 7315218445) (lf 1135043458626453624) (lf 7315218445) (lf 7315218445)) (node (lf 100344827939109294114947140) (lf 16107044940) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 936852085713534984) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155210) (lf 3162479) (lf 114360215797796) (lf 1155210)) (node (lf 64325255864357) (lf 109956263641116) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 9298059838636526469184) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074449) (lf 93467883945996) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3825393685) (lf 10940039198) (lf 101166881374256) (lf 3825393685)) (node (lf 103916399583387) (lf 9150449838557864919070) (lf 103916399583387) (lf 103916399583387)) (node (lf 2056415) (lf 9298240000213807661152) (lf 2056415) (lf 2056415)) (node (lf 17114800375) (lf 96766553096206) (lf 17114800375) (lf 17114800375))) (node (node (lf 1026919682362613922) (lf 17046683683) (lf 134153170223166) (lf 1026919682362613922)) (node (lf 1630403) (lf 12080218164) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 1540191) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544902398014) (lf 8781695095570539806740) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221666949) (lf 3375433) (lf 1071986464424575084) (lf 13221666949)) (node (lf 16040468623) (lf 837761893560287260) (lf 16040468623) (lf 16040468623)) (node (lf 131405532717199) (lf 136354475212896) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389501029) (lf 6051198665889813790732) (lf 8389501029) (lf 8389501029))) (node (node (lf 5435940877) (lf 3375481) (lf 101166210285606) (lf 5435940877)) (node (lf 134702859493557) (lf 1144027563506122780) (lf 134702859493557) (lf 134702859493557)) (node (lf 778263) (lf 9298276011418640646208) (lf 778263) (lf 778263)) (node (lf 16577880243) (lf 7231952416195958210572) (lf 16577880243) (lf 16577880243))) (node (node (lf 12550660251) (lf 1134996726899245086) (lf 8707691962986127622194) (lf 12550660251)) (node (lf 138551351550138) (lf 8855446048566051340318) (lf 138551351550138) (lf 138551351550138)) (node (lf 6241755165) (lf 882782498349154316) (lf 6241755165) (lf 6241755165)) (node (lf 136905775456441) (lf 103364831641620) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 26940786663433) (lf 1135014320964337722) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302198343) (lf 9150485879449511854132) (lf 5302198343) (lf 5302198343)) (node (lf 16443547813) (lf 8707493781512778776584) (lf 16443547813) (lf 16443547813)) (node (lf 3293443) (lf 1062939682751217700) (lf 3293443) (lf 3293443)))) (node (node (node (lf 73733) (lf 3539279) (lf 7010528450110397169700) (lf 73733)) (node (lf 401449) (lf 1135006070465789980) (lf 401449) (lf 401449)) (node (lf 7583965263) (lf 7600959380553625829434) (lf 7583965263) (lf 7583965263)) (node (lf 69826438291535) (lf 103364831576076) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403094675) (lf 3359103) (lf 8707664936990316838954) (lf 10403094675)) (node (lf 4362543157) (lf 7822176178857304195102) (lf 4362543157) (lf 4362543157)) (node (lf 2023575) (lf 9298276015816687157320) (lf 2023575) (lf 2023575)) (node (lf 112434676543674628493180980) (lf 7674701295563557027852) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 105014166282395) (lf 107214463926324) (lf 1062952878501363768) (lf 105014166282395)) (node (lf 12819325087) (lf 109962437656616) (lf 12819325087) (lf 12819325087)) (node (lf 12986944728738600517712) (lf 1826976) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114833147) (lf 6567806583544469602324) (lf 17114833147) (lf 17114833147))) (node (node (lf 101716168335525) (lf 1135017070347386952) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485877768) (lf 9372026952319524274228) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129453998121) (lf 103364831543304) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424537) (lf 103365502828586) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1062947379332612146) (lf 1597573)) (node (lf 8560118009301034107016) (lf 1144030866671910996) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99740291179273090748661770) (lf 139650862661696) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835670185) (lf 6567833598545164107784) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13624500363) (lf 3539297) (lf 8707691955289546227748) (lf 13624500363)) (node (lf 1089973376486105250) (lf 1116994970222805020) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 131956429430984) (lf 8855446063959214129210) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856946257) (lf 846767998806310924) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 116560313360530) (lf 116559171977244) (lf 134151828045866) (lf 116560313360530)) (node (lf 34638576115755) (lf 837756397210255390) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007709) (lf 9371900865823608832078) (lf 1007709) (lf 1007709)) (node (lf 9298276040563618382004) (lf 792721504877281294) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 417827) (lf 15033720928) (lf 1062957276816310340) (lf 417827)) (node (lf 106115557171361) (lf 1080956277062467624) (lf 106115557171361) (lf 106115557171361)) (node (lf 1990887) (lf 1062965522482430002) (lf 1990887) (lf 1990887)) (node (lf 139105067180221) (lf 7674674278363839266836) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 1540256) (lf 4630618117)) (node (lf 7315169293) (lf 10603446300) (lf 7315169293) (lf 7315169293)) (node (lf 100344827939107644646129676) (lf 116562057658446) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16846282987) (lf 7674728314962298044424) (lf 16846282987) (lf 16846282987))) (node (node (lf 5301723147) (lf 3375473) (lf 6494019617145101828134) (lf 5301723147)) (node (lf 103916265447603) (lf 1135017065582231580) (lf 103916265447603) (lf 103916265447603)) (node (lf 134704470204565) (lf 1135012667535753280) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057660081) (lf 7010555458514021908492) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1261056275651919880) (lf 864777994168983582) (lf 1062952877964492848) (lf 1261056275651919880)) (node (lf 7010609527555859234970) (lf 9371846796239801221150) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1663131) (lf 9372081032898448162936) (lf 1663131) (lf 1663131)) (node (lf 1144050661371822310) (lf 1062952875682791438) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 10847144904496058220550) (lf 900822184887795747) (lf 129755526299716) (lf 10847144904496058220550)) (node (lf 55530505183301) (lf 131953475846196) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315693637) (lf 16376291444) (lf 7315693637) (lf 7315693637)) (node (lf 140204578889967) (lf 129752305074196) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 2617319431) (lf 3490121) (lf 15973220462) (lf 2617319431)) (node (lf 12819193999) (lf 927833887449874460) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092566125265038) (lf 138554572243056) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091621) (lf 6789068428839538032652) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3288440841) (lf 3473785) (lf 12617826342) (lf 3288440841)) (node (lf 103915996881045) (lf 1144030862041055260) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038938879508502) (lf 1117002666804346952) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 68727597867123) (lf 8781478918390379118604) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1279038238836817932) (lf 11275624488) (lf 1098981675117740082) (lf 1279038238836817932)) (node (lf 35738356244511) (lf 9298239963929923944478) (lf 35738356244511) (lf 35738356244511)) (node (lf 16980353237) (lf 14161117196) (lf 16980353237) (lf 16980353237)) (node (lf 136904835801273) (lf 1062937482922655764) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 57727112241161) (lf 1008913531800387648) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503794375) (lf 1135006070465986612) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 846754804398145544) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 765703206855852070) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4899282953) (lf 3473749) (lf 6789194542823244169252) (lf 4899282953)) (node (lf 925745) (lf 13422362652) (lf 925745) (lf 925745)) (node (lf 62128917192781) (lf 9150485882748046737466) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735787) (lf 1044923083876270092) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1220629) (lf 3506559) (lf 7231952432688632627242) (lf 1220629)) (node (lf 8120639541) (lf 8855247890182446678046) (lf 8120639541) (lf 8120639541)) (node (lf 5973385289) (lf 1117005965339246668) (lf 5973385289) (lf 5973385289)) (node (lf 136905641320629) (lf 7674728317161321299980) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 87421577519247) (lf 1080971125033140276) (lf 104465953177656) (lf 87421577519247)) (node (lf 1144019871287689374) (lf 131952670539816) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 123709622460577) (lf 1004400584444756004) (lf 123709622460577) (lf 123709622460577)) (node (lf 17114816755) (lf 9002776801278559600660) (lf 17114816755) (lf 17114816755))) (node (node (lf 97318121824393) (lf 116561319460940) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035269) (lf 12482871354) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807456308923179341512744) (lf 1098966279136378888) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375389) (lf 1098971778305130538) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597575) (lf 3391789) (lf 855785095008075832) (lf 1597575)) (node (lf 15772115115) (lf 1135030259721961507) (lf 15772115115) (lf 15772115115)) (node (lf 44535388921925) (lf 123158724870216) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150634525732254580904) (lf 96766150443016) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1946263557) (lf 3260771) (lf 936852087592583204) (lf 1946263557)) (node (lf 1482805) (lf 105558217064476) (lf 1482805) (lf 1482805)) (node (lf 1745107) (lf 9150666026733141884986) (lf 1745107) (lf 1745107)) (node (lf 62129722695729) (lf 6567806579146423091212) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1237015) (lf 131954482479132) (lf 8781451916583824146480) (lf 1237015)) (node (lf 11585104751532957909018) (lf 9150422816960100646942) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1007691) (lf 9372026966613175435342) (lf 1007691) (lf 1007691)) (node (lf 2023543) (lf 1071944681774759950) (lf 2023543) (lf 2023543))) (node (node (lf 1466531) (lf 16107462768) (lf 1099005865044639848) (lf 1466531)) (node (lf 869299194305118384) (lf 8855392010868080934952) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925315) (lf 14161428530) (lf 1925315) (lf 1925315)) (node (lf 1139548161054703836) (lf 936852086518841364) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 9463472261) (lf 3506497) (lf 1062957274937262148) (lf 9463472261)) (node (lf 12819243179) (lf 86866519113756) (lf 12819243179) (lf 12819243179)) (node (lf 100949364644900102929465414) (lf 138552290541646) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 129751499767816) (lf 15772246187) (lf 15772246187))) (node (node (lf 113810124955787) (lf 3506545) (lf 6789194543922755797030) (lf 113810124955787)) (node (lf 103915996995749) (lf 123151745384476) (lf 103915996995749) (lf 103915996995749)) (node (lf 9002984002601856041108) (lf 9298086860234290741312) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8892402629997261095088) (lf 9002803818478277361676) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1269787) (lf 900827138461597726) (lf 8707746005082144538672) (lf 1269787)) (node (lf 9224218816401005428890) (lf 1144001175227039774) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510321749) (lf 950340894631034892) (lf 6510321749) (lf 6510321749)) (node (lf 66528306077753) (lf 114358739402766) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15503532199) (lf 954865386523361338) (lf 134154378182736) (lf 15503532199)) (node (lf 125908377215173) (lf 7379535397975390371892) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 6051162634893771505672) (lf 15906709733) (lf 15906709733)) (node (lf 1148555360443547838) (lf 765702107344224292) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 11208302727) (lf 3391821) (lf 846768000416923684) (lf 11208302727)) (node (lf 855780697633505422) (lf 1144006672784883740) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 53331750412365) (lf 139654889193596) (lf 53331750412365) (lf 53331750412365)) (node (lf 138554573168874) (lf 8707529812508821061644) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1225005487863463944) (lf 3219847) (lf 846773498377797674) (lf 1225005487863463944)) (node (lf 6936804533563976614036) (lf 1144046255204073500) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2023641) (lf 9150512912042392404040) (lf 2023641) (lf 2023641)) (node (lf 68727597867093) (lf 882808890453426188) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10478164980977407000588) (lf 1080971124227833896) (lf 8781695112063214223410) (lf 10478164980977407000588)) (node (lf 1432179870104240158) (lf 98967321215016) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1040479) (lf 1062965520469164052) (lf 1040479) (lf 1040479)) (node (lf 9187586568371679461560) (lf 6272631656766815633428) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 31338833158153) (lf 1135014321366990912) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 9371873829932193398836) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 846758102933078024) (lf 16577798375) (lf 16577798375)) (node (lf 3440913) (lf 103365234393126) (lf 3440913) (lf 3440913)))) (node (node (node (lf 109960357789828) (lf 3424599) (lf 8560081973902582349860) (lf 109960357789828)) (node (lf 7583834161) (lf 15033171996) (lf 7583834161) (lf 7583834161)) (node (lf 6510223433) (lf 1116994970222952506) (lf 6510223433) (lf 6510223433)) (node (lf 16175194343) (lf 6272631652368769122316) (lf 16175194343) (lf 16175194343))) (node (node (lf 1946329093) (lf 107212987154460) (lf 101166478721066) (lf 1946329093)) (node (lf 8120639529) (lf 102265185058846) (lf 8120639529) (lf 8120639529)) (node (lf 8120967257) (lf 1080987063388209228) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028069) (lf 114358605185036) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8191210140627843072142) (lf 12483584058) (lf 8707908139066776682552) (lf 8191210140627843072142)) (node (lf 1441187619047669808) (lf 7600896320263237877800) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1013431976714698912) (lf 1004407181514620964) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 16846250171) (lf 846773496901402644) (lf 16846250171) (lf 16846250171))) (node (node (lf 97318121808009) (lf 136350381572172) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035209) (lf 131953878499386) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803303) (lf 846766899026231304) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490077) (lf 103365905481776) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335443) (lf 3424565) (lf 1098979474886524984) (lf 1335443)) (node (lf 3288686605) (lf 1144037463741677664) (lf 3288686605) (lf 3288686605)) (node (lf 59928820162629) (lf 139651399532616) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742795) (lf 8707691939896383438856) (lf 7315742795) (lf 7315742795))) (node (node (lf 5167620109) (lf 3211625) (lf 12617809956) (lf 5167620109)) (node (lf 29140480991253) (lf 1080969471201902620) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 900825483691229248) (lf 1744981) (lf 1744981)) (node (lf 13577312604388730732592) (lf 7231889365801174908940) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10671546515) (lf 139646432731164) (lf 8560118009296671146032) (lf 10671546515)) (node (lf 105016045559987) (lf 864777994974527518) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810643) (lf 9371954912317672259668) (lf 1810643) (lf 1810643)) (node (lf 8523800691) (lf 6789167509130851991566) (lf 8523800691) (lf 8523800691))) (node (node (lf 99517145063557) (lf 16644595832) (lf 15973449838) (lf 99517145063557)) (node (lf 1597507) (lf 9298239969427482083368) (lf 1597507) (lf 1597507)) (node (lf 1597603) (lf 14161477688) (lf 1597603) (lf 1597603)) (node (lf 9335178535360133824700) (lf 9002866873271107174420) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 1062977066146562152) (lf 10000375941)) (node (lf 11879637135) (lf 1116979577059786780) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644899552838074382) (lf 136353669906516) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389501035) (lf 846754804666581004) (lf 8389501035) (lf 8389501035))) (node (node (lf 13892837519) (lf 3309941) (lf 846777896155938854) (lf 13892837519)) (node (lf 134702322573477) (lf 139646433067036) (lf 134702322573477) (lf 134702322573477)) (node (lf 974937) (lf 9298113881832055013440) (lf 974937) (lf 974937)) (node (lf 8255348851) (lf 8707664920497642422284) (lf 8255348851) (lf 8255348851))) (node (node (lf 3959660571) (lf 954870333990141982) (lf 9003074054247129382960) (lf 3959660571)) (node (lf 139100906021045) (lf 8855392005370522796062) (lf 139100906021045) (lf 139100906021045)) (node (lf 6241820749) (lf 1004392886252634124) (lf 6241820749) (lf 6241820749)) (node (lf 113643491687329514818043960) (lf 765699907515662356) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 31338833174565) (lf 1080971125435793466) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026930679425286276) (lf 9298023803242437673012) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443613413) (lf 6789032397843495747592) (lf 16443613413) (lf 16443613413)) (node (lf 3162371) (lf 103365100175396) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13356032135) (lf 3539277) (lf 6494019616045590200356) (lf 13356032135)) (node (lf 1071961176731336846) (lf 98961147199516) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62127843434569) (lf 8855301948771138011194) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574827) (lf 747685508469276684) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1225023082331209736) (lf 3441021) (lf 9002803834970951778346) (lf 1225023082331209736)) (node (lf 9002857884217955877012) (lf 6641584558137745408030) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728663) (lf 9298113886230101524552) (lf 1728663) (lf 1728663)) (node (lf 68727329300565) (lf 1071960074803331084) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10551960982613777399830) (lf 12080144436) (lf 134152364916786) (lf 10551960982613777399830)) (node (lf 140200686117051) (lf 8264952085320225423400) (lf 140200686117051) (lf 140200686117051)) (node (lf 2089183) (lf 122606553661476) (lf 2089183) (lf 2089183)) (node (lf 8523849851) (lf 846766899831537684) (lf 8523849851) (lf 8523849851))) (node (node (lf 57728186064937) (lf 954873085252239432) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535120437257) (lf 9298113875234985246772) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 765699906710355976) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391763) (lf 11141382182) (lf 3391763) (lf 3391763)))) (node (node (node (lf 2885804043) (lf 3539291) (lf 6789203550022498926628) (lf 2885804043)) (node (lf 132504104607913) (lf 17046683676) (lf 132504104607913) (lf 132504104607913)) (node (lf 132505178595529) (lf 8265069188806141919290) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773485263) (lf 846766899294666764) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5704687637) (lf 1597468) (lf 1062952877561839658) (lf 5704687637)) (node (lf 136902151184553) (lf 113260301500446) (lf 136902151184553) (lf 136902151184553)) (node (lf 991321) (lf 1135039055815114828) (lf 991321) (lf 991321)) (node (lf 136905641205941) (lf 129751768203276) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 15033704606) (lf 13423370312) (lf 9003074058645175894072) (lf 15033704606)) (node (lf 175926222979120) (lf 864783492532666408) (lf 175926222979120) (lf 175926222979120)) (node (lf 942115) (lf 14161313828) (lf 942115) (lf 942115)) (node (lf 14020088513050675347548) (lf 9002803822876323872788) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 128104447385737) (lf 139648916504652) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262138234951729288) (lf 109964048269376) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803301) (lf 6494001586253917896712) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440927) (lf 1062946279820984368) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 1138821) (lf 3195173) (lf 855781796473192498) (lf 1138821)) (node (lf 8560081976655523119240) (lf 1117009268907638868) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5167996939) (lf 131954281152576) (lf 5167996939) (lf 5167996939)) (node (lf 136905372803273) (lf 6789167505832317108232) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11476787339) (lf 3473761) (lf 846777896021721124) (lf 11476787339)) (node (lf 92487031319405306755432466) (lf 954865381221548060) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131955422773448) (lf 8265096210403906191418) (lf 131955422773448) (lf 131955422773448)) (node (lf 9372026984762366017742) (lf 90169349013516) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117110136283269) (lf 109964249595932) (lf 8707908131370195288106) (lf 117110136283269)) (node (lf 136352328261800) (lf 138549069316126) (lf 136352328261800) (lf 136352328261800)) (node (lf 16711950553) (lf 8855392031758801862734) (lf 16711950553) (lf 16711950553)) (node (lf 134705544077493) (lf 81373390077966) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 303139) (lf 14227767363) (lf 1044939579771912254) (lf 303139)) (node (lf 106115691389089) (lf 7822320299542938452008) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876163) (lf 14161412144) (lf 1876163) (lf 1876163)) (node (lf 1711436585663037532) (lf 9002812830075578630164) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 1409359877) (lf 3244351) (lf 127555966599272) (lf 1409359877)) (node (lf 3288637453) (lf 1144050657881211000) (lf 3288637453) (lf 3288637453)) (node (lf 100344237589254090412032012) (lf 16643981388) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 1044938476770623496) (lf 16846266603) (lf 16846266603))) (node (node (lf 9463480452) (lf 3244399) (lf 9003074047650059616292) (lf 9463480452)) (node (lf 64325255864341) (lf 927851479636181020) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771141) (lf 9371846814931498893376) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507191877809) (lf 6567833600744187363340) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3825393673) (lf 13087522846) (lf 882808892869345328) (lf 3825393673)) (node (lf 138001394393259) (lf 9298023791147809767454) (lf 138001394393259) (lf 138001394393259)) (node (lf 2056403) (lf 9298276029010826690656) (lf 2056403) (lf 2056403)) (node (lf 16712130791) (lf 846777894545326094) (lf 16712130791) (lf 16712130791))) (node (node (lf 1026913085091496068) (lf 17046986878) (lf 8560226106682844512324) (lf 1026913085091496068)) (node (lf 1663171) (lf 113261777895476) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 1827004) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544365527102) (lf 127553281785876) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221798021) (lf 3408201) (lf 1099008062188847212) (lf 13221798021)) (node (lf 12819194023) (lf 864783491727163420) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092566125297862) (lf 138553498501216) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389501005) (lf 6272559594774731063308) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288457225) (lf 3408249) (lf 855787294433984550) (lf 3288457225)) (node (lf 101716973625493) (lf 1080980466318344220) (lf 101716973625493) (lf 101716973625493)) (node (lf 974919) (lf 9372081002112122585152) (lf 974919) (lf 974919)) (node (lf 16846315699) (lf 7674674273965792755724) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550627475) (lf 1135014319085289502) (lf 9002839868166017318962) (lf 12550627475)) (node (lf 138551150198964) (lf 9298167906335885885470) (lf 138551150198964) (lf 138551150198964)) (node (lf 8389369885) (lf 1062926485121818636) (lf 8389369885) (lf 8389369885)) (node (lf 136905641238745) (lf 855771900063236116) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 57727649128487) (lf 900827140743299136) (lf 57727649128487) (lf 57727649128487)) (node (lf 6912811079) (lf 9371846808334429126708) (lf 6912811079) (lf 6912811079)) (node (lf 15369543845) (lf 76974940848136) (lf 15369543845) (lf 15369543845)) (node (lf 3318163) (lf 1071946882005975076) (lf 3318163) (lf 3318163)))) (node (node (node (lf 335881) (lf 3375445) (lf 8707628904894762926116) (lf 335881)) (node (lf 7583703081) (lf 1144013269854748700) (lf 7583703081) (lf 7583703081)) (node (lf 53331750395977) (lf 7822320309438543102010) (lf 53331750395977) (lf 53331750395977)) (node (lf 110621361578709332567834702) (lf 855771899526365196) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 12013707411) (lf 3383707) (lf 9002812842170206535722) (lf 12013707411)) (node (lf 66524816023605) (lf 98966650126366) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076798002143725928598) (lf 9372081006510169096264) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 112434676557187076642734132) (lf 8707718963693170966540) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 88521357582479) (lf 954862087988478004) (lf 1071960077756121144) (lf 88521357582479)) (node (lf 17114325179) (lf 11274911784) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401457348696) (lf 1004396186398179364) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16980599027) (lf 6789167512429386874900) (lf 16980599027) (lf 16980599027))) (node (node (lf 92919941079177) (lf 1144024267454660680) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485861384) (lf 9372080995515052818484) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500509225) (lf 882793497022201864) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473689) (lf 882798996190953514) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 1098976176351641650) (lf 1138823)) (node (lf 1400875) (lf 1080987068958376032) (lf 1400875) (lf 1400875)) (node (lf 15772278987) (lf 13422395464) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579048063176) (lf 846773496096096264) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1155085) (lf 3162467) (lf 9002839860469435924516) (lf 1155085)) (node (lf 1089970077883973778) (lf 1135009369000722460) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 696403) (lf 9150593969139103825978) (lf 696403) (lf 696403)) (node (lf 62129856946225) (lf 8707610877302113878028) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 954862087049461892) (lf 116561319460892) (lf 6789203556619568693296) (lf 954862087049461892)) (node (lf 34638576115739) (lf 7822257243650597011486) (lf 34638576115739) (lf 34638576115739)) (node (lf 761883) (lf 8855446074954330406990) (lf 761883) (lf 761883)) (node (lf 9150688575524852891828) (lf 828750301896310798) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1351843) (lf 15033172035) (lf 13154877508) (lf 1351843)) (node (lf 106115557105825) (lf 1116985074618302504) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892547) (lf 1062972119552196658) (lf 1892547) (lf 1892547)) (node (lf 139104664527037) (lf 8707691946493453205524) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 1062953976402378814) (lf 2483200005)) (node (lf 1351139265060618252) (lf 837756396002066460) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 100344827939109294114897932) (lf 123159127523406) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 8560226073697495678984) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301854223) (lf 3408241) (lf 6789167522324991524902) (lf 5301854223)) (node (lf 101716973740197) (lf 1144024264971190300) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406084) (lf 1144019866924712000) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132506789224625) (lf 7674638245168773726220) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1261056277933637652) (lf 864777994370547742) (lf 1098981674983522352) (lf 1261056277933637652)) (node (lf 9224227824150620029098) (lf 1080950779504328734) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056347) (lf 630578720192692232) (lf 2056347) (lf 2056347)) (node (lf 2039929) (lf 12617629710) (lf 2039929) (lf 2039929))) (node (node (lf 10847144904496058220550) (lf 102265520750650) (lf 127557308317776) (lf 10847144904496058220550)) (node (lf 97926681079912863791333380) (lf 136351522422836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 5239505895649074839560) (lf 7852564549) (lf 7852564549)) (node (lf 140204578889919) (lf 130851816718356) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 2617368583) (lf 3539273) (lf 16375873652) (lf 2617368583)) (node (lf 16040583339) (lf 1008898681950502940) (lf 16040583339) (lf 16040583339)) (node (lf 8781650092016033906830) (lf 139654083887216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135039063399416036) (lf 846758103201513484) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5435924489) (lf 3506553) (lf 8560226090190170095654) (lf 5435924489)) (node (lf 134702859460773) (lf 1117015860944044060) (lf 134702859460773) (lf 134702859460773)) (node (lf 1777875) (lf 1135017065582264392) (lf 1777875) (lf 1777875)) (node (lf 66528306159701) (lf 9002839847275296391180) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10478164980977407000588) (lf 13087604776) (lf 12617924658) (lf 10478164980977407000588)) (node (lf 69823350956091) (lf 9372026940224896368670) (lf 69823350956091) (lf 69823350956091)) (node (lf 138553499295956) (lf 116009215361044) (lf 138553499295956) (lf 138553499295956)) (node (lf 1121531563521933528) (lf 1071944682177413140) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 31339370061861) (lf 1080971125838446656) (lf 31339370061861) (lf 31339370061861)) (node (lf 13490512007) (lf 1144013269854945332) (lf 13490512007) (lf 13490512007)) (node (lf 7986864231) (lf 78074452492296) (lf 7986864231) (lf 7986864231)) (node (lf 3244303) (lf 792724804620124198) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110512261111943) (lf 3490133) (lf 846773497975144484) (lf 110512261111943)) (node (lf 4362477609) (lf 622620) (lf 4362477609) (lf 4362477609)) (node (lf 6510223437) (lf 9371846811632964010042) (lf 6510223437) (lf 6510223437)) (node (lf 16175194347) (lf 1062937482385784844) (lf 16175194347) (lf 16175194347))) (node (node (lf 1946329107) (lf 3539327) (lf 8560118005998136262698) (lf 1946329107)) (node (lf 4362543145) (lf 9150395795362336374814) (lf 4362543145) (lf 4362543145)) (node (lf 8120901717) (lf 1135020364117164108) (lf 8120901717) (lf 8120901717)) (node (lf 139104664576213) (lf 8707745985290935238668) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8191075032088930599054) (lf 1116999922052169780) (lf 8707746009480191049784) (lf 8191075032088930599054)) (node (lf 1581121) (lf 136350717116456) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764496) (lf 950360687451242532) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 17114816747) (lf 93468420816916) (lf 17114816747) (lf 17114816747))) (node (node (lf 128105521160359) (lf 123156241842252) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455598217) (lf 113262180548666) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751456828358694338600) (lf 10738532360) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391773) (lf 11409817642) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204363) (lf 3457325) (lf 882806692772347960) (lf 1204363)) (node (lf 15771984011) (lf 1135030262339436640) (lf 15771984011) (lf 15771984011)) (node (lf 59928551710789) (lf 131954818023496) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579047833768) (lf 846774595607740424) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 237581) (lf 3309923) (lf 1044938478649671716) (lf 237581)) (node (lf 31339638579237) (lf 927847081589604380) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728707) (lf 9298239979323086733370) (lf 1728707) (lf 1728707)) (node (lf 62129454063665) (lf 6789167508031340363788) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 188435) (lf 136352529055772) (lf 9002812845468741419056) (lf 188435)) (node (lf 11585104751532957843482) (lf 9297996769550045495326) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 614427) (lf 9298276019115222040654) (lf 614427) (lf 614427)) (node (lf 8121147507) (lf 1098966279539032078) (lf 8121147507) (lf 8121147507))) (node (node (lf 1351717) (lf 16107044931) (lf 15570796648) (lf 1351717)) (node (lf 869299194305052832) (lf 8855446054063609479208) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1925283) (lf 14966734898) (lf 1925283) (lf 1925283)) (node (lf 1139548161054703804) (lf 1062952876085444628) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 1098986071956291652) (lf 10000343173)) (node (lf 11879669903) (lf 927828389891653660) (lf 11879669903) (lf 11879669903)) (node (lf 100948774286038799349235726) (lf 139651802185806) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224444023324234301610) (lf 720654015100207116) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892706443) (lf 3178869) (lf 7674638259462424887334) (lf 13892706443)) (node (lf 103915996995733) (lf 131948912148508) (lf 103915996995733) (lf 103915996995733)) (node (lf 9003002017000365523092) (lf 9371873836529263165504) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919390896) (lf 96766418878476) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2080612379) (lf 107212987531294) (lf 107763951239216) (lf 2080612379)) (node (lf 9224227823600260169882) (lf 7822347315643144585246) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321741) (lf 87970326142988) (lf 6510321741) (lf 6510321741)) (node (lf 13872496543863466164312) (lf 130851414065166) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1035920284480454790) (lf 1008908582051905594) (lf 130857453863016) (lf 1035920284480454790)) (node (lf 117111478853765) (lf 9371783757939645825076) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 6272523563778688778248) (lf 16443580645) (lf 16443580645)) (node (lf 1148555359906676926) (lf 792723705108496420) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13355786375) (lf 3440973) (lf 7674593222366639472676) (lf 13355786375)) (node (lf 1071961176731369638) (lf 12080021532) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 62127843434573) (lf 7379562422871689527354) (lf 62127843434573) (lf 62127843434573)) (node (lf 138554371817700) (lf 9002677717688710758412) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1225023080049508360) (lf 3375485) (lf 7010555475006696325162) (lf 1225023080049508360)) (node (lf 9002857885867424759972) (lf 1135043453861691420) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777815) (lf 9298086864632337252424) (lf 1777815) (lf 1777815)) (node (lf 68727597867061) (lf 936852085981970444) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1279072873654419468) (lf 1134999476013858856) (lf 8781713126461723738162) (lf 1279072873654419468)) (node (lf 1432213954964701214) (lf 7379508369780556333096) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 778271) (lf 1062972117538930708) (lf 778271) (lf 778271)) (node (lf 1121531562716496056) (lf 6493992585651732906004) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 57728185999397) (lf 1144021520621748288) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259987013) (lf 8265096207105371308084) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 8707529810309797806088) (lf 15638257863) (lf 15638257863)) (node (lf 3457297) (lf 1044926383753330726) (lf 3457297) (lf 3457297)))) (node (node (node (lf 900812293645844612) (lf 3359067) (lf 8707655926492527198244) (lf 900812293645844612)) (node (lf 12953460905) (lf 16107044892) (lf 12953460905) (lf 12953460905)) (node (lf 7583965257) (lf 1135009369000869946) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735759) (lf 6493992581253686394892) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3557007381) (lf 98966985670684) (lf 855787294702420010) (lf 3557007381)) (node (lf 106115288703145) (lf 105563719991326) (lf 106115288703145) (lf 106115288703145)) (node (lf 794713) (lf 1117015860944044108) (lf 794713) (lf 794713)) (node (lf 139104933028053) (lf 8707908114877520871436) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8191210140077751713934) (lf 13087752250) (lf 8781695115361749106744) (lf 8191210140077751713934)) (node (lf 175926223028280) (lf 7822257249148155150376) (lf 175926223028280) (lf 175926223028280)) (node (lf 1013431976446263456) (lf 1062972118612672548) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 9372081034555501134010) (lf 8560081965106489327636) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 128104984289445) (lf 136352529055820) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443769540) (lf 136351925076026) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404841) (lf 8560027915313891016712) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522845) (lf 855780696961564720) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597587) (lf 3522869) (lf 12349341752) (lf 1597587)) (node (lf 7315267627) (lf 1117024662070427760) (lf 7315267627) (lf 7315267627)) (node (lf 44535388872717) (lf 13825065036) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742763) (lf 101164197019656) (lf 7315742763) (lf 7315742763))) (node (node (lf 9463480452) (lf 3309929) (lf 8707718976887310499876) (lf 9463480452)) (node (lf 64324987412517) (lf 1116998268757737500) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 7600959383852160712768) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 8560054939110678544396) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671546503) (lf 139651063988252) (lf 8707691961886615994416) (lf 10671546503)) (node (lf 105016045559979) (lf 7600923336363444011038) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810635) (lf 9298239993616737894484) (lf 1810635) (lf 1810635)) (node (lf 8523800679) (lf 846770197963816974) (lf 8523800679) (lf 8523800679))) (node (node (lf 125906229469349) (lf 16912449571) (lf 16376103028) (lf 125906229469349)) (node (lf 565315) (lf 102266661453876) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 14966784056) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1139544861982818492) (lf 104463537258516) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 11074117765) (lf 3260741) (lf 1071984265401319528) (lf 11074117765)) (node (lf 16040468647) (lf 1134993975837704220) (lf 16040468647) (lf 16040468647)) (node (lf 114912858300559) (lf 138552693194836) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930637) (lf 7674485122781442850828) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 927828394254614662) (lf 3342709) (lf 7674674288259443916838) (lf 927828394254614662)) (node (lf 134702322573461) (lf 1080977167783411740) (lf 134702322573461) (lf 134702322573461)) (node (lf 729111) (lf 9150666030031676768320) (lf 729111) (lf 729111)) (node (lf 7852679219) (lf 9002812825677532119052) (lf 7852679219) (lf 7852679219))) (node (node (lf 3959676955) (lf 1008893184392585246) (lf 129754184122416) (lf 3959676955)) (node (lf 139101174472885) (lf 9150539910550412492830) (lf 139101174472885) (lf 139101174472885)) (node (lf 8389369941) (lf 1004396184787566604) (lf 8389369941) (lf 8389369941)) (node (lf 13872496543862660726840) (lf 792721505279934484) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 22542605918217) (lf 1116994973108994106) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 900818886621462580) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 846753704886501384) (lf 15906676933) (lf 15906676933)) (node (lf 3187075) (lf 855774099891798052) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7305658333200028598407) (lf 3359055) (lf 6567806592340562624548) (lf 7305658333200028598407)) (node (lf 1071961176328683662) (lf 927840484519739420) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 5436465225) (lf 9150449853951027707962) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574823) (lf 765699906978791436) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3422724115) (lf 3473789) (lf 96768432144426) (lf 3422724115)) (node (lf 9002857885867424645268) (lf 92369580261406) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2023647) (lf 9371900862525073948744) (lf 2023647) (lf 2023647)) (node (lf 68727329169461) (lf 1098981672567603212) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10551960982613777399822) (lf 13087703092) (lf 882808893406216248) (lf 10551960982613777399822)) (node (lf 12953575583) (lf 8855247895680004816936) (lf 12953575583) (lf 12953575583)) (node (lf 1826975) (lf 122607358967856) (lf 1826975) (lf 1826975)) (node (lf 8389615723) (lf 9002749779680795328532) (lf 8389615723) (lf 8389615723))) (node (node (lf 57727649128457) (lf 1008916280780783688) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259970569) (lf 9371900851529957670964) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 792721504474628104) (lf 1908841) (lf 1908841)) (node (lf 3293461) (lf 792727003643379754) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9597722763) (lf 3318163) (lf 846774597486788644) (lf 9597722763)) (node (lf 131954281685160) (lf 864793387331960860) (lf 131954281685160) (lf 131954281685160)) (node (lf 132506252353743) (lf 8855364999165921312826) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718443) (lf 7010501415318493364236) (lf 17114718443) (lf 17114718443))) (node (node (lf 46731190509573) (lf 102265520603164) (lf 12617859114) (lf 46731190509573)) (node (lf 105565532881064) (lf 116558836432926) (lf 105565532881064) (lf 105565532881064)) (node (lf 15101272277) (lf 1144046255204073548) (lf 15101272277) (lf 15101272277)) (node (lf 136905641074869) (lf 130851279847436) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 123158188531870) (lf 1597516) (lf 129754720993336) (lf 123158188531870)) (node (lf 106115691421881) (lf 7822284270745919422504) (lf 106115691421881) (lf 106115691421881)) (node (lf 106994141370981130044981282) (lf 14966620196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1711436586065756268) (lf 96766955749396) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 101716705222793) (lf 139651063988300) (lf 101716705222793) (lf 101716705222793)) (node (lf 8560262142083443769480) (lf 12885524544) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789388489) (lf 846767998537875464) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473695) (lf 1071953479075741744) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p37623 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d943da532180d204c298fc7050a9a1e6298ec4e107f94c6e13a837ca63303e40975317813239ba98ac4f50a76159a950c7a52542159a989c4f90bc21cfa2b1c4f308e6158a988c4990a614c3e26383e4a61b17f4982859ea5df0cec977530b81ee0542984c4c902594c1e034812ca60b192c3b48794a60716ec0d253018abe0d6c8e344b38a9a12ca94dc53b25354afe416883511ce222c3fc8889257e0572918c49524614bfe94d8119111a0574401c83910054bf62978798a5f714ec27b929b025e4be644292f791961f9297ac63f23714bce39387230b3d4bc62a592ef8ed61e62976c82d106a239c44587f9111205742878566a49f493c0ae524ba4962392975c55f06ca471a96ac5550a764b52974c677088d4b9e2ae836302e214bc3da52e58ede1db42cf52e3807a042400b80a6a5c312643b686c88fbf12543ef52df892a12ca96ec5b50ca14b6e24a84aea5b3222c444523b8c4a1a7c91d52d781ce0a2a96ac4f7254e159a969c13d02a14b460a892cfa4ae1f8a966c1370232491c0ae51d5a3aa04ba965c119251d4b262ae836b258f19e43dc407b823e0f3c273407980f2001403d52c58aba0dac3da52c38a961e62931c5fd24c54b063fc88e7105a0de245fc5d30b6a22fa95fc4bf0acd4af62ef82e10ead4aee37586fb257319fc95bc6830b3d4ad603483e2a5671bb437e859ea56319e43d952af81f249a62479268a55b1d843c052ab8cda19c42cf52718aaa159c44088e70ff2239493852958aaa4a52939c54724e54a662ac9298a4ef13c42479276a5534714953c377254b22244458834a54714243038756a543220494fc8e711c94a76060814ea4e70d44939529b89ee159a94cc5030a9215ca94bc7a511ca239c4168376a52b14e4924927911b212f446d88830acd49ae2ac926aa5270f2c1ff529191b62362947c557069a04fc0ae528d91ba21ac252528b91064712944c86f111623843c05287813201a46d9528587ce4a0e434928191b6211a93fc78123ca4712435c8cb10d549f62a0927b891e13ac25285f3238949e62aa875d24921e9446c88db11d149de252812f24eb21a446d87e2a4e715543ae924911b2236c3fd88e924e3057426587a4a4df0d9c3da526d8ee21c942ae835d0f6949ae2839254a4d3129443588cb0fe20542933c5d30f6549963c0856723cb479446c52638e4a15742fa859f0ede19b43d95261892a1bec316859ea4bf14643c0525d8d961e0292dc6e90dea167a92cd1e702a1495e46d87eea4ab152c2b952538e764946444888b119d493e1bb924d8ff2492e473882ca4931d743c0524782a21fe447387ec8ae315642b852458e4a490e37f92418a061d4a2edc2f309fa04c2208c41123b501760c885db00b948fe46787e991161fa291ec5b50c2148ee2da8652a46f064c91b52398c5648de0418218a46b1e3c2de86568153022c29840a5814a001c05452338b861c2a425c4d309aa212a918c549096548be284860d0ea948b61cf8423076548ae0ca82b30d860a3a420c87f108148a64058804a44f1e3c1a441eb83d606da912c39f093e0ec28dec1952379488e2db8612a44301142568110917f1a7c309405d80ba06da3e5c6e10eb31f2c45f47518ea213543ac41498c4a19420a3c149028e00823dec7bd00051f063e08002a43f1e4c3c68080917322e446a889ca43b484c32b521b873e16bc24f83b29033063c02182cd03551fae28084b28f9b234c40c479f8f9a1faa3cbc7970a421e7a1e0c3a3078148662e98612a42f20fc45dc8a911751efe06f86bf031a20ec3df8819050948560c7803f0345481e0c792068cb3063c32c480b91a6202a407c18f008e171c0d447c38f86203a44cc57f0f962262909c6270c5214c2908c18f0d8617140d58009051d483e06f8282a41b0e8c02385c707791f7e28184b48f8f1f1c3ef481391a6204a200c62b0ca500060c681cb08020004142520b8d860a42460c18f008e171c0d3480991822022904c635011a0862903c5c50d860a4400481aa91271f0c449857e8cb30a2c14680090b0a06aa2b8c54909fe15c232ac6550b0619620d6c18b009e06b2902c8e70ff1480e2dc860ea40316fc3ca4cd38d860af43874cc9a4023324665845919a5332623884651991480623b846b08be33aa8ffc04d08012f1665182e5178947f60468530a3f70dec46488cb1061212e2ac856d0f6614ac22346199166212a30bc6190b02185a8fcc559092a13fc2734df7838e06ec6fb51f78ab2141c2b943f18106027a1f4c3f107d2139a3bac7750ee6167a8fad1cf02ee47ce0a18020880317340d743fb8802134c1fd462d8c5e18b429845f3910617c646d88688af317cc2bc85f0a3e3150425191ef829e47b643591eb91961fc28f4c53b029e15948f3c7ef23cb236c44151e3880a109a8f0c411089d3fe67e081f31ff1477e72d81f31cc11ebe2ae84e70f5e14c2262c4cb098a1e928eec3cb0899476e1e591d98ab211ec22451d78ee21eda8eac7f911ce1f82400c7a51002222c47651d3827a0c528e8c6350a610cbe192808b04310cb6197852f0659473e08e814102ed47362db860ea3970b9c1bb51c984ea11c404c80d8a38f05140b851c58aa213ac29a8566a38730241728baea38314dc2378426a37f14dc2a8846f010b13dc2b140818102021429851bd81ce0a3a8ddc03d0141) (ReplayFast.packedGroup 6 0xaa1fc71926e71d8c09f9372835f06240d745638aa2158a0aec55702b950f627b85658aa21592a1dc01705211ea62aa87a8a71715349c552678aba499a8eec47d23b950e63b29396a5af065496b52558aba495290dc0312435334e2e28cd2a41706549055207857a481a908c2bd2421475e2ae91d6a3c3156c8f041ab831e06aa0d4c18f03510ee61d183b8877f0e8c1df46c989321b22197c193065d03ae24d80ea834b063c0d241a7831e069a0d1c18f034506de0c881b68aeb15642ba45738ab215ca2b7c5590add12de24a84b68963125425844b5892a12d2209c3a708250eee1d183ba877b0e8c1de44498ab611222bbc5590aed0f4e1d283d28433064c10c444b8ab6112a223c55b088d11362ad844c889f156c22747bb8aba1eea3d9c55d0f651ede2ae87b6852306541484293832a0a4a147c195051d0a2e0ca828a851b065414641758abe05d20b7c55f02dd471e2af91c682e3157c0b841738abe05ca3dac55d0f691ee62ae87b8a86f1d949c352e18e524b8291cc193247148260c99208a39f157c8e7530d8ea61d449c78723261905de2af8176a58f15741a592c6a86b11b431f91b0a867056c28b8436810b13dc2a8813125f20212a18c509285f181c3a7542d806a01ca9c5c4950e024e2a933c72b24cd4f6607e93d8a857192c9995429854e0aa4843535d839a4152946c6df25191fe63fc88e726b9509e2a3941ea84b151c969487f8dbe21faa11c8e110b7222c42d528d891e151c946542190de2382940c3c523c60f8c9408854a83f04dc0a8541d8e4a49baa0dc75d0a8e1e02932c55124c94a363c08101251950663a987570dda498a937c55d0ee249ba9a0d28307c14a6e2a8929a8e7b4d0439e534d89fa151c9a6487f8a8e21fa2b3c5510acd505e3b0933ca82b4b44095538382324e0a3f7c8db0fde055aa09c2150cad48fe27e82f500da179c098923f0e7d503e38c875d0a8e1b5ca07541189de1b54a07c73b118e236646d88d90f0150364638736a8170b0c17f54098aae04640ae54078a8203e496948b18aba20c441988cb11662324458873f0d361c5432d87b2a607063c98154058df21d4aa01c0ed25bd50063b487670b3d212646588488947123c07c92d323da128a9ffc06d05de4fea9fcc64d27f14ff69e983728fef20e43fb53fb8a8203e409592cf25a54fe6325859ea3bb19ec8ee53f78a964caa9dac76527694fd63b292b0a7e71d949f153f185860d029a4c5550ec64d22472c8e70aaa23943d253ef8ab249529f1c55d0cf24f8a958c55d25614fb6928873ea7d71d949f4c55d0e4a4ac29f3c53b0ec604f41a99271a4e212fc25e8800a7cb026473553e386d61eda422c85f108947762af80bd23b94f8624784a2895f12bc1da8652a7bf03dc9d4d3a106f91f9609893a90fc94f7607b93db8a824f6636d9276a7af15640bd8572a68f155c9a353d589961cfa9e9d257105d4f463129332a3570eac8d553cf8a824e029e6c3c507c94d962a293648967140c25953cb831e0b5a9e4c7570bae139a9e3c7250ea54f161d583e0a76704040a8526985ae4ecc16c487f820249a23e2c00310fe1f129ddc76b27754f0e29d813725ff155c97f53c18b6a167a9dfc119025d4ef61a88376a7770d9c9cb53b980ce04c29dbc88311b61fbc0a953b586964e5a9d9c043034d4ec619e902ca5d30f2c97453afa4ae1f4a9d6c6190fcd4eae46493a991964e229c9c545272521be445886e8fb720e43ed53a782564e9697b87d490bf239c42f41338ed60cf437c8798825704cc25f812aa72f15749cb53a38a3214340a853a1825e4e7e97b883089671254259539d891e13bc08086db0a8212929cdc09908b203629ccc83706f9472e2a89315254a472a9cbc6790f6d4e5645988b0a72702640ab539189ae13943a9538f8e4e17d43a7538d89ce1d3c30383d2a7170ed4257538990620df29c3c55d0e4a1ed23f5c4950a9a1c143f544b38dee12ca98cc4f126312226444888b106a0df29c2c26f06f94e0e3b0871926e54e0607c8150a49f155c927537f8182054a9bed24926b31cec947d35911b149361a6811906ee4934947537ba52220ba9bcc54701ee4c2c9bbd2cf025d4dd63b1937386a620062aa8800a6bf13f49af51eb825a151404c87e523d6053a9b8d3410e754a5e2aa9296a69b123c07c934ca6df041c0828020a6db1b5c99e536b8bc20f929b4c13d26154d9e2a6879ca6cb02640a7536384f60e529b0c6ef0b3d494e27a91c50db6494a950c5510a721d7495048698a7e21a29afc12f247e1cea9aec7ed02a54d6e08085410db649a29acc8db118d4d5e3fa888b11c121a63ae8719091e13bc36a8868a6ab150407c811924ed4d4e3b086d70f014c3e9878736900320040ae53238aba4c8a9a8c5210a460cc29a7c48f269b1b54252534b8a8e13f436a92aea6931c641a79296a68f0574926837aa497492c1bc534581da05429a1c09902a521a6252886910de236c44588c711d2238439b87a30d161df29a0c5f1118d4cfe36d873aa67b154427a853924c9208e46d8822a677123c1d584a0a673231c39d53378cfe4cca99ac3c510e7239c43984cca6671ca4395859ea6631e643cd8625265f16f4329532d8d961cea995c559090214142b74837907220da994c8eb10c722cc431532781f21b5493b51c1a3824c9628b8152a647)) (q (ReplayFast.packedGroup 6 0x1db42e985b70b3d55762e0955b807e06aaaacc7190e75555e3cd85bd26464f443db55558b7a1c3aaa9c5bd2aa318942cf554f86c21ed2aa6c06705ea021243bc87710820ebaaa4c0672a920bd4467954b8fd204c2aa4c2f50bc61d02a7cc0af29f2066aaa3c0af01ad5516057815aaa8709dc1ca5541a52214fc3c054e5827e5392a9fc1d1224954f689b849f1efd1a0630487508cfb1a0433e859eaa7716fc1de5539826e0572a9bc3d309cd46b61d591acaa6b04047cd5485815e5212a35c4a128d610baa99c53d23c651ac25048ed90b623b2a98c7610fb9050e0a180b302dd54be36f81011f3154b63f6920510be5406a80815aa7374e6c347842aaa57170c1dc5529a3ce159aa93d2d90acd54963b887baaa470f2c22355219106517e92b929128bd547e28a842aa8571934a15551d880a1f72a8dc5c900820eeaa8cc3c52629545e29a84eb08ce0eaca34546fa8de1292a8ac1772a2702cc05c8020aa231cd480d51e9878a47a23cec76b067a1e7230ec61d0fb9543e3928756a8331c94a0c405f8366017aa86c7652a171c943d955098c721e52a83c0991dd95416302859eaa07171c1e05501899210daa7fc455262953f633094fb8872066c26494f98a2e056aa7bc34b0f6953d694f885f0eba19843d184c7087153ce341867f24b553c63128652a9df015410254ed87521b2c96d54eba4ae053aa74c4e1089d529e04c94a6a50b0eac29e928527c1539e9b884a4a9cb0d4ca0454e380820ef2a70c67b088d537e21a93290f45537608c80af025a536e97b8860a9b3132c04254d789ca05c2a6ac3c5015e534c4305441a8821292a69c84907c9534607e9441299d4c261f383e5093e4c22a67c53f01fa1b7c25254cd875203b4258548d89f61b2c25b83a907ce52341f154cb899204c2996c11909fa1014057815b0ffa1ffc44792f710c604bc21b80ed098e4cb496f54c98856531e42c87f2a98b1d9496254c38c1a18141de54c18eba52ae38c94aaa3d302bc8f454b78c7e52daa5fc07500220422a5ec6ff05f61d4aa5dc36b29731dc43da54b781323bf2a5ac8630ffd52ce3ae87a2a9630bb409794af89961ceaa56c60d0ea152ae33087a2a95313843ab54a78a8a495c42a814f294b145c21354a3a4ea04aaa50c5150f45527e28c87a4a93b084c199407180e20edc1fc51f589fe47d2a07c4fd05da503aa4dc86303355266a4191a8a92f1d74a4ac7190f45524e0a28176a923005c0845283a5061282a47c4cd10c31ff443091e8915f21544578698a91b132439a8130a9174ccc3d954898e321e92a01c6cb2805111631684450825521e9c794010f3151d61d59474a90b0f1421b487590ea2272a41c03b07754c3e2f0930ea90316f43aa547f80fe029aa3ec5070aed51ee283856ea3df151c07c91ef269951e608c813702b551de33d844aa8eb14d436a91c50be717cc25054738f1a14c2a38c53b0ace04dc440920502b551be2f888830acd51b61d593e1084a51ae42c886ca8d34f842f89467910615929a0c53d07564d049f0536b878a4daaa32c11d0041518e38c94618eba1e92a2fd3a30f01517631f8698a8b70daca1b52cd8a12183496683fca8b323743c054578e0a12da389c5c307791c3638985850e194ce627886d50a7e129493b85f109964ce2a2ac517086d514e08e80eaa8a318e43cb544f8eca1edaa26c7c510ed512e2dc83bca8931a2c21a53d5a5ee223c27e93d52631511e2a392aca88b0c2c1a25441a4ea04b29efc88f27be51041d486cb096d510e02385c7035551062f08740a86748144408568a7bf212444785e107c2131c39f53838eca1eca98ac40508694c2e92b88a0a5f7177c10652ed8a7650f2974c60d07fe4b362708754a57f4b6c96f810707794abe21285150f0549fe02283bca4f71fb40a847218b720ee22bfc7210afd49861e583f6a45b00dc01d84b0a41f03b425a51ff8b7a16fc3a784e107ed47d62a4856ea3e31bac93051e98aa650ca257c495095d37de17293de91cf14e493f48db8aa24bea46ac55125d9234e2ab92cc9197150495748c98aa24afa3dfc29b0f7d230e2af91f49167123c8f848ab8aa247a2454c13f2705229629a927a9143151c985489788fa4ba244ac551262901ee2af807a912316b491641eb832207aa445c1c51bed20e60c6920e8f5707348ff415f8aae057a2b4c5510ad10a160c68284850f06341434283831a0a0a0d8c189036108460c58210875f0e7c1d743b1873e0ec21d9c39f076510de2a98436894b123c25244a1891e12823d2c5550f49056e2ab815a82c3155c0b047a78aaa1e9a3d1c5550f4510f62aa87aa8877154c21e44398aa610ea21ac5530869066e2a98438830f061c0cd481f9072207a3ecc88b0fb11fd644587f4909b222c426487591aa21d23e0c8d50f8120f646a883c900f235440348599166216240bc8b3102d1f5e45987d6899b232c266488f9196232240ec8cb10391f2646d87c881c3236c070485591b6215240ac8db10291f7647387dc9043239c410482b905622aa43ec82b1141210e41588428e4322a4390487991a621e23dec8d30f7921ee46988a4904b234c412472191861c822bfc8950afd21e6447857e90ef225c2bf4875912215fa28dc87d0a35214643d851a8fbb21dc28d47c990f2146a266c87509991036428840c81c31f7407040038f92) (q (ReplayFast.packedGroup 6 0x16f4385568189fe1524b3ad2db2cea4b7ab3fc38d0ae559f617b8baaacf750e499846c5851a1b1c36287b4acf31c2c2e184b0acef4b7c96d80e72ceb011408456738a42148c199502f9cce3efcaae902eace319e43dc87b709aa1cac29084b125be170c972566f813211ac06b566d889a112c271966b8a5a05dab34c47101323abab33c03d008212c28f9d65302ea05cc08f91f2acbb4ccc3dc5621ac420bdcb2e82fd175d599697296638f6a4cde99b87b6acc311f433b86b8acbb59749ed962105ee2ec2b2ed65d2c420bdc170933901f2295ab2fc77d0136547ab2ec2f72c422ea2ad3c4f70acd55d6aba85eca7b74f6cb1082f72b4e2eaab28c14502e5584e26b84e307f9569e17b962117525884b0982f714ae03e47a9838d2b4e2e92b24c2f714ad5886b28964909fa588436d853501fa12942f888c710e21e7ca58565b8b261c3ab2cc3872059595e1c6914eacab09440bb5621ac4229cab28d6212ca1594e0a0811d02e1594617e8a78ac9f1b7c452546f8a6a51baa29c14128a559361ad8172ac9704749805649ac424f6c53a56438232236aad3c4eb0a8211bc04c85651156220c28b88550be210acad384a4ab470254ad15621ac42584c1c69624ac7b220c94d537781ee14ec9bb9368ac6f110c2445621ac2651b2af5d39d0be2231c438879f02021b6caf1c4fd296151b607b8f9aa64b4c9421553dbac260bf417b82e12c420e341c3817928da578cb1e93db2c8658dcaf5564781320eac72855eb95fe2c2427e80f70db61504af556438e1a03dc57f86db1f314f6ea3696432c6e4f6ab22c6851a154f6e09b84fd023203dc9bc93db187d590e09b946d09fa046407b9379025e1f843f192050be24e7461f8c412bda152ca728bf125de5906365935eac7f13bc9ad563dabc60b8417b82fd2c420e34a36817914e61b6c07e963124ee14f4537560f81fa583aaf1c2f72bc6295ab1dc76b066158e629587b687af0f5c25055e385ee58840bc96352bc62ea2b1bc54b2aa958d608c8ae6abc703e42a082e105ee0bf4b10838d28da13f40bc812f0fc21f8c902925715ce584cb108391026e056c0a780c31efd51b65d7817928da578c2a58a792bc258d43b58c3d0a824c643f1925726d22fdab1ad5e10f321b2c61e854124ed555699187650e521e64aaa879aabc7578ca36c0f701fa2b22a32c11f28c951262348405289251b2b19c0991c85589e1ac8396ac43589c53996132c4203f47a95631823228b2b15d62b0ae658be26a84d725cd589eb139620ac5b0b84097562b8a4614841b194d72c530d8c3da5627ac26589607b8f52ab8318e4ae053358aa64cd29b8c6d526e1588617b8a572c42584cb114be597ca17845e3473d89de1cf4252562381f23d4ab10c2f71751587e09b9408ac3718fcb0d561d813215140a9561b8ec21e0ab0cc505090215da9b8d3710941585e2c98652ac2b0d843dc546b8a7a0eaca35561385ee0432b08c4051861583e29f9276a9bb0f14a6e5289a5121292b06c21904a21dbc3dd560b8c8e1e0ab04c4d70ae5580eb01960b2c124352b05c21b044e3a62b04c2211d55580e837960320c5581e10d822921f95816111912cac07087473e560181c60482affc0432bfb17140d551d582324754a0455fb849e1acaafcc0450781537603494dcabef14342b343f38a7a12921f5c3f307d6139a2ebc5d70baa139aafac8550855567e2db959eabe7467c8a7829f213956f6ade8564abe317040d555e3987a578c62855ef8db614f4a73542187564f82924d421249157b638c8c40abd71c64a7352518e7649442b255e98e323122af3c4fd111e4bdc39f84cb025d579605795d4abc714fc36f92772bc304645825533875654caaefc47f0ae957760578f2eabb714142b955d9975e1b545d855d7827a151c0a955d59c6e37240668f0caba711e4a1e55d189ea54a2a0fc53b283d573e46a8376ab1f14ecac78894ab9b01e46e355cbaafa0fdaae4c0f711b5571e3818796ab8b04f40a955c381320eac77855c18cb61aca9bac719023204dc9ba55bfa5ee4c62adec8e5110156ee2fa87508227019c095410d8226002408655b981f2236aadbc067282956d636a873aab67142430383f6ab631fdca1255af85f21d42ad6c6d50f01555e3b2833b06ba555c97755ab800e01d2a20c7351df14a7608c813709e203e42a09441094a219c43892050fee4a740ad55a98fba1fb2ad3c6cb28a155462a585072aa1569607b82ed11b5568e04c809110870ebc001c8430005224e01f809e881b224c20655a18df21d42acfc5b50f2d56762ef82610d39566e05e844e913322640318002ab331d74946487590ea17ba92cc0f90a824962acbd4252b2b479c94d559381f256462a0929b2b1f220c92b941ea4b3496494d558d8d5a15baac5c47f0cf61ae2ac4c51f0add494e1769252ab0f0cfc37c83952b0b55fc3cb5583a5ee04b2ac0c12d02620a6418a53b985ea4ee2a16c055285955fe3558750aafb00ec1e0557b874e14c2abcc27d072955de33c87b8aaeb21f400155738cf2475aab8c62b0cad55be13d8359072955b629a8564a6631d941c3838d26621edaaa8c7650e4a50dc3d9838707064f1c3ab879b0dea1ba42e99550aad71b7c95655698bbe1a6aab3c23f072955961b086850f71558e2e992e4aac313940bb555f8f6a1ee49e387570ede) (ReplayFast.packedGroup 6 0x29a318c1930c625b5c10c50f7a31243dc1128ed2833f067c38182d693bf284c2f089deadb7004c00a933282af17040ab81a68e7b0b844a78999131226744bf85e30a7a1cf407c88fcadb30c348634a0194025b644f0846d13b55b66239846713e5280650789df08ba2802b6bc01b26654f6e175827d27b60e52b6ac2eb23155b4e18690fead9f1f6c44651478eca08e43db4f298132037278fd3230eca1edc17596cf1e3e0a048a380a51e5243fc3b287b705d61e6c31281930432006c9e856cf8502451c78f96cf12ea4f42b68cee1044243fab67c281228e25dab66c5e1232d5b2e2e281a49e3f029478f8281228e0bac77096bb812e29a278fc54d05d650dc78f955507293c7e2a582eb0eca1edc11c80a50cf21a1412284891e3d3ca61868ed3044a08848c496bb21253c7e78f830d1da63ca406291849e3f3a6478f80c521f15b261169062aaab588418253d185d64c8c26a87650f6e50dcaaa879b24024f428a3c2eb26461d943db9437065a4d440c98631228e5552b63c13106095b1604b8a8cad7718942e081570355451e26a87650a9a48048a35467810246ea175c33f06761b14175838d071e5aeca3396c1a232449414d8299052e45047bf95ff20f548062a6870124024b6aa33c26d0eca1edcb6082eb28ce5aeca1b94391896310c0bc8b0305da13f407b93bf2d57025cb51c7e324ae05328a3d6a30036451aa33d6ab09ea09b419d87650f6e5b0429d80970cf22fd409e868502a630c492b846328cd5b0e9db8564ad8319e453b56ab84da1d943db94372d555afe0c7819320d15aee19f932305d60e3ca1c8bad0eca1edc33f8a5712b6257cb51810d04da2ea4853c0f91efd207e438881f05551fbe74290a7045641e2175c7ef067e50dc175830507315aa614f8fb0ad4341ec743822b21510bae3f796a92d420cec19f87650f6e0e2c11c96bb05d64854b4e96bd9ce65ad682482251fdd0baeb5a8b6103320bac84856b5a2020c34b5a56bb973e40ccb58c30d1fdd1fbeb5882770fdd5ae614b8fcaad6b45b414b90a0a20343d414b90688fdf5aa4b50932309aa4fbc19d833f09b61d943db855d073258842a696b52d6e44045f984fd0fdd5ade9048631065e14c2880d101061a437c834829f045244343c7910aad6b153426a818f2d2606ac2c185872d451fbe4ba897714d203dcb518f530b0620643f75101a2025ace899821b043e087485091a32aba3baab58c13104ee0e62b51c54d0eca4ccc38096a30f291fbe29d90030ace3f2c441829d044e1fbab57c1cd20a14fb627a85e327da159ab56d59526d15aa6a1b833b0eca1edc99184e52d425aa45fb817504a2091433c8c4b04da3fdc1868fdead5350dc19f833b264613549f796a918895aae33c8c4aad535aa41cc82e12d555aa6b5496ab975e29e45fb95e126ed5aa65d782e904ee2dbab53c1f503455a9688c90850452456a82fd05f2d4a088c1108ebcad4b42041128e78a0bf439482f822d1d294dde27b9376ad375a6cb52911304364202b52c21f044641aab4fc01702215a6e87290d10452417a8a3c4d502ae5a7c99980152d35420e0408f81acce027a7accf81228e420c1538f58a28f0a941518f869f03451c7c082a920f95a8e26a967525b616fcb4f56a186760cfc3629010ad3f007400f9332ad3b17040d2415780160034999414d829a143c0ab569b821200841d184b0ad1b153432687010f29592639592e4826304c4b24567d8a6e1592a6cc53708da1592a0bc0a51ce50f9e020947e82630f9cb3e929b1106215492b853b2d3a5a34b1082fd05ee0b845d78ae72d422e9404c969b093a14ec94d8883110a25644ae8ba52d3e03b444687db111e5364291854d176204c45d180692cde0214055811502dd04c694d888525ee223c27b8501096a1b2c3a0873b282e177c2658b9f02624c040309612ad3f026492b969f294d5a76b4683e72cfa588417e82f705c20e1c5d78ae72d3a295ab50c46f17495a76b4e8ba4a9b313dc25884b70a021b2c5d1873b00d25362b4ed29b111a1f6c442888f1106495c29d895d12b213dc24e809923820ea4b4f80ed2d3a1b2c39d87150e322ecca5c87b50eca2e7caeb8bb0ad3f4bdcb44814f2bce04ac08b811b0276169c032806900055a7625b84b50a46135c2808177174602ac034966ea383026494d888310aa495c29d91c0ad370ea48e0400380060ec2b4cc0c71c815a5e0528ee0ad2b010c25b56938086011c25856918b12002c2cd81090e164b7ab46c2f7174a0f9cb3e82f72d1a13d429b85671106495c52b813726855a3e3208643179957d6afa8882ad1b0bf417b8baea65b14e42b243e785fa0bdc5d7968702f20bdc57382f707ce04dc52b43e7ac42152427f968d01da12c41d4968702f20bdc17083e68a231ffc43187fd0aae14421f3d1f508a2152452b84fd2c6a0f9c5d6932b08fe2e8c5d28ba700d202642a2928087cf47d422884ff0a920f9c5d1847b174a4cb45d343e789fa17840348131275a0f9ab46d68702f20bdc1708a5715ce58d4b4481370fc6495c9b28ba48a2302bc1e284cd0a2210dab45c68523ad53ae3fd80990a8a53aab44c4fd025d5a1eb10968589fe15242b954ed8a861d7431f84ff0a9215c42288405298223a442a9291084a53b43be48ed880a198421588ed0f4559e627f85492cee1b0c8de9678ad07)))) (q (q (ReplayFast.packedGroup 6 0x10149e8572fa2ca3b0c211915eae5b0d840ab572b8df21e5ab94d16505364662b93d72513f6190c5104971ae4e25a436a8970ae4f1b6c36b8a08a5131b7c94457258c8e19044f948ed88ae23b2b91c4ff0a924b6a87cc3ab0c8e3bba82fc90f1216241c04d905e9ebf0d841cc4e118eee14c2700cf591f220a5c7af4df183ea069a4efc9df141d222e6f88e11111641640e88e00992b325487c572186a65c7e3d284cb02b902160338084ae3b0f140578719291d5c6e10d8223223d5c663b5879aae2f1dac29855f58a6e115420295f52ad95c567548ecb043e3a5a708cdf11c2241d40df90b8ab670e8c1d295b2ae2707dc6b05711827a232ab87c50309615c3697691e726d15c2e7a0829f1e715c264e483ab13955c1e4ff89e907562832a24c2f32d11494e38c92528c4f052432786270f654d061e2854509f60eac07c93e12682219c42f9448a8bb11c4a2e526188fa4982b82c54909615806b0080e3000a0422a82c5fb2a09232e27888caae07141c3c3c7252abd1dfe3bf850d0f0d5c063208698adff143428c92feadfb0014b7dc00f01455be602083c18b7e0f02b7bc6750cde167ab7ac2bb06615bce0ca819306691eae0198186831306243d54d81832608642ca80209ac316ec6afc03f034d35266ae8d610452357a69fcd811a7e088c6a44d81844208b46c04d679a7a359c1128d76acf736141158d98850f1afc1434d65acf63592b78c13f28115bbe2dd81fd2dc700e40d341f183e25b8ab3dc36f2cf55bb62c58652add71aac13f56e9827a4d2ab73caf72dcb30341a98be8adc7176402ac055036d501617c9404a45348a4b6c56e186a20d3c57a56df809a5b52b6ec04d035d5b6e2e585ecadb3013cb6ac5d1035d5b4603f80bead9304dc29d814e9727118c23c8b92ad5f1d5c3a985f5256555b6275956ca76f4edca1e567b8ab2157c0c05567835e555e2f6954790fa2042aa1c2a3213551ae1f7920ca86702bc231943302bd4f461e2845b086d27ae4f689eb00414d56361828ea66f00d4a3f533185460a6483546738a06153437b92da87a319cc1e88446a65b1164aa35147894a47b49b2505f89da51aa822c5b50b7a1d3a81fc4f326593ffe27985689d773aac837822d225937ce30287548e7b18ac2e0865285d741147ff8695207d067e48a85e1120d055e3b287b70cf24c8c394943705d63aec3cb8df302ae1d943cd854d0d96067c38a87b7228e1cf41ca800d003e006c2c380a7034e08e4b39829320bd451e1758ebb0eca1e6c2a6912bac42550a75dd4391be6055c4cc8df302ae16542c386890ca537f69ca88869be7064c1758195031e067c75d89bf8016006404f46c58b7e170c3cb41578eca0bac3db86c5072a0e5cb3d854b0a4650dc99189bf2c42055c272817d02ee09440528f1e9be337cc0e981c703be37c26f9cdf303b207046fe50e3a1c644c26f9d6af1be5438e84e82271dc1055e39490e30f2e18940ab50e38b8a0b2438750b1801202824dfc2eb0eca153498f93d08d8b26fc05286c49d7741fc87182211d751b1617586c50b82451c78fd6d12139325684a82211dad270616f80e705251b160cf82eb0eca1edc3cd87970e06171405282392ce61b1482f49bfa6461d9499b46318c6226fc74c82231cf926fe11296c88c633b6c84c822121f9067e17593230e561d943db912b0c4a4cc40ab819f049606dc002800f047e029cb01419f833e0bac3b287b704720e549aa8f1f05d61d943db828122561894991933102ae4c7c10c8631000e005c381810b05b9067ea1b87650f6e4c8c395912b26625b7431290b1033e3c7c14082eb09c2135419686790d0a4324b6a9567137e32544e093330bca1c0c2df955718d95b5699890b116c1559e34286790c4a138426a87650bce178c63589bd13764ccc38185bf2aaf1e641fb854b09114cc6175830f1e3d42c63b287b7225618940cf8f1f05d64c8c395830b2aae5b6c31890b1266206daaabc30b0eca1edc8958625033e0bac78f931f052a0a04991872b0e06170416e82d702624f6c0db90b1043250ae003801702154f6e0028011021544ae17587650f364c8c3db8f1f033e1e5c14093510e06029431890f727b65aec858830d225643f417b822d072a078c83153db85d61d9499187b71e3e067c3cb8703014a3a34895933185ee559a858d6d9216144ae39581b70cfe5b6a0cfc76505d63c7c14093230f6e5b540cf879b0f2e4d4438186310cfe5b4c4ba89772665067e78f82eb26461cac3b287b7286e067cb6e830f85ee550a0cfc7650f6e18941758f1f263e0a0418782f727b6067c329430f8eca1edc3128f1f05020bac9918157061e0e5416b86a30e06194a187d3230eca1edcb6a828105d650dc1878239065a465cb699330861f4c8ca1b912b26aa0c3c998d6df16c10c3e99187650f6e5b54312815705d60e5c9aa96e11e3e4c7ca1b830f2dc625345b48b6f2aae50ac2778b6714864cc45b6809d01f2152c34b88ab16d55b8e0e081c720dd5b862c3894f12ee18c40e081c7061a41729aacf1f05c21d94175931f05020cc41969351028a064c9aa56df92ea25dc5fb942b0bc62fd2aabc2eb226144ae17596df22554d563cc9557124e1b2c4c4935511f95b7e1758765072e4c8c3db862502ae0a0484b82eb0436089c87d8ed92cf64d4491c56dd8d3e48f2b6bc01b001a) (q (ReplayFast.packedGroup 6 0x52be25f94aeb05b09acb80538984ea4e22c15c8e3288d609e1b79826b0530d345fc5233896248cc96f5827868640b2c12c6470136547c38158238d0a121ac10c85525224abcbf1877ea55f150c957581f8a2a1092c0ed35702a55fc61d497f0aa5b02bc202952d02a5606e2a2809904ea054c9e9837c84e309c41be54c981325324b0e5819a5a25122c0bc71906a21d7494b58158e1a413ac02c3ab09de14f425051fda3fa14c2792ceb71c2a0304792560b815e1014c02437584c60dd2381c5432c151bc638186f10b3d604e36586390f39604623f91f4b01f09ac91e53c588d24f12bfcc47101365fe4aef580d8c8639bac05c505301311ec2b75807906e2172c02c161296a5ff28fdd1fb0e7547f63b891fd0666600e31a8412b00311648f144c3815e10142a18557027e0d343b0815f2fca1fec26187c8afff196ca9257fd88b210da216d7e308595216235840529094dee134937aaae70d9cab9523189fe48c2bfdc505079611ec1fc537b8c8e4dec1be57f981b21f6c42e57f785da2e82bfac76b0666085432957f38fa2036295ac46b25695fc60769704afdf13fcb3397b2afdb026c77e57eb8606407aae5c47b07961414ae59292afd316fc2da83f6996f11fc65b57e78bbe4a4abddc2f309fa1c641a897baabbf11c404d86430855212e33b847f2bbe212c2b757e58aae5f92260c4c10f915f9620280af08b25d7c0ad84c10f921feabf1c3a92fc31b2cb9157df81fa4a22beec21b21395f6e3ae876118c55f662da860eaeeb150cbba57d786a23122beac7030de24ae2a44d205253e5222be9c40510be1f742609314afa300fcbc357cf85e64932be6c5870b321c2abd0c5812f415f2e2c785990e5a5d4a708c5990b2a0e9c70857c98b0e163c30757c78bae183aa73c4ef29cd540e0239502af8b01a46f743b98d8a0ee2be1c2ed17614e969d280daaf83160c2c58610af7f16f420057bd8c861a72bddc73b118a481494f949f28110c6e0c5818d06355ee602195f09383270416b57b781ce0a42bdac5890b2e194abd9c4ff24621c4cb8243bd87de48b41de57b18c865ebe136809b1d65585e2c29616af5b4824298442f8c560862214c4290a1610babd5cbf306a63122bd4c20d040617648e657a785ea2da2b98d73111bd512e1f6944aaf4b039c158828ea69f13bc9a757a3ac4209dc1c957a18b16193abcfc06918255e763608776af37160c2c9870aaf3302bc21b579780a201cabc8d79120355e562c185930e115e4e2e28d5eaf233d340948deaa2f7447c8ba869322f513462688530af1f157490480830a621dbc10c578d8b7a16fc25b578b84f60e6aa98c5572a61336e27784f919b552c636b94b0af131154b3e57878b8a06a2bc2c2e107295b1eb63956e881f19dc20757838e324dcab30c46b078a5d7aaf7c2ed2bdd522e8c0838d209d225e043825c881f225cb30852b081e17fca4554efa9de0832bc0c06918355dfe0348beaaefb4794956577b8e1a3e42bbcc19921395dde2229576aeeb1d84b0554efa9de01d2bb9c3612aed5d3e323809b085511f623e974ea96313d42b38885111e4bdca585771932a2664010576f82b602ac22745f3875646a2233c467075617cc2b2576d8896113c1e5848caed74a7ca3151fd8aba1dc48fe8332aed3191c3bf53d985da4f62b2fd29110aa150c323965eacb7160cb2d42d5831e0b52257c501095d5d9e1768baca51f4a3c39c5765a72a20ca9b9c11926e55d0e1a68bfaadc35b84ba18b18a6f74dec3bf53d9abde132c9ec5763a6f60de2bb0c75b0f754a4e282847b25255d7e20280af02b652d421b575d84d20df2badc7832a3f1434a8f53d98a7a4f629a3c71906a20dec9a3882d0a322392bacc63f0efd5226a44851928115d5e3218647192d1cfe27e82f30e7d2ef642d88b497732ef436b86d517712ef65de86db19795d5610c858303555d4e1d2849709cd48f632186988103157424a854d0eca02028b8d23d0b6a5bb289ad17122fe108c768481f903e0fca86cd0d90456087488150d9a26a089486c43cf8b06162c30a405f879e017a893d69d034a17143ca4e459caa39141148e489eeb449c897849f1ee95d468c08f93093e45c2ba1c34d2e854cfe277933e921b24344878020a50723f447d80208e834a0c1f047398e7212f43a0574f8cf6548aa98c13f2a6102de05b91e0924b24944938020ae9b25144a38020ae970d94b28574989aa5312b04c17302ea148cb0454df8e321d8c33094deae8f1d943da966309aa48029b8c54307564dc2af7c4fd01fa57baba2c34f14f9508629e9420ae870d3c584560f8dbe583ab0dc5432c355836043960ca9a313c4a6853b989fa4ee2a3ac4f328e94a162769284a3ff16d48ff57418dbe239ab9fc03700e5550e1539542ac0b086cb02558785f2561a038c50100e152f628194bc81c3124c0705273826e49cab9ec33f2e5550b60f6942c9127020c44956a780725a9ab9dc507278d533e27894ce912f157444b4891805a2242434c55510d151a6275853528d15c1627f9704ac5705e4b1555ff85a657fab9cc54b28f54e2e280938aae6f1d8c1a79488ae6b1dac19e931eae670a2497053278a8e4c9aaa8d55124d556460809590a4e31d741a89270ae634e5434e44458e561ca497292ab0f6d0226298808908894df638c937ca51b21fc28c928ca7a3) (ReplayFast.packedGroup 6 0x643611682291d55634e84c98d31d75642e1158e5a9f833f2479c849f1f8164263b292c2b1c30dbc17991c2b1bf5bdc35950cf81ee234a45ac85f240a433a25dc8ad116a217c96c943d0ad2142c25d8434a943154c29b951ca73715343b287949f633ec48c082a321554ca607281088873125424c8710833710e40cd84c7294110f62da86148877118cc57888131be63820b0c16102be132426585170a3210ec994843c8f83101422c80af0a8a026409b815b30de1fec3ff88550fae4e6a049c39f101a20f43e08093075d641e0048007064208642c98290b20b00942d1842332070f7c1d759018a9a1bdc97758ff84ea2224ae958fd81f24752c7dc1192b4963e629d8566b1ef04a4a4658f5814a4c5ac79c0f911a513161a884c4aedf0454271976eb1e3180c2fc92e4898b4a7c90284c4b15f217c90298aeb1c350f42b4850b31c163be29c943ca9f702bc902885f28aa0d2c3dc865b29f552d6a2a8881296963b6441929131d714e4c5b5555aaaa0c0a02fc06f00bd5b86ba196e0a3ff14248ff539786c24e5a66dc4f519b550862769420a71b4e3c9c6530989f64c229efc4f927bd451e2a09146a1071254841554989fa5522938c53924e15b0614a96c08a23117c28851e988be47a2940c45325014d0622b9340b1d31c94bb954e9a9d21ee2bbec5392efa60bac73c2bd0d861c42c72c539317152a626994a8ae4304fc94f92050ec65c82c71c367286d5e661a88c40a96b02bc23198db0ad2143c28584bb02be52d4bcc58e1897e61bac6fc50f287961be057986f033553e6057846331b650f41a588810f76481442f865b29f16116c22888c898b057c0b085190989637613182e306f9636e231943d28aa2202c6cd437187954961b39524b05b1184c1648d991b220bac6bc6090ead6356472882cabef171438848d586a220b441a88d5253e4b64afb84c4b1a708ac73e52898a7213ac944410f803e00340874b8780d22e1ac68c0430355633e0da820ab19b01a45c54f238eba1e0a71fce3f019a3c8ac65c2292139126e24d8499051d632643c86e0b18f198433189932899631630383faa8ab217c90280af02c2057c2649454b18704640b058c185f20e52c5fc0af174d62f6323842aaaf7125cabd58bb84d2036216ac19505a962e68f28782b16f1d84c5ac6410f0562ce23c8463186162b630583f6a9fb02bca7e4407880e5132c26c4f50bc262742398885309a4f7aa7cd8ad29f162c641e889ca9f3118ca7c58af815e53eabdec26d2f7948f6136923ca61f01a498758ad899210e234ec26d0d395b263629400aa031014867c0af2a01428e3cd87990c9a1c3a717ce2f214606fc86755298a7654a4b64420784a6081aa4ec147293a0082c55c0f909494f7608c93dcb15303e4a0f58a7a4ae4e029eec2ed27b96296005801d0211628e7e48229208d11163b2968d0889628696f84b70a024832222c4450f69627e00485850521623694b97d9b11a0dda8e6d2672fb247343ca589d88e615a2415c82b1021626e24d8530a9ff089c739471389621c4c96f4fff878a3ffc440885f29fd6266a938834b12f010c0d158959bde3f2c0df8fdcaa131b2ca84589386a229f2c48d88911194d169a292deb11f09ac898588d905e495c9d1588ba38a29cac44c83726355d0e1a89742b10f1c14918588586ce620e92a84d5264562063659230b0ff150498c80f925a161f653380fd159961ee53980fd14ad61e60ca819306594d9e3829366b0ef14843da55418ec25502c3ac3c508a60f8ac39c6192799016602c81b6b0e316fc2de92dab0df2194401815ab0db509496793beb0d7148495858698a8e191cc33d61d26ae1e0a63fc4052a6131aeaca95d698cb3194239845b18fd3196632846118d50cbe315832eb0b718e4b8a82250456434abefc53f2fbd4bfe29c92feab6b13bcada537189f24dc241cc83930b60d441348c2914f604dc2a2809930cb0de49e98152b0c702641d588b2b0c3030c0a9585fa4965cdac2dd7cf107231545fc957330b561762858152b0b729ec04b8c4d1852616632a80a5301921e643c88b6973b09ac1318b9cb0af147c8ed58559072311a9a1c88324ae4d0c614585385020c52c28c53f0daa4ab2c1bc09918454c9e09b937a907360dc99382f310714c9e9938a7505e613d4c17984f911a20dcbae584d81da579ac25c2f3249a2a0ac24c2e1252d611e2a18c20b08b20dc1bc584388f630c2c20c27506f160860529817812e39cabf1c6470c823092993d32705e6605aa13d25726f7025c0a95327a6f65a1453e82f302324c9c620537ba6f6509c537537ba84e0bcc926937b2ae629a29bdd4272fc60bcc53986d526f55f8ec1085708efb5f8c3be582188a20bcc53b863f30424b06417931a80930edc91696672d2601220aed2c102b9509e1799426b07f212c33b847f0a3e148422384e10f655d6e31f8547013211c40a987f30fee2164471975aa84f60dc41cc29506de1cbc27e924d284e03d4816901f055a0b141609011209e3f2c41c86d30f9a20140c381b9060d54662299518b07b1014a638426b0771f3441c5427a77e4b3ca13583989ea60ba9a7c53f269d60de1b79835869240b2c19c0c706f9332e29f92ac970b2e1466585e717192e162f185e117095d8e3b097630f015a4600e9690b0631d6c99e582f8a72159a928c4f524a1))) (q (ReplayFast.packedGroup 6 0x501c3b195a8b3ab29dc39294bb0e9e2fd49fd806900ce305c3068b6cac23021461d816f180e13c453b80f90a821b2c36a82f30db631345d6925f17ea04f4a0393fb26921fc40308069189e21ac60b876527c214143ca83a90ade309431c97fb08a25844a64416f8d9605e4cea91f718961b5436d8c4d175a4fbc19f84d70f3214bc0b759d582f21b2c291854b02de313436f86d5175a312c17c9390810b310cce0808517ea66c4612548da91a03b4095812d0e6a6482cd8ca770a7613dc2b295a59106495caa6c13d2c39021662199c114ee14eccd88c0706b6524c08a808518965694aa68bad32f22db2042cc43022a670453b853b0d9602149c859b19886670453b853b09ee1594441925706de0614cd8974b17e966c653b813d336149c609b9270b3a74d5ca0d59d19106495cce7c097029967363f69257253e220c3d284bd0acd644e3b1813d30d1518ea31929f3225672e3ae9868b393025c06c59c786ca524ab67c2692d9d6716134986491cb1fb438a88e4aa6713e436a9532b387025c06b59c188de3092cdfd365184966f60769364911322541788888b377026461256cfad9e50f2cdcc09714ed644e53b88d73226511c36a8c3aaa5b04dc04c84592a5966dea8087ecb36b1a143db4375a4ae20bc1ba54f3a9e65432cb8d971110566ce29d937ab36358746125347819a0df2317c11905e64d1a316c62d2a09104e3178412b35f4b345b659a78fb220d2a98c4052a62219a042c2e1010a669acd6c5b90e9d66ae09b9409277e5e161a59784b3534c045fa59a7980e0bf45b643ff8a120ffac3bc72530ee47dac81c5a7320517ae0a2877106d20cca0d7c1af2a8e17aacd2c3510232582a3d4c7190f51668e1b580bd0f7614ac297844f09c605da24dc49b0a61668617780f900da528accfc6db05da539a054d2090c5602a410c599d8df2666e17d8680a54f4a9c94d559d867e5cf43a8839b0c725672978c0ed2461497e19e92f090bb217442c87f711be497c0a95999869a2fdaccbc29722b110960ca8193066d0f86212868b07c12e0e134826504da2e0acc7c971331d6656cca8b510dbe2cfaccac6d70db62d02cc9ce610182377acc8c1c124512eee5dd8fb6a0bb089482e4bbb9fbe08847304bb99772331465d86df1775663e503896f0dbe289212cc1910326096299fc719267d581e1a881370eba4a5cb02c4cb249d41be04c8e408bab17542eb83e9077e140c30b5063a0c6581cb0290d4a0c741bc84c821f20c566360048292a853467c39a9196a28750a47c5507fa2860a6c152907ea287421c14f9142a85350a48b4598b83ee4c0a1aec35d02ad571e32695c6a76715049d9598988ca62bacc3c0270b4a0f7c24f83b1330b62c42f7595d83e66572b26c1792c994f3627c845f10924bdc9e6873326414c962a380991e4623843fa885b264922b633084650eba5174456931590be4a7c98a84c70f4565e619c8359061d62d62a398b4b2db08dc1c9567d8a0e0be42a5833f2e7a1be4cb69978a3cb4794b3e598381ee565a867c547219d474e3b091d2b30366041c0837f224966068b6838b22656266c4c8378aa4f12f4a93487985ca21e4371597f8d96506acbed44701da0a0436582dab2f70c0c768549fa4c61db4a8548d5905a2354464929f097a527acbcc7990ea21d4c2ea9400b2ef1c641799296b2eb466c84e822321fd65ce1799348b2e3495cb0e4713a45a1c4acb7c549245a5ecacb6c6fd32d716d43a85969830a05c243bc39f10ed659e1ac8218af1b1c943dc5217af1a12dc96f850129c51b9e2d786e6970f019c5c346e7893e489490b86e6b2cb127c91292170dc5658e26b805ab2c30a741508fc8b2bf3f2c7f782211ce5657616081a4b2b73994cacd02900bb08947f2405b80ba06dc02d84e6a45348a40c3595784463fbacaacfef04463f2ac85d0031ce6089cc854077801e001c03b514da29a3d7484d82a120fd45368a68f83053e3e628a6c2a9053a4532142c6bf050900be2d882a9005e061aca9c5a9030d65461f3933707f1653e2978176b29b0d44469594b8a0a15ba990c4fb264165261b18156afe702bcc5797f2a947528ca10550190be481409b9500b07b1514918972301da0ea4c1e814cad6340ccb589010b28f0dfc1815945b28a0a8c14e9148b28b3e4c14b8f88b28706fc0e890bab2833d4c14e9010b27f03940a5593d8a8a151c67c54c78856531c0aa593ba4ae220ca1e593988de026c8df96cfad9e036292ed25d246159561b481452972475c2729654b26f1c645d95935a3ce5092c99d0151fc60c348025931807264be2dd81a8b25b0d7c1cc54738f2651cac95d13b0e6a4502c94c6c305194d862a6968d26c21e52c93c5a703120ebc41e880cb24b07fc0395923a73a0404c69c8712ac31fdc0a64ebb9d76634a8fec369028a1dc42ae91fc897f0224ab043e5897e13241f24897912e0862b7ac2cd2de9648627d84c9024e0f92024c5010091647e3198218b23b453484d829722d163563ae8351026e05741bc84cb31a9646e27a8568b23314fcc79591789fa0bcc39d59158a8e495c948942531024ab2c89c7ed11ae5094a23988181da6202c88c6772a19643e388970f0e15643615a8321320e0a4400b9754af0f0b24bc3590b9f6e642c7e2508ba0da422c0e390529eb73d6c150908e9d77643475d82271db5) (q (ReplayFast.packedGroup 6 0x5e498084d728c6313408f835b028a05ccb258a77132a26642a492991896503c5d680b52a26041c02440b594ee309404c85710a9226544cc8c17090e01a405a936f32de5fbc6d94035806a30921aac13d26f5061e0c2902c806b29dc62192ed1106495c01a81372c3900d653b8c4325da220c04c9257029a00d40428a77188614ec27b92ed110617c4c558c3b01da03dc5d687eb2cbe313201acb03182e123403491d9030e00d47184187960647640118a771886305c034848d013239ac6e1818500f200dc01d803906de66c40dc8e531dda3a045fa80f7075a061c1ad88051dca20941aa51d994ee02642468c4325da22343ed8c1700d259bc8ec80ab132a266405094651cd60614cd88bf506b6524a8eccc1700d2003c00380751c61210e01a96fb00e9049e076814c810b29dc0428b03023204dc093884323b2310c29d92ed1102220c902925726fe056a8ecc84300d2305c0308127010a2c0c3658c2514ee04dc04c88ab187603e427888b301b60ea43f697fb2a0230c2455ca770132151409b81192e4648c41d480ed294e4d943fd87f32c22056c42c8c310156109c20191da9087049c53b8085160604dc08c86cb108630ec6128545013222acb919231075203b4a5393650ff6211c3f187f32c22056c0968859186202ac27d8427256a305c20191d8915729dc61280990a8a049c0428b03026e4edc621484394ee04dc08c80f909e204b43f19257337d049e53b8085160604dc08c86cb024e210c61d80f909e204b43f087e3240a495c0ad80c501b5210e22899c123ea310a093ca77026e046406780c902b61fec92b80db187667046218c25337a48c206dc54101f2053a042c6cb27a230ec06d8451010a0184032806900ce018c0678c1716da049c62686df0daa2eb462582fb0a124ba2093cc1708a2049c621854b3295049e2788a7701f2265c4c9846f2c7a150492b85f1029e4f8409c813b0b5e210a042c0db08a24f4461d8085024e301c4558c4d268e310c2a581790ae94d1e05e98b29157114436a8c4b11561e8e28381790aed049e9e88c3b09e202143658127189a1b7436a86d118961e8c621982f268e220a9fdc725245d1e8e53b80f90f4604ac9a387e28f4713c453b80f905c25cec62793470fc61e8c096534794ee03e492b97e68f47046c08b84cb0eba02ac53b89970fa623a4a3087a306e2035404a8091017a30c433298c6824f036c22893d1187629dc07c8541024e2fd496993fb24ae0bcc4418c4b2e724a6c621412781b64f4461d812711576704621412788a21b2cb9c8c4b0db6497c5d640db810a4f4461d88ab1886049c9a38c0714ee03e40558a7704d2025c06d94ada75e05329a3c0ab0d9605e49a38c17295a31342a5946324d6135c62586db175a0cfc3cc852f06be05c2a56ca7701f21b2c36f86d5175a312c17c87510bbe67629a3c17914ee03e4365850528c6309462680990dbe1b5406b8bad18961f4c17c925727225094cd441279156310c9e88c3b0d9601a40338c1716da14140938c072c42518c62686d5295a312a093c06300d24f4461d84f114ee03e42a086cb132e264c09399af0fc6495c2f899bb27c216bccdc412780d2305c031806500c222ac62193d1187613c453b80f90a82021405589971326132408b8127268e219443893e1075216bcbfd8c31086e10142058842a68f20dc3fb93473377053453b59af89e229dc07c854128924c6462582e1335e0ea49f0987390e23094a34c7f7272522ae9e88c3b09e229dc07c80850156265c4c9956d28d222342d787db30e6025c45559b9ab4604e40a859af80c201a403399af182d22ae06b88ab00ca01a403181390276210ac39ca7727a230ecab6888324ae03e49c953d1810a02acc3980bd188630c4c598489184a29dc976888d0fb6220c42a888110be0264202877b2ffa4f4406b83a90786305c030850107f161ce3659723246203b41d4808514ee66e40a69611017a30c2a31c17927dd05be0829512810b1b2c53b808502de48c407698011896518cbf3d9bb0299518ea318bf5028a5934603923101da1fc497b99c72891518eb919231008a152427f8a7728c6301c1799349189e5f9c626939b0ade54ec2288c2508f60264c1e8c30afcf0bcc53b813d246203b4b9183a90a8e5094a0a87f12c22018403495e718625f9c60b546389fe26544cc81792c564fbc8f98c4f189a0d2ca315801ae4648c402280ed0752152427f98010fe2584497b8c310ade11eca258c170ea201a4170812ab00329dc91880ed339d4ad61e183cb182e13ec95a56118fe6216453b8c250ef7151404c980082df02143658a771876123c2a080f902de301cb08851f0a96313461286d50132312c0a687ed0fe21fcc43588592842305c8ed8c310aa61164202842b0ef61f7409e987317e9675639294bab0e7309428f8a7701f202640a687f110d6508460b91db186211642839872ac23021461d816f180e1b2cb0899d5189561ceceb82e105de2db42788a7701f20d94a4984e5245e305c034811509ca04b43aa87e70bbe61caceac50714ee03e42b7845133aa0b84177875116da177c3068c1700d267669428c24b3ab141c53b80f933aa313ccec8c1700d2528c61259d98a0e15bc53b80f908f630946188099080a56a45fa814d33af29dc3f892f72632671e08a99c6ab5315542a0848f027a) (ReplayFast.packedGroup 6 0x16bc1ef8fd50b9a5ff6b6e9547aa8e17babf3d6cf1ea55bee35581f722e15b3e2e093b720566574094901cad57202c0c45639b3160094021805d034606e40f1965f044a40f481a96391fb217342f7889d107a026c1d7565f9fd63fa47f38fcd320a0f7c2e69984aa47548cb2f96b52d47171481682cf2c21597e2e294590dfe140c37b81ab034a0024b4985210a46597ccac82790ca9597e1a4834707024d5419b56118f1e5e6c32b5523a8b25844a9199592cbe5a5604b809b1571597e281965f096a230402394c32cdf07cc3a8565f8b82010cbdc81a7058e07dc3a85523ac22548ca2c5639a07a0f7c81a55238136033ca91854d314220642e3938b0ce601a46665611a8b20174c50854d019e548eb5a86550d5a40ea02ec04300ba548ccac85c12f72069c16381f72026409c39a902aaa47010c40c82cd0b7617040d181f32a210176021822500ba3fb440c82cd0b76068c7f481f32a331cd47f15511a08e544481e5501a09e410ca74c735203d52c6a588e5f0436396aa58c227043a3ed2a2cc0a5289339cc801821d1fdd4f462c98656a76f127c9cfc0971567026c55944a790320b3c9b78711321e129cb49537fa68e0294976536f859e57f29a3d347045608947ef53479fd608747fe52ed9cc239bc10f8e5e81b302bc09b809704d203643e887d3116a495cc2e52e9812e3b4295ac83110924bdc1f2c3e52641230ea8988c2a3d703e499c51d985ca57228a3c8c109693bce28192de9d8f334422d8cf08fff14ec09e8097276d066e40188ef0ffe218c057866103352266282847b2b12548a032c0651131219e43394209d03011cb4a4e6b8a8203e41a688d28afb1014ba740e1873e16bc1d7883b107e22ec370857d0d7e03843de4c4da54a46fa625c13702ba0de4265882d105e4a7c92b93a30f49310e29d80972d9d30ee07c93e09863153425986f70ce61e54022953a984b04541a59968982f0d449e14c07ab2a4b4a5d6c53b25a5219e433885f2a312db639294b89607152427f86ff2e4666b495f4801823204dc1a8880094ef508c3c1442d8fe61fdc42c88e30f061dfc28a842c932f587428c8702932b151c07b94b0932714bccb4485d8a061bfc05ac2f9278d0216a8282fe8007000c228808514ee02d446388cf25224b6494d8c43132631342a387810a32232c42e499394ee02d446792d92536310c46385f1000611440429739189613f41e1885da3ea30ea1e1c541315502d60018451010a29dc1e18c43016a301c42e8c3b0a8203e427898ab119621c443585190f3e23742d9878118965ce4626485d8786310c001881d88a247d22d9c2f3295e51221e1d9c1000502d60018451010a29dc05a83c3189502d60018451010a29dc27e91f5016a30ec299854b3156232c62683f390d61464a2c43c38f4647d4581929d18750eb607b82e5075a05343f8925725ee20bc09580d306f90eb606880cf05570df4038d39f0255000e0388c07006a29dc61280990006312c28382ab175a03dc172814d0fda1fc43f9925710be4bdc42c882f025601840348067182e2db43069293186210143bd83a907fa0f0cc1997fc8557000c6258a77184a026401a808505560eb461d84f131a60fca264c54b02650eb601a8003075a312a155c50714ee03b407c8c3b0a921bfc96f400394ee309404c8545006a02144ca8069182e000c5d682ab01da03e461d91f50fd65c1423d8c4d075230c442e877a855701c460382f314ee309404c8085029a1fc444792f7295e5a22001c99500d2305c031806500e2301c1798a77184a026401a8085132e264c07b9923029a30ec3f687f10fe647d442f881d25ee216423d82ab2d1230c42648117080a1decbfe85b3015a000a4cac071180e0bcc53b8c25013226545d680f717e926560388c0705e629dc6128099006a26545fad6a3025526561798a7701da03e461d84ff0a9247d491897050e0e0ef470f82c51c5515c6b55812a875b1bfcc00416f820e05ba05ac08514ee47d42ba8c3b02f24a74581407194ee02d45fa813d006a0214612809907ce30ec03884ff075a1fb43f987f7240a1f5c47180d70ae202ac581841128125394618834b189e22ae3428825ac7253a21d6ca770132151409e936526d2575c0768bad310e3132038ca77010a02d45fa813d184a0f9c61d80990a8a00d403880ed01ee2eb4c438c4d0ec2575c3fb88e324b901c601a8069182e141453b8085016a2fd409e8c2526ca1fdc471857116060eb4038457194ee518ca238c4c87cf03e42789146816b29dc04280b516064a7461d8137023200d4612809907ce305c27d806923d6152427f80ed32de5fbc6e343e794ee309404c8545016a2c0c01a83e7067654b462680a50caa191c618847b1de50f9e05a8b03184a29dc042929d187600d42a484ff07ce1044c048c3088230264a8087d126590f9e05a8b03075a29dc0338b6d00e203dc09883e680e3019c5b68061184a29dc042929d187600d44558099026e4d943f69501186211ec20897fb079601c405084ad1ca50f9e6128a77013204a40528ec2875b29dc61280990a8a021494e8c3b026e046401a80ab02b61fec3ff925710aa1f5c9b280d701da03dc03381292e0a2eb45b683a907ce0bdc8f198431d8d02d601a808514ee05e498084d728c631342a380b5187603e42789873094902d601a962b189e))))) (q (q (q (ReplayFast.packedGroup 6 0x37c0f0868b0b9655d2373d955205a008c1d9921505820ad416682950b5a009c45e9933200a60ec41d43b3800240b401199550b5a089431c86e70766068cb5381a51ce200140218db30b02390c45e883b101606240db8e5c8dcf0a5416682cf0582390c73881ad1cc5009e39a85791ba23d0435f80268af73f4c79d81ad1fb5079e78b8f031e1e06b639a8578822307343734023a05a000411299570222008c0148deb03ce37642e681b90b5a08940f981f526de378c4488ded035a1cd4aa341e7837216b4112821f1f6e377c9b781e7117207e48008fcf1fe61cd42e69547035904468168001044a087ccab81110af617343df8fb71cc23f3c01f81e503ce4dbc7f98ddf2002009c14a82a70536556c79f8dc91fe11efe08885cd0af640b4000822532ae37643df81f303c63f4c72e803f26de3f6c0138295054e0a6caad8f3b1fa237262c291bc8f7f655c08885cd0b96376a088c1b9205a16b40008225043e655c6ee8dc90f7e3edc73088b91f9e00fc44881e526de3fcc8008735330e17bc79f889d059a04423dfcddd1b9200041128e5f03c639743df8f0a9cbf655c6ee8dc91e1208f47d94ddd837207ac000822532ae06b47ea8ddd03c637ae0528e5a9bbb029472e4ddb9f6608fc7e34dd99bba376c0f18dd89bbb07b40fa8fb283d716b440681eb102137260dc86e70002089410f9957112222e40fa8e5b266e3c2245ccfb71cc23c3401c947e912337646d98dc90f7f00fca3f46e78b9a0f7c01485ad324e062432195568af300c42d688bd0dce659442086410af6227c2f440278e6a16b401481e1004e0ebc32386430dc222e42bc4027907e210445d889f0dc219042bc40019fca1efc7f180011fce16b4cab8fb50c720b041d9889103f207cc0fd8ddd268e3f7c7f4802725da3f846f548919fda0b040d19215034a001400480430072397c2c085850b763cf46ee84231fd240ac5ac81cd036e3f323dfc0011fce16b444883d532ae3ed47f78fe50f7e068c02180391e7a04a46ee4fef9fca06e40008fe70b5a22441ea99571f6a18e43df8fd50766662cb5381e31fda3fa46ee8fcd0e6a1734b2f85ef330e397c7f0c89d1e7a00fc0884fd58c724dfa45ec03124491efe3df82cd00623cf2000c89107aa655c7da85c7008e23040d581b9052a3f547f188bd1bba5bbc6f881e71fd23f7c7e685a30d2a17342f68fe511364dbc15a880b0f9a3fb47f086bf000122f67ea88bd1fc53f56cab8fb5008e171c0d582c11fc922f6b5a99571f6a171c45e4891b2ae3ed44488fd4917b20647f248919fde655c7da901b03ee3fa40f18fcd0b9a22442d181f3037218e47f28ddd07be00a41d48fe30f7e0ecc7f688bd0e6a010cb1c85ef1cbe2274088c83d02211efe16682cf1e7a3fb43df9224a0373fbccab8fb50c7223047f3901b1fd216eccc58d61034e656c72f8043059e108c79e8fed0f7e486a80dd9571f6a406c02181a3059a3f9280dc8911bba655c7da88c11fce0f7c01486391e7a406ccad8e5f0846641481380090f7e5b2c0d28fed0b0a2efc815c2a1051e3f8245ecf3d117a37723dfc2cf0f7d409e0d1936f0f7f1efc7f6501b91823f9c2d6803f2f26068c7f692251fca1efe15a82c11fc21efc7f14fef91223774cab8fb50c724d1c976803f1fca3fbc0d182cd05825f9a7f7d9571f6a18e49a392ed007e3f7c7f2936f1fda16ac4488ddd03723fbc40c82cd0b76171c7f48fe707be1a540888841113e37aca8c8578822300a41ef83b1093a044400b91ba9fdf655c7da88911bba3cf40138fd5a41a3f9a013d9571f6a18e49a392ed007e3f7c7f2936f1fda16ac0138841113e37ac45e4f458b76556a6f5c1b903ca07ec7e68fe90b9a0f7c34a85ec804f009ccab8fb50c724d1c976803f1fca4dbc7f685ab244a0f7c7f481fb1179224631c937f32ae3ed401c86392d4e37c40fa85c50b8e3fb47f38deb32b6397c15a82cd058222426f5c077013d1f1e0e085cd009e559a143c0df050d0eceb6595ff0b8a57f4aad803907664d1c3e381f32f220894bf348bd82523f8a1d9ce4325da36cc0f981291cc507ae41e887d075e190c2f641af893e40e2081c5cd035d01760f5805d28b20ecccac87c700725bbc0fa96a71be24dbc4608295059a0ad416085a1020608947f68fe711233cf47f08fe3093e1efc4484103a06a411c7a6900d2036544401681028f8f37ac1128ddc87670174a2c85c11be237ba081c49f0d7e037c3df86e3076622f404e87c7020537c601c8df080bb01740f5cfef04423f2a02ed4592a46540c02e872f03d6656481185c11e8a010caff81a7205606e40f181f70b5e3f54b5190269e8b548ca8181eb20466564a2c8f452d9e5bec094901283d707ac02e95232a065164b1c93b70b826574bfe87510d56662c0fb96eb067e1952bfec5c10f1e0b3c32b85930e214ede1128061276e1714cae9790a76f08947a69503206a4edc82341ebaa46540ca2c8fe503d658e6aff8819059a16842e0963883d707acbf3cfe32d6b04a479e41eb9fca548ca818fe7004a51640f9995d0582068c2c085bb0b8200147f48feb07be108cc9381eb1f995a8e2e683df2ff92ace24f8ab280bb5164b5a85c12a46540cb51805d20462064cae8f490252405ab7dc2c903e65a7202ed4592d6a5bec2e095232fce010c02e8819034e40ac81381b903c6) (ReplayFast.packedGroup 6 0x19cc501559d8746003400f801b002a2434339891aaaf74b2c90288811cd655eaac2c7250aba141c72f557da5961fec948924d05c255f4aa0973b0d96332ca23890eaafb04fc1a692ff25961fec94892570746244ca039425288e280cab1c0ed0fbf1b2c3ef5547aa8e558caa980f90a82301aabdd1c5122555d60348844aacf1c9496455638e4a548408a9547001a007c00d8015250604f4781c8cb1e06555e36582e12e75551eaa3898884e30bbc1384c07801a007c00d80151322301c9415553801a007c00d80152505551e39285030aba5d4c1d1867306de0c2c006801f2aa604241a195470961554e28187250dfe4914a5e92db096a502caa3c521205a05a43da55418746003400f97052e461bfc08452d1826e4b449df508f8ed6423aa9cc4f12fbd548eada86d52a82231a847c55f028a55ea700cf591c020a6414e908eaa431564283975283fb07f4c9854eb8e224e4286bc13729d654e2292c5270a4a139a3fcc1370a760e641a587f928113a6e74d82270442435a74dcead04363a6aa8cce7b1d2e088c76555118a765c32a6fc4fd05da15e2a6dc54d260a4b6c1d1859ea9ab153496d4fef82323fbaa60c33b0ca952fe2a5856ea5bb484c96e48bd80860b340d145a58b4a0f7c45e549b8a0e1d3aa4cd29b01ee5482a4ac5c531cd521e15a83212ea94f2e1268394a76f07e4bc340e180c603829d2c2f90df256729bfc4790ffd4ca60618db2a64b3aa473d821b1d2d21161e283ab080a61d44228436a62b04f4989c4fb0756026407c88b29ac335841d18672a61b60bc25e94609ac3140c6b05269a79649a2983c1cf21754b3e3309314a50b518c26b93008d335d9434c524b822a524a912c2f307c947362a591cd27ad40ce1b696e12065473626a93f4919f1d948e648cd81ee0aaa1f2c0690bc211dc98988cd119e18643f483e4a43703dc2a0999ea3d711ac1d594991c6137760348ddca3cf06f488e51df875644da8e8c3c3187616bcc6450b58ec642d288dd971237d430604c91bf23ce053285fc50731ad0586232816088231164208416186a20582260c661292a537c26088e882c319840cd80af02c142de31f8471264942d692587a6a1130bcc8f5507386a23722476c245073122b6a6084050cc223b445688eb0186526a434c0f910d1415e0868f529ddb11fc2bb4dc382321f02289c0a51cd114466e194831dd9133628884cd0a265512825cfe50ea137761728ddca06b0b9407e93bea05704dccdb93648b87141c99584810c0e4a8c2a4875109c2170a813c4fb260d408e1e299a4a03702bc22f83c50232536c9904e37813238da7fcd6932bf93fbe27d806929a909660098019017e09622e1c3f707fe170cabe474189da0eac22983c50e813fb61b098769fd3002cc5297b29fcf007c00681092f653f968fa92312e463f86022944a9faf474419b4fd586b20e6231bc5210c6d3ece7eb81d71f653f3e39385f50ead3f3616796ca9f6b1c9c3918fb49f8f3f1c88d90bf037642227e3cfc720e6070c82b4fc7837a073c85b4fb58d76554c35c4f5fa59e04b226fc27b325901562a684950ce61bdc259875124820e8c2dc8045314a137c39387232652167ca0080549e2f1be4ac24f0d806e52fa785c54d0a061bdc9864f0984f63d7a781d407259e4c62736c02932053986382939a9cbf005400f81212ea53976392850931e21d5a0e9d0c103a642d26f5c7252f1a558c3da4de987564a021ddc0450775377607e94a29bb7484c2574dd981ee58ca6e4c13709e263f26b0c6730dee1534362948691730cec43a489182ea05cc272852f2c5121d613d96268f7f006c00f814b2af51ef603680f9250916362c686148dcf02ac4554691ad3a5b2c3cb461f8a8263ca2bdc5452a5915e609b811926f10f6ebf486ba876704dc8ea41eba4ae501a0f3c17b2d0906b603493a52641037e24091f480ab484c3ca404ba63e0b0cc4340278b6a1a7c32840238b4e0f6c34883af316217a2000d9571f96008c81c804b004e000410f90030b8e20641128df1014a01546d9404b8c7200c6052995a804f008c0008225043e655c0138fbd20463fd40f988c0804f3f2c0138e6923be2302013c2c12ab648542e38ff880470004112821f32ae40b401180271f960b040188e611e8a3fea018c2c103e6662c90a8e6c804f655c7e58023000208940138031205a0004112821f0b76206402580559cc604a4721404b8b7620646b081f71fe604a479f403180460004112821f32aa00c46ef8db32e2637a2018d6ef004f02947364023b2ae3f2c01183df07aa00041128fd5014a36cc0fa8078804740b40008225043e655c01180271f6e398401f921526de0a5416682c120023cfc0d68ff2804f008c81680010c3e062ccaa83b3007e4854bc981a7052a0b3415a82c10b02009c99b81e700fa01542bd85cd009e012c7a8901d0062072c0f581b0809716b41cf804b006222f42bc883b0e6a1ef406f900480973d047a186bf0e6a17340e58874804f655481680230766485416082b5059a0a54bc9804b1bc6009c6f6404bb2aa40b401183b3242a0b0416682952f26012c088857a8097008ccaa83b32f2640b490a8295059a0ad4160804b1ea2009c7a1404b804665541d99793205a485414a82cd058208f40f3804b000201f411f823b00520ad42d6839f03161b9c807901d2096)) (q (ReplayFast.packedGroup 6 0x116c3988a1313c61184279989d1106495c48b853b2e1a4b4c241896e8e632604070897b015a10dc22a846708b61534be4830b07461cc44ef8a230aba1d943df88f12e9212c2478c2f301da579c9c447319302038422d84f508c215a44c080e108b6118444192570e6203b42a682f3309a2eb44834731910a15341d184b70d961c1417993df110a4bdc447854d0b66241c07b88f088b715341d189e1143e283c27c845b0ad2220c92b89150a765c34969896d090703b4a2b4467886e02b4500848312d6336c07097c91302154c1d18a2513c2283c50289f3078a123cab685352a2e0eac2338881110a469c398884910e6048c1f14a25886e02b4500848312d60384be4897d074617848d3897f07562622511c5950b1e283c4c08a1d0d0e19848db43e188c255b444288491106215429a84f3078a10141d583e11ffd25ae070899c88ab02b421b84548cc71b544c44455800603844c084551426278c512846131da40fa22ac663027a0384be48981090628046d591af13be17844f289db0ec21152331c0e12f92198a478c2f312d661344b146639302244c483819f08b6120c8d7443781c202b44bd89810746003400f8437133a198cb829723021222c616582d10ccb0bcc8b546638cc6000c4ce8665116217844f2908913b922c617988b11412501c9ea87f091630bcc84489dd244a01a498d84cb279a20c2332c19f1236243c17986d5251e332a331c003133a13f43b282f312fa11742f0826b11624c6a249c3a3001a007cb82972309231c14084443781c202b44bd8437144665cc50f443781c226744bd80ad086e0384be4800d002a27a42f0807500d238ca21bc34f04ea617a056c97b01c22604b67897d015a554a1cec7650f7d02b609e8553001a006c00a80a1015a0e744fb84050a8a10dc04c961d144a1fb43b087dd00ea01a4697439d815a003400d80a1074625fc21b84912e0a03b42a2813d073912462a28405027a154c04c961d0fda1fccb75885914120eac3bd44378ab20c2cab140adae9a02b421b997313fd10de2a2813d074658743f687f3253e2164b9b877b2e0e5c14076839d85e601a4a0a40ad801a006c050813d078a154c1d1839d002a23c44fb8a27080a114c2a280992c3a1d8c3f6885f0fba5f4c21b84910926351c6a286650cc601d405685ad00ca34baba6c97f0c7204f420284532e271514a6456eb8ec2352c3ee56cf92fa26044c8897f2aa613ccad29788ad6b02bc79a56a3a1fe44c410f919aad2701cc1fc565f81f23c1ab1cd7052bfe5c8ab13c56102fd50363c09291281958561d183a50a0a1204c56557d827e0464baf55638eca152c9f987be81c30384a90c9812367118c006801f003600543ff9282a0e313ac2334f59930216542c786890cc21a1c24491b290bb003400f8f5910ba04227adc0f913113d66392855d0746140c25885212c52397a700ce011eb20a6c14f8f5aa0cb1c94b0a4e9b9d3641c4832821d1cfd41fe83f991c9e0706dc12f4e538546401271bc3a3001a007c00d8015127a19ccba640e181c2264269bc2430f69214609f813d11e910260578e3681c3141c2048981001a007c00d801501c225ecaa0897f10a224f4486962b02f2518c09e8f031a6d21464c080e1081225ec4bf8405001a550400f810b0ab20c2c2a9801b091e14f4428817911ea028409e80f908b202649b28e530fda15ac3ee875b0f7d21464bf853d091e260407084050a0e154c006801f003600549f7885111ea5d3409e87610a361fdcb0e4851930210244bd897f001a550400f810b00360054941850727de58ac781853d091e10142a985950b0e04f407c851b10a21fdc43594212a42193c07c853d09e230ec09e815508463eb2a90ca03284a2792070c98101c254842a58779027e05642ac830b0f7e1d6caa3959d0a8a102aaa3c13f0a7a102aa90c5592a420564ac255218036007c0ac830b029604fc24b8f031c2214cc2055341923e2834511934113d127aeaa089ca8f931b2c956440b82325f92070c98101c204fc006801f003600544fd81192a8a550448587fb13d6151cc5340e1ae7211442a583a30ce61de409f81590ab21cbc18589810aa6003400f801b002a27ac08c848f09e255143df890b0ff61ff43ad8541253a03e492b85f125ee4da43e48c3b29ba04b4205802901c15286b9d86cb288d4746392986a9a6f154c20285452c3a026405087ed1a6e1f72781c7630ec228a2492c00d003e006c00a892488ab1154a50888131dd280e24095b29283152c3efc50727ad10264a089812aa61f7c09e840923a21d8c7818a03253614ec4419257180e054a8e8c3a3141a19cc5144c07911a20dc4408821027a0d3c18b821d06f1280e1d18a0288131cbc1ce89ab0ec6154ca0387ed0a82123c09e87dd0812495c41787f110d64a7c41084f1069e1e9c18d87a506ee199438e8a1b85ca47423efca1b1e06003400f801b002a4a0c1d18547180e26244c889ab01da0d3c3ef92949e0755044c44a1b801a007c00d801525061d8429f848f0aa604f4a0387ed0fba10144bf494186de0c2c3929547143623d409e957d128e558c441929b12825484aa081151e0624f2ab1c3a324ae4a44a039425288e558c49e557d91ea15741d1800d003e1d9433987bf127a042c2a5957b81f205fc7a94a1b87460d34abe95852af656749e18a039436) (q (ReplayFast.packedGroup 6 0x24de4ce89350a0e15bc2288981126e13c4057890b1286198448a8a032aea241a4a1c53d1302101408c893510a261bcc57813510a60584ba7891a926f003449a899d003e5504085801507c2006c05f8981015e597a432c4f10a821fec3fe85f125ee62acaab931882c315641d384970a965c5a0afc99d126a02b44c0800d003e006c00a897702be5dc449581611355057e0af95731355057e4bf8a0312fa0d44057948510ca200c47e813702bd066e232819a87c30f844c8899d126e554c006801f2a82042c1d1801b0006262450180f9014225fcb23897c926f2674aa080ad130216542c78689126e1a1c4d58661001a007c0858faf1eb623f249bd9d512ed24d61f08990926356fc418492ba83a2672491c75d0e050f864ce898112d60f844b6894713f614dca96891a8877216446f870287c30f8400a801b017e1584056898107460e9421d84850a12181c1fe8061126a02bc49587791c6e24dc23188f52ada22343ed8f2904c209a4132893112460cec1ac82fd072924d63bc8463126a24dc71b853709d623d42b28099111a1f6c06b4935874619cc3bc8463128655b449a888d12161f6cce14943ab3a10444f6493588c655b444687db01364cb221dc4632b6610ec0578f13097715840be443b8ef20e8c006801b126e38dc49a83ab0142541c47a43e19302118c2b080ad07460e942448a1308761de425d80af126e24ac4a189311c6e638c13a83e12ada252449a88870cc214241fb93952ad112ee2b08489002a006c05f89df130110ee50985610912005400d80bf1302118c05685950b0e193c4de89e50e4a1dc425d8f330876250c4f9853729f110ee2318a1f296a10ec1a597fe943f24dc31f89468977118c05789371286251c498952504ea196c25d945c93cb161c2ca864f0ac2122400a801b017e260423189e5143e50d479a80af128526f62c385950c9e26c44e2892b137a02bc31f8f32942715842448015003602fc4c08463015a284cb5a892a942715842448015003602fc4c0846324da277c05789431eb225224efc4631e6925ae4ce898113be21445098a2312d628a43b5814506b60cec1988599003e161cbfa973d051d28a62318a2913f6288433084bb247925ae42889df12d6268a513c339318125ae1ad814512d528960c2974a9447003400d80a10ac2007c00a897f250602640c28e72943f28a47ac8a20942767544284a018c1a01ca4f2c9f31eb227fa4efc98112db14e4231896d287925be07c814c92db220c42a857d12fd25ae2cc801f0ed60cecac38955851e0cc24a9c27b1fa9214605689768f5f1d74c5c44c1a616220a241c0691b8d116e0a2964c815b25ac056955281c314ec9c040ad930202b407084610ffd0e762ae87ae81c3120c00140ad9322120c00180ad06162604006801f00360054070839d121a124c48d876108b658ac42888f51216150c205445b923615242ac8497003e006c48f8e11029605e4a76890a873b260405680e1090616542c7839d0d0e116c50687190cc24dcc82681791279116e22d849313450e7622d8981015a038418583a3001a007c00d80152c560e744a38a092e0a5c8c08482d1017e577222dc0e107462624b82972301da1b2c22d40e1893a1664070858709821de438486d509065ba43bc85950b0e242c32792f48983003424e801f0216120c05680e1130225bc26080f91302006c00a87bf2c56251c05f80af1e0d1efe4c085950b1e1a1c51486611f5d130609e800d093a007c0858483015a038418589810b2a163c1ce868709821efc282946312a624da3dfd7c901f23e9c7d785e10cc227a2260c30b073a12744b6840508ae13043df9340873b152c2ac962b07391efe2a5855906161414a3187bf12aa1d6caa3496f92da1564185891b0a96242c4b7850528c6214447a87bf0eb6102a4b7c3a32f92067e483819f235525b629e8541121513062a987630981120ea90848292ab0e744a447afb2920e7221bc54d0746003421b448393222224006801500ea006c0508483015a0c2c4aa896d02f223d449a9315127a09ec3d7496d801a005403a83a3003e006cb42810b12da241c48683ab00d2379a4b6c96d250e27724b6c0f92c65255649b89db02f25f12241c0ad0ab20c2c4c08159027e222424187af12aa1efc299854b12de046409f952d2cc2241a4aac75b12da1d9409f895512df242c4fd934b13d925b64a98955aa8e243c4ee80690821254e485937513fd1ebe00d801f029615641d183a7092e0e9400a84ff2e0a5c8c2a48fe709260b2c1688e11072a04843d745e792a617842f3895492a727842f1895291631b544f2448384f602b21bdc27506f502b64b580ad1302120c8d9800d003e006c00a88b1250523c636a940c916322c44c480df132122c609e934b13464fdc4c84889874600341d280150a0a585424096928e6309bc444448392d625ec24180032aa61246179940727a64c6a241d52112d625ec0708483121e244c48583a32e465c1448a85950b32161c249891b0c9e1c2c31f82cb05a20bcc8b24483931254844b5897b01c22604006801b090612445078465091227c405080991de912461d185990b0e5c14b9188b10e15120e056800d0a020e8c2a684378962007c21b4467ab2a501a22dc547284a11563fb88e3255910de24892da815b03844c083a3015a10dc22a84670a9a) (ReplayFast.packedGroup 6 0x40ec34690488e6f2c9c59086d5164912ee09e853b25362204441920524ae4b2c0a984bb15fd198e34299a28bcf0dac34280bd104912ee2f38c410cc6000c1b5929b111a20dc25d98ed2535198e94d853b1106179c620888d106e4a449f99567187e30f43b0878305e608ac1be45e78ec6301a25dd31b187e0bccc6c430fa7862bfa06cc541012a03fc0a740ad930202b406c95531346151ca96897e82bf117ca6e40d981b202b40ac815f1302006c00a80bf061e12ec2bd89f08977025c09b84f50a76118cb61430f9216003400d80a3015e026c720410fb2e25e2206cc0ad02b2214408793f70ed6152c06c89810036005405f830f1206242c19d92ef08b21e6c24986cb0c72417a187d6d7012e02bc72040d9815a05644c0836f061e554c258845101b112c62a5839382f615d2187c0ad13020c3c4c889ab06a20e4c28798da8727057c4c080ad061e26444d5835109ea50ca187c8512776043e08780ad02b2260400d8015017e02bc78c42bf89aa4e0a087c0ad1302043c4cc88fd08ca0362087c97b015a056425d85950b1e21441ae868706761dac05682bf021e28742a5891f0f32124c365929d14190afe507854b0f32124c48a86cb253a2812087c8511302198419d919c815b02b44bb810f0bce057c492830f0726135c0a281610e5e12c4b15835b2c9a0afc331800d003e042c48d8a21141203e43df46638006003400f801b002a26ac941886913110afe1d19723057e24da258c4b112f5179e0af8925061e0e4c258872f1112179cb4284df10ea0ce4aaa45e7801a005403a801b014227244819287138d12c60af8925028a05842f384b08bd71ab42bb45e7924a0c3c27294ba872713940a2816102d20e4ca5c84b1934626ac17984fd0746003400f801b002a4a0c84483e12fc22622187c925028a05840af8587061e58ac1b487712926475cab9825129e25c9c2f5833706920ab44bd82f322fd0c3e492830f07264c044bd439382f225ea187c15f0e5e24942af97cb09fe14140a28161061e15b44d18925028a05842cc815f0e5e161c38489810726117c4ee9089120d0e4e33191b4861f4bac492410f9322249451188510e6e0e4c087801506b605140af858f0962250c19c830f036e251a258c935021f1cdc08783938ac2057c39789810b1e161c13b827b0c2a179c2458463235d043e487835b028a057c39783a3001a006c04f810f2926135c49b833907263aec169852126a25bd415e84b485a74b6c16984b0872716542c38656821f243c39b800d002a043c03a835b028a057c397801b0b0e027c4a482490726251c19c838d0356080a4a4c3a312960ce4b39832d1292580a4a5c3a3001a166400f97cd051e042419b8521096d252615d82bd096d0e4e487873702be1cbc0068599003e161c1248393128e04c417b97cd051e06acaf94947801a005403a872f0b1e161c4a3439386b60e52087c35b02be1cbc1d193012ca2135c087890f126e0ce415f84b525b64d44b3982b132d9043e1ad96510e6e043c847833b2ce608dc1cb410f802a003403a856102be1cbc4c0858f0b0e043c13b827b047a18544a785e70916118c0d38e2e821f003400a80750e5e163c2c3810f06720e4cb1081b7128f18544a781a71115043e2cc872f0b0e1c2427a800d003e0a3caaa8971021e06ac7008969125623e24a1c599003e252239bc73710a20d6c0a2815f0e5e166400f8943128e25264b8876b067625524a3c90f0a0224da4a1c7370d960e8c006801f003600544a385011285251e4c0846311fa214439b929b1106215429d86cb02be251c4c486d51345251e19c897f1302101404c945108551cde428815f0e5e24d448785010e6e24da15fc3390746007c4a384b1057e0b2ccb6832c928f59cc9a8823724560e4a39bc15f121e14041ad814509ea157c4c083a3128e1cdc25885330ace220c42a89a312fe118c2be473786721cbc07682bf05960b4c19887712f96045447e84f52536236c44289ab05ea223c97b8719129e04b439b827700c24bea4a3c5010746003400f801b002a250e25a80ed250643044bf49378746003400f81092f9a12d249ac98902be13d447e892b81f251ba487c54d211d1ef605587bc916322c44ee47bd84d264e235dc369028a49bc27299688813118c62143e18e324d64a0d415f87c224940af885108121aec49589d68d771024428899d24da26aa204c935133a2604487854b1286251c2b584090b0e16543279727236110264ce8851121e24dc4a38949081224d42a4856b1302250c2a5956f001a007c08585950b32161c19c838f0cae06ac388828f0d76380434085df11f225944b189690f7a252a4a4c599003e0be41c3838d051e4d424a3c935001a006c050801507c202fc204899d126e21442c7947d090e251c1ac895304f60bf40db825c928f260400680150d4e01d4af24409926a243c2ca899d14061e842c7868707c22604006801b002a02fc05089471292198448a840913e525260578f14928f141c1d1800d074a00542b589469287141c1d1800d074a00542288943128f0fdc50083f89287116422f89da926f24d448785491302057c057801507c2006c05f8935133a0e8c49b8a03138e5c2479849378f4226042ca858f139e1a1c3308f36921f267449a83e11302006c00a80bf2a8224dc057890f001a006c050906f13d9)))) (q (q (ReplayFast.packedGroup 6 0xdbc1a18d1b05e61cbc7254d1b9a361dc43b6828d010a1d941b783431c22453c71b836b2f1a462c13a9131173e0c3411c90fe9c6f14848fb836f02f5384628385211c22559c0014e1186de4f5a68dc085175d32260bf902c810b1d943b8836f068602148c5836f1c6e268e1b5817a8baf05a48a7916b05323e6a0b4c7250eda1dbc29385210aba0434c5285031cea490437d859f0eae175c6f581692c012616386919e926b384486448d9958e346ccc18c888e9713fc91945798dae1b7c61e4085810a1d943b8836f06860c0cc70916a810b268c1a5874b0eb615e472980852a7229ca042c54726d21fdc47189350a8e1c941b7875b1312261417280852aee1b2c46c80029ca73a0c2a393690fee238c49a8e529d0729d4ba08a729ca712ec61c457986961d2c2bc8e530a42140c4c992df06de268c297967501c665a451699831601394e3b2877106de0d0c3b6828d0e96394c0c988fb314a03dc7c1830d1ed1394e37d85211ca639d600f800d07460424b874e5386961db495c978c93274b7c96d8971074616e4c528dea91b3236498d474b93461d943b8836f06861d6c17289930e96140c27f8bf726da2fca3a5ca6901ee04345f88f8b0dbe0c0c3a58f9893271dc44d1834b0af22bd43ad89932a722fc24c9c7710eca0dbc1a189930ee225d44bb876d0ede394c37d92b72f19394e172836f1c970c0c8b549938ee21d941b7834313460b944ba8977132602145fb83030dae45a2042c76d0ede5c0c0428970932714841b7967525be038c4c9457985ca15e44d14e338a8e1d6c290925725220544a0187808fbf4ae43dc45798ee20d34534815906de14842bc94df09ee66643ef8bf29347268c1b7817b1c6d38be3b28b0693470dac3b8876d1c5e1d941b783430ede14bc72589a11346394c18182ff2a0a39d47198c469ceb1d944d189a1027a25c4bc686cb11964aec61f4e5385ca45aa719c36f0ac238cccb44e4b8ee21d945fc4e378ee21d94c134e33822a0b949bb4e2f8eca29ea708c1d920a937ce13580029bcf18fcb98961a9b570d94a8a4d478ec60d3c6a2c377252e549c41a4d2f821a54d266dc2fb1be512661f79482892f064c24c84970c564f02665c1fb325d0f0601d83c093db16a40e085cd0bd9229e357856e90570f7c4f6451d8a3a133cac644d1899e13420d8c8a70f8606c2335c5d12db220ac3354c3b843e3a6440c8e46980f44b4755822521a92eeec2d9715043a43c25d6d85b223d2e6e5cd8227045608748334b9b97263a0c10d8ea09727087c1148e7496f357fc168863096bf0a94ccb4b2589da4cea2f9c46b0be528a651491b1083e3bf2514c41d08463bd2511d0f522fe08947684a21a286550c7ae82a51f3105262a58148943f039c0854569b1ca15a250ed325143a41b410e9060943b089c11090d2942752c45dd4a0f8daa6012504c26d33910ec61ef83b0940b1a9cb1b48d586a22352500c4e532c527b60149926925713ac49543eb8a860faa4f2c5471e450e761ae839c93bf0564b1347418a7a1d020afc4fb02bd22461b1889093bb13c461d49d789fe65ba4dec53720e126664b69486930305e494249718e4a526a143c2a1050d009e3128026878713c41e1496d856a641a4b5c53b327920e63bc883892d300e49db4965811a600a4b1c0ad2719255627c930e873f0e7cad1494f88ca53f24a5c26d2ff125262a997d2928f150cc5e494388e248f249bc4712f7924d629f956a924b1524bf748df859a010c08445158a8a237c28b851530cd237e2a280990856532442c851911be1e0a48fd2d92ba5222619f8bb290eb3f348a347bf80860b1c0d140e985720c8c074920a8e5b0a7415090aa83bb54f48a04049809207740dc87bf014a1cb23dfc2c102d91cb60ee837f09ba086431580491fba0e2c7e581bb1ffa1c3e1168eb683bb0774c96454fa11a08ac73d41dda4120e0411c84dd043209ec11b862b2c125db42a741d383a61c3c84581c3039641d20e9c1dd03a6073c0eb90b883bb414c82881dd20b11c3e0dd81c123cd1a3607e8a728c2b18ac91a457dad523d822a7c4890d1a000a26ec193000e006c04391f282db06940d18583000e0862024c35f2ca621d41288087017a02e411b82191b0218ac0b6804909ba0a541a344dd86be21d411b816d05d704c41cc404985d601221e7ce4d1cae0a6c7254049873258842a68049079e121435b43cf8092122466480a5123d0baeb43839882db21d404382190c560d7c11b825102da162c2c196530732137417c83cf0c220bac00144dd8b06069426e926b068d1376b4285930b16160c38784dd079f58641e786b289bb18441758b9b172a2d7c36d98a30f7d0fae22c857c85d70bac1f5868f0d2640f21f5cffd0d163fea0b6c875010e086431585930b16160c1af80bd323e08dc128920902da0fac244868c87d72e5c5c9888882db4e5c05e80b907321adc359855f07d6135c26e816d0a621cb430a830507da0cfc16284b50a9d1cb6303848487d702b42af81710a520fac3a687450e924e321f5c6150e5a0faa48fd1391dea08ac8d8487586be157c0b981750a4614a4297832f2d6e097413b827b2c12029443a488994a22e5c3ff8b7890eb4824271844f09121a345288b97171a2e4c9f24869853a394a428c37f2ca51efe79f8fb7053a0aa41518ff1200248ac7f9468da09a) (q (ReplayFast.packedGroup 6 0x559405640e3990e038c21a84430882184c09b87250d12151c3b6876f0ee214ac29385210aba175c28189551c6613042cf87fb110639742e993c92ede3194a1e45d7821a5892260c61301c640b41bf978d0d123382071c43508861104ac88613026e1a242a385d72f1a13041c683912262158c28180e31c661d2444191970d2e50f22b1c10d28d9130639285470ee2157472e85d318ce13042b145d78eda1dc41c38383051a175a643c4350c26110422181370d12151c3b880f711a622841a587f12f1a21aca678c868887110c66b877117e5321e6438ce1a576038a66bc9290ee258ac57a4c8387060e34b8149558a4a1bec3a741698a4205a48fb4443810a110c6414929810a320a221c4350c261c943b8892906c6110c973962f022a25d44bb955f05c25722221c613086a11043b8875b0a42335c36586df0886629477989b4888711043ad84350c26335c36583632f1a1584344852f01c6043407b84791f3625547d0838d08864e440bb4cd78a8e1e0448fc91f11c124a63b88929088210d430986890a8e1d6c07b949925121b2c0718b0e8c2702143098c838ee22fa2309c61313a71dc45cf4613888210d4309885d8a8e1d6c42e89938dae1e0447088dd0fd2223c07b95e290bb1dc42958c8f01ee58ac58a8137023222843f687f1240a4bdc0ad80ab015e409c64091db18d9184e3b8899317ed1756c5c8564886b021421a8a6a81c71c9429385210aba2174281924125be4b6c3a7967505fa0114c78852501c617543094955815a3e6c7a98fa1071a384221ac4350e4a55941b0978d12aa110452b875b2a71255653988fb0023140c34180ad0e4a1db429785210aba4ae48f8801125bd10d652b89d3190610d4b158a74886b274c53a8765086a1c34641844112aa0bb436b8c97a916467a4aac441086a1d6ca9c8ac891a31a1444c443594f210d451647e7a2da0e348c5443585da13f422086d723ea114429087650eda1d2c07687710a564efc3f087e70f3e481430c88d1086a630cb7880ab192e02bc4aa8a8523b62a0264bca8b015e60fc5424435869614843b2876d0e9603b417684fd277e1f8408c84410dae47d4228877126be1c543dc843529f61a14542443599060d2c08c85210eca1db43a580ed08821b5c176935f0e2a1ee432d84c709fa4efc3f192910fc2217c8fa845126a6142c21a956514e1320e0428a6a977303f454c49d394ae110453c89938dae60c24a4c3632ca658bcb3a494585da03f436d8f908f5b61c429286b288831d942208a7a8a4b16e42db92da88831eb429284411a36251429d80f70eca0d2c4698b06928b1d94bc68ce10eca1dc429d80f72536236c441811924ae4da458b47ad8eca1eb462389450882149468d80f712925e341c3838302d23e6a4a4c0f70eca314427e82ed06c238bc09b8119277e1f84902815b01562094aa28c34928b11042928d1b0eca14848fb96850ae60434386955509aa13a43dc834b19c203dc1d999951f21149604285252c56346c74187650ee214ecb1e925726d22fe23d8d6572291174e29785210a0649043ab85d323e11eb604285258eca302a220c7ad0cb6346c04287650ee203dc71b844118c23244b158b1702325594bb98c83192e149464c8e5333121f82292c7650ee2320cb158b170a42141c2b78451205631da220ce371d06346c0428bb909fe47d43d8894501ee1eb43b289490a8a4da43f892f70882345c27e82ed196a4efcb158b3a888311ec2208525022a394c8138ce492931a1467749458eca335c32d8d1b010a1d6c4a48cad2c5625145994949827a15144a487ed26d1251608c813d315e61bc3f6850b26d100462c085270a4259d496d801101c60ed4a9b47b1977247d427f87b10eda1d942908e7513261bec33e8945186919f623d8fe90cf925162188bb92d0a346c4e9962b0a421ec427f89930df639d407b876d0eca4ae400981910032064cc528945017e02bc12a838f1e09274e29087b109fe264c73a80850eca274c95d4bb9821a335c68d80f7010a1d943b885211e0e3c4c8fb8573177258bc6794f138a421dc43b28d1b0f62335c783810d027a03dc0428f1313a6275465e8bb92e06150446582e10d9650544b8806931e23292789c56d027a1eb43b2962b19e630fcb1587650aba4ecc46587f10d96212497b89711cbe26842ef98f118365e049844cf3827a03dc32d87650eb63c4c78a847b1e32342c5a0902b19e53c662a084f126b64ecc68b8d0112921fb278ac13d19ba58fc6724f13827a13ec7898b4126b62d42789c13d01ee04640af90270fc6495c9d996449e0f043407b85750ade3e542838343071a3e34670c2ed18a1335e71b87650a42114433c8cd71d0615bc282846508be33825dcc70d17713a0e3b28c4699af19e471b876519ae1a146884e5385da5a2266bc4511a3603dc04287650ee214848fa856f0a0e043438684d309d214145dc8451027a03dc3b2852b2c56335c22480ab1ca62d3423b8b2a9ca704640ad87fb0ffa495c97b814d019e04b266bcd1308ee335a5dcc34317723e6271bce371a35392e29d96ac9c6f1a143b28e3708c611bc6774e378eca1dc4a888bf89a371d945d840858eca021468d8bb09c2339742454d1b9a361dc4042836f0a5e2e7c5d58a57253604f44408883240a495c96580e115ce2ea41b5996909ae38ca68dc7710eca) (ReplayFast.packedGroup 6 0x38e3ad8441086a11cc2b183b50bce038c9b6845481c711cc21a844101c6660c008856318890ed6008856308e6038c21a8441076a660c6228455a9be2c021dac0ad08aa0ed43b8876d051a1d94008968308e6164404283610a421c443dc85c10b7e135449a92db02190ed622a852f010a02b4008856308e616441b084c1086a1104071876d0eca1dc4290828d0e221ee426a84e502e20ed4919870d2aaa0d1c2bc8b74876b04f42a3852101da04340a887f711c64ab4365848925b6171c1da95f319920e348b982a5214915e6086952f0c82236222ac08508aa26d412880e306c21db43b8828d10bd1156297808506c21d943b891cf02ee0d1c26b87710eda0a442c880ad257200442398085086a1104071813d0a8e1d942908579246659d407686cb08a915e61b0810d0e1a55548a683950b8e16ec11c82772d4e584c09e807911422e1c7108e09061a385a008c08506c2164439295652f1a00442b18473086a110407180f7027a151c0a887f110d6533ccc18c388ac711cc2c8808506c210d4b1585790e4a5e3467095650022158a2bcc0852c5611cc1b084350882038c09e85470ef61a144128899015615e407681510fda1fc43fb920525ee238c9a995e102b6409c594477b810a16441b084c1086a1104071813d0a8e02b4388877b01da04348fa81510fee238c3e49723076a121a3bdc0852c5611cc21a844101c615e63b687650a421d2c2bc44738b2202141b084350882038c09e854708e61c94bc6956500221decb1589d305c20bf45d487df15ba03e4adb47df827a2e9cb1a88652a891dee2c8808508e61c94ab280ad06c25e3434192e5002213040718435088204f43bd8be124b22f623bdc10d0eb604f42a387df02a21dec3fb86cb30551f7e07c8bd117ae118427b86410ad11dee7cd8f5302a20e341c792570ea23e4c7bf88830b76181494d8f61039e2d72239c441086a038c04284730ef603e45d447118eda1dbc388477b8ef6565c66b477b8eca58ac4948bdb15de576494e4473810a1304071843508821db43b2852108e62ebc27e877b17c258ac3a58aed01da5d9cc36477b88e610d422080e30eda1d942908ba52c3623843fa942501da1d2c5d54711a6661f7a239c4c1086a110407180030a8e4a6c4419291027a495ca1280ed255a221497b8849097214042908baf08e62e8a2c8c95b086a110407199830882038c04298a5086a0d8438881930b1206543b687650a4203dc2c8870b0e961dec36b8a108b230214c5287110a421c94281970f2aca33cc3ab898d003a164400985270a421574b15856f02420fb4a9b4cf3810a62941b087110a42140c3929565032600640c88013131a58ac2b980bf07220952388c18f0b1206543b687650a421c44700914d2aaa0e348fb898c99c314848fb8383071a274a66bcbe32dd22f5a239c47331ee6132643c30d22012ddecc090a1052e45425bad72922952bf609e8547303a511a4f5ca212f6e41fa4e9c5070aba1c9472f9702932b01e45c38e2a92ab13fcb3a485fa3165b4c8a744c192aa021442f83630eca1dc413d84c12aaa0d1c1ca49498322064c12b44c1810a217c96484d50bce02b413d89550eca130249ad14d1c0255541c68948914313c443f485f810a63a407184350882217c086893490bf1db421a80e3027a11043b2852111424cacc1f874b01da50943f6920510be58d457398bf02b5217ea1287f310b2217c57e83eb15f5217ea1287ed10be4814a6f8119186647a460c48a1936a021421a80e3027a11044e980f7132a537c4508c450fda1fc427b920525ee09eccd549d395ce04f45d584b925fe135496349b58eca1dc41a34995960a265458044c18a425a442604955b1d2021249ac579175e24a609e934b175115e63b28929027a537c61e8579119524a63869555332a03dc7c882ed1609217675f8ee9061a3a8a3bdcf9d1eda0c347c3474981ee0ba4adb4697a1220a64842461388da4794b0d43cd827a58745ff4169926a37fa042c085174202140b48c05088210d4cc180e282d3184c21a844101c604f445087f711c652840428613088210d4071813d11421fc443594cf13d61a5c07b85070e4a151c293855d05c250540b484e712f24b941e6806917f905a617080850c26110421a80e3027a148445087f110d6533c283856f022a4de427d8bfd08f62ffc600816918051a5e21a861301ee148428387250eca1dc41a18955021a3e6a25cce332c7905a621a844101c604f4b0e87f310b21fc497b87ed01321484283872512aa15bc22885470eda1d943ad85530ef660f420283a9321e1f740768169097258b233ec0072921184e30984350882038c0428c090a8e4d4c47087f526d1184e0428ba088ab11540a840e381c624a2221c06917e9038e22180e30005110ec7484428baf140c4aa45d38dbe4a72221c443088210d442e89d289831dbc29083610cf21eb4b2e444393a611043b8875b26da63a45fb40e393a624a421a84430882433c3b88441086a184c39284430a42038c283856f08a213040ac958506965c0cbc682fd06965c0c1708435026e11042a380f702322284a0a960f0fda141c290856f08a21c943b6877100ce53ec5bb8b7512aa19f2260c13711421fb4a7d95651365038e3098435088604dc22085470ee2038c4db9591136a140c71988832ba5038e309872501c6))) (q (ReplayFast.packedGroup 6 0x5e45d580970a763e9a69ec763027a025c69e8bab02f24dd45734d3d8a7667340a947e786a6187a074c7e701d202946b9822701d20e3c1c1833b1d3635047568d431ea903a63f380e915de0cec19f80a717662e9e5cf835315ce05e45d5826d0ffe000c2318475174e47745d14d1b8436087c8544c818436089c7524bd99f6241ea3f3c38f1b0e2f643f3878f0f2603a41c7833f1b1241ec86f82211d6e367c7d94bd98fce1e343c9838f06763eba3f3c38f227e0e3c052870f1f311bd668d86f5045a417237ace7704463a4a074c6f506760cfc96b80e88deb320437a838f071a0e0c34b87e72d3636546cb8bd90f26367a3f3cc872142321c14b87e6991f323c6b48d3c99030cfc19d838d1ed2320434bd9450d2e3d82640c33b067e0e347b48c810f1e1e2c3c8838f021a12546bb946706760cfc1c68f6919021e3c7cf878f071e5a826bbcf691afe35a66b482291b1e0a5c6cc4d699b0a0a5c6c14c8facf6323c6bb822b1ad1323e14b822d1b1d3206700810d0cfa1534217991f0f29229609e99b28deb029c37a80f7114a3d5c2a6838d06760cfc02a8fa1191e2c5409b81192d8a05343f687f1240a4bdcaa290271902602c63648a59eae0e3419d833f02f2015437a8fa1191d1bd619f838d0676025c7da80ed1b3a1bd415182991d0e22948424fb5ab2a05327d0c2ed1b393d5e19d8f5702022fc27abc33f021a0e341c78f569f3f0e3c19d833f1f4264a414b96a49eaf3dfc37a8f610f1e08a47d64e7f867e0cec5cf4d759aea39fc7b9829d221d39fe15182971ee135d683693311ead35ce1c18d751ae60e3c19d8e7f1d363d547cf4fb3a42e5be40ee8ba89f63437c1108eb69f5f361c6c480a89eb31c3c89f4ead9eb23ab27d3d5d102a53e46003969e9f0f020c8dd4d6b853635aa7aece8720f608748344d9f8f1a519a6cec38f071a0cec6ce9091224a367c10d8f9121ea3d563c9878d015135f601b810881d30e341c78f550f1e03a46be8097014d35f672296a105463e4475448a59e2a482a074c33f06763d543c78fa1071e0e340748297054635f44528083013e00249058f889afb083c10d8f5c81d30cec7aa87910f161e3c7d0838f071a35f47c38f61215235fc14c821f2d4a41a407497ac9f430e3c1c68f9122493d561c686f48f6308ac84646f59f621bd415282a71ec11bd67c982a921210c462c1858528760862053c6f51eaa0cec19f92d7014e12cc5348a57062229ca053c33f06761bd41458009002e3da432c838f071a295c53c80a705da287237ac38f071a0cfc3d8878f14ae23ec47e8fa104ca09b452180030dd229e417686f49f3f089c115909e992f16ec40c47b1867e0cec1c6838f1eaa3e7c7d087b10706295c8d287e7053645423d8ca5706a628b40bc8a7504ca09b452180030d0229e41769253192e1ec47c58a73054215347c993050cfa08627d0d6c114ad3e7e19d8a689f3b029476846f5ad8245fc7c8822b1f1a3b42374c6e90dea1824c6f4f99871e41ea7c8d17f045242427c6c5c52ab53e2eb6090f50436087c10e909122fe55747684f838072068a7b4c28d0516164c00b82189ebb3d741518f6304463de27aed71b21a53d565778a7c914b3dac7b182291ea90c467b4849d067e04343b1838f071a0e0c07e8f9f1f263dfc1a98f8314ea47144528881054a0a6c4108f611f123d741888f6f321a25b42c281aa9f0f3dfcb6082a3054e41ec90391409ed3127419f810d0ec60e3c1c68f689f071274086876302f228b47b4c1010a8204f47c98f7f25a61fb43f8882110d60f0c7aec2a505363d8418c821d043e3964aae8fac9bf337e4114822b1b6937e66fc82271b893d6e13080d3018e38fa7accee7045239fa79bc2612d4208a41138efc9e6b41241c7913e9e670b24b654f318d061caca924f199e323ecc7e94f199e3240640de8fc29e3307040e58fba857f0afc9f74f15802e42c23fac8e10fea05322dbc5b707f906a602197b70b0a06a2789d6531e0f0a2cb5840118e4a00443da4f05852a04c403c4ee98ed60cf4a4e46c985121b220a7c53b026e1f843f192f7240a495c442815b029e03142b24e8382324a6ca389529110a0304ac14e7595be290c5b08761026e61a45b34e538e4a038caa74e3788e218fc220461d8ebe18743c14e3388de55b4080888324ae4e4a717c883237d38462a398189a372e6c83b90db04423aca679c53f0eba0bcc38c941099c302643fa885b294a587266bc379105a20d4664d29f25b24c325f0c54708e2026431f84412c392f667609085044243a25bacc45238a30f25b7c297053642aa5aec38102ad287e0868a1f05ad2bbe1c1815695bb4d1c9764a77aa3208941169060897f136c25f4089811205da4e9c9d314ee445c14b907894ef0a9414d906a94233a9c14d8eb493a7448c836829f221d26d62848725285d24d636d88a492531a0413e8fb50ead236617e95050ea122862a3945e90cb5c8c93f92308fbf11fca3e47c982024ecc3bdd1ed284118461c6900287c713ec42492f729960f8a2d6c5ad005a0eba2dccb6305e62dba2c8d2a30a120bfc162874e89cf1604b7643e98dd21b221dfc5b907d2139c3078503077d15e60008e6f1fd608847e245638b7607dc30844c1815a599434344738b82206222ac53b32760532220c5170a3229dc2154435a66e38aa1dac13d2eb5) (q (ReplayFast.packedGroup 6 0x542a7d3c1c303a53e866209271187d2326bcc81370a7623247cfd84100053e6622780ac9eaf0d2c7ab81509ee70bbc9c24d2197ba348407b82ed1f253db627284d705f618243aa4f3d8e4a5e343da86830cfe1db479e4f67b16a000a271c4e329253d969bd851931693d5e09a99689e9f14ec0018aff187a4f0c38c834b2f465e9c9f68b689e8f4bcc28f852107a24acc364859e9e7b4acc46c4065a89a019408d85da9e331dc47514eb384da025c7594f13871e39ba494c60912513c1e33d88989d4705142af8369297612fc8eb4e9986de1aea43cc5df12e11e9e3ae99770a7213dc94a982f25422204441888d0e3a1c7c94f9291106e1e9c79183770b56186c43c4e93a92e0bcc9cc88ee887710ec1f54e7f80d24ad41be4e77827a1d84c344e49a642337a70ec54b0ae9377e4b285309b3f01a417293a701b936769ae8df49b3300fcc974bb981ee2ee26cbce2b213a07648cb4d959dc2466c11290fe9b13496c3cb4d87844a38726c2c2e516c5360e7b991230542443a6bfc609060529de53b90f12a32088484643358a460cd26bbd09b225e089c76f4b5f849e418a3f7c7ef1ae608a45af47ef852e0a6c3f74b6f96de452484282a522b935ce73c906b045642022c6c5850b192dbe5b79091053e46026b4c64d0ce64bcc02294312a75214677d82a11d7907c63b5833483b744c40e7c85121fd070e0e181cf03e2076c89281bb2189076e0de93068387424483d81db038637ec0f8905a839f35a470f81cf1c2935a60ea953e9aa743fcbee91309aa30e941d384470159353e45c82189a930bf43a84d43a5e650c2603c2f92b412f8e5378a6d14e21d045394bdb834e438a5ebc76b05920abc9a88798973703dc5d44b598cfa6284c854b5786765c62592c53d16491bbe2a687670dde1e62280c67d002e001c2a69675096e1404a9d4a41a5c6485a500c67b015a5bda16ac00b003a042c16a48b78aa6101409e87630fb9222637c95ba90a3087477047f9980e1fe4428821d1db5214687e87f98456087c74c4469821a629423444dd854e3f22234d40126c1036e06d82ea8627443c83e822922890c36a8991f2849314c47c8993e82eb11a41d5842881b739fc0ba80a7067e092493580db07162d7402a8d410625036e06d82490e5e39fc09e8175014e0cec19f8779061a04345d4854101f2232c0a88f3f0fe221ac4ee85af09ba3ce4188816d1e8206e409886bf073234f43708247049e374445b8f3b1e9e202cb6f44dd844e08a472192391e990c3690484950a9a19cc25994430cfa64fc217991f1a9214c206dc0a7049249ac0ba8e7f067e036c1868a1315ba510c239867309ba03e4b96831289bb3cf479f821d1c850c3606d80a7049249ac73f813d02ea0cfc1c58b5d00aa043418980f911963cf472186cb04421d44cc58f3881b7029c0009049067e09241868055021a023c053926b02ea39fc3c7955d2df213741c08b5d01b60c4e5758bd727ce2f7a06dc08f027a029c19d848f0a8203e406d8d4f1aa23d1c79e8d530fda487c18987dd080642c40a5947289bb137407c8fc11e7e086c79e44dd95d61fe45eb430d9cfe04f40ba80a7067e04c41bf838b242a055c29487930f1e13749718f3d242e03e4575830d17bd13760ab833f1cfe04f40ba80a709ba0c345734529800221442948ffc90a300047f544dd814e0cfc107800109ba2b747fe92150a53086c7e244dd841e029c19f87930f1e5a7450992e3242e2f7cb7c80f91f82086c79f430d8ec653941a987fb1fee208c18b821d043e086c817424982ea0cfc573972d1cfe029c19f888902320d4c30f943f17b65a149f38be282eb0d7c053833f049205d42a595db073204c403c830d14b6290403682651bbd0c360ba8249014e0e64a31813109fe0cfc08680a70a96576c73f830d04ca2d6c5ab931516b10c3603c8f3f1bbe03e45c3417582ea0bae19f8a5682eb0cfc5d58e7f027a0924053833b0a764a6c441925702a2054c07682eb02ea0122175c0a7067e023c9a38a1305d65a72124c2491cfe0cec19f80a707160c3413b84df16aa14a426e816d04325f0478c4529867e0cec0538f12861b029cb29833b067e08cc78342499cfe029c19d833f10a2043412483811e2608cc0244249867e214408680a70676092419f80a71cfe0cec1af839902620c32124c04906be05d6124855f073213740b9817502620864294858b14010c36b29828b1a862e6c7fb830d1fe1350e7ef8b9b84ca2d5237acb9b0de93506086962290a3029c19f854d0dee140c02a88512ce934f601c96ef2bfa1d425ddc54d28863fe4a6a44b78a9a12da5d7c22b21a12eb65d68f6721e60a848704bad975a3db414c90e6975b0a9c14d8f6495df4374751822b2211196632c821d044a3de232cce49043e3952188c31112da06aa074cbbb1759029e053809715de03a41c7838d06760cfc32c8baf2bfe325c02184730cfa1d4404f975517ee0bb4b8a4baf95de029c07b885d812e284232cc33f06760e0c1c6838f01d22bbc32c80a7012e217407b8a11814a396242ed5ff008611cc33e809f2eaa2174b8a829b14223a5410f8ebc974f3fe496d4aef814e025c1c1833f06762bbc07480a717660e3c5cf8d3d175e510c3398ba70ec604f45d4854102a61fb441096b3062d2e9e5d4838f174e04348534d3d827a2ecc69e835315ce) (ReplayFast.packedGroup 6 0x49ea59ed02708ee64820b9c72529760dbc0c2836b28b61ed43dc96530a5e1db40b9829304a20dbc0c296b101f215045fc800317e64a6c441925725224e8c3c1863f17d911766328c8d18ca31a4632845d18f9264e16882c32e75261e2a5950d0eca1be4b9d89710f2a0bec45f4983a80e2bd249ec54117d60eac4ee493ba3a665f4a1243e1987a18bc5c883e12ae624ec59e957306d64f8c96485210a5e1354272932b02ee15bc05584511842151404c8bf12b8a1fcc3eb979f01ad0f861f08c3c8da70bbc033837d334e03521f0c93b05e62e4431783e127ee13f4369809704d20df441788311066495c44792f70fae053407b893d0d965564a578e48927b4fdc92f8bc1184201a42358f288da724f449d43e1927630fc62089871306019207ac5471325019617984fd07c21b4c36687190a8e5d7404b8269105e20c474992572522223c97b8153029a3c8c39f8139027603d431e85cb00c92e4661e893b18722d0e44a82f3309d2cdea4b95c113c926061b391d72faa497a477c547264d200e4179257100523169e9814c8c5f18bc001481582f6576a401d61d184118be61e893b13022cdc2a582f309fa2d0c3b5862f028a1ea4620836504ea4c6c04b882f1062495c40a888f029a556407b86cb17521e7419e86390666083c11747a98ed6152c751462f968624ec59b898115fe2e44af68c412f3218bca44961f118a200c39f88ef0d261ea25c8c03502f662125a1c93b05e62fc45878c20967f02f4b3591da967b0bcc5f8924d15fd2cde0018c3d12760bcc61c989125352c3e09e981a95d7250c5de95de95cb4e8ca554981930230f2513d31b27a62f824c0c003187e260449d49958a8e3d924c0c2f3263620bc92b8be1184124f65f89973188112ee5f884bb187124ee01a8c02915f05640bd88388bc7178c9dc84cb0e7d22b627e806926d5131e26394d28f83026c77344118caa191cc7a439d86c266d20abc71908e218fc3ae8543115900d653980351276055a139cb872b99055e01a827302ae30841ac809908220e7419d93f70d2202945c380791b7d1046610809904e609ec0ab8359006a58641cc9621014a2e1c49e439d882200d4139867b113210c4610809904f6055c1ac9573073a1f044574411984209cc0ab9573082209ec1ac89810f83289c0868c210132029472c80f717ba1f04575498184e630840ab9573082222be61080992d2e09cc0ab957318420ce41c6810d167e34843e0c137339510465a1857b1a1909ce0ab8035184209cc0bc89810132104468f8c210caa02943238e6e882309cc0ab803502f22604610809930b109ce0ab8a0d067600d41ac912b0ed6152c3cd87990b7a5fd46108273167a2e5403384111a0e602c7fc427382ae0cec01a8359225604d461080990ed6152c3cd86390f321b2c1ae854508e22654c0587c116862cdc57284050cc209cc457842a932b0cec1ac912b13291f0608c87c108e22e4403382732a923ca468487d30992495c5e880f726c915de23d8576941b30fc505c003207a3082223c52b088d24f603c8db282af24f40ab496782f20d7c05e9608927b00d449dc17918420264a0b4157961e055c5f8439d9842343466f847f08d601a477a88431c61055e01a8bd70a0e49ac053815712ce0e7449d893d2cfa04347fb439d984215149b997210e2a1fb4a0293691751055e2a5839d02ae24ecaa84967806a49ac0538a0d141659f4086946d17bd055e08c85070a9630840ab839d0e4a0d2caa8940521ae03dc4b34bd79f925cb46204b0f806a2c3c0bc8d232c322f5c63d8cdc97af2c3c6918bd7006a05e4b0c8d0b18f6319a685c13d0eba61a46104bd7806a2f5c5874c7b984202640348e73108637ba5ebd62b18812c3e5eb8d23187e308404c8b0f17e23fccaeb4b0f806a308463d8b0f307e322a63dcc2101322bf43658c41006a141c4da973b016a5884008837f1329189e39290450c4d2f5e5eb8fc917e12f5e61080351a462f5c691803518f660fc6204c7b9842342c6ec8b0f961e15ec63d4dd98a8a1d84616840b15fd348e6108bf1187e0ed40014d0b826e04f45874bd79a462d04c1f857b1a1522e63238efc806b00d45394691ac4255e201acfff11b622e401a835b06763fec13d80a52c42438c5eb8690806b30e494d888d0fb63084052809908de3d3c6ec80349e9f098413b80dd00ce2da26eccc2108de4a6c4439395111a1f6c44188550a8a09b44a195df141259a432d840301562d6ebb6848891733ffc46d8b5b02fa22e25adcc21187211bc0be929b111a1f6c7ff88db06760d741ac8dd9021a2d6c1cb4dd980064a6c4439395274a3d3c6204b5b98420264130827701ba02940338dd916b540fe04e8454a07b18fc238851491b730e494d8883184240bc61f452d81da236a295c52b0a5a0cc2817d29124ae265a815c51f0a561e627ffcbf114e630e46108ffdab4a4a6a309c61300053fee1af93629ff301e47154ff7a8da2baa7f9c7ed2e422bfa26fc2f909bd2cfe59f8aea9fd705349d780dc9fcf1d847efc547316a4d5c9bd4fd585f200427e4caff023250fc61e4b3f94722d0c5a0940f167d175629c87610ba91e9e1a787a69f6f3edcc1c4fc38a76574a7e0c09733893ede441925706a9229694d888324ae22927dad85305b112ee25d8c029f6709d4c2295d29f63029c1cc4faf81c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1594228857f013a57d44d58f47186d15fe22886f9067a1e5c32595c7026627fc9798f4728623b1a1d0c0f933a10c56042865d07420c542bf8541238a220c2f889dd24ae501c07c929113ca05342118bec862b021432e83a10b9e324450c8a150629173e3ae85cf17e50d5e1a283568cbb021432e865f0da20514623836f1762187630e82e5184a5722368c65f0eba150407c84f12a722eacc17888324ae17c4948814d13ba27942118ba48cbf3154278928d176519761b78c7b06de06148168c190d964e44161962285070a0c35f87cb1035187617280f9311a0ddc265893086af04f43b1834f06ae4b4a22ac0ab08f22822206c2e506f9018e031800287e730ac1d58c1c86d3019cc66435781da3ed2031c063010a0d5c1b4849d021a025c07c8a10863704f418d436981f2132437c82750a8201c41b483f325a60d3c38f43f389921be4b9c845116c20bec3a8860d2efe5aec7f5436980e209d45fd8b7325a60bec3f892570ea2212497b882f0bbe18341be8b3d18390d5e1f98369010a03e41ab847908a90d5e13a862316020d5c5d543f3881a0da449586cb0cba0fcc30e440d80c60da4206865d86de061413a974b25d602ac08a865d08f2310a32ec4f11bee2eaa1b4c08506d2197423c80f908ab025c22a465d8c46150407c994d16010da603186f906de06141b4861d081a0fce8e2888d106e221497b888324ae13ac1b7818504ea1504c4c98ff01f2501c070827106960b8409a875307e605c2206c7790819187604283a086d31dac19e974b25d605141b28333017a135c2728237015a0da45c142898ed61c8c14483e888cf2d247358c92881b02141d08bf3131e262c18ac13d280e56a41a7876311961fb43f8925710424a7c435882f062e187418a43a19892119c5fd43698ed6109419e86f90d920bec1998755042a5412031c06300050246137809480c7018c04880850a822fe409e8c5506370d3c7e0409180c60da404890b717d9024685b82750eba15542a0848f027a0d3c85a976330ca0de432e865f0cc21b4436e8091105a20843ee831b074210321f9c11509ca04b4917977e86d3018c042836886e31b7c5d9436997f604f47f3435786a2040462542ab826e0d447e0413bb0ae602a06ac5410275018e0018063010a315407c8541329a2c1c1b280d480e30bbc03380712635035627880f904ea1504ce780970fe21fcc92b92f710d61f5c41789dd07864c6c1d486cb05c20bbc5b882ab01aa04b4055924a85570184966978080c7000c031875d01f208c604b87f53169018e13a806306f20da4417413b91960fcc1e1406380c602141b88b0880c7056413a830b010a15044d489a506ae03e42788827105220240318231012b0bbc03382aa80c71e7c3fb8151029a04ec09c80950f8a046c031812c846313c494682750a8221c447189dd078616bc3208097132a1fcc40b87ab046133761a78b9e98d308dc87f4a1b88ea4c223a9cb6116d60d3c7d9471fa4ae1a6e41798408c4731a4584461d8c461afc27885410f4a0ddc38f8a1a8b9f04f4a03834f0fda495c3fb8821105e238c18b8379043e27922bfcc47238a220c92b940717f10f763a992230ead0f6692484a486e304dc2ab80850a82123c07c84f1253a187c08c81510d961b4436e89a9134a1fb43f887f30fee4bdc435939511c64efc09689dd0c3a0b841b882ef00c20ea45b992cd183a0f641ee83df10e61a6c2e7857e991b04548ec4c7d91aa6102634d5932fae187a60cc5411832232c470851918d131ee0a2836532d131a63c0892b188d306643783c296eb0264a5691c893030ad437a493ba4ae208c49d49438c8619046804161893a1de436f977a810b02140b098e1093a04341b7830301f23e4a1b4d257252226520b0c161010a2dd458281372bc203e4278854102a21fb43f8920525ee21aca3c812d13ba01841d48c2707563064bfd80af186505865ba816106d203e4278808527c614849958bf7184e306409e986286d355cc0b0c16100060dac0428bf7280e1fdc47187f3272a1504c5b8c510eca1edc32d8943184d05865ba8161010a179c6288003186611943208515184d05861b48771028a10940b0898096eb02145ba8c452b262c125c1c36f17063fd2633d27513b92dd60428e99093a2fdc5ba940697af135426b8bd698cb0da48eb4b75a4ae220c5ba4be18f721edc272994e97bf52ec1b484e52925260e1b48145066d05ce0c9818f137e1bd2042c173029e02124bbcadf15f2668457d414f8a0e1c941b7956730d64f5a042c17306de02144c1941d12ee0b8427880f9023239ac9df814f17e525de4c181730e4a1274735929d0d9650745e88751256225dc3b692628047172c0114bdd893a3502042c08527d1260e4c1817297af1ed4297817097a30654005801d031e042c16d4983aace55cc4c18b00978311946774b958d0a02b495c4993a5ca542a49dd291127521e65808ae7160e0404b27417382e60dbc43c817b01f212747a9810d132640b243cd9d50e4a0dac33187b9015a1a0c33f800304ea141c39287b50a4215bc22887b90cb62e54a03813d0fe6232c9ca86cb10f21a6a5cac5070e4a1ed4290856f08a200444ba970325660b844b885df31e239fc5f5417382e650744c18173283a2e525ded919188d260e94d95931106495c4c14b9597e639ac5804b91b312) (ReplayFast.packedGroup 6 0x26429d8503237e430444180ed24ae2154948961d0a2e146421383a9096a1b2c3c08c548ffb675461547f5b3aa31223e5c54500061f1462347c9b3aa31023e2c0991c6e5d6a3d9c34f0a761d8cce692d28f4f4a6c44192570a761e9c07b82e502a24b5409a87b28f4f2e7c4ae89590f4e2ec23d9c36f0696337464699688f3f148c09a93448e3f12cc33980450dee0beca6187508c5b1d8c61194c30a8a1d5447292d2862b151c37f836f05f652f438a946111d2495c18a407b921e01ea257c4e529790ac6bec8289a52e0ddc26584bd274107c625986f70a9a12542af81450ed618b43ca92131ad212ba03dc76b028a0cf4b79855f0a9a051424a876b0a6212cc33980450dee140c19e82890f3a0414a9d921330e24bcc2cf807b0bf200843aa808d056207c212dc5030c121d3c37586fb2dee096ca0986b28d333154001929b08da220c92b885525221a622d7c7650a06153437b84b30ce64f1c3cc83a3058616ba38ec82f06ed1a66bac86cb0c7e1a643c146bd889202b22b4c46d0c7e15a434cd2af27460ea490744578dc21af46928d1117322e7422b82710c861a62370c2ef16d51af65138b9704c60df4817882e8c5b1dac61845afb14a038c39294bb25ae1ecc28184950abe49043a7967525c20bfc0a0862c87e72fec7258bb2875f0b945d9431b86de12ea117d2130ca1021627684531089018e031808501f209a41b799cf24ae20bc8e1837c81b30d3c5fb4085852a08bc0428351026e150407c929d0232587cc8c90d70ff61ff492b85f125ee03644ee90270b5e0ebc41f88bb0dc21af438e8800845f08bc03180850a820c6c5fb422f8e3e018c582833d0ed60fcc2a5814506ca0ccc10780f904d2025cce787f10fe621ac40b83c3302608ba38fc08500c6314461380f90eba02640a687f711c61c0a36ecc51000642dc61346238eba54e22e7c5532a39131629192fc88cf04dc09e8b1487e70214031854108ce13ac8e288811106495c31185cf160a04dc1a883f30989188e23391c51106495c031854106aa2fda2e7c46700c610261b78a25015602f42048c3288cf018c6224085810a018c62943f3b0c262620f5d0bf0d021c543659278827309a4c6a410f960e265c57d4091a5e65aba031c0850122043c09c81eb05c20dbc8398063128205fc3cf41eb8dba2c2209cc0f9012204e41b7894102fe12749d890568273043c1708091010a04e4839806380c607ac278810f0122119c36583f312ee0bec583959915cd119e06a8b0683d7043c0488b010e3e0bec43c413989e203e4170854125a22c22087c0630122021431185cf03d60dbc4a0810f182e04e2087c36f1282043c23341eb96120dbc4a0817f17ba667409c901f238a0bbc44181eb15c11e7e1b790328dbb39ac5fd462381220dbc2e7894102fe4ec424e810d06de55ea2e7c063012202142e786230dba1c7e8e2888d106e220c94892570a82305c5838adf1e4603e4177879f06f91b7604280630122173c311871f0b8625dc1a899191b920bbc5b846238c462c2436e85c316e630accd08c1c8b9f173c1d0c3a123891eae07c99ce8b9f021403185cf0d021b2c06a8c548f3f08ac0a646238ac2188a3bdc09d0ea703e430e45cf80c6024438f85c30d021b2c94e85cf15f51c7e38f8bbd16011c7e1a88b008dbb5f5c5a499191a511b4604c861c8cbf088c77e464b869e2fca201ca01074e566c0564357845a399218ac82306ad04ce2378463183d024603181330122100c0428063062a03e4b9c847f27ee192c04c98d301f224f4a1095a9080a3042325c0f927ee15043258bed181e2e9409e865d80d20b94a0a464ba7ee66745f68c0f27fe2d9a18ac0f927ee0c52201d73908a24fdc2af849d0992051408680a50ed603e42a585410c9602740a68d350fe21fcc298886b10b2100c1e195090855192e07c809704d23fac0348c0e8c3b1dec0a6437586920cc2048c0f901221b2c1e188710fee673a089d393185102460318133010a0fcc1ba806307e6044c27880f901221a04170861d0c962e8cacc8c1a8c9701a4a51461d974a5664614411380c6666c048c0f9012202640a687f125ee21aca108b6505de044a2e7c0f9013a05343f887f710d6238ca108923183502460488b6687e703e428385410b86120430382e10e9e13841ff83f700c20ea4633812a86eb03e418ac541012e05343f8886b07e62772099c063010a0c54099837489474ff496943758a8203e41ba91c51106495c9698283a7262fb2087c4f10a822fec09e84a318560ea41d5810f183a0a0c61b4375989204e609c84f10a822eac6118bf3027a56a425187c9080a0ea460a8c2f0507181c284926082731be4ccd8bf316d60d3ca0382ef06e904ce0428063062a04cc0a2813905064714441925701f24e4c1b7861d17490a0e18a8063027203e46118bab05ca0a0c36583c328d221c2141c4f101f2150404e814d0fe24bdc435812b27c2508403083a9182a181c284931d286104e607c81450ed60c2c03187790a82127414a86f9067a0a243cb95c72de6192c2e7927d1f364714afc8883231e495c2d78151029a04e404e828312fe453c9fc97a51111173e07c8c23013a05343f8886b284226446a18c14826731240998c2b1c662eca2bfc11518f504ce0a2876b067a5bcc37c833d0f2e192c31c95c7026615042788c490742)) (q (ReplayFast.packedGroup 6 0x2d9c66d8094840f2c1c37f850309ee4a6c441925710aa4a4457d85690005057628187250dfe1d54a9286850cfe3cc472f9733092a336c9fd9505012a004c005801d25b604841e983be80f701c40ae807a812b148c2908367084a02520aec2072fae04dc001811904d60572103c207188e1bfc281854717e60d34965924d11a61fec37080ed096a0b8449d93fb2419081e39286ff0a062634a9280950cb61a1466d845718450256b998b952a4901ee0258b0080e3012c031836f0976507461c8fa115fd012e031836f00f601c42a580950dee19cc0b38207265621942c486c500960d02103c167096619cc02283a901da0edc37b973908a2141c103810900aa0b84a25874f0e2a09bc139834f311909ce0018bed294e4b02137c00304ea09bc615854516ea128c055834b239d09be2288bb718f20264c1e8d9f190a11ec637420782ce09bc103404b896619cc02286f709265ce4283944b0e9e1d44393804b05f6502cb64426f896619cc02280ed0dee124cb9c850706de512c3a787510e4e1c8c170804b05f6502c3ad87690d8a167c144834f12e9081e13484b30ce601141d480ed06de0edc37b84932e721144283820728961d3c3a882e100960beca0583730ed21b1441792f3294e27f2103c4b3020a19cc02283b70dee124cb9c85070696269ca25874f0ea21394025852f2a29059e2598493099262940f84095812a081c61085450a964cac0b38bf1027a2ea460980f70cb9059e61080990a964caccce8166840f0254a2d8c4117e2000c09e834f100661020b3c0a504e50256264810d17362172038c06300f602541588167076e01c462a854926562fe41a78763040e152499584ae80e30edc62a8bf9069e01c40d68bb082cf01ec1588063012a141c1db84e30892059a0f5c6cb3079059e2a4932b0a8e0c543ae8369069e64540b3882f0dfe0de41bb826f05c20b940f58b5486d31d745f7843b17d90c562a38bfb027a0c542a4932b28f61bfc9189723333603b4083944b0ea20b841b4941489c70edc04a84e3000642dc5f6834f322a1a6a271c4e317f664544178003176609d420644e38dfe48c40768bfb284a1fdc47187611ecd12be37f8166876f0dac00886ff1fca25c2158c063187e018c03d83b70561112623f80bd2b1251da1dbc09506de559c1db834318420264b4b43b798420264620854717e204f41a78afd30ca1b2c137999b16d10ac60318a0a81731f1400140958562025405c831b86de02941a4825b812e3b82103cbb118525e0407b82e501322fd205cd5410a92051437f9231020e04141db80718dfe48c4083923101da5c8c6148003013211c413a80711fd660f45b880612f0230d4a619292812b0ac404a80b90891059e2a4850710ca14942eb87510e2a612205cc5492656550418d8fe906de0d9410386cb2836238447187e90fb220dc1b78365040e1bec375854928f611448fb8495028a157c500825b0156059c05c84af09c60984ce444e3a43a1aca257c54928f611fc99587430bea0f4c8fc425b86ca1524995954129260454272825b05c20bbc17290bf16a9096e1be932104c209bc12d8b64840f1524995850724625c8c4aa88651e1a48348e7852530e21d4417f8279040e1aca18dc5492656051428386ff160648c495f84e5020e041418d4449812a0ac400190b7089212bc07b8ba4895f02541d7c75d075d11263ae86ff246203b41d7c23100050ac604a83af187e30842838443185a11fc2b7851f0561110e3ae843a875f02546108c3f216e000a158c365017a138c22440958f920ac42a499d5012a4cac18a8be71a0a339c07b82e508850c562a4947b08fe4cac2a383af01da03dcb828bc7179e2f541d48314875f15249958489075e15c204ad9d5012a34ac5f3827501ee0b941be882f24ae053404c8d04812b675404a44438132110a244c06918390ac62a49541028a1bfc9188107020a0ac41dbd32b16062194272831b8b1236aa18ac09900d213ec94042b1b3aa315404ac0030a8e1f14615407b80c6122403d809505620c6c25980ed21821ecc5f642b185620c6c4c68bf30c960dbc18a80030682358218ac13d04ea0de441792572c3a308a158c6f9063612cc07681070c962fcc15884b301da19cc28182e10c5a1b8204ac07b0912018c04a87a706360c541d6cbf9027a446c61443158a0614ec0998bed069e351c18a82ef16cd06b617280f70561025603d84890c962fcc623813d0a8e3f0203dc063012a0dbc03d836f030a30e461087bd2e9501ee48784b30ce601ecc52867d008a1ff2099d1bf2382430444183a901da4a44cbf84b4812b018c244809506de0614ba580bd015604cc621403b807605141b28816812b236c1b78185132226342578bab01ee0b941d682b1069628948e380b301560454a328269012a23340d68b6b00c2305430683b72c2512be1b7818506de31ecba584af015609a45b580970da51226031836f0fea12243e585af104e19cc1d491c11855209e1b787cb0b5e31223e5d45b184234747fe8c8a89131fd424487cb104e04f4414d11b1855209e3fa848917f51f2e3fa8c4909131f2c1b781850e4a559c33198b309120d148124809a5c22e523e5d5670f96308a3fac0630f9220243fa4817884a5452404c6730966011403d890f06de629433e87fda8ca31ea3fac0630f9267543fa87fd08de) (q (ReplayFast.packedGroup 6 0x4cc33c836b0b1200640058193129221947c097b30d5a2de21dbc06301c61524397836f03ce3a8c1a183030cc90dd629297c681eb000c03182f306ea03d45878c2881eb0dd407a8bf886eb018c179827501ea289c1be882f322a2fb215bd389111e579cc40873881eb03d400182b700c613fc2a482f3061e30a215bc0030a8e09d43e28c2b00c61c642a382f306fa3a4c41788312522223c791868b0e7d0a2632382888557510cb1c40f580c61cbc1b782b702f501c603182f30dae03d407b85191142384446394ae80c701c403141ebad0a05be2a484ff092a15643b28e612402194ca78921302ca1eda09cc36b028d04ce1b586792ce205bc5f040d9943a1ab453b407183d601c409c82ab23ea1144c08813300260dbc6138c5317ee30cc2a2809901b260f4ae2870524ae470c38e42ab8266004c6138c5317ee000c2a2809901b204f413a986483d704e403884ff24aa004c1b7843702f6266c0ae4133826604e43b580710a9213fc24a855900260dbc6138c530a8a02640f581450a62029415593f730224804b9a8ee112ca21948e1830317765844a8c42ab8272004c0998c53184e15140f5836500e205143b5854909fe0dbc001830f23860cf49b398712fe907ae00982ab160904ce09c876b00e213fc9008f3106ce55cc8eb86850cfe04cc2604139802631440f580130272309c629991317ed07ae009807102721524613837517ee02644258afd03d630ca1bac5470172309a09cc01318a20dbc009807102720adc1b28c2718a61b743ae8315087630ca15bc1450a9212542ac87710bce0dd429891fd12ca260c15b82b924610376034845f01b904e60388013160a314409c854718a6309c3e2857b000660fc6194375acf20dd21b4c2c306d10dd63b8836706e90dce1a4916a86d30b14918431d95fa07ae22c81ea862b02f433d847f2cd90c3e04c84710a8a4c6c417883524ae3384a66814c8563231498d42898a8e0274216961c824f151c92b9291024e4972139c7052e46621c083854b1cc22054a9d407180263114038801317ee04f488d827280e3004c1448071160a04dc88d8c268513004c2048c4484e7004c61340638026018c61e426f8a9a1c14774810725bd08262c38599080506ce1d283a71f3105761b59746828f1c44b3141338026266a090c4d509ca1e7ccb4407180263112037c6f709661534982876b1ad21e52025c72504e61bfc37592ab1f5d004e031804b002601bc1b7850727ae14849f481e7003a25040908aff00e21b2c9398c3e80e330fcbcc960700e2666c1778b6882430dbc28393d70a424fa40f38c40812b1dd47eb859e80df01bc009804b06de079a037c04b002601bc1b7894080e32e6c469406f80c6283200ec5451841004e0258013003a01bc09080950a7619cc1d184b301da140c37b938f0a9a4c141b7817f026601c4c528d6926c21dacb7088d28243025429d86730746140c37b938f0a9a4c14259836f02fe04cc03898a500aa59dc6b482e126c211a43ad876b0b8e0db4b7081211a8a2bca099c36f2e6a4fac8194121a0623efc14f9006812b19cc1d185030dee4e3c2a6930509660dbc0bf8b01012a01c4c5296772fae35a49b084690ed6171c1b690311f7e401c14f8baa812b0dbc0bf84b30e3e5cd49f586e12f560db480a82c3204101be009801d0096018c61093eb15fe5e6409b961d0fda4814a04401d8096004c031806f003a025409084b301da000ca0f925711063f0a090c003096603b457d846d207d025604a80718ce60e8c25986f70a9a140c39294372a1a1d949cd85d70e9e1e64312926700e20fa4c52859e80e30c7496b406f80e20484099806f028e12cc076815d00060d4429d8c7c82bb2dcc1779642828f000c56f929b05de6242037c06f096603b427b8e8280df140c21b806f1612000c25980ed0f660bec33983a9020e140c2a6853b0df22bd427b929b0f3a530c57d88830c721d5423688550e2a607cade406f85f612cc08386730a9a140c37c834b2dc21dac19e879d30f261c495f94c308020cb419982bb028e01bc0d98208826701c409088c915fd04863928765024212cc92182c3263d0486a1b834b061e01c60388c39012b2c04beb84b301da000c624826b189501c63b28c3909664c7c16192448027004c025836f030260d2009c04b00c6004c038401d85122bfa009c013003a0a2460b87a104dd00760098b0715fe140c580813315f5004e0ae8289056214ec00981371051004e37f8503092a35943928e5f04e64e3c04a8013003a04844b186772a165e34290834b25be03b446942b198921bfc2818d650e4a397c139938f131a0252144c1371872446c610415d86de060457f8b090dfe140c24a8d650e4a26d472f8273297a4e3c03c805b02ba0252139c5030df617f43a742718dfe140ca7184b484df09c437097d7026e58141374271a97a1c54137cc4718921d7440042078cf23eba0aec18f312a248204ad2e5256101ee1b696e1231501c603d807100960254103815d182e31520aed2710a76140c34c8c2a812b012c03d8071040e0254392850302ba60a49e1415d826e4a6c9e184b9110e0d2c1a68003272a1eec342865b305a2fba04ac0951aca4a6c4468837000605741388b7082bb0bec0ae40958e4a1bfc28184f72536000c441888d24ae21549488837283e15a413880ed25be) (ReplayFast.packedGroup 6 0x57208ac06305e6017c009836f18f6045418d811d2b7215c41f0854d0a5904761b2831b028a0dbc02f8c7b023a047c08a84d70ed6109403184fd05e6017c009899104de0f8407c826927510c6e18d83439686018a18dc06300be0dbc63d84e524de31244c5898f00ca311a0aec2f306ee20b4624976b188d01c6038831b02ba1bcc1b585690982223441b806305e64c6c001943906862e7a18dc071063605742b4806305e64a9c66e83f2863701c418d815d80be0dbc0bf80630026057218dc4c1110a223c03182f300be004c1b78c7b0ad20454c9b83032b72645c1f086cb0a5a15341b9407186de01c41a0806300be0614201427380be09cc3168c4880e30c6c02f807117550e7e13593a880e31e8402f836f00e21b4c37086f304d60e7a379c05f1d311b8635d8b468637017c5d580f70636018c179805f00260dbcaf4921b07c215345808c7b09ae045408e96412ce91b4e03184fd00be0dbc6fb811518f62c02044c55f01110c3e03182f30982223441b837d04c2221444788832522220494f8719061e177c39f434386160d0a0a0c11d028265a212dc62d04b515c600986cb0e0a24ac1f0412180c60bcc953834b0982220c92b853b00be0dbc2b881210f6919de36586f30e0e1cec99e8b950e2a5d822f1c36f17e61aec1bd457180be0dbc290852f0a5a65a21a1c06305e6004c1b78303068645aa296c06305e6135c08a852d25bd15a6260888324ae14ec03182f300be0dbcae4856901ee04547ab437b86de05fc1bd44918d66000a241d54d18510fa6260888d106e37cc1be410fa522495c08743d3b11e000a1cfcb4927762d121bdd85516010c3e59b8062856f383c0608f20856305146d5427380be2fca12dc05f189107ae0528a1c82bb0dbc17997ea8237233cb66401d8a82007207ac47f096103660c7960280bf03d402f801307c2018c17980f9056203640014105814a096a06cc1eb01b218b40ae93f700be004c1f0811b0d96497c4d6810481b305749fb805f00260f8406c8961020b09a408241eb80be004c1f0806305e601a407c857081eb03d40f5805f00260f840318273056e124400142b780be004c1f0826912e60412139c15d0eca0dbc9f191cc8237150408d806283d705741b780f5310a1ea40bd40f584d203d44d28104835b0264614415d81ea057413481ac823703e4179811a835b267c082415d8cba03d208dd2770996539a08bd3ab0e75041603182f301f2150427793a906fa132c08b811b105e20c4a7392570be24bdc9ea86d9029a16bc09583df073d03d602f801307c10366031805f002657ac1f04081a7ee000a02fc06305e6036431683d302ba2bd40ae854909fe03d4040988701da1b4c06c862d0e0a4b6c1d48105020e124c0d6806305e625d45f68471294e544c41788c70fc60decb4485e3069604545b0805f118506b60ae80630da60364316871905e60f945f540d980c60bcc07a808106de036413981ad249a2c220d6c0f502ba03641b7808104e6018c27e82f3310e03b458c97430765036607a80d9010207ac615815d0da6018c1798b0f17f50576040973501e9020615b808106de152440a408182ba13fc2a4806305e61b4c0d680810e2218b45cf408181ea057403182f30a9213fc009836f06062e9404c8ed101023e020d6c06307d2152478c806305e613fc388415d856e15241b78815056e1b4c241815d00c606b41a5862d01ee13f417384ff0a9209d4187931b1bee20b44178115167e4a7c92b8ae518e1057603186d30a920b9c27f830f01ee018c17380f50926004c1b78c2b06060572241c0630da60fa42a48f1900c60b9c27f830f18550ade15b80630dc20bcc38e83d315cd0ade03184830dc20bcc06c82b70e3a1e8438c83e50ced1c7606c86e10906018c17980f509fe1524009836f0d921c4446783031da245e42f08099177d1c461878bce856f018c15b83e98e3209d41f442b78a923c6403182f317ca0ada241c0d90dc22f0c5e486c90dba026424146e180c61b4c07b82f30563025c158415d9f2662940ae46d381b2000a33bcbb50cee2f1a1f1d7f107c5036603182f301ea0dbc0f393f306de004c07a80d909fe152499586d30e0a621c96d92bf0d8a02949f892e88da70dbc00980f501b2152499586c90da51b7678689d68da7004c1b783031da20264615867717d91b2627f85492cce028433e892481b313fc2a4856f3022079c24a8559028a1dacb9a8531060602945dd896501b118461c586108d3708ac5c943b18b4e0ec234cc8bd10e919de9a480628cd70934b064209874a082215dc771130506a615d81a88b5b108c2d646658ee61b2232ed08900c518b6cb980628b5f15044ee4569a396018a271c0351531130644a806280271cbc00944bbaa1a19b43389911015a496a25cc4f92919024e0128092885b150c21644af88b255f2253c5c5094d128e2d487c688db585c3cb44698b7a584222bc4532a6510ce22f8fee88135754cc980c7265103d607a968488071cbc1b7830305e6404a07ac06301ea1c6413483e980c60bcc1be882f1062495c44799cf3102645a07ac3e901ea315218ec09906390fa603182f30a8e5d7404b882f024e495c28c937a87a7018c27e81372f760d4436592f123a90c561b28314877f10cc33543b78186373a07ac3b701ea0dbc0f3854901be13fc8fa983f015a)))) (q (q (ReplayFast.packedGroup 6 0x66e08d819b086a29d4516827b2262077c1bd8a83023207448c9848108fe2a0454283c520365e14b05437b86a60dec2e18a6d26e601a438a8e2b217e01e20efc1d12326120423f81de886b066c08d8da11b4a29d4516827b226207448c9848108fe077c21a8a8d15022a1408c84fd2e3910d608c86e083bf2af45488ac5155e0f1425741d181a2032c06984348337046cc74811b14ea60fc056819b04f60d849cb91310cee0e5429080e305c20bdc99580791c561b940e881df213a16ec8cb46e5949a406c524419bb07e28dc51a8a3d08b209ec1b093972ee6464cb18839501c61c5424082f7146648fc515411b8ae2066c644811b0dca01ea379ca3514660eac51c46e58236152c40a876532121e6c2de86e529e25432372c54b119e465c37286f315165f3c56846f38de62a342f08a808de75f3c53c46e5947628f42f08a328237152c40a8a310c96152cc84811b130e1bdc52c810d17723e6a08dca93153a046c54f464b86da5b948c5419b8ae2192c53a86e5145a152c0cd980b14fa29a408c813f0ec65c849b994e506a623ec47e8a6d0fc212f43fd967d00d2208cac08a56833729f453494e50006066c53846e58c9628b408c8a7d14d21b86a1f8a788da708847704677828e06540c9885f11fd197655a80a501363b82325d72d0ae31954296919a8ad3150c79143f387e6341221acf2f086a3b82296c425156e191c56944258c82190c55d405580aa34943218cf888071a542d1810287e731dc1a98b3287a731dc680978316650ece320864719fd0d5e16782cd31410c8e319877685831c643ae88f084df004c2a28547195905562a0934f10e221ac3fb88dd02aa1464ad6425b8026026458e42319fea39941138fbc825b3b0c843822121d5043e81483571f7901967619087045a4592031c02f02090156320864719e900be017805501b6048202ac055005e2eac1a4803501f21504278810d00c658d47a9838f15ce3dfc09b81510fda1fc490292f728f2031c096406382f23d4a02ac02f17560d24b42817915ce01545d881370eba61a45d2405597ce23bc04b8425179d00be13780f7005e04342968062805f09bc0178063021e140c02a8bbb05fa0192087c33b01ee0b0462284fd0462651c0878b012f560eca087c0a72ca6043a118c0a7203d018e137802f00c631246238569160101961c685711f95018e032826f005e03dc03182e104b63124623875d0462025c001814d0d021fdc1f94063868e09bc07b802f00c6592c087901e82c3071482d4063871a60dc031406584de00bc032410f9ea6184446f81091f9600f4a7f40639f264b8c768402f80c600bc0b08035021a0c8cb1280f7071a0e3c0878f931efe0ba45838b71253a09b4365868100050c8e0bc962482c3018c0178347014a025c191406381ee018c01a810d0a5a13c4aaa810d01ee1c344a281612b323142031c4ff00c6029c9f74063855613fc2a480632cf2192c17683d318a22c1428586cb0805192e2a484ff2cfe0aac2b99091071e44941138f9c80c703dc0bc806320ad05861e981611a5918b672c822b1efd09be009826f1809178e11387b08bb7004c5b1426f86920d0407b826f24d605ec0b3810d10b909be181826f014a4ba22d8c58527a115c60cc8b6a8ad304dc3ae811e8a5b029c7a943239a9a141c2ac854905564a64b3f8e87071e3b4414b8eb71d823cdc19198712439142ece988ee8983130432086431959130666086471955120e09b80af14121f443e988b524ae142c9bd402f805e10b6053926a884b191c2164403abe659fc5b743f391c665fa1f4d24728f10f4e1768c5286f759648c5402f805e0154c8084b30ce61bdc17e92d7101e57ca1bbc01318110dce0098bfc86871b44652431b8f8a3162187c19b0cc255144a784cb10c623aca5942c185da3112143c06900ce2dea139c6f7021909be17691c284b70ba45b54065988e0194622418d806a043407c8f9a82bb1d743b08c9a8243004c5d0411d8f8a2ffa08ac01317fd043e278928c80cb1b5c07b88a1118e1f8caf1406382f25a1202fc013181500be69780348027018c0098119005e130444292f70bb60bcc446883706fa04dc29d888324ae03340a9402f80ca00bc02f8013026e018c179924d17e64eec08e800280cb004c08c813700c60bcc02f97d7249d00be031801300be0dbc0ac817f107204dc017853b26861302017c05f00c6004c1b7815902fe6152009c013005e018c03282f3254e0d2ca1c83e880e31d949fa968d09aa1cac39494da802701c426088830026043a038c05f00260dec031402f80ca018c17992a7005e017c1b7801302fe01c49d896e080cb017c0098b00805f017c1b7801302fe01c414a806305e6407c81682c505860d1415682c1209e3d4c18590111f961afc07c8287031a16c440d87cd0eb22014372802f0e6224fc0328b48802701c41a18013022a018c179805f04e64fcc5f98003027a0476c0d8c228027045403182f306de0d1408e84c1254e220c446834b24ae20dc1be826102ba0f4c33c89490026120c5fc401389822214447806305e64a9c1a584fd002619741f086770241057603182f3022a0474260888d106e0df4130888324ae0dbc1a283d302ba18b4aa68c2a82bb2fec1878bf8823b018c02f811d0bc6311c09e8761023f61a4611411d80be018c12d8c930c96) (q (ReplayFast.packedGroup 6 0x17c6948870287b313bc36a853f07b112860098a7c81f70bccbae883125ee223c41792910be213f436a853f267256d438e94af0efe5da425080fb0e361c5c3af93210c8a21da3a2c0cb01a236ba3a1c0cf1c711cfe54a8a0f1525055607c81548e631cc46de473b802629e239cc01314f51cc66c38e068e4f40bc5ff471f87c2138a38ec53f2b591c4627e82f302321f92377ca9708b22a5206ac6d501a91bae0098a428dcb14fc36a84ef26f9073e89880a5039d19a62c086688dc313543d646cd827a5c4a334c58b0cad0ec63348dbe805300a41d846bda4b61d4233bccbf00262b42334ce09044237d2333ce8d1db236fc4158ed48ccb015c1fb465d874a0e9c35e464b801e56aa21fc43f12c917d62da862b032618242fa92f32d3a069c2cf92b3000e199421746499c9e3b5424f8ede83db07b47078eab019e44a231ec60905fa08122e5c5bd32d50fbe84b8ed9044243ea012c02507de383a15bc5cb1bc907460e882b687df0fbc894405b80b63fd22f4d185019e3b4a2e5ce6501823c42011c0a51dc2025c01145c7872209fa2d6cdf12dde17143a841c99d1a3b0c0e48dbe8b4756bc00845778e4a34dca8544af847e08ecbc644218b7648620dfc421037e458c0de9096837f06fc21041e1895e425c6fa81e1210d12be25781d503ae389a257d16303b2386a0dfc1cb0382421a0b4c1bf02d112367968e3d045a3c6a211d093231208b476941bf837e07040e68df4837f425c71381bf21911086864905503ae42f21fad191212a08b476b42b7856e3aaa1f7c0c91e410f06375924083db07b406980cd1dad00960128e250196373202dc05b1e210a4e19586c705250bc6a8183ed23e907b66df80d11c6107460e88dbf018637320e8c0c7019a38f2035c61b077d016e0638de4808f17643a6805a804b034c0638f2a80470094023806b03da01ac0528ee1213a008c8c9822121fe08dc01bc0c51e5d008e03580250d5a427432a80470046158424683ef231e02947708221013643fc20085bd2716467c610849f1f3600dc50f93db324901ae023802d007200942e081a703f20294770913101863cbc0e7809b04d24f2c54a404780d602947708e2b0046158404d8067205a292c13b8184805b02948714025804a464c0528ee12336108453740258aee0294770919b0046158401283f5232e168c023909d03ea51ac8c7802d0846242403c83d50b5a2104112889f1be243fc2e28233233e1e5c8668abb0b9a190431e85e90d9a21da023c0a51dc208b48cd4025814a3b8471582f11c5615dc0e89197004a073425740258aee008c2b08a05233a07448cb85cb2336168c01283d50ba238ac0528ee10782226c44e880b107a16b48c785c7008e069c0f196dd219900962bb80a51dc2466c0118561004a12320e8c5d11c5615dc0528ee12336008c0fb86af03a20fb48c7842300ce292a2e8c0a50ae33b842b8919a8aef0294770919b045644c2251d1313196466a1fac6af07ea123220fc23321990f0634596da86f7128c86642f181823cba0f6c5c11be100963448e2b0046158406791930d5e1a9c8ce802508621212012d1971c56008c0f6861b0b96168c012842307be64144ec883b108221dc43d88a3113e199c32485ed0bd21c6429c81e10d9a49420f6d18f241a15c20e8c561091a15da03dc6ef0cad008e53a80a51dc201ec011913103a2030c8c98f2f00a207b424080a500ea00e487141ed84da026c55b407b804601ae8988e2b014a0334770402380f609841bd865d014a3b8403585d127ee4cac2408549232607b4ab9827b0c96466c35186ab078246748cb918f083e00b46108a9514962af455d802305e213bc36a81178e32045a325c0a51dc203141128c691e5d07b6995854927ee0f5434481b90c1607fc0fa81ed232e45ac2e1909d219a00ac4f6889d100e654c14a82a513091746035837b04f201e2035c0a51dc219741bd8e2b00d612042bb406b9c560294770837b00d6466c3568577819e464a035ce2b014a3b841bd827900d6108c8c788c10ae308b484e437b86f61972257c23d21990dee03d8571014a152c3b587991dc21e6c2de840121fe088484e96fb2bfe37c48b58f9b025238aa120c0691491016e3a2805a80d7292c0358aa4835301a4554419b85f61d5a059c2f3178902c6278903480f701ec0588a75205a05e40d491310482066c0b5918b069a06a48988241033602cc9f180a5323e076a0cdc19b1e5d09060d49131090207448c9419b818e030c0cd41a9a05a09e40528ee12d760904797816b046e217c87f837b00f238ac110909d1182481c0d4918f2c72467c7cd849f170d0dee0528ee10902464c1bd8435819e38aa1bdd7970072088484e4241848201e40608e2a848312040629192816301ec53a80b1226240b40bc800304ea29aa058c003205a05e4058816b048a462c1a687b70eca15c2058d02d02f23cbc0ac82410162462c1a6ca6b2e8a29a2058c243046a08ec8ce90ff219a01f4027834d0162198453e434d8f9e1f0cb6a81b904fd09061b591cf17c208e434280ad0cee1614149885f14d1077e291852106d6535c3da41b18a0a15da0cdce2b10863b8208dc1bf219901ee08d819b145a01ec5358a690cf246743d08689069a462c0d88269226101ee03d864b15ed06c6120823504763cbc87f90cd009e18842e881b10cd1) (ReplayFast.packedGroup 6 0x3412083ca6f1842020408381590ac2018c19c80d507a5041e5378c21010215840318339020e2c34b748b32820f05e4c1040ff86722a0a078c5e109f202642a283ab0da24f145928175084e03fc07883c707921b64367863b080d03763238f011dfa5e5491a40b38a5a0372040c0b31812029405980810682049c0958caf1546318c04d954d0fe64e540ab81070e3d055e6318aa3027a32bc04d80a501f24c541f38e59194e4fc428293f71da252fc661873508a25ef2095c0a5016602041a081270256026c0ab8107a3ea621c3828369020e5c8c7808ed1289651020abc0a50136352c2aa84fd0e3e14f40ab876304d60c7454980f92a9a04f472c87ed0fe61fdc1f388b30a364fc42e79395082a3b4464f8ef50e6a11fc49b8002863b01a41d58dc729063bc2135c1570ec614f4052809b1a96152c9fb980b04d603e4aa6813d1cb21fb43f983e727e2173c9ca8ed10ffa32ca135ca9d100e2a5a0abc09b014a0d0453f80f91cb2053436882d127e21fcc62b8f011da24e549fb8735126e3172093c081016604ac0938aa3198e318c2a287c510e6330c8fa831d196d049e38c812b010202cc0ab8c0b2fb621cc8fa854908a22fa4135831b00d20ed40938a9c876b150c27e85e12c36503447087e9109a12e218dc54315261f14650426b88a21524bed847f04d601a4535812781322bf409388470fc612e2135ca93063a327a0abcc0b04d621cc8fa848108f60c6c1da8157152d0c6e54e831d196509ae53f831b01aa317406f871e82572ffc059c0b30e75045eb919231075203b4095987481671d7c040c081181202cc040826b195e045c551426b814a0204059877917fe191c04d85691dfa235c4708655253e216c437949707d6196c08b8a9708fe22648fa873f0e3d045e3238515103a200a059c0810ac202cc0178a9514b20bb40528116816713f4040833d1542331c65680a5013239cc0bd80b310c20c5432a84c11df902ce5508cad013239cc1378459100e3bd442e856b0ada4cac65280690e06371c38f871305a260f2040c73b016609ac05986890102004c1f182f30e72152c05281171562602c1f28aa487c70cf455d80fb8a5a029406ec6552fd902ce0408013016619dc560847f23ea21d406e8863002611fc8fa887501ba2ae4052888904d25a54323846b1d6e3bf455586a3113103760098ab9067a4fdc5318ddd155502ce04080b3115e004c06e8ac5123a2b5407d847f23ea2b3206ec01301ba1d7417985f12eb9037655b8a35062a2ac2059c081002602cc17980dd04d22b1456a837d302216cc41840dd85e6004c052826906fa20c444780dd022f026ccbd40dd956e29745589811267e3082059c33d0e71020639d80b3014a0cf42a5808108ca09d434484310ab20bcc1be883110664e5406e8c2b102e16cc321809b102a125477e81450f1e376a06ec46500261984c078a6e8167020413587388103004c040845f01660cf413481171572298cb4a806905ca377406e8d9f15920f8c3ea411785e613e4134876b0a96117c1ea843106fa20cc3eb8443022e1b2c181879522e644943568486888709a4615809b01b910ee90088648167004c39c80b30eba29f2059c013087629ba040c01308860cf4052826901022a9455480b301363b441848eb6888721e4221932b0902152443d8459111321ec052809b1de921ee0098abb15722af46798c208887004c5528aaf08862ab243cc01315aa2adc2218ad290ef1cec54f487587c22b22439c71f01aa29aa431cad700263312430cac3002632d242eccc100262b4a427cb27002628fa425c7250a0e25c4162875687cb01a427d82f307c910ce80d92bd08650c2613c8308908b5b84b7340d19dd646840689132908367545f4412ba75a04aa41fc561005d20be2a394270ff520a613686410caa3cd2413caf12f861f1a399c137023220022a9c33f005d13361e2845f0aa613f408c80af203610cc43087330999131e19c8a8488ef25e409c43e588ee4c6c1f285e1098e20c240bc013155e2b645628ad5115a0bccc44884e901714fcc234807880a19845754033806648a218bc763062d17c62f8882e900b2d045958b33167613bc04d8702899713f417998512a462384265954a90071cbc06a871e900313c49e780f91ebd1ff639a89368dcb064c37a431b8026151c18d43d9802629a21ebc01312150dd659080131471049658d8013146501d6247853f0dca1b541ec871d0582049446b88e110e621bc1eb4053a45a125403c807529de014c1ba47f599321f9c5a847e5827e102a3f0d7f723851f6617a8c088fa716242cd870917a11f3ebc18a8e8f9b2b64546835314791f2e6f68e71019a40023e4d961201e0aa47dc45d99bc6398c0608f0e845f4b74a40822e841b5c8c106820307da1764901430daca60c323e3c119026e61fa08ec54702391f0e0098a6c8f7b004c52b47b395a2298455b93d9158d09ae13580130f660df43ddc2f314f11ece009882f14de4a4442a847130491ec655c83eb15811ea63d4873b05e64c6a3d4c01314d220bc94880132c3629ba3d3c01331251e861938dde8f3b18fc2b44777802629ba3b9c2f3002630ac3b4d34915051d7e0098a7d05e6004c9a48a688e9b4d2454045b3a5ee223c0098a67159a1b6c07e85b28e3737e47094717aeea508c1f547038a7a37a2322c0131459))) (q (ReplayFast.packedGroup 6 0x1a4c3a8a7081f700ec04081792c320f9c283946301f50f9e04085070076518c55d875d02ca29740bc96852a7200d20b2c03b010205e4b4280350a0e518c17c80a502ca29bc1a183730caa14b48d682c315590dce040803b02f2137a1a1d52b0e421d420b2c0810076141ca3181792c320baa01dc165002600ec606431b8c86531a01dc08102ca158401d83e7005d00ee0b28081007620fc2a5980b27ee5ce4228801309920c7400e8097022a0c6c65c8cb118b6190c20286cc8637123c00980f9029a1fb43f988591802004c20295df116e317201dc165002630340b28561007600ba08ec13702a61fdc47183ea8077059401d811d03ce05ecb0c8342807700ec08ec16504de004c040837307da047420385070a920da495f85250ea10476040816506e60fb407c811d0132004c17d861d06350dce13780130d961bfc1b9840687db0594137801301020fcc1f68407984232f43e28cb887db47d41b4972307da1d421f9c165023a026407c8013029a1fdc4718c0b07d71e74001411d82ca004c655811d195900ee0b2808100760f9e18e834380260d0c6014373878621c43fb87aa868703e408a86d106e50bee00983428077020401d834484b70f0c94e80f910e2096cab042eb8caa0836296904882d713b4381416781da12ccc3e416594d602041068a6f02ca0d04935817b02ce0294086809b30f639620b2c081041a49ac0bd82eb0a9629bc2ac84c9069a0294001809b04d2190c6a68eb71dd63bf413f816502d6090c27396172f6a484c17d81b32a0a1af21e9c0af28aa1f4404d98ba85d729ac040820d24d629bc0bd82eb06824fdccce80a500f209041e4c09b1b8d0baeb9c847f0a96156419e876b02ce051408680a5013609a46a68eb71cb21e8435682eb2d4e449c0f98dc70252288a1e3c0a50caa0b0a1dec6cb0e810ede3ef817b0a0e112218ec369062f1bfc82542ed876e371a175c09b04d22f647438ea50d5a197a161c09b11710836535820d06910a261728a568483019c120420d94de08340bd80a5013639ca106c08114de0d14052809b02560294134809b1d6e00ec10691f506d21bfc107c6af0ea10836539809b063a29b201dc50714064cac24085c30c0e148417d82c3055a1644a2984e509c20ffc01d83f682bb2af43118a5c824f22dc6894107af520832080d84b146902062b08107005e049c083808102025a141c180a7071e05e42a4833906ae119c052815d105e0a246818b3129ca31d20aec54909fe2d44696809719320d4c1074127820e1584017810701020404b42838d02f20ce4052812705d602642a484ff23ea3b440ae8f0105a21c1cb828e59077a04a46e342eb814a025c768815d15fa31e42858b0c824f02040809685014a15241ab8339020e0e0c053838f071a05e427f8097041e0fcc0528ed11d0e3adc0ae821b1e6e049c30a8ea4841f3a6c75698712ae1041e04081012d0a029c0bc810715ae28f41078a6323ea029415596950792120423f8aab0dba2b04034815f20360a8c6da420f81020404b428179020e28f456c8383071e152419c8357151a1f3405283c7027e3a6c3fd820f10460c5a083c08102025a1405282ed020e0bac053854909fe47d407d84810c8e026c77e987108d22192176c0810202041c1759685071e0e3452e82ed224a1b5c8c080a5055611a479b42ebad0a029c0bc8a3f15b6299417687cf2d0a029c55d838f071a15248fa84950ab20294155809b143a3aa419287a104da11fc569410781020404b4280a7071e0e340bc91f506720294083809b0256120423f8ed11d6e057478082d12f66275c00280071b8e02fcb4c415da3ea1b2c39a972324623f8477c4107957a2aec51a88a9150504061758561005e02041758107067202941e980991ce6040404082eb020e0ce41e9815d02f2119cc3443e1a8f202ac09d43d3814a00d46818c750fce5a5459881791ce50f263bc812a835f3d4c0d7904e85d704044058107010200d456c8ab90eba0bac53186df299e21ac46e86470f090f1e0bc94e514790bae040810702021de417583b5ad2a029455c80350256586418e8aaa85d704040838ab90102191cb4a80a506722a3456c875d10161de40bc8383147a1f3409f840b1dce2b0432a867b08fe2264772846b155504060408107058200d400e82eb021a314405380a501b65a540808e4285d7123c040833f067234b468087f5193255340bc8763027a4c543f68ce50b9e06c468b42c195720b0456b854b014e387417580a5006a0434aed969501fa2aac03483ab1b62126472842c1867e2b5a0bad61908fe2cb42bd8cd8824f029404d8f00820f02040838127067e029c9f7810d014a00d4274809b01b61b6c17680fd1c9a207c72b838b032e1e3c7224127824e041c04c83e10102158403180a501f2396473982d1059a0b0c1c78f011d0e3b4475b873504363cdc77c8ea502af16d4ab84127810200d4093810715b6029406e4127810200d438c8107010213bc29e812702ea1c340ab875d0daa1e0416088d711c2177c94f885b10de525c507865b302a0e3c8a086930f661ae4ac5848104d70fac55341758672029406e87ce824f041c093808082af57bc5324127814a049c06ec6d501360372093c0a5147e05e404d81272c3204ae32a852d1df9049e18e8aac820f02042b08a6f0aa629bc610810701aa) (q (ReplayFast.packedGroup 6 0xee48089030075026601780af1096177c283809914de034451f8a2f11ea23cc0288a3b08e203ea068c02f109629bc53d80d10e4a03fc08bc521258903fe2ef85070ade1144534800301f709d46f340d1aace00ba057c09914de00bc53d80af01a228bc052809b025660fc38b8a3681a300bcb158a6a815f29ec04c8a2d14f202bc29087a9005e4f8c00140af85e613f401787a9000660fc99580af06d229bc5368a7100d2045c70f82d113ad02be9958a6914da29cc03484ca813329bc0178771014a026442599d52a16009c1618a3e81330ce45358a7b145a029401796551e320aec2a482ad057229e41798ed123021b549cf4081805e3c24b0c827b1e0a0b143e54051a832498c16282ad25c100ee3018138805f1584093802f024e03fc01d9685006a014409d83ab07aa0264057405181fe05240938051010251f406880fb02ea1954c7a83b30c8634aa0a4c08101fe51f4228812700a203ec59a8cd106e606c467f848319e103fe0938561005e052401d812701020c7401a80970ea6052407f8126829300ec1c6812700a2034407d8081027605240d4820d026e151404c857b2c3a1fb43f987f7240a2164471831b068611c431f84292a3e0ea43c286cb2e460dc401a434399c60f8468a431b99ce0f8468c420d8a8a2d4c5a78af3013211c431f80f7029a1fc43f987f710d6216447194cf0852547c3be80348353151428385c313d22cb44f38bc7026e15ec3a48cd9171611fc4944149827600ec1c7838d024e014406880fb01020c74052803502921954bd88c4e8293170c59684890e6504ee0288c2a824f014453e411d8a8a027418d40d7826e4c4a057d685010200ec17c83430a25014601d8051015e035c04085610ef60f9a028c0af0ac200bc01d80af00a203ec0408339063a00d457c87e717d5035e06b80af010200ec2b083e7015e03fe07d80690e662bea06bc051181d034601d842d010102be057808101a249ac17540af807602040689685006a13c4247947d08a201442aa80fb0a0e1f7c05780d7023203fc08e8aa700d20eaca688a5f05f20d0c052809b1cd103fe04080d124d629ea06bc0810a0e00ec07d855500a20344a3e84512d0a00d424784f10fbe02bc8fb8533146628dc379806901364a02057caa5146a2ac408c80af0275034607f80d101ae049c31f814882bb033471a414980760e3c05380a50caa5eba093c0ff01ae034401d838f00a22a94034812702ba00d436e826d1c29049e01d80fb146a0e0c05383391506195429683532345035e06880ff00760e3c053805101f628ec0d4811901ae2984a6880350dba1b2432a852d05561c6a06bcab7014a0f1a068c0ff00760e34028808114de034408c8127023a035c8fa86dd0d9211fc55380690791035e283803506860524034846b0756534452f88f711f211fc49480d68293141c4838905154e296c23f94d11252090209dc433078a1c54a47412781a229bc07f803b07060e3402880810a0e0ce418e80a5006a0d0c04d811d024e11fc09d806908d60eac288413b920e2414540892906a601e41208dc0824f2a9c54283ab06a63b8a08ec09b0c8e150c3ae84590882102a06bc0791c59034607d8a2c80a3083401d80512d0a00d407c81b101a215141b9855501f602640a687f711c6035c3ce811d167210141f540d7841a1584017803b01020144b428035036249ac068820d0a8a0dcc19c80a50caa049a028c03b071a083406883730102141c04c83af301604ec44c83cb08f61524055814932a200d407c814d0fe21fcc43587d70b5e0ea4bfd83f700c2014430680d72e7e107472a43af81a20ebc01d838f014e0dcc1f6c0a50caa5ec21d7c0d1041a026401d80a70a8a0dcc07d83af023a03ec1b980d1041a00ec05383af013215142aa80810ac22ce420283eb07cf0f9c01a43eb891e03e40a687ed0fe205944358b13299e0ce457643af9a2615ec5a6420d810200ec1d791f70a665a1401a947d08a206c493580d106e603ec1f5875d041a1e7431188d7240a4b3c51b8a5f29ca131a106c03b010203ec1b980d1075e49ac0d891f70a660fac3ae830f298208321f5ca3f15a62b0c20280af129505262e58148878f00ec07d8a3b0706029c19c8a8b0caa14b41a987c0875f03fc068803b014e0dcc1e3430f94762afc3f28a8a81ff00ec0538a7a81a303ec01d837301a2020407f926b03625a1400e803501f20c3c67e8cef1666198409b8b9081ff034407d803b014e03fcc05813b0a6615240558035075e03e459983e9826e0fa207fc0d10102158407f83af07cf0c7401743af807600d40688373061f03e41d740ff8076029c068837301f633f46778b331782120a068c37301022adc068926b03620c3c55840d1810200ec1b98ab701f628d428380a7071e0e0c55d830f1562602c09d83cb08f61524ca8803501a205741a980fe861f2aec07d8a3508ca02bc18794f50a1e235c2128f2286e700ec0409619071a170a0b2c76102c903ee1b983ed010200ec07d83e707d6141ca31817908210dce1f6856106e600ba1f6c0fb14f90fae283946318a90f9e61580fb807605e4c1080fa82cb04f43ee4127812e123c07c9317029a190cbab81270fd903ee01d808101f61e8c0b28967090d059601d8165010205e4b4285071dda03ec1f3803528c629ec2788a57299e21b430c8a6d0756) (ReplayFast.packedGroup 6 0xec09b80a5011200d49e787f110d628a42d740618166014432a8505007604dc04480a5006a0144017861f0f8e03e439993cf06960b8403087ed0fe221ac2d783a901721ed43db84db09c21cac1fc83fd01a215ac1cc8563047215e2068c089067200ec2ac95db2d6e0e3c37a809d059a035a05cc03b026e155c0448035091e00743ad87dd082e106477e40b3811200ec01a801d005e58ac059861f01f20fa41a580ab1156022401d803500a200bcb1580b901661ccc00e80f907d2032409b8483012e33bc8f78cec817333f406a8cfa81672cc406a8b32811302cc017808924d6516c0bd40898166014401d802f011205ecb4298830c5e0d2c30f80fa811300ec04480b3005e02e427f80e3086e48040098476817300ec04480510c5e007401780b306d603e407180130a961564991944f097e04d40a887f110d62e849ce8c08811302cc044802f0eca152c068408981120ddc01d408980a200ec39780b90c5e5a140958088817300ec044815900a200bc0bd80b931060d2c30f40b981d602e436a929c817305640bd885d1b8603e443081b105f5022639780510076022431781e72d0a0144017816f0167014401d826f01ba02e402f408980761504028801301122c8c58e892f125a11c408a854b067a2c2c1aa87f10fe62124435885901e2577c0928405016504560098b1d0a821f1442740fb80262c7424e817b04b61dec39b81250a0a4952044c115005e03ec08a802f01ba014401d87650a9653141b584d509ca136ca2794bf0112114409a801301f2000c600840502390456028802f068a029432a8bdf18ca59541228981057503fe2bd8bd281bf4f7406f40998e5e026457340af815e1cbc04c8ae881d704dc009934b1959037e09b934b104d035e32c8e468177191c77d4051805e014405d40af826e4f749a58bcc81331274386810d2aaa251202cc57b1a2d014602c80990076037c01a848f067e0ce40758545005e60fc07c8051026e4a743e380d726ca1b2c17087ed2e7602bc6728c6d18fe3352028c09901be00d4017962b01d660fc07f85071096014405a85df0c0e24cc1de893881ff016404c803b01be00d419c802f2c5603ac23380af26262ca202cc0990076037c01a833f01d600bc39780af00b204dc06b934b1835037e09d809880b358acc1f849d0e5e02740aa8058815f0cfc06f9618813300ec075802f002603fc05783450eca4fdc4c380991946317c98a8cba81ff1cbc075803b002600bc07f83450eca4fdc04c871f00261dec5fe40ff8e5e03ac01d8013005e0cf407f871f013a055402f40eb822a03ac01798e9184d03ae07581150672052408b80348293045409dc02f2c5660fc056968509fe15241c78679272e5dcc3d682592c91045e017962b00761b549a680f9253a21c4ad88b0c822b03ac3bc813a81ff152478c81e680a300bcc1f80ad0a0e014442540eb81ba0cfc61440dd822a00ea059d80b163d00ee01d80b301d603741a387790a96029cb4291f70581037606e802e81d700ec017834101bb02cca0e8a78816700ec01780eb01665cb41a340b381d6037453780a5005e0d7405940eb80760d2401783410a963c64258845101ba29bc04d80eb153a28c4136836702ea475c54b865b2fe503ae53780a500760bcc04d872f32f5037601d802f0177038c057939706810206136913e80b32cac5a88069100900ee017803b02b20164040854b067e0afcaed8575239a608a040c08100b20baa040ca6f007600bcc1f80592c32037405d968509c603ac07f83b514de0164b0c802f307e00ecb4280bb09c6037407580ff0292029436a808081ff14f42478aa1153e2a5c53f95310e7d03ae19c8aa1153e2a4c54b809b08ad02ee02c80dd005e60fc01d8a6f015e02ec53d40dd805e47dc425947d0a421a94a8540bb9072045a02cc0590076056419f817a816f177c5f1405981ba06a407f838f0caa02941c18339005e0e74ab286850a5e1dbc27284e10e56209405b80bb04321bd412b82cd056a0164075819d250503761a2802f283a0d1401780dd02eb0d9cb4540dd82ea03fc24391f501b905d6017817511a206a653780ff071e06a432a80a5067200ec0ac97b10a862a2c3b0830e83530fb45694175807604ae0ac817a81bb03fc53780a507c621dc09580dd273d049eab9834481ff00bcc1f80ad0076056433c80ff0a0e212c9f4949f0a42229c12c40ff805e19e405780ff307e02b401d815914de049c2b5856d02760dbc1c78383272e0964bbb875b0f5a138c29e81490c8e29e436a878511c2216c4378a0f04d5052656b8ac3099a2ab209dc0af0689049e0178679307e02b48fa8345071a0e3c1c187d30d721adc2da977681ff02bc07f4117951a130c56040dfa656148401780df09021414c1f80ad071a0e3c1c187d30f6a5ddc27085ff07b503fe9958521005e4e5c1a240afaae600ba01dc03b145a00bc1b581df17ae15ca01dc02f0076152c3b280af01a3212ca8686f924761e52057c03b145a0cfc535802f27e605bc01793f3015e034207dc36b0d0a513a068c00314f20f9453640af94de152c282980b297e1144134809b000629e45398a710c860bcc29e840506fa601c215409989fe1c1421d403b805e02bc04c803b146223d44798c82807700bc42587250a0e58ac481890100a200ec08b856e80771c9401d8663090d))))) (q (q (q (ReplayFast.packedGroup 6 0x268472e406d94f604fc08c8c1b00da200208bc11725150386047802f0e4a0d843da852f20ca19fc3419565015a0be419c809d022a0e3c09583dd01c2135c0bb82530cd6047416792b30e8e074c4ab412b8a5e149c29087250aba142472e822f02e5038601782f920ca04541c7924501c200d208ec02f071e0d8483285a3004e108405286f481c341941b0853509d64714bbe88830d96495c94885a301c262dc21081c314a104561b088ed112103fe29c9264811f00746028c0b003a04740bf80ff011e358c53584f7305e2204902811517d22db41a5961f15ed045627b982f11064a4492b88810a72154439287612bae5094956816525621e0c07686cb083614847798106811f29ac00e811d09ee60bc441929124ae14e40bf80ff013a04ac5f481150a061a6404784c10f05023e392851902a6023c32a990b0af208e4a924133aada37f4b80412b89ee184c5ff411da88a210407f4115a536220c92b9291205e308407c93a31ecd03fe07f8c08820f0384610409d803a041c04e802f023a285c08a411d85ee491401a8339003a0474365813302562a2494e8b108257047436582f7248a00d429f801d255a238443782f7248a00d41e1812a8267047436582f7248a00d429f8725003a13c4b14875b0f02238443784a505ee491401a80f90257244408a409d813a041e083833905ee00bc922803502561b2c0998135125629ea09ac2f7248a00d429a87251256569c4419291255a1e04517875b29ee5bfa099c107005e04ac37e86cb05ee491401a87252c520d8c099892b123624640a341338eb6239a095c107005e047617b924517a2045208bd29131d6000a08ac7252aca0d840568f3c81c304f40704107868a507405940ff8e5e02ca07dc9df1071037e00980d48167037c059873881bf02cc0178c0a8167037c0598a7881e300740c040eb8172191c54a40df805e00741a286bb005e037c059801d02fe20e451640e5b072220c42a85390c8e026c237951f0171037e059802f14d503768178e2e8167004c0178c09016613d4c7c8883205e004c0178bfe81a3004c04e40b3802600bc04ec01d180901862a38060805f00bc53d809d005e02cc51e801d159e14e42f38ac108c650f444188550f6102ce068809d005e037419c8a693072220c94887610e3a00d433c836104f602cc4a4820911e9037600e802f14e9034601780d1067229a204ec02f14f6056400e817d023200bc19c809d15122a34c1c888525ee4ee452282f701ba3c2454540ddb072221c9ca88832522190423c877f29d21a7204ec159003a05f401780d114ea29e429c8761267a02e436a8001006a064c13d88fd0139034600e802f01a22b4456780d78c8211e427b85d481a31d8406a853901a1035600e8a7481a35f8c05cd8b9307102d60009048816719e41b08949013902be3089125325604a4b778e14813b19e49cb83612aee051c29086e0813300745f94089a27e346c8854055803a0ce45f94051843a442a017c02f0672007402880551a4e3ff464c4055813a0074622846f237e220c92b88552c3a145c4a34051805e014404e833900aa022423791bf0ffe220c4e289c324ae58740a6813701f202bc58b408980b2015604e864702aa00d473b805508de145202ac0a51ce6007419c89b713720222028c02f0caa0274052833900a2015423787ff2eae3bf202ac655003a349402a80b880a300bc32a809d014a191c7378051000500be0529817013200bc19c801d071e05f405a80b318ea27dc4fa87ff08c611d4676840f199902d663b89f913f61ffc2318cef08ea103c66740b38a76025c0aa9839006a220c92b8355135e26c409940af826600d204cc097005e00740528cf719f2055401a8e73003a27c44f78089826605f2030cfc31106495c9488f6480b3007462340539da24494115917e80a319041c78eb2805f0ce400e802f304200744b5833900a233d467d8fb718e501461c78655014a1904759402f99f233f49bf8c76803b00bc044801d0a0e0144053925480a30224017801d1ca6022400e850700a200bc31387252c5615640528e5f1fda00740448507005e02d416782f9071e0e0c3729702807703e472a401d805e02242ac801d0a961d9419d80a716ba15cc15f84cf2d6e516200ec02f011201442ac801d23ea5a1427f8549070600ec07187b50f6e1384394874b073a19f424a8487082614c407296751afa48842db870a807701440018053007602740298643014a014432a8efc80a7022405280510caa00742a483572d0a0e3c1c684ff23ea00bcb15855900c2016423d8053020e185c04c8cfb199a2e3cb4a89430bca3bda04cc051170a00ec04480a52d0a0e340288099171a025c17a8ec8813300ec04480a52d0a0e3c04c81ad04da3ac204cc08900a220a2030c65516662cbc320808080b300740288003011247d42288051007620a42418cee803b00bc044962b007600d400e80e300c202641ce8058813302645824059826e037c278805910fe03fa030c0af15f62f2c2e98d00803b022401d8035005e018400e80b281733c4cbd8401d803a187c07c83e906961b9a030c061016702cc01d8089014a014432a8339006a00bcb1580b901a20274c0640d18076014401780892c5600d419c80b90166029432a838f2f6102e65a58b4d2dd22c4a030c0b300a219540308051090e) (ReplayFast.packedGroup 6 0x54409041558c56170432b4153ab3e5fd20a8c02700450536a14916a829311641e9404783de011a030c22b00c1051e01389c0827f009c913413d804e49a209dc013051104d617787d8825763843f0412785e2483208fc02705a904760138468822f009c78b4115804e6302083c03506e9040639183c081ff009cae340ef804e0b72075c02705b1039601382de81c3009c16b40d7804e0d1a06ac027069103460138340817316741044099804e5a9a047c01d321101c6013921480db009c6d3406784c21fba030cc3b0d3501661b08786807b243c0f8402f86de22ba013c027067e007401e8059004e01843b2802f1aca0cf419f801d00ce1cec9da806d04c24f8c9fa817f09aa023c382854d00e2420c00c818f01a1023e0098a7305e64aa2036c027067a00bc009805900c24ed4033873b09ea1d94c4c853727c60402033c02700c21d949f4805880c300bc0098027067a29a4017801300c21cec0338881253e5cdc53e406789ea00bc013833d0ace14dc3b94061805e004c013833d14d2009c19f833d005e0164cce806104c61baa030c0130ef20184036849d096656749f888fb1e15016602c802f0026019c6f9837d106a4b6453c800309ea023a033c0130f75016604c802f004e0cf4a1b945b00b20d2c1ec80671f3d02660178013004e0cf4534802f0026009c19e833f069a3e7c4168835253e4b64250802f00261d8c3d28003097a023ea6c8a6e80db20d496c988a80cf004c4168835240a4b648e292cb147101860098379069e3dcc52a4059804e0cf419f84b327e24912017c027005e0cfc535402f804e0cf40178027067e14ec02c84f30ace220c92b83cc80b304f429d8027067e4a6c44192572a9a054408380ed0fd63272017c33f17d1009e017802700b1017e1a88060805f00bc009802714f500be0138c0b004e29ec01383390759009e02f8027003a00bc624405f805e02640178339003a2fcc00e8a750eba007409e811e80ab244c00989cc807b01b4602402f805e009c2508054805f00f402a802f003a0dbc0bf85390c8a0d4466b805f1e4608a41158001063e399c4498fbe80ab00bc19c8a6b005e0ce401e929b1106495c81788ef163900be017803d14d24a6c4419257205e23bc586403d807a009c2508055067200f406a4055807a00bc0138bfa807b00f4009875d0a72015439d80b90c8e29ba02ac067007a004c1b7875d00aa007463d84f7305e03fc44686cb106e3db47b98a4280cf00bc1ec803d807a019c19c875d0a72023c0758a9e811f019c19c80d680cf00f43ae802f0a72019c54680b90c8e2a0a033c02f2536220c8178bec807b00f419c806700aa29ac00e8339030a1bfc28185392536023c441831f252228948e380a51e463db431c8699046e642a06bc0d7253500f60338055005e2fa437f82f933361d442fe860714d21bfc17c92410e2a140c34c93910a7213dc94d92a111060d2c92b92910f3e3c8c0b881770c720e3c059947f007a09c2033c06701c20ce40778cbb01ca3082077c3390eba13ac07f86d5181103860338345005e00d4275875d238a03fc44186d524ae2a34b62896e80cf00bc02a806714d60e8406e8c2080cf1d7419c803505f213ac07091c501fe2214365884925ee666c3a88a450bbe181c0338a1b1501038601a8339238a220c92b80f90505035e393888281ab009c60640d1942610bcc8540b3ad423cdc3878f34815f3cdc7ac96a0813b2f646408f5c805f00bc01384f7305e220c9489775185500be185802f0689017e46b8cc911c100be01784f7305e220c948977514dd00be3b0853900aa0a5409e84f718d64a6c02f80ff005e220444186cb01da03bc41092911e4616ac11582250c220c6414082850d7e0b6c40d87590dc609ec057408f8a724a6c00087ae80bf13ac0474055803a017c6238055004e017c00e8c488133034406a405580be035402f80d10006017c02a805f003a29d43ae813d1fbd018641688d5240a4a7c287850d2e3d017e030809900be29ea04cc00300c20ce45fc937f14f5023e07c802e80c3018400185390c82247c7914061804e1284047809906720184545929b110640bc639406186720184534409981322a7494d8883205e32aa04cc06114d5023e06b8002805f64d4c174027805e037c013406d802629d2017c02706de049c0138739004e0dbc1a280b30e4a000ca92865b0d0a004c27b982f110e4e54c168a70804f023c01798e9004e023c01782f9248a00d419c809d00da0264832865b0e4a0d843da9565003a0384056845d1cba26ec23089b281c314d427585651106495c0708115151e62a458b41159cea099c09940e1951662a4589406d811e00bc1b1978d0e4a58a43b7852f004e0be419c809d003a559408a8683015a0e3c09583dd08ba122c26b817704a619ac08e82cf25663f1c4a8402780da023c04e8117005e1c94ab280ad20ca1a0c33f82f9248a00d419c801d01c2311c73a80030c82099c01340e1803a0382013d065278e1d442848027084204d41c784af203e3f640de8fc4826b007488f907703aa29d43998b00822f023c01783632f1a1c94b14876f0a5e01b417c9245006a0ce404e801d2aca045434180ad071e04ac1ee84d702ee19ac08e80e18d964accb88891080db023c017872506c21ed4ab280ad05f2491401a809d01c2045c5838b7100da)) (q (ReplayFast.packedGroup 6 0x42a06cc6550f261e3c06c80272982585c14680db0a022904217810b96de0e2c04e40d988e6628205dc27702d902e605d80b908b2118c67a40bb88ca11c423c8ce88173343c2378cea8167007496140b1a15a08ac74440ada1b23a72051d1c525f202c201dcfcb20220a7c827401b8076006c4bc409f814218c2044c72d0af900ee00988fa803f064c06c401b8036007c1c58193031e26fc04e401f8036007c19d80db0326063c0ca8b6f0f1e00ec130838116ee022484290e90446456a044c193031e321c4ba403b803e006c06d818f032a2dbc3c781931f165b04b4d82971a365afa00fc95b0076006c044837f003e063c0c88fa7129900ee0c7801b01120dfc00f8191040a165c2c4809f0c1200ea044c01f031e064404480a30c7a027e4d0859b0b121c2c04f899a8147064c0c78191129a095404e933702c1027e0c9818f0dae4504886821b2155022600f85970b1200ee3288193031e268400186410111007e00d8597031e16240ca838b134209ec32880030c82456c8bf82972151006e00d895b0326063c0ca909d229e354c14b838522d5006e00d8193032a0cb44ba401b8326065442f4015828e04f4cc681a6801b23f400d80dd124e003400a83a3003e03b425b8705003600ecc7d895e803f007c00d80dd124d007e00d958f0075006e006801f1321003604f800d13aa004c48d400d813e006c006818112f600ec009883911e9003605c800c80370454006c1f1013e003400d80a10b0e165432789d51392273ca5b8902813f5b5c00685950b0e195c04f81510355027e106805581660e3c0bb403b8076267200fc493002b005405683a7074a007c23f94e0803f027c2ca85870ca25c9c0904015813e00ec05683a70146015400a89d513a2272c4e486d5137a271c23e809f014600544ea803b13a2272c36a89c90b32161c38485950c9e4bd44e74015802600541eb80bb015a0e9c23e801e817700ec04f85870b2a193c08585990e125c9405d410b8026027c48d401f80aa25f44de8988802b027c01d800d003e006c00a891b122e1b54486405580aa028e0858913021604cc05181530c8224520a9c5950b0e027c05186510243166401d8587013e1c2405dd1b9331e009c8cd40a38266042c05683a708fa02ec04f800d0b2a006c2c380a30cae048401a94751215048601d83a3140e04844fb40bb8b3200ec2c3809f0e1200342ca801b13c622c4051865713b6026c05d4133813e042c48d4121813643e204fc8fd002625ec47e809f021704844c8409f807602b41d1800d003e006c2c78587002a045404f847b0c1e042c48b890d033e242a085c1150076004c099810b13a104ce08a803b0c5e02b404f96d708f60e8c09989f32b862782099c013015a027c23d81150266042c4e341338b0e163c08a803b015a027c23d860f2dae178404b8ef8813f354432e8251048a0074006801b013e076a08ac0ad08fe07ba085c54b003a00342ca801b0b0e194c051879b16ae0834c8f81a704ee08ba01dc209022a003400d809f015a165400f8587002a095c05e835f04a63604b2894930076042c099833b0ca60832099c5950b32161c328820d004e0e34a75410b8076095c05680bd06be005400f801b001a094c6c0949309ae063408a809f0b2a161c21b864f0166083201dc257015a02f41af8015003e006c00682531b02524c26b81450746161c0d5803b02165bd429082d28077161c00681ab002a007c00d82531b0204540a98257015a02f41af949309ae116c32e8451074a0e9c227865b074600ec15e84b5006a26440908915123609b4099403b822a16542c38015003e006c00682531b02054c328802704ae06341af809f07464d44b879727006a096404b803a84b32454bd8890a84a704542ca85870ca6003400d809f0b0e094a12bc00d0036027c2c3825704b2094e117827704a5096608a85950b0e194a12bc1150b2a161c0c682590ca6095a12cc015003e006c0068d810b0e06accbc81a684af003400d809f041a00740be990a822b003400d809f015a16542c3827b0cf602e46a8847f02fa5164cb38d4f022a195c0d5990a84a7069c106838f0af108be00685870ff21bd401381aa845b254c06b41f1801a007c00d801503e10836318818d1d750826006801f003600544bd81f180264a0a0f7c67b1aa1017e02f93bc83bf65047e5405986c23f5402c41d59952004c55a41d395c6004c51541c39a7e359a089c1131e8506ee14f8fba8367642c7c385288363089486f41a991820b4a0ced443174d063611c8237036505de7e59049045a39ca0bac5fb319d05ce2a58e1d2bb6121a063cf2505da031c0668e4082e336b46d4849f1ab1038607280e701c1018e06e806282c305cc0b8994302c105ce0b88dfb0376380a0b8ce15328641ea0b7c585051d0596147907e82b33ee414c8fba826f04dc88d8ba482a70d6419d86f9180e5cf4262815282430e8401a4113854a3ce207bd6b92021037606e80f733a24a6a06ec1212536037407b99d081bb054408980dd067605640c699012d8d056694d888d0fb60544089835b01ba0cec0a2876b066205640014113a536220c92b816501ee392c14140dda53605bc07b80dd1106495c089416f81ba05445d840dda536220c92b80dd01ee673a06ec15101ba2e920b2c151114a2e7a0acc455239e0a3c9aa846c8243) (q (ReplayFast.packedGroup 6 0xb6424840b185d23f34176822c80931e3c02482eb05da02c2177cf5b0e890bb63c7852101aa035c1c1861524220cda175c2e9045a3f32174c78f0ca908b63c7811d027e0bf411640498a4601243c780b18b62129a024c2e926de002400380b1064a052c06b835f014e01247d840b1804e3e34074838d15b902b610f80b1015a3a7c0888db685d3009c7c682e585ca0074068817f064a2b72172c14501a10b7e0fc8f8285bb114c8d442a9864e647a152c2a9054a0a5c6c942a99af60a6c6b641ef83220aa20f5d07f13a607ac04182dd011a07bc1978d7128e641fc10980d685bb089c0c840f7826e03dc80f42d985b20b7488f911305323de216ec2dd05be0a647bd868b1eed0b7e88e868b22410b7688a868b22210b6616c868f0d2a3e948aa829922ed0b668bd82d905323e8c3498fa885b3454c349915685af0bfc3a842cd9afe0bfa154ce7905363a12065c0cb018a36e2064c0c90599034e71f80d30e8509b63e4970b1ea106ee5158003148d059e80e81bb2009056e361990e81130224842915d05523e2208cc01314e103ee01383211ed1028e8779175044a3b22001c00306160dbc068405fa38a4a9416d40038006004c53980df014604da001c3d901be000c09b82e500be1282001c00306de03ec16c834b0ee24e1c39d40038e720b641a5801302b6000ca1b8a788007056c09b82e500be046427b8013004e006c16b806f02ce0e7c001415b826e0b9402f801302b65d7441a92d9237e2af20adc2d90696046409b8027003609b46f9840d0e2220b441a920525b2569cc8d850f0192056a16dd8dd026d0b6609b84f702320b94ae742d78026017c56c42cf80262aaa09ed3bb01a104de09b8027003a2eaa09bc13d059e009c09b8a5685ab10bc12380072be20812169d98b0ea10b4606e8a56827b037409e42cf804e2b9a166cf5b1c7e0304757413b827629aa163caef227a089475a42c5849e1fe2161c5bb0d690b0616382af28a50afe7608e5905423c02159cf7f22320a848a0429f803a1b143809722853b007437b86730d8a2192091c453075614f4247816b23c6214c42b933510d6048ca10428d804e4bbc1598394815312d4054428ba18e38848c1918702224622089c0292d5620ea06dd3f70ca502ee02a802281735db45ad80b9204902a602c803480ab009c19d80a700aa02ec02a80a70676009c06d80a91aba356c052990b1eaa284a06dcf6905163c5450940a980aa029c06d80a91fe20a7c14e90011e7e1e3c0d940a981b6015405382273282029c19d81b30f1a1e4c0528a131a7634e405440bbad3a48540b68adc80ab044c05d80a50716036c02a8b6e822702ec1c580a70676036c013828d0d864b5c089428d8676009c14640bb814a0cec01381a50346627c1c5833b01b6009c4608fcd01765a74c4b84b7175a051c01a822501fa0f3a15ec27b000101667ba864904563e5c8c6849f2331003600680588577003418642b9801a17d215ac00d1325024600680908273003409c406f801a01ba04ac00d0129012e006804a856300346c442ad801a1ba2151c00d25e50a2600688d8850b0034a8a4283801a0ac2140c00d27f109d60068dea84e30034378426f801a63c2136c00d088909ae006950484cf0034a794263801a500212dc00d2831096600692b284af003492d4255801a1dd2129c00d0b3d00860068020848b2e243bd8b8e80ab1e3c02a41d783ae070474541098cd210f2022c109021a0114a6a422f85d2361203dc5930b0a01ea089c113045e0a8c26e422fa03a0aa47dd4159845e21a40ac422f9e823d0c14b8f388227044c7a842238bb6290a10dc00101a908260c08209203d083653582e3148508260c080f683e3018c53541ef83de35bc6cd829f1b1507be0f78d6b1af107be14b82a51b2106460c88ecf053e3ae20c8c297054a3afa09ec02714ad04ce8868f6f093e441206cc00d2f4219442cb862513250206369909c8003036409e80d90102009c09981910cfa010c19d9755000106460138133288606440f78035010206ba0f7c19101b2009c0999443096e04f20cfc2a1203901860cf81ef053201847b141ef975e3a520cfc659043e089414c8ea68323020409980d91f9a009c7c695ff26de00e40c882770c5a04a40c64191a03e0e2c801822b1ce506366e3822b1c2901267e681e52c420bf49b78009000e57fc01392090432647c024979b0f222eec0a584d082a703a40c6829902a5051e0a38191228a0a848be4195804e0c420c8c147054e0a648ac418da2263af410e90e481b3020406c904882e33eb414c915a8103020409980d9004e0e3405381711e6a45fc06b80511f5a57fc40c91b90b0a0a6c8de915a80a3009c15382992372456c7c6832100a23bf20b8c0a70279058614c8ebc82a719647b541479f563e1414d8f8e8103009c06d80032d1e03640a3802701b6000cb4780d9010105466b99113044e3af20a3c2611e6904f600186430c8230a2099c0d9014a0152090cd731ec20a642a74115871a642a085c38b16dd019e4e980670626178c767829f1cf5036632a802701b200d408584732886029c3c781ae8217036401a80272982585c146865501b61e3c3c9878d09ce042c315842f0ca65cb400780871f2216fc700838b06fe58840db825d0d0e05c42ad80a88217029401394c12c2e0a3432a80db0f1e) (ReplayFast.packedGroup 6 0x58640ba81370736076c75d8131033a021c03b8408801f02a40a2813707120e1c05280c91d76076c12681d1033a001c007862b02d601ca064c157028a0294054838902f204dc06495f1000a001c01c81a9017e11fc0f641a9828a02a409b8157019257c401c80a5071207420cec62b32cd0326155810d006a510c052838900361fe402c85c52bfa093400380390192659c2b585930186643a054c14502ae04dc0ce8175072a04c418280a50a0e3aeca2196cb312e02a20cec14504f604dc0a280a5072a438c098969c82df068c0d2800902dd04ae0958d5282eb09ec0a2416b84f6091ccb38203040a182c3254157828a05ac0988157026e05f4bc5416b828a055c5aa826504f604dc0be8ff482af0b445d541498ed6126cb1d41458f7a2e82095d6a32aba076a061c58b0b26030a092c1c70805048e14a89ea823f0b9c39d411983520672069c2df1a7902f6363812a8163047c00d40858eca12eca8587250e9e1a7c3cb8027278e182402a82cc805f0844009836f0eee00bc03a82790f8601a42358e15227229cc24c91de80eb056c03c80a5079100be3bb802f002601d40348a71010a29ca03ac2110f8500be017836f076d00be03a847f0422004c1b7801d005e02f406980b11575034e17980cb08fe0844009836f003a034c55680b1816212c2069c06908d638c48b98079108607fc0ed40bd80260dbc43188751572055c1dc85f2805f01d423f821106de0464017887501a6055a017c075005e02c623f80bd016104660098ab905e600bc9a48315150501d610880130232048c5528c2100ea2ae2091c01314da004c53c80130e320bcc9b88a72823304641b7812302f608440098125154a28d42668ab8824b08441b78145024a0d440a4414588b240ec00997c5204612643799038824704640a2816b002629e4179821100261da438c82f300261d34278809b024505ae0098ac932e62a1a0a2c013028a05ac5648acb09fa0bcc116416b82320904108801306de00744318ab902ae152c1dc876b075605ac0ba424189e2051400982f314f608b638c801d0ab2152c3b580a504d21e6c3cc86cb23f60d2c199833112ca334c298851d21c508467838119090200740098a6f08b2464a0f4c507003a52fc37c80b30f2e0294356801e82eb0eac16e41718b8216ec35840b38a0e00740598797271e1d9c140416b803a1e6c13486ad226d030e14082630f35021604280c302d505862908334816319ec058415b850e004c1204135826a16e20abc2cf194501d638c875d0aaa13ec03a4153955a004c652402f805e19120a5c01d144241fc08680e72d0104ae19583228213091452940dd8b82438a069c06923d5032e23f867b01ba02c2064c0c91c62032c1778dca8193032406940f596f611ac5be40dd81ea021c11b80dd029610bc23f867b025602f4126801d02a605ec44c86b932f2042421e854b07a20a342954153814a007411840f5846e03740a5862b0cf602f4126808701ea16d4ac5414b803a128a07ac47f0256086423f801d23ea226435b86b90cae1dac2a580f521461a442c6412bae721adc0ab86b8823b464c21a8ee081bb08dc043867b08fe037421786b681bb11fc33d823701ba093400e8215023a195ca5f97390ed6152cc08879909a6334c223411d88fe19ec11b86b681bb170416140cd835657c416140b1889a112c269958880fb037452340618c4201f41084049abfe1714013936f1f1a00e4030811d0872056c05895f70d8204ac06680491bae34c40a58160819b16c47bc4049823a009c05895f7292a01840248f8d026e57fc066414b81ae0c940b8412babfe009c030811d01625254afb813700920a6409581531f1a03362d880cd0295054e2d8911282570474058949526de00e40ba8e0c8163047406a800100a2009ca2195ff2e1e148c058806100920b849b780391f1a3f3409b860904164844095815282eb056c01385c5023a10e4030936f00723e34a4a95f71c3234cc6dd86c1043a38141978171816214c20adc11d0a3e129c2d8815a82c3374c10e8db082b7047428f85c52bfe009ca21815b00c201240b8813682570b840f4411d80a2018402482e126de00e40138f8d1f9a04dcaff818f0f1e047490881530c6a05d208ec12b0f221e2c3c780610092009c7c695ff24220b8409b8153023a0c942988d8f0532355a095c78f00a23f340c780d1055a000208ecd8d05323552028c061009257fc095811d01ae035409b8f3500a23eb20a5c1611ca904ae030804905c24dbc00380271f1a04dcaff878f2422054c0958fb10296659a0f4c1e90459018617586390092009c7c681372bfe1714908806082971e449b78007055201241708009004e3e3431a965b1776134419282e502960d7c7d842eba6de001c4cc8049004e3e34aff813705d608ac0c642eb85c25b0409b418d9d820a6472c40538312204443e85cd0b4e0f7c41597b10bd9012602480271f1a4dbc01c8fcd00a607940fd818d227e0bc40138f8d26de00e47e6804900a607940fd818d288644ec175913685e3009c7c6936f00723f34024805303ca07ec70a818d85e2063471a42f1804e510c17880cd1df90bc61158ef91de208ac176c1111d210bae08890ba85d33a9410f8efc85b3014c1c680271f1a0124125ce73209208ac8014053804e3e34024805282eb05d412b422d8496)))) (q (q (ReplayFast.packedGroup 6 0x7403b805903f617ec3028275056a093c00c405980ee01644b8808500ee01644b8804b003a1484293852f0ee201ecb9d852123ee0e1c4d14085809600749c3950b117e10845af407baf1a22fc2108ebb2f1e418a03bd73b12e2012c10085770a42171c8fb405992e2002c1378577009625c430185f9001609d415a824f0c1a5cec283808f0c4e007483187f900f60abc404400b8096141c00e801b00161be404740198c4e418a005c193031e002c00c8627013d012e0a7956700961de439282072ee6141c03b80592a1501de338866d010a01dc352817b28f901de283801d12e201dca8740858cda1c9428390450cad01eebe88d9912e1012e103808500f6012cc1f850703d2022c17c80b104b5022e4278cbd154232d40a980f902bd021603d804b307e141cb1599d5010a07a46308cbd1542054c98a8cac810b006c0078faf010a2ee432d8cbd196a054c4338cac80f7474499540778592096400c800b0326027a02cc52127ad012e39285490bae2c0c432801b009500d6283800c806701340924021804e510a00bc077002e029404e805900f60e0c0528017004200cc04680d70b62022cb418669003617040d597b9288609540548e81006a077410e813281530024066408d814e076a045c0590066005c04580a70255022e02c8033002e029432a812b071a0274b4e80490d0100ce0528017004e076a010c059014a022c1c68ed1004200cc04580270356002402c80a70b6211cc09b80a5051e0632045c0a5002e076c03bc27b00ed01ee00b81ce80ef195405d8277014a005c00081da8043005c02c80a50042029400b809c8067170400b80a5013a170400b8059014a00861c78076802f0164052862b002e008401986550cae170403d827b01b901ee09b838d01ae0c840f781911cf500ce02c80a70045008630a8022802f18ac00b86570b820164052802107220232010c62b002e195c2de85b50b82016405285cb2d2a05341c7808a802f016400b862b014a029c010969500661cf432985b50b7a438c1c8814c8067016400b80a706be157c31581930c9a00cc1c880bb0d220bdc03d854d04a617dc33a81b50d72097444b8163087e0522019c0a71ff50086053835f032600846b086910175008631581930151005e31581930172005c010969500661954054d61709ce095c14480ba806702e400b80212d2a141c3158193015200cc059825701760bf47e7403380b2007405286570b7a16fc2e5972307220be401a8d77001e1b7c04d81ad1575008605c803300b202fc0108654817f007405280ef0153141c31581930b820ae432b80db05460a7405d96210ead00ce05c801700b2007405280a900424fdc13d90e301764834b1c8691033a093432580c68043152c052862b003a585c39e865321c63a1c2d085b50b7a16fc1c88237047208cc77c92ef1de23bfc0918e4103ae00cc74840178042005c39e40a98172007431580a50cae16f42df9723006a192405c862b0cae16f42df97230caa032ca1593db017e09ec02c862b0cae16f42df972327b600d42da85c10caa19a400e80a9070e58840db825d0d420324b9f83fa819301e4445810881530e54054942b033902e60be8058811b0e34871408ba1c604dc06b832116dd017605480e101ce41fc007405980ba18ac02c86570b7a1704045813701ae0c8401d408b80ba18ac02c86570b82029411880c900b301740458001014a1cf4046839701d608dc02c8239017103ae11b800100b24fbc0b984d30472113a046c23521c5022e02e862b1a9e022c04680070c9a03ac05280ef84f6438a046c0270c2a01542809620811701743158d4f01160234003978b004e04dc30a8055067657c413e8fb105aa03ec2fb849703d60a94a3940eb83560bdc0d340cd8a460a3c19b80d680bb029402e8e72819309ec32a40c381de453400740a981ca28840074087a2ca089476140819c4e386c0e58dfe802b08642c18593002900b62e08043034d0086052802d0042007404080650722043a040c081003a3c7a040c0170caa152c0168021046e1004bdf85bf053e4bbc01a8239085e50ac04083912ea102069f7817309a64782016c01d005900860528021003a438a010c0170e5e0084040827722e1020601080a5002e007478f97bf05c200740a640598caa18a4997902a804300742e84017803a005cbc5801704f65864b42962100f2029400e839700420934204401f814a043a00bc01d014a09ec00b8059003e438a02cc72f014a09ec00b8021003a438c1b7801d01021c7ca81962101761efc0aa8058810313fc2a482ab05ee0462010c01d03b5007e1648f330556588200bc27b014a00740ed801d04f61cbc00f80a501ba007413d83950e5e007c0ce80cb12ca093c00b84810c96091c354820b000e02945ed40178116005c003862b23ea1ae4a1585b50cae00843c4829301d6003c066814a8043152c26894be803f00741ca80a50ff257ec0bc80a5003a1fe406589651d760e5400f836f0ab2049c2dd96390e3e093cab783610d6e15ac0109967000e022ca1581a7035601642fb82710e125e749884021803a3aecb1c87f9003e156410b863301865e5402c93db008664fcc4d802080ef0204752400f826e0514054800f00ee021cb4e81a3034a4854003858332ce656a043c13704fa04c41cd4077814a051400781570152) (q (ReplayFast.packedGroup 6 0x10602088930b91002600496fd2da23c0a00ac047005209ec13c82350486021c00a808f0d5e024410781350115023e0238029011e1ac2048c5c532e9023e2dd997481170294004408784f609e418380810a0e021c0bd85ea810f09e413d830705fe02040f380470dfa17f4121823500521ac424080872a3618c2043c279010209ec18382ff0a0e0db411a8029055e05849eb408184f6060c014902c80ff3b6c3238666806b011c014827b04f200d42c085850b120a042c182b101fe0c02036c36d0101010602083f0800f029413d8279000e005418082950d5a1a8c3558029232e464c8ce8ee100565b8c21a402b9dc23c7c84e8237046600ac2d48f2f3322433200ac02d0029011e003827b04f204d41838014807f42f48b1972f1c3620ac8af400b810e43aa003c007011601b40058047007e01fc0098279148501fe005808b00da001c023c02922d600a40cb82790d12368c023807907aa181c8cb807f0382107c78f407fa66e50b41bd8f2e808f065c6cb8e2b008e046a03ac27b04f201d4525400b8116001c014827b04f2023c005809101264cac2408607212a152405295cb00fe1bba049c28700f237d2048c8c11abe5b8c0d39639008602441438dd51c4636fc70d82c900fa2acc714409189026312005c08f011600a413d827900260244005909d118258e4017400b8016029455e809b012639f435688c12dc663140ad8dbe8127026c32390991abe3b6a048c0130052024413d8279042201d455d4091ae721ab4b95408f805209ec0c3408b805209e400781a52ef201aa03fc0971cf901de014909c80d709ec13c8222809f00a43448239046e08cc8b38f27217a013c1df81030c36458c3559164802b00a48b54007800e0b8413c81a5005a00a4cba800704f209ec00781a5005208cc0528014803f3a3476e806b1db500561068013012e3a3473e81bd16c5001e170801f0b8609e403c83170a0e002c014827b0116063c6af81a700ee024400382330196085400a86cb00fa02dc03f401f85c2007c046c27b0309022e170802d010b00a42e84081908a43da03bc27904f604d413c81a7000a5b8c6af88c1031e007c016802904f60614b1c800b0a0e170c0488fcf0cde06dc03b947b0d5e01fe03e807f005e29f203fca47050e020203ec013012e0a1c6df40778a3e18da00fc02d04f2007c6af96bd04f25b8c6af823700ed01ee0e987a716c501de01482b6803f00b4014801e80df2114211405f805215c2016c27b04f200b40c982330c5604d435186ab2afe172ca5482a3045e177412c800e805b017c0528035005209ec13c86ab2952172c35686691e3e16b401681a707fe00140db806f1f2a04a4718406f80c20724067808080c31bac07a405f84f609e409a4035805200d48b5404b86ca59ca01fc27904f62d8a01ac27904f600a401a800f022e04d201ac105041900a6014813704f609e41174029805204dc00e827b04f200fc01a804b00b301f45c0404d80f20a1c718403584f600fc13c8029004e662c7e6969d00e2013402c80ab006a00741308063153664e454a4059804e06942c081a3000a00740db8059144a05b202cc25f06ca0342026c27b04f208e40268008807f04dc13c827b005200fc02c80610332017c0528e5b0136025c54a406196fe00745c08137037638cc5be405984f60164013801b01aa01bc0684059807e09ec00e805900c206047f18fbb044202947314061826e007406a80d10302084c190815902ce46ec3c7817680b309ec0138308807f016401f405f84f603c202dd15b05423eb202cc27904f6009c7e6998b009b0b5c180403f804e09e40d2858500e25a747e688bd1f062304cc58137003a09ec0048233321a051c0c19019202e3f4c0888de2806b09ec09e8034805300fc09b802905c6012e0cc909104f6009c13c82fe807f09e401a88c11f9a22f425b80df0052017c6108c4d05b500d613d80d48053004c00e8279149e004c13c8261005202acc9c8a4a8053004c13d8279003a034451281ba804336740ec81c11bfd002653b80a301d20094004873101323b0c11290ea8013009401080e914ee00a40048225215e08f40608f1c80133a2c74b81e31d86009c09b8fcd117a06940d18ecf1c9a161400482a10b4a08f475c883b047e38ec14888131d9a0c2c0304029804a0444010ca7700520894876802121d500a653b8ec51d2e0084043402581d229dc8788ecb0316459409b809900421cc48b783df0b4e00948be8fcd2bfe078c7c790c3009a06244068093107a03cc0144025a2ca00848b785a7026e009c3658025117a05bc0a3402587be459409b81b903c6430c2e680250bde1b6c0894025913a20f404d8e6c801b08e4318400b8a0e002c00680250016012c283857704fe1c943b6876f01c609ac0cd40258032002c03d85212a16023400c80852d9601ec02c85212a164e1c00e82c5003202142e28507006a002c392801d007e028403f80250eae25a403b805a804b01ec042803f014201fc290801d2a16012c0fe860d0d0a121c012408580b201ec290950b270e00745af407b80b20064005801d00f6418c042808b011b1bb437e8b948117093c0084085a3ee00d439289a30f7101ee00c85c523ee00d40058077827205ea02cc5070e4a411400c800b0096099c06c4035801600d200cd73b12e2023c005804b0a0e) (ReplayFast.packedGroup 6 0x24008803b007200b4801403b804e00241908137005a0acc0f98300806f002444980111ce500660769443012e04dc00c9135184204dc00e81d5126a2ae2008c01d0309002609b832101120c7c06a803f0075000e013801101a2000c013801b001200f406a40098006009c0318009006e010c1708a73004e018c00e8a7509e2009c031801d238a4aa4442834d25ee15fc0974043804e0434004800300c604ec7c94037804e07c400140098006009c031868d026d000e09b8027003a05fc004810d00063d4a004c04d006e00240214037806e010e25980d4806f00740bf8503026e009c01b867301a9002600e817f004e237c02180e7202257f42398137004e1cbc82780470536407c02581e503f20022026c01d02fe03542818137004e1bdc2a686732cee203c01d404b8086332a023c1f72cdd0116013827301ad00de25684a92cee00ea017c0a5015d003e0248137002a00bc0074035806a00dc7a88299201d00de14d82a71e8100c60188f4b1e7637440888f48806300dc02282a11fb600c46f640459bc23f440889008808340347a682a1208d00fe013801d02fe050463d84d7008900e60f988bc8007000c5dc4037a0820a848054035a00a067c7a14033804e08dc2ec8097027500c60889036805f0c840ca4003800603f4083402b80aa035a010c137191e0c840e14019823e29aa00ac147002a08ac0108d82801f012409b80e9001e0062012c0251ae9005600a83ce80272b240098cba8053098479b802d05d23bf47708027026e0124a218f01005600a477881ab0b0a16ecc868ef91d820a6c76882df03ca0bb46e3402d84c208ac10e919b221604dc02491b9005a010c4b6805a805b08ac8cd802704c201248dc8137043a442c0d58585321a456c14d917f05be0572014c137008600a2015c137004e068c45e802992da0afa012c121044e08a4765829702a1008601082a70532445a010cf7d05363dc200cc2c7054e19647b14015802a3afc14c8ece802b0a9c1508eb8801f009ca218049026e003c00a8659043e21447778efb054e03a416f8dc500323a3c0e280531dee007e0fd9302803307940b740158092003c0139443026e3a845778e4705420a9c74a80e905be05bc0fd81e50159003e09b821d04560a5488480151ed663442c288bd192e441c0078025053646f4872400fa886440c16f800f1c15005614a944322060a9c15090f121ca0b7c705816f001f06e40fd81e503e6441c02990b2801b003400580d0801b00343c7879116ae0b2c08686f70605003606a800b87160b8416c838d002e06ca004d0032092410c7ee80331bdd001e13f800d001217040034009801a002c00a889304f2003c11988c1005209ec02380090b8a16ec00c8020802b002c11b8235047200a413d800917c23222007c8c12dde0052006c0a500be1ab40148f1f046e3b8401b9192801702940148d948013003c0528047005209ec13c800d118217042e285bb002a002c007801f090209e400688c1008e16ec00a85c50b82002405280350b1200a413d82ff060e0b040d085070e9e1394141807d069a00ac0168a951542026c03f402d84f209ec014800f003e1204052800d1182011c2dd801500fa58e40178e2b00d22aba015c233047643da005c7510015007e13c800f001a230402385bb002a1704052802904f6007c183800b804208cc005401f808e00342dd85c5001e002413d82790a0e51ec3a881710e9e148c12184e5003d00861838135007d005601c807900e612042828664801b003c0238585005209ec13c80850d5a16f400a807923fe1414bf4830700ae5cfc072800c802b011c04285bf0d5a1aac0078009014a00a413d827907f6005464a83ef00560784183947b0096008403e83b104760d342f4402b84f609e403a801301e9005602380850b7e1ab435583fb005209ec13c823302d201d403080130099003e00a8009005209ec13c802d00565de4007402b84f600240148015008e160c14a802b006265d411b8a25246d00c600a8029052a15c4015c0290d561a8c8cb919d014a00aa016c6eb00b100560468014803f162417f82c103420a1200ac27904f600a40238009002a16ec2e285c10b12160c00f84d709ca1d5417f81a1057608d4018401fa5d6050c10c8030802b0c1c09a916a80130024040400d80ba05940074009814a00540068029001218c4016812c801300540068009008e16840148689047208dc119801f0d5616f4016814d046600a48b081bf009d007e03283f5091a03147468e7d037a007a005c1350015005602385c100120054014827b008100360048015008e00a413d800d0b8201060b880a504720e4cb39806c801b00a4052800d0d5615c2006c047001209e413d80a5001a00a418391ff00f20472006c029001a1ac2004c27b04f2002418380090d5e1ab400a8035008e1604014827b04f2010403588c10f7e01bc007816f1f06068c00281b7051601ec03b90cd232e07346ea82a11c2d01de8ca8e29039a432a037c507055e05ec9eb902126a22112035c5070e9e136c2e4847f090215640f380a500de0eec31880c312ca02f419485310ad6043a020c0470b12160c2c085c504b2003c03b819900d500263568047005200242e285d0801311fc24086af0d4e1ab400a8047005209ec13c820f026a16040048233008201944608079007d))) (q (ReplayFast.packedGroup 4 0x12409b8027008a64a4012400580160014007802b06fe1a04000400f81ae00ac17e8fb08017002c01380d70056029c00796210a9a029400a879516b2647a00ac00b01ae029405380513215003e00580d7014e0e64126802b2412009c00d801d0002029400a835f049e03ec35986b70c0217dc3058263090a156c22784d90032325c007401981ae04dc0138067004a1e4412440158016035c2a68001014a029c1cc802b004e006c09b824f01f61acc30085f704c61e5402881b30049002e00a8051015e00540288321026e00641c6800b03bd0066041801500a20c8409b91bb0d2d00560048321026e005408a8066802b002419081371f0e38041c6826c8013000c004838d0716224c125400980060cec190831f026e00241cc821b1126005464b86b304a2007446f91cf02f900260018321026e0e3c01a8027000609dcc4b40058006009c004800507160b4a002c003001200b41908137000a1d4464b8014800b0c840018009004e034ca218137003e0e3417e81a5034622f42c08005036e0062016c02700e23d146a4400980060c8409b800901123e1c0574009821604da001c31f0006002200cc0310081002619080090022006401397b9060600d409b401980220c8409b802d006a00b401b800901aa0c9c3ca854d1126009c00c402d806e) (q (ReplayFast.packedGroup 3 0x7cc3a884b7035e540400940018006009ca2480b532be5a7413e8000800b000c014913f03623ada001c009000a034409f8002800b0af40024009800a04dc0058321001a000c004810a801b002c1908005001e08dc00a800d026e0074512818103bd003609b801d001a28941044015800a3f340f981f5004e3e340058237001e00745128181006639ca007c00b000a0e3c1c5832104ee3f3407b400b81a2001413b802a800b002c002813f00160124017400b800a000c0684005802e02940028049022a001402480a50016009c00d8137001e0cec190831f064a0084012810d0436125408084ab0a061bec7e78094801f) (ReplayFast.packedGroup 1 0x4602940008003071e005c002400380220006052800332be02940008003004e0354a2480b52886662c003878f2f72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37623 : (runProg 6 (evenMask 217) (s37623,get4 s37623 0) p37623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 15] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h27 h30 h64 h72 h76 h78 h87 h91 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37623 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R Z7341 u16 16),(R u1 Z9 1)⟩,⟨Z1033,Z4656,Z1033,Z1033⟩,⟨Z1889,(R (R Z5665 u27 27) u91 91),Z1889,Z1889⟩,⟨Z2667,Z6801,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z225 65),Z3758,Z7440,(R u65 Z225 65)⟩,⟨Z1254,(R Z5139 u78 78),Z1254,Z1254⟩,⟨Z2092,Z5735,Z2092,Z2092⟩,⟨Z2830,Z6940,Z2830,Z2830⟩⟩,⟨⟨Z478,(R Z4150 u78 78),(R (R Z7611 u64 64) u128 128),Z478⟩,⟨(R Z1461 u91 91),(R (R Z5253 u27 27) u91 91),(R Z1461 u91 91),(R Z1461 u91 91)⟩,⟨(R u107 Z2270 107),(R Z5835 u102 102),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2989,(R (R Z7036 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z4488 u27 27) u91 91),(R (R Z7768 u64 64) u128 128),(R (R Z827 u72 72) u78 78)⟩,⟨Z1653,Z5377,Z1653,Z1653⟩,⟨(R u113 Z2506 113),Z6436,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7238,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R (R Z7362 u16 16) u30 30),(R u65 Z34 65)⟩,⟨(R u22 Z1101 22),Z4716,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1959,(R (R (R Z5681 u27 27) u91 91) u102 102),Z1959,Z1959⟩,⟨(R u49 Z2694 49),(R Z6848 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3800,(R (R Z7467 u64 64) u128 128),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1317,(R Z5155 u78 78),Z1317,Z1317⟩,⟨Z2176,Z5757,Z2176,Z2176⟩,⟨Z2869,Z6967,Z2869,Z2869⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4190,Z7649,(R (R Z559 u76 76) u91 91)⟩,⟨Z1497,Z5271,Z1497,Z1497⟩,⟨(R u109 Z2316 109),Z5860,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3021 u27 27),(R Z7109 u30 30),(R Z3021 u27 27),(R Z3021 u27 27)⟩⟩,⟨⟨Z929,(R (R Z4506 u27 27) u91 91),(R (R Z7807 u64 64) u128 128),Z929⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5588 u27 27) u91 91),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2522,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2522,Z2522⟩,⟨Z3211,(R (R Z7282 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R Z7390 u16 16),(R u65 Z68 65)⟩,⟨(R u87 Z1182 87),(R Z5075 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2028,(R (R Z5697 u27 27) u91 91),Z2028,Z2028⟩,⟨(R u22 Z2749 22),(R (R Z6900 u64 64) u128 128),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u8 Z354 8),Z3854,Z7526,(R u8 Z354 8)⟩,⟨Z1344,(R Z5175 u78 78),Z1344,Z1344⟩,⟨(R u43 Z2216 43),Z5784,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2924 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 Z657 109),Z4236,(R (R Z7687 u64 64) u128 128),(R u109 Z657 109)⟩,⟨(R (R Z1566 u78 78) u86 86),Z5301,(R (R Z1566 u78 78) u86 86),(R (R Z1566 u78 78) u86 86)⟩,⟨(R u45 Z2336 45),Z6070,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3078 u64 64),(R Z7177 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z993,Z4544,Z993,Z993⟩,⟨(R Z1782 u102 102),Z5619,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2555 113),Z6723,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3319,(R Z7300 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z141,Z3683,Z7413,Z141⟩,⟨Z1201,(R Z5123 u78 78),Z1201,Z1201⟩,⟨Z2057,Z5715,Z2057,Z2057⟩,⟨Z2795,(R Z6920 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z429,Z3878,Z7578,Z429⟩,⟨Z1413,Z5197,Z1413,Z1413⟩,⟨(R u107 Z2238 107),Z5812,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2968,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨(R Z749 u16 16),Z4433,(R Z7735 u30 30),(R Z749 u16 16)⟩,⟨(R u87 Z1607 87),(R (R Z5352 u27 27) u91 91),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2435,(R Z6280 u16 16),Z2435,Z2435⟩,⟨(R u45 Z3115 45),(R (R Z7201 u64 64) u128 128),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1009,Z4608,Z1009,Z1009⟩,⟨Z1858,Z5643,Z1858,Z1858⟩,⟨Z2645,(R Z6768 u16 16),Z2645,Z2645⟩,⟨Z3432,(R Z7321 u16 16),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R Z7346 u16 16),(R u65 Z21 65)⟩,⟨Z1039,Z4688,Z1039,Z1039⟩,⟨(R u45 Z1904 45),(R (R Z5669 u27 27) u91 91),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2672,(R Z6809 u30 30),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z233 65),Z3762,Z7447,(R u65 Z233 65)⟩,⟨Z1287,(R Z5143 u78 78),Z1287,Z1287⟩,⟨(R (R Z2099 u72 72) u102 102),Z5739,(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2840,Z6946,Z2840,Z2840⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4157 u78 78) u102 102),Z7628,(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1465 u76 76),(R (R Z5257 u27 27) u91 91),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u107 Z2276 107),Z5840,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2993,(R Z7053 u16 16),Z2993,Z2993⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4492 u27 27) u91 91),(R Z7772 u30 30),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1659,Z5387,Z1659,Z1659⟩,⟨(R u113 Z2510 113),(R (R Z6492 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3189,(R (R Z7247 u64 64) u128 128),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3611,(R (R Z7366 u16 16) u30 30),(R u1 Z39 1)⟩,⟨(R u22 Z1108 22),Z4732,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1966,(R (R (R Z5685 u27 27) u91 91) u102 102),Z1966,Z1966⟩,⟨(R u113 Z2713 113),(R Z6854 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),Z3823,(R (R Z7485 u64 64) u128 128),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1327,(R Z5161 u78 78),Z1327,Z1327⟩,⟨Z2199,(R Z5763 u102 102),Z2199,Z2199⟩,⟨Z2878,Z6972,Z2878,Z2878⟩⟩,⟨⟨(R u12 Z579 12),Z4210,(R Z7654 u30 30),(R u12 Z579 12)⟩,⟨Z1509,Z5282,Z1509,Z1509⟩,⟨(R u109 Z2324 109),Z5868,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3037 107),(R Z7137 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z933,(R (R Z4511 u27 27) u91 91),(R (R Z7822 u64 64) u128 128),Z933⟩,⟨Z1731,(R (R Z5592 u27 27) u91 91),Z1731,Z1731⟩,⟨(R u49 Z2526 49),(R (R Z6650 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3236 u64 64),Z7287,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3654,(R (R (R Z7394 u16 16) u64 64) u128 128),Z87⟩,⟨(R u87 Z1186 87),(R Z5079 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2044,(R (R Z5701 u27 27) u91 91),Z2044,Z2044⟩,⟨Z2755,Z6905,Z2755,Z2755⟩⟩,⟨⟨(R u8 Z360 8),Z3860,(R Z7534 u30 30),(R u8 Z360 8)⟩,⟨Z1348,(R Z5180 u78 78),Z1348,Z1348⟩,⟨(R u43 Z2223 43),(R Z5789 u102 102),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2942,Z6996,Z2942,Z2942⟩⟩,⟨⟨(R u109 Z664 109),Z4252,(R (R Z7696 u64 64) u128 128),(R u109 Z664 109)⟩,⟨(R (R Z1571 u78 78) u86 86),Z5306,(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u109 Z2356 109),Z6088,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3093,(R Z7181 u16 16),Z3093,Z3093⟩⟩,⟨⟨Z997,(R Z4560 u102 102),Z997,Z997⟩,⟨(R u43 Z1793 43),(R Z5628 u102 102),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2574,(R Z6732 u16 16),Z2574,Z2574⟩,⟨Z3327,(R Z7305 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3708,(R (R Z7422 u64 64) u128 128),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u22 (R u8 Z1215 8) 22),(R (R (R Z5127 u27 27) u78 78) u91 91),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2061,Z5720,Z2061,Z2061⟩,⟨(R Z2809 u23 23),(R Z6925 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u65 Z449 65),Z3882,(R (R Z7587 u64 64) u128 128),(R u65 Z449 65)⟩,⟨(R u12 Z1427 12),(R Z5239 u102 102),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2242,(R Z5818 u102 102),Z2242,Z2242⟩,⟨Z2973,Z7014,Z2973,Z2973⟩⟩,⟨⟨Z756,Z4448,(R Z7739 u30 30),Z756⟩,⟨Z1614,(R (R Z5357 u27 27) u91 91),Z1614,Z1614⟩,⟨(R (R Z2460 u16 16) u64 64),Z6304,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 Z3139 109),(R Z7218 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z1019,Z4620,Z1019,Z1019⟩,⟨Z1866,(R (R Z5653 u27 27) u91 91),Z1866,Z1866⟩,⟨Z2649,(R Z6774 u16 16),Z2649,Z2649⟩,⟨Z3437,(R Z7327 u16 16),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,(R (R (R Z7352 u16 16) u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z1068 u23 23),Z4698,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u109 Z1931 109),(R (R Z5673 u27 27) u91 91),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2676,Z6824,Z2676,Z2676⟩⟩,⟨⟨(R u8 Z249 8),Z3767,(R (R Z7452 u64 64) u128 128),(R u8 Z249 8)⟩,⟨Z1305,(R Z5147 u78 78),Z1305,Z1305⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5745,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2846,(R (R Z6958 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R Z510 u78 78),(R Z4170 u78 78),Z7638,(R Z510 u78 78)⟩,⟨Z1480,Z5263,Z1480,Z1480⟩,⟨(R u45 Z2306 45),Z5845,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2997,(R (R Z7059 u16 16) u30 30),Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4496 u27 27) u91 91),(R Z7783 u30 30),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1668,Z5397,Z1668,Z1668⟩,⟨(R u113 Z2514 113),Z6526,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3203,Z7255,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R Z7375 u16 16),(R u1 Z44 1)⟩,⟨(R (R u22 Z1121 22) u30 30),(R Z5063 u78 78),(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨Z1996,(R (R Z5689 u27 27) u91 91),Z1996,Z1996⟩,⟨(R u113 Z2720 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z326 u23 23),Z3829,(R Z7492 u30 30),(R Z326 u23 23)⟩,⟨Z1336,(R (R Z5165 u78 78) u102 102),Z1336,Z1336⟩,⟨Z2203,Z5768,Z2203,Z2203⟩,⟨(R Z2887 u128 128),Z6977,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4216,(R (R (R Z7659 u30 30) u64 64) u128 128),(R (R u12 Z590 12) u16 16)⟩,⟨Z1515,(R Z5289 u102 102),Z1515,Z1515⟩,⟨(R u109 Z2328 109),Z5964,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3054,(R (R Z7157 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R Z4524 u102 102),(R (R Z7839 u64 64) u128 128),(R (R Z962 u23 23) u27 27)⟩,⟨Z1755,(R (R Z5596 u27 27) u91 91),Z1755,Z1755⟩,⟨(R u49 Z2531 49),Z6714,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3252,(R (R Z7292 u64 64) u128 128),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3665,Z7399,(R u65 Z115 65)⟩,⟨(R u87 Z1190 87),(R Z5084 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2049,(R (R Z5705 u27 27) u91 91),Z2049,Z2049⟩,⟨(R Z2782 u86 86),Z6910,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u8 Z369 8),Z3864,Z7567,(R u8 Z369 8)⟩,⟨Z1352,(R Z5187 u78 78),Z1352,Z1352⟩,⟨(R u107 Z2227 107),(R Z5795 u102 102),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2952,(R (R Z7000 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4270,(R (R Z7711 u64 64) u128 128),(R (R Z694 u16 16) u30 30)⟩,⟨Z1582,Z5310,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6171 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3100 u128 128),(R Z7186 u16 16),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1001,Z4580,Z1001,Z1001⟩,⟨(R u107 Z1827 107),Z5632,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2588 49),(R Z6748 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3392,(R Z7309 u16 16),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z183,Z3715,Z7426,Z183⟩,⟨Z1219,(R (R (R Z5131 u27 27) u78 78) u91 91),Z1219,Z1219⟩,⟨(R u8 Z2065 8),(R Z5725 u102 102),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2818,(R Z6930 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z466,Z3962,Z7593,Z466⟩,⟨Z1431,Z5245,Z1431,Z1431⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z5822 u102 102),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2979,(R (R Z7021 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z773,Z4464,(R (R Z7753 u64 64) u128 128),Z773⟩,⟨Z1630,(R (R Z5361 u27 27) u91 91),Z1630,Z1630⟩,⟨Z2483,Z6312,Z2483,Z2483⟩,⟨(R u109 Z3147 109),Z7227,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1025,(R Z4632 u102 102),Z1025,Z1025⟩,⟨Z1877,(R (R Z5657 u27 27) u91 91),Z1877,Z1877⟩,⟨Z2653,Z6779,Z2653,Z2653⟩,⟨Z3454,(R Z7332 u16 16),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3553,(R Z7357 u16 16),(R u65 Z29 65)⟩,⟨(R Z1093 u86 86),Z4703,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1950,(R (R Z5677 u27 27) u91 91),Z1950,Z1950⟩,⟨Z2680,Z6835,Z2680,Z2680⟩⟩,⟨⟨(R u8 Z262 8),Z3774,(R Z7457 u30 30),(R u8 Z262 8)⟩,⟨Z1310,(R Z5151 u78 78),Z1310,Z1310⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5750,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2864 u64 64),(R Z6962 u30 30),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z4182 u78 78),(R (R Z7642 u64 64) u128 128),(R u43 (R u12 Z519 12) 43)⟩,⟨(R Z1491 u30 30),Z5267,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2311 45),Z5852,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3005 43),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u22 Z894 22),(R (R Z4500 u27 27) u91 91),(R Z7792 u30 30),(R u22 Z894 22)⟩,⟨(R Z1676 u128 128),Z5410,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2518 113),Z6556,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3207 u128 128),(R Z7263 u30 30),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R (R (R Z7382 u16 16) u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R u87 Z1178 87),(R Z5067 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2020,(R (R Z5693 u27 27) u91 91),Z2020,Z2020⟩,⟨Z2734,Z6889,Z2734,Z2734⟩⟩,⟨⟨(R u87 Z343 87),Z3843,Z7507,(R u87 Z343 87)⟩,⟨Z1340,(R (R Z5169 u78 78) u102 102),Z1340,Z1340⟩,⟨(R u43 Z2210 43),Z5775,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2891 u128 128),Z6982,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u45 Z625 45),Z4226,(R (R Z7677 u64 64) u128 128),(R u45 Z625 45)⟩,⟨Z1546,Z5294,Z1546,Z1546⟩,⟨(R u45 Z2332 45),(R Z6038 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3074 u64 64),(R Z7173 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z989,Z4536,(R (R Z7851 u64 64) u128 128),Z989⟩,⟨(R Z1778 u102 102),Z5611,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2551 113),Z6719,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3262 u128 128),(R Z7296 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,Z7406,(R u65 Z126 65)⟩,⟨(R u87 Z1197 87),(R Z5117 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u8 Z2053 8),(R Z5709 u102 102),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R (R Z2786 u86 86) u102 102),(R (R Z6916 u64 64) u128 128),(R (R Z2786 u86 86) u102 102),(R (R Z2786 u86 86) u102 102)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3874,Z7571,(R (R u8 Z377 8) u16 16)⟩,⟨Z1356,(R Z5191 u78 78),Z1356,Z1356⟩,⟨(R u107 Z2232 107),Z5801,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2960,(R Z7004 u30 30),Z2960,Z2960⟩⟩,⟨⟨Z724,(R (R Z4421 u27 27) u91 91),Z7728,Z724⟩,⟨(R u87 Z1600 87),(R Z5344 u102 102),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6230 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3104 u128 128),Z7191,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z1005,(R Z4589 u102 102),Z1005,Z1005⟩,⟨Z1841,Z5639,Z1841,Z1841⟩,⟨(R u113 Z2605 113),(R Z6764 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3397,(R Z7316 u16 16),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3735,Z7432,(R (R Z192 u72 72) u76 76)⟩,⟨(R u87 Z1234 87),(R (R (R Z5135 u27 27) u78 78) u91 91),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u8 Z2069 8),(R Z5731 u102 102),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u87 Z2822 87),Z6935,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4140 u78 78),(R Z7599 u30 30),(R u12 Z472 12)⟩,⟨Z1452,(R (R Z5249 u27 27) u91 91),Z1452,Z1452⟩,⟨(R u43 Z2250 43),(R Z5830 u102 102),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2985,(R (R Z7030 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z813,(R (R Z4474 u27 27) u91 91),(R (R Z7762 u64 64) u128 128),Z813⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5369,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2490 49),Z6342,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3158,Z7234,Z3158,Z3158⟩⟩,⟨⟨Z1029,(R Z4642 u102 102),Z1029,Z1029⟩,⟨Z1885,(R (R Z5661 u27 27) u91 91),Z1885,Z1885⟩,⟨Z2662,Z6789,Z2662,Z2662⟩,⟨Z3460,(R Z7336 u16 16),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3467,(R (R (R Z7342 u16 16) u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1036,Z4676,Z1036,Z1036⟩,⟨Z1890,(R (R Z5666 u27 27) u91 91),Z1890,Z1890⟩,⟨Z2668,(R (R Z6805 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z226 65),Z3759,Z7442,(R u65 Z226 65)⟩,⟨(R Z1275 u27 27),(R (R Z5140 u78 78) u102 102),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R Z2096 u102 102),Z5736,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u87 Z2831 87),Z6942,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z484,(R Z4152 u78 78),Z7614,Z484⟩,⟨(R (R Z1462 u76 76) u91 91),(R (R Z5254 u27 27) u91 91),(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u107 Z2271 107),(R Z5836 u102 102),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2990,(R Z7037 u16 16),Z2990,Z2990⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R (R Z4489 u27 27) u91 91),(R Z7769 u30 30),(R (R Z828 u72 72) u76 76)⟩,⟨Z1654,Z5378,Z1654,Z1654⟩,⟨(R u113 Z2507 113),Z6452,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7239 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3591,(R (R Z7363 u16 16) u30 30),Z35⟩,⟨(R u22 Z1102 22),Z4720,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1962,(R (R (R Z5682 u27 27) u91 91) u102 102),Z1962,Z1962⟩,⟨(R u49 Z2700 49),(R Z6849 u30 30),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3816,Z7474,(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1321,(R Z5156 u78 78),Z1321,Z1321⟩,⟨Z2177,Z5758,Z2177,Z2177⟩,⟨Z2870,Z6969,Z2870,Z2870⟩⟩,⟨⟨(R u12 Z567 12),Z4192,Z7650,(R u12 Z567 12)⟩,⟨Z1498,Z5273,Z1498,Z1498⟩,⟨(R u109 Z2317 109),Z5862,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3028 107),Z7112,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z930 u86 86),(R (R Z4508 u27 27) u91 91),(R (R Z7814 u64 64) u128 128),(R Z930 u86 86)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5589 u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2523 49),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3232 u64 64),Z7283,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R (R (R Z7391 u16 16) u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R u87 Z1183 87),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2032,(R (R Z5698 u27 27) u91 91),Z2032,Z2032⟩,⟨(R u22 Z2750 22),(R Z6901 u16 16),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u8 Z356 8),Z3855,Z7527,(R u8 Z356 8)⟩,⟨Z1345,(R Z5176 u78 78),Z1345,Z1345⟩,⟨(R u43 Z2218 43),Z5785,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2928 113),(R Z6992 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z659 109),Z4240,(R Z7688 u30 30),(R u109 Z659 109)⟩,⟨(R Z1568 u78 78),Z5302,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u45 Z2337 45),Z6072,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3080,(R Z7178 u16 16),Z3080,Z3080⟩⟩,⟨⟨Z994,Z4546,Z994,Z994⟩,⟨Z1784,Z5621,Z1784,Z1784⟩,⟨(R u113 Z2556 113),Z6725,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3322,(R Z7302 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3684,(R Z7414 u30 30),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u22 Z1212 22),(R Z5124 u78 78),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u8 Z2058 8),Z5716,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2801,(R Z6922 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z434 65),Z3879,(R Z7579 u30 30),(R u65 Z434 65)⟩,⟨Z1424,Z5198,Z1424,Z1424⟩,⟨(R u107 Z2239 107),Z5813,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2970,Z7009,Z2970,Z2970⟩⟩,⟨⟨Z752,Z4436,(R Z7736 u30 30),Z752⟩,⟨Z1608,(R (R Z5353 u27 27) u91 91),Z1608,Z1608⟩,⟨(R Z2456 u64 64),(R (R (R Z6289 u16 16) u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u45 Z3121 45),Z7215,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1016,Z4612,Z1016,Z1016⟩,⟨Z1859,Z5644,Z1859,Z1859⟩,⟨Z2646,(R Z6769 u16 16),Z2646,Z2646⟩,⟨Z3433,(R Z7322 u16 16),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R Z7348 u16 16),(R u65 Z22 65)⟩,⟨Z1040,Z4690,Z1040,Z1040⟩,⟨(R u45 Z1905 45),(R (R Z5670 u27 27) u91 91),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2673,Z6814,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z237 65),Z3763,Z7448,(R u65 Z237 65)⟩,⟨(R Z1301 u91 91),(R Z5144 u78 78),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R Z2100 u72 72),Z5742,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2841,Z6949,Z2841,Z2841⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4160 u78 78) u102 102),(R (R Z7629 u64 64) u128 128),(R (R Z507 u76 76) u78 78)⟩,⟨Z1466,Z5258,Z1466,Z1466⟩,⟨(R u45 Z2299 45),Z5841,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2994,(R Z7054 u16 16),Z2994,Z2994⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4493 u27 27) u91 91),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1662,Z5389,Z1662,Z1662⟩,⟨(R u113 Z2511 113),Z6494,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3191,(R Z7248 u30 30),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R (R Z7368 u16 16) u30 30),(R u1 Z41 1)⟩,⟨(R u22 Z1111 22),(R Z5057 u78 78),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1967,(R (R (R Z5686 u27 27) u91 91) u102 102),Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,Z3825,(R (R Z7488 u64 64) u128 128),Z300⟩,⟨(R Z1333 u30 30),(R Z5162 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2200,(R Z5764 u102 102),Z2200,Z2200⟩,⟨Z2879,(R Z6973 u30 30),Z2879,Z2879⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4212,(R Z7655 u30 30),(R (R u12 Z586 12) u16 16)⟩,⟨Z1510,Z5283,Z1510,Z1510⟩,⟨(R u109 Z2325 109),Z5871,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3042 107),(R Z7139 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z934 u86 86),(R (R Z4512 u27 27) u91 91),(R (R Z7826 u64 64) u128 128),(R Z934 u86 86)⟩,⟨Z1742,(R (R Z5593 u27 27) u91 91),Z1742,Z1742⟩,⟨(R u49 Z2527 49),(R (R Z6669 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3237,Z7288,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3656,(R Z7395 u16 16),(R u1 Z89 1)⟩,⟨(R u87 Z1187 87),(R (R Z5080 u78 78) u102 102),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2046,(R (R Z5702 u27 27) u91 91),Z2046,Z2046⟩,⟨Z2762,Z6906,Z2762,Z2762⟩⟩,⟨⟨(R u8 Z363 8),Z3861,(R Z7537 u30 30),(R u8 Z363 8)⟩,⟨Z1349,(R Z5181 u78 78),Z1349,Z1349⟩,⟨(R u43 Z2224 43),(R Z5792 u102 102),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2946,Z6997,Z2946,Z2946⟩⟩,⟨⟨(R Z665 u78 78),Z4264,(R Z7701 u30 30),(R Z665 u78 78)⟩,⟨Z1572,Z5307,Z1572,Z1572⟩,⟨(R u109 Z2358 109),(R (R Z6097 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3094,(R Z7183 u16 16),Z3094,Z3094⟩⟩,⟨⟨Z998,Z4568,Z998,Z998⟩,⟨(R u107 Z1815 107),(R Z5629 u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2576 49),Z6736,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3328,(R (R (R Z7306 u16 16) u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3710,Z7423,(R u8 Z160 8)⟩,⟨(R u22 Z1216 22),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u8 Z2062 8),Z5721,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2810 u23 23),(R Z6926 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z455,Z3884,(R Z7588 u30 30),Z455⟩,⟨Z1428,Z5241,Z1428,Z1428⟩,⟨(R u43 Z2243 43),(R Z5819 u102 102),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2975,(R (R Z7015 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z758,Z4452,(R (R (R Z7740 u30 30) u64 64) u128 128),Z758⟩,⟨(R u87 Z1618 87),(R (R Z5358 u27 27) u91 91),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2476,Z6306,Z2476,Z2476⟩,⟨(R u109 Z3141 109),Z7223,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z1020,(R Z4626 u102 102),Z1020,Z1020⟩,⟨Z1869,(R (R Z5654 u27 27) u91 91),Z1869,Z1869⟩,⟨Z2650,(R Z6775 u16 16),Z2650,Z2650⟩,⟨Z3439,(R Z7328 u16 16),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3517,(R (R Z7353 u16 16) u30 30),(R u65 Z26 65)⟩,⟨(R u87 Z1082 87),Z4700,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z1939 u102 102),(R (R Z5674 u27 27) u91 91),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2677,Z6825,Z2677,Z2677⟩⟩,⟨⟨(R u8 Z251 8),Z3769,(R Z7453 u30 30),(R u8 Z251 8)⟩,⟨(R Z1306 u91 91),(R Z5148 u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5746,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2847,Z6959,Z2847,Z2847⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4172 u78 78),Z7639,(R (R Z511 u76 76) u78 78)⟩,⟨Z1481,Z5264,Z1481,Z1481⟩,⟨(R u45 Z2308 45),Z5848,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2998,(R Z7062 u16 16),Z2998,Z2998⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4497 u27 27) u91 91),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1672,Z5399,Z1672,Z1672⟩,⟨(R u113 Z2515 113),Z6528,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3204,(R (R Z7256 u64 64) u128 128),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,(R (R (R Z7376 u16 16) u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R u87 Z1175 87),(R Z5064 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2006,(R (R Z5690 u27 27) u91 91),Z2006,Z2006⟩,⟨(R u113 Z2725 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3830,Z7497,(R u87 Z340 87)⟩,⟨Z1337,(R (R Z5166 u78 78) u102 102),Z1337,Z1337⟩,⟨Z2204,Z5770,Z2204,Z2204⟩,⟨(R Z2888 u128 128),Z6978,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4218,(R (R Z7666 u64 64) u128 128),(R (R u12 Z591 12) u16 16)⟩,⟨Z1516,(R Z5290 u102 102),Z1516,Z1516⟩,⟨Z2329,Z5988,Z2329,Z2329⟩,⟨Z3061,Z7159,Z3061,Z3061⟩⟩,⟨⟨(R u87 Z968 87),Z4526,(R (R Z7841 u64 64) u128 128),(R u87 Z968 87)⟩,⟨Z1756,(R (R Z5597 u27 27) u91 91),Z1756,Z1756⟩,⟨(R u49 Z2532 49),(R Z6715 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3258 u128 128),(R Z7293 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3671,Z7401,(R u65 Z116 65)⟩,⟨(R u87 Z1193 87),(R Z5085 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2050,(R (R Z5706 u27 27) u91 91),Z2050,Z2050⟩,⟨(R (R Z2783 u86 86) u102 102),Z6911,(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨(R u8 Z372 8),Z3866,Z7568,(R u8 Z372 8)⟩,⟨Z1353,(R Z5188 u78 78),Z1353,Z1353⟩,⟨(R u107 Z2228 107),Z5798,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2957,(R Z7001 u30 30),Z2957,Z2957⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4280,Z7723,(R (R Z695 u16 16) u30 30)⟩,⟨Z1588,Z5312,Z1588,Z1588⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6172 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3101 u128 128),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1002,Z4582,Z1002,Z1002⟩,⟨Z1833,Z5635,Z1833,Z1833⟩,⟨(R u113 Z2602 113),Z6751,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3393,(R Z7310 u16 16),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3716,Z7428,(R (R Z188 u72 72) u76 76)⟩,⟨(R u8 Z1220 8),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2066,(R Z5728 u102 102),Z2066,Z2066⟩,⟨Z2819,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z469,(R Z4122 u78 78),Z7595,Z469⟩,⟨(R u12 Z1432 12),Z5246,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u43 Z2247 43),(R Z5826 u102 102),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2982,Z7023,Z2982,Z2982⟩⟩,⟨⟨Z774,(R (R Z4469 u27 27) u91 91),(R (R Z7758 u64 64) u128 128),Z774⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5362 u27 27) u91 91),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R Z2484 u128 128),Z6318,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R u109 Z3150 109),Z7228,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1026,(R Z4636 u102 102),Z1026,Z1026⟩,⟨Z1880,(R (R Z5658 u27 27) u91 91),Z1880,Z1880⟩,⟨Z2654,Z6781,Z2654,Z2654⟩,⟨Z3455,(R Z7333 u16 16),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3561,(R Z7358 u16 16),(R u65 Z30 65)⟩,⟨(R u22 Z1096 22),Z4704,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1953,(R (R Z5678 u27 27) u91 91),Z1953,Z1953⟩,⟨(R u49 Z2682 49),(R Z6839 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z3793,(R Z7459 u30 30),(R u22 (R u8 Z263 8) 22)⟩,⟨Z1311,(R Z5152 u78 78),Z1311,Z1311⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5751,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2865 u64 64),Z6963,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R Z4184 u78 78),Z7646,(R u43 (R u12 Z521 12) 43)⟩,⟨Z1492,Z5268,Z1492,Z1492⟩,⟨(R u45 Z2312 45),Z5853,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3007 43),(R Z7073 u30 30),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z907,(R (R Z4502 u27 27) u91 91),(R (R (R Z7793 u30 30) u64 64) u128 128),Z907⟩,⟨(R Z1677 u128 128),Z5412,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2519 113),Z6562,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3208 u128 128),(R (R (R Z7264 u30 30) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R (R (R Z7387 u16 16) u64 64) u128 128),(R u65 Z65 65)⟩,⟨(R u87 Z1179 87),(R Z5069 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2021,(R (R Z5694 u27 27) u91 91),Z2021,Z2021⟩,⟨Z2737,Z6891,Z2737,Z2737⟩⟩,⟨⟨(R u87 Z345 87),Z3847,(R (R Z7511 u64 64) u128 128),(R u87 Z345 87)⟩,⟨Z1341,(R (R Z5170 u78 78) u102 102),Z1341,Z1341⟩,⟨(R u43 Z2212 43),Z5776,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2892 u128 128),(R Z6983 u30 30),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u45 Z627 45),Z4230,(R (R Z7681 u64 64) u128 128),(R u45 Z627 45)⟩,⟨Z1549,Z5296,Z1549,Z1549⟩,⟨(R u45 Z2333 45),(R Z6040 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3075 u64 64),(R Z7174 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z990,Z4538,Z990,Z990⟩,⟨(R Z1779 u102 102),Z5614,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2552 113),Z6720,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3263,(R Z7297 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3677,(R (R Z7410 u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R u87 Z1198 87),(R Z5118 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2054,Z5711,Z2054,Z2054⟩,⟨Z2787,(R Z6917 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3875,Z7574,(R (R u8 Z378 8) u16 16)⟩,⟨Z1357,(R Z5192 u78 78),Z1357,Z1357⟩,⟨(R u107 Z2233 107),Z5802,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2962,(R Z7005 u30 30),Z2962,Z2962⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4422 u27 27) u91 91),(R (R Z7729 u64 64) u128 128),(R Z746 u16 16)⟩,⟨Z1601,Z5346,Z1601,Z1601⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6234 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3105,Z7192,Z3105,Z3105⟩⟩,⟨⟨Z1006,(R Z4592 u102 102),Z1006,Z1006⟩,⟨Z1849,Z5640,Z1849,Z1849⟩,⟨(R u113 Z2617 113),(R Z6765 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3399,(R Z7318 u16 16),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z3737,(R (R Z7433 u64 64) u128 128),(R (R Z193 u72 72) u76 76)⟩,⟨(R u87 Z1236 87),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2080,Z5732,Z2080,Z2080⟩,⟨(R u87 Z2823 87),Z6936,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u12 Z474 12),(R (R (R Z4142 u27 27) u78 78) u91 91),(R Z7600 u30 30),(R u12 Z474 12)⟩,⟨Z1454,(R (R (R Z5250 u27 27) u91 91) u102 102),Z1454,Z1454⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z5832 u102 102),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2986,Z7032,Z2986,Z2986⟩⟩,⟨⟨(R (R (R Z824 u72 72) u76 76) u78 78),(R (R Z4476 u27 27) u91 91),Z7763,(R (R (R Z824 u72 72) u76 76) u78 78)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5373,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2496 49),Z6344,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3163,Z7235,Z3163,Z3163⟩⟩,⟨⟨Z1030,(R Z4644 u102 102),Z1030,Z1030⟩,⟨Z1886,(R (R Z5662 u27 27) u91 91),Z1886,Z1886⟩,⟨Z2663,(R (R Z6792 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3462,(R Z7338 u16 16),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R Z7343 u16 16),(R u65 Z19 65)⟩,⟨Z1037,Z4680,Z1037,Z1037⟩,⟨(R u45 Z1892 45),(R (R Z5667 u27 27) u91 91),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2669,Z6807,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z227 65),Z3760,(R (R Z7443 u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R Z1278 u27 27),(R Z5141 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R (R Z2097 u72 72) u102 102),Z5737,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨(R u87 Z2833 87),Z6944,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z495,(R Z4154 u78 78),(R (R Z7617 u64 64) u128 128),Z495⟩,⟨(R (R Z1463 u76 76) u91 91),(R (R Z5255 u27 27) u91 91),(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,⟨(R u107 Z2273 107),(R Z5837 u102 102),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2991,(R Z7044 u30 30),Z2991,Z2991⟩⟩,⟨⟨(R (R (R Z829 u72 72) u76 76) u78 78),(R (R Z4490 u27 27) u91 91),(R Z7770 u30 30),(R (R (R Z829 u72 72) u76 76) u78 78)⟩,⟨Z1656,(R Z5382 u102 102),Z1656,Z1656⟩,⟨(R u113 Z2508 113),Z6456,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3183 u30 30),Z7244,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3606,(R (R Z7364 u16 16) u30 30),(R u1 Z36 1)⟩,⟨(R u22 Z1105 22),Z4724,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1964,(R (R (R Z5683 u27 27) u91 91) u102 102),Z1964,Z1964⟩,⟨(R u113 Z2708 113),(R Z6850 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),Z3818,(R (R Z7478 u64 64) u128 128),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1322,(R (R Z5157 u78 78) u102 102),Z1322,Z1322⟩,⟨Z2178,Z5759,Z2178,Z2178⟩,⟨Z2872,(R (R Z6970 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4206 u27 27) u91 91),(R (R Z7651 u64 64) u128 128),(R u12 Z568 12)⟩,⟨Z1500,Z5274,Z1500,Z1500⟩,⟨(R u109 Z2320 109),Z5864,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3031 107),(R (R Z7117 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z931 u86 86),(R (R Z4509 u27 27) u91 91),(R (R Z7817 u64 64) u128 128),(R Z931 u86 86)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5590 u27 27) u91 91) u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2524 49),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3234 u64 64),Z7284,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3652,(R Z7392 u16 16),(R u65 Z70 65)⟩,⟨(R u87 Z1184 87),(R Z5077 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2038,(R (R Z5699 u27 27) u91 91),Z2038,Z2038⟩,⟨(R u22 Z2752 22),Z6902,(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨(R u8 Z357 8),Z3858,(R (R Z7530 u64 64) u128 128),(R u8 Z357 8)⟩,⟨Z1346,(R Z5177 u78 78),Z1346,Z1346⟩,⟨(R u43 Z2221 43),Z5786,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2934 113),Z6994,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z660 109),Z4246,Z7693,(R u109 Z660 109)⟩,⟨(R (R Z1569 u78 78) u86 86),Z5303,(R (R Z1569 u78 78) u86 86),(R (R Z1569 u78 78) u86 86)⟩,⟨(R u45 Z2338 45),Z6073,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3087,(R (R Z7179 u16 16) u30 30),Z3087,Z3087⟩⟩,⟨⟨Z995,Z4548,Z995,Z995⟩,⟨(R u43 Z1789 43),Z5622,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2557 113),Z6727,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3325,(R Z7303 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3688,Z7415,(R u12 (R u8 Z152 8) 12)⟩,⟨(R u22 (R u8 Z1213 8) 22),(R Z5125 u78 78),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨(R u8 Z2059 8),Z5718,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2804,(R (R Z6923 u16 16) u30 30),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z437 65),Z3880,Z7584,(R u65 Z437 65)⟩,⟨(R u12 Z1425 12),Z5202,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u107 Z2240 107),Z5814,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2971,Z7010,Z2971,Z2971⟩⟩,⟨⟨Z753,(R Z4440 u102 102),(R Z7737 u30 30),Z753⟩,⟨(R u87 Z1612 87),(R (R Z5354 u27 27) u91 91),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R Z2457 u16 16),(R (R (R Z6292 u16 16) u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 Z3134 109),Z7216,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z1017,Z4616,Z1017,Z1017⟩,⟨Z1862,Z5649,Z1862,Z1862⟩,⟨Z2647,(R (R Z6770 u16 16) u30 30),Z2647,Z2647⟩,⟨Z3434,(R (R Z7323 u16 16) u30 30),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R Z7349 u16 16),(R u65 Z23 65)⟩,⟨Z1041,Z4692,Z1041,Z1041⟩,⟨Z1913,(R (R Z5671 u27 27) u91 91),Z1913,Z1913⟩,⟨Z2674,Z6818,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z239 65),Z3764,Z7449,(R u65 Z239 65)⟩,⟨(R Z1302 u91 91),(R Z5145 u78 78),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R (R Z2101 u72 72) u102 102),Z5743,(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2843,(R Z6950 u30 30),Z2843,Z2843⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4166 u78 78),(R (R Z7632 u64 64) u128 128),(R (R Z508 u76 76) u78 78)⟩,⟨Z1477,(R Z5260 u102 102),Z1477,Z1477⟩,⟨(R u45 Z2300 45),Z5842,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2995,(R Z7056 u16 16),Z2995,Z2995⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4494 u27 27) u91 91),(R Z7778 u30 30),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1663,(R Z5393 u102 102),Z1663,Z1663⟩,⟨(R u113 Z2512 113),Z6518,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3193,Z7251,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R u22 Z1114 22),(R (R (R Z5061 u27 27) u78 78) u91 91),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1968,(R (R Z5687 u27 27) u91 91),Z1968,Z1968⟩,⟨(R u113 Z2718 113),Z6863,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u8 Z304 8),Z3826,Z7489,(R u8 Z304 8)⟩,⟨Z1334,(R Z5163 u78 78),Z1334,Z1334⟩,⟨Z2201,(R Z5766 u102 102),Z2201,Z2201⟩,⟨Z2882,Z6974,Z2882,Z2882⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4213,(R Z7656 u30 30),(R (R u12 Z587 12) u16 16)⟩,⟨Z1513,Z5284,Z1513,Z1513⟩,⟨(R u109 Z2326 109),Z5872,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3047 u91 91),(R Z7141 u30 30),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R Z959 u23 23),Z4517,(R (R Z7829 u64 64) u128 128),(R Z959 u23 23)⟩,⟨Z1743,(R (R Z5594 u27 27) u91 91),Z1743,Z1743⟩,⟨(R u49 Z2528 49),(R (R Z6710 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3248,(R (R Z7289 u64 64) u128 128),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3658,(R (R (R Z7396 u16 16) u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R u87 Z1188 87),(R Z5081 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2047,(R (R Z5703 u27 27) u91 91),Z2047,Z2047⟩,⟨Z2771,Z6907,Z2771,Z2771⟩⟩,⟨⟨(R u8 Z365 8),Z3862,(R (R (R Z7538 u30 30) u64 64) u128 128),(R u8 Z365 8)⟩,⟨Z1350,(R Z5182 u78 78),Z1350,Z1350⟩,⟨(R u43 Z2225 43),(R Z5793 u102 102),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2947,Z6998,Z2947,Z2947⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4266 u27 27) u91 91),(R Z7703 u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1575,Z5308,Z1575,Z1575⟩,⟨(R u109 Z2361 109),(R (R Z6098 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3098,(R Z7184 u16 16),Z3098,Z3098⟩⟩,⟨⟨Z999,Z4572,Z999,Z999⟩,⟨(R u107 Z1818 107),(R Z5630 u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2579 49),(R Z6739 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3339,(R Z7307 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3712,Z7424,(R u12 Z161 12)⟩,⟨(R u22 (R u8 Z1217 8) 22),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2063,Z5722,Z2063,Z2063⟩,⟨Z2815,(R Z6927 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z459,Z3885,Z7590,Z459⟩,⟨(R u12 Z1429 12),Z5243,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u43 Z2244 43),(R Z5820 u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2976,Z7016,Z2976,Z2976⟩⟩,⟨⟨Z761,Z4456,(R (R Z7747 u64 64) u128 128),Z761⟩,⟨(R Z1621 u91 91),(R (R Z5359 u27 27) u91 91),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨Z2479,Z6308,Z2479,Z2479⟩,⟨(R u109 Z3143 109),Z7225,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1021,(R Z4628 u102 102),Z1021,Z1021⟩,⟨Z1875,(R (R (R Z5655 u27 27) u91 91) u102 102),Z1875,Z1875⟩,⟨Z2651,(R Z6777 u16 16),Z2651,Z2651⟩,⟨Z3451,(R Z7330 u16 16),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3528,(R Z7354 u16 16),(R u65 Z27 65)⟩,⟨(R u87 Z1083 87),Z4701,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1944,(R (R Z5675 u27 27) u91 91),Z1944,Z1944⟩,⟨Z2678,(R (R Z6828 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u8 Z258 8),Z3771,(R Z7455 u30 30),(R u8 Z258 8)⟩,⟨Z1307,(R (R Z5149 u78 78) u102 102),Z1307,Z1307⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5747,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2853,Z6960,Z2853,Z2853⟩⟩,⟨⟨Z512,(R Z4176 u78 78),Z7640,Z512⟩,⟨(R Z1489 u30 30),Z5265,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2309 45),Z5849,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2999,(R Z7065 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4498 u27 27) u91 91),(R Z7789 u30 30),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1673 u128 128),Z5404,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2516 113),(R (R Z6530 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3205 u128 128),(R Z7259 u30 30),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3618,(R Z7379 u16 16),(R u65 Z62 65)⟩,⟨(R u87 Z1176 87),(R (R Z5065 u78 78) u102 102),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2017,(R (R Z5691 u27 27) u91 91),Z2017,Z2017⟩,⟨(R u113 Z2726 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z341,Z3831,Z7502,Z341⟩,⟨Z1338,(R (R Z5167 u78 78) u102 102),Z1338,Z1338⟩,⟨Z2205,Z5772,Z2205,Z2205⟩,⟨Z2889,Z6980,Z2889,Z2889⟩⟩,⟨⟨Z618,Z4220,Z7669,Z618⟩,⟨Z1517,(R Z5291 u102 102),Z1517,Z1517⟩,⟨(R u45 Z2330 45),Z6034,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3067,(R (R Z7162 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u87 Z969 87),Z4530,(R (R Z7842 u64 64) u128 128),(R u87 Z969 87)⟩,⟨Z1771,Z5599,Z1771,Z1771⟩,⟨(R u113 Z2549 113),Z6716,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3260 u128 128),(R Z7294 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3672,(R Z7402 u30 30),(R u65 Z117 65)⟩,⟨(R u87 Z1195 87),(R Z5087 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2051,(R (R Z5707 u27 27) u91 91),Z2051,Z2051⟩,⟨(R (R Z2784 u86 86) u102 102),Z6913,(R (R Z2784 u86 86) u102 102),(R (R Z2784 u86 86) u102 102)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3868,(R Z7569 u30 30),(R (R u8 Z374 8) u16 16)⟩,⟨Z1354,(R Z5189 u78 78),Z1354,Z1354⟩,⟨(R u107 Z2229 107),Z5799,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2958,(R Z7002 u30 30),Z2958,Z2958⟩⟩,⟨⟨(R Z696 u30 30),Z4300,Z7724,(R Z696 u30 30)⟩,⟨(R (R Z1593 u23 23) u27 27),(R (R Z5340 u27 27) u91 91),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6218,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3102,Z7189,Z3102,Z3102⟩⟩,⟨⟨Z1003,Z4584,Z1003,Z1003⟩,⟨Z1837,Z5637,Z1837,Z1837⟩,⟨(R u113 Z2603 113),(R Z6755 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3394,(R (R Z7311 u16 16) u30 30),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3719,Z7429,(R (R Z189 u72 72) u76 76)⟩,⟨(R u8 Z1221 8),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2067 8),(R Z5729 u102 102),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u87 Z2820 87),Z6933,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u12 Z470 12),(R Z4124 u78 78),(R (R Z7596 u64 64) u128 128),(R u12 Z470 12)⟩,⟨(R u12 Z1433 12),(R (R Z5247 u27 27) u91 91),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u43 Z2248 43),(R Z5828 u102 102),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2983,(R (R Z7026 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z775,(R (R Z4470 u27 27) u91 91),Z7759,Z775⟩,⟨(R (R Z1647 u30 30) u64 64),Z5366,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R Z2485 u128 128),Z6320,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R u109 Z3151 109),(R Z7229 u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1027,(R Z4638 u102 102),Z1027,Z1027⟩,⟨Z1882,(R (R Z5659 u27 27) u91 91),Z1882,Z1882⟩,⟨Z2659,(R Z6784 u30 30),Z2659,Z2659⟩,⟨Z3456,(R (R Z7334 u16 16) u30 30),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3566,(R Z7360 u16 16),(R u65 Z31 65)⟩,⟨(R u22 Z1098 22),Z4708,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1955,(R (R Z5679 u27 27) u91 91),Z1955,Z1955⟩,⟨(R u49 Z2687 49),Z6844,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u22 Z267 22),Z3794,(R (R (R Z7460 u30 30) u64 64) u128 128),(R u22 Z267 22)⟩,⟨Z1315,(R Z5153 u78 78),Z1315,Z1315⟩,⟨Z2155,(R Z5753 u102 102),Z2155,Z2155⟩,⟨(R Z2866 u64 64),Z6964,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4185 u78 78),Z7647,(R u107 Z551 107)⟩,⟨Z1493,(R Z5269 u102 102),Z1493,Z1493⟩,⟨(R u109 Z2314 109),Z5856,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3011 43),Z7097,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z923,(R (R Z4504 u27 27) u91 91),(R (R (R Z7795 u30 30) u64 64) u128 128),Z923⟩,⟨Z1678,Z5413,Z1678,Z1678⟩,⟨(R u113 Z2520 113),(R (R Z6566 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3209,Z7270,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R Z7388 u16 16),(R u65 Z66 65)⟩,⟨(R u87 Z1180 87),(R Z5070 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2022,(R (R Z5695 u27 27) u91 91),Z2022,Z2022⟩,⟨(R u22 Z2743 22),(R Z6892 u30 30),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R u87 Z346 87),Z3848,(R Z7522 u30 30),(R u87 Z346 87)⟩,⟨Z1342,(R (R Z5171 u78 78) u102 102),Z1342,Z1342⟩,⟨(R u43 Z2213 43),Z5777,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2898 49),Z6988,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u45 Z628 45),Z4232,Z7683,(R u45 Z628 45)⟩,⟨Z1552,Z5299,Z1552,Z1552⟩,⟨(R u45 Z2334 45),Z6044,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3076,(R Z7175 u16 16),Z3076,Z3076⟩⟩,⟨⟨Z991,Z4540,Z991,Z991⟩,⟨(R Z1780 u102 102),Z5615,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2553 113),Z6721,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3317,(R (R Z7298 u16 16) u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3679,Z7411,(R u65 Z130 65)⟩,⟨(R u87 Z1199 87),(R (R Z5119 u78 78) u102 102),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2055,Z5713,Z2055,Z2055⟩,⟨Z2789,(R Z6918 u16 16),Z2789,Z2789⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3876,Z7576,(R (R u8 Z379 8) u16 16)⟩,⟨Z1358,Z5195,Z1358,Z1358⟩,⟨(R u107 Z2234 107),Z5805,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2963,(R Z7006 u30 30),Z2963,Z2963⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4423 u27 27) u91 91),(R (R Z7732 u64 64) u128 128),(R Z747 u16 16)⟩,⟨Z1602,Z5347,Z1602,Z1602⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6236 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 Z3108 45),(R Z7193 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1007,Z4600,Z1007,Z1007⟩,⟨Z1850,Z5641,Z1850,Z1850⟩,⟨Z2626,(R Z6766 u16 16),Z2626,Z2626⟩,⟨Z3403,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3741,Z7434,(R u1 Z206 1)⟩,⟨Z1245,(R (R (R Z5137 u27 27) u78 78) u91 91),Z1245,Z1245⟩,⟨Z2081,Z5733,Z2081,Z2081⟩,⟨Z2827,(R Z6937 u30 30),Z2827,Z2827⟩⟩,⟨⟨(R u12 Z475 12),(R (R (R Z4144 u27 27) u78 78) u91 91),(R Z7601 u30 30),(R u12 Z475 12)⟩,⟨Z1457,(R (R Z5251 u27 27) u91 91),Z1457,Z1457⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z5833 u102 102),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z2987,(R (R Z7033 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R (R (R Z825 u72 72) u76 76) u78 78),(R (R Z4480 u27 27) u91 91),Z7764,(R (R (R Z825 u72 72) u76 76) u78 78)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5374 u102 102),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2503 49),(R (R Z6346 u64 64) u128 128),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R Z3179 u64 64),Z7236,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1031,(R Z4646 u102 102),Z1031,Z1031⟩,⟨Z1887,(R (R Z5663 u27 27) u91 91),Z1887,Z1887⟩,⟨Z2665,Z6794,Z2665,Z2665⟩,⟨Z3463,(R Z7339 u16 16),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R Z7345 u16 16),(R u65 Z20 65)⟩,⟨Z1038,Z4684,Z1038,Z1038⟩,⟨(R u45 Z1899 45),(R (R Z5668 u27 27) u91 91),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2671,Z6808,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R Z7444 u30 30),(R u65 Z232 65)⟩,⟨Z1279,(R Z5142 u78 78),Z1279,Z1279⟩,⟨(R (R Z2098 u72 72) u102 102),Z5738,(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2834,(R (R Z6945 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z505,(R Z4156 u78 78),Z7623,Z505⟩,⟨(R (R Z1464 u76 76) u91 91),(R (R Z5256 u27 27) u91 91),(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R u107 Z2274 107),Z5839,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2992,(R (R Z7052 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4491 u27 27) u91 91),(R Z7771 u30 30),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1657,Z5384,Z1657,Z1657⟩,⟨(R u113 Z2509 113),(R (R Z6490 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7246,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3609,(R (R Z7365 u16 16) u30 30),(R u1 Z37 1)⟩,⟨(R u22 Z1107 22),Z4728,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1965,(R (R (R Z5684 u27 27) u91 91) u102 102),Z1965,Z1965⟩,⟨(R u113 Z2712 113),(R Z6851 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z3821,Z7484,(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1323,(R Z5158 u78 78),Z1323,Z1323⟩,⟨Z2195,Z5760,Z2195,Z2195⟩,⟨Z2876,Z6971,Z2876,Z2876⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4208 u27 27) u91 91),(R Z7653 u30 30),(R u12 Z573 12)⟩,⟨Z1501,Z5275,Z1501,Z1501⟩,⟨(R u109 Z2323 109),Z5866,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3033 107),(R Z7128 u30 30),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z932 u86 86),(R (R Z4510 u27 27) u91 91),Z7818,(R Z932 u86 86)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5591 u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3235 u64 64),(R (R Z7286 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3653,(R Z7393 u16 16),(R u65 Z71 65)⟩,⟨(R u87 Z1185 87),(R Z5078 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2043,(R (R Z5700 u27 27) u91 91),Z2043,Z2043⟩,⟨(R u22 Z2754 22),Z6904,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u8 Z359 8),Z3859,(R Z7531 u30 30),(R u8 Z359 8)⟩,⟨Z1347,(R Z5179 u78 78),Z1347,Z1347⟩,⟨(R u43 Z2222 43),Z5788,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2937 113),Z6995,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z663 109),Z4248,Z7695,(R u109 Z663 109)⟩,⟨(R (R Z1570 u78 78) u86 86),Z5305,(R (R Z1570 u78 78) u86 86),(R (R Z1570 u78 78) u86 86)⟩,⟨(R u45 Z2339 45),Z6085,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3092,(R Z7180 u16 16),Z3092,Z3092⟩⟩,⟨⟨Z996,Z4556,Z996,Z996⟩,⟨(R u43 Z1792 43),Z5624,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2558 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3326,(R Z7304 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3707,Z7419,(R u12 (R u8 Z158 8) 12)⟩,⟨(R u22 Z1214 22),(R Z5126 u78 78),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2060,Z5719,Z2060,Z2060⟩,⟨Z2808,(R Z6924 u16 16),Z2808,Z2808⟩⟩,⟨⟨(R u65 Z440 65),Z3881,Z7586,(R u65 Z440 65)⟩,⟨Z1426,(R (R Z5235 u27 27) u91 91),Z1426,Z1426⟩,⟨(R u107 Z2241 107),Z5816,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2972,Z7012,Z2972,Z2972⟩⟩,⟨⟨Z755,Z4446,(R Z7738 u30 30),Z755⟩,⟨(R u87 Z1613 87),(R (R (R Z5355 u27 27) u91 91) u102 102),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6300,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 Z3137 109),Z7217,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z1018,Z4618,Z1018,Z1018⟩,⟨Z1863,Z5652,Z1863,Z1863⟩,⟨Z2648,(R Z6772 u16 16),Z2648,Z2648⟩,⟨Z3436,(R Z7325 u16 16),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,(R Z7351 u16 16),(R u65 Z24 65)⟩,⟨Z1042,Z4696,Z1042,Z1042⟩,⟨(R u109 Z1930 109),(R (R (R Z5672 u27 27) u91 91) u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2675,(R Z6820 u30 30),Z2675,Z2675⟩⟩,⟨⟨Z247,Z3765,Z7451,Z247⟩,⟨(R Z1304 u91 91),(R Z5146 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5744,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2844,Z6955,Z2844,Z2844⟩⟩,⟨⟨(R Z509 u76 76),(R Z4168 u78 78),Z7633,(R Z509 u76 76)⟩,⟨Z1478,Z5262,Z1478,Z1478⟩,⟨(R u45 Z2301 45),Z5843,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2996,(R Z7058 u16 16),Z2996,Z2996⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4495 u27 27) u91 91),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1665,(R Z5394 u102 102),Z1665,Z1665⟩,⟨(R u113 Z2513 113),Z6520,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3202,Z7253,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,(R Z7373 u16 16),(R u1 Z43 1)⟩,⟨(R (R u22 Z1119 22) u30 30),(R Z5062 u78 78),(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨Z1969,(R (R Z5688 u27 27) u91 91),Z1969,Z1969⟩,⟨(R u113 Z2719 113),Z6869,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3827,Z7491,(R u8 Z309 8)⟩,⟨Z1335,(R Z5164 u78 78),Z1335,Z1335⟩,⟨Z2202,(R Z5767 u102 102),Z2202,Z2202⟩,⟨Z2885,Z6976,Z2885,Z2885⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4215,(R Z7658 u30 30),(R (R u12 Z588 12) u16 16)⟩,⟨Z1514,(R Z5288 u102 102),Z1514,Z1514⟩,⟨(R u109 Z2327 109),Z5953,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3052,(R (R (R Z7144 u30 30) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R Z960 u27 27),(R Z4522 u102 102),(R (R Z7836 u64 64) u128 128),(R Z960 u27 27)⟩,⟨Z1754,(R (R Z5595 u27 27) u91 91),Z1754,Z1754⟩,⟨(R u49 Z2530 49),Z6713,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3250,(R (R Z7291 u64 64) u128 128),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3660,(R (R (R Z7397 u16 16) u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R u87 Z1189 87),(R Z5083 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2048,(R (R Z5704 u27 27) u91 91),Z2048,Z2048⟩,⟨(R Z2781 u102 102),(R Z6908 u30 30),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u8 Z366 8),Z3863,Z7552,(R u8 Z366 8)⟩,⟨Z1351,(R Z5184 u78 78),Z1351,Z1351⟩,⟨(R u107 Z2226 107),(R Z5794 u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2949,Z6999,Z2949,Z2949⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4268 u27 27) u91 91),(R (R (R Z7704 u30 30) u64 64) u128 128),(R Z693 u16 16)⟩,⟨Z1576,Z5309,Z1576,Z1576⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z6170 u16 16),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R Z3099 u128 128),(R Z7185 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1000,Z4576,Z1000,Z1000⟩,⟨(R u107 Z1819 107),(R Z5631 u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2586 49),(R (R Z6747 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3385,(R Z7308 u16 16),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z177,Z3713,(R Z7425 u30 30),Z177⟩,⟨(R u8 Z1218 8),(R (R (R (R Z5130 u27 27) u78 78) u91 91) u102 102),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2064 8),Z5724,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u87 Z2817 87),(R Z6928 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u12 Z460 12),Z3886,Z7592,(R u12 Z460 12)⟩,⟨(R u12 Z1430 12),Z5244,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u43 Z2245 43),(R Z5821 u102 102),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2978,Z7018,Z2978,Z2978⟩⟩,⟨⟨Z772,Z4460,Z7750,Z772⟩,⟨Z1625,(R (R Z5360 u27 27) u91 91),Z1625,Z1625⟩,⟨(R Z2482 u128 128),Z6310,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u109 Z3145 109),(R (R Z7226 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1024,(R Z4630 u102 102),Z1024,Z1024⟩,⟨Z1876,(R (R Z5656 u27 27) u91 91),Z1876,Z1876⟩,⟨Z2652,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2652,Z2652⟩,⟨Z3452,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3531,(R Z7355 u16 16),(R u65 Z28 65)⟩,⟨(R u87 Z1084 87),Z4702,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1949,(R (R Z5676 u27 27) u91 91),Z1949,Z1949⟩,⟨Z2679,(R Z6830 u30 30),Z2679,Z2679⟩⟩,⟨⟨(R u22 (R u8 Z261 8) 22),Z3773,(R Z7456 u30 30),(R u22 (R u8 Z261 8) 22)⟩,⟨Z1309,(R Z5150 u78 78),Z1309,Z1309⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5748,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2859,Z6961,Z2859,Z2859⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R Z4180 u78 78),Z7641,(R u43 (R u12 Z516 12) 43)⟩,⟨(R Z1490 u30 30),Z5266,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2310 45),Z5850,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3002 43),(R Z7066 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z883,(R (R Z4499 u27 27) u91 91),(R (R (R Z7790 u30 30) u64 64) u128 128),Z883⟩,⟨(R Z1675 u128 128),Z5408,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2517 113),(R (R Z6532 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3206 u128 128),(R Z7261 u30 30),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R Z7381 u16 16),(R u65 Z63 65)⟩,⟨(R u87 Z1177 87),(R Z5066 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2018,(R (R Z5692 u27 27) u91 91),Z2018,Z2018⟩,⟨Z2731,(R Z6885 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u87 Z342 87),Z3842,Z7506,(R u87 Z342 87)⟩,⟨Z1339,(R (R Z5168 u78 78) u102 102),Z1339,Z1339⟩,⟨Z2206,Z5773,Z2206,Z2206⟩,⟨(R Z2890 u128 128),(R (R Z6981 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4224 u102 102),(R (R Z7672 u64 64) u128 128),(R u45 Z622 45)⟩,⟨Z1518,Z5292,Z1518,Z1518⟩,⟨(R u45 Z2331 45),(R Z6037 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3073 u64 64),(R (R Z7171 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z986 u91 91),Z4534,(R (R Z7847 u64 64) u128 128),(R Z986 u91 91)⟩,⟨Z1772,Z5607,Z1772,Z1772⟩,⟨(R u113 Z2550 113),Z6718,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3261 u128 128),(R Z7295 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3674,Z7405,(R u65 Z118 65)⟩,⟨(R u87 Z1196 87),(R (R (R Z5115 u27 27) u78 78) u91 91),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2052,Z5708,Z2052,Z2052⟩,⟨(R (R Z2785 u86 86) u102 102),Z6915,(R (R Z2785 u86 86) u102 102),(R (R Z2785 u86 86) u102 102)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3873,Z7570,(R (R u8 Z375 8) u16 16)⟩,⟨Z1355,(R Z5190 u78 78),Z1355,Z1355⟩,⟨(R u107 Z2230 107),Z5800,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2959,(R Z7003 u30 30),Z2959,Z2959⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4306,Z7727,(R (R Z697 u16 16) u30 30)⟩,⟨(R (R Z1598 u23 23) u27 27),Z5343,(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6220,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3103 u128 128),Z7190,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z1004,Z4588,Z1004,Z1004⟩,⟨Z1840,Z5638,Z1840,Z1840⟩,⟨(R u113 Z2604 113),Z6760,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3395,(R Z7315 u16 16),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3733,Z7430,(R Z190 u72 72)⟩,⟨(R u87 Z1232 87),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u8 Z2068 8),(R Z5730 u102 102),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2821,Z6934,Z2821,Z2821⟩⟩,⟨⟨(R u12 Z471 12),(R Z4138 u78 78),(R Z7597 u30 30),(R u12 Z471 12)⟩,⟨Z1450,(R (R Z5248 u27 27) u91 91),Z1450,Z1450⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z5829 u102 102),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2984,Z7027,Z2984,Z2984⟩⟩,⟨⟨Z776,(R (R Z4472 u27 27) u91 91),Z7760,Z776⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5367,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2486 u128 128),Z6336,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3153,Z7233,Z3153,Z3153⟩⟩,⟨⟨Z1028,(R Z4640 u102 102),Z1028,Z1028⟩,⟨Z1884,(R (R Z5660 u27 27) u91 91),Z1884,Z1884⟩,⟨Z2661,Z6788,Z2661,Z2661⟩,⟨Z3458,(R Z7335 u16 16),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3570,(R (R (R Z7361 u16 16) u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u22 Z1099 22),Z4712,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1956,(R (R (R Z5680 u27 27) u91 91) u102 102),Z1956,Z1956⟩,⟨(R u49 Z2688 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z3799,Z7464,(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1316,(R Z5154 u78 78),Z1316,Z1316⟩,⟨Z2175,Z5754,Z2175,Z2175⟩,⟨Z2867,Z6966,Z2867,Z2867⟩⟩,⟨⟨(R u107 Z556 107),(R Z4188 u78 78),Z7648,(R u107 Z556 107)⟩,⟨Z1494,Z5270,Z1494,Z1494⟩,⟨(R u109 Z2315 109),Z5858,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3016 43),(R Z7098 u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z924,(R (R Z4505 u27 27) u91 91),(R (R (R Z7796 u30 30) u64 64) u128 128),Z924⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5587 u27 27) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3210 u128 128),(R (R Z7271 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,(R Z7389 u16 16),(R u65 Z67 65)⟩,⟨(R u87 Z1181 87),(R Z5071 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2026,(R (R Z5696 u27 27) u91 91),Z2026,Z2026⟩,⟨Z2748,Z6895,Z2748,Z2748⟩⟩,⟨⟨(R Z348 u72 72),Z3849,Z7525,(R Z348 u72 72)⟩,⟨Z1343,(R Z5174 u78 78),Z1343,Z1343⟩,⟨(R u43 Z2214 43),Z5783,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u49 Z2902 49),Z6990,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z634 45),Z4235,(R (R Z7684 u64 64) u128 128),(R u45 Z634 45)⟩,⟨Z1558,Z5300,Z1558,Z1558⟩,⟨(R u45 Z2335 45),Z6052,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3077 u64 64),(R Z7176 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z992,Z4542,Z992,Z992⟩,⟨Z1781,(R Z5617 u102 102),Z1781,Z1781⟩,⟨(R u113 Z2554 113),(R Z6722 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3318,(R Z7299 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z139,Z3680,Z7412,Z139⟩,⟨(R u87 Z1200 87),(R Z5120 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u8 Z2056 8),Z5714,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2792,(R Z6919 u16 16),Z2792,Z2792⟩⟩,⟨⟨(R u1 Z414 1),Z3877,(R (R Z7577 u64 64) u128 128),(R u1 Z414 1)⟩,⟨Z1359,(R (R Z5196 u27 27) u91 91),Z1359,Z1359⟩,⟨(R u107 Z2236 107),Z5806,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2965,(R Z7007 u30 30),Z2965,Z2965⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4424 u27 27) u91 91),(R Z7734 u30 30),(R Z748 u16 16)⟩,⟨(R u87 Z1606 87),Z5348,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6248 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u45 Z3113 45),Z7200,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z1008,Z4604,Z1008,Z1008⟩,⟨Z1853,Z5642,Z1853,Z1853⟩,⟨Z2628,(R Z6767 u16 16),Z2628,Z2628⟩,⟨Z3418,(R Z7320 u16 16),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3756,(R Z7435 u30 30),(R u65 Z221 65)⟩,⟨(R (R Z1253 u72 72) u86 86),(R Z5138 u78 78),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2083,Z5734,Z2083,Z2083⟩,⟨(R u87 Z2828 87),Z6938,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z477,(R Z4146 u78 78),(R (R (R Z7604 u30 30) u64 64) u128 128),Z477⟩,⟨(R (R Z1460 u76 76) u91 91),(R (R Z5252 u27 27) u91 91),(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R u107 Z2269 107),(R Z5834 u102 102),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2988,(R (R Z7035 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R (R Z4484 u27 27) u91 91) u102 102),(R (R Z7765 u64 64) u128 128),(R (R Z826 u76 76) u78 78)⟩,⟨Z1652,Z5376,Z1652,Z1652⟩,⟨(R u49 Z2505 49),(R (R Z6348 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7237 u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z1032,(R Z4648 u102 102),Z1032,Z1032⟩,⟨Z1888,(R (R (R Z5664 u27 27) u91 91) u102 102),Z1888,Z1888⟩,⟨Z2666,(R Z6797 u30 30),Z2666,Z2666⟩,⟨Z3464,(R Z7340 u16 16),Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37623 ok37623)
