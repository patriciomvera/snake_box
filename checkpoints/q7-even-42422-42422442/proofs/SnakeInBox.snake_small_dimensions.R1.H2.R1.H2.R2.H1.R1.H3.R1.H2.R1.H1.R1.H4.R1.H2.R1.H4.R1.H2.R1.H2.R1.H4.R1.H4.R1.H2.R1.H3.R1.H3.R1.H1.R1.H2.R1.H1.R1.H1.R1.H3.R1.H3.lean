import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s30452 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473695) (lf 57349) (lf 57349)) (node (lf 2080612377) (lf 7527091320773662916632) (lf 2080612377) (lf 2080612377)) (node (lf 139101174472885) (lf 116009617195046) (lf 139101174472885) (lf 139101174472885)) (node (lf 778271) (lf 1044928579018096682) (lf 778271) (lf 778271))) (node (node (lf 110510650499207) (lf 3473749) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727649128485) (lf 954873077803057180) (lf 57727649128485) (lf 57727649128485)) (node (lf 1646665) (lf 1153055659186454644) (lf 1646665) (lf 1646665)) (node (lf 128108608430249) (lf 8781695117560772362300) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113809185431691) (lf 107214463729692) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015105904783) (lf 9298275998224501112872) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644900102929465414) (lf 846753699786522636) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 66528306045013)) (node (node (lf 83418980840616371454885892) (lf 810742500590780432) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1098981675319574692) (lf 1117009263874277460) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 778329) (lf 8560036937906308562980) (lf 778329) (lf 778329)) (lf 70926889558077))) (node (node (node (lf 1597579) (lf 3309867) (lf 1597579) (lf 1597579)) (node (lf 10773348927599102173218) (lf 7822338305145354944536) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12819292335) (lf 950367284923760682) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 140746078748720) (lf 1876163) (lf 1876163))) (node (node (lf 7379454313395251101828) (lf 3162467) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127554691563656) (lf 1135001674701570078) (lf 127554691563656) (lf 127554691563656)) (node (lf 128107132035269) (lf 7674584199774221926408) (lf 128107132035269) (lf 128107132035269)) (lf 16040943819)) (node (node (lf 7600842263877932630150) (lf 1116999920575774750) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1369121227842846736) (lf 1135043457082949752) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 44535523156041) (lf 6936741461720796839950) (lf 44535523156041) (lf 44535523156041)) (lf 136905641205973)) (node (node (lf 3691192343) (lf 1135012668878323728) (lf 3691192343) (lf 3691192343)) (node (lf 105015642742935) (lf 1153037512211431432) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108004269683425430) (lf 6936777502612443775012) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 17181884654))) (node (node (node (lf 13221568645) (lf 3211577) (lf 13221568645) (lf 13221568645)) (node (lf 30239724216359) (lf 783718697226534940) (lf 30239724216359) (lf 30239724216359)) (node (lf 1614019) (lf 950362887414054962) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 882803388063350834) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624500363) (lf 3252619) (lf 13624500363) (lf 13624500363)) (node (lf 95119232770189) (lf 1116998271308333086) (lf 95119232770189) (lf 95119232770189)) (node (lf 7181279307) (lf 936823494652854280) (lf 7181279307) (lf 7181279307)) (lf 1957999)) (node (node (lf 44531361882121) (lf 116561319559252) (lf 44531361882121) (lf 44531361882121)) (node (lf 33538930286643) (lf 918839889180065844) (lf 33538930286643) (lf 33538930286643)) (node (lf 114912858316945) (lf 9002749779680795328532) (lf 114912858316945) (lf 114912858316945)) (lf 16712130791)) (node (node (lf 3825410057) (lf 1116976278524887064) (lf 3825410057) (lf 3825410057)) (node (lf 66524279021593) (lf 950357387439915022) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711884953) (lf 9445579732637779984420) (lf 16711884953) (lf 16711884953)) (lf 3227907))) (node (node (node (lf 10134610055) (lf 3342661) (lf 10134610055) (lf 10134610055)) (node (lf 1035923583082487942) (lf 954858784151683100) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8412670172896167502018) (lf 950363987596787772) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257863) (lf 1098986069003108408) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743109) (lf 878285499884830736) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026184060967) (lf 6715398561528040243240) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249052440094493409292) (lf 8781587002582412951560) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 8657903665)) (node (node (lf 3422724115) (lf 94567663894544) (lf 3422724115) (lf 3422724115)) (node (lf 33538661720085) (lf 954873085050912840) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327135043605) (lf 936830091722686484) (lf 64327135043605) (lf 64327135043605)) (lf 113643749955257345633878072)) (node (node (lf 4093878299) (lf 954857689203769368) (lf 4093878299) (lf 4093878299)) (node (lf 104466222497946) (lf 1071972719723921428) (lf 104466222497946) (lf 104466222497946)) (node (lf 6510321749) (lf 1044926379994841126) (lf 6510321749) (lf 6510321749)) (lf 3326221)))) (node (node (node (node (lf 548871) (lf 3260709) (lf 548871) (lf 548871)) (node (lf 6509813785) (lf 9297978751853001097240) (lf 6509813785) (lf 6509813785)) (node (lf 1432179319744348190) (lf 950363986120392742) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 876645) (lf 7674692304856976687146) (lf 876645) (lf 876645))) (node (node (lf 84122371432581) (lf 3408215) (lf 84122371432581) (lf 84122371432581)) (node (lf 31339370061833) (lf 1117009263874179100) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729796874309) (lf 7010393326728413020168) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835670185) (lf 9445831947411052724284) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 96217938927759) (lf 136352529055772) (lf 96217938927759) (lf 96217938927759)) (node (lf 131404458746023) (lf 1116988376643207214) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405666967755) (lf 9002812825677532119052) (lf 131405666967755) (lf 131405666967755)) (lf 112434528969722038816768052)) (node (node (lf 117110136283283) (lf 94567664451600) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098981675319459988) (lf 14160748592) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 581655) (lf 6567806592340562624548) (lf 581655) (lf 581655)) (lf 14020102025499227422780))) (node (node (node (lf 872488965) (lf 3178801) (lf 872488965) (lf 872488965)) (node (lf 99517413531813) (lf 954846690329395224) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564847) (lf 1098994318964588586) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 1071960072789655600) (lf 1990891) (lf 1990891))) (node (node (lf 1138699) (lf 3178857) (lf 1138699) (lf 1138699)) (node (lf 10994736874783047434250) (lf 7822230222052832739358) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 128106595131529) (lf 747672308155727880) (lf 128106595131529) (lf 128106595131529)) (lf 16980467885)) (node (node (lf 1187857) (lf 107215270035502) (lf 1187857) (lf 1187857)) (node (lf 92487031301390908245950482) (lf 918839888777412654) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750412361) (lf 936826793187737614) (lf 53331750412361) (lf 53331750412361)) (lf 139104664461493)) (node (node (lf 10268893319) (lf 954842292282884112) (lf 10268893319) (lf 10268893319)) (node (lf 1107989974220161174) (lf 116007872364556) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 5973385241) (lf 9002812838871671652388) (lf 5973385241) (lf 5973385241)) (lf 16510730430))) (node (node (node (lf 11074183301) (lf 3277117) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 954855485616750620) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 1044951123972915250) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876133) (lf 1153019369732112434) (lf 1876133) (lf 1876133))) (node (node (lf 15944059559941) (lf 3449251) (lf 15944059559941) (lf 15944059559941)) (node (lf 103915460010125) (lf 7822338308443889827870) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 846751500763332616) (lf 13758980235) (lf 13758980235)) (lf 16040943791)) (node (node (lf 5435957257) (lf 684626310076760080) (lf 5435957257) (lf 5435957257)) (node (lf 33538661834789) (lf 1135012671294242868) (lf 33538661834789) (lf 33538661834789)) (node (lf 114912791199888) (lf 7674593213570546450452) (lf 114912791199888) (lf 114912791199888)) (lf 2023655)) (node (node (lf 84122707067016) (lf 7822131139562495524888) (lf 84122707067016) (lf 84122707067016)) (node (lf 11511308765289616048152) (lf 1071972719321268238) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 680011) (lf 9003056033251550101540) (lf 680011) (lf 680011)) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3375437) (lf 13356032135) (lf 13356032135)) (node (lf 26940786663461) (lf 1116991671687872540) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670172895966150788) (lf 1071972722408276028) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 1099005860212703288) (lf 16040911015) (lf 16040911015))) (node (node (lf 774698310208405636) (lf 107212584484888) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637770743847) (lf 9150395800859894513704) (lf 34637770743847) (lf 34637770743847)) (node (lf 13758980237) (lf 9445831918823750402056) (lf 13758980237) (lf 13758980237)) (lf 1657395038999150640)) (node (node (lf 10134659219) (lf 954842291477118992) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 954875284074168396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974708232082422267924) (lf 8560136008302017871892) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 141303956283625)) (node (node (lf 4093878285) (lf 6641611576436974796824) (lf 4093878285) (lf 4093878285)) (node (lf 68723570810909) (lf 950352990869733412) (lf 68723570810909) (lf 68723570810909)) (node (lf 6241820749) (lf 7231970444888118886438) (lf 6241820749) (lf 6241820749)) (lf 3178773)))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 1106053) (lf 1106053)) (node (lf 6509797393) (lf 954868684320047128) (lf 6509797393) (lf 6509797393)) (node (lf 12953575599) (lf 1071972720931880998) (lf 12953575599) (lf 12953575599)) (node (lf 942183) (lf 9445669807928862441514) (lf 942183) (lf 942183))) (node (node (lf 110511187370117) (lf 3440987) (lf 110511187370117) (lf 110511187370117)) (node (lf 92919941079177) (lf 864783498035396638) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485877828) (lf 7010402333927667777544) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1117020816129196200) (lf 8781695121958818873412) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 113810124955787) (lf 878297595452440606) (lf 113810124955787) (lf 113810124955787)) (node (lf 1071961176664260774) (lf 100067101638710) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 131405532717199) (lf 7674692288364302270476) (lf 131405532717199) (lf 131405532717199)) (lf 136905641320661)) (node (node (lf 117110136283269) (lf 9297942718657935556624) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638441930791) (lf 116007603929096) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023641) (lf 801730896981262372) (lf 2023641) (lf 2023641)) (lf 17249050845))) (node (node (node (lf 2483134469) (lf 3162419) (lf 2483134469) (lf 2483134469)) (node (lf 125906229469349) (lf 9298275989428408090648) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 116011093688368) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 1153029265336860720) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 3441009) (lf 9597722763) (lf 9597722763)) (node (lf 96218878664843) (lf 864791194616905758) (lf 96218878664843) (lf 96218878664843)) (node (lf 8560262142083443769540) (lf 8560036922513145774088) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15369609389)) (node (node (lf 44531361898509) (lf 112163273834572) (lf 44531361898509) (lf 44531361898509)) (node (lf 12148170899) (lf 1135012670891589678) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 8781496933888400261134) (lf 53331750395977) (lf 53331750395977)) (lf 9298276040563618513076)) (node (node (lf 10671546503) (lf 711652306021744664) (lf 10671546503) (lf 10671546503)) (node (lf 31339772813337) (lf 1044951121422778380) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120901705) (lf 936838887815708708) (lf 8120901705) (lf 8120901705)) (lf 8658067553))) (node (node (node (lf 1105927) (lf 3211583) (lf 1105927) (lf 1105927)) (node (lf 100616656707719) (lf 100067101294620) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115943859833552900) (lf 116011093688376) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 9002893911361545863218) (lf 1892455) (lf 1892455))) (node (node (lf 81000833945388945089052676) (lf 3187075) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 846771849111306380) (lf 1116979577060327454) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679437) (lf 1098953083654176776) (lf 1679437) (lf 1679437)) (lf 1076488969238724782)) (node (node (lf 114908697059469) (lf 6715299469142098378768) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987412517) (lf 1135006070466150452) (lf 64324987412517) (lf 64324987412517)) (node (lf 696403) (lf 81367618945044) (lf 696403) (lf 696403)) (lf 70926621122665)) (node (node (lf 118757524684936) (lf 774711505085333528) (lf 118757524684936) (lf 118757524684936)) (node (lf 12685041835) (lf 116008409235476) (lf 12685041835) (lf 12685041835)) (node (lf 1810643) (lf 91263223595046) (lf 1810643) (lf 1810643)) (lf 3211529))) (node (node (node (lf 40134926082057) (lf 3490125) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061863) (lf 109964048269340) (lf 31339370061863) (lf 31339370061863)) (node (lf 4899528711) (lf 1044951124778221630) (lf 4899528711) (lf 4899528711)) (node (lf 1908841) (lf 1153055653616320568) (lf 1908841) (lf 1908841))) (node (node (lf 918828891447050372) (lf 107215269855256) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 61026049810447) (lf 954868685393788968) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832771277) (lf 7010402336126691033100) (lf 14832771277) (lf 14832771277)) (lf 7852679219)) (node (node (lf 7748434236364146507923) (lf 6715326490739862650896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 116561118232660) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330671253) (lf 9003056024455457079316) (lf 121510330671253) (lf 121510330671253)) (lf 9445854497302812360920)) (node (node (lf 86441664369572064459407374) (lf 7379508360984463310872) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1423205656064065564) (lf 950363985986175012) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 6241755165) (lf 9002857875967457067046) (lf 6241755165) (lf 6241755165)) (lf 3326229)))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 7600959361861928157208) (lf 352291) (lf 352291)) (node (lf 12953575607) (lf 950357389318963242) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 103358120001584) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261177481) (lf 3440993) (lf 110512261177481) (lf 110512261177481)) (node (lf 92919873962120) (lf 105564660285470) (lf 92919873962120) (lf 92919873962120)) (node (lf 114912455614661) (lf 738665108900970504) (lf 114912455614661) (lf 114912455614661)) (node (lf 7181262891) (lf 9445804936808404729936) (lf 7181262891) (lf 7181262891))) (node (node (lf 113811198697607) (lf 900827138461597726) (lf 113811198697607) (lf 113811198697607)) (node (lf 26941189333009) (lf 116559776055380) (lf 26941189333009) (lf 26941189333009)) (node (lf 1071971074416656526) (lf 9445831921022773657612) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 134706483601589)) (node (node (lf 7822230218758660702340) (lf 918839886764146704) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407757334) (lf 950363984107126792) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728663) (lf 1044925280483147812) (lf 1728663) (lf 1728663)) (lf 1153060609204125884))) (node (node (node (lf 4630814725) (lf 3309875) (lf 4630814725) (lf 4630814725)) (node (lf 1026915284316102788) (lf 954849988058529820) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 140750441922748) (lf 130856044576816) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564517) (lf 1071984262045827120) (lf 7852564517) (lf 7852564517))) (node (node (lf 10403045515) (lf 3178869) (lf 10403045515) (lf 10403045515)) (node (lf 11745452171) (lf 918839887703670814) (lf 11745452171) (lf 11745452171)) (node (lf 8560262142083443769480) (lf 7674611221371986198536) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 128658162942124)) (node (node (lf 3288473615) (lf 13087801440) (lf 3288473615) (lf 3288473615)) (node (lf 16308953267) (lf 9298276001523035996206) (lf 16308953267) (lf 16308953267)) (node (lf 6510223433) (lf 738671706507608084) (lf 6510223433) (lf 6510223433)) (lf 9298276040562678857908)) (node (node (lf 1253401) (lf 105563317043224) (lf 1253401) (lf 1253401)) (node (lf 66524279136281) (lf 950340894765252622) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711885013) (lf 1153011673150717988) (lf 16711885013) (lf 16711885013)) (lf 17249018049))) (node (node (node (lf 9597689991) (lf 3195205) (lf 9597689991) (lf 9597689991)) (node (lf 127005338427527) (lf 11543511068) (lf 127005338427527) (lf 127005338427527)) (node (lf 117111478853765) (lf 127557509644344) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927751) (lf 1044938474622779448) (lf 7449927751) (lf 7449927751))) (node (node (lf 9887797112474236461060) (lf 3416479) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 26941189349391) (lf 954857690277511208) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249052440094493458500) (lf 9445579717244617195528) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 8657952849)) (node (node (lf 936828446616682632) (lf 9150269686876188377104) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325524332597) (lf 954863183003811894) (lf 64325524332597) (lf 64325524332597)) (node (lf 1990867) (lf 7674647256766074994708) (lf 1990867) (lf 1990867)) (lf 113643749955258445950943288)) (node (node (lf 10671579275) (lf 9150341748868272947224) (lf 10671579275) (lf 10671579275)) (node (lf 12819194011) (lf 950363984912433172) (lf 12819194011) (lf 12819194011)) (node (lf 1728667) (lf 1153012772662280230) (lf 1728667) (lf 1728667)) (lf 3195149))) (node (node (node (lf 79791760605869320014209030) (lf 3490127) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57728185999399) (lf 12885688348) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503843527) (lf 1098994321514725456) (lf 15503843527) (lf 15503843527)) (node (lf 66527500509225) (lf 9445615774628938547260) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 81604190059559036492267526) (lf 1116999920173121560) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943850287122137102) (lf 900812290893873192) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832738445) (lf 738667308461096972) (lf 14832738445) (lf 14832738445)) (lf 1108019665060905138)) (node (node (lf 46732801155093) (lf 9150296708473952649232) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859460773) (lf 138551351017568) (lf 134702859460773) (lf 134702859460773)) (node (lf 8117540287063797563540) (lf 6567788577942053109796) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1153058410315186392)) (node (node (lf 104464276209814) (lf 810731502253277208) (lf 104464276209814) (lf 104464276209814)) (node (lf 12685058221) (lf 1071972720797663268) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 846770192460939306) (lf 16980353229) (lf 16980353229)) (lf 3522845))))) (node (node (node (node (node (lf 90117) (lf 3178789) (lf 90117) (lf 90117)) (node (lf 2080612369) (lf 7600878297068635340824) (lf 2080612369) (lf 2080612369)) (node (lf 1135012671898681516) (lf 950357389050527782) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8657838161) (lf 1098971775351849002) (lf 8657838161) (lf 8657838161))) (node (node (lf 92919001325703) (lf 3490133) (lf 92919001325703) (lf 92919001325703)) (node (lf 31338833158153) (lf 954875276826345500) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259987013) (lf 5239505895649074839560) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899593) (lf 9003056046445689634876) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 87420906365063) (lf 13087801372) (lf 87420906365063) (lf 87420906365063)) (node (lf 131404458746027) (lf 810743601981456430) (lf 131404458746027) (lf 131404458746027)) (node (lf 100948774286038799349235726) (lf 855760899175481356) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 66528305913909)) (node (node (lf 83418980840616371656237060) (lf 819749699845537808) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1098981675319574676) (lf 1135023662652194900) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 729159) (lf 8781397866791225835556) (lf 729159) (lf 729159)) (lf 68727329235005))) (node (node (node (lf 1597587) (lf 3326251) (lf 1597587) (lf 1597587)) (node (lf 10773348921001831055364) (lf 9150503878454858579992) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12819292319) (lf 950373881993625642) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 882808885621522480) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793297612932) (lf 3228003) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1400875) (lf 864786796570329118) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 8560027915313891016712) (lf 114912455598217) (lf 114912455598217)) (lf 16040943787)) (node (node (lf 7600842271574581174410) (lf 1135014319085289502) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1466419) (lf 864790096179003438) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 78069084061710) (lf 53331750412365) (lf 53331750412365)) (lf 136905641205941)) (node (node (lf 3691241495) (lf 7527172381168909221904) (lf 3691241495) (lf 3691241495)) (node (lf 135802505322663) (lf 950340894631034892) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288981) (lf 7231925407792333471780) (lf 6510288981) (lf 6510288981)) (lf 17181884606))) (node (node (node (lf 10000375941) (lf 3277113) (lf 10000375941) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 810740295393411100) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630403) (lf 950363986925699122) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 936846584397103154) (lf 15638241445) (lf 15638241445))) (node (node (lf 7453250302387237781643) (lf 3375481) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611234469) (lf 1135012669817847838) (lf 11611234469) (lf 11611234469)) (node (lf 5167996939) (lf 1044909887320358920) (lf 5167996939) (lf 5167996939)) (lf 7449927727)) (node (node (lf 3288473613) (lf 136352529055840) (lf 3288473613) (lf 3288473613)) (node (lf 31339638579237) (lf 954868686199095348) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912858284177) (lf 9445471637450629873684) (lf 114912858284177) (lf 114912858284177)) (lf 16712130743)) (node (node (lf 84628054252196339615170568) (lf 774706007527112728) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11511025036863824265240) (lf 116008006647822) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 778333) (lf 8560226089090658467876) (lf 778333) (lf 778333)) (lf 3252619))) (node (node (node (lf 11208351879) (lf 3408201) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981128999046) (lf 819754091852234780) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7822338331541218279556) (lf 950367286131720252) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 1044949469739221048) (lf 15638257831) (lf 15638257831))) (node (node (lf 112709673787525) (lf 107212047613968) (lf 112709673787525) (lf 112709673787525)) (node (lf 34637904994319) (lf 864786797241417768) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724082885) (lf 9002947931467330224136) (lf 114912724082885) (lf 114912724082885)) (lf 7047094321)) (node (node (lf 3422740499) (lf 105562780172304) (lf 3422740499) (lf 3422740499)) (node (lf 64325524299813) (lf 109964048465992) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762974726248130400632900) (lf 1098959680723943444) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141303956300021)) (node (node (lf 33537051025421) (lf 94568201322520) (lf 33537051025421) (lf 33537051025421)) (node (lf 103366039781530) (lf 1098994317488193556) (lf 103366039781530) (lf 103366039781530)) (node (lf 6510321741) (lf 1071947978161717286) (lf 6510321741) (lf 6510321741)) (lf 3162383)))) (node (node (node (node (lf 548875) (lf 3309861) (lf 548875) (lf 548875)) (node (lf 6509813777) (lf 900825488791502872) (lf 6509813777) (lf 6509813777)) (node (lf 174826577117230) (lf 950367284655325222) (lf 174826577117230) (lf 174826577117230)) (node (lf 942181) (lf 8781496949281563050026) (lf 942181) (lf 942181))) (node (node (lf 92918464454789) (lf 3424599) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728186064937) (lf 1135023662652096540) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535120437257) (lf 7674476113383164837896) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129425608) (lf 9445669818923978719294) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 113810124972175) (lf 138551552344092) (lf 113810124972175) (lf 113810124972175)) (node (lf 131403384938639) (lf 819754099771097140) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858300559) (lf 936825693676175372) (lf 114912858300559) (lf 114912858300559)) (lf 112434676543674628493180980)) (node (node (lf 99516071190661) (lf 864786795630805008) (lf 99516071190661) (lf 99516071190661)) (node (lf 1499191) (lf 950340894362599432) (lf 1499191) (lf 1499191)) (node (lf 103367511432038938879508502) (lf 765702100364902436) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 14020102025498824769596))) (node (node (node (lf 2483101701) (lf 3211569) (lf 2483101701) (lf 2483101701)) (node (lf 95119098552453) (lf 9150539907251877609496) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564831) (lf 1153037514493132842) (lf 1564831) (lf 1564831)) (node (lf 1925315) (lf 1098981670956531760) (lf 1925315) (lf 1925315))) (node (node (lf 1006739467) (lf 3285391) (lf 1006739467) (lf 1006739467)) (node (lf 1342130965958639626) (lf 810734800788160542) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 128107668971721) (lf 747672308692598792) (lf 128107668971721) (lf 128107668971721)) (lf 15772262573)) (node (node (lf 9346855575561) (lf 107214061436974) (lf 9346855575561) (lf 9346855575561)) (node (lf 11289920812058490978322) (lf 954868685796442158) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 5436465225) (lf 936826793187803150) (lf 5436465225) (lf 5436465225)) (lf 139104664330421)) (node (node (lf 12282175639) (lf 1116971880478933008) (lf 12282175639) (lf 12282175639)) (node (lf 1107986125593821334) (lf 116007872430092) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288969) (lf 9445534696641506197540) (lf 6510288969) (lf 6510288969)) (lf 2105473))) (node (node (node (lf 13221666949) (lf 3309885) (lf 13221666949) (lf 13221666949)) (node (lf 100617059377319) (lf 1116985074618007580) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926090784102505085681668) (lf 1071972721737187378) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547845) (lf 9002857882564526833714) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143965709) (lf 3473785) (lf 42333143965709) (lf 42333143965709)) (node (lf 12684992677) (lf 954849988864278558) (lf 12684992677) (lf 12684992677)) (node (lf 13893197963) (lf 936823494652919816) (lf 13893197963) (lf 13893197963)) (lf 16040911055)) (node (node (lf 44533509398537) (lf 5829855753602429288464) (lf 44533509398537) (lf 44533509398537)) (node (lf 33538661834773) (lf 954862083492184116) (lf 33538661834773) (lf 33538661834773)) (node (lf 114912791167120) (lf 9002758786880050085908) (lf 114912791167120) (lf 114912791167120)) (lf 2023607)) (node (node (lf 972861642219094152) (lf 711652310450946072) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819341491) (lf 950349691261059092) (lf 12819341491) (lf 12819341491)) (node (lf 1007691) (lf 9003083054849314373668) (lf 1007691) (lf 1007691)) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 3391821) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833174565) (lf 105565330522140) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 1098994320172548156) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1153049056546455608) (lf 16577781927) (lf 16577781927))) (node (node (lf 918813498284261508) (lf 878288798956634136) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 25841409253391) (lf 864791195287994408) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510062301381) (lf 639588116121894924) (lf 121510062301381) (lf 121510062301381)) (lf 13577380159482652917808)) (node (node (lf 10403094675) (lf 79171279880208) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995749) (lf 112163071721548) (lf 103915996995749) (lf 103915996995749)) (node (lf 134704738771141) (lf 9002857866071852417044) (lf 134704738771141) (lf 134704738771141)) (lf 141303956283609)) (node (node (lf 33537050976269) (lf 864786796167675928) (lf 33537050976269) (lf 33537050976269)) (node (lf 173726931255324) (lf 950357388916310052) (lf 173726931255324) (lf 173726931255324)) (node (lf 8389369941) (lf 7674692302657953431590) (lf 8389369941) (lf 8389369941)) (lf 3195157)))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 1138821) (lf 1138821)) (node (lf 6509764625) (lf 105563317600280) (lf 6509764625) (lf 6509764625)) (node (lf 12953575583) (lf 1098994318696153126) (lf 12953575583) (lf 12953575583)) (node (lf 843843) (lf 9445804915917683802154) (lf 843843) (lf 843843))) (node (node (lf 110512261111941) (lf 3318163) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104447402149) (lf 9150341752166807830558) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135164195684672269221896) (lf 7674485120582419595272) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1117020815994978472) (lf 9003056050843736145988) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 113811198697611) (lf 878300893987373086) (lf 113811198697611) (lf 113811198697611)) (node (lf 1071952929991475342) (lf 1116992774689718326) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 131405532684431) (lf 8560136003903971360780) (lf 131405532684431) (lf 131405532684431)) (lf 136905641320629)) (node (node (lf 810731505810817156) (lf 864790094165737488) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638307680295) (lf 950357387037261832) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777815) (lf 90163711967268) (lf 1777815) (lf 1777815)) (lf 17249050813))) (node (node (node (lf 4630618117) (lf 3195187) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 94568603435036) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744829) (lf 116011630624816) (lf 141300197744829) (lf 141300197744829)) (node (lf 7047258181) (lf 1044949469739221040) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403029131) (lf 3457393) (lf 10403029131) (lf 10403029131)) (node (lf 129204361732267) (lf 7822239229252087496734) (lf 129204361732267) (lf 129204361732267)) (node (lf 7969930299079227113608) (lf 8781397851398063046664) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16980222125)) (node (node (lf 1140973577) (lf 113262785462350) (lf 1140973577) (lf 1140973577)) (node (lf 16308936883) (lf 954858784957300782) (lf 16308936883) (lf 16308936883)) (node (lf 5436448841) (lf 9445579720543152078862) (lf 5436448841) (lf 5436448841)) (lf 9298276040563618382004)) (node (node (lf 12282224791) (lf 756688302966538264) (lf 12282224791) (lf 12282224791)) (node (lf 66524279136309) (lf 1071972719187050508) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973286937) (lf 1044925280483213348) (lf 5973286937) (lf 5973286937)) (lf 8658034785))) (node (node (node (lf 1006706695) (lf 3350935) (lf 1006706695) (lf 1006706695)) (node (lf 127005875314855) (lf 12886310940) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747322053) (lf 116011227922488) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 9445777898717966041138) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887797105876965343236) (lf 3219847) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1433647) (lf 9298275992726942973982) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 1152996279987929096) (lf 42336231399437) (lf 42336231399437)) (lf 8657952873)) (node (node (lf 114908697059465) (lf 864774701002719248) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987412501) (lf 105565330866230) (lf 64324987412501) (lf 64324987412501)) (node (lf 679955) (lf 846758097833033748) (lf 679955) (lf 679955)) (lf 70926621122617)) (node (node (lf 118757524668552) (lf 6641584554839210524696) (lf 118757524668552) (lf 118757524668552)) (node (lf 12685041819) (lf 950357387842568212) (lf 12685041819) (lf 12685041819)) (node (lf 1810635) (lf 846767993437683750) (lf 1810635) (lf 1810635)) (lf 3227913))) (node (node (node (lf 79790579942186610048679940) (lf 3359055) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 112163071557660) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893181639) (lf 1044951125180874820) (lf 13893181639) (lf 13893181639)) (node (lf 8121032777) (lf 8781505966376422457404) (lf 8121032777) (lf 8121032777))) (node (node (lf 918828891648401540) (lf 927848735823216664) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 61027123585063) (lf 105564391342120) (lf 61027123585063) (lf 61027123585063)) (node (lf 14027432077) (lf 7674485122781442850828) (lf 14027432077) (lf 14027432077)) (lf 16577896691)) (node (node (lf 1220629) (lf 864777999537651728) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 1117009268706312276) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206549) (lf 9445777882225291624468) (lf 134705007206549) (lf 134705007206549)) (lf 1153058410315284712)) (node (node (lf 105014032031887) (lf 7527082313574408159256) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953559221) (lf 950367284521107492) (lf 12953559221) (lf 12953559221)) (node (lf 8389369885) (lf 9445579733737291612198) (lf 8389369885) (lf 8389369885)) (lf 3375385)))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 9150485864056349065240) (lf 417827) (lf 417827)) (node (lf 106115691307167) (lf 116009885696042) (lf 106115691307167) (lf 106115691307167)) (node (lf 1892581) (lf 114354578456624) (lf 1892581) (lf 1892581))) (node (node (lf 110512261243017) (lf 3473761) (lf 110512261243017) (lf 110512261243017)) (node (lf 127554691580068) (lf 954857689606422558) (lf 127554691580068) (lf 127554691580068)) (node (lf 128106595147973) (lf 6567779555349635563528) (lf 128106595147973) (lf 128106595147973)) (node (lf 1958123) (lf 9445831958406169002064) (lf 1958123) (lf 1958123))) (node (node (lf 113811198828687) (lf 927848736225869854) (lf 113811198828687) (lf 113811198828687)) (node (lf 3288719401) (lf 1117009267364134996) (lf 3288719401) (lf 3288719401)) (node (lf 1071971074416623758) (lf 6567779558648170446862) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 139104933028069)) (node (node (lf 954862087049461892) (lf 954868683783176208) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730988573316399126) (lf 950373879711924232) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2023623) (lf 1098968476816900132) (lf 2023623) (lf 2023623)) (lf 17249001663))) (node (node (node (lf 9463472261) (lf 3391797) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682362613892) (lf 86867861291036) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 17181450430) (lf 134154579509296) (lf 17181450430) (lf 17181450430)) (node (lf 6778560549) (lf 1153049056546455600) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 3228021) (lf 11476787339) (lf 11476787339)) (node (lf 15772016811) (lf 927847086958428190) (lf 15772016811) (lf 15772016811)) (node (lf 8560262142083443753096) (lf 74770549178376) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 138554170245292)) (node (node (lf 44533509398543) (lf 136352529645688) (lf 44533509398543) (lf 44533509398543)) (node (lf 16308920467) (lf 864791196093300788) (lf 16308920467) (lf 16308920467)) (node (lf 5436416017) (lf 6936714443421567451156) (lf 5436416017) (lf 5436416017)) (lf 8121147447)) (node (node (lf 1677893641) (lf 900803493189877784) (lf 1677893641) (lf 1677893641)) (node (lf 31339638497305) (lf 950349690858405902) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564368537) (lf 7674692301558441803812) (lf 14564368537) (lf 14564368537)) (lf 141304157634752))) (node (node (node (lf 10134560903) (lf 3227973) (lf 10134560903) (lf 10134560903)) (node (lf 127005875298439) (lf 136350985551900) (lf 127005875298439) (lf 127005875298439)) (node (lf 125907571875973) (lf 130856044576824) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927719) (lf 1098981670956531768) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743115) (lf 3441021) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026184060971) (lf 94569275064360) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344237589254090412032012) (lf 7674701293364533772296) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8657952817)) (node (node (lf 114358941237388) (lf 9297843639466133225488) (lf 114358941237388) (lf 114358941237388)) (node (lf 31339638464533) (lf 1116992771199860790) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728659) (lf 9002812830075578630164) (lf 1728659) (lf 1728659)) (lf 113643749955258445950812216)) (node (node (lf 1302683) (lf 810742501127651352) (lf 1302683) (lf 1302683)) (node (lf 12013887643) (lf 950367283447365652) (lf 12013887643) (lf 12013887643)) (node (lf 1663131) (lf 801731996895559718) (lf 1663131) (lf 1663131)) (lf 3244301))) (node (node (node (lf 79791760605869320014209028) (lf 3375445) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727112241161) (lf 136352327729180) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893165191) (lf 1071984268823871592) (lf 13893165191) (lf 13893165191)) (node (lf 108807751456828358694338600) (lf 8560226102284798001212) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 81605370723237347941498886) (lf 107212987154460) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015105904807) (lf 9150539916047970631720) (lf 105015105904807) (lf 105015105904807)) (node (lf 8117504253868195217548) (lf 9002749775282748817420) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007157)) (node (node (lf 46732801187861) (lf 9297870661063897497616) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460757) (lf 1135043458425127032) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002018649834406036) (lf 747687701855387684) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1153058410180968664)) (node (node (lf 104464276209806) (lf 9150395792063801491480) (lf 104464276209806) (lf 104464276209806)) (node (lf 16980091061) (lf 1098994318561935396) (lf 16980091061) (lf 16980091061)) (node (lf 138553297895628) (lf 1153014971685535786) (lf 138553297895628) (lf 138553297895628)) (lf 3359007))))) (node (node (node (node (node (lf 90119) (lf 3195173) (lf 90119) (lf 90119)) (node (lf 6509813789) (lf 7822239225953552613400) (lf 6509813789) (lf 6509813789)) (node (lf 1564735) (lf 116009617260582) (lf 1564735) (lf 1564735)) (node (lf 106390194929471084095537232) (lf 7010609518202224869418) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 110511187370119) (lf 3539285) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728185999397) (lf 954876376337989660) (lf 57728185999397) (lf 57728185999397)) (node (lf 40136939708425) (lf 630578717843881992) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899561) (lf 9445777904215524180028) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 96216999387271) (lf 113262784528412) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403384971407) (lf 819750801236213806) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929465358) (lf 936825693676109836) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 68727329169461)) (node (node (lf 99516071190675) (lf 105564660170768) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098977826827436180) (lf 9298276022413756923988) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 974937) (lf 9002758795676143108132) (lf 974937) (lf 974937)) (lf 14020102025499227619388))) (node (node (node (lf 873778601320824964) (lf 3359023) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 88255274414891845003001860) (lf 9150512885654113337368) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564855) (lf 1044951123436044330) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 936852081955274800) (lf 1990887) (lf 1990887))) (node (node (lf 7379454317793767399558) (lf 3309923) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1342097980609806346) (lf 6715425577628246376478) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 128107668906181) (lf 8781388844198808289288) (lf 128107668906181) (lf 128107668906181)) (lf 15772246187)) (node (node (lf 7600842271574581174406) (lf 13087801516) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11289650596080848748562) (lf 864791195690647598) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 5436465229) (lf 846754799298150414) (lf 5436465229) (lf 5436465229)) (lf 136905641074869)) (node (node (lf 10268893331) (lf 7600959357463881646096) (lf 10268893331) (lf 10268893331)) (node (lf 855784546461073558) (lf 950350790235832332) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973385289) (lf 7674647265562168016932) (lf 5973385289) (lf 5973385289)) (lf 17181819070))) (node (node (node (lf 11074117765) (lf 3178813) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952419553314) (lf 819747494782369820) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1663171) (lf 950367285460631602) (lf 1663171) (lf 1663171)) (node (lf 2007269) (lf 1071954575231483954) (lf 2007269) (lf 2007269))) (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (node (lf 12684992683) (lf 7822320294045380313118) (lf 12684992683) (lf 12684992683)) (node (lf 13893214411) (lf 1152996279987863560) (lf 13893214411) (lf 13893214411)) (lf 7449731119)) (node (node (lf 44533509398541) (lf 138551552344160) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339638579221) (lf 105565196648500) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912724066449) (lf 747678905762365460) (lf 114912724066449) (lf 114912724066449)) (lf 2023667)) (node (node (lf 84122774184073) (lf 6641539518842936737816) (lf 84122774184073) (lf 84122774184073)) (node (lf 11511308765289750364200) (lf 950362884998135822) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 761931) (lf 9002947946860493013028) (lf 761931) (lf 761931)) (lf 3285391))) (node (node (node (lf 13355835527) (lf 3424585) (lf 13355835527) (lf 13355835527)) (node (lf 1035927981531652230) (lf 105565196288028) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8412634141899923931268) (lf 950373883201585212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 1153035862406725688) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552868493) (lf 878288798419763216) (lf 112711552868493) (lf 112711552868493)) (node (lf 61027123601455) (lf 864790095776350248) (lf 61027123601455) (lf 61027123601455)) (node (lf 14027432139) (lf 9445669789237164769288) (lf 14027432139) (lf 14027432139)) (lf 8657707057)) (node (node (lf 3422773267) (lf 900799095143366672) (lf 3422773267) (lf 3422773267)) (node (lf 64325524299797) (lf 1117002671636545608) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762089264516544363790356) (lf 1153002877057695764) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 136905775554793)) (node (node (lf 1946329101) (lf 1116987275789402136) (lf 1946329101) (lf 1946329101)) (node (lf 104465551409306) (lf 1153037513016737812) (lf 104465551409306) (lf 104465551409306)) (node (lf 8389402717) (lf 1098969576328593446) (lf 8389402717) (lf 8389402717)) (lf 3293455)))) (node (node (node (node (lf 548883) (lf 3326245) (lf 548883) (lf 548883)) (node (lf 1946361873) (lf 918839887301017624) (lf 1946361873) (lf 1946361873)) (node (lf 1432179319744348190) (lf 950373881725190182) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 827427) (lf 9002857878166480322602) (lf 827427) (lf 827427))) (node (node (lf 110510650499205) (lf 3473751) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727649128457) (lf 136347495694364) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259970569) (lf 639585917098639368) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129425576) (lf 8781587035567761784900) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 113811198713999) (lf 878294296917508126) (lf 113811198713999) (lf 113811198713999)) (node (lf 131404458745999) (lf 105565197271092) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967695) (lf 1044912086343680012) (lf 131405666967695) (lf 131405666967695)) (lf 112434676557187076642734132)) (node (node (lf 117108257235077) (lf 783705506442493968) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638441930803) (lf 950350789967396872) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777875) (lf 6936741473815424745508) (lf 1777875) (lf 1777875)) (lf 17249050869))) (node (node (node (lf 4630585349) (lf 3244337) (lf 4630585349) (lf 4630585349)) (node (lf 125905692598437) (lf 9298113859841822457880) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819292335) (lf 116010422517808) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 1153024867290284080) (lf 1990851) (lf 1990851))) (node (node (lf 2885787659) (lf 3375473) (lf 2885787659) (lf 2885787659)) (node (lf 10994736874783047434250) (lf 9150395795362336374814) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 128107132035209) (lf 6936723444023752441864) (lf 128107132035209) (lf 128107132035209)) (lf 16980418765)) (node (node (lf 1140973581) (lf 107215270084660) (lf 1140973581) (lf 1140973581)) (node (lf 12282405043) (lf 105564793995310) (lf 12282405043) (lf 12282405043)) (node (lf 6510223439) (lf 7231970431693979353102) (lf 6510223439) (lf 6510223439)) (lf 134705544077493)) (node (node (lf 10671546515) (lf 1134986279256850448) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974220062870) (lf 950362884863918092) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120967257) (lf 846766893926121508) (lf 8120967257) (lf 8120967257)) (lf 8658067577))) (node (node (node (lf 13221798021) (lf 3326269) (lf 13221798021) (lf 13221798021)) (node (lf 96218610196615) (lf 95669054717980) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681079912863791333380) (lf 1098994319501459506) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 9445579740334361378866) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143932933) (lf 3506553) (lf 42333143932933) (lf 42333143932933)) (node (lf 11611185293) (lf 9150539910550412492830) (lf 11611185293) (lf 11611185293)) (node (lf 15772246155) (lf 1044909887320424456) (lf 15772246155) (lf 15772246155)) (lf 16040911023)) (node (node (lf 5436219409) (lf 774702708455309328) (lf 5436219409) (lf 5436219409)) (node (lf 64325524299827) (lf 9150539922645040398388) (lf 64325524299827) (lf 64325524299827)) (node (lf 114912656949392) (lf 6936741465019331723284) (lf 114912656949392) (lf 114912656949392)) (lf 16577781943)) (node (node (lf 118757524684948) (lf 9150296712871999160344) (lf 118757524684948) (lf 118757524684948)) (node (lf 12819341483) (lf 950350790772703252) (lf 12819341483) (lf 12819341483)) (node (lf 1007643) (lf 9445831934216913190948) (lf 1007643) (lf 1007643)) (lf 3547567))) (node (node (node (lf 1122313) (lf 3440973) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 954863182198259740) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302198343) (lf 1153037515701092412) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 1099009158747635768) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046280383705464964) (lf 878297595049787416) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026049810471) (lf 9150404808059149271080) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027432133) (lf 639588116658765836) (lf 14027432133) (lf 14027432133)) (lf 1657395038596497456)) (node (node (lf 12013707411) (lf 774706006990241808) (lf 12013707411) (lf 12013707411)) (node (lf 103915996995733) (lf 1135019269169315916) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311307415701) (lf 9445579723841686962196) (lf 119311307415701) (lf 119311307415701)) (lf 136905641238745)) (node (node (lf 85837127663780156267462668) (lf 6715425574329711493144) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 173731159187508) (lf 116009483042852) (lf 173731159187508) (lf 173731159187508)) (node (lf 6241820701) (lf 8560136018197622521894) (lf 6241820701) (lf 6241820701)) (lf 3227925)))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 1204357) (lf 1204357)) (node (lf 303139) (lf 1116998270905679896) (lf 303139) (lf 303139)) (node (lf 1581247) (lf 1153037514224697382) (lf 1581247) (lf 1581247)) (node (lf 942187) (lf 97860293378096) (lf 942187) (lf 942187))) (node (node (lf 92919001391241) (lf 3375457) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447402121) (lf 810742501530304542) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877768) (lf 7674512142180183867400) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925227) (lf 9445804930211334963268) (lf 1925227) (lf 1925227))) (node (node (lf 96217938911367) (lf 878301993499017246) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071961176664260750) (lf 12886311008) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1071971074416656582) (lf 9002857861673805905932) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 139104664576213)) (node (node (lf 954846693886673028) (lf 9150404794865009737744) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730989123407855638) (lf 116007603994632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728711) (lf 846766893926055972) (lf 1728711) (lf 1728711)) (lf 16980549853))) (node (node (node (lf 2483200005) (lf 3227955) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 783713199668314140) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953567420) (lf 116012436029488) (lf 12953567420) (lf 12953567420)) (node (lf 7047258149) (lf 1071971067906097200) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476770955) (lf 3482023) (lf 11476770955) (lf 11476770955)) (node (lf 11611234443) (lf 9150404802561591132190) (lf 11611234443) (lf 11611234443)) (node (lf 8560226109437932765320) (lf 9445480638052814864392) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 138554170441932)) (node (node (lf 26939175854089) (lf 12885688355) (lf 26939175854089) (lf 26939175854089)) (node (lf 133602810945683) (lf 1116988373153349678) (lf 133602810945683) (lf 133602810945683)) (node (lf 6510223437) (lf 738671705970737172) (lf 6510223437) (lf 6510223437)) (lf 9150688575524852891828)) (node (node (lf 12282159239) (lf 94568200765464) (lf 12282159239) (lf 12282159239)) (node (lf 31339772715033) (lf 1098994316951322636) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120901657) (lf 1071946878650089508) (lf 8120901657) (lf 8120901657)) (lf 17249050873))) (node (node (node (lf 2617319431) (lf 3547567) (lf 2617319431) (lf 2617319431)) (node (lf 100617059360903) (lf 109962706092060) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713432342661) (lf 116011630624824) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 9003083062545895768114) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797112474236461066) (lf 3375485) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 26941189349415) (lf 783720904437121064) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388872717) (lf 7674692286165279014920) (lf 44535388872717) (lf 44535388872717)) (lf 7449944145)) (node (node (lf 114908697043081) (lf 7822104113566684741648) (lf 114908697043081) (lf 114908697043081)) (node (lf 33538930286629) (lf 1116998272918945846) (lf 33538930286629) (lf 33538930286629)) (node (lf 1745107) (lf 801722101290909716) (lf 1745107) (lf 1745107)) (lf 66528306077753)) (node (node (lf 2080612379) (lf 864783497632743448) (lf 2080612379) (lf 2080612379)) (node (lf 12819259563) (lf 116008409301012) (lf 12819259563) (lf 12819259563)) (node (lf 1810587) (lf 936839987327270950) (lf 1810587) (lf 1810587)) (lf 3293449))) (node (node (node (lf 79791760533807327459983364) (lf 3440975) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128487) (lf 113262583201820) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503794375) (lf 1044949469739245648) (lf 15503794375) (lf 15503794375)) (node (lf 8121032745) (lf 9445588753031174275132) (lf 8121032745) (lf 8121032745))) (node (node (lf 1171471) (lf 954870333587488792) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 1116998271979421736) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832738501) (lf 9445399575458545303564) (lf 14832738501) (lf 14832738501)) (lf 16443662515)) (node (node (lf 29139004497941) (lf 7822131135164449013776) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322573461) (lf 1135023667215827028) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 9445831925420820168724) (lf 134704470204565) (lf 134704470204565)) (lf 1153058410315284696)) (node (node (lf 105014031999119) (lf 7600869289869380583448) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559213) (lf 950373881590972452) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 8560226090190170095654) (lf 14832804045) (lf 14832804045)) (lf 3408153)))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 9298059816646293913624) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 950362886877184042) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 127550328602672) (lf 1925349) (lf 1925349))) (node (node (lf 6198790635083801870468) (lf 3490145) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044928033423917192) (lf 94568603975710) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 110514274869385) (lf 738665109437841416) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925323) (lf 9445804950002544263272) (lf 1925323) (lf 1925323))) (node (node (lf 6420178585566483398790) (lf 954870333990141982) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3288719377) (lf 136350985551968) (lf 3288719377) (lf 3288719377)) (node (lf 1071970524325265550) (lf 6936714440123032567822) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 139104933028053)) (node (node (lf 954862087250813060) (lf 105562780729360) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015642841255) (lf 1044951121154342920) (lf 105015642841255) (lf 105015642841255)) (node (lf 1630359) (lf 1153011673150652452) (lf 1630359) (lf 1630359)) (lf 17248936127))) (node (node (node (lf 10000343173) (lf 3359031) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682631049348) (lf 1116979577059786780) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 17181450428) (lf 140751649374256) (lf 17181450428) (lf 17181450428)) (node (lf 1908965) (lf 1153052355081388080) (lf 1908965) (lf 1908965))) (node (node (lf 13624270987) (lf 3277173) (lf 13624270987) (lf 13624270987)) (node (lf 1053937981860438154) (lf 954868684722700318) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1663051) (lf 846751500763267080) (lf 1663051) (lf 1663051)) (lf 1135035764260307116)) (node (node (lf 1140957193) (lf 109964249792584) (lf 1140957193) (lf 1140957193)) (node (lf 1089971177462849682) (lf 819754094670823476) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 6510223377) (lf 7674584206371291693076) (lf 6510223377) (lf 6510223377)) (lf 16712130803)) (node (node (lf 3825410069) (lf 954846689523630104) (lf 3825410069) (lf 3825410069)) (node (lf 66524279119913) (lf 950350790370050062) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711885001) (lf 8560136017098110894116) (lf 16711885001) (lf 16711885001)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 3260741) (lf 11208302727) (lf 11208302727)) (node (lf 819750800968704134) (lf 138550008840220) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 125908377247941) (lf 134154579509304) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040927463) (lf 1153024867290284088) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787531) (lf 3506557) (lf 112709673787531) (lf 112709673787531)) (node (lf 34637904994343) (lf 1116987276863143976) (lf 34637904994343) (lf 34637904994343)) (node (lf 12248998395249496195084) (lf 7674728314962298044424) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 7449747505)) (node (node (lf 114358941237384) (lf 711647907975233552) (lf 114358941237384) (lf 114358941237384)) (node (lf 64325255864357) (lf 918844288031883336) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 9445534687845413175316) (lf 1744981) (lf 1744981)) (lf 113643491687329514818043960)) (node (node (lf 1269907) (lf 819749700382408728) (lf 1269907) (lf 1269907)) (node (lf 104466222563498) (lf 950373880517230612) (lf 104466222563498) (lf 104466222563498)) (node (lf 120960373571738) (lf 846767993437749286) (lf 120960373571738) (lf 120960373571738)) (lf 3260685))) (node (node (node (lf 84122371432583) (lf 3391829) (lf 84122371432583) (lf 84122371432583)) (node (lf 31339370061861) (lf 138551351017500) (lf 31339370061861) (lf 31339370061861)) (node (lf 15503777927) (lf 1099005866588143720) (lf 15503777927) (lf 15503777927)) (node (lf 136904835915977) (lf 8781587031169715273788) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 87420906365067) (lf 13087637532) (lf 87420906365067) (lf 87420906365067)) (node (lf 96218744414351) (lf 1116985074618466344) (lf 96218744414351) (lf 96218744414351)) (node (lf 1695823) (lf 747674507178983436) (lf 1695823) (lf 1695823)) (lf 68727597867093)) (node (node (lf 83417800140907063963435012) (lf 864783497095872528) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702322458773) (lf 7600977402648716738632) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 6936723459416915230756) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2072701)) (node (node (lf 104464276177038) (lf 9297969744653746339864) (lf 104464276177038) (lf 104464276177038)) (node (lf 16980091053) (lf 1153037514090479652) (lf 16980091053) (lf 16980091053)) (node (lf 794719) (lf 801734195918815274) (lf 794719) (lf 794719)) (lf 3408159))))) (node (node (node (node (node (lf 155655) (lf 3227941) (lf 155655) (lf 155655)) (node (lf 2080579601) (lf 9150404799263056248856) (lf 2080579601) (lf 2080579601)) (node (lf 34638307647519) (lf 950362886608748582) (lf 34638307647519) (lf 34638307647519)) (node (lf 843877) (lf 7231970447087142141994) (lf 843877) (lf 843877))) (node (node (lf 110512261111943) (lf 3359063) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727112224777) (lf 116554675683356) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 6936606350433440595976) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474212521) (lf 9445804925813288452156) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113809185431687) (lf 13087014940) (lf 113809185431687) (lf 113809185431687)) (node (lf 105015105872015) (lf 105564794617902) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929432590) (lf 801717703244398604) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 112434676557187077582389300)) (node (node (lf 117108257235091) (lf 927836090902626320) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857884217955877012) (lf 116007604314120) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 974919) (lf 9445480653445977653284) (lf 974919) (lf 974919)) (lf 114852675792889672658288700))) (node (node (node (lf 1089541) (lf 3457327) (lf 1089541) (lf 1089541)) (node (lf 10773348927598900822020) (lf 9298086838244058185752) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819226783) (lf 1071972721200316458) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 1044938474622779440) (lf 1892547) (lf 1892547))) (node (node (lf 7379454317793767399556) (lf 3342691) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1342130966160039970) (lf 864790095105261598) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 119310502109321) (lf 9445471630853560107016) (lf 119310502109321) (lf 119310502109321)) (lf 16980467917)) (node (node (lf 7600842271574514024582) (lf 13087637600) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11289920813158069854242) (lf 900825490267897902) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 44535523155985) (lf 855761998687109134) (lf 44535523155985) (lf 44535523155985)) (lf 139104664461525)) (node (node (lf 10671562903) (lf 7600977371862391160848) (lf 10671562903) (lf 10671562903)) (node (lf 1107989974220161190) (lf 950352989259120652) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901717) (lf 8781451909986754379812) (lf 8120901717) (lf 8120901717)) (lf 140753999085758))) (node (node (node (lf 13221601413) (lf 3244349) (lf 13221601413) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 105564390883356) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 950373882530496562) (lf 1613893) (lf 1613893)) (node (lf 1876165) (lf 1098976173398360114) (lf 1876165) (lf 1876165))) (node (node (lf 42333143932939) (lf 3424633) (lf 42333143932939) (lf 42333143932939)) (node (lf 11611234445) (lf 9298059819944828796958) (lf 11611234445) (lf 11611234445)) (node (lf 15772262603) (lf 7674647250169005228040) (lf 15772262603) (lf 15772262603)) (lf 16040943823)) (node (node (lf 3288473609) (lf 1135043458626453624) (lf 3288473609) (lf 3288473609)) (node (lf 64325255864371) (lf 1116998272784728116) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912791199944) (lf 6936723450620822208532) (lf 114912791199944) (lf 114912791199944)) (lf 16577880247)) (node (node (lf 119307280490633) (lf 864778000074522648) (lf 119307280490633) (lf 119307280490633)) (node (lf 11511308765289750265880) (lf 950363984509779982) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1007709) (lf 9445669804630327558180) (lf 1007709) (lf 1007709)) (lf 3293443))) (node (node (node (lf 11208417415) (lf 3457353) (lf 11208417415) (lf 11208417415)) (node (lf 1384489) (lf 954862082686615580) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 1044951124644003900) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 1071984262045827128) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835717) (lf 878297594512916496) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026184060943) (lf 7822230227550390878248) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758980293) (lf 9445804897225986129928) (lf 13758980293) (lf 13758980293)) (lf 1657395038999347280)) (node (node (lf 82814444134824463330082835) (lf 918813493921284112) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987297813) (lf 927853686309896268) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 7231970434992514236436) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141303956300009)) (node (node (lf 4093878293) (lf 1135001674298916888) (lf 4093878293) (lf 4093878293)) (node (lf 1548349) (lf 950350791846445092) (lf 1548349) (lf 1548349)) (node (lf 6510321693) (lf 7010609516003201613862) (lf 6510321693) (lf 6510321693)) (lf 3522835)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509797401) (lf 927847086555775000) (lf 6509797401) (lf 6509797401)) (node (lf 12953575607) (lf 1044951123167608870) (lf 12953575607) (lf 12953575607)) (node (lf 876647) (lf 9445579735936314867754) (lf 876647) (lf 876647))) (node (node (lf 92919001325701) (lf 3490135) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728185999369) (lf 774711505487986718) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874249) (lf 6936615357632695353352) (lf 57729796874249) (lf 57729796874249)) (node (lf 1049465172316979368) (lf 9445669822222513602628) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96217938911371) (lf 107213927727134) (lf 96217938911371) (lf 96217938911371)) (node (lf 855780147877691534) (lf 98967590010932) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131405532717255) (lf 1098955282677432332) (lf 131405532717255) (lf 131405532717255)) (lf 139104933028083)) (node (node (lf 117110136316053) (lf 9150368766067990708240) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772796967) (lf 950352988990685192) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777863) (lf 9002776810074652622884) (lf 1777863) (lf 1777863)) (lf 141304224719037))) (node (node (node (lf 1409392645) (lf 3309873) (lf 1409392645) (lf 1409392645)) (node (lf 99517145063557) (lf 1116976278525444120) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819292319) (lf 14160429104) (lf 12819292319) (lf 12819292319)) (node (lf 1089999768121016514) (lf 1071964470836232240) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 2885804043) (lf 3408241) (lf 2885804043) (lf 2885804043)) (node (lf 11745468587) (lf 9297969747952281223198) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906121) (lf 7674593206973476683784) (lf 128107668906121) (lf 128107668906121)) (lf 16980418733)) (node (node (lf 26939175854093) (lf 107214598307894) (lf 26939175854093) (lf 26939175854093)) (node (lf 133602945179827) (lf 1116998272382074926) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436465169) (lf 7674692289463813898254) (lf 5436465169) (lf 5436465169)) (lf 9298276040563618513108)) (node (node (lf 12282159251) (lf 9298275985030361579536) (lf 12282159251) (lf 12282159251)) (node (lf 31339772813353) (lf 950367282910494732) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288921) (lf 882795691481956388) (lf 6510288921) (lf 6510288921)) (lf 70926889590881))) (node (node (node (lf 7231862348606289805445) (lf 3162431) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005338443943) (lf 98967589650460) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681115941660810297348) (lf 1153037515030003762) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 8560172053591711318066) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887580933094851559428) (lf 3539321) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12684992653) (lf 9298113863140357341214) (lf 12684992653) (lf 12684992653)) (node (lf 8634004080183119200394) (lf 1071931485487300616) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040714415)) (node (node (lf 79724190736521) (lf 6641512492847125954576) (lf 79724190736521) (lf 79724190736521)) (node (lf 29140480991253) (lf 1116991671688233012) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 801722100888240148) (lf 1728595) (lf 1728595)) (lf 2039929)) (node (node (lf 972861642219094152) (lf 9297870665461944008728) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819341467) (lf 950352989795991572) (lf 12819341467) (lf 12819341467)) (node (lf 104576584825608356753915930) (lf 6936741474914936373286) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3178761))) (node (node (node (lf 22541666164743) (lf 3457357) (lf 22541666164743) (lf 22541666164743)) (node (lf 57727112241189) (lf 1116992771199516700) (lf 57727112241189) (lf 57727112241189)) (node (lf 6912811079) (lf 950367286265937982) (lf 6912811079) (lf 6912811079)) (node (lf 9076870068535266164902) (lf 1153052355081388088) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828891648401546) (lf 878300893584719896) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 61027123585067) (lf 927847087629516840) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912724033677) (lf 6936615359831718608908) (lf 114912724033677) (lf 114912724033677)) (lf 1990771)) (node (node (lf 12013723795) (lf 6641539514444890226704) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460787) (lf 113262583349326) (lf 134702859460787) (lf 134702859460787)) (node (lf 134705007206597) (lf 9002866873271107174420) (lf 134705007206597) (lf 134705007206597)) (lf 141303956185305)) (node (node (lf 1302559) (lf 864790094702608408) (lf 1302559) (lf 1302559)) (node (lf 173731159187484) (lf 950362886474530852) (lf 173731159187484) (lf 173731159187484)) (node (lf 8389369933) (lf 8781496947082539794470) (lf 8389369933) (lf 8389369933)) (lf 3277077)))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 1135012669415194648) (lf 319523) (lf 319523)) (node (lf 106115691372719) (lf 116009885630506) (lf 106115691372719) (lf 106115691372719)) (node (lf 942147) (lf 1098976173398310960) (lf 942147) (lf 942147))) (node (node (lf 110511187435657) (lf 3408225) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104447385737) (lf 819749700785061918) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485861384) (lf 6125057697579801018376) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449960491) (lf 9445777915210640457808) (lf 7449960491) (lf 7449960491))) (node (node (lf 113810124955783) (lf 107215269904414) (lf 113810124955783) (lf 113810124955783)) (node (lf 1071961176664227982) (lf 109962706288712) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 936862535504150670) (lf 9445579719443640451084) (lf 936862535504150670) (lf 936862535504150670)) (lf 139104664576181)) (node (node (lf 954862087250813074) (lf 900825488254631952) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 93696104703966975552176150) (lf 950362884595482632) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2023635) (lf 936838887815643172) (lf 2023635) (lf 2023635)) (lf 16980549821))) (node (node (node (lf 4630683653) (lf 3277107) (lf 4630683653) (lf 4630683653)) (node (lf 1026919682631073957) (lf 105563719712796) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 140750441922748) (lf 127557509644336) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564549) (lf 1153035862406725680) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 3506545) (lf 13624254603) (lf 13624254603)) (node (lf 15772000427) (lf 900825489194156062) (lf 15772000427) (lf 15772000427)) (node (lf 8560262138234951729288) (lf 6936741458422261956616) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 138554170441900)) (node (node (lf 44531361898505) (lf 12885688387) (lf 44531361898505) (lf 44531361898505)) (node (lf 12282388627) (lf 1135002771931267118) (lf 12282388627) (lf 12282388627)) (node (lf 5436448785) (lf 6567779561946705330196) (lf 5436448785) (lf 5436448785)) (lf 9298262528114529304756)) (node (node (lf 6715326495144419672198) (lf 810731499300290584) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 66524279136297) (lf 1153037512479866892) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564368585) (lf 1098968476816965668) (lf 14564368585) (lf 14564368585)) (lf 17249050817))) (node (node (node (lf 2617368583) (lf 3178821) (lf 2617368583) (lf 2617368583)) (node (lf 127005875364007) (lf 116559775957020) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377215173) (lf 116012436029496) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986864231) (lf 9445831941913494585394) (lf 7986864231) (lf 7986864231))) (node (node (lf 9887797112474035109892) (lf 3391869) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 34637904994347) (lf 105564660367400) (lf 34637904994347) (lf 34637904994347)) (node (lf 51132458639373) (lf 8560136001704948105224) (lf 51132458639373) (lf 51132458639373)) (lf 7449944113)) (node (node (lf 79724123619464) (lf 684626314640162832) (lf 79724123619464) (lf 79724123619464)) (node (lf 33538930286613) (lf 1135012671428460598) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728707) (lf 6936777493816350752788) (lf 1728707) (lf 1728707)) (lf 113643749955258445950943320)) (node (node (lf 10671579283) (lf 7822176175558769311768) (lf 10671579283) (lf 10671579283)) (node (lf 12819259547) (lf 950362885400789012) (lf 12819259547) (lf 12819259547)) (node (lf 1728715) (lf 1044926379994775590) (lf 1728715) (lf 1728715)) (lf 3178765))) (node (node (node (lf 79791760605864921497911300) (lf 3457359) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833174537) (lf 116561118134300) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512007) (lf 1044951125986181200) (lf 13490512007) (lf 13490512007)) (node (lf 7047028777) (lf 7674728343549600366652) (lf 7047028777) (lf 7047028777))) (node (node (lf 43433863667727) (lf 107212585041944) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957880799342247591950) (lf 1135012670488936488) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 13758931085) (lf 6567779557548658819084) (lf 13758931085) (lf 13758931085)) (lf 16577880243)) (node (node (lf 46731190542357) (lf 711647912404434960) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996881045) (lf 136352327729248) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406084) (lf 747687701318516772) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1121531563521933528)) (node (node (lf 87421510402190) (lf 7822230218754297856024) (lf 87421510402190) (lf 87421510402190)) (node (lf 16980123837) (lf 1044951123033391140) (lf 16980123837) (lf 16980123837)) (node (lf 16980353237) (lf 9445669805729839185958) (lf 16980353237) (lf 16980353237)) (lf 3522841)))) (node (node (node (node (lf 1204363) (lf 3260715) (lf 1204363) (lf 1204363)) (node (lf 10773132748219717271556) (lf 7600977376260437671960) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12953575583) (lf 950363986388828202) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 134148203675696) (lf 1990885) (lf 1990885))) (node (node (lf 7379382255801213173892) (lf 3514795) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127554691580040) (lf 1116987276192055326) (lf 127554691580040) (lf 127554691580040)) (node (lf 128107132035271) (lf 6936714436824497684488) (lf 128107132035271) (lf 128107132035271)) (lf 1925291)) (node (node (lf 7600770206283894702214) (lf 107212987695134) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288670225) (lf 138550008840288) (lf 3288670225) (lf 3288670225)) (node (lf 1712209) (lf 6936723447322287325198) (lf 1712209) (lf 1712209)) (lf 139104933028021)) (node (node (lf 1237015) (lf 1116998270368808976) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 1071972718918615048) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023575) (lf 801730897383931940) (lf 2023575) (lf 2023575)) (lf 16577847487))) (node (node (node (lf 11074084997) (lf 3178809) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 94569274605596) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 116010422566962) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 846774590507515954) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476885643) (lf 3342709) (lf 11476885643) (lf 11476885643)) (node (lf 103915460059301) (lf 105563720253470) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302231115) (lf 855758700152225800) (lf 5302231115) (lf 5302231115)) (lf 138553767592108)) (node (node (lf 26939175837705) (lf 113262784675918) (lf 26939175837705) (lf 26939175837705)) (node (lf 1482805) (lf 900825490670551092) (lf 1482805) (lf 1482805)) (node (lf 114912858317001) (lf 8560027921910960783380) (lf 114912858317001) (lf 114912858317001)) (lf 2040055)) (node (node (lf 31337759285257) (lf 83569326391320) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279119897) (lf 950352989393338382) (lf 66524279119897) (lf 66524279119897)) (node (lf 14564270233) (lf 9002857874867945439268) (lf 14564270233) (lf 14564270233)) (lf 3219847))) (node (node (node (lf 13355786375) (lf 3293509) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981531660455) (lf 105564793585692) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 117111747289221) (lf 140751649374264) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 1098982770468175928) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835723) (lf 3383707) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941189316623) (lf 6641611585233067819048) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249052440094493458444) (lf 8560226073697495678984) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 8657903697)) (node (node (lf 114358941221000) (lf 756683904920027152) (lf 114358941221000) (lf 114358941221000)) (node (lf 64325255864341) (lf 927851487286640712) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610181) (lf 846758097833099284) (lf 64327403610181) (lf 64327403610181)) (lf 113643749955258445145505848)) (node (node (lf 1269899) (lf 105564660236312) (lf 1269899) (lf 1269899)) (node (lf 104466222563482) (lf 1044951121959649300) (lf 104466222563482) (lf 104466222563482)) (node (lf 1810525) (lf 936839987327336486) (lf 1810525) (lf 1810525)) (lf 3293453))) (node (node (node (lf 92918464454791) (lf 3424597) (lf 92918464454791) (lf 92918464454791)) (node (lf 26940786647049) (lf 918844280247222300) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486430125394151096454) (lf 1099009165123027054) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915945) (lf 9445669817824467091516) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 96216999387275) (lf 107214061027356) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384971431) (lf 1134999473396383784) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028331806735) (lf 76969572433932) (lf 61028331806735) (lf 61028331806735)) (lf 68727597867061)) (node (node (lf 83418980840614172431630340) (lf 783720902826508304) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 846776247694688404) (lf 954875277631717452) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9003002017000365523092) (lf 7674593222366639472676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727732084797)) (node (node (lf 855771350710796430) (lf 864791194214252568) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115557138605) (lf 950352991003951142) (lf 106115557138605) (lf 106115557138605)) (node (lf 778319) (lf 9002812842170206535722) (lf 778319) (lf 778319)) (lf 3440927))))))
set_option maxRecDepth 524288 in
private def p30452 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x338c0648add1e721fa411d82c306e232e47728c95043202b40f5802f07e2211442388490f7a1f0c3e2881911761f7415480d70c2a1344385855d0ac2337479dc44108d13ce67868c8b02fe335456a8ce30192009c026804919ba325421f81eb0ac20fc442387c310b622ec227870d09021d3c3aa869119bd2b76324817f15aa331c56e87e9046e01241c14add843605fc66a80c9058632e47728adc9e6b01a42d048bd8cba1a3242ec85d115622f2786c045059a1fa256ecf211e1a0fb23f4c649047105fe56a8ce319822e6c79a8377192a332c0bf8045059208e4776864319ba337c2b0828b0eaa060656c8f0115b905fe79a8ccb06d6331c1bb8c9515aa338c0648c8b005e0b2c7768cdd087e18dc2b08f3908a213440bf86490d3e0fec35e417f99160b2c7768cdd15aa338c31b8f3506ee3254017843f0ac203241b58cc719963ce422881610de2330465c8ee51e761ef43f48829117205fc0c0870901960f041904f3b9e6a0dac663821b10323c5a79cc1610de2086c42b885d0f7a1f1441887ef117a0ca438483b902fd3cd632482cb046d2b563268f3515aa33541bc82bf046d2b5679a82c315a93cde03182609e23234c4154ad59e6a1934064823704720df41b98027008a32546658cc7191607ac10d83eb15aa211416987bd1e2220c4657838f06492b5610d816107d6211442387bd0f8620c43f6832502fa0e341da8cdb15aa104456b4f358c9a032465c82191dca3cd411b823906fa0de40228c9519aa3c3c6454f35859a322c1658cd51dca32e410c80c91e6a0df47878c949dcb32e4660869305b23b940318c929e6b0b3464582cb19aa32e410c864d019208ec0088049192a3c3c772ccb919820b4c34982db04c219a467040c99dca0322793c8d1101d3b9619f8219043632e46638f3519963b9411682bf19aa0d5c1ac8c9519c61bd415a82b707aa0f6c7934ee59996086c663821919720cfc7728c95009208f43268ce307a20d6466a4f35843232e419f8f1d8c920b0c11b40c9867e0324324823704760b2c0248cd51e3a3252799c04d0c9e08ea409c7c310253cc641188a78c321f2445340c98192331c19f8ccb06820d141a38cd5192a338c024864d1e530b2c11e4f1b80923b86326823c934b110c03285130cce11fa064c33f1dc232540248ee30192332a1e3c6e10f3a3392064cee1192a0cfc0648ea30dea338c1ac8f1a81933ca465c822d1dc232540b6804904ce0cfc660838b06723cac79088190f7a20a441f884510ae0b2c1668cd519160d64671832101921d3c1e381b90325112e35a83ef8d3a1772064ccc113461cc42ae85750f1a0fbc66e8ce50196032421f86e10db6112c66f8ce109022692797c44f19b93cb6428840a9e5732e4660869305ae0e7466d4f299dc2325415f8cd5045a0f541ed82b5056e3cac37a8f289e57335419f8f271e53338c1ac8cca9e4f3a8c0b6804917363c9422285dd0ae6066a792c62f004a096c31780250e9a06d41d64ee19dc23b9465c4f1d86ae332a770c33f1dc20e2c78e8f2319c60d7c6654f238c9a1bd411e801506790fbe3be83ee9dc33b8478ecf1d19953c8678b8f1f859a322a78ec3571e370b2c66a4f198f1e1da43984ee199960d5c1af8cd51dc2338a78bc0ad05493b86133833f1982193437a823d002a005c0138045009a0cf46458cdd079602b421f8cdb05ae0a9440c881b0f7a1efc4088f17195e0a4c1258cdf0c662c1c77083f709a21aea78bc2450ca2196c317869b19c13c564088f1391a6206a788c0110026098431182bc864b058419248378f8a20da787c1eb015a0fac1528f0d9dfe2112785c8d1107d3c2677f87d69e0f1104026864f08c93c162ae856119ba3c0e220804d0c9e119a780c5b90af93bfe46888189dfb204446988329df7086c003805106520e2c1314ef9800e0ca277bc01905793bd62c983ac9de716fc25c47df91261f7a778c7db1ddf230442d4eed809a193c11c4eeb8ac22782774c38f19953b9e46088069dcb332c1ab834519aa0f446634ee38c9208f2770c7d710ae035c0bd84509dbf1f0c45186189ad3324c67080bb0d460af235fc2cf0d771aec30e86be96fb086402b82eb048d1fee46f87fa934b197475941258c821a2a091c123003204924d1c6f506e61cd2297c52f0a7614cc4d1452f8a5e268c29289a48a5f14dc2978b7c934f0edc1e089fe8ea71d4c3aa87511cdd1d4e74e87531ccd268e4d3852b134534fe6b48d3f06ca36f26b4c36306ce35a276ec0550caa091a76dc29f0532190c3454ed98182177276bc58d01723b5605e85dc90cf22d44334693995e330416a8cb88d231a4c30d86909da70bfc76844a5894a126c2d04ed18d461b42767ceb703fe12ee0ec8024896b12ec2c784b49d9b11042ba864b08d11a8635085dc9d9716fc0e74ec98b7e0742763c8971d8b236443e4ec3897e136a43cc4cb0a391f2e3e588789d83063c0e74ebf88e6131429f85169d7b0abc1fe83e09d7711cc28d4eb9995232ec13c8cc283a717040e841c983a6164c0e44eb7835a075c0ff4eb586160992759c63f0d153ac635386ad0c5d3abe35486af0c5d3ab60ed81f89d57166c2c88ea9813612da2e1c5b507721d6a2c0c5510b02170c2b34ea7942a2d541d88b469d4b32540de8cca816f02cc05b85dc9d4705b419e4ea1842a088a74fc04301d5) (ReplayFast.packedGroup 6 0x33041908add0f870c3420a8b228c2705fc2348caf12fe1a4c65c821904ce184c0028f450485184e0bf8469045208ac65786510c26183c3038ccb001225fc3498cb90432099c06487c30552331c40c881b0f7a1efc41f88571022090c000805113060f141e18c950e9e06e40b681991db600942ae848108823cba4c1c17312fe1a4c65c821902fe099c30782a910321ef441f8ccb01923c02234ccaf0cb6338432886130c1e181c0bf829f0c86332c4bf86931972086413380c908d2009c022804d009208bc645898119ba325458180ad061a1f0c1548cdb198e20641c887bd107e215c1e2874f1db61204227855d0ac2268c67144698c1e25fc3498cb9043211a41534851840e0f0a234cccb08d205fc14f8643047a32bc4bf86931972086413380c91032206c3de87bf107e20441e18243000a1f0c66383711d4911a60bf829f0c8608f4657865b19c218443078607199625fc349838f160a331c64a836b06e633542348ce28e1717e43cc446992fe32e410c80c91e1e0a9c64588190f7a22e4385400990a218442348cc70012004c4bf8693195e05fc1338cc1053e190c11e837106d60dcc64a8cd519c6260c40c87bd1052211445c832110a2181c32d8ce11df2324c0978c8b0e17032434d8ad915ce1c2a77cc0c90162322c774c1eb07d521462348cc7002600240bf829f0c8608f41b5897f04ce260c40c87bd0fae0dc464a8851195e32e45be8c9301621f124c1c0a912fe1a4c65c88a384320a92428c469198e0024054801312fe1a4c65c82190192203c40887bd0f7e1f5c45c881b0552182430a86950c9208f41b8836b06e632546718ae70f8a2b643854469815225fc3498cb9043211a440887bf10360a92234c0a90f8625fc34984688f8725fc3498caf197208640bf82670192183c30882a9103620743df87c31996204441a88a2801325fc3498caf197208640bf826701920024663822d103620743df87c3102220d442886111996228e1c78ef9048521464bf86930012331c116881b0f7e2044234ccaf197208640bf82671dd20912116c97f19720864790400990a20b2c0bf8229045a260c0548021003e004c4bf8693195e32e410c826717363d3c122824716fa0e2c0048c93067a02f405c83e10c521bbc37a85dd054a0c34671881d19c21f0c34b88a30c3218dc66e87f708d217dc35a4f4f92fe32e410c8f4590221efc40d8f2090a3260c054897f0d2632bc65c821902fe099c660860f0cb60aa4670881910361ef43df8ccb1052214419082cd191604bc649830d19b60e442054d6982860c824c1c17f130608a44bf8693019235a466a83f516453c0675283c29ad325fc06483e71646077c20a83e0930702a4010897f0d2632bc65c821902fe03245818231054a20743e1883513061844328865b19c2332c7a58cc70666261634d862e930702a44bf8cb904321a4c152881b0f7e20440648b03195e05fc133824516fa324c0588b05192a260c66a836b13092c161b889859dd2331a4c1cc8b12fe32e410c80c91e1d25fe1618cc11ad2336c4c18caf05f62c1400c80b50176322c0ac8c93025e25fc4c282e719c219a42078264960b260c7aa8cae930735a466d8ccb13060e3c1ea8cc6930735a466d82c319822c1405a80bb19160564649812f05be25fc4c2841713052c1610b8d6919b6332c0bf8267160a0c046498f01101e1ef47a24b059ad2336c1618cc1057a1a8c67082e1160e103c5824d698586332c0bf826719823d143de880f1e9e32bc10b82dd07223b9412282430cb6015c6b44f4f9eaa02d405d8f4e9eab05fc1498cdf0586330436b8ce11ea71a7c17f82bc9e9f322c0bf829319be0b0c6608c9302b20b8c0978f4f12fd3d16422817f1e8a08c416180c90d3e1adc3be83fb1ea53d4609783209e8b0b0c665817f04ce03247a28f510526190c657823d008a26041808cdb1dca2c3440787bd0d3e211435b877d01920fdc7a9c3ed19a9260664580c91982324c0ac812f13013d467a2817f1982337c14f8f4f85fe2ba27a2c2c31e8a3d3634f82bc9e8b0b0c7a24f4b842e0e3c1934f0185a63b9402b8cdb1e02091a7a4c80f11a23d1e41483209e8b004c7714f438c921ada7a0c1f502393cf610b82d3048a091c1c9805719b60c046494f018cb60c0c6704ee585a6085c1c882450486196c02b8ce1060a324a574c6d719c12b9e3be86b695bb04e46494ad98aba158466e8ad58882290e27b846888a310fc31b856108a1216e0248377047920c62db857a8fef13d427385dc8f9b1ef441883288c1b234441841818f9a1fda0bfcccb02fe335456a8ce301922e6c7868c8b0c920604304860b0c1a18c431b8cdf19ba3bb479982c319723b9405682a9103220743de87c30fae20d43e28c9506e2331c56e8781064e33941c5838f1e7a32ba3e2cc8b015a335466081eb005e3ce20c0cb9b1982032456a8ce31e82012464a804d19ba15840c08cdf1e1a322c0bf8cd503d610fc01387c50efa19245218271195e198c3478481089e216c3e1884707d5290e024804d15b208cc5214ad995b21aec2fa857e83030124026828b0eaa2b9c119818095cf2b9c7808ae89e8305fc66a8f0d191603243f482c319723b9410c8f2110321ef44228f3f83d20faa79ec66304c61a3403380690ede1d9c2d04f398286033a3e2c6491e1a322c0bf8cd515aa)) (q (ReplayFast.packedGroup 6 0x9f466a835519721ef440188d1042a1a4c16983090cf632ba349cccb0012328466a8355198209f43de88071182211c1f6877d1006234440c8b9b0d261a543c0892512fe0b42349c009194232e410a82ab054e02bc3498f2b1d49249666086950d6e18f449240f38c8a1e62077c0ef002603ca005cccb0012002c6504f058b7a1682780c5c1039d3be631d8cdd00961fdc7664ef78012328410a8221043e18e43e48ce280170d6c1ae8c950016338a76dc6690d463bdc132436d8012328410a836f06da338c64a8639006a0892752c66919262c3603182649617167c0e74b098b821cfc3bb4b07900e23044238f3e960b192c39847d98d2e1f62154c69705e202bc1544ae199960024650835507160f0a3dec009194208543de47bf80ae0bac10a87bf048e181c307822113062b9a3dfc215101e204446888d31006206c110860915cd1ef63de821f0f7e338a56fcae1065a2b7a581c0610b412126455884895d308444dc4ae7815e0bac15447d985da196c3ec4add8e862b662de86890eed290e10a826b05e609124d1c4d101a5260e77f88029303004408e47818efa1ad43228ce30f3a1e024bfc4e909f2177245fc475097122a60f381e9192a322c0b680430325213632f862e906711dc01247818f0233923e6c43f0ac2113a3e4c0091942009c01c803519ba32542ba87c382da066a3dfc645001232840138039006a00c466e8c95191611042ba8a428f7b085431c836304411dee055812f019d19ee40c880f054e0a943078005048d194e2db85a08867330413e8cca878f0024650817f8686332a074c06904c503260258ecc80171bd47514009998205fc133897f19720864004829319be002c3bd80c919b63c8440c881b0f7a1efc41483210dae338433482cd191604bc64980631d6a0e2c79640c9998205fc004829319be1b5c1e38ce0801700244bf8cb901923304005869719c2192433480e9047a0044022898106163ad458182d719b6103c58640e9801225fc65c800b0d2e3384307817f0526337c6658cc101d233541b58cc70cf60e341e38cda81d3002c32486950c2a18240bf80090526337c66580c919821b8435b8ce50efa1e341f68ce3109a1d5438387c9117d002e004800b01d23352005c17f00120a4c66f800b0ca6338406484330ef62c0c1858981008a3b8a3bdc97f19721dec660443392fe32e466084330ef70b5c4c18cda886705fc0048ccb0526337c1bc8ce30eaa0dac663800b0ca633843e18cdb06122c243b98433160d1dce3b985910ef51f0e0bf8ccb12fe32e410c826701920e3415383c51e162062005c97f197233043e18cd50f9a336c16b883306d6002c663483382fe00246658cc10f9a336c4bf8cb905ae0a4c66f821904ce0324581824b16160e346638f2319c60a9c527875510321ef4414883f064208341e447cd930620ca33dc97f19720864064837706f2325467181610de21f3433d483380121f0c66a83cb198e05fc1498cdf019233040058b0306122ba2005c17f00120a4c66f897f197208641bb8379192a338c37886310cf61ef440c88a10552002c30c467b82fe0024665829319be1d543188267019222a445c867b0e12120478247c3801203a6074883319b60e744d1800912fe32e43e18cc0906725fc65c8cc105ae268a074c0e919820f9c4bf8cb913460b5c4198cda934705fc0748231198200241498cdf12fe32e410c80c9054e20643de884507da1b5c3be8ce10d361ada419c17f045e00244bf8cb919820b4c16d82d919c2324c3348063106609924c1c00912fe32e466082db19c205fc1498925878e337a419c40f124a0f8c3e2c1df03ba0092074ccc100120f9c4bf8cb901922c3407483dd081e10443e18b0281d333040bf80090526337c4bf8cb9043203240748cdb05ae0a9c40c87bd108a0fb436b8ce10c921a6c57340e9801225fc65c80c9198203a41ce87c385b60b646708c9308d319a40318eb4845b0864787400992fe1a4c6578cb9043205fc13380c9199608b40048cc7071e091440887bf103620cc7a58615054d00261168ccb12fe1a4c6578cb9043205fc133800919b60e4412288110f7e206c790817f04ce25fc65c8219195e1a4c1168ccb0012336c1c8824510221efc40d880f0f7a211414f8643019211a41b58cd5054e0fb434a8ae688d305fc1338ccb195e002466d839112fe32e410c8693045a091440887bf10360a7c321823d008a3c5c645400988d225fc34980c901d20dcc00440e98f862c32004c17f053e190c004869b08d21adc35c85f907961e743cc400988d208b40bf800912fe1a4c6578cb904ce03246608ce10d2e0f2c3ec87bd0fae20a419081290f8a03a458647c599c233044bf869302fe11a41338cb9195e08b434b87d90f7a20a419081290fae03241e580090f8603a61178371192a03a43e247d98432203c40c8247000a0aa23e1c411160511a6116897f0d2632bc65c821902fe099c2348ce10d2e1f0c1238005055220643de882912fe05fc349826719820c84166814319151f0e4bf8cb919c21a5c10c88110f7e206c15480ad1e3d11a64bf8693197208642348f208c27234c3ec446982fe08a4116897f0d2632bc65c82670192206c3df881116fa1f0c649422d92fe1a4c234822d10321ef44148ccb195e184c1c88cdb02fe11a4114865b19c225fc34982670192) (ReplayFast.packedGroup 6 0x5ec428487d90fa12427d9c5b50dfa3d7c7d8cf570eb93ebe07e810300493d7e2da85f31ebd3da60c78f689f5b14a47ca4fab8a721baa432c8c910c93ea6317871b0e7a1dc23fcc8550ff120d646088349f4f1efc3af4fa58e861c7c3ba4fa38e861de27d0c71f0ee5331e2398543198d3e7e1db8f9d8e761d7a78bc5bb1e2d102621784089f37038c0124f998aa215927cbc6751c753e562368494904f22d441382f89f271bb446388c911613e463da8f8f8e7e1dd27c6c44909211f1e00788930f8d3dfe2128f7e9e2f1cac78b4f8b8c7a18ba2bdc5550bee15ea7c4c1df162b13242ee49df962a08144ef4f878b3a072a56dc89f110521ce46f887295330fec56d49df93be2a627c2c5510b4e05ec38185ed0acd32be2aa8cae881b155420649df93be2c52459c8b511653e0e2c9859f0ee93e0633a875e9eff0cb43de4f7d84da32ea2bbc4570aed3dee3da8f798e7e1e8a4efcf7713bd20c62aa85f70e5620c27bbc42b0f013c5e2aa85f71e2d3ae66eb828f1d713dd612083989ee722d441349df841e277a46bc2a307c50e9e1d388d69ee33d5c3ad4f5f8aa205dc7af4f6f832206240124f6d8366076c0ff4f6b898a17727b2c18700490e9e46c88c4874b0e942cf83a69d4b3a943ab4f118e963d9240dc81b1e220c827b4c1ab1ecf16ec0e64f658f6e1e8a7b1c5d507bd3d862a88f5f8dfa159a7aec42508113d6e2dd8cc09eb3025c7644f579d8a23127aac03b01d920f646f883c9e9f1b247a2488791be221c2c54f458e8a1d24317457b8b7615ea43bc8b510ed3cf63958f2f8bee1e62796c32303420e52200c40108793cae20a83f708713c8e2d385f30aa21bf43c381e70acd3c860d38ce09e3f10ac7564f17831e15ea787c5b11e1719cc3af4ef9865a0e0a77bc5ab0a721812772c10b1d7d3b36331868e9d6b02dc0124ea58b0e125211bc643046d338e2cf8ce188263ab266fc7410e7a18ba45dc8c11175337620f87a28df3156437c4cdb85e238a2665c42b0f51331e0858516998315542fa857a997315542bd4caf88a615da650c541098a13ea64ac5550aed227644f889c814f1a6c21940a5814a00440534c938cba322e31e868e97371b24366862e961b1c4c391862e95c30cb41ee4adb865a0f7a51fc5c103991f662e087d893a3076407e81f690bf28fc56d89d110bd2b7e3a181b315af0cb41d44a8f83b63ab41ef81ad03660cf24e8cadb13a2104c56b49d18f0227441078a3e9487236446b485191b621442b34925892e21f643e88a991b2218a42fc205151d2146464887e909f108c0d98eac8feb21f446c87f490331cfc3dc880f882a1e8a403c65d0f411f660d581cc8f93155439086a10c5d1c6e387871b0c5d1efe44e889f11991ef60d5874b07511e060d38eac899b077c26685dc8d2716e43ba42238072088a206c5f508a615e2205c66d0cd61682204c74b0f4503a633680e8878f188c0bfc05d04c1002e1e3840b198205fc66d82d30016331c0048ca119960e3413e840d1006201446888d3109e21044288408878f002c1e38cc68817102c665467b8c7a1a32205ccc105a6002c663800919420d0c13e832108161032219c63d0d7105fe0bf8009086632820bfc00b198e0024650821502fe32bc17d8309060e32e46708c930552207446088070cf505fe0058cc7001232840bf869319720024650840d0f7e200c64988d1061a1f6467046938016331c1818ce10cb63cf440788d11006002c6638009194219ee0bf840d8012328410a821f0442009c01c8035006218e466e8c951916338c27b8ecc88173c44402400b999600246508cc104fa1a4c66d800b19720f4466a83550f02201440388d31182210442383eb08160b7417282e3195e3384649866900c63ad41968ae1037222a2205c009194233040058cb907a233543c0880311a2203c66583550d26336c13e840b195e0a641c88ee515bd102e0058cb9081a332c0048ca1198209f41e88cd50f022014469882b0d26336c190812910062344427866905fe3b4c205838b04ca004400c806300d2324c28b812f098a03ac645440d80123284660800b19720f4466a8781100a234c4158ccb0d26336c13e832106aa201c460884707da1df4405889310be210440188d1101e0f6c5cd8ce10dae1a7c66f863d0d6a1adc268897f0fee0abc6458cdd006204bc21f863b089a324c240836d195e198c152868b07161d3c1e2436d8722196c52142a58cc62c32005cccb19821a4c66d8009194209f410a82d700160db466a87811006201446888d31032213c33d882b054a32bc19080a9015e19a40948c930616018c75a811d071607bc206436d8d26336c66082d700123284665827d042a2e6c1e987bd06da200c40288d111a620644158f170642322c094897f059e03ba3deccc100123284665827d042a2e6c19f835b06ba325467187c90f7a088c40188d110323c5c1538c8b0d2a25fc16787970c8a1af23dec00919422e6c77c400b8d26336c66082d700123284665821519c21a5c153881d1182201c36b86db19be339431e878119aa0db419f835d0016338c19c8f1886db1e0466a8ccb00123284660827d06da3bda3c0cccb00123284660827d06aa1ef2349cccb00123284660827d042a0f541e583d7197233541aa87bd1006234440c869319c20b6c34b82a68d27332c0048ca11982))) (q (q (ReplayFast.packedGroup 6 0x141285ac20f135142ce7a287a2a1630abc1ee508983ba0cf27f3c1b11fcd3ece08481fa8acb14cc2b247e78fce1d7a7d8c73b1f65233e2d38fb10acd1fce31486b88ebb03dc84481f08b033b9c3ed45698dfe1bf45a544ab82d206da243c5ad0955120e2a8848310f622147628887030223140e184870eb912160258f3a890715442c08569090a070c3f98181110e233c2414485890a123444388c30eb912ae2d385b51451127e255849f0b4142be330865f0b4142b62f08566924b14cc49250ab945616bc5c050a98432088a853c649059a08f2852c7030bd23dc2851c4491f3142863ad909f8f7e17f284ec0af05b2228a84dc2c71e99426615b862ea12f1c0c37f8a2c9e273c4c4155095813606760d58ec8832f067400a8196a127198c13250918b4a3fca847c0bb0049423628b8ed0a11714342a54f438d3e3d0a844d00d0a0d421e05a82bca10b11142ee501f8dfe407a841c64d0e5d120e241875ca103104421b507f889239da12ac255004941f632e863f0c5d2c863d98b209533076c54c507b808a08f283cc6810d0e18ba83bc645130941be3a5906ea0eb0c2c36850739de21132838c6890ef141be20c87a2a0db09fc710506b8f5a2c7a590c7b116412036429880ca0d31b2c363862ea0cf32e464a818d20cb191c232506388fe1682830c5631eae1d5a82fc70502f60fa46b548cd8eae1f9e3f388cca0bb1894398505b87661d6a82cc06d03a1415e2398514a0ab06ac0e850538bea33042bc86fb088e277a828c3051da1413e2ce8ec89e03020c0d48f00a09b1cf437c4b0b8b222c2a825c04708c5412623688d8a08f17842d1853108923fb208ac1070049043e08781150049411633c8f9ea0871cfc3bc5041812a072281fc7b5207b1cfc3d04ea59d4a05cc81dc06d039140e604a81d0a06f0ce437c4f878b1e3e1a81ac6850c5d3a96432886b1d4940ce3278f3aa063167c0e8502f90ee226a816c1a703a140ae29188d8a0530bfc15c8299045e0092813c4730a91409634d86b8a047111c37d8c94a04310bc0fc501f877e1d6a492c4490bd224947cc4f719ee2159a80ec04708c9406e2cf81f8a03317ac0bc87050acd405e03684b6a02b1a243428464a027016404f501188561e8a807c01b0325403643b8800a017166c3bc50098e8e0cbc37c500785720f823e0c551097212d423584470f823b142b15005803e064a46ec6cf0a311f2e3e588dca0071a8428884ce9f3b0ee47ce500188e6145a7ffc46d0a053ff602084629d4b1bf43398ea49ff7164c0ff44c7898e1772448c0b101e106d60da88909ff33b1c2b14ff7813216f43448fc49feb167c3d44ff388923e6426c8ff190de22027ecc5e10e063f627f7c4311ef53fb67cc8ec5112e17f243ec5e9089221f47cc4feb8f9622da7f4c491115213627f3c1ad00493f960ed81f69fc7192c2324fe1898a14527efc46d0a0d1ce636285068e671ce430f87329fbb12fc2814fdb8bc21ebc37e8fd98bfa3f5e76385669fab06b40b84f2b8cd20992785c6a10da13b763d98f0a91171f1c4454ae78c821192125c24b0759277e4ef875694a70134327823c93bf161c24848df8ce61ecc3b048d9897e1402469c5cb0f112346025846489b712f406284da9193131428b48c789ca1772460c689096922d640587df01b122ae4ef8a52914b00f40208578914306d444fc05f0b41117622e8c94912711cc2594891835e00923e4c7110f91223e16b822c91070d94441488d8f6e3caa111c63b0445215610b8ae6864b086c192460584f63b72121c21704850ca610d8328864f086c193432b84360caa123c217048d091610b82448557086415542a784320a9a156c2190559113621f844c889f10fc22745698aa215a2110c2150441089e10a82268a0717fc28145678aa2159a2b1c5510ac517f62fe860483e318040f845078bfe141a280c5ff0a0114162ff8504844b0854112421f842a087a0b3c85502cd1f9e44f87e6801f230400747ed91821fb23e9c8c10fa5216646988588fd7234c3f5480591a62012437c8b510dd2226464888890d72324463486191b221aa41dc8d91075209646f882490a7214c43047e591261f923eac8930fa9210e45588428fdf22ac3f7461991a218623f1c8d10fc5186645086189117229430c45cf9122173a2c5c88d0b152226445858a8fcf223c2c547c19112162a0b3c7e702cd003e3e0800e9fa71954124c21704913bde2fe8ef69e3318fc78c4caf8b6e17d46574fd1834e07e22e1c73b0b8515de2fb85769f9f17047d14451806e1142154c21905513b4e3348ed288c3110423044678882119a0b8c55b02e115fe2aa857e8af315542bc457d8aaa15f2267c445099d118e220846288cb1104232447f888611fa7e6c1ab03a53db62118f6c9e2310647884fcb8e8a1be27e4c1a503953f1e23a85a09f8b11cc2a184b89f8712fc26c4fc182123efe0ed842703f53ef6312868c9f7706841cc45778aaa1c9c2bb48078e92201a7dcc59f03993ede23985a091070d7c1b38dac90ff111c25948718ac230ea3c3c7050f0d21b604b81a71d9115962d285510be611244388565110621fc44f88c911ba21b43c481e909c121c62f981e703ca1e2427088dd113e21c23c3c5510be60fa43c34adb95b62372249c46d1d86124c454c8a910d53ed6321868e90a306ac0e747878f0e) (ReplayFast.packedGroup 6 0x146423d90d6a43f3bdc29c889b11661bb28fac32d045e47d2329c5550ca54876294846d0a01486e2ee9003817a400a02fc05f093a11fa90cc38906fe1bd4397521783b617e42ee52158e7e1682909c157242302642a3520f812a1a3a56dcadb0b8d482604d9208a41b356c6b183431a81482e39d83b32213178c8845119a23236ca904c441088616fc25b5207a1863b22902c20511c50f661ec85dca407155c22189478e96251a696ce231a5a0b6470351ff90de226a8fcc2051211242e8fc862f23ee242c8ff52018b7215e24a3c1ab0b41242e3d887ab111a251c485873f040a337449151ff927647fc2ab873f088617042d081a7237147fe478820f120547f60d983aca3f318bc8fc8938a3f7069c2d051f98c5e47dc40c8942a3ef1ecc3d68939111a25128fac3a504a21f141ef51f38202132c28b51f1a2521e828f7c5a30bf9446e29b86e8995332a488d50358aea119a3c5c4290f451e1633f90348b8f1e142e3878a9fb716b47ed512d81761a8c89651ed840a25b28f5c5b50e7606847ce83b9118620f41cb51e9953a278c1008a58a3cf083c54e51e5841226d28f1c011003203b256ac0470c8e2b528f0c20b12a5477e0088013024d26c60de89b49297252c10889b0929308141048948a13702d484d51dd8df218ba302c2170c09476e126806aa3b3190c0228238a3af198c12f51d58de20caa8e9c28110bd47463218297239f00fc11c51a9852a46a28e6c80b0faa01ca8e5c7d5101547263f180faa38f07ac2b08a56a38b082c53c51b382ba03aa8c0c2b3056246cc8c08262a387198c33d51c180ba46fe3348262a37b12b405051bb837a26e28dcc917040a240a8dbd1b514f208244dc51b58402081450951b38c4e096401251b18cc6098a8d7c05d00b20c4a12ac2b104a946b655f8a37041e271a8d5cabd08922ada154c8031dfe0aa28d4c663234f017413151a5965a2a8e1028aa2a347081453e51a1881e10d28cfc66904bd46762568156a337018c12e519986661be28cbc05d04b946561b983e2a327198c130519186e20f8a8c7c38f148946362688546a3171da439751898902151a8c3c2af05a14616769829ca30709848c0c01d0c5d45fe3ef80cea2fb0814548517b840a2dda8bcc05522b545de1c68326a2eb0e44122517384222afa8b8c055049145be27990b8a2db05542a4516b817645a602c8126a2cf1a5c15651658d2e0a9a8b1c12901d545860318307024d457e02b82f522b50036195800d114d45760e08072a2b7196c12351598d2e3c4a8abc6ab0c5d45564a989730402258a1f6c77d07d9454e0de89b2a2a33bfc84e514f815e453616c8f139e260c828a5caf322932a441028a46a28f19a479b51458062087a8a1c063024d45062e08778a27f0d5c1ad8dbea27b0a041438cbaa27716f42e080a2a2730714255513781760bf415e40d18066113477880d0a26b00ac750513380d2018c28b50758d3619a42869074a26300c4750512f89463c1a789cf1305593d4e7a98013017e030488a85dca25b0c1415e4fb3815a0b541564d559f6635541b08d9e9f670d2c1a48d388837106c7d9450388da14a4281512b8d8a14b42824e438b3e1e843d1866906120e841324d618dea0cf269ecd3d1ac236c41a78e42a1eb00ec0a790f493cf297410789e69ab30d6c1a28d909a7b34f46ac835b1b4934f61a183451a790e7e0b7839f067944a634d86b4a24f054c2a651258b7217dc38e8c94a24712a4320804108cd448631e86450ee1447e2d585290bf944760b580b9004942f62d58f4b8bca17f257cc06321d52b462dd8089031a072a342c6850eed2a363788f4a947b010432084a908c9273634f864905861ae2160c6750ce62be2078c2c1008a03c24e0c9c115a242f454649c1938228f410789cca23744646d98d8104ee328a88cd11904d60a0c6585119999a09b46f051179166226a88ac5f70bf23cea882c4810d1532a6654828104ea0a3464b4ca9a20a0a1c1378ca8a20b441464c4981930203aa843c6a3210d444e01e80a2a223158457d51098b5a14d4884510f84de09d46ca510d84621ca41c0510b803a3d123f4c03f0fd144263d990a0a20f0bfc12f509fa13e1d7a882c27b1aed2706102820913811ede3db843a9ab744146ad8da906be34da6adc35d06b6356a882ce471aaa0d9c6cf5103840a2a7a880c0171e8934562c08ea09a27012c01247519a2a1d4468950ff8bc617f287ec41f1f5d43ee2f185350bf943e608b8111004943de02390f5816203aa879caad0e762a92878c049009a15e2877c6270c561b42876c61d0da124061078900a1d709943a486690f5143a6045829d008a057a2e4c5c90a01439e37a90e58c8a1cc2870cc9521c232e2871ccb9192a05b4870c04b0325437e2ea83e0a1bb11cc28684b8a1b7102c1324ecf9d6e43640ff8ecf0bb611ec28b50d98b3a06c428b90d78996009286ac5db03fd10362db840ca1a716dc25c50d18086011c2bc4fafa17e3eba867c8770b15433631e829c9f5f3ebc25dd0bf03fa07ec0d884baa19703fc0828024a193022c03f8024a14f011485350c7816204827a7c7a31e9e1e92862c1db03f5430e2c9859d096d430623d81070a2d25261058948a17f075c0d681f89fab2034226475b83ae3f521d3c75b074e1e2a85ec201145d42ee0eb85dca17314342a450b7897e)) (q (ReplayFast.packedGroup 6 0x1bf42d3856316c6025c2df92b716a61cec7ac81c90b3e05cc7b0887b1d8a48dc43988c5165a1d5c95d86711f8a2dba95bc6fd0ac62d8c280c1ab1eb10c5e46d92ff08ae14041028a77062e025c29a8fdb02e6072246dc20514e50c5e2f285ad14ee0c5c5384501a36a26e222bd2ff0e9e115c9858a1314f22dac5a285bb07d21bfc3dd924b11aa236c439886b25a62bcc91a8b530766416c3ac8583256e2dbc29284bf2576140459686c1262710a43d25311862a4c3e0318262a617115c3a785ad040a17945398a650dfe1eec29a85fd113221ac82d8f5d14d5115e97f874f0f764c2c8da820500f63da45b5930315e62d4c33a873b08ae230c465883d11663dd459684290f4a1b0436786e7261b14945b74457a61646d40c7820525fe3da4981807b15e62d4c33a85bb0e9e1eec822875916c61bec04b857d1616115c8f8530ba5fe29e44dc8a730b5a179403d8f69261314d45238a6b0bfa3e9e33a873b076e3e9a7bac1a3080e3dd2983c6470c8a3252982c6ff20b54c0e5098b5300f60edc5795301a05629d27f5c52b08da03dc3628feaa5ff08241008a78a5fb16d41dc873b0fcd23262a088c8a5f7490416852f9840a299297bc20514e14bd60d181f08cf30ef433c473988da1ce2979c54508a613ea581c06516054bc638c9008a14714cc8514f938cea3e4a977c05900493e4e2d88f92a08b16c482252ed8056089291fc1dd247d4bae012924101fe055a974c09503a20a8414c81a921254b9e047818b0391412e277904aa5ab10a41fc92d4a5cb18d411352e18b3a07424d9c9b5045226ca210c42125c1133e05b84cea5c7018c08e52e187f242c2452c459114a4344878804ea093148482452df97364b2a33cc6790eb14b7622985b71066020425952db81ca057a96cc5e5214316b48504feb8dd63fac2834b058d9e4b2a3c4c579160a32e226cc5ef0f12172c26c47618ce616c443587610b0e3c3a2b1c5330ac54b5615790dea5a70ef496945638bd211243398562a05310a43d4902907c113860d484e0a5a34b442ee4b51a5aa15a45a84fc78e9a3f1a96bc74b084a1ea22b1c5b10ac548e6239854324714b5619f85690e062e0a394c7290e2e18ba830c5a720c13e3640987da93bf14cc7c645638ac622047628867118a277a969c6750eb14b4692b83e11d871a9426745278a4e3b0a967c6c125954b3633985529067110c4194b3b877e0ee459d50a38bd219cc851887d1d8a161c4628f0ea047184c3e8476190d621943b0902309214b2e3a5842d0f514b263a587a0a58f0264962c63d0d1548661c4864524314b0e3a487a8a5831ca438b8b9aa57f1d2c91b4ebb8a863aea95ec6730a661baa95dc52501ee493a806c52501ee07c4806924ea5731c5475752b78ce219cc5b185430b6e11cc95ac09909714ace43b8880a563057c2868156a0bb186c82e52af9cb60d846db4d559aaa36b471f834f1abd4ab6310862d0e614aae86181caa553102c13152818c364a02953c299054a0a82952c62704c14a8e0af8157021a151a59ec3b716793dc62d38f70a54302c4819c05902392226026903288c7118c2308f070082190415045cf9112173a94fc64708c14a76403867a8c3b1874311868ca537012411d5299895a1a4294bc0b102394a563a687471d5d3e4e2998f92a527097412f80670815138623b865289bb13742e284e0a52308a4168528f85420a643318eb2a51b105421a528ba50e1772573c4a115cd4a260b683dea50f191c34e86b4a50b192411d52838d3e1ad2940c6230d6949fe2c88593075149f693a90e4a4f7016404e5279859a1aea3d3c74b0f4d39be7108e6f0dae39aa92fc6f524bd49de32286470afd49d630f86290d6949ce29190fea4e33b147b0526f816a03b208ac101022949b6129829ea4d7193411d526988e6194a933c2af0621046608c8024a4cb10543d252638b5a178c3818ff89deb164477a43178dfa3fe212ac31704aa0c52813c4b7204e12d2242c6470909498623991f2a0b71cec82d4ff98a6211247fc85fca4bf1934398525d8a321474239854ca4b7191492cd1290f51495e76c83e0a4ab10743db52539d461fce30f87f280d701fc0355251914a072a927c6c5216d4936008801302393e4e7c9875ea4971bfc2e35249a4921bfc37e8b42a4932d243818b74a48f110c2ab85a0a48b178c77b52438aaa17dc05b524181b603840124fc98b76061c7e4406b820a09340ae806b08f6151a91fc33102e148f62c68599039505c60d28170a47716342cc81cc9f7316447dc51db835201aa715c10508ee476a6a9ce231c5615846a95239897212cc3208f3aa46f1eec3c5407b831e410203cc079000201ea3acc7590b0a1d8291ac1ab2071092e216874b0356092a919c915004948c60d48085039548be2138eaca45b10c43d1522b8a864002914c5e9214524962d289249dbb16ac76e50038ba6400a7ecc5ad1fb121f62d2887c91bf16ac46f513d850a44f2546c3471519489e0d681f6a27f09fc89a50ab86be44fa7cec4872155154e2da8f9c82cf154c0b351ef8bc247ba81ac64b206944e632e867aa20f19a48834e4380ce390a810c05b227103c605a80f0a03306cc8104a9988462a62111c5a92031085610a82229db70bfc76d52258dee18a431292238da21ea278dc37d1e3515de2db8576a4430ccc7e550d78a36) (ReplayFast.packedGroup 6 0x13240614b618aae42125afd08306fd2cfe37d90ac96173b9c89849978a7214f44cb48df8ce61b9a46dc4c50a31221e381905a910316fc754487f88be15e208cc4f309d21452089c113023121be262853f20ad1ffe2148f4e8ac7077c2ee44db8e063e147ab875889230ef438191ef0f7e237a0cec673243d01ae0ce806b0d6622aa1cdc52d16bd01ae4378b6b09b601ac437839b168a2dc4381856283e316640d48eb480d721bc5b5886f09b616c42408491033a46dc43f85bb0bee1d3c53c8b5303aa19cc299873b07661d7c3b088c30ffe22c441e81f1165a24e4035888083e31cec2d886730ebe230c41e81a3080e07c41cc82df05ea4af2440cb530d222bcc7318f750a8e22ac59682af08521b3c0868314892321bc2488b6a90cf11e42d0460187fa22aa248c19d0bee46dc0d585bb09b616c4568923510de21fc2aa874b24062bcc2d08673077a11ac299876110ea18045b788ab08f2220446588670922111c95c8c9491032bcc2dd84810cf21bec8328c9490ff3c5c5a2486f91b621fc43784db24c6414a437c8db0b5a178c26d85310bfa21fc4378899040a21ac535873b07663b7243fc39b25f121be8db84db0b7606ac2aa874b0b4211ac33988db0b5a14c42f185fd113221942dd905909291fee857868c8fcf012c25944db8736136c5b58b63168a29e443f8b530e760ecc3f38b710b4e05ec85247e7a36e06742fb9061012e3f242df893924e20742300c525257623649678b2c89b746dc26d809725ed136e46d84db0fce08141cd85350c0241048db47e7a36e0e6c26d87e725ee08148db8fc9033a17dc83085bb0bc616b41cd890314d6299429a873b076617f444a889910e621ac3af86711f8a29d495d8a5f1c56490a3f3d095246a410459f85bb02e62d747ec8b6089b7136c10285e30b5a4c2226dc4db0736081429a91b7039218060b98a771fb2299226dd1b7035616ec3a585550b4211ac97b8fb7040a178c2d68a750a6a17f444a887326024aec52f439b910e16c48db819d1e2e40a45b58b7108923dfc3398533073601b404a849715e6219c4659044873746dc0ce8f1720522dc44438b6b0ac61bec299867314f23dfc0d181d5089217c449c85b109021804579904102e648a443e887b110211ac23687fb107a21bc4598b6f07f6488426d8b2d080e07c407a839b0a3a12f47f9439b8e761b0483492bd221a0b7c191839a89b7043436792a309b61472300c5330ce61cec0d184490aa216c43009045076e230c46590a30fce20f4433817308da3dd424b8b0b16de3e4c59682730d9e4cac1cc4f7f9efe2d4a814c205110e16c48db819d1e2e40a4820923914e614c487f889910d6411452352399efe29aa814c17314e6411c53b4887910e07548db819d1e2e4c2c04b85bf20aa4c641fd820512722dac5a981a3265e2bcc9738f592472167c0d48b6f0f8a40a4596840720194cbe8db80970b7e41545a9873b033a3c5c5b885a712720fec1db8f9f118620f47ba8b2d0852025c2df93191eb207240d4818b200f1f1480380249f3f19d47cf5319834a06140e5530ba632221e8db819d0c024cbc2a885a714e629e453885e90a6a025c2df90ff20aa225444b889914d621cc762886b03461cec443846b266616fc04b85a726154cce0ce91b7012e16fc82a8a6b14e6240c1fd923f1e2e3e7c52392e71eb248e42cf81a914ea1f1495d902914bd4c2e338930b096e410422381731f314cc637d9108a65f3c5c53b532d82ee159a995c4050f5117ae04c85eaa65332e42bf85b71e0d4c9e26290c096bb14e429a8b5ca64b191c79d5301a5961b04367930095cb2b944ea83bd13dd2b961df83c115c94c8e40392c480d702547e485bb0bee4a8c8689243035201aa990d24102ad40d60259034a63f163c28b50318b2240c27d5c6731f554c762bc8fe319714c0e439902aa47f061491f52718352490e2fb85550f8a00942ee9243017a055a715c0971c55468e157830ea0c316fc0c688a48a1f06ac3a584250f5215542fb85bb240616843e2866708fe143c2ee4e2b835238aa7b0d1170dd510861968420919b1c5481b47c184e645e22f5c54525b50c5e07a815c8583219c44d419d833a468c5bc419d8c020c5c16085510dfa169c8db819d20c24c745a981a30e7617ac2a0854516de2d8c2368673119917ae2d386fd0bd61f045b186731ec11f062d386fd0bd6025c2df87c0a0c308140ce4ea582e641023e0c7c10ce21d5c0e488c502e649c243fc501236d067618b91b70582169c2f58a79033a29c429c8ef71fb63a9444c419d8b4e1bf42f586010a8a025c2df819d14d6068c39d87c10ce23d64830859d10fd3d863ab88c51d8a290c7b081e70b8d0b068db82c116e2414e1028a7685830c5c98a90530be64c7498c85b1058208145a28b530dfe0fa497fc3b30e760e9a160c74f0f764bfc03d8691040a4c0c1608e6aa63b1d3c98dc7bb1eb9414e18b93150b7629e42d685e5263622644358865263a29ac39d8a710ce614e476e90530766063c53253158a8a4c5298ec5bb1ed248d45328a470dfe4b4a98dc5fd1dee147c5389315881a063498a5319840a2d8a98bd0c10f894c562dd85f50aaa10342298097030e12cc41980b709924bca95bd2b725a54c2e33a8a46a56f2314521924a88af0ecc1d34317a5fe1d3c22b8317142629e45b58b710be6)))) (q (q (q (ReplayFast.packedGroup 6 0x2c7c8f3c88d115547968f291e6a48f007401181b7248d4f062dc8778a77f37841408dd0a77b16942b3506ba55e32b2407d06b0e7e1eac40788aaa0d71df483553bb903222aa9dccdd31a4a0bac6fc44938892124a9dbc6670a261b429dac309233d479610291e494bb081452e53b384be467c3a487a08feb1fd40e153b19dce0852835cb2120d62c7228cc63d0d6d03e607c87e5102d048e28c8122a75f13bc57353ad8c82407203ac1b900e94eae2dd8c948f9b00dc3e6517182c245c245ccf27117147560b091d4a753010483253a78e7a0cf29d2c3791dc14e8e04a81d2a0871ed482150718b7a1d0c838480d8c76113c4068214a7433f9c2d0539f8e960eb29cecc2f185a0e3c600539b82ee3e621edc3db0bb94cb62f6932ca7331cfc80853978e4a3dfa9cac03b013e006407553938d124e2a293c5f10196149a9c8c5f70bb94e3e3a0873d1d5d023e04781cea71b0f741f081dd1ac11c86388872117354bce2de8778a5bb16f47db416ba71a176c2ea8545081a4bcc98a816b259e037496e8f6ea71b176c2ea854508aa038c27d538b8b7a12e23fdc6430ff545d63269174a4e318cc9384e9583b610ac1f04b7d827a457242acf271dfe2df4307885499cf339c74e848d1d294b0e12f919f25854e262158f7aa70f18f435a538588621ea27b8c7031ee14e0e82985dc9d93026c76442f986361b1417c5381834a061451f537f85a222aa7f9c7b31fe5479e4e191e714654de62a48caf0a952abe9bc8aaea6fb069c0fb537b933e0c745975249a6f22ab2557d249155d4de69bc8ad30e0a2b329bcc6ff0e062b3a778cef101ad4dde099812d1909492637e8aa8899f133c2ee4b73a4922dec5b98705168d4bb631c92eca6eb323409e8ceaa6e71bf437f8aa88d7f13cc35f41f1834a07c256fc42315bd4dc632f90af094a119c2dc86909e0b1a3c34687431e0907660ec81f6a55f0a0c13b8d7c9abf197434d890a9107357c44192aea6df0d8c6cf434d869a36fa71fce3f068e0d746d04e3f9b5a0d4471f536d8b8241c2840c62f0d1a1c4c199904c93371d0c1d4497587e642024b4c3f3234125564cd896912aa3c844ba536b8fb23f3401e819aa6d3186c33190b58e6e1dda3aec46d0eb925a685a8968a67b076c99e536784521e1414d44c7898e18ba99ec4271d794a8e99e92a295af1d0c56b49a980d209824bac975135208144b45365868639729b1c1a9010a3b229b0cf450f411f1e3e3882081cf18f43b940df81be039c012535f88220af293bd2770afe32e427b85b720394d7617e86631e6d4d6e320846690bb15843e6885d0e114716331917381d2098c03385a092e725cc8b991c512c545ce1018205133925ce51b917312e54d6616191d0a6af1bc419453558c720d9c01a8224a39700b48e58076a6a718d41125171871e45c29a1c26b044943de87b90f509652a4e57e8a9313b2083c5254a93a6862a4c7908af4a6a3107c3db50c780b2431a8ecc2c923b135766ae835b069e39226aecd65068635720bec16102f94d3e136827f1bb1409e3b290270a9947864e391e114254d3666c848d1cf10dd61ba8ea28ecb16f42a647318c7e1d943985349863e262a580c01316014d1e0d19346a56f1eb495b52d988224c0248ac7b312292c0605d90a2922b1ec458049138f5e4d223afc9231226245449083b30ebd472e8e58214a13f16b484f50f38f5e1bfc39d92d88ebf16b42f287af0bfa2264435875f0eb21bfc879534b8f5a0fa495b5343a686292a95bc6ff256d4d2637f92d8a68f0754806534587ea4a329a1c20515f94d06150829b00ba099299fc42b03b61e8c3d2859f225a07fa8b8cf270c1a45c43088328a67b4cf40fc47bf8b5a19cc77b87bf0ead4cf60e881cd00b200f488e533b807e4ce6321823aa537156c2aa819aa4a3494471d86d51c6d494636e86d71d2d47d62dd818d24a145d61be929a8c0b18cc302844d10b22042875c42b03b64b4257cd0eb15f206c40ff48a58b6e2292725c40f23e9391e13891749b7f36fc6d48e4b06aa391a6dfd3391b7e0d0c72d533986820d246db45198a2a146423d811ca66f17043ba53358e6e48043985333805e07ac0675131850244c2997c0ab01a54cae02b82df048d4c2e6c98db304ea35ea69ccd3906a636da984c40b20c54c061fa8434a5f335d4738835b1b994b3e0b58192a57b15542ac8736a573069c7f24f758e760edc7ba52ab8e961ea2951c1a703f94a1e5328b45040a2a9a938c48d0899498e1ce84688a7704a44cb853b16c5357e6af8d6306c634e2352c6a505792d7e5af838296631ec4598524f8f622d5a22ec7210b721172918c525249d400e2ed9002a15b168c85650378e8e40da914c4e7250d489e2d29228a1b316fc91841d783ae489a241c5b30905003610d800ca0cf17dc83341ad835a4362249c521092549861b992438dea1cda805c58f2015209e4138800a47319f423a84b0a4071b04886c4290f51429633b921ea1474a1416850858046005c0cc50838cfa1de282cc3cb075934a6322873699e733cc09f8d28a0a7156c2ac833ca0531e1414f42b98572030a7f9c7b116f526be3d889ae873714e41cd4f938a8205627bfc5b919812cfe2d18b3e8d071a0c3bb4f57803a0084221811d0a2d2cee59d89ef076627fa76ec64904521ae275ac54324c13aa62df92aa9c57) (ReplayFast.packedGroup 6 0x3062121cc1f072209ac1218f430489090e79c8c1d183e0e44135861106da3064194800704850db632a8c25183e0db461385970b3208fc1d685590ab60cf41fd83f90a31090e1218f4385ba305a79cc5d907ce0f82791c03b0aae156c05892ee97332f640df8b989e2b2f5c0df8b9697232f440df8b909c7f16342ee4dbf84da00ac1ad81bf239a4d0a6a0c6452579008600e8021023924fe44183cb16c1220e4418d41215634ec1ae8d6a869b0d3471f8dbe869b0d3449f4d41910642ac1aa83591a813b0e34b82ed22f23ae678a82ac9c6700a46fac14100ed21363a3884c9bab10f49bf492b82da0652494ca13133a083453c4911891224f247fc1db07bd23b6834903e91cf24a447389111256081447f48e791ce24ac0c0810b082607f447f81a711d9239e49588e7042223fa302c02d0c092c060588b008f7f1ecc3df493d807224f2406c0391019370e0d5939e9b2f16a49cd4d398bc634e26c0c2c31e8535fe14192ec86a70d4c8ea45198d3614626bbc14f2541338e2d4932c8f9b18dc3e647318de61cc2550c445154133862eb90028d4b0304761460181821a9222ec5f508b90fde1fb8600997748d49744cb18b76419a0cec7b3033932ae2da901e9933077c92b4b1f8f5a492a443c5e92121169e2d3888695433d5c0c048cd8e8e233220bc663052a105c8d449458e82198c8a049418c3618943a0867f27821cda49ec63b1faa0852498c5c10f7524be0238ad509ee434c83249278616451a40dc69705b6206c15347f384e609c43f9492388b211542fd487f8bea21fa137c92304de365c13a8dc284df09bc1348e32924737d46ea82811afd09e613c89231d720a2c1448cb0924709e46558dd1051a378213cc279124609cc13a8ccc924709e465d827b1c3909e6138827904ee330a48fc923123e4c2c13882791b31248e49193bf04fa0a146eb49239af635dc1458d80923f09a41378b1e921b004c01080bb0975241e2df8091039524161348139064220b4773881312033a84303932a91fb079479c48f7890211fa479cac3157a1bf456048efa36e46b2470c61f1f791d7e16d91648907104c08590c488371b3c9c241818302106c241820512711cbe1f9928c8907106c0c08205082a4c04493441b92064d1447e41c380d625ca0c0c41b12721d7c9a8841b120e1cbc47b875f11c223cc2ff894511de25040bb86fd1ebe22140c089390b6a1104221884f19c224bc2c9819f0e760ee47d88483038619c480b893c91df106c49c88e10e5e1d7c3a7891e8e5f1d7c790893908371d7c4868f21083518ae2e58f228837104c470874f19c2164c4828413218a106c42787b70042007409088e1124218b43a786210e5e005c011833d210a4b6411e8b61120223ba20dc41319c6076c20d862b0c4e488a48fcce10b26104c482c9051242110400b802303264ab42be491d87e624662098434921b24343af49058bee2412486c8e10e9e243448bcf1f0b3e1eec808490f8856076c80d9236921b11142ab9217126210ac86288fb11e623842d69273112a21cc29180f5216e1b04471c8e3199523ee3d588eba022238e2cf8f1e8ebf1d7c47588e3123d1d7e48788f3123e14b447091f70ebd23e644d88b30dcd1d7e47c85ad002e008c010801d1eba48cc39d88fb0bce17f444c886b121a1d7a47cc67311f224623afc9230b5a1d3c220875f0eae1bec37e8aa11239243e470874f121a1eec20a9301121d2436446891691f319c433a92091219238647088f9103224e22c2c5230bc616142c385fd205e2362484c097096d23a614582851931238647c88e911c1239639f87b50f15238648488e1240a2392470c9090042007495c88e091d3082c109821111d223ec79089029f2b19dc7ca493b8bea4802484c9091275250e39f878a927720648dc49099f822422490c3f3086923b610788ec92131cfc8778cca91f347e449089091286083c49d8f2111f147e68fc8942a5734ae49e58120a41b43ec81790489ff3068497e4d5b8aae110c2dd89468ebb1b143ae4d398b463fe25b0d20d1ab60d1c1a88d3891c7083c47d48e191c2083c471493f9b7e24fc9b78e3e927f36fc1ac8e3e92673d74808924692371c9455048f391e624ca482c1db16c123ce482893f040a083c48d8f2111e52a862dd8aa0a41b356c9068345069e36da99dc29726753eb62d58faca26f1a7c89b53d58bee325235dc3f707ea1aea976c35d25d949863269260a7a732f49e8c139191d3d9e1bc926a914f063c7b34217842e196c45353cf8c520cf29e2c675278907ee0858cc70bb607ea9e2c52d213d424e14c9093054140262fc8f6a936b1c743cc494d929a080c4da4833897212d422a8832963f09ac70e4a5d8e2e40224f3cb1f14ba279a550c18f0af9266e9b58337133529769e28aa114ba2c7a9cbc18f272d4f360d3809b03a54f2e0d3922e936b081c4da50f1a1e23b824a6c96104022532984cf3526114f261088954a177156c85d53c7895a15326edcde51af60d446ed53c59e4222aa9e1c20313110dd637a83749b6306a40e84417882e05fa689cd131c36377c1348db09a27344c6cb82711afd344e135827d1ba91fce65d8cab04d23272385c70b0fe533761058960901f479c4074b21812e3d649b181c9034a344a407d3c3101e22ac3d58b210e7e297466e8aa0a4e300b493853c3901e)) (q (ReplayFast.packedGroup 6 0x2fa479c8c17184a0a2c1e4837d08c50f2660b8c1b184a0a2c1e483c5843630745d38f39004e2fa42cb858d04520a4414b8c1b184a0f145e781eb0c320dcc61487770eaa296a30ccbff1836165c2cc8c1907560e3c52843c5984a2ffc60d802717d2165c2cc858d06fa0dc4614877718320eac3aa838f1625086e79c802717d216642c6821b045e3ef40e8898484372e9c5c78029182e04fc79c802717d230ac60d82891f7a0df41b88c291832118c60b8289004e2fa411a833f1ebe1d3c1108c27183e2ffc331802717d208846138c1705123d7c3a786f10ab2155c2aa862f0d2a1aac34788890902308421f863704361f3c41f8077078a01441c591b08437086c3068efb0c3201dc3ea882f0d860c827decb8f182e306c1448c1d174e3ce40138be90b3216345e781cf03d606fc4d94c1f982e307c7938224983f015460b8289067e009c5f487cf107e01cc1e281bf071e307c5e74f5f982e44e47af8c2717fe08941708f489f6306ec4d94f5f8cc61a32615cc1710be0a2460d43ff9e72009c5f483ff046622aa1ffc5550ab60ffc0ca83ff183a2e9c5e781eb2376306a1ffcc1d174e3d7c5e781eb182e3ce40138be90aaa16642c68c1b039e22ac53b8229046a291c1458271184a2ffc891866318420ffc2b08c270d1a30a43b486db18553d7e79c802717d23d5e2ec91909e73009c5f485550ab616642c68f571e7215542ad803f03353d5e60e855b0ab217641f1833d07c2103c7ab8ba718362f3c1ab81eb14c93d5e01390a717d13d0e2cc858d03a113be2aa85950b1a12dc25c84ef11113ce6024819983a206626fac4811e05307e1b88c18930b15542ad8194920b195499547ef83ce30723e0c041264918160a38076844b0b843e042218cba0ffa013c027183508762aa8f38807312343024027804e2ffc3f78c1704fa0874331803910122014421882b04420c841698225177e0b9c61383ff8ab2155c31e8984844b198c1528f3707160a541e181c1171d088660b8221177e051c0a18b8f1e462e9a110c129025e04d409d8ba7171e308c01d805d052a46f201ccc1704fa1fbc01c821e843b305c13e87ef184a18d41108805105624145c78039043a3c8c5df813906421b5c37082e3184e0ffc615421d982e09f43f78225183a18d4110880b0fbe08742ab855b174e0b440a181e923a6258406780a9219100e62aa80390062308456a8ba6920b309460b827d044a08742aa806d0542217c6fa8f3905a1205634d86d08d7f07041e144639852165c2c68c250eee1d5454943c9974e2f3c91d81e522a508963f7802717fe305c13e8225174e050c8a2880510560c841e48905184a1b8436b86e31856309c6119075177e0b8c1ffc79d183d0f2660b8ba7028609f43f79145100a20ac19082d310161f543ef8809108600c40138bff171e070440a83c300e6198c1c5805104c9089660b827d08c616642c686bf171e07440e08147044a27541ff885e844b2e3c60b827d043a0a840138bff0cc600ac3f7855515aa18f4610863b044a202440588430faa0f2403c874f22091afe60b827d08c6009c5ff805d1e462efc09c8f43052a309437086e31856308c3c986be9e87155c2ad885f07fe49044be4f39890212342478c212096308a6fac02b0fde09f410f880b0faa009c5ff86d71a82309c4938bbe9a83014c09a8076920b198c5d38555052a448c610863d0d1e1204256893d09aa308a40acc25182e2e9c0188555171e04fc0398079000a120424680d31842134494f4463902a2f3c0de881524761fbc0138bff08c62e3c60b827d13a60a5401a890488c720545e787ef004e2ffc2ac85570aaa16642c6806d050606fc0e789d313ee00d461493550ac2202c61087d5120a198c3208c171a8218bc5d3813f00f2276c24086ab08c535062aa804726b64ebc2408c23029601e2482cc290b2e163461287770eaa27ea40ac555032e16642c6855b033600f40e847ef867e0d541ae8c1d0f2f00d4614436d80864a6a01ac7971a81009e013803506aa0d0c60e83cb183100d61358555006a202c3ea836d0c7618e431a8c211852309456a9123174e2e3c0188055027a01dc0398481037e40d45e7437b89e615321b6c03510161f541b68c2100720dec5d388151e462e3c02a87ef028e305a40ac03506da308401c8bbf182e0b7c48247ef84d645721bdc027006a200c306836d184200e440a88090fde0dec4248f3e9b7f17641f1437b983a36fc61483cb18320dec5e781bd03ca05f21bdc03d06f64a6a6dfcc1d07962a3460c4b7d837a07942b08182902b00d41b68c210072202c3ea826b102a2e3a1b6c80b0faa090c5d3855506da2df45c784a309da3ff25bec03104d6205602a8b7c86db090c5d3803104d6308c1b6804100962e3c5e78055028236fa1b6cc23174e202c3ea836d184a1b8c60b436d8aaa448c9ad8b8f090201546fa42438aaa2b5201ac26b044209ac2aa8034804f09ac11f85550b2e16641d6836d048620444028027006b18ec6108ad5228a2e9a013c243102a210c40888050b2e166411f83ad06da307c1c8826b0aaa156c9a18027006a2f3c1e181b90329090e2cb8599047e0eb41b68c1f072209ac2aa82430c1a200c79c8fd3049230943039343007200ac6109123171d3ce61358555000201549a19353171e18ec612912318410db619f834320a6) (ReplayFast.packedGroup 6 0x2f445c8856103d626f2003c001004e18dc21f80ad0aaa16642c68221000e099c1498229001a00dc0b98561039e06f44f040378526099c00080ad006e0ddc5f08b8b1d862f3201bc29304ce000405680370d2e0664411806f17162e341b882170de22e4a037c0ad027e0922006cb9518b63b0c6024007844200040138637006610fc056833f0c8608642aa855b00de00345ca8bd518b604fc02483710d2e066461f881d0de220d43e98edf06561944003868f090201d40ca400d804e0004110806f043602b40068237027e0b241b8824917c10b260138221000201bc10d8dbe84930b6c8ac42378bb246445c5400d844218dc01980ad067e190c2a7828904e22e1c5cf8b8b171a2e5c34b819906e2198c40e8823103e2e4c34688351dde22ec42486f10d1e1d3c38383eb0656003438484810f061dfc0f181630cb2195c2af844d043b134c2e7421b86ee0b2c5ea8b8b0512217a037c6fb006610fc05685550b3216340b98561039e086c1b582cb13c2217c0de8219172a30fc62d806f02c21f1c0cc421b8b1a16640b981cf015a0cfc2aa8383043607ac4478a49137a08745ca8c5b027e06647849332843b15541448b9904e20ed45c6839d14d9086e2c68599039e15546288b971e2a0a244eb40278c6e0004056833f007e0a5c10d8221004e158410e823709a213541218c6918ca06642569299191620743a7928111761df438642438ac200cc00080ad0aaa07ac12188530f9a120412493330fb61f5c3f68eff03322df462d4249949204a418c80a1235e2982121c0ad0fc223f211bc033015a114442b88531dfe1f840cc80d703d631a210ec5610df600cc61881eb043a3bc4228421d8ce215542cb858d09aa135c61a84ad25322a043ba87ab243e2a1a013c22104360a5c31b843f000202b410c802709a2135410e8c3917a230d434b8371095a30b464586f10ca23cc4155421d852e00040568219043a1a5c0cc881d046e2f5c6328371095a310464586f10ca23b7a11bc001015a066440f8849052e00fc19f823706e22f742568c8b07da4a0211bc001015a03142ec85d70aae156c2cb8599046e198c02e817f235200941d48307018508de0cc881d1026208c34b82db043208dc30886f1187e300c6238271095a3c4c123812900a2028211bcedf042e194460684ad1915087611080378bb246445f0402784420a5c01f86370002009c01b419985b6459a01bc033015a2f845e882db0d2e0ab440e88211dde1f7c22680d3090204a409780a100b22ee2013c21b1ead00060138be90002066401b821b8596474201bc02717d200040cc821d185200dc10d8c21184a305c2aa85970b1a306c3bb828b0eaa090c11b8377179e15844aa8afb012a06f45154243804e19245f44237804e2fa40008199007e3ca210ec5590aaa165c2c6864d06f2087201bc037174e050c60b421d8e6e1cd43c78778806f066460b8f23177e087409c8036843b009c5f48199007e000416493a51852086c6108c250aaa165c2c6836d179e306c3bb856106be1d545a64037804e2fa40cc803f00020b249d28c29184a086c61086330aaa0cfc1bb836b18362f3c60c87550ac200dc378895510ba05542448c22843730940138be9033200fc0008c170aaa165c2cc858d1e06193c2518c23043a0b24791907b04724e945df836b0522026461487770276086a10ec555004e2fa478181990946308c3278c25007e000460b85970b3216345d381450596294c11c93a506d60a4404c8c290eee086e60d8c1907562ffc3aa838f1329066660d821d004e2fa400081990596294a0cccb8f043a086c612802717d200040cc8bcf037e16342cc81cf0b2a308425b848d13e20d7c3cb421d843630945c7802717d200040cc8bcf037e16342cc81cf182e0a242cb837918521ddc3aa89d90452279210dcb8f004e2fa40008199179e06fc2c68599039e305c14485590aae1554321821b174e0874149866313ae18bc11b837918521584610823d91121aac77642378002009c5f482cb046d06662aa855b0b3216340248377033108765ff80550052305c09f8289000206fc03987cf043a08f460c834522e108f62ac855b0b2e166482c833c843b305c1448001004e2fa419f836b22e2306210dc02717d2190c5c780010b2e16642c680450592476411e885b05260dac5e781cf17fe0eac60c8183837e0e3c4ee4001804e2fa479c8f57000105f6268888880032f3c0138be904363ce42aa85990b1a306c00083731852060c0be821d1842158431b82cd1e1a090c0e789e08487099c10d8f39067e305c0138be91e4647441488bbf184a2ffc3aa890511721c3210ec2430435060e6148c1b037a086c0138be90aaa2b5461085610fde00dc3be8f39067e060c3f8885308a2134493c4001979e00040bec1bd183500061e2826706fa2f3c60c816118363ce419f821d17fe0e3c1e1883f10823c9c30687eb065205f43088001049108761e2837d0436009c5f485990b1a0a441498b8f039e13bc612821d13750f160138be91e1a086a1bec7ef179d086e10d83ff182e306c1be83c504e22ffc20b8434878b086c2aa837d224630841e28ba71e7230740138be90bb20f245e781eb149215848ca8c288793009c5f48c1d174e086c1e28c1b06fa0ffc79c85970b320dc460c843503d2105c5ff83ab231d0df660d83c5004e))) (q (q (ReplayFast.packedGroup 6 0x15542ca858d028a1b8c5fb8c59004e202c3ef80d309a213540be8c72845b0a2c5f642278c6a18c45fd41bf837e2f72037c00700de2f7411081bf8dc62f7a0bed325253e010425c406f801e001c056833f0b2e1634110806f18ca31dc0f5817d06e6315c3bb8c7905161d5452d8229149505f6017816397ea01d603a92e480df001c110806f03d6058a037c22100de058e3718c6680df02b40178145019e1f7c41787dd10921f6c77380c5067e223c03786e304421a6c19f8c7102c62fdc013821f04d20b246074163867e192435b877d07e101be110869b054615642ab82d1046a18bc33486e318b2303c13882d50641003e003800f00de311c11086e3189101be007833f17a6001c0378c41111e310c0f5802f015a03140a193330fb61f7c4178eef0546058c0be84d109da31141108c4924e22e4c0a98bc105b230fc145832082fb05f41108c4882fb204c773833f02fa4b945f5417d8d3615642ab86491dba18bc3348c0305aa09d44828a41061a2f020b1c69b0ab2155c4b082d1045208d4110862f12be31243348275180501be01780ad054601bc5f58075067e009c61f406f8aaa165c2c68379187e31340378c45001a15843bb8c4905161d5457d8229163501be017855511123c0c268848100de034c3ed87d302c62e4c14481bf00f1058e2aa9123094631243718c4680df051409f8c4709462e4a003c00f015a089c003836b00dd001e00780ad000e01be625816317a5001e113806f015a0a8c19f855506e608f411482330632001c5ea8c5b180a317401781eb0332207441088130fbe089406b8b9509a2090c4448c54800f01bc1138319067e001c1558be0800f01bc113831906e602b41518555033220843ef86d7045a2f346098c0f005e07ac003817d01ad08b6037822706320b6c05681990dae2074409823d046608a4151833f04e20894124915b02520514028822d17be08dc8de8bdc86330dcc05682a30aaa301c6348c6b18a209c41928ec318ce2e5c003912318c508f6113806f015a08f46038c6918a209c4192885f1d86319c14b8b96847b01bc056833f047a2f845ea8bcd05b61a5c13881431e2508f611e82ab98220b54116423d85b608b2117cc5d0ac23152113c0ad044e2f2c5fc8163805e058a113c06f067e00c41138803004e0c6410f4227815a3bfc0cc8c1105aa228a037c00f015a0cfc037822717ae2f4c5f08bd506d606641558bca844f003c0378227015a0cfc117823d06520dbc63f8c5d064e2fea194c0ad18d231445f7832783320aae4c18026847b0dcc1b58c6a845f003c0378227054615642ab8555045e0aac1b58c670cc60a4c32180070c5e08f463142ab801e01bc117802f015a0cfc0b180ad0ab2155c62d8bf918f6009c33188031dfe0aac34a8f8a845f00bc11380ad067e0c941b586d718b608bc5fc43258dae31a2113c0ad05460cfc6258c41033220747738c3f004e2fac11386d71891089e1bc8c4d0526001c62282cb1dd901be1928663044e01bc5f0422783d600bc1f380ad05460cfc2ec83eb045a211c422884b07c60cb416982db05b23b9c77f87df17920aac999919b0c1204fc1138b9f05222fe2192c5d907ce0a8c19f832507c60cb411682d305b60b64132806317910c961f380ad17c20b6c0cc8eff1052003c5e982a30bb20f8419683250822099412f806304ce3d445dc4325801e2f4c19682a30bb20f8406288ab26fe08a412f826317aa0c1c02e8bb917160a247a8400f85461764191800f07ce0f8a18cc26918090b26184866904ce09fc0bf8b94848b02b419f822f804e01d603a880a843b19a41848264843715642ab907682fb05f4605419584e20e3c32d824482cb09d45fb416382ca0662007c00f17aa02b4017816302c200bc056833f06561854155816580ea2082007c0ad067e003c0b287d7032a00bc47e4195867e02b400781651006009c2ac855717ae2f2c1bc8195106e207c15588a30d2a0b543248bcd043319a4317419597c61bc419f80ad02ca20a4546832722ee2f341c58bd908d24ed45dc826705b23d420b2ceff0c1a0aac451909d0c2a0b54193832b071605845dc84691799003e00780ad067e2f84634816102ca2fe401388031dfe183415586150655059601780ad06f231fc1a98163907201d63ef88fc801f02b4151833f0aaa0b6c0cc881d1dfe3b9c41a882900ea003c5eb802717960de45f18007151a2f6c5e691230526086a013c03104fa087a007c8351dce02b410c833f005e05841a9832506560e2c1c7838d0c16185c113800f00a2009c13391b1180e304c1bc8be6804f3d440138bbb17ce2fc418382a480eb02b40cc86d7103a20d4773833f00ea2f7c6338c7d005e05841bc832b17ee182c13e8ea080eb0d4c037c6d717bd00de2ac85550c7e1e3c8c54027804e0a4c114822f180e4e94609402790be46c41198c071ece304a006c6430bb2009c0038037052608a4006885b2321003661785550b2e16642c681cf001a2f445c8836b0ac24e741d58a04806f001c01380010c8600dc11c80490b1a16640e78555185e2f445c88eea806f088431b8033087e02b419f86430432153c1658c31171230e434b800d06e230b437882ab103a20d477788bb1dbe0cac32886590cae058c0b2868d0d1e1d3c24087070e1211343c1877f0abe0872006cc2f186215542cc858d039e) (ReplayFast.packedGroup 6 0xcfc037816102c6065410f88091092009c79f8c60804f0cfc037816102c6065410f88091092009c0de82e517c23ba463441bd867e01bc0b08163032a087c402882b1ad106560b0802717f2065436b8bf6832b05840138bf9179601bc00380010d3e00dc3318be705c206545f781eb037a08641578a4084332f2c5fc869f006e06f40ca86630ab2155c9b382190db62ff210cc55524321e341c441bd8c7a1554407843314ae2ff435b878d0dba2fec5fa856109da2fca0cac63d0d3e0b144078bfd0f261ada0b0c1bd045217640628161004e001c00085950b2e16640b2866f226e0a4491e81f70286055c0ca896c837b01bc00380010586217a0cac1571299060e170819482c3001c00081650cc64d6416185970b32058410c83e7037a203c1b9923d182a2e8462f8be5189e0eac0c1421982c2001c0008d81004e0fec63686db18d105860038001139a13446c081650cc64d6403780270aaa1e4c3c681bd180e2e5c5eb8c6918d604fc014822500aa204440b88590faa11440b041bd800e00040b286630ca24d64161869f00de15642ab855510be41e491e8f03037a2f3411e80bb11564d7c21a41bd8aaa07ac52b89b3037a08ba037c0070002099c037827104e6089c1618218844f01bc134827117d908663f48b94837f050c06c406f837e01bc5e68267000e00042aa82c31dda203c6058c151b020fec3c68c07238e304a0dfc06f17ce09f4602406f800e00040378663006f15642ab803680df01bc0df822d17ed06fe13e828118b101be003800100de05962ac85570d3e1924317406f8cc601bc144828d18b101be331806f173a0a2c5ca406f84ce001c000861b007e08e42ab855b00ba0ad401240378d3e3e2a017c2ff02fd009e017802717a900be0138007000200dc89683f918a200dc0f5802f000e000489683f90442009c0b1821900de059419f83eb037e211a0b2c26902c901be19f806f17ce2c1c10f42198cd2086c1c4406f84ce249c1134037806e0f9c0f5806f043200bc1108389043619a4113cbe70502303a10cc02f02c6009c19f8bc30ef61f6c0dfcee7228a2fb2037c027005e058c0df8269067e087c402882b00de2f0a0dfcbbb0ef61f6c409822117ee05f613a890480df0b7c7a84037806e009c1fc8c50806f009c0038001006e314460283d100dd00de0178027000e000411f8c5107a2203c0078385006e317a0b0c0771bea318a03ac2751f1a2412017c00700021a8c0178027067e2f5462c807518a605f462882bf07a20de4896806f187e31745e18c0502c20e4c13a89051dfa4d5a0bec075000e00041f382c3037d01d600380010d4600bc0138c5917aa15642ab855b0b32163418183cd18a207ac03a8229046a08cc3178669180a09d452082df178602ec0128059172a073c7d84075879a0c0c35185590aae44b45268bc307aa0b7c1c18c050c9a0862017c5590aae1974321862e804f009c0038001005e0afc006406f8b2e1664113402f804e001c00086a30ab2155c01786690c5e08c43268ef9220d00be013800700021a8c2ac8557005e18bc11882350c8601bc42f402f804e001c000833f00ea301c5e6817d03d600bc42587df0ef62ef4161912c80eb19740378651004e001c00086a3067e155c03a912d10be08f4017824303d60fac45588471c96204c528823726560e3c5e383d51781090e5e280ab025e4cac4088edd0c26268a11ecbb9025e4cac16f8f4880eb001c161800080df09c41458c0e804f001c00086a300ea0e24037821b0ca219a414d891f06fe001c000833f065a0f5411e802717de2f2c5f38bf103d60e44522423d90062024793884902fa08dc6308ee917b108de16e8e4682fb301c7748bcc80eb0fe400380010d46165c2cc817d07a20e1403a82279db60f341d4417d800e0004351837f07120cb476d8075801e01be2ac855720f9003e14d891f10bd00361f988aa800f01d4037800f000e0cfc006836b02c605f4110822705aa0b6416b8237181e3024370879d182908de83a83cb178d089e2c6836f0b2e08843bb869b06d602b419f85590aae09145fd8bf7044e1b84145875517fa1e7411b866920ea18bc5dd8647025e45347a88bf30c2a20b42b088bb0e1108de5f885970b320eb414d8be707222bb20bec0ad1796009c4018eff04422f7c3708be50f3a2f6416b88a2801b01d400780070b2e16340068bd702fa0dcc5f182210eee2f7c1458755046e08a4549423783d2296a0bec007054603141c482d1101e08dc5f2400d818a01d400382a3067e00341c482d102fa203c013880910923ba463682378d3619143c686b6801b01d4037800f000e15642ab855506e6003411482350d3608843178669046e07ac1218c7d181e09c45248561047a31ca121c28b2476454a11bc58d0b2e1ddc2aa8c6b0486319c631875505164442006c00f06e601d40378007054615542cb858d046e31ac1218c630ac200343bb8c670eaa2c6a121c555047b13b44444237901e17442aa85970b1a07ac52b81bf0f3a1e64640877513ce1bf452d41bf886a22aa0bec0c505462fbc16881eb247626c203ac00f00ea05f45ea8007067e08846288c59111e1b84629879d18bd05f61b58bec80eb00c400380ad067e08845ea807518b1058e018802f179501be007806f06d6001c056833f044206fc017817d02c631da0bec221015a)) (q (ReplayFast.packedGroup 6 0x14d437443fd8d9e44320eec3fd08523af40ee900690971aec071884b16e1216e21590c48fc3038c42e477f8dd222b445788731486234c28245c98bfe1cec1dc86730a563c3c23688c31ff221cc2e446bb81c61dfc2b4c0e316e10bae1348dba81c74a34071885a83f31d1c1d440e3911a15a49e485690fc207e479080e305d617c439788a30d762b3c5548ab307d220645548acf159a2abc2d692fe9147038c17581f90ad21cbc3f08f210be2103c28088b925561aec3608ac5159a14d477b911711bd1aee1028569911a206447a80e30e5e1ccc5c18b8116b22d2c2b483e907661aec72d4847845232ea41bc67510211e5e89091f083f322340fc8a8715161e5c3d788468f2f07e454589bd150e1e5c41b884714da104c07182eb0b5e228c87d4837909e1e5e0fc87968fc31f8440c88368f1f49742a441f9911a038c2fd878f0826076c86281f90b32486c47148fd8bb60f7a45dc5d30f31223e359880e8fc3223c3d6888d1705038e26880e30fc21acc58c47e189a2038c44784d101c622ec59987e10e5e2d2c7908acb0e9e2d4439988f516b2101c1d984151cbd23d62079301163122ee26880e325b22c62447c81917011f8626880e30fc222ec47a881909a2038c9a8888e91eb0fd458c48bb923a1f8626880e30fc1223e5c18a8716960fa45c08a871452065c3998b51169605d46b547e194521f84543485d840a2af20f2c097241d038e0f28a7701c60794447885c917306ac4cd48a3913221ac982892114cd223e96c8a5690bb29dc42e840f2602295a42eca7714da20645308f211472101c446841512422a2c5448a670e660ecc37f8e5e90b70fd452b485381ee1ce215cc0dd0992077c07f82b883cb038c0f2884b840a3ddc55e464d8c8619343bb483f80ca049a28ec51d0301079617580e303ca0814790840f26022a6a3dfc1ab15ae266a0f2c819040a10544908f21111a2b3c5598acd0e76179c9b987bf03c91e0e33b8fac83cb2b1454d821112aa151404b92da81c7038c0f2884f0f2d0bde3d58f5c847b0c7417b41e581c6213c3c140e381c6079411e883e90931cfc3d4483581ba3e6a11ec23d03c90fce2ce81fc847b0fcc104820f123228e20f2ca1107e626f448c878281c708f441a80e303ca299c5458a770bca29b42d78797042625542418a850a5a17f444c886b260a211e40c8a8883cb083c071c197047a0bac4de8a1113ee23d45168a0510321ccc51586ff0766358c3c1821103ca255468780e321f921162cc81fc847b08f453b823d0eff083c508423da6a21dfc3c1823c8eff1dfc4de4841a67e3a5241ac7ab11d620d241fc20f14ed20e63d88b74906f1ec43d98b84906b23bc40c87b313810bae5418b6916fe08145648f2105d5157e04b855e8b67025481642eb841e2882038c5b300e23e520bcc2eb02f226e2410c15d0076056a40fccd104f6379240bcae5168d204639d909e89df13bc7248dab06ba395a277c4ef1b720d4473847f19a3a365416c8d8c8fdf382c1738d208fdb174c2ea80c28fd71fac6dc8d9d0512329a3f5c7eb19a609f466247eb850641b23f2c0fb0fca20ba3f4c443088a14540c047e184022b2a3eec5f70e2a1e62386d0a70e1a3b8a3e3c2df1b9d1ee62aa93908f2f26f451c8209150d1e3e3c18acb040228a23c1c20f0eff08144e44755a3ca47a2386c03f02ad1c2600d801103351c1e08784ba8caf16ec32b44dd8a66112426e46c38b5a17f232cc03f23a23b843b946578bee294c87893d48ca314341c243259aba0c946a1463f8c7e19446a8834f1c2919461ad83431a9d18fe6c98d591a6918c61a38bea86cf4b3c2ee435fa5f20d9c1ae835f1a850d9e6b283671b7118660a5813519e5185e39d87be8c2b1b343a4910c8c2310646e1460d8e7e4bca305c60b15fa1edc48a460b8f6e24543d68afe8c0317d42dc8c948b9f173c14182891b31173e70e827f1b65158e0bd85668abf16fc7e245578a861b422a7c5350dcd13be1a183471b99081e8f091550426081c55f44d792e623bc2cd85911211134e15e86010ac5121e24384d31c2e0d0c6cd44d386ba0d1c6c844879c3e364c1a88e1488c710ac47f4451860a01642868153024302ec090443b93aa2bac1dc8af4886718d41438ea0882f034c8118e32882302b41368ec287ff4bdc55b43fb8e1e1be21c9c39316590fc632084a50b421a2c1f6c5b908cd0cd619a86f887d72cc459643d187aa47721e6c5f51ed50f262dc85a0878b19743cf8641078a07d41e1924d017217743fb911522510f1632084a50b421a2c2dc8467253e49340f987f6878701847a043938f662cba1c7c5f909f50e362de84b2870b06047a786d086fb0a4c4934379a1ea33621bbc72d19710dbe7ce84870b4616a4517436985fa055a1a9c6ff077e0da2195c35313950ca6195832886db0044807436b84020d4e102820312ad0cae100820513f10ca64e2820f15550c9e1068976864b36e41a28daa863306340e442eb82f605d450842c980264012155c205158109163d88a7884871ee421d423d841228e211bc20712d505e60bc8a76846308145bc422f85a2203a116c5bb0f11089e7998c94843311a46f941bd80924ce20cac2eb05e237ba0b1c6492199058665e827b1c4d01be98483ac800f001c006c3f90019009e2cb85990751001e0b080070002009c1ea837e804f) (ReplayFast.packedGroup 6 0x6ec32388d11ad9123e1bc82a91a2e33647168dc104fe00ac31e848f042a087c73c88d1098735b41ad8e5c891f04a440587df0faa033c0028698855304a466c8b8902a234cc154863b1d090aa60298b891cf238b46e0827f0552151c16384fd042a383c40180af05b247221bcccd91c5a37045a683791a2e04fc4b3848f09022e4c73c84c30a6a39fa261c48109422f0a247cb4d12ce2594298854d1cfd0de67168cd9169a123c24084c31cfe0de429a89668987370471684c317873a145e18432891f38b466c854d1cfe0de42478964901b12847834699838201ca2f0c535127902a66e08e2d0076031428f8155278e3a14140869924de03b470780a901622f246998e8705b240942a686470902178234cc155278e3a14140851f018a0b1c7078bc91d0e42e42a68d330902128c16c80af0bc339e4854880d127a200c2f091ef1dfe225c15688610d32137a5e4d3c7178f1b5c7424bc5a22e43ea31dcdc119b2014c716827f1cf24d348e542a99b8238b431e8a8b0d72409473c869f1d0e18ec70782a9227d2f0e13f802b10161f546a086d71a6642e474344c39b8238b45458e790c761534240851f04fe00ac0629135101a24f4401880b0bc247bc7938eff0faa225c6a088611a66137c85c84c31d0e06641128e0f1be60bf484d4bc1807605548de4b8180522e048118d40977b1f54067800500ed2e9e7078bbd174d2efe36b8e86977b00cc3bd91510fad2eee7168d171cfe2e8626a814500662e8406c86090c661f5c7428eff26b22e5c7074bb98c6a202c3ef877b174f1b5c6998e8702a642e25d0c033028a135483980d8973f21544018214973b00cc778844c97370a343e986d700ee350474380551a6641d46f94b998902336409f8033088e39fc25a84d501b21f6c3eb8eef1dfe11343048b97139a383a5cbc0ad1f660ab46f982d305b2198c1498f371a652e4e68b8e2d027e00cc6e0827f042a472c405800522fd2e4670780ad03312e1e6e0821504fa3972068c0ad006605145c380d10fae3a1477f8b8d03323a1a5c7cd17006638b46e08b8f10161f7c3bd8d33170e449c73f4b87828a2e1c06c4b8f842a18d413382691d0a37cc31e8ecc971b197414b8fb49717345c0148e2d027e370413f863b1a2a0362068c48909aa18cc0684b898c8e4072247c48f09163a149d68e78970f13549d48e78970b10f45394b83851239725c0c0ab0256033a5bfcd3310aa37ca5becb53165a09045794b758a1a41425b4caf306362cb25accb6b16e211245b1431f933a0c7c57941c1838239725a8ca5f063a258a1bcc1450276052c1bc421985aa0b6416d8218969b10f453c47978e7e1d943cb43799a660de468b432b9e120662193c32706552d2e30f86290d6d2d1e2958ffe966746ac55c4b2f95220edc5584b21a6ca393258dc193259e4a2258cc57307dd0c9e1008326962709cc6c34b078bf22bea57fc14f05312bf62dd8a5321e24eaa57dc541098a4c5c7b54aed8e0a425c5184aeb85620c548df830e817b02f43dc422d8b7608b465c41c383de070a3b0c3b30ec12a0e54184b295bb05a48704ad787ea46824c9c0cb13252abe1d98aae959f08a414e42199d0e08646994a4d898a15048608a4c959b439c1924acb997a38942458e2295934ecc6ec4ac5893e1a2a559c8eb11dd260e4c182ac955f17b40bd8f70955742641f04aa990ee2362533ca6724912a6e3f490d680cb0c140324433805610ca1fdc73d07f52a4e1b9925e951b17b46cb46358c6a44c253bc0e314ed21462dd88509517011c9d74a898c4a4da2543c61b26e12a1638e8f2e950711045904a818c7a357a536c5ab2419299e3a78aae845b1bd41164a618352168252bc4311e9d21fe0c8887e949b20d40ac48678e9a219a290c4bf0a41147622184450a39143e23d850e9497042c75d49cb8f8a1172090c5c10e4a063c9cb891b03923ee409048d3855e272a290c5211ffd21460c6887e8f931f1401282b507c91a0e1ee908907c101be2dc8555128e06ac39f842525ae0ea41d688d3067201a434189a9012a21440c687c500de15cc3e4406f8b721cfc1d685550d0626a4342906900dd1a0e39f85b90aaa1b3c390894d0d064c22524d221148b253488644c788e60e32090ca3d0eed01960328513024111762aa845d0bea131a520c4590af901be3a185b90aaa2b74037444b8aaa4c1c2254a398a2e0602517c5b90e3a3e42516c545247128ae0c090ca804f0cb457083a524fe009c15b840b230528a633b8e3a944326a41d64a058c924d0215cc2b9004927de0d4807d03a127962fc8ca09353168420589a893c3046c46d49dd88da14844398fdc93b31ac48ab49d78bf21ab43cc86a725824d824e5d31124cd023e0c5808e90a714ac42949c9a02226543a48ed093833adc19e49bda1920a624ddc10b21aa331a4d9c74b085e47f24b0c4310e0f106c85f81810e0d106e218841b023625823c9c7930f7526c63a5842f0f5125ae4b58cca93471e843548f449337349466d8df8932b10ac3d2498588620c524bbd01112d710ac4b0c59f03f9257e21581db07c9255e00d81a520c524163128904929b1b3c0c08b9a92331cfc3d59010922b16f43b849098b1e3e42482c6290da123fe008822b0116424a464c10b119123d633b86ea80e314ac03848d38cd20eb245cc5fb2435228e362921c90bb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x424c7218f348c671eb45bc45e192821dca0ffcfe703fd14fe05d81f5024d13fe7ae8eda8987130c69082d51a3d130e16c87c6891f323c16c8cb68917052c09f8d1080e701cc66a813b191d036614d8669268103560da83aa8007035400180d888cb165c3d04451931e26443d7898c889b10b43d34075817601d2219c00717590df605d830107850cae6f88de90ac2351a156cc87028a0022140c21314f1070628583d8837f0a341398dec837731ac631856117ad04760a393d081e31fbc16d82d91a6103463d080a98cd6099203bc48108c901d617e92e280e7052c09a8d2e808b04a408e402f9c5a01d473f81bb005e01cc03a8e7f00ee38b48e88297059a324c68b848109522e8473c402f9b8238b40178e85050201d473f804509a202a2017cdc11c5a011403b807301a237cc13480751cfe13440178e0f01e2345c018814501b21f6c3eb8ee71dfe3a843048fb281e338b40688df305aa09a432e8e7f09a231b427b803b1cf2085449e8803100a120442a882b258a34cc0a789a52026035c18684370a760c8206bc5c11aee1cfc8fd40d18cba18f434d8295192605fc4938ebf044900be03980751cfe01dc716804509a2034468b8031028a03643ed8ee71026035c699802f1be609a4480402f8cba0a5401740d798da01640788df304d2085473c844100821f143fb40d198da13a427c82c701a101ce03a8e7f00e638b2054c0a91a2e13dc4888e7880eb06fc3248077008a13cc68b84ed1cf200cc71684d103823a1c34d80cf1d0a18cc03a8e0f015a035c5ce87db0902204c1568df302fa34cc0a9908a855b00fc02e82910cd205fc05083090a820e1203ac077037e070474380cf1d0a192401f804509e6345c2768e79006638b41618451047234cc148877b00ea37ca0e0c1bf008a13cc68b84ed1cf200cc27884e51c5a134463681c11c1e0b0c068c3d901a10706056832b01ad06fe02284f31a2e13b473c80331c5a13445c3880b0fbe06fa078c29526b9033e2568b8c8153051401888b50c6901de0548cd91c5a070473f81bb008a02a47168cd9038201dc68b802909a239fc0a580d90fb6204c3eb8eff019e03c47078b970c1e0ab46f9805504e60b5412342ad8cba1a6c324837d0526324c75f827f8da20896184838481e301140548e2d19b2070403b8d170052134473f814b01b21f6c40987d71dfe033c3f182c3225a34cc0ac80f100a602ac6f9827305be26245c0852901f5033e68b8cd91c5a3a1c1128df317223a1c7168cd91cfe052c16191371a66056446d84ff130d01de66c81c11cfe052c02284d109ee0b348538f0d1cf2122c03b84b514a901de0168267052637cc02a80770f9e1f447938859044a11347438607019e091c16a8e0e8383011426884ed09e639e468b802d027e03643ed87d70fbe204c7778eff105e49c4742827f1be6015413982251d0e07047078b9705aa183c123427f89e6345c2768e7909a2198c1498c8b0cf6120429f844d0302182431b8b971d12383c34f8b0d1e39070609f865d16ea34cc0788df304e60b7c19040f18cba190c76982931d7e1a3a068c4371155033e8438975115502a666c8e2d008a13446368dc1005609fc0548d17171604fc73c80d9088213b432387db0fae39fc77388131dfe18d489a91451d0a181c30486391d12033c36e8e870d36146432e80d11c1e02b47d982ad1be60864426871b1c86129496240d198da44b47a98d33265637ca067c4ed1cfe11047168dc10dba3a1c32e89d90dea2c82054ce2d1b8209fc26884f309ee39fc73c848b1279011606780d11d0a02a43248e2d03820114054912f1cf203c468b80d11d0a38b41618ba681e30b340aa80ee81a302a4716804526b2474451e8e0f059a39e468b80f11cfe2eec24080d081e302a402291d1059a345c51e8e7900664f1c256812901e10aa671681bb1cfd02a605480cf9cfe2d3429a8b84815337047168045169a02a468b8031019e12b45dc8e84819f2d3402280a927522e3c73c40459c5a033c73f804503771b8c7424045819e39fc7168045014e01ce36e8e86808b336403980451a2e033c73f82a91c5a04fc0148649058606ec5cc8e0f0fae39e40568eff088222240cc8e870cba44a41bcc7dd1d5d0aa67838e7909aa122c53f40cf99b238b40228d17027e00a403982a909020de474289cd1c1e02b40678b9b0fb510060648d6c86f3120428f8d171c5a2d3433884a1139a39e470780ad019e1f6c3eb8eef1dfe2e5c0cc8609089e23e48f742a999b238b40228d17027e00a403986491e0e03c4742934d17361f6c0dd81c1a04a2efa0ddc2c3019e02b470740f19a2e38b44e685471c1e02b406787d71dfe06647438c930a1a099c1498b7e808b38b403980f11c1e0b3402288911a660b6478690a70c92409493c8e870dae3a1414984010626297a039ccd906f201cc0dd8e2d169a39fc2408dc104fe00ac1548e79038244d410f86391d12032426141c18252202c3ea81c100f10aa613f85e0837712040948e2d1b8209fc01581bb1a2e2e4c73c84a11d0a18d45cd880b0fb62ef20ddce2d1b8209fc01581511a6635043e88805037610cc74241bb9c5a370413f8a8b042a39e2039c0731cfe2d340dd8539169906ee29a8a7e80e70de40948cd91c5a370413f802b0552345c2478e850c6a202c3ef87d5019e00140398077269a) (ReplayFast.packedGroup 6 0x486c76b81f3024d1c3632c80210d361b2c38689810bf227942208b3893031b2c324873f0d36409411584330e3623b436c833b02291c3620e81590e360a5c3b946598d5a008434d86590e1a1b4432e8841853a026444785468e1b196421e80210d961424286870d02ad1f0e42088ee8e1b0254117870d05351e3e21588ee8e1b3dec01b83d90baa1e547c189748cb31ab4010869b0e1a060436886250cba18342fc86b30f321c7c32c470d8c921cfc21e80210d361b2c2a08ff70a1a3b744e690251e0e130c115912511ce1c6c36c8b2716462ca45958a5f089205ec3e18d668d5b10f401086cf0d9a250c386897f0d5a15243c78119061a1dc2356c6cd0d9e1a6c35683850d661b3c0c0830d060604b4117803f13ae3b8a4bfc99d0f66267a386c0210d9e0604366870d12fe1e8c3a28eaf101d25fe186815a8e1b008436686cf0d361c341178303070a1ab490881628e1b008436781810d9a19243b8830d12fe40944eb870c92ff1acc90949158d36197464986d10a260e32372c29b0532197496340318062340220bc6e5135a37aa014c73f00422a0448a87a71ba637e465e8d011c4a3c0c056802900aa2b2c20b46598cb240a248ac6e50c710cae6a9832b05aa381c6a685611c1918363068546913f039c35a47d78e7e24523c7c22f060a04623b8c69b0c920e1236fc1bf053505860b0889e8db7294c1c790248917122c37286df1c4d1b6637c8eae8b0306042a38cdf1229122e71286e11cf511162e98b3885d70bac3b8870f1215046608c848b0b01110e166829a84770bc4077803f0475107622184451471046620e8cee804310f4010869f0f4a046405d83011e9a1e8481e87450e9218cc369c6af12150466353851d02311a9e81e86328d3b4a74178893c8d2f1a7c9b045819a4a04c4712450b812a23ba274c69f09a51076680813b1a2104f607386b681d704f420e80ea89ab050c3eb42ad8a161a92018cd95055a34947118031042a1604997448b828a04bc69740b5816a3d52219c62d121505360a684331c4a122c66a44338282051465e441d828604f20a6cd010916321a08fc11f02990bae39e890a85d300fc5904161842624a2010d03d004103be0b080ef1ba50ab671184d51c4906fe7d090a6804310f4010880f032b18cc3d087490e8a1924354890a829b38a43698e26824710cc618411f8db61b8474040ef82c203ba08cc9a3101d03be0df8cac81db0ab465e8d0102823892075c147190d008621e8021045e0bac57f8b36804340f411780eb029a008427484f301da130c17480b1083e048a076c88f11210086075814d045e008444884c305d202c420f8980804303ac0a6822f26a203bc058924d0042268c07640ef81d6053417584c310b2047414d8267032903ae232822f166e18cc05887a50f42166c07586a70d5a25fc08c910b03e6047a075c22f166e0bac07590f5053903ae31e86330f4208bc59b80b101de1aa488080ea86234b142cd859121ed053620e8310829305340a44195a78e065436c86e51c5106560ca8deb1c1239f4697869722be02bc75c40f38f1e1a742e980f28e171c3c385469d8d721a743c74b6d9d6203ba5a6c4f30f2d0bae21e82ea81cf191407342eb85d623e481f893c85d708bc4268b4d05d52cde2618313166d2d3602c91af09862cda175c2f1109a2f0417586e5131b26346e942eb9c4a0bac6f549a38d5e268a59cc71b0f312cde1c9903f07d526863d889a0933720b4773913e922324448eb47db91a24992078c0f11335123e2478cbc80e701cc3ed8cbc966b3d742344b318e123c02488c663232601a44884b21a2761de2574c74b276525167e7894504c929fe3ea882f0641215642a8f46824b114c092411d823a4f4a4d7c20f12a504f609e8cbc935b0b7c69747db8fb6389208ec11d026634924d5c4810a99264632e850d1da1227e574892880b7016c44f4039807239e2261c4c32771263e01f926a827b04f4680498d931a36520b0c16104ea09cc66b46038c0605344ce498d84d609a470c412d825a33bc0998c8693133ccc3958888930f16e42de8f0292eb07dc477496782f227ba4b2c1c911dd25062188972927b2bcc3d98af49223019c7824901a49e2d4a47ccaf30f622bda468cf5d220d02964a287790b7a029245acf1518a11eb645a87b30f5a26b245ac9af135522464488b350f622ce2448c7b30f5a2cda42cc98f0f662632319cff30c662dda426c84d20d63772426c84d04da4abc6d6484d993e09ac66442f5898a44ca178c2f105ea39641358dbc879336b41368ddc868b0eec6d083451a750eee1a1835b1aad0bd688782f085df0bbc6de8c9f051e36b2177c2ef05060a1466b42f395ca0eec50a42ef9cb20a1c664412d825a04f464742ed8aaa0f22174c2ed05de37bc1748e0a85db381473982ed1bcd0bc66f68d7d050a3772177c2f305de373a0cac1951bde373c1788d1e832b0bd40ca82ed1a610bd670582f51a41202e1818f4e90071ec453e47ef8d8e242a3efcb6d0f622daa0a4c14919791f6e09b8d248faf04b469247d194f21ecc53d47cf8eda1682122c24514f91f1e1818f788f4f1c44349477b92ee23ba156c48b05591a6604d82068c7719743328778895f00fc2578773161a49aa257c03f26722e342578b0d1f1d0c7e18f8b3106360c744be46399c120b546f546358532)) (q (ReplayFast.packedGroup 6 0xf141c6837d03ea08bc55084ae827b00844478f7b0e7e00dc09e861b0c921914890822f1176163c3b28303211904f64478037027a122c010869b0a921d9436582ea827b0084014873f006e10f434d865d192604f420e871b117625cc91690010da104f60108029111e409401b843d0a924f1c367812d1316130c161884d12f900de0148037027a4a74245413d806e0084014888f027a05242458ce11ef61cfc34d863d0cba324c05386d10b7a042c110815f03ca02340b290a307b20f54499821a82cb3e949239080827b056c01bc029087a008401b929d127a0bc40778649007e054c11c86b30586130c1c986cf061e10c42a3809711dd00de010869b111e00dc0a4850d0da20cac2a34037804210f439f8037204a44842e087c2806f008401480370c1a0084014803702ca1a6c357813d0d9614240ab83d10d5e3dec010869b07b21e5448583d51f950f4601480210d3608bc26188e7095d059661886e118cd04f6367894d0e1e160201bd19d192500a601b843d0c6600a40b280210d36110c09e4165806e10f4319802902ca2d3401880210d3618f432e85190d120b1c15e838f07d614ec31c438f8d9e0c461868384857b10f431984c31ef225041f54165805210f401b863300421a6c0b280e50279059644f8632829b1a6c9c380e50a3100c64d0899c8053059424580210062052421e80370c661cfc34d863d0cba088434486d1134a1fbc3168f79057a00a4117837d0f9e0f42014c021006e1a6c9c384d1087a18cc344803102920fac0b282671b020a5c0a68028857b10f4010865d0d3600c40a486d102160af42858298857b0a5c95841498d9e05220b2c031087a00dc31980210d3614340c081490da2186c312865d0d6e4d9c2f041498d9a0c341828771045d00c64078165023210f401b86330e7e099c010869b09162a0432e938702920fac36884c3082e1314161803109ea0af20a4c021006e059421e81490916107431e86330d12088432e8a810e7e1b3c18887c714ae08bc948822b0f4e081c2e081c912ae066a188c2970f8e08ba0b2c43d006e18cc010869b027a052401b843d0c661e5c27284f10e7e008434d86b102ca0fac26182bd0622152c368832b8b7a18ea188c6cb0fdd0af62ac83d90f4505960a48037087a18cc39f80210d9e02d4187854b08624db41034149887a055c04a877a81db1acc2a690270fae11043878eae81af22ec98f409383a623ba01bc43d004200dc049865d0d961b3484d80d709860a7c0a790c681af1b7c1c94093911e024a05ac6cf0302202a049c0930916008434d80b50da200dc0b2843d01da024c15e851301ae0e4c4bf90f52136052431c40d78d120a6401d901301ae30c43018c64857b00dc05a909b02ca008434d843d01da024c20e84c307261cfc3448299272a1c6c99b40b582ca008434d803701da0af414e90f5006e0a7405a843d12820c3a05ac2c701690af601086cf02ca1a6c21e803701da024c05382c7057a0c347bd83110f450af6133830f08620af4344897f0d3201ca15ed3ad0a5e37ac73b8dbb1a5e2e7c70441658126122c010869b02ca1b4401b909b087a03b404980a701c20af457f84c2857b0e4c7fb9015224a2cb45948b2716562d7483f416580421a6c01b80ed0dca0084049843d1fde3dec186850b02b903b632490a7010e17e43cc87171215024e01b80210d3613cc04380930cba1b2c8b6829c812700dc279843d00421a6c049854921721534367909b09860e4c473873f0eca1a248908fa88127008434d803709e6021c0aa8298810f3b7485340378042021c4cf8093045e0084356808702ca03b489680bb057a4e6401b903305390af621e80210d3625fc369814d0e8a40448194037806e008489686af0d361b44288873f1ef60f541ec843304371e5436c40ed80421a6c35686d1010e059421e841d02321c7c4bf4093810e1ab4010869b135a192404380210d361b2c04985f90d6613143cc8665071d024e0438165087a024c4bf814d052e122a049c9cd00421b2c04381650d5a10f404985130a2203b4043848a81db008434d843d0d5a05940438649139a024c7bd873f1dba0a5c11083c5086603b4542871b12aa4cdc4c581970655024e08c84c31315021e0b286ad087a008434d82bd045e223c2a490b90a9a1b2c284865912fe04b49e38093010e13543cc8645043640942ee86d30c5a1f1226ac97f0f2a1354680875126f519667bd86890fae1e5410d83d8857b10f445581650d5a10f4010869b0d660b0c2a490b90a9a1b2c261839311ce1a2438d87d682cb00840b286590dc9059615e86ad00421a6c0b289ac8c7318e471246658db61104394416580421ab421e865907260af436581650216142c0af4165883a0564261808b139a059458342bd8d5a008434d870d0da2197442080210d361ab438686d10cca1e8c32e843d0cb20e4c15e84c302a60a7a15ec69b139a0b0c2fc84e5057a1e641ec80131e36048c770470d8d5a10f432c839300421b2c2a0850d0a86130c96289cd0535196635680210d36196438689ad8da2267e32e848a8e1b1c3411786591ef6008434d86cb121244b41ea86af07f610cc4764909883a1c7e38d88bb1212145a386c6590d5a008434d870d0da219740ad899f0bf21acc3cc871f21d23b8a4cfc69b0da219747bd815f00fe410c3b9858d0f2a) (ReplayFast.packedGroup 6 0xdc00b817f078e464c3138028802f00840288037010e40fc02e8295128a1dcc148869b0cd2036438d9071002e027a028c0ef014a01cc02880870042224431987db01e102960398051010e00dc010919f014a44e43d6863305d2106430540a5810e01cc010919f00a241bc0b2407380a2021c01b80d7213601cc07880a5023a1142052d03d00e7035c02880370d3603bc3d6807309e602949c382a081df014421e816481db0b0c15040d780a204b401b843d0061014601b808701ae014401091c301da04b407782e9233e3c4449e40ed92fe3c449d9405181da035c01b80ef00a204744bf40ef810e426c06b80370a3a03c410d885880a3021c076909b01ae00dc010869b0cd21b4478887b71c86087402880ef23c613cc17a40ef859a0a82028c21d00d20044334879f258a0a4c110849f07e201cc42c80511a5903b606b8037025a10f44bf40d7810e008406b8f7b04764ecc34d86690da20e7413080e707f6007447640d781de035c076848a81df035c076803709e6409c5428ad481db021c01b80210cc61a2481e837b0d36242436840d7810e008409e80ed083a40fc34d86690da2035c22280ee81db04f401b8021207e1a6c33480ed0e1613fc1178649121504f604380370042198c1498689207a08bc34d82210da224242a685f90d6613a2043c2bd087a18cc09e8087044a3c3415e843d127a06541774225857a10f43198037057a10f44bf812d010e065601082390c92473c35481490329021e15e808701e710f431940a58c920b3435e408780420294148824f006e03cc11780870a3a1e843a28224810f1a6c0a480870c3e0892079c2ff05f61e92052c2bd006e49544bf8073025a13cc2a486cf0a3a268c079402981ce00a466f80a485d304b478682ee857b008415e903c844b3abc5b64165806e00c40398b4d025904f60b280210cc619ec09e903c82cb10f40108295006e059428e903d12fe18cc096821b80e6268c27980f282cb008409ec63d043500de01b802105d208ec1748037044a3c34010869b0cd21b440bf826100360074526814d05de059449e813d0c15059634d889f0cd200a20a6c69b02ca0532174c037044a3c3411c82e905d6499431942eba07a0ba6786823900420c2417484390c650ba601082bd8d36039c0a4423980424954721823908ca113481f87a1127a4a742c882ef00ba4aa211cd25500421a6c18481491ef61e8c31e893d0e96470417740ef81de145a0b2c669227205946494225844a00dc010823904772ba43d042398042089421e87a505f608bc407903d03290896010803711a21a6c1178649044a052433486d102fe3e4a112c8d1045e192434d9129204a0894334919f04c2460c52e801121450896324821b8d3605220b2c54324561074222413d88324ed201bc13d006e10f4353413d806e1474010903f0f42268c964866b087a04f40aac39304ca03c400c8f4c827b10f401080370f421e9417d898511de02548184037804200dc334869b027a18cc07391290d6e03940a486d10a8213140ac8517052a402a0a4c6690d9e089209ec6690d3610dc18484190da2087400d801d00ba293435a9387140900de34d80210cd205243688155010e00dc84d84ff0d5e0b0c3698f450ab21e8c0b2879507b214247ae815900ba0872043c621086500de34d880f0d5e42cc21e814902aa0e4c34d80210cd204a435986d30fba00dc0438ad51a5a0594028840911de025484a928e80a31fc43348267043a0364028805d258a120409e41658d3619a436888bb1f9648ac1ce92c501b100de01b822e82ab039c34d80210cd210cc34d80210cd210f439f8e430e362ce499b821a82930084334869b0d9e0bfc18483850c8a437c3cc413da396123a08cccdf0e361b62077c58f0b36448201bc29102ad00a638d8772804303bc01080370a321a6c32e863d027a00a421e88f902323c34163898d057a0e3c18f4119804200a4649869b006e4e1c32e843d027a00c4319811902921b4428684c502ca3de208cc119095a04b209ec13d01df10f401b86330e7e00a447c80210d360bc40778d8105d2007402c84c307d61b34257413d804200a4649869b006e4e1c2a2843d029a1974319813d0da211cc464863d02aa15140af413d8cba1a6c36781490f8e06040ac84af045d00de014843d006e3c3434e8029006e3c3421e8021027a0bac178823b047245bc24542eb827a10f401480371ef61cfc010869b0cba324c2de82eb0da20cac05883c304423eda195d09b1e1a08e4261934913190bae21e813d1fde25ca09ec43d005200dc786813d05e208ec11c8151091508ee01b80210d361b3c36681810e361e643eb84f90a8e122a11cd09b09862b8a09ec43d005200dc7bd80210c7a04f411d814f061a245456a8047047108ee010843d005200dc09e841d1926197434d823b0da21114915423b806e008432e863d00523c3421e8fef229621340aac1e511dd04f67868155027a21347f7914a847344544da40d7883a1b447d4871b01ad086e2ea8974827b1a6c32e8557192500de014843d00421a6c01b813d253a24f417880ef0c9200fc11d82391e7a1acc16188890436052485c805924f602842df93b70961086e4bf8119098615243678392827b00dc01480211ef6223c09e8ce12172122c0b2c1490e7e1a6c32e8c9304421b442de85131f6e))) (q (q (ReplayFast.packedGroup 6 0x345af41438f62153a08dc23f0fe5043e08d8181021d04f63d8885c802f1eac00b41398f66285207dd0fb01f504ce752885e825b069c951411f996a329c1358cd281f7283407d8a0a823b0f047c041198e7e29143898a4881e714e429680f3141503ee10885fd12a614b4079cee5141d03c64a58213041e2572077c161135e258a076c205158503ae427897281cf337451940d78b6e2902069c10b07e62322068c73b155d032e58f87cb216d00be22485a5019600bc293813313ba21a205acf6d138102be2ae817712cd02a60c28170814f2bac01240a595b21a240649206813f2cec75340938372269c1da8b5480eb2bd40358a9080e733347338d0d1c0236cc2088de080ab1b142e4405380a64ddc9ba4053828e04e40a18c8280a302ec17e914280731854886874513b100de82e86d080631cec7dd402f8bd2124a016c13b028a320a015c14119d500a64d3843a80431aec53b4005802e33647168147000a005c7168021005237cc4938e87178e005c0108005005237cc4938063236211348c94029800a005c716843d19b200bc1398af3040a23ac5484021800a005c716843d19b234cc01080291d0a0a3436b8e870d36234470780a905b219240a48ae28053005c7168cd91706005c0148e7f00420014716843d15e625f436e852d02b23a1c0a68aee8053001431e80210cc61a3c00b8c6d12220b4c6998e2d19b22e0c00280171c5a336401480750faa3c344178f511a2d008600b8cd91a66014c7168df304e60b7c01080af1d09008600b8cd91c5a37cc139843d000a34cc16f8ae30c7a029c34d865d2272324c0108303006200dc1c24005802e38b466c81470056001400b82a88057005c0398267005a0a4c72e802b05fa3d74152402b802e3704716843d19b2383c9bf802b10122014421882b06420b6c10c82d71d0e0e2c73a92631c9a0d0c35f402b8056005c10a821f1afe39e41ad8e8909ee1002016c017000a099c716843d19b237cc02a88ab005a383c163809f05ba39d4215815f12e500b602a801705aa0c84028882d1052181c3078ee71dfe44fc7d98dc1059a345a002c073002e38b401c90751d0e2f1c00b8073007241d47438e2d087a31b431e8663000a0bf4152802d05ca39d41d183a10846024c562402d802e00bc596884f1545001601c8293002e01cc83a8e8704ce38b421e8cd91c1e4dfc16d8249064205442798005105a1f4c016403980e6099c00b8e2d19b237cc02a80a51d0a0a7432a80b5017627341618f4d09a213b41698038816b383c16a8050814b005c66c8df300aa058c03982671c5a0294743865b05c20142052c69b0cba143418886d080e7005c0528e851c5a2efc05a8017014a3364699807301da13fa039c6690d36005c716813500a6099c70780a905b2192403984fd04fd02d600b80a51d0a38b466c8d33026a014c1338df305be02be32a8050814b005c69982671c5a33640528e8705ce029c14980750dba39fa03ac01701521a7c31e807509e60b1c35c4075802e37040158e2d026a014c68b80ab1ea201d4416882b09fa1f4c3098029231a034a053c0171c5a34cc74382e719b204d40298df30cb60142052c0171c5a3364699813500a6099c21e80a51be60a4c0538e7f01520bfc769909b02b226744cb85351d7e2662054cdc11c5a04d470782d9229e0c84304899a814f005c72e8dc10cba1a6c31e8e2d18da029c17f8ed3213613fc27e85091a2e01d41718e7507aa0f643cf8e4d09e2390c1a19129158a1e5408c83811259029e6e08e2d1c1e4dfc16c8a8b064239e49d8882c814b1a6c31e80171c5a3364699813500a6099c63682df0042027c28c80a70bf202d42694021802e0084716409f802e0b1c16180510642345c6e08607161620b2043c2c31dd901d605587e51ea101ce00b8e2d1c1e02bc07d87e31e8d01467a48246806f107434d8ebf08e6145c222912880630b7c09a8273002e29fc014402d802e153424084a11cf200b43024029890212846a0802d1cf1008616f88551c1d005e0108029002e249c028823a8053008400b8051005200c4148843d00c618cc01b8073045e021c6bb4073813e01d201bc03702a644dc59a87e9134500c60288021002e018c0398031252e021e204846901a100c60108029087a390c00b805100620a8495386630c7a1a2c2048f5911dd01ce0148017004201cc043409f966a2652043c633166a4992039c01700a200c41178021226e018c35782f7166a1a5c313826480630144010801700c600c43d092c9015100c60108293013e005a014c051004200a4028801700623d7495340318042005c0288087087a018c1498773014a00c4039873f04ca1de42dc926124fe10bc94b80ea814b00841498017004240fc04fd0750915021e0288017087a021c9538fcd081223ba043c05100420a4c39f8779130e021c04f407381ce188c03985e0813f1cfc07391f10042005c08f869b20ea4b6c35b408780420a4c00b81bf207e1a6c33486d113ca2602039c2290d6d014600b802106160c1c3d24037829e0a44117401780a2021c01080171eba465a00bc01701e600840438051005340f414882950051005e010805100ba021c00b817f232619a408f4017802e021c01080370a3a10f44d187a1259219ac0aa403780a200841488295010e00a67ae80d8802f0084028805d010e) (ReplayFast.packedGroup 6 0x168498e847d030e490474f41ed8d6604cc2fb82d10b7615540d588670d4a1d343138fc70b42177498e847d017e3d92099c5f7035647d2073cf11268a279c3d8896901ce213c9a2836b03da038c527881914b647949a2850114aa14e47ec849102650c86190831481cf213c1b581ed268a039a1b5c84f06d615542dd82e1268a039c9a2821123d90dae9a2875484eb379470f826904e609d46db8cd1267639a21adc35b14c60ef4537435b875e0edc5344355a1c2438c0d783a8866317d49d5432b8b5e3d2a194c31b11e90c9e3889036843b4a4c48f40d588a60872011c015004605b406a4321821a28aa18fc1d525e90c4629c88de861f19fc93642259aaa08941ab83411a6d089e2dd8226823b16d408e430b903e39a2184c309077a0ebc55a4309954a0edc55642d785ae2d3c1d78b5a82930a6c0a493408607189433f874121690bce1ab8d7485c723f417183dc827304e4178c7c5004a0f7c19d8aaa85df020c6d842eb8be605ec38293bc85d30f2466442798ee609e44c7891e85cf1d042de908285af0ef459e422785ae089a15bc58f25c103ce3d980f2846f176c2ea82cd09f508d6046815702be150c8ef41bf8096419208fc11f037e4d3c5894233a0a60c541878669237e45cc00d93a6837f33149a78d9c8273077c09c419184820e5a078c0f112920dac11b89be81e303c41938a3a83131d9c331826500ce01a417640278e32488200ec32d074a009c00e92a4804f06fc15b82b5065a4bc4013815502c606440c4872d1e49009e0df82b5046608d40da802685c7426c27d42e188324aac308874b0356140491a93090d9e26a215ed38f266d07b6108881903da1cbc0718205006e25bc4bc82e101a225c456b896c83db07b401b8819057907b6102888d01c60b8c0bd872f103207b42d180370bce299c2b38ec5118a4d1454f905b152d0b8e3978037268a2a520f6c40f0f6e0b8c2808ad7081e206439780e30b4600dc2f38a6705ce05ec2b388851d8a1fe444b85fd0a3e0ba43c385cd25ae184421a83e703da03140ad815f012a249a174cef7158d0b9e01b8a9485c7206478882e285cb00dc19442e38e5e065c07180370e66083c4e289cf20be0fd44e142e192f21ebc446897a85b3062c16c81c8857b08143d8888d05790b6601f803d02c90b5e8ba898f03910af63d98ad2855311cc75a8a8284c3052413040379eee00da14ac5312179090e0c7872512364e5c783816484773bdc29c86771ec108be1db8dd081af079c0f48cf4806f00dc077820f01ad06062c887450f1104e615a83e081af035c20987b10f664d441218a3081af084406b40fb8aaa0f3206bc84f0826035c1219351006e179c4ad894f12b225441f485ad0e76032e37f8456806f23ec10780d7109e00dc07d809f019628544ff80d10e7628442158181021607f44bb8eb70b26167446487bb141a17dc09c4181806e283c0ed80cb109e27fc07d8a1501a2284439d80d7013e179c079852d1416244c85085b7142e1bec2fb87b921c632bc352895e81f7083c07d81798216216a07dc73f006e23c407d8ccb0d8210ac0ed8a0f0a5a032c5178a1707d2179c14a8f1f218a3ebc4f580f502f22834536877f14160c6c046845921861a244ea41798d82283c29685550bea117c35085dd0da212f410e8505141621cc44a8ef681f7032c01b85e702f228442d19389142e1c147eb80fa819700dc06b82bc806f083c20f824326a200dc3d887b3146100de42782d701ae107c12190bf26a2179c01b81db11c63c7c2418fc1218a1b042c985990b3a060416c80f521fa22e4065823b08b2023486184b30cba08bc36893cf12bd08ee11d82a907661cec48980f314390aa650d8a6d144508ee5138a2514321bfc30b40cb9412281c5018a0107d2032a01bc84f05ae035c20f8243217e4d4406981db11c63c7c7e08af90b26166401b80e3032e1ccc154817b0476358c1708d6f0722352a01bc5f50d4200dc87042e18a5a280a154c0e305523b1c8f742d98a6a14b450f42d781ae107c12189fb0b5a4d444fe85e70f62213c4f688e309063f0486286c113ea27a407a852d0bfa225444c887310d648c42838f9f13e611b44e989f10bd6276a15ec20f13dd0aa62f380e306de08ec2b142938a86131a09cd33121c103ce29c8673213d035e10780d7123a04e448c80d7841e2474077891d01ae28542d688f103b60a4c00685e701e62a6499e89ff0856118c74a8af906620ad407d889910d63e7c4ea8229137903ce48e891701af24749c480ef123a03cc2dc872511e210ac47190c51f5e1b04085819110fe283c06b8a0d14da282a079c91d1422168c14a89eb11e2076c00685e701f610ac74a88e31e3e22548628faf0d82166443980f5021622e45078ed101e644ac28384bd08da17745058923043903ee77b80fa854b17543cc42959f8203ba149c91d115507e619781f884ff39941c88e8a84ab099c17942498b4a277a123c7b31f5508ee2ae8aec80df356c03741ad883a06b211cc41d1d9d00c61dc803082c304a40b0422f860a2642112c3550775087e030853e843b16f4516421b81c62af210ccf170cad06fe0068ae0832b003478c417f801a0e1a0b8c00d07050596006838882c700341c04155801a0dfa0a8c00d080500d60068034804f0fe4013414f8c363ac20a6c51d04a905263a08a88828f)) (q (ReplayFast.packedGroup 6 0x1f22069c2e111de0d4c08d82e102a20b14006842b12be03ac0db873f0eee332c31e865d0d36496431780d301df03bc49440d388563f040699224836f00cc1708151059618cc3c9835e82370b842c9811b12623c7c477411b8b2200cc1708151059600343d18f5d0f160f2c49f83251a521ccc312876d2682097c13c88f881d71914921403385c20544165800d006603ac0cb811b126217040e386330e660a843f584ef07961e048a5411b81d60b840a882cb02360b84006873f0e961d1431987930e663a8c277411b86a6003407581970e1200cc170815105960b1408d87bb0eee00d4322924312be05243d483e50f7a1f1401e82a1237e247c8a54149801a10942148149042a452a08dc00d0ef21e8c3198733079613ba075c0eb00661cfc1a985b90aaa0b840a882c50eee1c442b9821713b206dc1e7842b0bba13242aa800d043a046c0c388ee843b063447741b7801a15543d486690cce16840b4821d1d46257c1f281df023600440c681b6843b26cc4a388ee842f496c1e7844a842b099c10e411b86a6064c012847d14c103ae170815105960034319879301d649d493e84ef1eba3a8a07dcae515e903ae1a982e10f2618cc0198151059600342fa80fb13b2439427783cb07a63a8c19b874d01d6094c12d866902360cc491483a91cdd046e65785f503260d54889804b1c7e1394737925115ca339c5b240eb801a03ac77a81ab21c503ee1a982e102a21aac35887930c4a03ec3a287a10ffe1b4207dc35301f60f3c859403386a600cc32e800d0c7a1a6c31782e122521d1408d8793246e1e8c48283cf079603ec3998fca82370d4c019865d001a18f434d862f0e8a44a4170822102a20b2c08d90371f960e3c1e9816d0ede1fdc3008709033600f40ca83fd042a13c42729382842b05b4006819b007a065c384838f0ede197410a868f08fe0a642d08469034e20844b94215a09e12ca0cac7f70cba18f448290931ed61a3c278889282370d4c019865d001a18f434d862f0e8a0b84894822102a20b2c16286f50ed21c443b6895f1eba1ffc3d18197120a0f3c7b587f709e2046c0f28972823718d4449868e80670b8400680330e621e843b487ba806700cc3a286f907961ea2019c35305c2054416582c5001a4b5c751803313b2198c32f8195090e0eb430a895f0f421eec3b7867f215e2da481091490236376c13e8289192d06561a982e102a2276432f81950f4100ce31e82e1006606220ccc2e111dd062692c81838f4a1cfc3dd40338c7a1ad434a800d25ae3a8c170815105960b1416783cf08520eac24383ad07de17ec2b8821700660e8c1a1835d04fa37fc7288e55042a02b416d8982806715740c18da71b1233dc6d18da905b618dc01982a707d6207427786dd10263bbc3dd81891b4a113c6bc848104e245e48af854d1936054c68d4183868e33ec6c78dcb015a0b6c0cc83eb103a13bc40987bb0312060c6c24217890e09a46c58db719f236bc6cf8db5015a1bc421f863705b606641f5882309de085c3dd81891af509a624383a504ea0d441c58e451c8202b416d819907d620742778ee70f76062410a82691bb509d6243800d1c0639b473080ad05b606641f5881d09de3b9c3dd818904ea08521d6c3ad17da31741a88c3e875b0eb43188bfa875b0d0c1ae8c4c8757003401a8b191a510ea62ee8c8106ba2ff21d3c5c10eed0e961d18d0f06a2341a1d1c34306ba34221cecc3310e22f421c9cdfb1c221b7470943918bea24ec872857e871f1a4c99b819687170d741a88dfc85cb27e417289b6871300f43f343878e0a34e21a2c49908fd08961128344870b37143c68dc687071acc06543818c3643b21bfc353211d0dee1bd8b4486fb11ec08391da86f700dc94342839966378c1418d8286df2f1409e435385c224e4481803723710b869a280ca82eb1c8c326816481974eec06540e78cee3faa065c37b0196479c4f380e7101e2c7458786ff07d205d41b78adb1f0905d6073817523ce032c1bd820113c622ac2aa85bb06a62c4417093c286a7279c58e8b0f0402278c1f486ff0be61cec1d9837d06a64adc42f437d963a279c40786710eb2231452185c686a72c3c37f880f06a62c5c2d883a686a716ec04d82a114a62bf48618eab1d5212d481c92690ae64de20bac17501ce2a74073884f162105d60738b1d06fa279c065837b01ce2c3c39d8a9d1156107c1f4880f1e42431447189e3225a05d4655895f118a0c8c41d835286fb039c45593511539039e1bd80cb006e0df41bf8a9523ce032c45580e7006e2a5c1d9873b0b5a179c40789e707d21bfc1d3437f840a032a1bec0cb006e440a1bdc72f1155032e455881914b2296c455841511561edc4f385e51156039c528873b0b5a203c4908435149e0f9c065436f81c622aa1b5c49d094e1682099c4250e960dac27081ab24d215dc6ad800f026617dc2aa92ab119a1f1496f8f0a86d716ec0998555128e143c2aa85bb128e003c23f874b1142415210ccac122f629ea0f6d2511c7a3a743718e98801f06ac2dd85550816003c0d580eb8e9a0eb41e583aa801f06ac2dd855501d608640f690af001d07b63a6825704a626a20a2c145025e04ec68541459a56051467640eba68a16ec2aa81ab1e2e17dc0f6822704a642bc14f809501d507b60f686b30e9a189c09981ab0b7617dc2aa80b71f8e) (ReplayFast.packedGroup 6 0x1d14751818086df489c7f884dc862322b445b8873113a228c2e28ef683131ed481f8f910c761b1c0c442ab8f620dba011c7b30621007e00f802283031cfc0c0421fa50a0b420a7c52b0e71051630f814e80d70b84035413b80fa0df209bc301043d024e37a8074805300a421d8093142904c60a28cff1a4604c470d402d80b20dfa015ca371582086c26d8aa6801300ac00482ab02763232005c02b001604ec0168c8c805704dc01540fb81f6205a058c037148d018e058806300490bc60e383e2855700b430c800884f329ec5bb83fb055500b630c802c82d7197417840d581aa0fbc0b58278880306ac3a185c114410cfe5a9803714d509564ce803712c503ee19f825501f50fee5bb803714f50fae4a183ea84b71cfc12d910c8147120405143c5934a0ad213ece31091238da0a5c27d198501a600c8069056904ee09d8131190904de09b83c4805733cc0a5802a87f30b844b9428d8a662d8a143c5cf051a0a1c6c942f585ea09921fac4f1118d0f261868650851b0a342e7403387920fdc01943d39f7e042417083d287e714d429b899c87e3052488643ad806e0eb21f3c2e107ce4c345b543ef8e2232ba1f3c5350a5a2d9a1f2cab1146e034456043d3a79603ba1e8c18700490be612082f8879f025c2e082a98a860aa21e6c1d305de032c0d281150511060e0c187a8879300341e483cb85c22d121e4c2e1001a0f2c1e4803714c90f2e0f7800d250d0f26170800d154d0f1e2c1930311590f1630c8cf3025634121d8c9b914ca0ec453543c1878229f2185c58d0ab20c2a1e1c66f00e90f0601b8b78877742ec0128269009a13ea1d6c205157103b65bc803701d90eae39e87410235032e47f80ca85d30ba406542db85b6032a09cc139019508de11b80ca875342c406540df81be032a15ec2bd0195007600e80ca85970b2c06540398072032a053c0a701950b1616280ca874b2b3c06543a391a6032a1cdd1a301950a2614480ca84f709ec065427584ea032a1c8c847019507760ee80ca871f2c04065438ba4ce032a1bcd18701950d8e96a80ca86bf1084065414d829a032a10bc2170195085610a80ca86bb4604065435b8d56032a1aac6a901950b3616680ca845708ac06542c7858e032a161c2c301950afe15f80ca85670acc06542b18562032a114c22901950d4e35880ca86a31abc06542d185a2032a157c2af0195036e06d80ca81c30384065434783663f1a08dc11b0195039607280ca8687005c72e43378f564e643194331a40640aa0ecc1d900490c2e0f2830984be1dda178c6a300e90ba61a9837885b70d4c178413986a604e2089c3530225037e1a980de85af0d4c87c42cf86a642ca15ec35305790b2e1a992ea825b0d4c096403986a600e2053c353014d0b161a986d885730d4c57d42b586a64e820ffc35303fd0a9e1a989ca85130d4c990414f86a6053a13dc35313b109e61a9845c84eb0d4c4d141dd86a60772134c3531069097e1a98cde822b0d4c08a425b86a61c820b5c35302d5094e1a98728846b0d4c7f341f186a607c2118c3530ffd08761a9900684330d4c96f421786a64a5210ac353248106d61a981b483cb0d4c3c241cf86a644720e3c3530f8906de1a984ba832f0d4c83c419586a641a20c9c353161906261a9871a82a30d4c7b7414986a63d1208dc3531d5d01d61a9862e804b0d4c012407380e600cc1fb8073867e0d344418ea300e6012c03a81a7032e164c9ea8c950bea49d203ac883067e0d3475186290c3e01d435c8383169501d60398883002212ac17089730b26010c19f918719760d3475186250c3e167c03a8777046a1a3a03ac0731106004425582e112e6164c021833f230e32ec1a68ea30c4a099408d87ab007a19ec03a411b86a6220c0398043067e0d3475186290c3e42cc1ea8dd480eb01d408d835b0612081416b4073867e220c1a6816d00e6064a08dc11b223101ce441833f069a3a8c314861f02da164c0398149268a066c9ea83310d7905260d481a70b260d4c01286290c3e066c9ea83310d7a25cc15a92fa81d708c456140d3856a032a060c4810d1d01ce1a98883067e0d340b681a9004a3a8c06985990fee12142b885dd03e203041f09275110607140d481a7067e0d3475186250b261f743d580eb0f6a1e74214897304ca32ec33d807282370ba418583631af609ec64e407392e601d410c83bd0cea01ca075d34524a5034e1a983d70f8a06a458d404f86a6166403087c51daa009201ac39b16c614ac5b74033806a00cc2dc80d28067013c01982e102a20b2c00686330f262b32069c353009e191401a803305c20544165871101d61a6c8948cdf0c5e24ec20684ed0cba19a414d8a4520d2034c1e9863f1a7a0e6c5b440eb809e00d401982e102a20b2c42483cb0c7e0b841e787110c8a15540a882cb001a1cfc52287a125ae10ac3b4821501a60e44940934122922da2069c5550fee15bc945404f806a00cc1708151059624fc0db8f7f0b7215f43239129031100d60698f7706a6034c08d800d00660b840a882cb059e00d41e583d301d606dc39f87770f5218f432e82210d3644a431787f7206e0cec4b983530cba1a6c31e862f044207940e7804f03520ae40ca403581a6046c01982e102a20b2c0068b61006a1914694862506a600345b0873302a228fc0e481a5035225cc04481e50292)))) (q (q (q (ReplayFast.packedGroup 6 0x2ddc33985b116d60a341de87ab0aaa17dc9918c7504ea3d7422886c116a62afc824873b0346433a1a4c2e1077a0d241de903f0f561704234863b207e250c40a43ad875a29ca234c1890779065e17086330e7e065a1dec2e1077e0ef43c7446583264cda1dec2e10fbe0b843d58f5d120218cc39f87a107d60efc21585c1080a091423283bd1f1e1c8c389819508d21ec455f934716dd11a617080ea88cb0b8412283bf0856005c1f480ea848b0b84122441385c21eac559402183ca0082019c03308250d0e0198342810f00cc04341238066048a178c03305e10ba601982e885b700cc16d4139806604e2171c03305c50ea601983a888c700cc9c642a580660a92002c0330009117e01992d088bb00cc341445980661f7210fc033043d0d36019834c88af00cc231421d80660872228c03321d50e3e019838e86f300cc1bc40c38066030a227c033193111360198a8e889700cc7b14445806634fa221c0331bd911060198e7887c300cc1f043df80660f7a21fc0331d0510f60198dd2887700cc6ee43e380660f8a1eec03307b910e60198e84886f2d8c01b8a70886b00dc5b744338066076c21383e0885f253415f44218b7a19f445f42d1806613cc16843ef80660b420ffc0331d2905f607283f881f30fbc53240ab885607fa02bc0ab00ae0b7c07c817c802f00cc00b417182de05a40b843578b2e0d5a20fc803040a200c01b87b11585107641c8b7087d70fac31942d780660b5a071c033069a038a0f8c5bb21a207c21a4d38911dd0a1e143834888331fdc992441785c209e220ad02f2489104611a8fe487ef25dc2348994877f0efc31943f18d460b3a124c037250e08141248ac087770eec523432f83260cbc0b143d1a33201d21b2ce7106ca35921e1d2dd0bae48aa1dfc7ab1ef10ef65a487b116890ede38a872700e90e7618185bb05dd0d5e2ca855907850d3e5a98abf234a2df45b480f7080e209c18f4349999a44f464e428d8a6a0a32199d1a5146900367e08229001a1a6c56f846301b20ccc0f2433d937200dc50940b181622df401b81f6865b1ecc53c4303831a0f42136c26d199d09c61388f32857f05243d442bb957e14d455c428b94f60efc4dc427394f60ecc53542718d123c0a124c3bd152108965798a47016245f2103c2e10f7507de535824114bd06ee4798ab9156e2af469c8abe817f02fc76c41978f561dd20bac3f70f31055626e88a90491051e0ba81188227044c54d4123818605541bf410385760fc2077c1490f41038e0b1837e816302c457940c3844a3552043c08701862f4c1b08bea81870d2c1a48bca815b364c7be8dd0810f31045f7834f17ad008612f83a6800f0b842084001804217640618f33001a021c8c8802101863ccc00685d9010e0f8c2cb85550042030c00084a915aa3ccc17080070efa16341b98777082d00060618021010e00042aa88890ab209ec2768ad51e660b84003877d0b2a16642c684b90442198c33e80ad02063b2c0a3832d0051030e17080070efa00842aa88890c9e15642c684ed04520d6c13d8737032e0c0c5b98c3b18fa1b8c63c4007806600842aa88890706001c2aa85d924c2038a003c5950b1a001c0108555111213b425c82e1058603bc11480c301360cf410340ef8aaa0084444838305c216340038ad50b2e1ddc0778f3306e2105a003c00701de00842aa88890ab20cb4799835b032d001e077905306e2001c2aa80210b32448c76580210aaa07dc44440c38b2a16342a292b4800f165c2c6877701de414c2aa802111120b841c1822916f6001c5ab83b715ed001e01080ef20a60dc46178555000e2b545d5402180420b0c00040218042030c081c371020502b65d58c2f180a2e5462d80ad04e63b0a081c5d9001a235a061c02101860dcc00680ef8bb2038e16183e281870b340108103090216542c680c3096e038c09180ef17462ebc5d487cd0442273442b8bb300023bfc3af40ef81de001c5e881eb0375048e5da80071875030e010812303760e740618007176906ee2aa8a768247008407782e1001a17642aa8419018608a41618af107c60cb40918ba903d62f42091c00717560a2c1388bb123522e92077c00d0245030e1ce80070185038e01080ef0186038c01040ef976a038e003839c81872e8c2b08bae8043429c071803f0b2a163499d84b100420afc0618415247602ba061c5d90bae156c040815301860092057c2e101dd008617080e30042263c04d809901dd0086853841505c2038c01f81030aaa4a1404d8099004206ec1ab8a65168202bc4c98ba288332f8c5da81eb18d5038e17080330b1a165425b86430ab2155420c8415214e48f42aa80e306ae29944f78b4302ee07a45d14419a57a1cd433e811a86af10645f1835718b910661ac836517a9038e2aa81bb116a038a19ec5d90ab2156c1f083e308460cf21ddc31b14bd040e1dd841507760b842cc858d0206072c483809b25090eee1dd82c300660e0c17085991eae105c51f8102882f18cc3dd8c3d000e2eda1ddc55b01be4d8c0fbc2e1020717642eb85990ba203bc477854513a207dc08183ba81c7038c508441580924a6a209c0171d11104612a8972851f0a3c47442d782ca220c1bf41b7a17e0b5c0db440f9d5a243411a440980b60272201c03b008607221f7c03716890dfe170837b14c90df62918fc28303) (ReplayFast.packedGroup 6 0x47bc44c88650b4609e4599904702e6410411286772076125a015c2e1146e25cc4778017001e06ec1708a37002e23bc4b9800f01d60aec01541bb85c228dc3da80ea80570b843d58267146e2afc2f388ef082e092433a8811005604cc558416785c223bc4b980970b7e099c55f87ab20aa2ac459782bb106d04f61708417157e23bc00b827903760a5444c886b208a2ac47b492870dfe19e2075c2e101da2afc4b988ef002e1eac3dd893101d61cfc1468225027a0c6c0e183fd066504f617082250e7e25cc47780eb157e17c43d590a504f20f3c55d8167027a4692146c2e1012a41040e98173014a27dc0d28279208e2af41448215073a057c080854683870b8400b8abb097e1cfc0768abf12e623bc0e18873051a089404a9041014a09e42a383170a050a361708873002e12fc0768abf0be204f4199828d09be218444b90ff0b060cc2146c0c5221a0de4364832c83870b8425f85f110d2225446a837d09be47bc9228447018a07a455e82791236171c27080970df6055c7e48ad90afa0e3c0c6802482cf0b8455f8167115a1ba40a2c6c10289059e43992030556160c815413d86361b1415583c7027903ae170828d0a6a14941e78b6e802f0b841d68b6a801f3ddc170800f01d62afc0b38017082e031c0e1401785c203ac00b800f03d2079c1498b7106de09e20b3c2e1157e031c0e18417057a1c3c0b342c185c24694362834e852717dc38e8174801f0b841bf801703d2079c07585f1006e08141738097018e14d41498abd0bee05d417486fb0e3a003c20b920b15610a4e17091ef05823f6444b8447082e21841498abb067f12fc26f42e7818e0b8413c85ab09a249148238899157a21ac1a0401781d60cfc01b8205002e0dfc173809700090b9e17084d104f216ac922889910d60b9c1a0c133196228bc55886fb20b6105a173c2e704350cfe170801701d63ddc55f81c3082e28bc0028b7105ce0cf604b827885bb21b400640ed85c203b2075c0c706fe03ac0028095012e089413c86770872201c64540eb85c20fa47bb80ea8583168c7f6416f896a09e2091c16f02d2048a151c09b04f10a064e481fe84eb0e244524255920e09e211ec2e1257d088e262905704f1084e48f8224833f28a411241458c2a10a496b83a281570b8419f405585c20152038c2c11f59015619f83b906790036170800d00e2095405582e127120fec7bb833d08ae0c8c2158279018e19cc02a86c104261b3c085814505523db40fe81e3067e067c146873b07724b348f588c3119620f4459839505ba1baa109c2e104f2015436080c707f63ddc19e814f0b920d2202ac2e1018e0fec7bb833d03b626c44b58275067e042c1548055029d01c6215878100e1053e170843514e902ae17083c080e301c4049c2e1067901c610682e1050100361a0809305c23ddc22b842b04f20cf405588491f820aa442d80f502162dbc912814f10ea21940388af3001a1132055c2e10efa243c3be82e103fe1eec4bb810b1391024e04982e108561df40c186c1018e179401b82790a723bdc44a887304263db44bb80ab0f75084e17080f502163f7c53a40ab85c209e4063842b0efa060c10985e51dee225c762803701560f4c1dd40ab85c23ddc4dc800d14ca088c53b85b908ae0034829873f03fe0abc06980cb03b60f1405542138bca3bdc44d88b30a721b04374409385c2031c13c85ab006e1df421581ff08ae060c42d82a30d821a8c18289a501ea2d444cb825514be3d2c44a889b104a21cc459823d1fbe084c12386eb047e29d419e8a7b0ce21b2c2e081a70e7e16844d983a720a61c8c0494349909e0cfa1a0c1db08563f44057433787de0cb632486b4863f0b841dd423b8d8a14a4194823b115a171443988a2828b10ac0ed90090b2e15643d4814503290bde81e82f31ef109e617082f704f20ffa17cc2e126350bde1708b6285e71cfc3ce86c70d961192173c48109a2112494f844085530b84596803714bd09e6170843684eb10c480d87a8844b0b84112416185c20582122ce53069635ca118c36506b20bca0f5c38f107d051e39f814683c70b84539803716d507860d48f34832f0b845ae403585c200d207bc2e1038503361708964818f0b8406380cd070618ca066c0f7019a065c2e0841281ef031c1a982e10f56033439f82f70f420fac19b8901048a1bec1df8405002e078455f8b7907d20dfc3898725032a10745b780f7063e1ff44008ec510ee3dcc671885305f2284c5b1936d11f10786170841f019b0e0c063c2e1018e03320b3c2e70235031e3d980c682ab265421583f103fd031e3d588eb05c2005c19681e116d6031c3d58abf11de25cc2df809720aa2d4c0d18155165a101c80682a916dd055617082310f16191c31e84d6818f031c3d982e1019b0d2413c40c7877a1eac23480c708b209d4365811a818f0b845ac8b710f560ef494f846916d60d243e885f116ee2d8c339828d002e05542c4858708e211bc23e81eb03c603340638887098209d41708b7716c616c47cc88850ce624dc49a80170d8e1b2c0b386fb1d66094c4678b4506820d440498e4e82cf4b1408d8e930dde3f2c380888b0646059a23ec2e116c62dac0f3836e82ab21f40f5815488d30b845b583490fa217c45bb8b630ce616c41468b6f097e11b42348b591fd111a61708b6316de11b42ff85470692)) (q (ReplayFast.packedGroup 6 0x4ac07982d304c2105c01a820503320fe42e0813d20824e8c0d283910196066a09ec3f903320b9c1a5834905820a542a0932704ba0e0c076813d07960fa41d7843a827b1504993938104d204f201ac205080e068c100829307f221442fa8555262a0ae413c81d5052a00d43ae41358dfa0e0c07640f38332059c09a85ad001e179c06380f30a3e17f444d88b307f215042a2829d04f21b1401140f38256059c2f3800f026a03cc1fc809501ca057a079c73b0e9e059c0638225069e03cc9e283f904f20a740a8809710de16fc2398ef30966190445e4135801e059c063812b05a60fe409a8225063609040a880e5027e056a0a8c31b0a82151414e823b04f104fe8cd813d887a07a467e4135801e105c1fc82d303324e8c82080950b3206a40d280df0512032c0af81cf07e904c62e081888257035c0558205027903c61068006817b04ac05e8135027e33c205ecc89025e3242030cf07026201844c4868111121c5408d40618262193c030835502920134783864f1112445407885b7000210242524061911201343279115265204c44068f070b6e000404f8371059a002403083ab0cfa0b12030c2290ff6018405e8150826301343279115026205d4444813105d2027c4c4829f0cd619a43d041318f1a193c196809f009a2224783864f222a03c499481310b6e22fc162837121c50026004815982b2001a098c889009a193c88a93291e0e126432981690262018405e802482630b3404f805281e3027c07881c881f71d242d040bd839e02f2078c8891e2e01343279115044e3c1c2db82ef11120c0c04f82cd00a602e405e409f8082027c078864f11123c1c88a8f170136089a078c09f147a010407d86fb1fc6025c04d84a3044a1e3406382bd01e20e1207dc09f06aa0d443e093a90aaa15ec0e2836a81e339941428e96813f1f049d4809f093a128c51e80f1042e194c0d9819881e316dc1a883550612105c41880af01320204112802902a219d475a83e71cc5027e9d4804106a244543e0835502620b943c680c90e3a0edc06380f1013e0d32078c0c70b6e15541a380f1013203ec1a6c3431b7235941b0837e85cb16dc871834d072a0b9410783ca826328f4020864f00022224783912f222a16dc24e8355082604c420e8309013e085c32981b301e10c2638e8308883b16dc196865308121e3406382bd1cc9102656e9328865b0d540a44131800e0b34114840924f60cb4098441385860b3478388890082193c88a912f013202044c4821f265205440ad80fd03310ffe02681c708310fee9be809287e73a5c2468e8e87e3069c764800c87db14b429282ca832f09e40cb853305950fae01b83c084c3031c07b401f84c2007a1f2c5ff1552162a159c4250f7d006e159801a86d705241b543d18b521fd47cc43c582520fe21c9c5bf04f10c86178833b00490a3e0c9825f07a1006e00d83ef06420a3c1e2810901990c8634d8429062905b67e4819880870e4c71b881b1d31006e1f780430642006c0b682f086430fbc02183c50d3610a419043c7886221221e2c43307f10a3e1ad90f4850f0a84112814b850e0a3c2e7814b19450a6e9c085c113ee0092109c29b04250f06102800e877f238430e842e877b12dc13c40eb812603aa095ccbf1a0604ac6934157822a001a029c15700a50da61b482fd00a7014c003432d84be0cb410b80288777164c0da91c48763069c0ecc1d703b10eb60d2819887470aec296828c86f74a0c1f743058ab60ad2170c47304f10af61bd82cb0a7a0af20e1c30507dd03b607681c281f30b8407c40b185c202c20fbc2e103ed0a2e170828a84e70b84139439585c22992014c2e1005103ee17080fa871f0b848d2418385c2060a1bdc2e107e50dbe17083b086cb0b841bd435985c22cb21a7c2e1165d027e170809e86970b845b4434985c22df21a0c2e116b10cce17088f286630b84498431785c246d2173c2e115e50b2e1708b6a857b0b844cc42bb85c229d214ec2e115750a561708b6e85270b84509428d85c229e2124c2e114d5085617089b883870b8453e41bf85c22c920ddc2e114bd05ee1708a3682cf0b8455f413d85c22ac2075c2e1138d035e1708b52814b32a414e822480f7076c0cc402b8b7a0fb2000c55500023c0a007c2e1002e23bc4b98abf146e01ec943800f00561eac0758225014a09e406b8abd0b7648d455885f70b76003c3d58279248a2264298813d0ec2105a09ed041037e449206bc17b208d0296170897311de01ec0158225012a28dc00b800f01d61eac94385bf212a2ac415d80a507ca035c55e40a5812a410481880a481af0b843d58a37157e179c20b85ad07661cec87d91091022225c37d867110c24f547e2844706fa2aea03dc2e100f604f4112816711de16fc4b98097263228dc06380050576079c0dd8abd031e436410a80d683770b844778973012e2afc8f78249112e105c76281d3167e3e0a09ec2e100f625cc0dd88ee80f70b8455f897311de005c13c81c3027a0894820807b02e6086c06390468387031c17088ef0242005c55f82790a62070c4b9413d85c228dc55f88ef082e0a3478b80ed0f5e04f2146c2e104f2005c55f853112e623bc06381c284930b8404b85bf20aa2ac42d18fa723dd06ee04b85bf26323b2497381a905960e420b3c2e1146e2afc2f381bb02ce105a0e1c2e10436) (ReplayFast.packedGroup 6 0x9e2074c49d04f1039e24d827881ab126413c4099813209e2065c68104f102d622d8278816319f413c40af895209e204ac4a704f102060408278810b021413c4091812209e2049c5b704f1023e23b827880df11d413c406b8b7a09e200ec35f0039008622582e2803f0fcc672400d81260664049808f003e0a7400680210e8601ac0d582ed08f616e42aa8867064e059c1fc83c115a20a9a010c02105f20032035c021012600340cc82b305f100861c1801f01260f040b3401f812a007c05880c7001a01ac0378416803f024c1fc82050ad200343a580b1035602bc06382d300d6105c2e081890fb23f349d189f71eb205cc036803d044a09e433b89250596150400f93810536045454d91f30b2a008200fc7d90b82007c9b5402183561704433874b0d8e0bcc0c981f908021a1401040b181260662057c08f040a0a5204bc49500da0ada047c08f012b024c1fc408f811e00dc1e0808f006e081429685e70d8a031c006819903560e0c076809504f2447c188889706523b14112923520824e8c2dd817310960ccc85640958356025c2df93151f9a072c425841702e63f6a047c095082e023c0064095801a213c04a409b8d1209e204ac167018e003416981990356170491a8f590696089407382788127213c006408f84c2213c0b340658506019465282771b690196135826c806b098420b4011812a001a006c12b006a00dc0088417001a0194047809b10da024a04dc6fb026a32bc2b44093806e0a4c20b800d018e170c4628ec519c615a42068caf06ea115a047c0af000e0c7403280350022105c01b812b05a6076c2158af9011e0b9c058822e811f07fc215885b001a16fc04d8383040e060c0aa89c90d0e4372032c03500ca03c47bb809280cb019401a800d002204ac169808f01d21b04458886b115a21cc0f18417006e031c14a83e7120a42dc46c80f50b063e7c11280b505ba024a05ac00d013222c443580c70aa619c40ed842b08ae2be41d280b4811f01944568873006a078c006803714960a541f386c5216e03d44b54065806a003406586c10d8a053c525803501961b140a786c100220194057800d011e081c4ca408f834e49a42aa85b708e603ec2fb82e920c21e6c0db4065806a001c18e82bd01960034362814f08e6004420b8037018e04ac2b480d1079601940d385bf0dda19c433a82251102023c9924065800e00dc03240cb806a031c0658007057a0c74375820d01aa024a065c0cb118621cc01a81e3001a00dc0bc829507ce42dc46c80f508d603cc07c809307f6069c2df85d90b421e6c0fe40f987ce032c4618873006a078c01b829511b2162485b80f5107a04ac00884170e760ee407c8399072e101419188450896076c22f40f9806a003406382d3047e02c416f80990dd619c414f40f381ea25dc01a40e982163aec0fd879d12ed032e01a800d0256004420b873b018e032c15e83e7021648ac75d85db07f6154c08e8671044a02644bb8fc50f3a3fea065c0e90022105c0658675044a19c401a800d006e031c09582d30dd20c740038099000a0b7414985c301e60fdc1d240f38df6105c06380f904621d4c14f836d1e5503a60088417019619d41128671006a031c09582d30dd20c74003800d0132081c3c8803701d215a42aa85b71f8a1142074c00d0132081c1a883550292105c01b80c701a20f2c1d28ccb0f3a3cac33481b11376205206ac011082e19d411283f10069032e01a800d0022105c01b80c702560b4c2a986eb01260c741a585bf0b66001a032c20d0525004601a800d0022001c03293cd02c101960088007063a00d400685bd0e7e0b4c058885b03fe332c8cd8065180216840d380ae802300d47bb82d3025600d4065800d006e0a4c0d0801101d20b9c1a583b501aa00dc14a86c5018e078c1f386e9115a115c41e8873064623642c3819081d300d4169800d01321a240ed842b15f20a7a008c03505a604ac065800d0022151416980350e7e4e2466583812251004601a8037052615a40bb85ed0256068416980cb052a1b14006801102760b9c05883b501d204f48eb80f2827b16f49c584b100da111c1e840e9816200dc149856902ee03a4079c0f31a8904ee01a800d01324e4c07bc59d1e3d03ce4958456802300dc149856902ee032c14a800d0b7a004c00a808d01e611ac0088689118220cc22381e307ce2a3495988d880230044006842104ca00dc149856902ee0b9c05883b51a8a012440a828281e700442108265006e0a542de939307120e340588d4908aa0fb2065c00d0b7a1cfc01b810b0a8611cc6638ff71d760f0c2e982e70162467c0d381ad04ea0a4c1c48569076a05dc6a2403581e6081407980c705a6032c1a5834904c2105c01a87b5159100d609580f303aa032c13084170346101c01a82cb201a0a54101800701ee04f41e582d3033216f475a80970abe475c98c813b05ee00943b482d8827b04ac07981a303aa101c01a82cb201a0a5407b8203000e03b406582e704024d2c14983cf082d03de01a80ed05a6032c1a4834b05ce03cc063812b04f2065c33b86ed115a22bc41e88611d8a290c7ba8199082e170407b855504864a4c1e583e908864a0464540f784f20b2c06385690682489c0f384d88197066409580f30346075420380350596403414a8203000e0b4c04a80c701ee105c2e083cc806b))) (q (q (ReplayFast.packedGroup 6 0x26c81880c9074d01861c18060810700747998011078a193c026801d1e660a8c03b813f0bea020c0758001034e04b41d881cd03e62c541ce401d803a0214027c1bb082d007600e81a7009e22240c7864f009a01dc04981cc810b013c4448121003b013c444864f009a01dc0498001045208940cc816102a2007405583b5010a06b494981871ba10206047810901b6075c0ae808100490216213922f021242fc0d880a6803b108c00e407da2ea0dcc3ad407b8eee039c2d0404f809e48fc000807b03be1fda03dc64f009a03ac01281a903a20214453813e809f0584027804d0c9e000408180f309d6138c03e813f0bba076c0e38199009a193c07581a91d81013e0ee807b036e48fc327804d01d603cc275813f009e3b0203dc00103c213ac271807b0bb907860ee81b680fb013400084eb09c6054c7c4807c83bb013400081dd0bea3e240f084e302a601f62ee8411038e01f40cc41e1809a07840e380590205078600087f683bb01343278001027e02041ff41bb84c20502006c00d074506b600681f683370034145418d801a09ca0c3c00d063d0616006836e800700340014183801a0a320bdc00d049105ce0068a7682a3003410a4147801a06ea0a0c00d02f504ce4248206825f346467481411d3504661828024821f0bfc1094105801a0c740dd4087801a0e5494d808681d70e4c2dd813e81af23dc2d040d187aa1132067c00d05750336222843f1ae20d846e4408581220212064c0c90391023e084815a810b021401240278562458a006c19b001a009a019c39307520abc2318233005f026c1d34027804e023c06b820303020332006c027005e023c006819b01ae081410180d1006500360478027072600340c58185019e035c087902d010a0ec2067c0eb004e023c1018181006e033c06e40eb882e003413083d301af009c0478167001e084406840cf801a03fc06d8052806f06a403e81d2804f009c2d2802f01da023c00680c7006e03d406780ff021a041406b841701d60a5406e837f05d61e1c43d85cb10e62d1a075c0d7082e003401b80cf020a043407f8109005e03b404780270bda031c102829d223e225c76282eb06ca03769c08025031602240e440d7801a00dc067810d021203d401780ed004e17b4063826102ce0a7488f8895112e21cc7628a430c56140a067c00d0422035a01bc00d07a600dc0b3820301d6005c00680cf052a13140bc88dc819f00dc0b3820301d6005c06780e500a5033e236852b006e059c1308417040603ac00b80270b4a00bc076808f001a01b403e80110112089433b849510c63b14175873f06ca4e0401280dd02b6033c1d387230231033e9c08025025e033c01c412f85620fba081c0e502b500de108820501d6005c0478037004e17b40638ef711322194072805302b601b40088179044a1e0c14e40eb89a20fac268802f01da023c013800d018e066c0b38261082e170401985330aca172c4438173028d035e101815081a306040fd402f805e00dc1c183c0805f035c20b8261001a023c01380d102ce0d940d3843108361c1c0d68383052a062c165802f04a9035e472800c81a3023c013800d018e3e1406887031d8a035c462824b25a60892047c201011d009e1008027011f0c5c0754027801a04bc2b48027030604cc1a8808f0e2a2534214810308b9023e1a885bb0aaa15ec1c193d5031a01dc1aa814903ba06a40474183804e16ec2aa800d006621440c1873f041a3dfc0c38429043a2c0c0f0839a841b096c0064183804e0f2c07683e9001a105c103823d01ae0ecc1a14033879603b41f48183082e081c93e86ff0065060e93a800d0e7e060c216821924b618f45844183801a10a4157845c804f3c5c0c785bb001a10a40138183129a0d8c1bb419b87a600320a8c3d302cd04be01b812f0b761f82097c037040a086c2aa8037078217d44288211001a10a4227812f1f9203940cd8024825f17d42aa8429089e18541c1885100fa071c10e830307be3dac0d2923f0af208b4097805f05d9003600682a902a10806107820d0402059c0ec81090402059c7df81d883f703cc0db41f984a226ca0f4c0470439079e276807683c7197406041d986b2003414641d583023f320e5c4f707dd00ee01d81ab036a027406d406f816201ba0e2c135013e04ea094c4c50251064e0c984311fe9028602d85a1014203a20abc17902ae05620dbc0e5000d06b60d381928343042c0ec419b820a014a047c08f0b41065e00881d2832710c408481fc80df01bc09a419185c2146a094c2e10a2d028609480a0831304a44d5409d825202720afc1290a91001e0af800682b7056c003415d82ba001a079c0f3000d03c60788006811b023400340998132001a040c081000d060619e800681cb039400341798a82001a0a9c153000d022e0458006821b043400341098212001a03fc07f000d04160828006820f041c003410b8216001a07ec0fd000d036e06d800681c3038400340dd81ba001a03ec07d000d022604480068203040400340ff81fe001a0bbc31b047504be3a5818080af04bc02b41758bc60df20aacf5d07ed0546006838e81431204050414f8902118209fc48108cd04f62408690827712e413c4135896209e2095c4b304f104762508278822b128c13c40fb88a609e207cc45504f103ce2a2827881e3150c13c408d811a) (ReplayFast.packedGroup 6 0x30d461b86d51871003e23d81070a2d002e2ac80b100e900260018001001e00540048041008632a2004c001002a003c48f80030052009c323800b0056003c13380010036097c00e80190c4a095c00481cb0d690026133802b0012017495480010036097c158835d056a0eb200cc0030c8e003c133800b005600a4000801b04be007402e807504c615642d08019009a06d200ec59d0b2a19b400e4029802a003c000814a8017000c00a800f0002002c014866d005a24bc002402d801e0054005802904b2099c323802d012a03ac051402d802a191c007826700161894000802904ae002433582590cda168401683ef0246009406d809d034e0f12016c00102460d72004c0010ab615541ae80088053000448f40278706027a005c015001e0004005891e803b168405080e900be01dc08688da8017000c00a800f04ce191c000801b00ea00742cd8747261e469c497800a803b0004001800f002a191c00d807504ce156432380c70f5207b417d820700120fbc38a9115259649dc2b691728033000c3238f3b00ee024c000801b00ea156400a800f04ce16742cf806722e604ec1d0803b035e0fbc016814c802b003c00c801504ce19ea00ac0150006191c00e8f3b0aaa28f400c80c7001e099c0008663023e2a1c1df82072596018488a81f10052344c03286dd0159007600c800f04ce04f405780010396006400782670006191c03183be8033000401380150c8e00ac007800100363cec03b85550162006412f80750e220b5c05882670002006c03d91c507760cbc0d582c880330054001864700ee3cec2aa8a3d0056031c0078001023e1d9c3b48d1300f60b5c0b4811307cd0056063800f04ce000c3238001008e0104025804300c2047c1df876905ad003e00a838b001e005400082250532191c0008069003a027c00c837a803b155402080030c8e000400d81cb13c20ac411a8079003a42bc02f8075056a1bcc37b80e280f3000410940698082191c000801b0012448c79d835709ea139c1ec40618006000403183ee801f00540018001044a018400781cb060205f4005400f800201840018063014a0fbc0239015082e09840074063858e0c04005406180020de40008019004f0abc0e5401d8ad615b416b40198082191c03b90f50132009c18940158006191c0008043003a0c1c17d83ef039601dc00a8225013200648b140158002000c021801d002a0c1c001800100860bec001800107de01841e280da80c3072c8d983ee8087011c02083ef05fa002a00ec0150002007402182af00120c540b68062808713dc16390f50629007600083788017002c0ac40158086000c32380010036089403082fb07de072c03480db060e0bec1f780470c8e072c03b81910012093c03a8559002a0072034c04700ee000c8b1808080c3000c0008707008e01041f782fd017a0562026c2b10395010e021824f0449010e20286470002006c03a8225049a0abc1ee833b03d20fba017c1470d8a033a00ec04722c602cc26740158ade15c416b400995aa0fba002c36907dd000e001811d022a00041434003802a105c00480010ce6000c276807715ce192c002400389da000a002c0cd005d000e8c48041008e001400480c70002191c0a7800300a615542fb82ad0a1a07041ed801d0e561e34192837e803b17dc65c85910f510016000801d000900be0b2837e802b001400a8001003b011c1f7401580120004276802f0c9601dc0a780150e4a1c4400e8d6101a21f640cc402f8012000416b401d81860dfc392817e8033004c00c816107620f12004c04b000b191c0f3400380ee011c1bd40018002002400182cd02c2001a000c01d00c203b41bf80030a3e00bc0c28001082e060c879817a8003000400e8f3300060024026864f0056010c002876903321d8c0b0829f00d201e411a82b5081606841a2407981b603f40294043809a193c0158003003a3ccc000873f0eee405404d84eb09c60d9c026864f00ee330409f402f809a193c00e806100060014103802b00123ccc000819903661d2c01785a100ee0352017c1b302c203cc0bc82070e9600ac18781f901ad002600484ed225d0026327801d1e660a4414b80c700c203b4001804d0012058404c807701ca06640f7884f030a342c6ef8e631c36015c0c18d2b217a042c44a80cf10e61b5c7ef4009803a3ccc004802f013100260018160800b031c00e80031e660134327800500120a5c27680431cca39ac3718e2080870dfc0c2819b00563e8a004c00302c2001407284ed000d001600e8f330006058403080ed04ce0134327844700ee00140638183002e14d4161912900850016063851f01e205440c18017019e16bc7a591ff02e9000e04284ed000a0214268801d06fe193c02680eb00c23ccc00082cd06b613d42738003027e3d6c03c825f16124cec0048b03039e177203cc0c701da105c10386ff1d3600be29c81828007031c07681b904ce0a8c0178417040e1bfc0978ce91a3201e48118002805f097c01740058c9e0134075801d00c23ccc00082cd000a1ccc09f827116620a8c09d80091f0e073c20c4005810a139c27a804d003a3ccc0008575000a3c040e385dc800b15d404280fb018e00741bf8061082e2a4c82e8207024a19cc04182450009021600e8f330c9e013403b82a301d640b400e8f330c9e013403b804f0546)) (q (ReplayFast.packedGroup 6 0xc0908009003202fc05b84cd0039000e1bf8003013646c40de8225023e1da40394033802e1cfc214910d07fa1b040678a6d030207240e98169035208740c584030092070c019402d87260a8c001402b802e031c29a85e3082e1b0c44c886b005203b439d85ad0ce2032c4088757031a1bec1bf92210235000e09d8003077900a60c1841704c21df41038029028214d41e98995050225dc0aa8f5d085607fc3658b751bee09fc0df4029882e14d43be82070bde1b0c44d88b3005a00ac01482250dce008c33880990282055414f402d8a6a17bc361889b11660b4c082911b00570504360899480530c6c33a86ec800300040c4402780024622010c00102bd007e00081c4803b000419b401b8002114200cc0010bf5005e0008016802b213c0a04011818e056c0629245112e218429885e3067d003e20a8520801b1cfc665400b8c8e04fa002c1190089000600081611eee0f12000c383000203cc00282250cee003407680c702f2147c07280cf0306001c85e806d112a014c43980f5028a3f7a003c0c7019e060c03890bc800b00340728001000a1b343648015001e081c029835307910016006819303320394008800d000e001400582072625001600280a4802b003c02981090386002c0cc400f8022022c4b08198801b00340008179001e0b4400380e501a6005402980a520ea238c0284015800201fc04581c7004a156c1fa400f800203cc0bc800e801b00040bc80f3001a003e11280c7019e060c0bb8146801b00040bc800d082e081c130828102810036114800109e619240068053007e01fc1ad800f038e0fd2007d2bd06150036324800b04560d6c006800102a6001c3b9830b053e0fd483a819903e604ca006c00102a60d6c27884ed000e05e495e83f501724b3c99a8905057e07cc8b0829e8017000400881d31e86170417781c9034a012406f802500a602e41fa4007870603b400386c10ce2000406380f30a3e1b9c45b889d217a060a004c03701b9001e01c800102f20e0c31e835b0082009c00081790ce2147c07983830082001c0c3835b0c7a097c0f28559207a0afc3b483f507ae1be2003c0ed018e1bb445b889d217a0762000c0e5001600341f783530d3e003c15f8007001200540ed80190002042c04580411da640640c382250cee06b46eb401987de1a7c15f81591eda022c96181e30425005600780e5001a0fbc2078006801f10ac003400d858607fc003c0e500160024003800d02b200061a9835b02921ea40008021001e08dc16183e0801f0fbc14381e302d60ce4953400186a60d6c0a487a9059e13d4273800107de0a1c32e822102d644141ed8769209900360728007001a0fbc000823707c10036072835306b60524003800902b6016405d87a922d21b2c16d80890331001e00580e50012001c063800d0586066400781ed002a00440c3819e802b056459a80a4801f0664072835306b60524005804b03c61e82006c0e506a60d6c005800907de03bc00a81e30cba0104014822b04f61314007800d02ad005600080c7005a061c0a381d90a72384400f82d5052237da003c0e507061e74103879b00160024003801507de000411b8047003600740178018803b0fbc3cd818704520664212833100220e9c1f1801d053e1bd41cf90da803703941f78001008e1eac00580090ce21da43b7801d0036049c26484fb0bbe00ac01e81868057487c1ac82951fd6059a00dc0e507de0004023801d046e0564715803f052e00ea00ac0e500120b0c00a87690ede056c16b802b0176049c1ea801d02c6021a00ac0e500360b0c0058009002a09ec021866d014a45ac0ad404381ca19bc028815a802b156400a85a10ed60f54826401b826e056a00ac5590c4a163c00e88f6800f0e0c3ce820700123f8423c827b000e0b0c1ea92d7209a0bd43b48212800f03947f0847904f6236c080810707de001c01f8320801b0cec178400b8036139c27a8001039600341a9835b0706002415f80ef040e010c0c383d900160052021c38306a60d6c00680ef040e006c000809901360a8200dc00d06a60d6c1c180430036026c013c20701dd006e006835306b60afc072800900860d6c1a98027070600343d082070446006c2158199051e060402681eb02b1010e0b78181001a0e0c063819903da10ac099400d86a6003409484c505c2041c085810103320e4c0c0804d027600040e580f909ea197411083d905b500360048041001a02640b78001230a072a006c0090082031c0c38225001a00041c188150036105c1038f96801b0024072804107de3b4c006826e8083197440a4009807203940048041021e0fba020c0e50586000411b83e1061a056a004c63d01ca0104021867b027a22f43308009009a001c0cc808d010101361c981810255012e008800680870e0c020820701ca18f40038099100e4412020c0e506f20394020803f000d010607282c3000208dc02580410c7a010c03585c103c6001c8d780a2809703fc715404381ca18f41ad825f0586087c0008047003a08dc012804306e601f40548198808f17442eb84fa8087039400e803a8083039401ec297000d00ee10f8025066a09ec0b890ae805b09f471d402ba3be00f40ac40298cba0a5c060402784be197c346401d80b62c0c0ac401b80d601ba00cc0191c72122471a40199d2238bc3718e8c802b) (q (ReplayFast.packedGroup 5 0x662000c0170006031c0c18535000e000400280ed00521cfc005800923de0cac0b98151034e0bb2005c017000a000406380ed00521cfc067818314da1b04886802e8013005c0678183112e21840ba8447113622cc063802900d6002409a83bd0042054c42d4009802e19c40a186c1078e00ba002c0170002033c0c180c700060d441aa8149000a105c7f7903f0f6a00bc0208a6d00d61de2002c0170002033c25f8007030614d42f180c7000607bc0bd85ad0d86225444b8899113620f4439886110d622cc26f8f9f044a00142028431028e00bc91888a30dce1ba402b8671006200b40a84005802e031c0c185350bc61b0c00080cf112a21cc1aa83510292000c3d487a30d821e4485b80f5108a006a000c017030614d42f180c7000605ec20d800100121b0400584170b5a1b0c44c889b10d622cc7cf8225000a1ba40118105013203c411c80e102b1001600b8183018e14d42f1800b082e1b0c44c886b112a20f401480ed02f61cec00486cb0d8e000400184050f3e1e7417481730b4e0dfc12982a5000a0b140a880551e59002e00080070006002c0d385c1242a10ac422400b802e1cfc00486cb0d820004001841b030614d406381510b5e43fc44d88b308563dec0768143055619c40c380d9045607f42c981b10c9a04e2004c00112d6000a002d37d0005000600381830006000420d810b020a045c08880c70d8214340b081a700120e4c005873f242a00142ac8091032a02d4095400b802e14d42f180c7082e00a436180ed1136007c45986710dd5002600b85e31dee16ac44d82ab116603b41238131082d0006001841b021604140038183001a002400081610a2a175c00585c12429002e00b85e3033a105a004c003000e042c0c1817b001240fc005400d8b3e07d43d4400b802e031c20b85ad0a6a178c361889910d63e7c1128161005600b2004c017018e03b40068028800f03dc001c3c5000605ec00380cf05c2005c0c185e3018e3bdc44c88650b5614d4235859d028206641308417032e089433b8096800f005c0c18535018e11ac2ce8141034613f40cc8261082e065c1128007145e40fc0b986c10aa2168c2c283e4800f005c0c1853501da0adc03681810cee001a001c0170282031c0c18535009e06641e2800301da28bc4728173028e47bc44a8873257604c40674003802e1cfc0c185e3018e05ec3be8033028e101c0018ef7112a21cc95d80cf00120dfc1c381730aaa0bb40d281a90016022418c400b838e009408084cb01a6036c3f685dc8013005c090800902e6006400981df0202132c43c8449001617741798c6e8007031c3be85c1030207240e98f430352) (ReplayFast.packedGroup 2 0xa05040018183018e00041048151006a005c0d585e30416065c0ea8225030e4292002c84f0001000e0008015000210b400180ed1ef600d2001c017018e00a40f781830002000c0678b050001000e00b80c709fa0f14001800f004e03d4008400383aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30452 : (runProg 6 (evenMask 217) (s30452,get4 s30452 0) p30452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [40, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h32 h56 h78 h81 h88 h92 h93 h112 h118 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s30452 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3464,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z778 16),Z4994,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1558,(R Z6354 u88 88),Z1558,Z1558⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7592 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z174,Z3712,Z174,Z174⟩,⟨Z1002,(R Z5159 u78 78),Z1002,Z1002⟩,⟨Z1837,Z6710,Z1837,Z1837⟩,⟨Z2664,Z7788,Z2664,Z2664⟩⟩,⟨⟨Z330,(R Z4140 u78 78),Z330,Z330⟩,⟨Z1188,Z5415,Z1188,Z1188⟩,⟨Z2017,(R Z6973 u88 88),Z2017,Z2017⟩,Z2960⟩,⟨⟨Z484,(R Z4800 u22 22),Z484,Z484⟩,⟨(R Z1355 u92 92),(R Z5854 u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2211 43),Z7406,(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3171⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3524,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z905 u22 22),Z5030,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u93 Z1609 93),Z6422,(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u113 Z2509 113),(R (R Z7651 u88 88) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z190,Z3765,Z190,Z190⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5220 u22 22),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1875,Z6787,Z1875,Z1875⟩,(R u113 Z2719 113)⟩,⟨⟨Z349,Z4244,Z349,Z349⟩,⟨(R (R Z1222 u22 22) u32 32),(R Z5506 u22 22),(R (R Z1222 u22 22) u32 32),(R (R Z1222 u22 22) u32 32)⟩,⟨Z2050,Z7098,Z2050,Z2050⟩,Z2986⟩,⟨⟨(R u43 Z522 43),(R Z4866 u32 32),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1403,Z6026,Z1403,Z1403⟩,⟨(R (R u107 Z2241 107) u111 111),Z7435,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3582,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z941,(R Z5074 u78 78),Z941,Z941⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6498,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),(R Z7690 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3854,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1127,(R Z5274 u32 32),Z1127,Z1127⟩,⟨(R u45 Z1898 45),(R Z6823 u88 88),(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2787⟩,⟨⟨Z366,(R Z4676 u112 112),Z366,Z366⟩,⟨Z1308,(R Z5609 u32 32),Z1308,Z1308⟩,⟨Z2079,Z7200,Z2079,Z2079⟩,(R u107 Z3033 107)⟩,⟨⟨(R u16 Z582 16),(R Z4918 u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1433,Z6126,Z1433,Z1433⟩,⟨(R u107 Z2278 107),Z7460,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3641,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z985 u81 81),(R Z5109 u78 78),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1778,Z6570,Z1778,Z1778⟩,⟨(R u113 Z2604 113),(R Z7752 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z285,Z3976,Z285,Z285⟩,⟨Z1155,Z5328,Z1155,Z1155⟩,⟨(R Z1969 u54 54),Z6871,(R Z1969 u54 54),(R Z1969 u54 54)⟩,(R u56 Z2858 56)⟩,⟨⟨(R u1 Z414 1),(R (R Z4753 u22 22) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1324,(R Z5755 u32 32),Z1324,Z1324⟩,⟨Z2175,(R Z7251 u92 92),Z2175,Z2175⟩,Z3078⟩,⟨⟨(R u16 Z674 16),(R Z4960 u22 22),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R (R u93 Z1516 93) u125 125),Z6222,(R (R u93 Z1516 93) u125 125),(R (R u93 Z1516 93) u125 125)⟩,⟨(R u45 Z2330 45),(R Z7526 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3493,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u16 Z784 16),Z5000,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1593 u29 29) u32 32),Z6370,(R (R Z1593 u29 29) u32 32),(R (R Z1593 u29 29) u32 32)⟩,⟨(R u49 Z2491 49),Z7599,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z178,Z3718,Z178,Z178⟩,⟨Z1006,(R Z5180 u78 78),Z1006,Z1006⟩,⟨Z1849,Z6723,Z1849,Z1849⟩,⟨Z2674,Z7796,Z2674,Z2674⟩⟩,⟨⟨Z334,(R Z4180 u78 78),Z334,Z334⟩,⟨Z1192,(R Z5428 u22 22),Z1192,Z1192⟩,⟨Z2025,Z6990,Z2025,Z2025⟩,Z2970⟩,⟨⟨Z495,(R (R Z4808 u22 22) u112 112),Z495,Z495⟩,⟨(R Z1359 u92 92),(R Z5907 u88 88),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2223 43),Z7412,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3182 u54 54)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z920,(R Z5042 u112 112),Z920,Z920⟩,⟨(R u127 (R u93 Z1613 93) 127),Z6442,(R u127 (R u93 Z1613 93) 127),(R u127 (R u93 Z1613 93) 127)⟩,⟨(R u113 Z2515 113),(R Z7657 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z194,Z3793,Z194,Z194⟩,⟨(R Z1065 u22 22),Z5241,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1879,(R Z6794 u88 88),Z1879,Z1879⟩,(R u118 Z2769 118)⟩,⟨⟨Z353,(R Z4384 u32 32),Z353,Z353⟩,⟨Z1278,(R Z5543 u32 32),Z1278,Z1278⟩,⟨Z2054,(R Z7112 u88 88),Z2054,Z2054⟩,Z2990⟩,⟨⟨(R u107 Z547 107),(R Z4889 u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1409 u92 92),(R Z6054 u88 88),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2246 43),Z7442,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3602,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z960,(R Z5082 u78 78),Z960,Z960⟩,⟨Z1742,Z6514,Z1742,Z1742⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z7696 u92 92),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z258,Z3861,Z258,Z258⟩,⟨Z1138,Z5286,Z1138,Z1138⟩,⟨(R u109 Z1925 109),(R Z6839 u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u127 Z2828 127)⟩,⟨⟨(R u16 Z371 16),(R Z4733 u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1312,(R Z5615 u32 32),Z1312,Z1312⟩,⟨(R (R Z2099 u112 112) u120 120),Z7209,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4931,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1439 u32 32),Z6158,(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R u45 Z2306 45),Z7481,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3671,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z990,(R Z5124 u78 78),Z990,Z990⟩,⟨Z1782,Z6590,Z1782,Z1782⟩,⟨(R u113 Z2614 113),(R Z7761 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4052 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1159,Z5349,Z1159,Z1159⟩,⟨(R u118 Z1979 118),Z6883,(R u118 Z1979 118),(R u118 Z1979 118)⟩,(R u56 (R Z2864 u54 54) 56)⟩,⟨⟨(R u65 Z434 65),(R Z4762 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1330,(R Z5762 u32 32),Z1330,Z1330⟩,⟨Z2179,Z7260,Z2179,Z2179⟩,Z3089⟩,⟨⟨(R u16 Z685 16),Z4966,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1538,Z6298,Z1538,Z1538⟩,⟨(R u45 Z2334 45),Z7532,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 Z792 16),(R Z5015 u32 32),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1600 93),Z6390,(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u49 Z2496 49),Z7622,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z182,Z3737,Z182,Z182⟩,⟨Z1018,(R Z5198 u32 32),Z1018,Z1018⟩,⟨Z1858,Z6740,Z1858,Z1858⟩,⟨(R Z2679 u120 120),Z7824,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z341,Z4200,Z341,Z341⟩,⟨(R Z1196 u88 88),(R (R Z5449 u22 22) u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2038,Z7003,Z2038,Z2038⟩,Z2975⟩,⟨⟨Z505,Z4824,Z505,Z505⟩,⟨Z1365,(R Z5982 u88 88),Z1365,Z1365⟩,⟨(R u107 Z2229 107),(R Z7423 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u118 Z3198 118)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3553,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z924,Z5054,Z924,Z924⟩,⟨(R u127 Z1618 127),(R Z6458 u88 88),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u49 Z2524 49),(R Z7672 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3828,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1071,(R Z5248 u32 32),Z1071,Z1071⟩,⟨Z1884,Z6801,Z1884,Z1884⟩,(R u118 Z2779 118)⟩,⟨⟨Z357,(R Z4560 u32 32),Z357,Z357⟩,⟨(R u93 Z1286 93),(R Z5549 u32 32),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2060,Z7142,Z2060,Z2060⟩,Z2994⟩,⟨⟨(R u107 Z556 107),(R Z4904 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1416,Z6082,Z1416,Z1416⟩,⟨(R u43 Z2250 43),(R Z7447 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u56 Z3278 56)⟩⟩,⟨⟨⟨Z88,Z3608,Z88,Z88⟩,⟨Z970,(R (R Z5090 u22 22) u78 78),Z970,Z970⟩,⟨Z1756,(R Z6534 u92 92),Z1756,Z1756⟩,⟨Z2575,Z7716,Z2575,Z2575⟩⟩,⟨⟨Z269,Z3866,Z269,Z269⟩,⟨(R Z1142 u88 88),(R Z5304 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,(R Z6846 u92 92),Z1943,Z1943⟩,(R Z2836 u120 120)⟩,⟨⟨Z383,Z4739,Z383,Z383⟩,⟨Z1316,(R Z5645 u112 112),Z1316,Z1316⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7228 u88 88) u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3063⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4937 u22 22),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u93 Z1497 93),(R Z6186 u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),(R (R Z7502 u88 88) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3352⟩⟩,⟨⟨⟨Z161,Z3677,Z161,Z161⟩,⟨Z994,(R (R Z5148 u32 32) u78 78),Z994,Z994⟩,⟨(R u43 Z1793 43),Z6610,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2628,(R Z7768 u92 92),Z2628,Z2628⟩⟩,⟨⟨(R Z298 u78 78),(R Z4084 u32 32),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1164,(R Z5376 u32 32),Z1164,Z1164⟩,⟨(R u118 Z1983 118),Z6893,(R u118 Z1983 118),(R u118 Z1983 118)⟩,(R u49 Z2902 49)⟩,⟨⟨Z455,Z4772,Z455,Z455⟩,⟨Z1341,(R (R Z5774 u32 32) u112 112),Z1341,Z1341⟩,⟨Z2199,Z7285,Z2199,Z2199⟩,Z3099⟩,⟨⟨Z750,Z4982,Z750,Z750⟩,⟨(R (R Z1545 u22 22) u32 32),Z6318,(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,⟨(R u45 Z2338 45),Z7537,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5022,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u127 Z1605 127),Z6406,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u49 Z2505 49),(R (R Z7643 u88 88) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z186,Z3760,Z186,Z186⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5212 u22 22) u32 32),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1864,(R Z6781 u88 88),Z1864,Z1864⟩,⟨(R u49 Z2700 49),Z7841,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z345,Z4220,Z345,Z345⟩,⟨Z1207,(R (R Z5494 u22 22) u112 112),Z1207,Z1207⟩,⟨(R Z2046 u111 111),Z7036,(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2982⟩,⟨⟨Z509,(R Z4860 u32 32),Z509,Z509⟩,⟨Z1385,Z5998,Z1385,Z1385⟩,⟨(R u107 Z2234 107),(R Z7429 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3207 u125 125)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3560,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z932 u81 81),(R Z5067 u78 78),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z6482 u88 88),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),(R Z7679 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3842,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u93 Z1082 93),(R Z5269 u32 32),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1888,Z6812,Z1888,Z1888⟩,(R (R u118 Z2783 118) u120 120)⟩,⟨⟨(R u16 Z361 16),(R (R Z4572 u32 32) u112 112),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u93 Z1293 93),Z5584,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2066 56),(R Z7192 u92 92),(R u56 Z2066 56),(R u56 Z2066 56)⟩,Z2998⟩,⟨⟨Z565,(R (R Z4911 u32 32) u78 78),Z565,Z565⟩,⟨Z1423,Z6102,Z1423,Z1423⟩,⟨(R u107 Z2271 107),(R Z7452 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u127 Z3297 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z981,(R (R (R Z5097 u22 22) u78 78) u112 112),Z981,Z981⟩,⟨Z1772,(R Z6550 u92 92),Z1772,Z1772⟩,⟨(R u49 Z2587 49),(R Z7736 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3875,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1151,(R Z5321 u22 22),Z1151,Z1151⟩,⟨(R Z1964 u54 54),Z6855,(R Z1964 u54 54),(R Z1964 u54 54)⟩,(R u56 Z2848 56)⟩,⟨⟨(R Z402 u88 88),Z4748,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1320,(R Z5693 u112 112),Z1320,Z1320⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7242,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3074⟩,⟨⟨(R u109 Z659 109),Z4949,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1506 93),Z6202,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2324 109),(R Z7511 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3373⟩⟩,⟨⟨⟨Z166,Z3686,Z166,Z166⟩,⟨Z998,(R (R (R Z5152 u32 32) u78 78) u112 112),Z998,Z998⟩,⟨(R u107 Z1827 107),Z6666,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2648,Z7781,Z2648,Z2648⟩⟩,⟨⟨Z321,Z4112,Z321,Z321⟩,⟨Z1173,(R Z5385 u112 112),Z1173,Z1173⟩,⟨(R u118 Z1989 118),(R Z6936 u92 92),(R u118 Z1989 118),(R u118 Z1989 118)⟩,(R Z2942 u125 125)⟩,⟨⟨Z475,Z4781,Z475,Z475⟩,⟨Z1351,(R (R Z5781 u32 32) u112 112),Z1351,Z1351⟩,⟨Z2203,Z7400,Z2203,Z2203⟩,(R Z3103 u92 92)⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z4986 u112 112),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1550 93),Z6338,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u109 Z2363 109),(R Z7569 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 Z779 16),Z4995,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R Z1571 u78 78),Z6358,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u16 Z2455 16),(R Z7595 u92 92),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z175,Z3713,Z175,Z175⟩,⟨Z1003,(R Z5166 u78 78),Z1003,Z1003⟩,⟨Z1840,Z6713,Z1840,Z1840⟩,⟨Z2668,Z7789,Z2668,Z2668⟩⟩,⟨⟨Z331,(R (R Z4152 u32 32) u78 78),Z331,Z331⟩,⟨Z1189,(R Z5418 u22 22),Z1189,Z1189⟩,⟨Z2018,(R Z6974 u88 88),Z2018,Z2018⟩,Z2962⟩,⟨⟨Z485,(R Z4801 u22 22),Z485,Z485⟩,⟨(R Z1356 u92 92),(R Z5855 u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2212 43),Z7408,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3177⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3525,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z906 u22 22),Z5033,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u93 Z1610 93),Z6426,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2511 113),(R Z7653 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z191,Z3769,Z191,Z191⟩,⟨Z1042,(R Z5225 u32 32),Z1042,Z1042⟩,⟨Z1876,Z6788,Z1876,Z1876⟩,(R u113 Z2720 113)⟩,⟨⟨Z350,Z4248,Z350,Z350⟩,⟨Z1254,(R Z5511 u32 32),Z1254,Z1254⟩,⟨Z2051,(R (R Z7108 u88 88) u92 92),Z2051,Z2051⟩,Z2987⟩,⟨⟨(R u43 Z531 43),Z4868,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1404,Z6034,Z1404,Z1404⟩,⟨(R u43 Z2243 43),Z7437,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3585,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z957,(R Z5075 u78 78),Z957,Z957⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6502,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7691 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z244,Z3858,Z244,Z244⟩,⟨(R u118 Z1128 118),(R Z5275 u32 32),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u45 Z1899 45),(R Z6824 u88 88),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u56 Z2794 56)⟩,⟨⟨(R u16 Z367 16),(R Z4700 u112 112),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1309,(R Z5611 u32 32),Z1309,Z1309⟩,⟨Z2082,Z7201,Z2082,Z2082⟩,(R u107 Z3035 107)⟩,⟨⟨Z589,(R Z4922 u22 22),Z589,Z589⟩,⟨(R Z1434 u32 32),(R Z6130 u92 92),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u45 Z2297 45),Z7474,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3653,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z986 u81 81),(R Z5115 u78 78),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1779,Z6574,Z1779,Z1779⟩,⟨(R u113 Z2605 113),(R Z7754 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z286,(R Z3980 u78 78),Z286,Z286⟩,⟨Z1156,(R Z5330 u32 32),Z1156,Z1156⟩,⟨Z1970,Z6872,Z1970,Z1970⟩,(R u56 Z2859 56)⟩,⟨⟨(R u1 Z420 1),(R (R Z4758 u32 32) u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1325,(R (R Z5756 u32 32) u112 112),Z1325,Z1325⟩,⟨Z2176,(R Z7255 u92 92),Z2176,Z2176⟩,Z3079⟩,⟨⟨Z679,(R (R Z4961 u22 22) u112 112),Z679,Z679⟩,⟨(R (R u93 Z1517 93) u125 125),Z6226,(R (R u93 Z1517 93) u125 125),(R (R u93 Z1517 93) u125 125)⟩,⟨(R u45 Z2331 45),(R Z7528 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3495,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u16 Z786 16),(R Z5012 u32 32),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R (R Z1594 u29 29) u32 32) u63 63),Z6374,(R (R (R Z1594 u29 29) u32 32) u63 63),(R (R (R Z1594 u29 29) u32 32) u63 63)⟩,⟨(R u49 Z2492 49),Z7602,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z179,Z3719,Z179,Z179⟩,⟨Z1007,(R Z5181 u78 78),Z1007,Z1007⟩,⟨Z1850,Z6725,Z1850,Z1850⟩,⟨(R Z2675 u120 120),Z7807,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z335,(R Z4184 u78 78),Z335,Z335⟩,⟨Z1193,(R Z5431 u22 22),Z1193,Z1193⟩,⟨Z2026,(R Z6995 u92 92),Z2026,Z2026⟩,Z2971⟩,⟨⟨Z499,(R Z4816 u32 32),Z499,Z499⟩,⟨Z1360,Z5962,Z1360,Z1360⟩,⟨(R u43 Z2225 43),(R Z7413 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3184 u54 54)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3546,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z921,Z5044,Z921,Z921⟩,⟨(R u127 (R u93 Z1614 93) 127),Z6446,(R u127 (R u93 Z1614 93) 127),(R u127 (R u93 Z1614 93) 127)⟩,⟨(R u113 Z2516 113),(R Z7658 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3823,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1067 u22 22) u29 29),(R Z5242 u112 112),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1880,(R Z6796 u92 92),Z1880,Z1880⟩,(R u118 Z2770 118)⟩,⟨⟨Z354,(R Z4404 u112 112),Z354,Z354⟩,⟨(R Z1279 u29 29),(R Z5545 u32 32),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u56 Z2055 56),(R Z7131 u92 92),(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z2991⟩,⟨⟨(R u107 Z548 107),(R Z4895 u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1410 u92 92),(R Z6062 u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2247 43),Z7443,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3603,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z967,(R Z5085 u78 78),Z967,Z967⟩,⟨Z1753,Z6522,Z1753,Z1753⟩,⟨(R u113 Z2556 113),Z7703,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z262,Z3862,Z262,Z262⟩,⟨(R u118 Z1139 118),(R Z5298 u112 112),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u109 Z1931 109),(R Z6842 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u127 Z2830 127)⟩,⟨⟨Z372,Z4734,Z372,Z372⟩,⟨Z1313,(R Z5638 u112 112),Z1313,Z1313⟩,⟨(R (R Z2100 u112 112) u120 120),Z7213,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R Z613 u80 80),(R Z4932 u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1493 93),Z6174,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2309 45),Z7486,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3337⟩⟩,⟨⟨⟨Z139,Z3672,Z139,Z139⟩,⟨Z991,(R (R Z5128 u32 32) u78 78),Z991,Z991⟩,⟨Z1784,Z6594,Z1784,Z1784⟩,⟨(R u113 Z2616 113),(R Z7762 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4056,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1160,(R Z5353 u32 32),Z1160,Z1160⟩,⟨Z1980,(R Z6889 u88 88),Z1980,Z1980⟩,(R u56 Z2865 56)⟩,⟨⟨(R u65 Z437 65),(R (R Z4763 u78 78) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1338,(R (R Z5763 u32 32) u112 112),Z1338,Z1338⟩,⟨Z2195,Z7263,Z2195,Z2195⟩,Z3090⟩,⟨⟨Z688,(R Z4969 u32 32),Z688,Z688⟩,⟨(R (R (R Z1540 u22 22) u29 29) u32 32),Z6306,(R (R (R Z1540 u22 22) u29 29) u32 32),(R (R (R Z1540 u22 22) u29 29) u32 32)⟩,⟨(R u45 Z2335 45),Z7533,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u16 Z795 16),(R (R Z5016 u32 32) u112 112),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1601 93),Z6394,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2497 49),Z7631,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z183,Z3756,Z183,Z183⟩,⟨Z1019,Z5205,Z1019,Z1019⟩,⟨Z1859,Z6742,Z1859,Z1859⟩,⟨(R Z2680 u120 120),Z7825,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z342,Z4204,Z342,Z342⟩,⟨(R Z1197 u88 88),(R Z5451 u22 22),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2041,Z7004,Z2041,Z2041⟩,Z2976⟩,⟨⟨(R Z506 u78 78),(R Z4828 u32 32),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1371,Z5986,Z1371,Z1371⟩,⟨(R u107 Z2230 107),(R (R Z7424 u88 88) u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u118 Z3199 118)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3555,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,(R (R Z5058 u22 22) u78 78),Z926,Z926⟩,⟨Z1655,(R Z6466 u88 88),Z1655,Z1655⟩,⟨(R u49 Z2525 49),(R Z7673 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3829,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1072,Z5252,Z1072,Z1072⟩,⟨Z1885,Z6803,Z1885,Z1885⟩,(R u118 Z2780 118)⟩,⟨⟨(R u16 Z358 16),(R Z4564 u32 32),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u93 Z1287 93),(R Z5572 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2061 56),Z7144,(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z2995⟩,⟨⟨(R u107 Z557 107),(R Z4905 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1417,Z6090,Z1417,Z1417⟩,⟨(R u43 Z2251 43),(R Z7448 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u56 Z3281 56)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z971,(R (R (R Z5092 u22 22) u32 32) u78 78),Z971,Z971⟩,⟨Z1768,(R Z6538 u92 92),Z1768,Z1768⟩,⟨(R u49 Z2576 49),Z7726,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3868,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1148,Z5310,Z1148,Z1148⟩,⟨Z1950,(R Z6847 u92 92),Z1950,Z1950⟩,(R u56 Z2845 56)⟩,⟨⟨Z386,(R Z4741 u32 32),Z386,Z386⟩,⟨Z1317,(R (R Z5667 u32 32) u112 112),Z1317,Z1317⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7229 u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3065⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4939,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1498 93),Z6190,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2315 109),(R Z7503 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3353⟩⟩,⟨⟨⟨Z162,Z3680,Z162,Z162⟩,⟨Z995,(R (R Z5149 u32 32) u78 78),Z995,Z995⟩,⟨(R u107 Z1815 107),Z6634,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2645 56),Z7773,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R Z299 u78 78),Z4096,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1166,(R (R Z5377 u32 32) u112 112),Z1166,Z1166⟩,⟨(R u118 Z1985 118),Z6895,(R u118 Z1985 118),(R u118 Z1985 118)⟩,(R u113 Z2921 113)⟩,⟨⟨Z459,(R Z4774 u32 32),Z459,Z459⟩,⟨Z1342,(R Z5776 u32 32),Z1342,Z1342⟩,⟨Z2200,Z7286,Z2200,Z2200⟩,(R Z3100 u92 92)⟩,⟨⟨Z764,Z4983,Z764,Z764⟩,⟨(R u93 Z1546 93),Z6322,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u45 Z2339 45),Z7538,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5026,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1606,(R Z6410 u92 92),Z1606,Z1606⟩,⟨(R u113 Z2506 113),(R (R Z7646 u88 88) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z187,Z3761,Z187,Z187⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5216 u22 22),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1866,Z6782,Z1866,Z1866⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7842,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z346,Z4228,Z346,Z346⟩,⟨(R u56 Z1208 56),(R Z5496 u22 22),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2047 u111 111),Z7071,(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2983⟩,⟨⟨(R Z510 u78 78),(R Z4862 u32 32),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1386,Z6006,Z1386,Z1386⟩,⟨(R u107 Z2238 107),(R Z7432 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u127 Z3244 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3564,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z933 u81 81),(R (R Z5068 u78 78) u112 112),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R Z6486 u88 88),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2532 49),(R Z7681 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3845,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1083 93),(R Z5270 u32 32),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1889,(R (R Z6819 u88 88) u92 92),Z1889,Z1889⟩,(R (R u118 Z2784 118) u120 120)⟩,⟨⟨Z363,(R Z4580 u32 32),Z363,Z363⟩,⟨(R u93 Z1299 93),(R Z5588 u32 32),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 Z2068 56),Z7193,(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u16 Z576 16),(R Z4912 u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1427,Z6110,Z1427,Z1427⟩,⟨(R u107 Z2272 107),Z7455,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3635,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z982,(R (R Z5099 u22 22) u78 78),Z982,Z982⟩,⟨Z1773,(R Z6558 u92 92),Z1773,Z1773⟩,⟨(R u49 Z2588 49),(R Z7739 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z276,Z3876,Z276,Z276⟩,⟨Z1152,(R (R Z5322 u22 22) u112 112),Z1152,Z1152⟩,⟨Z1965,Z6857,Z1965,Z1965⟩,(R u56 Z2849 56)⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4749,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1321,(R Z5699 u112 112),Z1321,Z1321⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7246,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3075⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4953 u22 22),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1509 93),Z6206,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2326 109),(R Z7512 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3375⟩⟩,⟨⟨⟨Z167,Z3707,Z167,Z167⟩,⟨Z999,(R (R Z5154 u32 32) u78 78),Z999,Z999⟩,⟨(R u107 Z1828 107),Z6678,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2652,Z7782,Z2652,Z2652⟩⟩,⟨⟨Z323,(R Z4124 u78 78),Z323,Z323⟩,⟨Z1185,Z5405,Z1185,Z1185⟩,⟨Z1991,Z6944,Z1991,Z1991⟩,Z2946⟩,⟨⟨Z478,Z4782,Z478,Z478⟩,⟨Z1352,(R Z5786 u32 32),Z1352,Z1352⟩,⟨Z2204,(R Z7401 u92 92),Z2204,Z2204⟩,(R Z3104 u92 92)⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4988,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1552 93),Z6342,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z7577 u88 88),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3489,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u16 Z781 16),Z4996,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1572,(R Z6362 u92 92),Z1572,Z1572⟩,⟨Z2456,Z7597,Z2456,Z2456⟩⟩,⟨⟨Z176,Z3715,Z176,Z176⟩,⟨Z1004,(R Z5172 u78 78),Z1004,Z1004⟩,⟨Z1841,(R Z6719 u88 88),Z1841,Z1841⟩,⟨Z2669,Z7790,Z2669,Z2669⟩⟩,⟨⟨Z332,(R Z4164 u78 78),Z332,Z332⟩,⟨Z1190,(R Z5419 u22 22),Z1190,Z1190⟩,⟨Z2020,(R Z6976 u88 88),Z2020,Z2020⟩,Z2965⟩,⟨⟨Z488,(R (R Z4803 u22 22) u32 32),Z488,Z488⟩,⟨(R Z1357 u92 92),Z5860,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2213 43),Z7409,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3180 u54 54)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3536,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z907,Z5039,Z907,Z907⟩,⟨(R u127 (R u93 Z1611 93) 127),Z6430,(R u127 (R u93 Z1611 93) 127),(R u127 (R u93 Z1611 93) 127)⟩,⟨(R u113 Z2512 113),(R Z7654 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z192,Z3773,Z192,Z192⟩,⟨(R (R Z1063 u22 22) u29 29),Z5235,(R (R Z1063 u22 22) u29 29),(R (R Z1063 u22 22) u29 29)⟩,⟨Z1877,Z6790,Z1877,Z1877⟩,(R u113 Z2726 113)⟩,⟨⟨Z351,(R (R Z4332 u22 22) u32 32),Z351,Z351⟩,⟨(R Z1275 u29 29),(R Z5522 u32 32),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u56 Z2052 56),(R Z7109 u88 88),(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z2988⟩,⟨⟨(R u107 Z542 107),Z4869,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1407 u92 92),Z6046,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2244 43),Z7438,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3598,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z958,(R Z5076 u78 78),Z958,Z958⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6506,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7694 u92 92),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z247,Z3859,Z247,Z247⟩,⟨(R u118 Z1130 118),Z5279,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u109 Z1918 109),(R Z6828 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u56 Z2797 56)⟩,⟨⟨Z369,(R Z4704 u112 112),Z369,Z369⟩,⟨Z1310,(R (R Z5612 u32 32) u112 112),Z1310,Z1310⟩,⟨Z2088,(R Z7205 u92 92),Z2088,Z2088⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨Z593,Z4924,Z593,Z593⟩,⟨(R Z1435 u32 32),Z6134,(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u45 Z2299 45),Z7477,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3654,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z988 u81 81),(R (R Z5117 u32 32) u78 78),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1780,Z6578,Z1780,Z1780⟩,⟨(R u113 Z2612 113),(R Z7758 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z289,Z3984,Z289,Z289⟩,⟨Z1157,(R Z5342 u32 32),Z1157,Z1157⟩,⟨(R u118 Z1972 118),Z6873,(R u118 Z1972 118),(R u118 Z1972 118)⟩,(R u56 Z2860 56)⟩,⟨⟨(R u1 Z423 1),(R Z4759 u78 78),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1326,(R Z5758 u32 32),Z1326,Z1326⟩,⟨Z2177,(R Z7256 u92 92),Z2177,Z2177⟩,Z3080⟩,⟨⟨(R u16 Z682 16),(R Z4963 u22 22),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R (R u93 Z1518 93) u125 125),Z6230,(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,⟨(R u45 Z2332 45),(R Z7529 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3496,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u16 Z788 16),(R Z5013 u32 32),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R (R Z1598 u29 29) u63 63),Z6378,(R (R Z1598 u29 29) u63 63),(R (R Z1598 u29 29) u63 63)⟩,⟨(R u49 Z2494 49),Z7603,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z180,Z3721,Z180,Z180⟩,⟨Z1008,(R (R Z5184 u78 78) u112 112),Z1008,Z1008⟩,⟨Z1853,(R Z6736 u88 88),Z1853,Z1853⟩,⟨(R Z2676 u120 120),Z7820,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z336,Z4192,Z336,Z336⟩,⟨Z1194,(R (R Z5433 u22 22) u32 32),Z1194,Z1194⟩,⟨Z2032,(R Z6996 u92 92),Z2032,Z2032⟩,Z2972⟩,⟨⟨Z500,(R Z4821 u112 112),Z500,Z500⟩,⟨Z1361,Z5974,Z1361,Z1361⟩,⟨(R u107 Z2226 107),Z7414,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u118 Z3195 118)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z922,Z5045,Z922,Z922⟩,⟨(R u127 Z1616 127),(R Z6450 u88 88),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R u113 Z2518 113),(R Z7659 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3826,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1068 u29 29),Z5244,(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1882,Z6797,Z1882,Z1882⟩,(R u118 Z2777 118)⟩,⟨⟨(R u16 Z355 16),(R Z4432 u32 32),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u93 Z1281 93),(R (R Z5546 u32 32) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2057 56),Z7138,(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z2992⟩,⟨⟨(R u107 Z551 107),(R Z4896 u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1411 u92 92),Z6066,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2248 43),(R Z7444 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u56 Z3275 56)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3604,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z968,(R (R Z5088 u22 22) u78 78),Z968,Z968⟩,⟨Z1754,Z6526,Z1754,Z1754⟩,⟨(R u113 Z2557 113),Z7704,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z265,Z3863,Z265,Z265⟩,⟨(R u118 Z1140 118),Z5300,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u109 Z1936 109),(R Z6843 u92 92),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u127 Z2831 127)⟩,⟨⟨(R u16 Z373 16),(R Z4736 u22 22),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1314,Z5640,Z1314,Z1314⟩,⟨(R (R Z2101 u112 112) u120 120),Z7218,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4934,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u93 Z1494 93),Z6178,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2311 45),Z7488,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3339⟩⟩,⟨⟨⟨Z141,Z3674,Z141,Z141⟩,⟨Z992,(R Z5132 u78 78),Z992,Z992⟩,⟨(R u43 Z1789 43),Z6598,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),(R Z7766 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z296,Z4068,Z296,Z296⟩,⟨Z1161,Z5360,Z1161,Z1161⟩,⟨(R u118 Z1981 118),(R Z6891 u92 92),(R u118 Z1981 118),(R u118 Z1981 118)⟩,(R u56 (R Z2866 u54 54) 56)⟩,⟨⟨(R u65 Z440 65),(R Z4769 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1339,(R Z5766 u32 32),Z1339,Z1339⟩,⟨Z2196,Z7264,Z2196,Z2196⟩,Z3092⟩,⟨⟨Z696,Z4979,Z696,Z696⟩,⟨(R (R (R Z1541 u22 22) u29 29) u32 32),(R Z6310 u92 92),(R (R (R Z1541 u22 22) u29 29) u32 32),(R (R (R Z1541 u22 22) u29 29) u32 32)⟩,⟨(R u45 Z2336 45),Z7534,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5018 u32 32),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u127 (R u93 Z1602 93) 127),Z6398,(R u127 (R u93 Z1602 93) 127),(R u127 (R u93 Z1602 93) 127)⟩,⟨(R u49 Z2499 49),(R (R Z7633 u88 88) u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z184,Z3758,Z184,Z184⟩,⟨Z1025,(R Z5209 u22 22),Z1025,Z1025⟩,⟨Z1862,Z6758,Z1862,Z1862⟩,⟨Z2681,Z7831,Z2681,Z2681⟩⟩,⟨⟨Z343,Z4208,Z343,Z343⟩,⟨(R Z1198 u88 88),(R (R (R Z5468 u22 22) u32 32) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2043 u111 111),Z7007,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2978⟩,⟨⟨(R Z507 u78 78),Z4846,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1383,(R Z5990 u92 92),Z1383,Z1383⟩,⟨(R u107 Z2232 107),(R Z7425 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u118 Z3201 118)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3557,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z927,(R Z5059 u78 78),Z927,Z927⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R Z6470 u88 88),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2526 49),(R Z7675 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1076 93),Z5255,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1886,Z6805,Z1886,Z1886⟩,(R (R u118 Z2781 118) u120 120)⟩,⟨⟨Z359,(R (R Z4569 u32 32) u112 112),Z359,Z359⟩,⟨Z1290,(R Z5578 u112 112),Z1290,Z1290⟩,⟨(R u56 Z2063 56),(R Z7190 u88 88),(R u56 Z2063 56),(R u56 Z2063 56)⟩,Z2996⟩,⟨⟨(R u107 Z558 107),(R (R Z4906 u22 22) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1421,Z6094,Z1421,Z1421⟩,⟨(R u43 Z2252 43),(R Z7450 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z979,(R (R Z5093 u22 22) u78 78),Z979,Z979⟩,⟨Z1770,(R Z6542 u92 92),Z1770,Z1770⟩,⟨(R u49 Z2579 49),Z7730,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3873,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1149,(R Z5313 u22 22),Z1149,Z1149⟩,⟨Z1956,Z6850,Z1956,Z1956⟩,(R u56 Z2846 56)⟩,⟨⟨Z392,Z4745,Z392,Z392⟩,⟨Z1318,(R Z5669 u32 32),Z1318,Z1318⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7238 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3067⟩,⟨⟨(R u45 Z622 45),(R Z4942 u32 32),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1503 93),(R Z6194 u92 92),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2317 109),(R Z7506 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3357⟩⟩,⟨⟨⟨Z163,Z3683,Z163,Z163⟩,⟨Z996,(R (R Z5150 u32 32) u78 78),Z996,Z996⟩,⟨(R u107 Z1818 107),Z6653,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u56 Z2646 56),Z7775,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z300,Z4100,Z300,Z300⟩,⟨Z1167,(R Z5379 u32 32),Z1167,Z1167⟩,⟨(R u118 Z1986 118),Z6916,(R u118 Z1986 118),(R u118 Z1986 118)⟩,(R u113 Z2928 113)⟩,⟨⟨Z471,Z4778,Z471,Z471⟩,⟨Z1343,(R Z5777 u32 32),Z1343,Z1343⟩,⟨Z2201,Z7292,Z2201,Z2201⟩,(R Z3101 u92 92)⟩,⟨⟨Z767,Z4984,Z767,Z767⟩,⟨(R u93 Z1547 93),Z6326,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2360 109),Z7552,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,Z5027,Z883,Z883⟩,⟨(R u127 Z1607 127),Z6414,(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨(R u113 Z2507 113),(R (R Z7647 u88 88) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z188,Z3762,Z188,Z188⟩,⟨(R Z1038 u88 88),(R (R Z5217 u22 22) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1867,(R Z6783 u92 92),Z1867,Z1867⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7847,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z347,Z4232,Z347,Z347⟩,⟨(R u56 Z1211 56),(R (R Z5500 u22 22) u112 112),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R Z2048 u111 111),Z7073,(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2984⟩,⟨⟨(R Z511 u78 78),(R (R Z4863 u32 32) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1397,Z6010,Z1397,Z1397⟩,⟨(R u107 Z2239 107),(R Z7433 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z934 u81 81),(R Z5070 u78 78),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R Z6490 u88 88),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7686 u88 88),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R u65 Z233 65),Z3847,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1091 u81 81),(R Z5271 u32 32),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1890,(R Z6820 u88 88),Z1890,Z1890⟩,(R u118 Z2785 118)⟩,⟨⟨(R u16 Z364 16),(R Z4604 u112 112),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1304 u81 81),(R Z5593 u112 112),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u56 Z2069 56),Z7196,(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u16 Z577 16),(R Z4915 u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1428,Z6114,Z1428,Z1428⟩,⟨(R u107 Z2276 107),Z7456,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3637,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z983 u81 81),(R (R Z5100 u22 22) u78 78),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1774,(R Z6562 u92 92),Z1774,Z1774⟩,⟨(R u113 Z2602 113),(R Z7740 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z277,Z3878,Z277,Z277⟩,⟨Z1153,(R Z5324 u22 22),Z1153,Z1153⟩,⟨(R Z1966 u54 54),Z6863,(R Z1966 u54 54),(R Z1966 u54 54)⟩,(R u56 Z2850 56)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4751 u78 78),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1322,(R Z5753 u32 32),Z1322,Z1322⟩,⟨Z2155,Z7247,Z2155,Z2155⟩,Z3076⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4954 u22 22),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R u93 Z1514 93) u125 125),Z6210,(R (R u93 Z1514 93) u125 125),(R (R u93 Z1514 93) u125 125)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z7522 u92 92),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,Z3376⟩⟩,⟨⟨⟨Z172,Z3708,Z172,Z172⟩,⟨Z1000,(R (R Z5155 u32 32) u78 78),Z1000,Z1000⟩,⟨(R u107 Z1830 107),Z6682,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2662,Z7784,Z2662,Z2662⟩⟩,⟨⟨Z328,(R (R Z4132 u22 22) u78 78),Z328,Z328⟩,⟨Z1186,(R Z5409 u112 112),Z1186,Z1186⟩,⟨Z1996,(R Z6947 u88 88),Z1996,Z1996⟩,Z2958⟩,⟨⟨Z480,(R Z4789 u32 32),Z480,Z480⟩,⟨Z1353,Z5789,Z1353,Z1353⟩,⟨Z2205,Z7402,Z2205,Z2205⟩,Z3158⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4989,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u93 Z1554 93),Z6346,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7578 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u16 Z782 16),Z4999,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1589,Z6366,Z1589,Z1589⟩,⟨(R u49 Z2490 49),Z7598,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z177,Z3716,Z177,Z177⟩,⟨Z1005,(R (R Z5178 u78 78) u112 112),Z1005,Z1005⟩,⟨Z1847,Z6722,Z1847,Z1847⟩,⟨Z2670,Z7795,Z2670,Z2670⟩⟩,⟨⟨Z333,(R (R Z4172 u78 78) u112 112),Z333,Z333⟩,⟨Z1191,(R (R Z5421 u22 22) u32 32),Z1191,Z1191⟩,⟨Z2021,(R Z6982 u92 92),Z2021,Z2021⟩,Z2968⟩,⟨⟨Z489,(R Z4806 u22 22),Z489,Z489⟩,⟨Z1358,Z5875,Z1358,Z1358⟩,⟨(R u43 Z2222 43),Z7410,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3181⟩⟩,⟨⟨⟨Z35,Z3540,Z35,Z35⟩,⟨(R Z908 u22 22),Z5040,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u93 Z1612 93),Z6438,(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u113 Z2513 113),(R Z7655 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z193,Z3774,Z193,Z193⟩,⟨(R (R Z1064 u22 22) u29 29),(R Z5237 u32 32),(R (R Z1064 u22 22) u29 29),(R (R Z1064 u22 22) u29 29)⟩,⟨Z1878,Z6792,Z1878,Z1878⟩,(R u118 Z2768 118)⟩,⟨⟨Z352,(R (R Z4352 u22 22) u112 112),Z352,Z352⟩,⟨(R Z1276 u29 29),(R Z5542 u32 32),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2053,(R Z7110 u88 88),Z2053,Z2053⟩,Z2989⟩,⟨⟨(R u107 Z545 107),Z4876,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1408 u92 92),Z6050,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2245 43),Z7441,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u127 (R Z3262 u111 111) 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3601,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z959,(R (R Z5078 u32 32) u78 78),Z959,Z959⟩,⟨Z1731,Z6510,Z1731,Z1731⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z7695 u92 92),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z256,Z3860,Z256,Z256⟩,⟨(R u118 Z1131 118),Z5283,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u109 Z1924 109),Z6833,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u127 Z2827 127)⟩,⟨⟨(R u16 Z370 16),Z4724,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1311,(R Z5614 u32 32),Z1311,Z1311⟩,⟨(R (R Z2096 u112 112) u120 120),Z7206,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,(R u107 Z3041 107)⟩,⟨⟨Z606,(R Z4927 u32 32),Z606,Z606⟩,⟨(R Z1438 u32 32),Z6138,(R Z1438 u32 32),(R Z1438 u32 32)⟩,⟨(R u45 Z2300 45),Z7478,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z989,(R Z5121 u78 78),Z989,Z989⟩,⟨Z1781,Z6582,Z1781,Z1781⟩,⟨(R u113 Z2613 113),(R Z7760 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z292,Z3996,Z292,Z292⟩,⟨Z1158,Z5346,Z1158,Z1158⟩,⟨(R u118 Z1975 118),Z6882,(R u118 Z1975 118),(R u118 Z1975 118)⟩,(R u56 (R Z2861 u54 54) 56)⟩,⟨⟨Z429,(R Z4760 u78 78),Z429,Z429⟩,⟨Z1327,(R Z5761 u32 32),Z1327,Z1327⟩,⟨Z2178,Z7258,Z2178,Z2178⟩,Z3083⟩,⟨⟨(R u16 Z683 16),(R Z4964 u22 22),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1519,Z6294,Z1519,Z1519⟩,⟨(R u45 Z2333 45),Z7531,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3410⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 Z790 16),(R Z5014 u32 32),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1599 93),Z6382,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u49 Z2495 49),Z7604,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z181,Z3722,Z181,Z181⟩,⟨Z1009,(R Z5193 u22 22),Z1009,Z1009⟩,⟨Z1856,Z6739,Z1856,Z1856⟩,⟨(R Z2677 u120 120),Z7822,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z340,(R Z4196 u22 22),Z340,Z340⟩,⟨(R Z1195 u88 88),(R (R Z5438 u22 22) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2034,(R Z6999 u92 92),Z2034,Z2034⟩,Z2973⟩,⟨⟨Z501,Z4823,Z501,Z501⟩,⟨Z1362,Z5978,Z1362,Z1362⟩,⟨(R u107 Z2228 107),Z7421,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3197⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3550,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z923,(R Z5048 u112 112),Z923,Z923⟩,⟨(R u127 Z1617 127),(R (R Z6454 u88 88) u92 92),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z7670 u88 88),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3827,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1070 93),Z5245,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1883,Z6800,Z1883,Z1883⟩,(R u118 Z2778 118)⟩,⟨⟨Z356,(R Z4496 u112 112),Z356,Z356⟩,⟨Z1284,(R Z5548 u32 32),Z1284,Z1284⟩,⟨(R u56 Z2059 56),Z7139,(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z2993⟩,⟨⟨(R u107 Z554 107),Z4901,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1415,Z6074,Z1415,Z1415⟩,⟨(R u43 Z2249 43),(R Z7446 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3276⟩⟩,⟨⟨⟨Z87,Z3606,Z87,Z87⟩,⟨Z969,(R (R Z5089 u22 22) u78 78),Z969,Z969⟩,⟨Z1755,Z6530,Z1755,Z1755⟩,⟨(R u113 Z2558 113),Z7713,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3864,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u118 Z1141 118),Z5301,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1939,(R Z6845 u92 92),Z1939,Z1939⟩,(R u127 Z2833 127)⟩,⟨⟨Z380,Z4738,Z380,Z380⟩,⟨Z1315,(R Z5644 u112 112),Z1315,Z1315⟩,⟨Z2102,(R Z7227 u88 88),Z2102,Z2102⟩,Z3052⟩,⟨⟨(R Z615 u92 92),Z4935,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1495 93),Z6182,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2312 45),Z7492,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3351⟩⟩,⟨⟨⟨Z149,Z3675,Z149,Z149⟩,⟨Z993,(R Z5135 u78 78),Z993,Z993⟩,⟨(R u43 Z1792 43),Z6602,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2626,(R Z7767 u92 92),Z2626,Z2626⟩⟩,⟨⟨(R Z297 u78 78),Z4072,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1163,(R Z5375 u32 32),Z1163,Z1163⟩,⟨Z1982,Z6892,Z1982,Z1982⟩,Z2893⟩,⟨⟨(R u65 Z446 65),Z4771,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1340,(R (R Z5769 u32 32) u112 112),Z1340,Z1340⟩,⟨Z2198,Z7270,Z2198,Z2198⟩,Z3095⟩,⟨⟨Z724,(R Z4981 u32 32),Z724,Z724⟩,⟨(R (R (R Z1543 u22 22) u29 29) u32 32),Z6314,(R (R (R Z1543 u22 22) u29 29) u32 32),(R (R (R Z1543 u22 22) u29 29) u32 32)⟩,⟨(R u45 Z2337 45),Z7536,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5019 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1603,(R Z6402 u88 88),Z1603,Z1603⟩,⟨(R u49 Z2502 49),(R Z7641 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z185,Z3759,Z185,Z185⟩,⟨Z1031,(R Z5210 u22 22),Z1031,Z1031⟩,⟨Z1863,Z6779,Z1863,Z1863⟩,⟨(R u49 Z2694 49),Z7836,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z344,(R Z4216 u32 32),Z344,Z344⟩,⟨(R Z1199 u88 88),(R (R Z5476 u22 22) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2044 u111 111),Z7008,(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2979⟩,⟨⟨(R Z508 u78 78),(R Z4859 u32 32),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1384,Z5994,Z1384,Z1384⟩,⟨(R u107 Z2233 107),(R Z7428 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u118 Z3202 118)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3559,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z931 u81 81),(R (R Z5063 u32 32) u78 78),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1673 u88 88) u92 92),(R Z6474 u88 88),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨(R u49 Z2530 49),(R Z7677 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3831,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),(R Z5268 u32 32),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1887,Z6809,Z1887,Z1887⟩,(R (R u118 Z2782 118) u120 120)⟩,⟨⟨Z360,(R (R Z4571 u32 32) u112 112),Z360,Z360⟩,⟨(R u93 Z1292 93),(R Z5579 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2065 56),Z7191,(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z2997⟩,⟨⟨Z559,(R Z4908 u78 78),Z559,Z559⟩,⟨Z1422,Z6098,Z1422,Z1422⟩,⟨(R u107 Z2270 107),(R Z7451 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z980,(R (R Z5096 u22 22) u78 78),Z980,Z980⟩,⟨Z1771,(R Z6546 u92 92),Z1771,Z1771⟩,⟨(R u49 Z2586 49),Z7732,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3874,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1150,(R (R Z5317 u22 22) u32 32),Z1150,Z1150⟩,⟨Z1961,Z6851,Z1961,Z1961⟩,(R u56 Z2847 56)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4746 u112 112),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1319,(R Z5670 u32 32),Z1319,Z1319⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7239,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3073⟩,⟨⟨(R u109 Z657 109),Z4946,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1504 93),Z6198,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2322 109),(R Z7507 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3372⟩⟩,⟨⟨⟨Z164,Z3684,Z164,Z164⟩,⟨Z997,(R (R Z5151 u32 32) u78 78),Z997,Z997⟩,⟨(R u107 Z1819 107),Z6654,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u56 Z2647 56),Z7776,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z320,(R Z4104 u112 112),Z320,Z320⟩,⟨Z1171,(R Z5380 u32 32),Z1171,Z1171⟩,⟨(R u118 Z1988 118),Z6935,(R u118 Z1988 118),(R u118 Z1988 118)⟩,(R u113 Z2934 113)⟩,⟨⟨Z472,(R Z4779 u112 112),Z472,Z472⟩,⟨Z1350,(R (R Z5780 u32 32) u112 112),Z1350,Z1350⟩,⟨Z2202,(R Z7399 u88 88),Z2202,Z2202⟩,(R Z3102 u92 92)⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4985,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1549 93),Z6330,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2361 109),Z7556,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3522,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z904 u22 22),Z5029,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u127 Z1608 127),Z6418,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2508 113),(R (R Z7650 u88 88) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z189,Z3763,Z189,Z189⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5219 u22 22),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1869,Z6784,Z1869,Z1869⟩,(R u118 (R u113 Z2714 113) 118)⟩,⟨⟨Z348,(R Z4236 u112 112),Z348,Z348⟩,⟨(R u56 Z1220 56),(R (R Z5501 u22 22) u112 112),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2049,Z7086,Z2049,Z2049⟩,Z2985⟩,⟨⟨Z512,(R Z4865 u32 32),Z512,Z512⟩,⟨Z1398,Z6018,Z1398,Z1398⟩,⟨(R u107 Z2240 107),(R Z7434 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3581,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z936,(R (R Z5073 u22 22) u78 78),Z936,Z936⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6494 u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2550 113),(R Z7688 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3849,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1126,(R (R Z5272 u32 32) u112 112),Z1126,Z1126⟩,⟨(R u45 Z1892 45),(R Z6821 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R u118 Z2786 118) u120 120)⟩,⟨⟨Z365,(R Z4656 u112 112),Z365,Z365⟩,⟨Z1307,(R Z5608 u32 32),Z1307,Z1307⟩,⟨Z2076,Z7197,Z2076,Z2076⟩,(R u127 (R u107 Z3031 107) 127)⟩,⟨⟨Z579,(R (R Z4916 u78 78) u112 112),Z579,Z579⟩,⟨Z1429,Z6118,Z1429,Z1429⟩,⟨(R u107 Z2277 107),Z7459,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z984 u81 81),(R (R Z5105 u32 32) u78 78),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1775,(R Z6566 u92 92),Z1775,Z1775⟩,⟨(R u113 Z2603 113),(R Z7746 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z283,Z3881,Z283,Z283⟩,⟨Z1154,Z5327,Z1154,Z1154⟩,⟨(R Z1967 u54 54),Z6869,(R Z1967 u54 54),(R Z1967 u54 54)⟩,(R u56 Z2857 56)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4752 u78 78),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1323,(R Z5754 u32 32),Z1323,Z1323⟩,⟨Z2169,(R Z7248 u92 92),Z2169,Z2169⟩,Z3077⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4956 u22 22) u32 32),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R u93 Z1515 93) u125 125),Z6214,(R (R u93 Z1515 93) u125 125),(R (R u93 Z1515 93) u125 125)⟩,⟨Z2329,(R Z7525 u92 92),Z2329,Z2329⟩,Z3378⟩⟩,⟨⟨⟨Z173,Z3710,Z173,Z173⟩,⟨Z1001,(R Z5157 u78 78),Z1001,Z1001⟩,⟨Z1833,Z6702,Z1833,Z1833⟩,⟨Z2663,Z7786,Z2663,Z2663⟩⟩,⟨⟨Z329,(R Z4136 u78 78),Z329,Z329⟩,⟨Z1187,(R Z5410 u112 112),Z1187,Z1187⟩,⟨Z2006,(R (R Z6972 u88 88) u92 92),Z2006,Z2006⟩,Z2959⟩,⟨⟨Z483,(R Z4799 u22 22),Z483,Z483⟩,⟨(R Z1354 u92 92),(R Z5823 u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2206,Z7405,Z2206,Z2206⟩,Z3165⟩,⟨⟨(R Z776 u111 111),(R Z4992 u32 32),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1556,Z6350,Z1556,Z1556⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7586,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3463⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30452 ok30452)
