import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s28869 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424585) (lf 57349) (lf 57349)) (node (lf 3020251147) (lf 123156845821996) (lf 3020251147) (lf 3020251147)) (node (lf 100344237589254090412032012) (lf 1004410480049553444) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846250155) (lf 6936723447322287325198) (lf 16846250155) (lf 16846250155))) (node (node (lf 84122371432583) (lf 3416479) (lf 84122371432583) (lf 84122371432583)) (node (lf 7449600015) (lf 1135020364117164072) (lf 7449600015) (lf 7449600015)) (node (lf 9003002018649834406036) (lf 1044951124375568440) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488510992432) (lf 1062946279820984368) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 44533509398537) (lf 954870336271843392) (lf 44533509398537) (lf 44533509398537)) (node (lf 66524816023593) (lf 9298239990318203011150) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956932425629850) (lf 738678308946083848) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496542763149099064) (lf 8781496945983028166692) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 221203) (lf 9371864802941729341456) (lf 221203) (lf 221203)) (node (lf 869299194305118384) (lf 1004396184921784334) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258149) (lf 765699906978791436) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 107763951239216) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3490133) (lf 1335435) (lf 1335435)) (node (lf 33538393350181) (lf 131954818023496) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695823) (lf 1004403883113906214) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 882793497827508244) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476770955) (lf 900827138058944536) (lf 11476770955) (lf 11476770955)) (node (lf 35737416605713) (lf 8855446056262632734764) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728663) (lf 1062965523153518652) (lf 1728663) (lf 1728663)) (node (lf 8255348851) (lf 882808891795603516) (lf 8255348851) (lf 8255348851))) (node (node (lf 792721505079378060) (lf 1135030264486920288) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 16845873323) (lf 1004396184519131144) (lf 16845873323) (lf 16845873323)) (node (lf 16980353237) (lf 90169080578056) (lf 16980353237) (lf 16980353237)) (node (lf 16980599027) (lf 792724799251415078) (lf 16980599027) (lf 16980599027))) (node (node (lf 123708011454609) (lf 136349643374616) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377247941) (lf 116009215361044) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 6936714439023520940044) (lf 15369543845) (lf 15369543845)) (node (lf 3375389) (lf 882808886426894396) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3211625) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125925) (lf 131955623329876) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412361) (lf 1071979318270083114) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 127553281785876) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743115) (lf 13826023502) (lf 95117487743115) (lf 95117487743115)) (node (lf 168228701880338) (lf 9371873836529263165504) (lf 168228701880338) (lf 168228701880338)) (node (lf 8120901705) (lf 127558314950736) (lf 8120901705) (lf 8120901705)) (node (lf 16712114419) (lf 1071984265401319528) (lf 16712114419) (lf 16712114419))) (node (node (lf 14295441557) (lf 112159850332176) (lf 14295441557) (lf 14295441557)) (node (lf 1548461) (lf 1098994316682887176) (lf 1548461) (lf 1548461)) (node (lf 123709958095064) (lf 8560081958509419560968) (lf 123709958095064) (lf 123709958095064)) (node (lf 139105067245805) (lf 6936804527508742930474) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10773348923201055662114) (lf 8265006119719660945432) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 57729796874309) (lf 14161182740) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 6936768482219049484300) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162411) (lf 8707908145663846449220) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3195253) (lf 11208351879) (lf 11208351879)) (node (lf 3288686607) (lf 918839882200645672) (lf 3288686607) (lf 3288686607)) (node (lf 101553901283135817486237712) (lf 1071979318672736304) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1080995317913796814) (lf 11141382182) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 79174434898054) (lf 16912769148) (lf 79174434898054) (lf 79174434898054)) (node (lf 134152767963284) (lf 8855446071655795523656) (lf 134152767963284) (lf 134152767963284)) (node (lf 1007643) (lf 15839518828) (lf 1007643) (lf 1007643)) (node (lf 8523800679) (lf 765702101975515172) (lf 8523800679) (lf 8523800679))) (node (node (lf 10330573028832560988168) (lf 7379562399781945344016) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738222010417) (lf 1004406080392364044) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876163) (lf 127552476479496) (lf 1876163) (lf 1876163)) (node (lf 1148553160883421374) (lf 127554758180906) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 26940786663433) (lf 11543085096) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044953874296242312) (lf 130856044986478) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9150666052579048063176) (lf 103363488743436) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3244349)))) (node (node (node (node (lf 548883) (lf 3457357) (lf 548883) (lf 548883)) (node (lf 1053936882281627786) (lf 139649520484396) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 112713566560397) (lf 1044957720103157796) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930637) (lf 8781442890692871716878) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 110511187435657) (lf 3539325) (lf 110511187435657) (lf 110511187435657)) (node (lf 1450033) (lf 1080987063388209192) (lf 1450033) (lf 1450033)) (node (lf 974937) (lf 1071972722139840568) (lf 974937) (lf 974937)) (node (lf 13577312604388730732592) (lf 101165807632434) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 79724190736521) (lf 1116999922857476160) (lf 79724190736521) (lf 79724190736521)) (node (lf 1581241) (lf 9298276037806919712880) (lf 1581241) (lf 1581241)) (node (lf 8389402717) (lf 87970057682952) (lf 8389402717) (lf 8389402717)) (node (lf 1121531563521933528) (lf 107763145932836) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1812111373) (lf 8855446040869469945872) (lf 1812111373) (lf 1812111373)) (node (lf 565315) (lf 1004403881503293454) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 846764700271607820) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 8707908134668730171440) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 59927477755949) (lf 116561923440716) (lf 59927477755949) (lf 59927477755949)) (node (lf 100949364644900102929432590) (lf 1062965521677123622) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091597) (lf 1071944682177413140) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13624270987) (lf 327715) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446929) (lf 7527172407557188288576) (lf 62126769446929) (lf 62126769446929)) (node (lf 2023623) (lf 1098994320172548156) (lf 2023623) (lf 2023623)) (node (lf 2007157) (lf 1071960076145508412) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 83572547584016) (lf 10403094675) (lf 10403094675)) (node (lf 137451705696426) (lf 1004403881100640264) (lf 137451705696426) (lf 137451705696426)) (node (lf 794719) (lf 91268592222216) (lf 794719) (lf 794719)) (node (lf 17114816747) (lf 103365233573926) (lf 17114816747) (lf 17114816747))) (node (node (lf 123158188531856) (lf 900803493189976088) (lf 123158188531856) (lf 123158188531856)) (node (lf 8412634141899923931268) (lf 1004396185324437524) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 8707601870102859120652) (lf 7449927719) (lf 7449927719)) (node (lf 3490077) (lf 1062952873400860732) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3195245) (lf 13221601413) (lf 13221601413)) (node (lf 130304812916909) (lf 131956428636256) (lf 130304812916909) (lf 130304812916909)) (node (lf 53331750412305) (lf 116010288300080) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523735147) (lf 792723705108496420) (lf 8523735147) (lf 8523735147))) (node (node (lf 112711552868493) (lf 14228676692) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685090981) (lf 9371900858127027437632) (lf 12685090981) (lf 12685090981)) (node (lf 16711885013) (lf 1826896) (lf 16711885013) (lf 16711885013)) (node (lf 139104933028053) (lf 1099008062188847212) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1677910035) (lf 136349106503696) (lf 1677910035) (lf 1677910035)) (node (lf 16980123837) (lf 950340894631034892) (lf 16980123837) (lf 16980123837)) (node (lf 123709958062240) (lf 8560117987306438590472) (lf 123709958062240) (lf 123709958062240)) (node (lf 1139548161054703804) (lf 8560136020396645777450) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 11611185285) (lf 7822320290746845429784) (lf 11611185285) (lf 11611185285)) (node (lf 99135754527527676485877828) (lf 122606687879206) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205487820872) (lf 8707655913298387664908) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3391789) (lf 1062977062656868432) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4228259855) (lf 1080969471201902632) (lf 4228259855) (lf 4228259855)) (node (lf 1990867) (lf 122607894986802) (lf 1990867) (lf 1990867)) (node (lf 1974385) (lf 846770199171924010) (lf 1974385) (lf 1974385))) (node (node (lf 113259362508934) (lf 17046986878) (lf 113259362508934) (lf 113259362508934)) (node (lf 12819308695) (lf 9372081006510169096264) (lf 12819308695) (lf 12819308695)) (node (lf 1810635) (lf 5239505895649074839560) (lf 1810635) (lf 1810635)) (node (lf 2040055) (lf 6936768495413189017636) (lf 2040055) (lf 2040055))) (node (node (lf 101715631349911) (lf 9298023783451228373008) (lf 101715631349911) (lf 101715631349911)) (node (lf 1441187619047702576) (lf 1062965519932293132) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892547) (lf 6936615359831718608908) (lf 1892547) (lf 1892547)) (node (lf 3252619) (lf 8707691961886615994416) (lf 3252619) (lf 3252619))) (node (node (lf 57727112241161) (lf 13825065000) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 950350791846445092) (lf 15772262603) (lf 15772262603)) (node (lf 1117024664621465800) (lf 1062926485121794060) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 116561118134336) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 1071979317867429924) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016824881924623630630956) (lf 9530114062) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 900803497552822404) (lf 3441023) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4362477609) (lf 1135039055815114792) (lf 4362477609) (lf 4362477609)) (node (lf 974871) (lf 14966784056) (lf 974871) (lf 974871)) (node (lf 132507057856689) (lf 129753110380594) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 97316511015049) (lf 954873085252239432) (lf 97316511015049) (lf 97316511015049)) (node (lf 16711688377) (lf 1004379691844468744) (lf 16711688377) (lf 16711688377)) (node (lf 761941) (lf 10738532360) (lf 761941) (lf 761941)) (node (lf 1121531562716496056) (lf 8707908128071660404772) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1279055281267048460) (lf 94568200896536) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 1613893) (lf 122605076611086) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 1044923083876270092) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 134152230699056) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409392645) (lf 3473761) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 138552156323916) (lf 59926403915789) (lf 59926403915789)) (node (lf 999912930287337614) (lf 14161330214) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104127590573) (lf 6936741465019331723284) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1155085) (lf 13087637548) (lf 1155085) (lf 1155085)) (node (lf 132503030833297) (lf 9298059838636526469184) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777753) (lf 1071979319612260414) (lf 1777753) (lf 1777753)) (node (lf 66528306045013) (lf 107762877595716) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5704458261) (lf 7526956208386795044880) (lf 5704458261) (lf 5704458261)) (node (lf 1548349) (lf 950367282642059272) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 765686708812726280) (lf 1827023) (lf 1827023)) (node (lf 2072701) (lf 129753513033766) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 8264916047727113371672) (lf 319523) (lf 319523)) (node (lf 13893181639) (lf 950360686377500692) (lf 13893181639) (lf 13893181639)) (node (lf 15638257831) (lf 6494019602851450667020) (lf 15638257831) (lf 15638257831)) (node (lf 3227941) (lf 8781695117560772362300) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 136355548954736) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388905489) (lf 950362887279837232) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192090831) (lf 1044925284241702948) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7527046280383705464964) (lf 16107044899) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16443187349) (lf 9372081002112122585152) (lf 16443187349) (lf 16443187349)) (node (lf 15101272217) (lf 1071984269629177960) (lf 15101272217) (lf 15101272217)) (node (lf 139104664461525) (lf 16375873652) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1253527) (lf 900799095143464976) (lf 1253527) (lf 1253527)) (node (lf 8523358271) (lf 1004392886252634124) (lf 8523358271) (lf 8523358271)) (node (lf 876647) (lf 8707709954294892953608) (lf 876647) (lf 876647)) (node (lf 1139544861982818492) (lf 882798990822244394) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10847144904496058220550) (lf 9150503878454858579992) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107668906181) (lf 122607895838776) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751488355205487591464) (lf 8707691942095406694412) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3244337) (lf 15972810832) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 40133852274697) (lf 40133852274697)) (node (lf 2886000655) (lf 918844280247222312) (lf 2886000655) (lf 2886000655)) (node (lf 102762974726248130400632900) (lf 129756532932658) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913489) (lf 1062942981286101034) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 26939175854093) (lf 107215269134376) (lf 26939175854093) (lf 26939175854093)) (node (lf 16577454247) (lf 8855446073854818779212) (lf 16577454247) (lf 16577454247)) (node (lf 2056415) (lf 7231754255613330292744) (lf 2056415) (lf 2056415)) (node (lf 2089207) (lf 9002803831672416895012) (lf 2089207) (lf 2089207))) (node (node (lf 101715631349897) (lf 8265042144118633463824) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115691421857) (lf 1098994316951322636) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925283) (lf 6051198665889813790732) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 8560136023695180660784) (lf 3326211) (lf 3326211))) (node (node (lf 31338833158153) (lf 16643981352) (lf 31338833158153) (lf 31338833158153)) (node (lf 8634004080183119200394) (lf 1004399484933111844) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 9003074034455920082956) (lf 7315742763) (lf 7315742763)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 59926403964965) (lf 138551351017536) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062962225558880396) (lf 1004396186532397094) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104396091627) (lf 792721505279934484) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2885787659) (lf 13087408144) (lf 2885787659) (lf 2885787659)) (node (lf 7583703057) (lf 9150485875051465343020) (lf 7583703057) (lf 7583703057)) (node (lf 2023641) (lf 116011093852220) (lf 2023641) (lf 2023641)) (node (lf 132507124990128) (lf 101165807829048) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 97317584773261) (lf 1080976073842098252) (lf 97317584773261) (lf 97317584773261)) (node (lf 16711622809) (lf 122606285029384) (lf 16711622809) (lf 16711622809)) (node (lf 15101305045) (lf 6936714436824497684488) (lf 15101305045) (lf 15101305045)) (node (lf 8389615723) (lf 134151425392676) (lf 8389615723) (lf 8389615723))) (node (node (lf 1279072875734794252) (lf 113259898847256) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 97926681115943859833552900) (lf 1071979316391034894) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 10738565132) (lf 15906676933) (lf 15906676933)) (node (lf 3424537) (lf 103366441533496) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 136353267253326) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523156041) (lf 1004406082405629994) (lf 44535523156041) (lf 44535523156041)) (node (lf 8855504637150434525356) (lf 8707709960891962720276) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5167521805) (lf 13423370312) (lf 5167521805) (lf 5167521805)) (node (lf 131953275011216) (lf 9298077853035035983936) (lf 131953275011216) (lf 131953275011216)) (node (lf 5973385241) (lf 1062972120760156228) (lf 5973385241) (lf 5973385241)) (node (lf 13724918087124272316500) (lf 13154648132) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 117108257235091) (lf 9371630615761105649680) (lf 117108257235091) (lf 117108257235091)) (node (lf 1423205656265465900) (lf 1062965519663857672) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1585320401457348696) (lf 6789194527430081380360) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050675216444) (lf 8560081977201117233194) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1368227) (lf 7379562404179991855128) (lf 1368227) (lf 1368227)) (node (lf 13893165191) (lf 1062965520469164052) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 8560054939110678544396) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 129754989428796) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597689991) (lf 3457393) (lf 9597689991) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 139654620758136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192777) (lf 122607358312496) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485263) (lf 91270202933286) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1171471) (lf 16643981347) (lf 1171471) (lf 1171471)) (node (lf 16443023509) (lf 9298077857433082495048) (lf 16443023509) (lf 16443023509)) (node (lf 1007709) (lf 1071986468652433516) (lf 1007709) (lf 1007709)) (node (lf 9298276040563618513108) (lf 91270471270436) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 31337759285257) (lf 1080943082922639376) (lf 31337759285257) (lf 31337759285257)) (node (lf 2089151) (lf 1004399483322499084) (lf 2089151) (lf 2089151)) (node (lf 106994141370981130044981282) (lf 8707745983091911983112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884494345342271550) (lf 1062942977796210730) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 31338833174565) (lf 9298239960631389061144) (lf 31338833174565) (lf 31338833174565)) (node (lf 972888033719779464) (lf 14161281104) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 136904835915977) (lf 8560136003903971360780) (lf 136904835915977) (lf 136904835915977)) (node (lf 3277107) (lf 130857453863016) (lf 3277107) (lf 3277107)))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449436175) (lf 1080976068271767592) (lf 7449436175) (lf 7449436175)) (node (lf 119311307415701) (lf 950362887816708152) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129722695729) (lf 828759099197292592) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44533509398543) (lf 1135014320024813612) (lf 44533509398543) (lf 44533509398543)) (node (lf 135252279607446) (lf 9372081008709192351820) (lf 135252279607446) (lf 135252279607446)) (node (lf 1728667) (lf 78074452492296) (lf 1728667) (lf 1728667)) (node (lf 13872496543863466164312) (lf 101166076067876) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7969822186296669536392) (lf 8265060158517142978576) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115557171377) (lf 122606285078542) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 8707529812508821061644) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 103365904662576) (lf 3178761) (lf 3178761))) (node (node (lf 57728186064937) (lf 109962706092076) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928820162629) (lf 950362886474530852) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 828750301896310798) (lf 15906726059) (lf 15906726059)) (lf 3260741))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 155653) (lf 155653)) (node (lf 10994736873683535806474) (lf 131952938975276) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100344827939109294114947084) (lf 116009483239460) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 6936741461720796839950) (lf 15772246187) (lf 15772246187))) (node (node (lf 110510650499207) (lf 3441021) (lf 110510650499207) (lf 110510650499207)) (node (lf 11142328850567661961254) (lf 1144027563506122792) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 9002984002601856041108) (lf 1044957721445335096) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 111225344864161882050265136) (lf 1071953479075741744) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10035389090457605750796) (lf 1008911880586788928) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 66524816023577) (lf 9372026966613175435342) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810525) (lf 765699906710355976) (lf 1810525) (lf 1810525)) (node (lf 136905775456441) (lf 9002857874867945439268) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 221195) (lf 8265069165716397735952) (lf 221195) (lf 221195)) (node (lf 869299194305118368) (lf 1004399483456716814) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852630117) (lf 792721504743063564) (lf 7852630117) (lf 7852630117)) (node (lf 3195149) (lf 1044931877553176624) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3539285) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 136352864600136) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028331806735) (lf 950362886608748582) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091621) (lf 87970862989332) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624254603) (lf 1080971123154092056) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446957) (lf 9150593961442522431532) (lf 62126769446957) (lf 62126769446957)) (node (lf 1827015) (lf 1062972120223285308) (lf 1827015) (lf 1827015)) (node (lf 7852679219) (lf 103364831084604) (lf 7852679219) (lf 7852679219))) (node (node (lf 1204243) (lf 1135039060579942512) (lf 1204243) (lf 1204243)) (node (lf 12819194011) (lf 1004399483054063624) (lf 12819194011) (lf 12819194011)) (node (lf 16980353229) (lf 6494001586253917896712) (lf 16980353229) (lf 16980353229)) (node (lf 16980599019) (lf 8560081975002093977638) (lf 16980599019) (lf 16980599019))) (node (node (lf 105563922038928) (lf 138548666662936) (lf 105563922038928) (lf 105563922038928)) (node (lf 117111747289221) (lf 950349691261059092) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 7231862344203410636812) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 8707746011679214305340) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3309929) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125901) (lf 136353669906516) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434569) (lf 1099000916034355242) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574799) (lf 129752305074196) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112709673787531) (lf 14227767331) (lf 112709673787531) (lf 112709673787531)) (node (lf 168232929878050) (lf 8855392024062220468288) (lf 168232929878050) (lf 168232929878050)) (node (lf 8120901657) (lf 129757338239056) (lf 8120901657) (lf 8120901657)) (node (lf 16980549875) (lf 1099005863165591656) (lf 16980549875) (lf 16980549875))) (node (node (lf 14295408773) (lf 116557896908816) (lf 14295408773) (lf 14295408773)) (node (lf 2072765) (lf 14161084424) (lf 2072765) (lf 2072765)) (node (lf 1013431976714764448) (lf 8707655911099364409352) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139104664527069) (lf 8707691958588081111082) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88255274378863047984037892) (lf 9298023787849274884120) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120437257) (lf 14966489108) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642281) (lf 7231916387398939181068) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244331) (lf 127556503011396) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355835527) (lf 3277173) (lf 13355835527) (lf 13355835527)) (node (lf 7449485355) (lf 927847081589604392) (lf 7449485355) (lf 7449485355)) (node (lf 696403) (lf 1098994319367241776) (lf 696403) (lf 696403)) (node (lf 1144046262788374734) (lf 792727003643379754) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 927820697673220230) (lf 16912449603) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 134153036398740) (lf 9298239987019668127816) (lf 134153036398740) (lf 134153036398740)) (node (lf 104576584825608356753915930) (lf 1099009165123027054) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712130803) (lf 8560054952304818077732) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330573028832560971784) (lf 7527136352371890192400) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11806208975238779568176) (lf 950367282910494732) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876131) (lf 129751499767816) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 129753781469226) (lf 3162371) (lf 3162371))) (node (node (lf 57727649128487) (lf 12885426216) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663051) (lf 130856850292846) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 882782498147827724) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3277117)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 109964048269376) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 1062965521542905892) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930605) (lf 96766553096206) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 684626317392527492) (lf 3359103) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4362477613) (lf 1117015860944044072) (lf 4362477613) (lf 4362477613)) (node (lf 729111) (lf 1071979319209607224) (lf 729111) (lf 729111)) (node (lf 132507192107241) (lf 103364830920754) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88520417992845) (lf 1135014321366990912) (lf 88520417992845) (lf 88520417992845)) (node (lf 1515673) (lf 9372063014101892137072) (lf 1515673) (lf 1515673)) (node (lf 794717) (lf 1044923083607834632) (lf 794717) (lf 794717)) (node (lf 1121531563521933496) (lf 1044925280483409956) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 4093861909) (lf 9150666003643397701648) (lf 4093861909) (lf 4093861909)) (node (lf 1614019) (lf 950362884998135822) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 855771899526365196) (lf 7852564517) (lf 7852564517)) (node (lf 3408145) (lf 9003074054247129382960) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416781) (lf 123158993305676) (lf 59926672416781) (lf 59926672416781)) (node (lf 131405532717199) (lf 1071972720931880998) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091565) (lf 1098966279941685268) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11476885643) (lf 1335336) (lf 11476885643) (lf 11476885643)) (node (lf 91882494649641645356941328) (lf 7600959383852160712768) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1630359) (lf 14161510460) (lf 1630359) (lf 1630359)) (node (lf 66528306159701) (lf 1098981673909780540) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 945840594210685075) (lf 684626310882066448) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 137451705696410) (lf 950362884595482632) (lf 137451705696410) (lf 137451705696410)) (node (lf 778319) (lf 6494019600652427411464) (lf 778319) (lf 778319)) (node (lf 2089211) (lf 107763280150566) (lf 2089211) (lf 2089211))) (node (node (lf 1008911880453030032) (lf 954846689523728408) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8412670170696942895236) (lf 950356288330924052) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 9002749775282748817420) (lf 16040927463) (lf 16040927463)) (node (lf 3522845) (lf 1071960072789819452) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3244397) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577741) (lf 136354475212896) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843434513) (lf 122607358066736) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735143) (lf 846766900637040676) (lf 8523735143) (lf 8523735143))) (node (node (lf 112711552835717) (lf 15033172003) (lf 112711552835717) (lf 112711552835717)) (node (lf 16443220153) (lf 8855446067257749012544) (lf 16443220153) (lf 16443220153)) (node (lf 14564368537) (lf 1062977069569114216) (lf 14564368537) (lf 14564368537)) (node (lf 16980582645) (lf 15839002732) (lf 16980582645) (lf 16980582645))) (node (node (lf 1677910023) (lf 138548129792016) (lf 1677910023) (lf 1677910023)) (node (lf 139101174472877) (lf 116009215295500) (lf 139101174472877) (lf 139101174472877)) (node (lf 843877) (lf 101164197019656) (lf 843877) (lf 843877)) (node (lf 1139548161054572732) (lf 8707709972986590625834) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15369347237) (lf 9298059816646293913624) (lf 15369347237) (lf 15369347237)) (node (lf 99135754527523827993837576) (lf 122606956314666) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108807751488355205487820840) (lf 9002803818478277361676) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359023) (lf 15570108496) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 7449600049) (lf 1116998268757737512) (lf 7449600049) (lf 7449600049)) (node (lf 1728659) (lf 116011093688370) (lf 1728659) (lf 1728659)) (node (lf 62129856946281) (lf 882798996190953514) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 113259295359110) (lf 17046683715) (lf 113259295359110) (lf 113259295359110)) (node (lf 12416508055) (lf 8265069198701746569292) (lf 12416508055) (lf 12416508055)) (node (lf 2056413) (lf 720652915320127496) (lf 2056413) (lf 2056413)) (node (lf 17114783987) (lf 792723699739787300) (lf 17114783987) (lf 17114783987))) (node (node (lf 101715094462601) (lf 9371810759746200797200) (lf 101715094462601) (lf 101715094462601)) (node (lf 1441187619047669808) (lf 1062972117002059788) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892515) (lf 639588118269378572) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 101166881374256) (lf 3285391) (lf 3285391))) (node (node (lf 31339370061861) (lf 14227767336) (lf 31339370061861) (lf 31339370061861)) (node (lf 13758980235) (lf 1004393987374891044) (lf 13758980235) (lf 13758980235)) (node (lf 1117024664621449416) (lf 9395896332) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 1335429) (lf 1335429)) (node (lf 59926672416811) (lf 123158187999296) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306960629901) (lf 1098994318561935396) (lf 130306960629901) (lf 130306960629901)) (node (lf 110016382146554406048989228) (lf 738678309751390228) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 900803498022609030) (lf 3473791) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7583703081) (lf 1144046255204073512) (lf 7583703081) (lf 7583703081)) (node (lf 1777875) (lf 950363987596787772) (lf 1777875) (lf 1777875)) (node (lf 132507124990184) (lf 1310770) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 97317584773263) (lf 1144024269602144328) (lf 97317584773263) (lf 97317584773263)) (node (lf 16711622809) (lf 950337595827666952) (lf 16711622809) (lf 16711622809)) (node (lf 8389369933) (lf 6125057697579801018376) (lf 8389369933) (lf 8389369933)) (node (lf 1121530463204868280) (lf 8781695104366632828964) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1279072873453092876) (lf 105563317338136) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 46734412161093) (lf 1044957718626762766) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 1062937482385784844) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 12616958002) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 59927477723149) (lf 139651667968076) (lf 59927477723149) (lf 59927477723149)) (node (lf 1071978770998050958) (lf 14966636582) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104127393965) (lf 6936768486617095995412) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1140957195) (lf 12886237248) (lf 1140957195) (lf 1140957195)) (node (lf 132504104607889) (lf 7600977398250670227520) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510288981) (lf 14966833214) (lf 6510288981) (lf 6510288981)) (node (lf 68727329300565) (lf 1044942876427747396) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 5704425477) (lf 7822104113566684741648) (lf 5704425477) (lf 5704425477)) (node (lf 4362575917) (lf 122604673957896) (lf 4362575917) (lf 4362575917)) (node (lf 2089183) (lf 8560054936911655288840) (lf 2089183) (lf 2089183)) (node (lf 68727329366077) (lf 6936768498711723900970) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 352291) (lf 8855211858086892765208) (lf 352291) (lf 352291)) (node (lf 15503794375) (lf 950362885400789012) (lf 15503794375) (lf 15503794375)) (node (lf 16577847527) (lf 6936741460621285212172) (lf 16577847527) (lf 16577847527)) (node (lf 3260709) (lf 127555966140476) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3375473) (lf 1105927) (lf 1105927)) (node (lf 6936768500368374268044) (lf 138554572243056) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192781) (lf 1004406082808283184) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735783) (lf 1062939682751217700) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 918828891648401546) (lf 16107462768) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12684927125) (lf 7600977402648716738632) (lf 12684927125) (lf 12684927125)) (node (lf 16711885001) (lf 1099005866588143720) (lf 16711885001) (lf 16711885001)) (node (lf 16980549861) (lf 6494001601647080685604) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237139) (lf 918813493921382416) (lf 1237139) (lf 1237139)) (node (lf 1581247) (lf 1004393985764278284) (lf 1581247) (lf 1581247)) (node (lf 942183) (lf 103363220307976) (lf 942183) (lf 942183)) (node (lf 14093884496544902529118) (lf 8560172049193664806954) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15503515783) (lf 8855364980474223640600) (lf 15503515783) (lf 15503515783)) (node (lf 128106595131529) (lf 116011094507580) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205353373736) (lf 101164465455116) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3260721) (lf 16375513168) (lf 3260721) (lf 3260721)))) (node (node (node (lf 40134926016521) (lf 3473785) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449436199) (lf 954873077803057192) (lf 7449436199) (lf 7449436199)) (node (lf 102762089264516544363790356) (lf 130856849883186) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913457) (lf 1098971778305130538) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 44531361898509) (lf 138546787147816) (lf 44531361898509) (lf 44531361898509)) (node (lf 104465954029718) (lf 9298239989218691383372) (lf 104465954029718) (lf 104465954029718)) (node (lf 1826971) (lf 8707493781512778776584) (lf 1826971) (lf 1826971)) (node (lf 2023655) (lf 96768029491236) (lf 2023655) (lf 2023655))) (node (node (lf 119309428072601) (lf 8855337954478412857360) (lf 119309428072601) (lf 119309428072601)) (node (lf 106115691389105) (lf 14161117196) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990851) (lf 6272559594774731063308) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 8707709976285125509168) (lf 3350935) (lf 3350935))) (node (node (lf 57728185999397) (lf 16912449576) (lf 57728185999397) (lf 57728185999397)) (node (lf 1679437) (lf 116009482993700) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 129751768203276) (lf 16040960235) (lf 16040960235)) (lf 3178821)))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 33538124898317) (lf 139650862661696) (lf 33538124898317) (lf 33538124898317)) (node (lf 1062970472097464460) (lf 1004399485067329574) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057873101) (lf 87970862743572) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 2885804043) (lf 900827137522073616) (lf 2885804043) (lf 2885804043)) (node (lf 35737416605737) (lf 7822338316140471222316) (lf 35737416605737) (lf 35737416605737)) (node (lf 1777815) (lf 122608163618876) (lf 1777815) (lf 1777815)) (node (lf 132507124957360) (lf 1044936279357980728) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 97317584773257) (lf 1135019269370642508) (lf 97317584773257) (lf 97317584773257)) (node (lf 136902151184537) (lf 950349690455752712) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101305037) (lf 7231862342004387381256) (lf 15101305037) (lf 15101305037)) (node (lf 8523833459) (lf 6936741474914936373286) (lf 8523833459) (lf 8523833459))) (node (node (lf 106113677861009) (lf 116558433779736) (lf 106113677861009) (lf 106113677861009)) (node (lf 117111747322053) (lf 1098994317085540366) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 6272631652368769122316) (lf 15906676901) (lf 15906676901)) (node (lf 3473689) (lf 127555697705016) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630814725) (lf 3309923) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577771) (lf 138552290541646) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750412365) (lf 1004407181917274154) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368015970476) (lf 103364025614356) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 42334217707533) (lf 13691543628) (lf 42334217707533) (lf 42334217707533)) (node (lf 1080969475564863632) (lf 8265069192104676802624) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 6510288969) (lf 1071972722945146948) (lf 6510288969) (lf 6510288969)) (node (lf 13724936101522781798484) (lf 129753110380624) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14295408787) (lf 9664004112) (lf 14295408787) (lf 14295408787)) (node (lf 1581245) (lf 1062972116733624328) (lf 1581245) (lf 1581245)) (node (lf 1585320401457348688) (lf 6936768480020026228744) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050138345532) (lf 8707655929791062081578) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1400995) (lf 7527136356769936703512) (lf 1400995) (lf 1400995)) (node (lf 15503777927) (lf 1062972117538930708) (lf 15503777927) (lf 15503777927)) (node (lf 15503777959) (lf 8707628891700623392780) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 130854501072956) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (node (lf 8707709976289488437388) (lf 139654889193596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750363153) (lf 1044957720908464176) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773452495) (lf 828753601639153702) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5301739535) (lf 16643981379) (lf 5301739535) (lf 5301739535)) (node (lf 103366442385556) (lf 8265069196502723313736) (lf 103366442385556) (lf 103366442385556)) (node (lf 761883) (lf 1099008065611399276) (lf 761883) (lf 761883)) (node (lf 2023543) (lf 6494019616045590200356) (lf 2023543) (lf 2023543))) (node (node (lf 10330428896601853558792) (lf 1116971880478474256) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1581121) (lf 950360685840629772) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 107761266884616) (lf 1892581) (lf 1892581)) (node (lf 1148555360443678942) (lf 11409162282) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 22542605918217) (lf 9372026936926361485336) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 14966587472) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905372803301) (lf 8707709956493916209164) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309875) (lf 130857722298476) (lf 3309875) (lf 3309875)))) (node (node (node (lf 79791760605869319544422404) (lf 3219847) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4228177935) (lf 1117004865827602472) (lf 4228177935) (lf 4228177935)) (node (lf 134704470204565) (lf 1004406083345154104) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722499121) (lf 846773497706807344) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 26939175837705) (lf 900827140743299136) (lf 26939175837705) (lf 26939175837705)) (node (lf 1107989974287171734) (lf 8265096221399022469198) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 2056395) (lf 720657313366704136) (lf 2056395) (lf 2056395)) (node (lf 13872496543863466033208) (lf 846766895268331556) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 7969822190145161576584) (lf 8855355968876922372112) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115557171361) (lf 950349690858405902) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315726437) (lf 81373255860236) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 882802289357127728) (lf 3211529) (lf 3211529))) (node (node (lf 57727649128457) (lf 112161729380396) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388872717) (lf 1004406082002976804) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846282987) (lf 87970460336142) (lf 16846282987) (lf 16846282987)) (lf 3293509))))) (node (node (node (node (node (lf 90119) (lf 3375437) (lf 90119) (lf 90119)) (node (lf 11611234443) (lf 136350985551916) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 122606553006116) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023324234301610) (lf 6936768483318561112078) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110511187370119) (lf 3473789) (lf 110511187370119) (lf 110511187370119)) (node (lf 11142328850567661961230) (lf 1080980466318344232) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 9003002017000365523092) (lf 1062965522885083192) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488510795824) (lf 1098975076840013872) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10035389090457605750792) (lf 1080969474624847936) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 66524279021593) (lf 9372081009808703979598) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510321749) (lf 87970057437192) (lf 6510321749) (lf 6510321749)) (node (lf 136905641238713) (lf 103365099356196) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269907) (lf 8855364976076177129488) (lf 1269907) (lf 1269907)) (node (lf 869299194305052832) (lf 116008006598670) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7315693637) (lf 87970325872652) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 1071953475720052784) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 59926672416805) (lf 138551887888456) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929465414) (lf 1004406082137194534) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057823949) (lf 1044923084413141012) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10403045515) (lf 1116999920173121560) (lf 10403045515) (lf 10403045515)) (node (lf 35737416572945) (lf 9150666019036560490540) (lf 35737416572945) (lf 35737416572945)) (node (lf 2023647) (lf 1071972722408276028) (lf 2023647) (lf 2023647)) (node (lf 8255332403) (lf 1044938478381236284) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422724115) (lf 1135043456478969976) (lf 3422724115) (lf 3422724115)) (node (lf 16845889707) (lf 122604673712136) (lf 16845889707) (lf 16845889707)) (node (lf 1135030266232471756) (lf 6789149491433807593480) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 2072827) (lf 96768163708966) (lf 2072827) (lf 2072827))) (node (node (lf 123156108083344) (lf 139648178307096) (lf 123156108083344) (lf 123156108083344)) (node (lf 8412670172896167502018) (lf 1004392886789505044) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 738667310071709708) (lf 7449944167) (lf 7449944167)) (node (lf 3440925) (lf 107764756545596) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3342697) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 138552693194836) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523123217) (lf 14161362986) (lf 44535523123217) (lf 44535523123217)) (node (lf 8523751535) (lf 130851816718356) (lf 8523751535) (lf 8523751535))) (node (node (lf 95117487743109) (lf 14228414548) (lf 95117487743109) (lf 95117487743109)) (node (lf 1378164161560985618) (lf 9150539929242110165056) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 15101272277) (lf 130849266360400) (lf 15101272277) (lf 15101272277)) (node (lf 16443662549) (lf 15570567272) (lf 16443662549) (lf 16443662549))) (node (node (lf 954846693886673028) (lf 123154966773776) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16980091053) (lf 14966390792) (lf 16980091053) (lf 16980091053)) (node (lf 1013431976714764448) (lf 96766150443016) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139104664527037) (lf 7231970447087142141994) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10773348921001831055364) (lf 9371810764144247308312) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729259970569) (lf 116009483894820) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 792710505600253964) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260715) (lf 129755526299716) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11208417415) (lf 3309941) (lf 11208417415) (lf 11208417415)) (node (lf 3288653839) (lf 954868679756480552) (lf 3288653839) (lf 3288653839)) (node (lf 1745107) (lf 14161412144) (lf 1745107) (lf 1745107)) (node (lf 1144046262788341966) (lf 93469226188842) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 927820697673220230) (lf 16913031292) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1098981675520786580) (lf 9372026963314640552008) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1827037) (lf 15973736558) (lf 1827037) (lf 1827037)) (node (lf 17114800375) (lf 8707628904894762926116) (lf 17114800375) (lf 17114800375))) (node (node (lf 84122774184073) (lf 8265006115321614434320) (lf 84122774184073) (lf 84122774184073)) (node (lf 11806208975238779568176) (lf 116007872626700) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925351) (lf 134149546344456) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 134151828045866) (lf 3187075) (lf 3187075))) (node (node (lf 31338833174537) (lf 13422362664) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302231115) (lf 1728672) (lf 5302231115) (lf 5302231115)) (node (lf 1080992019110461640) (lf 8707745985290935238668) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3359055) (lf 1106053) (lf 1106053)) (node (lf 26941055131685) (lf 112163071557696) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306960629957) (lf 1062972118612672548) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722466349) (lf 846754800640425998) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7379382255801213173892) (lf 3383707) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288702993) (lf 1135030259721961512) (lf 3288702993) (lf 3288702993)) (node (lf 974919) (lf 1098994319904112696) (lf 974919) (lf 974919)) (node (lf 132507192107185) (lf 10738073650) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 97316511015053) (lf 918844288233209928) (lf 97316511015053) (lf 97316511015053)) (node (lf 2039993) (lf 9372081028500401651824) (lf 2039993) (lf 2039993)) (node (lf 6241820749) (lf 1062937482117349384) (lf 6241820749) (lf 6241820749)) (node (lf 1121531563521802424) (lf 1062939679261327396) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 4093861901) (lf 9298275985030361579536) (lf 4093861901) (lf 4093861901)) (node (lf 1630403) (lf 1004406080526581774) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 882793497290637324) (lf 6778560549) (lf 6778560549)) (node (lf 3440913) (lf 129754184122416) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (node (lf 33538124849165) (lf 131955086458956) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405532684431) (lf 1071979318001647654) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057627309) (lf 10738630676) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13624500363) (lf 1597480) (lf 13624500363) (lf 13624500363)) (node (lf 106114751766673) (lf 8265042170506912530496) (lf 106114751766673) (lf 106114751766673)) (node (lf 2023575) (lf 14966816828) (lf 2023575) (lf 2023575)) (node (lf 68727329415253) (lf 12617777212) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1220629) (lf 7084234350616960499728) (lf 1220629) (lf 1220629)) (node (lf 1126004373065121946) (lf 1004406080123928584) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1040479) (lf 6936741458422261956616) (lf 1040479) (lf 1040479)) (node (lf 2056435) (lf 1044926379995037734) (lf 2056435) (lf 2056435))) (node (node (lf 1008911880453030032) (lf 1116976278524985368) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8412670172895966150788) (lf 1004399483859370004) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 90169349013516) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 12617121852) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3309933) (lf 13221666949) (lf 13221666949)) (node (lf 103915460010125) (lf 138553498501216) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750395977) (lf 950360688256548912) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523735119) (lf 882795697656070180) (lf 8523735119) (lf 8523735119))) (node (node (lf 774698310208405636) (lf 15033172035) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12416491669) (lf 9298239982621621616704) (lf 12416491669) (lf 12416491669)) (node (lf 15101272265) (lf 1062977070374420584) (lf 15101272265) (lf 15101272265)) (node (lf 16712114405) (lf 1099009161700474990) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893331) (lf 139647641436176) (lf 10268893331) (lf 10268893331)) (node (lf 16980091053) (lf 122606285062156) (lf 16980091053) (lf 16980091053)) (node (lf 876645) (lf 7231970428395444469768) (lf 876645) (lf 876645)) (node (lf 1139548160517701820) (lf 9002857878166480322602) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1026915284114751620) (lf 7822338305145354944536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485861384) (lf 116010289201200) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807456308923179341512744) (lf 96766418878476) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457327) (lf 1071986461069115472) (lf 3457327) (lf 3457327)))) (node (node (node (lf 22541666164743) (lf 3408249) (lf 22541666164743) (lf 22541666164743)) (node (lf 7449485327) (lf 1135012667535654952) (lf 7449485327) (lf 7449485327)) (node (lf 1744981) (lf 127557509644338) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 93469226434602) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1187857) (lf 17047249022) (lf 1187857) (lf 1187857)) (node (lf 16577405095) (lf 8855365009061525962828) (lf 16577405095) (lf 16577405095)) (node (lf 1810587) (lf 6493884492663606050824) (lf 1810587) (lf 1810587)) (node (lf 2023667) (lf 8560081973902582349860) (lf 2023667) (lf 2023667))) (node (node (lf 88520954912905) (lf 7527172381168909221904) (lf 88520954912905) (lf 88520954912905)) (node (lf 1441187618913452080) (lf 1071972719187050508) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990891) (lf 78074720927756) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 7231970450385677025328) (lf 3293443) (lf 3293443))) (node (node (lf 26940786647049) (lf 15033172008) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772278987) (lf 1004396186398179364) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 8707908114877520871436) (lf 1925227) (lf 1925227)) (lf 3506497)))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 1597573) (lf 1597573)) (node (lf 33538124898341) (lf 131954281152576) (lf 33538124898341) (lf 33538124898341)) (node (lf 1062970472097464516) (lf 14161313828) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 110016824868412175078228012) (lf 747685509006147604) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 900803498022609028) (lf 3506559) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 4362477585) (lf 1135043453861691432) (lf 4362477585) (lf 4362477585)) (node (lf 1827033) (lf 950367286131720252) (lf 1827033) (lf 1827033)) (node (lf 1085498367919587504) (lf 846777895753318456) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 88520417976457) (lf 927853686511222860) (lf 88520417976457) (lf 88520417976457)) (node (lf 12953526425) (lf 1004380791356112904) (lf 12953526425) (lf 12953526425)) (node (lf 761933) (lf 6272631650169745866760) (lf 761933) (lf 761933)) (node (lf 2056315) (lf 127554355527716) (lf 2056315) (lf 2056315))) (node (node (lf 1279072875734843412) (lf 109961363914776) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 97926681079912863791333380) (lf 1062965520066510862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 1071944681640542220) (lf 15638241445) (lf 15638241445)) (node (lf 3293461) (lf 8560136028093227171896) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 90671650296583557193433100) (lf 116562057658446) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1071978770998018190) (lf 1004399485335765034) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9298240007368016167116) (lf 8707655917696434176020) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1140957189) (lf 13087801408) (lf 1140957189) (lf 1140957189)) (node (lf 105564995944592) (lf 8265060184905422045248) (lf 105564995944592) (lf 105564995944592)) (node (lf 5973385289) (lf 116011630723140) (lf 5973385289) (lf 5973385289)) (node (lf 13724936103172250681444) (lf 1062957274937262148) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10182981044251920580612) (lf 9150269686876188377104) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8389140541) (lf 1044951121154342920) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 8707628889501600137224) (lf 1843297) (lf 1843297)) (node (lf 14020088513050675347548) (lf 7231916403891613597738) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 417827) (lf 9150359763266782461976) (lf 417827) (lf 417827)) (node (lf 13490512007) (lf 950367283447365652) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 7231889365801174908940) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 8781713131959281877052) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006706695) (lf 3408241) (lf 1006706695) (lf 1006706695)) (node (lf 8707709976289488486564) (lf 139654083887216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750395921) (lf 950367285326413872) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192058063) (lf 1098968479770247204) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 918828891447050372) (lf 16107044931) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16443220133) (lf 8265060189303468556360) (lf 16443220133) (lf 16443220133)) (node (lf 14564270233) (lf 15571083368) (lf 14564270233) (lf 14564270233)) (node (lf 16980549845) (lf 747687703466000420) (lf 16980549845) (lf 16980549845))) (node (node (lf 1237127) (lf 927820693310341136) (lf 1237127) (lf 1237127)) (node (lf 17114341567) (lf 1004396184787566604) (lf 17114341567) (lf 17114341567)) (node (lf 942187) (lf 104462731952136) (lf 942187) (lf 942187)) (node (lf 14093884496544902398014) (lf 107763548586026) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 126455045701766) (lf 9150539907251877609496) (lf 126455045701766) (lf 126455045701766)) (node (lf 128107668906121) (lf 122608164274236) (lf 128107668906121) (lf 128107668906121)) (node (lf 136905372803303) (lf 7231970430594467725324) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162419) (lf 8781713156148537688168) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40134926082057) (lf 3506553) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228210703) (lf 1117002666804314152) (lf 4228210703) (lf 4228210703)) (node (lf 102762974726248130400632852) (lf 1728562) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856716849) (lf 11409817642) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 26939175854089) (lf 918841537910636588) (lf 26939175854089) (lf 26939175854089)) (node (lf 135252682408102) (lf 9372026965513663807564) (lf 135252682408102) (lf 135252682408102)) (node (lf 1728715) (lf 76974940848136) (lf 1728715) (lf 1728715)) (node (lf 2039929) (lf 6936804524210208047140) (lf 2039929) (lf 2039929))) (node (node (lf 6789122479188201341064) (lf 9298059812248247402512) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115691389089) (lf 14966423564) (lf 106115691389089) (lf 106115691389089)) (node (lf 1990819) (lf 6493920523659648335884) (lf 1990819) (lf 1990819)) (node (lf 3514795) (lf 8781496952580097933360) (lf 3514795) (lf 3514795))) (node (node (lf 57727112224777) (lf 17046683688) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710789) (lf 950360687451242532) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 134149814779916) (lf 16846266603) (lf 16846266603)) (lf 3195205)))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 1597575) (lf 1597575)) (node (lf 59927477723179) (lf 116561655005256) (lf 59927477723179) (lf 59927477723179)) (node (lf 8707854107422429315212) (lf 116009617211430) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873069) (lf 828750302298963988) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9597722763) (lf 918841536031588368) (lf 9597722763) (lf 9597722763)) (node (lf 26941055115281) (lf 8265096202707324796972) (lf 26941055115281) (lf 26941055115281)) (node (lf 1728711) (lf 1044951124644003900) (lf 1728711) (lf 1728711)) (node (lf 132506990739632) (lf 1098979474886524984) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 720655664502898824) (lf 1008922877850550356) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12819341483) (lf 1004392885984198664) (lf 12819341483) (lf 12819341483)) (node (lf 16980386013) (lf 8560027915313891016712) (lf 16980386013) (lf 16980386013)) (node (lf 8523833451) (lf 6789194543922755797030) (lf 8523833451) (lf 8523833451))) (node (node (lf 123705863905425) (lf 123155503644696) (lf 123705863905425) (lf 123705863905425)) (node (lf 112713432342661) (lf 14161133582) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 6493992581253686394892) (lf 16443547845) (lf 16443547845)) (node (lf 3490073) (lf 129754720993336) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9463472261) (lf 3342691) (lf 9463472261) (lf 9463472261)) (node (lf 103915460059301) (lf 139651802185806) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843434573) (lf 1004410480452206634) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298226494919463764140) (lf 107762072190996) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5167751181) (lf 13691805772) (lf 5167751181) (lf 5167751181)) (node (lf 131954281685136) (lf 8855365002464456196160) (lf 131954281685136) (lf 131954281685136)) (node (lf 8120967257) (lf 1098994320709419076) (lf 8120967257) (lf 8120967257)) (node (lf 13724936103172250566740) (lf 134151156957264) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10268876933) (lf 94567664025616) (lf 10268876933) (lf 10268876933)) (node (lf 12953559213) (lf 1071972718918615048) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457315920) (lf 7231916385199915925512) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 114852565098911132447113276) (lf 9002803834970951778346) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1351717) (lf 7600923333064909127704) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 1071972719723921428) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 9002776796880513089548) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227943) (lf 134153036005436) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208302727) (lf 3506545) (lf 11208302727) (lf 11208302727)) (node (lf 3288686631) (lf 1116987273641295912) (lf 3288686631) (lf 3288686631)) (node (lf 62127843385361) (lf 1062965522348212272) (lf 62127843385361) (lf 62127843385361)) (node (lf 9372026984762366017742) (lf 91270203179046) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 113809185431691) (lf 16644595832) (lf 113809185431691) (lf 113809185431691)) (node (lf 134153036562596) (lf 8855365006862502707272) (lf 134153036562596) (lf 134153036562596)) (node (lf 1007691) (lf 1099008066416705644) (lf 1007691) (lf 1007691)) (node (lf 8523817079) (lf 6789167521225479897124) (lf 8523817079) (lf 8523817079))) (node (node (lf 10330573011789929414664) (lf 1134986279256391696) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356260921) (lf 1004403881369075724) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925349) (lf 1044909887320621064) (lf 1925349) (lf 1925349)) (node (lf 1148555360443547838) (lf 8707908131370195288106) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 57727112241189) (lf 9298275989428408090648) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262138234951729288) (lf 127558315409512) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388489) (lf 8781496932788888633356) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326259) (lf 134156257230956) (lf 3326259) (lf 3326259)))) (node (node (node (lf 79791760605869320014209030) (lf 3375485) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7449600039) (lf 1135019264605519912) (lf 7449600039) (lf 7449600039)) (node (lf 9003002018649834406084) (lf 950367285863284792) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129454063665) (lf 96767761317936) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44531361882121) (lf 918839888039215168) (lf 44531361882121) (lf 44531361882121)) (node (lf 1515577) (lf 8855446074954330406990) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 8781316786604770230280) (lf 1663131) (lf 1663131)) (node (lf 113643491687329514818043960) (lf 8560136017098110894116) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 7969822190145161560200) (lf 9150503874056812068880) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115557105825) (lf 1004392886386851854) (lf 106115557105825) (lf 106115557105825)) (node (lf 7852597349) (lf 738678309214519308) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 8560172052492199690288) (lf 3227913) (lf 3227913))) (node (node (lf 57728185999369) (lf 113261241024556) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162573) (lf 950363985986175012) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 1098966279539032078) (lf 16040943819) (lf 16040943819)) (lf 3342661))))) (node (node (node (node (node (lf 155655) (lf 3391821) (lf 155655) (lf 155655)) (node (lf 15772000427) (lf 138550008840236) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871749) (lf 1044951123033391140) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 792711605111881742) (lf 1941613) (lf 1941613))) (node (node (lf 84122371432581) (lf 3506557) (lf 84122371432581) (lf 84122371432581)) (node (lf 11142328850567661928462) (lf 1117009263874179112) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 729159) (lf 1062972119954849848) (lf 729159) (lf 729159)) (node (lf 13577312605488242360368) (lf 11812470832) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10035389090457605734408) (lf 1080971125838446656) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1405189058732695592) (lf 9298239993616737894484) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 6510321741) (lf 828750301493657608) (lf 6510321741) (lf 6510321741)) (node (lf 136904835801273) (lf 8560172045895129923620) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269899) (lf 9298113855443775946768) (lf 1269899) (lf 1269899)) (node (lf 869298094524989600) (lf 122605076365326) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7315693605) (lf 828750301762093068) (lf 7315693605) (lf 7315693605)) (node (lf 3293453) (lf 11811815472) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350157) (lf 139651399532616) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929465358) (lf 1044957720237375526) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823917) (lf 1062937482922655764) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11476787339) (lf 1144021517937393688) (lf 11476787339) (lf 11476787339)) (node (lf 62126769446953) (lf 9298239971626505338924) (lf 62126769446953) (lf 62126769446953)) (node (lf 1826967) (lf 1071979319478042684) (lf 1826967) (lf 1826967)) (node (lf 1126035163149394130) (lf 1062952876890751036) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 3422773267) (lf 1135043458626453624) (lf 3422773267) (lf 3422773267)) (node (lf 104466222497946) (lf 950360685572194312) (lf 104466222497946) (lf 104466222497946)) (node (lf 1826911) (lf 8560036922513145774088) (lf 1826911) (lf 1826911)) (node (lf 17114816755) (lf 8560118003799113007142) (lf 17114816755) (lf 17114816755))) (node (node (lf 123158188531864) (lf 864774695634141208) (lf 123158188531864) (lf 123158188531864)) (node (lf 7822338331541218279556) (lf 950350790772703252) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 8560027917512914272268) (lf 7047274535) (lf 7047274535)) (node (lf 3473693) (lf 1044938474622943292) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3178861) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577765) (lf 139652204838996) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192783) (lf 14966669354) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 765702107344224292) (lf 7584211023) (lf 7584211023))) (node (node (lf 112709673787525) (lf 14227767363) (lf 112709673787525) (lf 112709673787525)) (node (lf 1378164161560985618) (lf 9298113881832055013440) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 14564368585) (lf 130856849883216) (lf 14564368585) (lf 14564368585)) (node (lf 139104933028069) (lf 1071986464424575084) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1237015) (lf 131951059927056) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 1004380791624548364) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095008) (lf 6936804508817045258248) (lf 123709958095008) (lf 123709958095008)) (node (lf 1139548161054703836) (lf 846770193803214890) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10773348923200854310916) (lf 7527172385566955733016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874249) (lf 122606553661476) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 8560081960708442816524) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309867) (lf 134153572876356) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13356032135) (lf 3342709) (lf 13356032135) (lf 13356032135)) (node (lf 7449485351) (lf 1008911876090232872) (lf 7449485351) (lf 7449485351)) (node (lf 1728707) (lf 14966718512) (lf 1728707) (lf 1728707)) (node (lf 1144045712696983758) (lf 828755800662409258) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 113259362508938) (lf 17046683683) (lf 113259362508938) (lf 113259362508938)) (node (lf 12819308711) (lf 9298276015816687157320) (lf 12819308711) (lf 12819308711)) (node (lf 1810643) (lf 16376389748) (lf 1810643) (lf 1810643)) (node (lf 16712130791) (lf 93469494558756) (lf 16712130791) (lf 16712130791))) (node (node (lf 88520954929289) (lf 9150449830861283524624) (lf 88520954929289) (lf 88520954929289)) (node (lf 1441187619047702584) (lf 1044957718492545036) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 720654015100207116) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 8560118009296671146032) (lf 3227907) (lf 3227907))) (node (node (lf 57728185999399) (lf 13690830888) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893214411) (lf 1826976) (lf 13893214411) (lf 13893214411)) (node (lf 1117020816129425608) (lf 107761535320076) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3375425)))) (node (node (node (node (lf 1138821) (lf 3408207) (lf 1138821) (lf 1138821)) (node (lf 33538393350187) (lf 113262583201856) (lf 33538393350187) (lf 33538393350187)) (node (lf 121509793800333) (lf 1071972720797663268) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792233005) (lf 103363622961166) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 900799099506311300) (lf 3408255) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7583703085) (lf 1117024657037197352) (lf 7583703085) (lf 7583703085)) (node (lf 581655) (lf 14161477688) (lf 581655) (lf 581655)) (node (lf 132507192074417) (lf 127554087092274) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88520417992841) (lf 927851487487967304) (lf 88520417992841) (lf 88520417992841)) (node (lf 12953526425) (lf 122608163643452) (lf 12953526425) (lf 12953526425)) (node (lf 8389369941) (lf 1098966279136378888) (lf 8389369941) (lf 8389369941)) (node (lf 9187586568371679461560) (lf 11006509092) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 4093812749) (lf 10200875032) (lf 4093812749) (lf 4093812749)) (node (lf 1663171) (lf 1004407180038225934) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 87970326118412) (lf 15906709733) (lf 15906709733)) (node (lf 3490065) (lf 130853695766576) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 59927477723173) (lf 136353133035596) (lf 59927477723173) (lf 59927477723173)) (node (lf 1071978770998051014) (lf 1098994318696153126) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104127590605) (lf 6494019607249497178132) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7453250302387237781643) (lf 11544059948) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132504104607917) (lf 8855337980866691924032) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002143725928598) (lf 1071972722542493758) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727597867093) (lf 12751994942) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5704425491) (lf 7379382255796850196496) (lf 5704425491) (lf 5704425491)) (node (lf 137451571331226) (lf 950363984107126792) (lf 137451571331226) (lf 137451571331226)) (node (lf 1843423) (lf 7231889363602151653384) (lf 1843423) (lf 1843423)) (node (lf 2056427) (lf 11140726822) (lf 2056427) (lf 2056427))) (node (node (lf 303139) (lf 7822194189957278826520) (lf 303139) (lf 303139)) (node (lf 5302198343) (lf 116008409251860) (lf 5302198343) (lf 5302198343)) (node (lf 15638257863) (lf 91268860657676) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 8707908141265799938108) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3342701) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884133) (lf 139653010145376) (lf 130304812884133) (lf 130304812884133)) (node (lf 62127843418185) (lf 1004403883784994864) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735787) (lf 90170691551268) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 918813498284261508) (lf 15033983072) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16443187365) (lf 9298276011418640646208) (lf 16443187365) (lf 16443187365)) (node (lf 16711950553) (lf 1071984268823871592) (lf 16711950553) (lf 16711950553)) (node (lf 16712114389) (lf 15973220462) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893319) (lf 864770297587630096) (lf 10268893319) (lf 10268893319)) (node (lf 1564735) (lf 950349690724188172) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 8560136001704948105224) (lf 942181) (lf 942181)) (node (lf 9335178535360133824700) (lf 103365502009386) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1368103) (lf 8265060162915189489688) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 122607358967856) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751456828358694338600) (lf 6936804511016068513804) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211569) (lf 15838576720) (lf 3211569) (lf 3211569)))) (node (node (node (lf 22541666230281) (lf 3424633) (lf 22541666230281) (lf 22541666230281)) (node (lf 4228210727) (lf 1144019866924613672) (lf 4228210727) (lf 4228210727)) (node (lf 64327135043605) (lf 127558314950706) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 1044928582776586282) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9346855575561) (lf 105564055535656) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819161239) (lf 9298086866831360507980) (lf 12819161239) (lf 12819161239)) (node (lf 1827019) (lf 6936606350433440595976) (lf 1827019) (lf 1827019)) (node (lf 17114783975) (lf 8707655926492527198244) (lf 17114783975) (lf 17114783975))) (node (node (lf 101715631349909) (lf 7822320286348798918672) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115691421873) (lf 1071979316256817164) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925315) (lf 720657313635139596) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 846773492338098224) (lf 3318163) (lf 3318163))) (node (node (lf 57727649128485) (lf 16107044904) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893197963) (lf 950356289404665892) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 127552744914956) (lf 7449976939) (lf 7449976939)) (lf 3522881)))) (node (node (node (node (lf 1138823) (lf 3293521) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 136352327729216) (lf 24741897609229) (lf 24741897609229)) (node (lf 990904631520952460) (lf 14966620196) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 110016824881924623227781164) (lf 765699907515662356) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 7583834161) (lf 8855337969871575646252) (lf 7583834161) (lf 7583834161)) (node (lf 1777863) (lf 1004410481660166204) (lf 1777863) (lf 1777863)) (node (lf 1085498367919587504) (lf 882806692772347960) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 97316510998665) (lf 1008918479804039244) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711688377) (lf 950340894362599432) (lf 16711688377) (lf 16711688377)) (node (lf 1024093) (lf 6493992579054663139336) (lf 1024093) (lf 1024093)) (node (lf 8523849851) (lf 129753378816036) (lf 8523849851) (lf 8523849851))) (node (node (lf 1279072875734843404) (lf 112160387203096) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 97926681115941660810297348) (lf 1071972719321268238) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 1098966279404814348) (lf 16443613413) (lf 16443613413)) (node (lf 3408153) (lf 8707709980683172020280) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292645) (lf 131955220676686) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092016033906830) (lf 1004403883382341674) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368016167084) (lf 96766955749396) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3020038157) (lf 13423108168) (lf 3020038157) (lf 3020038157)) (node (lf 131954281685164) (lf 8855355995265201438784) (lf 131954281685164) (lf 131954281685164)) (node (lf 8120901717) (lf 1062965523690389572) (lf 8120901717) (lf 8120901717)) (node (lf 13724936103172250681428) (lf 1098986071956291652) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10268876947) (lf 9297843639466133225488) (lf 10268876947) (lf 10268876947)) (node (lf 8389107757) (lf 1044957718224109576) (lf 8389107757) (lf 8389107757)) (node (lf 12986944728738600517712) (lf 93467615510536) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675347516) (lf 792726998274670634) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351843) (lf 9371720692151699734552) (lf 1351843) (lf 1351843)) (node (lf 15503843527) (lf 1044951121959649300) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 765688907835981836) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 9003074060844199149628) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3441009) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488486540) (lf 138555109113976) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418129) (lf 1004410480854859824) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735759) (lf 11007164452) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 918828891648401540) (lf 16107724912) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16443220117) (lf 8855355999663247949896) (lf 16443220117) (lf 16443220117)) (node (lf 16711884953) (lf 1071986467847127148) (lf 16711884953) (lf 16711884953)) (node (lf 16443547861) (lf 8560036937906308562980) (lf 16443547861) (lf 16443547861))) (node (node (lf 1253401) (lf 954842291477217296) (lf 1253401) (lf 1253401)) (node (lf 17114341567) (lf 950356287794053132) (lf 17114341567) (lf 17114341567)) (node (lf 876611) (lf 882780299124572168) (lf 876611) (lf 876611)) (node (lf 14093884496544365527102) (lf 1044928579018293290) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 26940786663461) (lf 9150666008041444212760) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044953874296258756) (lf 122608298491966) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132506789404873) (lf 846753701128798220) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227955) (lf 129757942218856) (lf 3227955) (lf 3227955)))) (node (node (node (lf 79790579942186610048679940) (lf 3539321) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449600043) (lf 1135017065582231592) (lf 7449600043) (lf 7449600043)) (node (lf 134704738771141) (lf 1826866) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129722695761) (lf 96767761072176) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361898505) (lf 1080971124496269356) (lf 44531361898505) (lf 44531361898505)) (node (lf 135252682408086) (lf 9298276018015710412876) (lf 135252682408086) (lf 135252682408086)) (node (lf 2056403) (lf 6936615357632695353352) (lf 2056403) (lf 2056403)) (node (lf 66528306077753) (lf 8707691955289546227748) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7969822190145161576596) (lf 7600977371862391160848) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115691323553) (lf 950340894765252622) (lf 106115691323553) (lf 106115691323553)) (node (lf 8929278100447367282850) (lf 6936642381429482881036) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3547567) (lf 9002857881465015205936) (lf 3547567) (lf 3547567))) (node (node (lf 31339370061833) (lf 105564659515436) (lf 31339370061833) (lf 31339370061833)) (node (lf 42336231399437) (lf 1004403882979688484) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 720657313769357326) (lf 15906726091) (lf 15906726091)) (lf 3227973)))) (node (node (node (node (lf 1204363) (lf 3473749) (lf 1204363) (lf 1204363)) (node (lf 59926403964941) (lf 123158724870216) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062970472097415308) (lf 950360687585460262) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127639757) (lf 846764700808478740) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10403029131) (lf 13087473688) (lf 10403029131) (lf 10403029131)) (node (lf 62125695672361) (lf 8855392013067104190508) (lf 62125695672361) (lf 62125695672361)) (node (lf 2023635) (lf 1044957721713770556) (lf 2023635) (lf 2023635)) (node (lf 1990771) (lf 12349341752) (lf 1990771) (lf 1990771))) (node (node (lf 792713258540826760) (lf 1117015865977405536) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12684976283) (lf 1004393985495842824) (lf 12684976283) (lf 12684976283)) (node (lf 14832804045) (lf 8707601867903835865096) (lf 14832804045) (lf 14832804045)) (node (lf 17114833147) (lf 6936768496512700645414) (lf 17114833147) (lf 17114833147))) (node (node (lf 123708011454617) (lf 131951596797976) (lf 123708011454617) (lf 123708011454617)) (node (lf 117111478853765) (lf 14966439950) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 6789140486433576091660) (lf 16443547813) (lf 16443547813)) (node (lf 3522841) (lf 104466221613116) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000343173) (lf 3178857) (lf 10000343173) (lf 10000343173)) (node (lf 95119232770189) (lf 123159530176596) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523155985) (lf 1044957720505810986) (lf 44535523155985) (lf 44535523155985)) (node (lf 9298240007367613317292) (lf 9932767252) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 81000834017446539126980612) (lf 13825761358) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1080969475564863632) (lf 9298086860234290741312) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 6510288921) (lf 14161576004) (lf 6510288921) (lf 6510288921)) (node (lf 139104933028083) (lf 1310800) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 117108257235077) (lf 105562780467216) (lf 117108257235077) (lf 117108257235077)) (node (lf 16980123837) (lf 1071979315988381704) (lf 16980123837) (lf 16980123837)) (node (lf 123709890961569) (lf 792708306576998408) (lf 123709890961569) (lf 123709890961569)) (node (lf 14020088509751603462204) (lf 96768432144426) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10773096719422698307588) (lf 7822284261949826400280) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1646665) (lf 1098994317488193556) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 93467883945996) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 13153992772) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355786375) (lf 3178869) (lf 13355786375) (lf 13355786375)) (node (lf 4228259883) (lf 900825483422728232) (lf 4228259883) (lf 4228259883)) (node (lf 62128917192721) (lf 1062972119417978928) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144046262788374758) (lf 1098969579281874982) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 113809185431687) (lf 16912449571) (lf 113809185431687) (lf 113809185431687)) (node (lf 134153036562580) (lf 9298113886230101524552) (lf 134153036562580) (lf 134153036562580)) (node (lf 614427) (lf 15839420524) (lf 614427) (lf 614427)) (node (lf 8523800691) (lf 6936741473815424745508) (lf 8523800691) (lf 8523800691))) (node (node (lf 10330573028832560988180) (lf 9150359758868735950864) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738356228145) (lf 950362884863918092) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990885) (lf 9127460872) (lf 1990885) (lf 1990885)) (node (lf 1148555359906676926) (lf 8781695107665167712298) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 31339370061863) (lf 9372062965723380514840) (lf 31339370061863) (lf 31339370061863)) (node (lf 1044953874296258696) (lf 129756533358700) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136905372803273) (lf 9002857861673805905932) (lf 136905372803273) (lf 136905372803273)) (lf 3277113))) (node (node (node (lf 79791760605869320014209028) (lf 3391869) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7449403407) (lf 1080977167783411752) (lf 7449403407) (lf 7449403407)) (node (lf 8117540287063797563540) (lf 122607895183416) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312605488510992464) (lf 1044931881311469616) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 44533509398541) (lf 918841539252813888) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737953443865) (lf 9150666037728258162766) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056347) (lf 81372987424776) (lf 2056347) (lf 2056347)) (node (lf 13872496543862660726840) (lf 8707709969688055742500) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1269787) (lf 9298077826646756917264) (lf 1269787) (lf 1269787)) (node (lf 106115288670369) (lf 1004393985898496014) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047258181) (lf 747685508469276684) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 8707746005082144538672) (lf 3293449) (lf 3293449))) (node (node (lf 1400875) (lf 116559775957036) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 950367284521107492) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 10738581518) (lf 16040943787) (lf 16040943787)) (lf 3408201))))))
set_option maxRecDepth 524288 in
private def p28869 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45168498368a287022480045478a5e151a8a0c47510362084440883510da223c44386f90ea619ac39a513f8ba621b289ec0870102009a89dc2b3070d42ae36e90aaa13f14a425e8509213d44e6231839308e144de43686faa26b434c43551338dd61bbc2bb50dba1b60daa898c52f099a15023f7c7f10fdd204642d8810a25f18a420d512d8e3e1d72895c6d50a421d2a894c13102bd449e1a48315070d449625e850b0a71448e3aa90d50a7112060a08480a24313042e086fea23f11a4280511d8b6217925f1c32917c543fe19f90fea237148424051198a16430a88bc595027a0732838c46520e1445628d8542a227133c84d51118e4a440a887c4d72135443627f874aa217142c25f90c302be4426417910790e21e62882c6e70dc615da881c3430e95440628e90ff8e4a1d2a849d093111543a6296850b21d11ca639487270aed43f600f80d4a1f711a439386a6a1f3119428f8480a1ef119424050f5873611f2879c3e7082d43c628485290fce20ac43e83690a7619ec39d50ef88ca11f2876c835106543ae2f9868b20f543a625f90dd0a7102560ca87a30f2d024e049800d0129439e14a8368a01316ac2c79008a1cb1b0436685768f4b04c423187a4a1c7193c3298576a1c3135c0bb50df89ae427285ec52d2179429e25c8463214d43761b390db906620d43f650d989a6177c38850a9a152206a86bc3530705435641590d3911a222a868c5df0d39433e0a882f6a19b1c94865c5230c521d32864c335211d431e18682f6a18b177c34d50c3897e14e2860c755111622343f38366a17f19143ab50bd8a12423c855887f091222044168538a14314bc85050bb852e0da285cc3b107bd42de4098738a16b220443f50b3905a3f92858c0b900e233aa857c3cd0fff206c44087fe903b21c440e50ad8a22118c25984751ffe3f92855c52d0e2e423c3aa887f2153220444750a788ea057c852c81b11021e5a851c72b0dca14cc1aa875ca143133c84c47a588ea207443887a50329427e39c85391027204c43f509d82a205da363c4e10e711afe35f86c70aed426e374870c8f4722043d150998a3a151284bc4ad0e194256419883510e9424e44687e6a123054437882f6a11f1c5c39c463f8a5e18fa846c6cf2117132438641c38076070a844c51f073611fa7f8c3ef1fe11ee60508a988ef301e43dc88790ef116e62dd85b9095d421e2ff865ea10b1cac378875ca10721d441a879ca1030284066507f8f3e1eb283ec58f0bc541ee2c78638a07f04340664745a07e1eba06bc7450b2e18f2069c0d3001e035a83cc4d3095d41de348858f0b62178a83ac5b12081405e24b8499202d1f8e42887e2a0e716ac32f50718a321202837c0a7041141b61c483ff073141ae00680e08ff720a43fd5069a07a1eb2209c40b08261402833c3b307bd18463358610a09b19ac8265065876a009a1cbc38908de0e5a831c1af0b160702308c5ef0c21418626384aea0131a2c2f24867809a40223b9c6b50e271dcc433470b8e161264389505f8be618da82ec187030a009a3c1c87b0f05416e1ab865e8ec71d8c0055059830a0caa82bc59b0c6d415633985caa0a721a4425486190c221ec42043ad871610441d650518712162423783988fab103420385008f3f21e43ea47778eee1e7a827c4fb08351dbe3b78864a09b17bc2d286110ea31564423887910711d263a484eb0ea1412e1c583aca093019c25750478b561792822c5ab0bc5410e1c483990d76218e3fc876590a2218a162c1250d4606d43f987650faa0b12820c06103a940fe43d87ce909f1dcc427503d90f21ee23dec8470c251da63b487bc907b15643b9883ca07717d42fb8500a07315dc01381d30aee009c379815505f5107e0db9037039a156c2ae841ea06f003400781d50aca082281ac7d510f2217a819c5f9041140c609282c08fb31d1431b476b8ed61f62817c38b009e16841d447958716013c2d083aa8edf1dbc3ca47c190f21f0220fc1d5002e082220cc41f09d21062816c3eb083540ae26a83de8f0f20a43c3502990d21fda813c1b7009e16840e6502590961ec643487b0a047161c01b81c6953317fc104463f8a3213142a1463b8c76157431f40e98b261782073c0e7002e03a252eca5d0b8a2a62542ca91151e1abc54250218aee195431c501f8b6e40762f98666a0371b7437f901986d621bc43887eaa02f14bc3ad84fb085d17ae2f589e51446170c510501590b6200a809c52f099a150a2f5c5eb13e217044f745eb8b8a171c52845e98bd6156c2f44d1d83c6075c68e50118a5e133c2a24ff58a5e3fd27f9c5311fe5403e0508239019940362ff86608c031804104500b865e0f86397872d0aed0f6e1f0849707b540261c5847b0b3a0eb2803c5fd0bf61402802c4d502f1400e06d8998a00313540bd4fff905a174e440881a8ba3174c2a585d09ffb144423981931ff7207443887a49ff31e8c409c88110591dd63ba88129fef13342978ff109d215027fac3e708613fce1d884349fe30ec429784309fdf1cac3af4fed8a5e146c2a04feb8e4a1d3a332c3e70829198e6918d3903ce3502194c6650aca198a0bec31309ae05ea0bac17d093605d2193c32909fe0c9a317c61f0c5e15da7f4c6210c6215da7f3c6710cda3eba7f2c5290966141429c4fe3813e028c2804fe1835e070a7efc045019d) (ReplayFast.packedGroup 6 0x106a818c4cf1fd91d9e3b38784911b147c264888ca047190421a5021807e010c23f4ffd82aa347602f84ae911b1b3c877488187620f6243dc153004d21e62f9902090e314a488547a58a221e92437c589208521a62318ffc838716340e1485b8a2e4322428c529224918462bd861090931614836484583c2347241dc1b5206120e60dd9036906b06bc811453d8a5214f2161c1b505850b1e0da82c6858306d416042038366080a1cac38907290e661c48398838306bc0e041c7835e071a23ac46308e911c623184708a7714a429d47558a5a1d523abc52d0ead1d4e2968752885314ac21444258a561092213c52b084d07160d781c4837f06bc0df478f906a1e3a3d4c8350f511d9e43487668efb21a43be47f590f61fd23d7c87b0f5d20a643d88489013216c404482790e221ba3b8c8810ee1201e44088068f9322043e444e3911a138a3e5c88d0f951f963f288448ffb1f943fe48179052205a3bfc8290efd1f7e42887de8f2721443c9455990f215623b1c8790ec5156641c8558904b20ec2ac44e3904a138a3b8c82709c5002e3b8800a8ecf1d9c00551d58b4e07460d881d08a6f14a429b50f5898e147c87a47598a5a1d628dcc4d72371474e0d08546a1bf0c4c86f505180724142837c1bb20dd41060dc90408f7306ec3dc4601837618027f7c5331fdd0e961c583a487570e2c1d546a788d21a9a095c46b025507360db81cc8a8714bc2a141d583720752242c465090911fe232847e8907119424143f1871e0fc21d3c38b074d0ea61c583a8886314c421843bd871a0ef2104c1bb041110ce2988432885f14c421744358a6210d221bc531086d1d6e299875a8ebf14cc3af417d82a205f23aec5330eb91d862998760a3a31334841512d86ae44b287dc6eb21f541d60dc9074883f08dc20f51cf899a3fb28e6c4d30bbe1c3a8e2c3b3095d44661f3841aa22b164436c85670bc505862e38160a18714c41d884aea10714bc88a50538d520c3484d48338c261fde82987f69017221c401c83510151e7640d88868f3716542f247998dd2433a247c7ff079111f629490c3106620bc41a887110ea1e6484143cb8a5244620b0c46500ea130c182848f092212340b0879b0f3a216c41a880310ea0f2c38083910d5211f237ed13f0df9452e26185172295420e261830500ea171c8e2487387b60f642c885af0bc514e62948538812b02540ad448f88ca130c18285c721061bfc247887310ea216c41a88030f3a0f2c0ad8391025a11fa841c4c3060a01d42e3816121061bfa8e5c3e7238d472681382daa38f146c20a51c390da1be22a4c52f0a914556185814122a90d9684983648e471c8c3908576a337466c3855109a212056a3f8c62323851eae3f887aaa38b46bc0b051c38c3215da8e0c51d2261222e37f886b111a14b44458754a13314bc84c47d790d21f5a8dfc6dd237b425437f51bb8dd21b2c186870ca17f14b485f51b98dd20c4c38851b78d9646d618c870a8903132c240447388c611ca8d9c0b9032d46c68c6836ca35f124437f51ad8f461fa2400c51d0a811e3640088710f192a5e2e185c7152d150629785408f1320343c4515d8a2a45728d5c19d2025446e264911aa353135c36586e906261c328d3c6cb0e1946960db82dca347012c0a2518585ba461416f476d801620a43b6509186b24242240c6d5090146861938187153306ec54c519f8b1e15da8ced02707b5466e3458748a33301bc0b0519783fa34828c9c463025a11d28c2c04b039922be0a884ae8f2f22bc28e81630f2d27e609685152309208605c8d828f2f22bc502851d22ca26444fb89e106021e5a40dc83510411e5e261851d0a5e1c9489889f90a8201d426289ff08c61444098815b0f2e220440d919308e91e463f88790901b223440651958e4a0d0c19551918a5a1b748c85033837640ca245c51d02c71c94365910282b7058c245815aa3271aa488151918c8a1a1c3ac90d310a522be1a188aea31f138426c8194a31b057c8c5d1070fd5446e232911aa1eb119487a4103817210fc081508988ca42228c4c837230f1fbc1b6485990b621628c2c0b90331425e24d9096a3071b9c2ea8708a303148c3a348afa28e22ba8bec5c30dfd45ee294917a915f28248be89e10a5a27dc5028a010a1622bc4c882ff218620cc41a87ed222f0a441a8836a915f22bc26b83130dd21b2c16f82dd222e1c3a88dc6c9223544a625c91288903119429084808cc73c8c0fe8662a2ff148c3a6517d941227844fb83510a5a28048928833106a1fb48bcc30122f145ee86d9124a2f30a441b5517791261f3642d87cca2eb07fc197517382620652848c30b212145c62328480a2df1b7438b8351218121fe37d82f585ea21fa8b6d0b50fd145662619158a2d7130c28b846302621abc23a9169a27e1bea860c52d2181459e28e91658a5e13442a0514b88c604c48a55163828604ec0135161895612a417b515f8a421d3a8aec0b90325456e1f38500a28f14cc8a351238a52142438b9122a283143c8a0515982be420c37d508586a614bc84242f5910221b2179c2f3095a0bd28abc7a9106a221a8a0c7170dba118c25b86af228144b6378912ca2ab05448a9c4cb02ed44b6299912ca2a30d4c19d83090705453e27584ed06554536231914b8d5e11d28a4c353061e0e0a8a3c3592109151629784d10a89)) (q (ReplayFast.packedGroup 6 0x1d7c3b086ef0e514c46024930f813a033a986c0a1019d4c2e0258484a613012c027847ea60f15a42b78660a60b06ec193530389ba1092980d0d30ea54bfe27584ed06594bf600680cea5f70fbc0135089898e42226e2c4570172371297cc4c707bd4bde2b285e0a5eb0114024847ea5e7027407252f18fca1eda977c4fb0829037e1dc80df086147c628291f09c6f38dc1ca40b58a4618cc3a640b3816a02ca976c5cd00f24bae3bf8842a5d300f406752e787ca109a8acc6a922b14b96315874ca5c71c9419552e18a36151a37ec4b70dfa11d296fc6dd22d51e163d88784a5bb183c39d52d7a5ae4b7c96e8f33045a36c296fc20d044608846d952dd842a085c6e052d7a5ae3ba46ce821b1db54b5e96b8d9b044e3b7a96dc20d044a08847a552d9842a08647b952d78422083c6d04f3d9eee372c10d8f3ca5ab17048c852d3809a412a89ac759226a1bfa968c4d90a714b3e86a8536a59b16bc2d684aea15f113c85752cb842a088479f52bb8dba4aea964cce10e66339a963c39308e54b163ce908ea12b425429b415f8986209c88386ff0922057a961c00f04114b061219032a50b028494252bd840e15da95dc4b70d5e143c8b4493d927a27fa95ac09319e94ace38584a90d9a0f7c94dd29b07ad4aa63698748a5330cfc95b493d93ee48a449e521fa3821474314921f21954a5e1c98de68ccb18a4332522986120d4c19d9289229e1502859c5c71ac13ffe1a9833b229d26c61a487489323441c894493d927a27dc4d889f725322642550c17f23292a763d190b29367148c314841490e304c4438499193ee24f454e899115423f9441685d3061204c428892ba932324f44fb899113634a644d94991953a26444d88a069547134c2ef83d6936304c47ff89b1154644dc17e92969fff0c4494b4aa7834a0acc1c049918262144455089911fca4aa4416499193222a924d8cfe5256620b24c8caa1154e3f947ff914a927b27fc4fb89b1127a1474392833f06a61d348ca8327015640ca49ec99113ee26c40d08131245214b45039141140a133c7f6893ca563133c84dc311213548a64fb9085141126de85a8738927b24f450386690c76034c91489fa936327fc4fb92b1256a2a7495e89b11fca20bc4138309069226d489689b70dba0d4c8d186a90df2170c4f040b3817202cc1ca800b8ffa002a95fc04701994af64fb92b1153a0c2450081310a223f9441685d3257711d435489f706a60cfc8d144e387ee138a95cc0a7004d4ade1a98380a56b4ac44fb86690d961ba4188870b0e1a126c269833f06a61d2417d858f22394ac695889ff14023f944168a0713224ace2e9914b14094ac64ff8991153a28044fb83cb105a144409892a98ba611d4354833b25514abe2ac87f2a0af17e482b52ad8e220bcc17b92ab8b6205540ea52a98dd20c44944870f05be0b74025859503994a9e184851d25121502952c4e90a814a8e1a486cb07024a8694e8748a3330c148cc529f8142082294ec6910e154a6e021904aa5330c2494bc1a505664a561a9929386760e02948c59f0db14a3e2828536a51b195c2174fa187263e82945c603015a0822944c49b09320d4c17b51a3a32a0b7c16e812923454a1e36e86faa50b157410452838b2e4a062f98576a4ff107c193527d8e560caa93dc3050b861c0293cc4df080549de0e6800d03a93dae0f68f6a953b49dc4d784bf153949de25c84b3136149d60e38e378ffa1eda32dcf8108de38da32cc65b0cb215da939c599075149c61de84aea4df13442a4526d88e244fe89f86f8a4d7050423f487590ea49a68768538a4cf053c0475265813a0332931c4a907bd49861d8842ea3d31e8c85a91e8a4bf1374201525d8dc61a9a92dc049074d12b62568176a4b313f420d5257809249562ce83aaa4a70ebc83651ef8a0a12cc226839323dd47c68f88474a4a30eac2cc841aa49f0d0c3a747bd8ab21ef2926c10b0861492e3a88614a4931b943ad5247892e12ac0bc52458b42412a921c8111061490621d906ca47f16fc37c523d899a152291dc51d202548e628d9010a15f0e4c28690af08e545a68b48474a46f01241d452358f3a1cd2919c09d01a148c644785d308e948be27d841ca45b010c046522b880620243d347478e4a1d1a911c7170dba488a914c609017237ca913c7250a01464e3549192a44b1c5c3a952238c861d4a910c043007a106290fc4fb0836487620a80490755486e02280cca14b42940ad52198dda1a9a90bc4dd0ea548561f68651085d484e2f7857b0b9a184c908c8291081483e38b920d8dba1d4a905c03f011948261c883d6a40f00f420b52058ace1b623ffc7ff08e1480e0a9812aa403029c54c50078dba1d52215d00708560fc28ffc3b1086147f61f58416a3f71b7489151f9872211c28fbc09d01a921ee0aa887aa3eb133c2a051f38e2e1cd28f8c5d3105a14e28f7c4730ba620b429b448f8a1a0e4c24784728eeb1dd442e51ed8dba47ae38b8754a3d3463c39c51e78c121a128f2c8830e71478e89f8470a3c30f9c21751df8a3a151a89bc4b90d5e143c23a90a70ba6124489b51dd899e15223a2cfe10e8a0aaa8edc6d521dd476683f82c6a3af19143ac51afa20e209c26191af2251442e88586f8a24b14642628540a21712341e450c98e3e1d6a836c3e50849410e02683a88ecf1d9c05f50378c0e) (ReplayFast.packedGroup 6 0x1dc03c818f02ae2f3c5d68375265a0b7462c847b0786315a5c8c341000e02c4129812706b6082c29885331722329c6728329272e19a49ca93790f5e1f3c63380f10555329e1058b9104da319a5c8c35b16fa2e0c9bc87af0f9e2e442988533055619a41948b990d4b191c3524b9181fe2e4264bc341187b13c4279832a961f14c461e4a8384ee09d45cc4867868232b2093c12713c51e8665c8be68d4b1914541412798ee2f9c297939d024d149e35184e38f5a1e7c161412786824e245f38ca7000e082c29384a5094e0b6c16e82f9025a4ddc9cb8cb901da331c5fd8b0f171a00cc9bc80970f5a1ed43cf878705860b0405f86a5024e0fcc28a819510ce1e842718c96998f331c664cc9106c2319a663cca7000e082c11d8cc9182e338467283fd0cda17bc9b44cb98a5e06a2653c52f194e0c2c65c4ca786824e246538cc2810314bc2538495034e06a404081789987129425382f8994f13c46538341040a081c0e581c9036e129429782df0d4e32c42b481d3004e04dc65cc1a717cd32c60ea801d0aed329e4f18341000e13cc27884a5094e0b3c16c832f046e0be49bb9397194e32c4629826d171932c6658818f175932c61b0826d1711329e6538c6106c2322a5d4c1d305f12e1e087817896df055c0d34b5380ba2c7e2db81d48ceb14bc08d81a883831a8c16140078682082c66e81c1000e4e6401681bf0f5a40f49c586750a6214cc58f85ff272e199c2d18c33168f015c0e84b1f8382339233ac28904aa094c2988b47013a03ac073806102162f2412e8bca800f070466e8289271614c4003825504a62d1c04e867501d62c84030825d163d2d1e2988533168e407c5a98b8104ba2dfa5a9c26126fd2d1e6208261173119d62988cb8800f070466e800704862dbc58885310a66407c5a98265168e00de0538674800f070466e828927324e2c105825b014200dc3d687af207a1e7c3e78ba9000e2cfc66c8bbb173209941348c2d19622e1c661867b198d330e29882ab187b036c4f44b8786c20b9c6454007814214c49cb8007163e099458a80e702162c62003c5ff0a6214cc33385a3272e2eec6198265170e074400382c0977714c433a4ba98a62329c5969397184a09945c6867580b203aa0e0ccdd27324e8433a8c3c806f06bc0e181bf0382418c01b85810b0e2eea33ac2431752082c298826704da09ac6618b9f01ce03b433a82aa9987330c5c68b7f171e0d841738b88998714c4073810b26ee2f2233ac6750cde330a61eccdd187a4e82621c5a50b9930f6298826304ce09b460c8b8100c202740754ba9835e082c3e887b1038606fc0e0802d006e15e42c0858b0b0e2eec1218263187a2ea4621841108f64b4a5ddcbbb19994e8666e82892716094c133826d16a64ddc5a34cdd98ce4e2411c8b74997304240734009858e002441e4bbb96762eec66e8cb908f64d5a9cfc0e7173d4e7618581a6a73714c4299868b06514e669c58c16a72f14c42999382a72b2fac1328bf0a70717fc9c153938a6214cc2ff85ab0ccd4e2e9c5823f16e94e46169938ea7174e2c5ba538f82f2069a9c6c7110e1a175487243a9861a1b3c1d4528f89664a3a9c5c24d271313cc278832ea70f09846235385869e434c3ab53838b6e199a9c0c3f914e14dfe1328c18a6fb1df43e8537b8b6e41029bcc033037d4dde29880a700c203aa9b9d3731906313c0f78bf6a6eb135c3885373a6e6316c0f98bf0a6e707ac0fc8c08a6e30b7423d82daa6df00b47f0536d80ce0184218536b8bf208ec83753698b0e4d949b3d0250c254d960198fe08a97152c2a88612a6c713440ce9082a6c319343ab535f807a0424987535ba6b62b5c2208aec95a7114c569535d887a110c56a4ad3888e1164569535b8876113456e416580b605949a146c98992148436490eea6b319541db842e8c4b147c1f38625074210529abc3d30b26010c1d543a989ae050487c83a90905457623a8ffb22b94d5625d84410a6d14f625d853ca09b15ec826535385621a5a9a8c34124f94d3e2238643090e1d4c244848d0a6e490c21244879126225440890ed084a121c29b534d9b823ba41188f7287531ba40a8870f02f2010c2c983d307514d2e2fc859b048218e29a4c23f008e0352691c5210a46412a689c5990b3a1d2226dc4db03de078c0fd8d1289b7136c0fa81dd1a454d169a293491ef1136e26d8d16a6933bcc1168dcca68f3bc41168dcaa68b4d1478282231bc14d1611082271b5941ae83580ce952f2a5c7a48efd041a3dc254bca97041e08847714a979dda085479c4a5d93c22a5c52e8aa4a68700fc04853418862198299fd33f1dce36fc1168f4ea67f4c7c10d82151b594c7e98f8f049b4b369477d82171bad369610d82151b494cf67a38db7045a3b8299dc22d1cad4c6699d93191b6608646d05319843e4c6299dcddb1dfe085c7a55339a672086c1168ee4a67336ec10a8da8a66f0d6c156819b12794cd610f8fa8a6674bfc3a55331821a10c2997c00f003e0512996c00d00320512995c68b20f9029605280e0a653008c00a80d4a64f05b4045532580824c8e2cd81cca64302e4083531f9bc2085c7a7531d833e426298dcd81042a35f298cc2311dbd4c5e7f1921aa62b1e8c0c851bd9b324256765821f1ce93b4e84a86fe89b707a47694199897a170c8de85388323064426d8198a627))) (q (q (ReplayFast.packedGroup 6 0x305c1ad852f094e12549c84b1d965207d46414b198efe1ed258ac5650c712c465fd823318192c3e2c58126961b049435191d8857f1a4415f486799220d7465647a187ca1c5c9a7469f8d3e1e845f881f116451e860fb81eb16391a7e6278bf703da2ca2308cc9103f23352277ccc91959138e50883931415129617382e088f71a8c09282c6800f0d0400341278d460494004d1d9038d001e0038009024e0c2459641278012001c14884e3094a049c0e581c9036e0024144847b000e082c4339389040a081c9cb83390fc21f5c27781d319621a7c5ee82c30d862c3463944ef83aa15a42d8802702460b0463481f918dd138e04084a599860c2c5878be6824f00241448007024e129427181d71749138e0038009186612961448bbb01030b9c61e4009801232442779389094e129400482f9272e06ec103820508f6082c27181c9039608dc1208c4b18c2317c30881d519622f7416c8081179d18462b485b103a6009c62d81230c220b043eb884a89c7305c25384a500124e2417c81bb040e0814003820b037a07cc0f88bbb05b60b7411d82390f42300459d8b25162216c42c88587006632c40e3869f09c51e8602e803f03aa15a42d88027199a2d9c63781230b0e00cc160907f038d00262778c67000e14c4299800906521a3c61e938905ce08dc58c400980120ac43d04b0d8a6214cc541cad10c9a2afa30acb0d0c9a2c02004cce500120af4659828118410026105938905ce08dc11d82391866305c6708bc318ee2dd40d885a9006617bc2c382d1038e339c3d687b70d461e7c00444ef8a6214cc277861518ce0abc1bf8be28c2b13bc6338531055a0dcc1bf80e716f20a045eb44ef98ce2dfc0dc8b3708f6001c29884f309de14cc15682af0652185458a8a83191630440e48245164202bc66881fd167e01740ea808b0ad2009c09b9202964316c40ea801d0a6214cc19481b909e213bc0e582470bc618148728bdd19612a0e59b8b7f000e11ec30a85310a660abc1948b2117022a0c5c74b21800e11ec5bf8615050209e461d837717952c56003847b0c2a14c429982af065206f458a8b3316422d740f98279187d2c8600385310a660abc1948b330b62075402e8b2103e22d7613c8c36964309e45904b339666322a30ac5310a660abc194820b046e08ec11c861519163044599c1f303e233443f18b3e8c2b305c5998c8716ba17bc2c38033038e1edc427861507fa31fa599c1f303e22ccc02e81d50b622d9c66680330bde161c0e387b7109e18541fe8cc096672c4459d80330bde161c0e387b7109e18541fe8b32962b2e245be81f303e22e4c3f18b1496ff2cdc00385310a662e44157832916fd2e3e5bc8377171d2dfe5e88b7f173230b41388c4096ff2dfc13f827317012dfe5bf827918312f4611b8bd1186609fc5c481d916f92f466168c8b03b230425c8cb37000e2e0c6278c1b03ce316c13f827118c24e4c61a4b37800e14c406c80e7055a313c59b8c1b03ca2f42433cc5310ce2e4463d4bdd89e212943534b378a622cdc5c180e7208216c41848c5b189e07f45e8cb23021e2f3a59bcb3717a22e4c2d881d5061201745c481f716292f460fc830917112cde29880e7208216c41848b37021e2f740fc8bd0966f30946028b36984b07ec0fb8c8298432e7c0898be6981317bc309447b88f630f2602c1f903f62ca2587c52f034d11ee0039389161e0b9c23d8c051866319c0eb8c16980b4e24587847b041608ec3528c1705a22f0e63b8ce1178620d483f883a963330cc60b81dd19a92c3e5878c91271211ec58c4c01980207f40f88c0898032cdc0f98b1c97d700fc0474b19a712001c5f584a7094a0be460b81f303e22c625f5c007197211ec5dd811b17932d140f88c16978f16c46584b1996321f8c5ee4bbba6e62eec5e38c4f03b207c46024bbba6e62f245f84b0f800e2c3c1848bbb05124dcc5e38bc997ee077c0fb8beb0fc62c725e3c1d703d607b461087e316512eee1848b0f0e6230045e48bbb17e20ddc5e34bc9989e0ddc5e84bbb800e07640f88c05055a0ddc5e484a505b60b742cb8b1900ba00fc0ea8bbb011530169b98c1b0fc62c8a600c0071922305c60082ad18cd30063528731094a07640f88c3305b62d1402e803f03aa022c2ad8bbb8ace16c49ba81410db12eb602e81d49723077c6124b2d992207dc0fc81df168a33543f18c32961f4e2423dc007048208dc23d8c330d4a0b3c6338c9103ee07e45a2805d03aa16c466a486798a631ec0fb81f9165a327c3f1c05d0fa716c40ea46a5a59232b223dccad18ce077c96482cf1921049e23d825527264e5c093447b8a6214cc9cd901f024f049c23d8beb03de309a23dc1e303ae3022093cbf118b6077460d4007824e2e44587835b041614c42998867000e1f8c3e986a518cd001e0938b9108f60d6c105800705b2339c19c8b9108f60d0427984f10e662eb46704007800e063c5e14bad84820cba587c53101da2c3c9cf4b91992e049c29882ad06ee039c49d8b0f16f111ee64b812706b60d0400380b1041614c429982531722039c05380eb177603b45d6847b0d4b0aac334832919ca14c429986a4974b2fac1338c1088f7014c07687d10f621df49bc8bfb163a00a403b8079031e055c5e38ba506ea4cb416e8c0508f60f0c6004bad80a603b45f88c53164600cc9bc87b50efe) (ReplayFast.packedGroup 6 0x165c36c4c739e9e3cfc1108ee698df1c7c3a647018b8e14341c9870098d30d547f74c61855e0e0262fc61d0aed316e1aa838298b33eb47ad821d1f9d315e357860f23e5314e1aa8380989f10ec55e4c4b87620fba1fad0b50ba6144c25b86af08e20fd4231497386120d4c1c082f324fe0b6a1fac3f50e6911362268972988f167c3a74c41852e1b74322835116b930fe006800f01c130ee26690b8987313848604c378e76136492f4c3589860c0c37f42f58df20bd439a4c339dde2f4479d40c598ba332c3398cd68183030406280268e0312dc3804c2da0fa163c58a4c279b9611bc6ba4c258aba15942f3414d829a04aa256c499095930860dc82f898373db47bb846f1c6530661ef83d91307164c82547ff80b200f4047477588ae114c21e898288c7118c286877087934b9c3ba868680ff1ffc1e4407d80fa000403f4701a3c61c02608c8e111ca009a606c4970a85301628692c6980306e46584bc783722f1a5fdc23126d12fde28a91b297e3130c8cc4bed896a42ba5f3c4c324f5123e25a848e965b17e45964be395a64d6a5eec44726b92f5e01f932697ab0d649a84bd1841a4b625e5c31725452f261ac927c97870d2448c4bbb8b564caa5d2c0a12691070e1849288835f06bc0e14849806a21225cfc52d22811e9626287a49733134498e475f8e4a0d0c8954729886a10cc1dc92fa8dd71bbc375872921c61d7a491c46520c110ae22083af084902a628080a9085521fe36e887f211d246e980882a92331b2c3a448f991ea23e448d860d124523de0ea82f891eb23d4304860f11ed23d648c860b11e92e4e44790b50e692e46262851921dd2e1e1c7856f071a15a45c34b8f87160e3c8e34b8d87162e26265926a8d4b1e743524b878cbe10ba5a8c65f086d229627f874c908b22942e088a089b7136c5a888451dae07b46934b839b4a4cf25c0c015004626cc06a4b7f837a4c64117933896fb0c8c28049158e4a1d32457c6f1115d243e48a843b089a243a48ac915088224324d9c38b071e26ca5b7c38b071a022426a83d896d710e47d04b61871e0e349464b558c560d343a44b5189b6350477681db1e452a8e1c5838d15452d3626b8467071a1ba44574b2d847618e2591c8ff072624021f7c0dd07de10c239ec7a3216a463c39e4b1d8a1e48d423a4b1188ae479a3d2c51908fd1cfe05b80b913f51cde25c87a48d4b1cdc26c873e8ceb0eac20a40818d4a0204003867513c11a96308830901022eea1d6c0490b320eb2308c081000e07144fb861116461a946298bf1042a08bc61a886718bd1a960408007038a27dc3088b230d4a2fec107822917da219c60646a58102001c0e289f70c222c8c110820d16aa219c61c4675982e32b41108c668c23001c58886110d4a07342ae8007038a27dc0408209014219d2352c0070c2207144fb8081008e19d633a86a48c23001c0e289f7010218440e680470096010459686a5979e2f541138b4c8c2313c4272859b0b3e16543a586a50c2229b2588c007038a27dc0408b1094cb29ac53286af14d92c466338c47041e32b2040c08127111f662d8859524ed020661e852f17ce0ddc040939d198502065f38377000e07144fb841f010232e408c811b09de0adc4f1869116391ebe06d8a3a89df2c445b08b51045e2daa0e2cbe70fb21ebc0e284ee96b306ec197486781424b020e2c1c502322d623ecc1c506b614bc43387d917cd219e0e2835b0a5e219c18e8be718ce311c0d4810b04c22e7a433c7af10cd2d9e02e808a96bb0dac84987588027004c06a4b5986b632e25aacca318a608945fd4b45808e4c8a59fc55d03991f6608c81a88d3f1654293c0470399129e02e811c838b07145cf869f17ce149c3d7835b10ce13cc27887d916b214bc253849505a6069c5c381a88d3f2cfc5f3452797ce14c42938b3b038a2e7a293cb550f5e07145cf85310a4e043c073452786b614bc2538495034e05e416982d70d3e2d1460b8b7518ee339c0148527037d2d563d781c5167e2d5427984f116b30cbc9bb8cc296ab2e245c6836117052cfe1ad8cb9038a044c5cf4b3b8226039a59bc6a3058d1f6659b87d916762fc4108831d17d92cee1118217063a30d259bcb5916a208841068b61063a2d52591c7d916b22d841108b508fb31f645f8822717f52c8600b82088fb3088c1168c52838b07143d7cbe706b619d6297939c838b2f9c0e284ef0f5e319c18e9386838b2f9c1ad867517ce0d6c65c835b17ce2cdc5918b210a5e129c24a80ed034e055c0bc82d716ea339c60b8b450b1600cc3ec81c4966f0d6c5918b21000e2dd460b8cad045a2782591c4f309e22c8c197841f19852c861ad8007164213bc65c811b165a2cec0db82d9230a16546488b4503fa3352590c35b000e2cdc590835b16462cee5e48c90964714bc253849505a62c8a59bc35b0a5e18440d38bbb000e129c24a82d3166605e2308c61118cd2cce2ca8b24965b14bc2538495271d2ca63c180be964b01040e64b11962208c41168ca29647069c33a81789643046c15a4b1d98022c745fb47af96ea1ebc433ccb318ce0d7c64847d980aa2c8c3da47af86b632e4076811b10ce2c84648803306b6001c5a281f100aa2c9403b877b0f5e4de40e28231042e15e42c0858b19c2311c66a8ce70bf21a443ec4b258a5e2dba591c77f00ed219e4338cb29643)) (q (ReplayFast.packedGroup 6 0x3a1a852c5930bcd15160ce8544a0c313548308027010a0f623b7c19f0a8904fe8528c048273022426a851f0736422409f83d90272418406191fc82ef05dc9338174849b093434f46bb8d2217a209ac12508de1a8c09a876f0d751e4e09a8793073121be23786a310dd3c960ed81ed1e494ece6a983c51f494ec61d983dc81a3008c00a80d0a75f27cc4f7860913cd3b4e25e8ed2a75b015401480ef00f136862bd85a7078e19dc2e64d9d9b4236729d5c07308a2357a8b8c4cb22e10146263805097b7067c49e4bd997b22f6c28053a9901a434c9d053a789860c0c37d4e558b6e39529c3c6e70dc615dc35f9386a0c7434c406864d20c61d4a9a6c42f08660ee40704e559532005c0ea4da989ae1c326d0cda11b5208841118dda9b5336846e4822d269936861178231044a37026cecda91b423674119934c9b4308a46d04da99dde36a41138efe9c9b3954709846f1c9949c62dc9270a74b0d3448c44278a0e115429d410387ca10fc06d84270f12040a9d1c35123ad4e862148427091a485a5aec64d06a20a545ae539f805215ec1ff939d878a0e529cdc5f920dd4a4694882de99830bcc2b386ed198130860a886e90626308200dc01b004203829ccc33f2199301625a8c048fff04243ff515d8a22457239ec5170e794e5e2db90869113029c4445395825a47c29c9d35700860eac2ce870ea72301c46af49b789c226dc3f44da184563682539c82b0a75255e4ab807114e5381e38b873a9ad735ac07d8e069e17156435a4aaf8e2e1d5a555caab1e162aba555c45915554e3e305873aa1f3132487c538b8b3a10529c4c01d00460e340708430a70f176c385537f862e0e02831c43b20c54de62ee937898f7011c63d53798bae15da9bbc21b1e7d4dce1458368a5234a4416d536999ba20aa9aec509211d4d6e0429004a6a318cc3a7534f90261cea3c9c7930ff14d263058fb8a67b0f9c219462588ca14c41f393590c49456e298915aa6570abc1045159a11243d40969158a64f1fd442052d98396096a8fcc3e724c141c68fc84188c4b1894838511f8aee0f8488f512f876e10d2796c523225d3c2e22c92d89abb357478581db1e5944fe89f84749557111c555531d876e12ba984d2cd0bc531fe2838c7e989f114c6275301826211d28d1c34323454bee7f180d487ef0fdc23152f5a1ee1214263902e8dd71bac3ae52e788b2114c55452d988822af2968c59920954b2610c8e68a58f4a8c1b3526986863ab20afc15f0fd546861a186f1234139de24b843091173a1c1b08eac90eb0d8473b453d875e14f4415880d24811bfe93487ec89b31b7444586ff09b221d2445c6dd1115053629180c90c66446209bc1370299480e25e9202827f135409f8050a4071f9c3f690d321da480a960c7ef222d4a8e3f487a3231d4a6e36a9064986f0ccc61b515f8daa457a946c4eb0eb94a260c78d98a06f0f9c81b50fb8562096a871c0df20b91d6e3ad90fb21c549fe2cc859721dd46ce1ac91b2a3430d645e491a10ec10bd638b86dd05e949f63058ea6a2af145c19b860f23c6455c39d4a6fa28e29ba64fcecb193e3b1293dc5c10b8e29a293bc5650c6d49b68f690a9194549ae8769354a4bf0e6c20b52538d8a486280bc44f202d494635784c0a48b0da491ad1ad032d21a605c839310d1261e4c38975072625fa901d2d1200d05360c2814ca3e7494420b51e7a02a3b2a2acc55910bd478e28a80bd032d2cfe02380a1047e2cfc10451d98b02071a84ec30b2139471e102832e8a9f0b1c2a781c6a043039c6ff4f23816e065a61bc2a306d9222603080e090230e4c40891c480a30e7c81092f52612014232bcf230cae13a4275842f09521d6a3d3c6090a2e02e422b81970f4e1eac4048889186d471621c9252a3672f2419381bb20b9466625e91869947143c65140838736131c830808307b1303628d8c0d23c10e861d08b90a30f142429c4877a30e21da8a6c2a706d9130622784c083330c040cc4811902245328bbc393229945a63c88822898314341c985c10981453625b850d08e145066e68d4501de382a89ac6f3238931ee11f8c7aa2431bc4885c3590ec140562cc83a48983130480a50af8da61b0c2bb507f8eb245dc1424fa1876213347f783d70b3a3e843a75019896e49b280ac471103e174c80a886d2215180e80c86fa87e3180c1f8507187c21402202c80b080941962629070a0c712348364881899a2202830c38d20c9407e2df8feea02f14342e092c7091e174c246886d22413fbe1d884cd253630ea7d0c5990b1e0f5a661c87b1986430a791c657202e1502776c20d1e093b5e1f284628da31abc39c46318da218c43a74e338e3e4b92408c811103d372e2b085690bc517862b085690bc12d462b481d48ad715a41c6856f071e2d422b1c5630ad6178a6d2c4b722d1339e04e8ce099cb08ec31d4ce180b20382499c9ab00e624ca66ed0d30eb13366027924499ab344c1d24cd18c8a170c89a4cc98b2e2cb2663c09d01c1330e37986ed1fd115c62b185710c71329e2e08ca69983075403282f69973088478b4cb3836e06ec1294cb18932126c17c4ca785324642651c4b72299327e2c785e10aca18d264bc49909360bda648c0590115322e2ae856d0db1321e2cf82450a4d320e11c8c7a892b12542804c7f87ca10ec32684870eb131ee05080d098ef) (ReplayFast.packedGroup 6 0x33275ad3b701993ace1f980d29d3b027481f4e97843239d2748d03d168d389e3fe878100f5343603d877b0f021fd43f283950c1a17324e8d42f1b12360410e8d92939b391c729821d1c9524c62378eb88d771aec11792c88d7739c410a8ea68af31a4483d42498d76092410589cd285e274459282d5204e0b4c2bc8931043e39cc73589d59c2e399423782c5109124c675a8ec91c4e3a4401a893093a3343410f8d02939b0924105859b164a3442498c46f058a02f41cc424984921aee73a82171cad0d261a48e47045a39a21a4c21b042e392a124c20b049250bc2cd93230d7633644e6821b04923a840358e1f1d3a0b3ca188175126109264e689d10d76509c10582d313aa0b2416a870b0d2209241a4863a93ab0b5410f8e2719b23ad4a118ec8939b27541698e971cce275435d8cd91cd601ac70b817502b20b544e68e729d2f2754a13820b06f20ad24ead42f0b36082c9918eb31cd1274635d9427041642544e889d51cd23a5c73982d91d653a5e4e8820b284e1aec84a89d51cd23a5c73382cd1d67063c70b4e978416509c84a89d1286639bc37b942a93ab336473594331cde01ac16982c905aa385c0ba8e671ce611bc0ac86f713a927461059427212a50cc35d8cd900d6086c94e94351d423adc75982d3059238840ba8e9702b21bdc4e85435841642542cd86bb26463a7471654338d2230b24e8c9d1017624d274ec21b00d6508c75582c902ea3a74498c159017a02dc49849cd88de250c05d89cc8d771aec94ec2d51cea086c75646bb84161aec94e942f286650ae05b942aa8671324a199027090550ce2cd93238096073294ec6bb286650aca1393230a42082c84a863b05924a72991c2d325e91aee99186bb286703f475f53238416012c1699323285d50c6733821b1d291aeea13820b0d764252a17d42f1ce2086c753542f8466087c734542d9da23b1437b8e9e8d771bd48138483098e1aec75c8ec51d7e0f141fd896ca85702f44be5429a85236041068d7ca853088c1088e46a84f5084a12cd991d0e084473a456d8ada18f2a11c46f016e250aa10c20b01a5507ea0f822b043e398aa0fce7104223a02a0ecd831b26084c6c05137826244daa0dc14120c93f9e26692a524c12fae7f38bea90332064602530b809e4c2aa0cc34b25c9505e1d784450851485e36e9216a82b19bc33c8cce98c731443998c62a8271c8490c52dd8a2e0cdc96e5217a6aa1934415880d21a6485c2155411826211ca9b4d3690795503e35791f09033206440691c4a0230684808540d834218fa405c80b0e75502e1818f98a8130cd42ac53018a224c028f2c81d09c247928c5d18b02b5501e19a836ca2bb04c425c915c80a3050c02850f98d9e43e2a02c03d011a500e00b80cea803146c20b53ff8a2204c40c950638e2e418a8b1d16321ed4ff62908500a7f7122429c53f9833a42829fbc4d7063205e24e4c5230c6627229fac0db27514fce0ce926ea7e30efc1c984511b1e496c758518990a20c048c452c189ce12ba92fc35118fd430e9608896873b134c8614083873a13f4276908924be04a4061808322c50e7627e84ed073a031c20b53ef89a60f7a9f6c59526114e760dc82f29dab15fc9ce4d5da7da3b540f48d5ca7db06f40fa8d5c9ea31b743ac4d319ea20f146984f2f9e5e09fc70853eb8a3e0e6c20a42739f763d3c1398f28a4ef143c35790aa827f0bfc0988075027d44268848538a2031aa483c50dda1ba0f2a83cc3432201262e14a898a96472c8c47d48af8a6622ba7f3c14f1a393ec67d88e489f6b156c93b4fb19cc6085c6c14effa4060da2774c5e50bc61ba483c4edf9dbe3f9c7d3866b1f513b7e7d58fb10cee3ed25e8cedf25b62f447994edf9dd23bfc1098ede83b33e6478281d91e513f8e06985231fc54fa67de86f71f654aa631192a8a4f31944930525d8a4618cc3a346c18aee178c1f081738d8249720b4c17302d212ba834c02d168e41a47f048038b0e08c49b247a9866a145c05c8e07110e1ea44019279032d4f9e40690d320da4f962468752953f183c3048a9ea71f145c19b938ea7c7081401353e18a46058a867c6e906a60c6c86753df834a0e0a9eecfff0a854f6e19b91e2a7b30cdc3078dda98c30d2c63053d786ae3e7a85fc717217d4f561b98f9ea74b18ac9d251fb897a47ea37fc6ff06d115661a887170a1212fc9e58539224620ac41686e10dbe434c85a87570e761ce432485830ab21ae29e9c34d1c654f4614b92d4a18f1ba486353cf80ce07529e6c6e5221543c619a871721e2434c85f4085829e021480053cb8dba0c0c860538b9f723c1410c8f4ea43f18a428e874d0e92487c27d938aa793147431589c98e4a0d143a6496f8a3a45940d147c78eda1f1a4abc6cd0b1e1c2a004c54d0aaa002235ec5890d7924ce499895700ea01bc4b74933926627229e3c59307554f161fc83c30729218e10586388d7b11bc1cb88630d794f0e237839710c61ae23e1c66d08c3108c230454f8f861ec43eb854ea78315942f253bf82a2135489a53bd9ace360413c8d94a77717c410153b98c5a106283ec69120f9409681281c6a14b0f4c85242bf9ade04d46c2424984920afa9dbc017001e023a99cc24116654c6600b800f0115366e98c9339046608746cd4c098cde30229dac0390f25499e988935f07b147f67568eaf06de)))) (q (q (q (ReplayFast.packedGroup 6 0x2e42733c739216a470a6cdc38b002a0e3c011851b1fda473c26291f3082a18b40664ce981b633a25bfcb7f1b3530461c58015004a008c00e88c90d92304271ec50b0a2e144473348a3872604c471e489d91fe068444e48a1a6aa14ec45084471546228a733c38b1ccd38a63218e289ccf2484364891c9ccb0bfc8a64e6387161b3c5c84e5f8d9e273272ec1c51699396e19d82de9cb34c1c8904e47897a503a5b5c519171927362658b6a8d771aec4e648a589da2292560c6471581317e3138c5e9c5715f41e283969c4b0e1c0878ce09c3708dc59246eb86aa1baa04ec09d25fa4bca404c809080138660a091529c2b461c24491ea9c2746948c24e058c864f9a6fec29710c137ee1a190cc90d721ac86993a29bf30ebc2218643260648326fbc6c328253656503851d22ca281c6ca851d254e068c2a34d958a3a474c3cb4d8b833a150a6c3c51d23a53616392832e9a0b11746824d8186523e3a6bfd3012822342e2c48f0a9a0b0d449e84d018dda0bda5cfcff903212dae0a0848295530c3c265833b1ffe05048e4847e93ab146c8b249c7828243e2432c51b206d201640284028f53182422b87a890c345143ab485f808a43f40a2483f860644da3fcc131173d1e4e26791310bbe436428c92b28f13146c3b74765a09249c203fc4b5072610e41d7807e8d7b04c40388c0522d24c8235ac0c7278d199629186648c731b9c2ea87108c4b02747ef45d1867e435a2e4c19b227510a60178ed4820b01c41d780db088a04143c484288aa73c7c70282711e6512b60ce91dc894f147c31243998b221b641b7c5670bcd0b4e3268102858b0efc80a8b6a857f01541e2807925d61742100c5f30d1a18e20bbd34d01cd04d62c9923680073a5c72b80031a063ae2005c159005601ea001ce970b92000c1648e5680073a5c72b81770016172400182d305aa3b0c74d802f1c4a0564747846f0b0a04d2001c177005e17242c28003043e0b4c1268d871ade056416a8d971b0a11bc15f812504010936105869e826b049409a82018c1e1e4a0bbc00b0b92000c10f821304161af40bb8ceb0d3e342a0bbc20b166639fc6c882d5022e3b0c1698e25058a3a3a005c5c90006087c1098e970416002c1df83c5078208040bb82c91c9235f41bc824d056908061698e491afa340412680451d6905de00583c5077e000c10f82131d2e05dc7098cfb1ade386402081170126023c256805d029e0be20bbce971cae002c1e283bf0b92000c10f821304160b540bb8e851a1e08046cb417780160f141df8003043e084c10581771a0e39e46c38201808240fa0bbc00b07820f141df8003043e08046c786f708de011c12682c51a0a023c049817700ba053c87084cb0eca3962162c46f0072161410582c51d660e62126c1171a11080600583c10006084c73e400b8b92000c1098e970016392416a82d305923a1470c84a71cf1002e2e480030d7a0e44303820b06de10640238c87039a0b4c164855b00160cec15a400b840216fc2c28391071206cc08b810d07b605d435a82710ff20754029824d1a0e3a6470e8e89005e4f14092800a849b09347158d0f02b207f44d4424d8dee154c67d8e1b0d4609323fcce5b1c2a129c72f46b59bfa37dc6fc84a78dee154a1b7c21f041620fc42f8d8b06de0ad42538d7f0b4e09c46b3811119d600bc0f486b4894f217c6c587f91ace09e46ca85b7094e07523fcc5bf072204441738ceb07b6363c3fc8d8690bf09bc13b82751afe36549bd8d66907f082c069820b008e07342ad82c905a616fc1c88117021a05d41ed80d5002e075441f867707f22b5c53889c705662aa417f8d0703d2396a41fce5d04e237ea3fcc1fd27011af674b8e568d6b1ad4748883e8d6b16142e6860d1daa3a443f945c98d6a000a2a9c0390b0a0e5c35e93c30ff6182c2a988430b911d960f38a868d6b0874756424d8dee161401781fd049a0e54307860d0d6a21842e8424d8ff21fec3b288430d6a182c2e840039d2e181c1058e47049a0efc6c08e6b0006399c83d89d11cd208a47319095059a385a001cd811cd6161412683bf1d2e391c4ea86071d2e391c12683bf1b0239ac2c2929d1ce6082c4e88e690d3e1ccc73786f71cca1a8c35a885f10ca1e7c3fd8e6d072a000c59b4e6d9b0239ac1fc8e6ca12b00e484a529d8416167c4ea81cd008e274283dcd811cd6161412683bf1d2e2754723439780720e5a4eac9d505a600e470b4d819d2e391c681c20b204d275616982d51c2e39cc83d8396849b3a5c72386070416409c735824d1cde165434f81cd13a2360402582d507fe385c739907b20a109364ea8d031d2e391c10590271cd6181c1e2824d05b239cc16982cd1cd2399c39981fd0e9229da126c9d51a063a5c723820b204e39ac1e2802f049a181c70b909513a2360483d939e83a3015c2d381e903a141ee16a907b1ce542568138e6b0b0a321c739907b072d09364ea8d031d2e391c303820b283e398ca0e82291cd209348138e6f1cd60b4c16483c503f6385c733817502b226a283dc2c51cc9275674b8e4704162ccc737857b13aa398c1148e6904160b547398b331cde409c73582d30592399470b8e670d4600e437b93c3078239b24eace971c8e082c0208607164a167c2d08e731cd640fc4e88d8105a6275281fc1171d6905ae02d816b01153b260468eb7802e) (ReplayFast.packedGroup 6 0xc3c32e8725067e14ec276890c8cbb0cec1af914711da239407188cf0312009418788c1097612f432e88bd1d1e2324357939505bd197638b80e3119e230421d87528a771c949cc9419117a22c45c0843b017a37aa25dc4bb228e23b436e87250ade008c1a185370a7622d4a0c835304120c9a29dd14711da1b7435484bd10a220bc413853b0df514de2918fff117a497c45a44bb8d521bd42b9856111ca1b645c68e6f1ffe23b445a8717066a427a012c35f0312038c46784bd1182227c01288e50a12197429b882b21a612ec39ec64d241d19fe18492908cbb0e2c1c784490876110444c88bd11723a441e588ad116220b41828337226e232487a908927d61aa409686070e7900964678025087626cc45e40258976227c00a80250cba22e478588c9028a228232ec8cf0a16485a25dd14711d90d7e46080e3119e235c2238189097a12ec8a388ed0c860d7c4728509259e488a1afc6dd097a142c29b8ed3105620bc41890d3104e21643ac86f90cfe1a1c1af86a90c0e26c445a45e18d5e273446444bb8b8622b2071c18901c622d425d853b860222b225dc4bb11ca0d0c539817f0e4a147407188b5118214ec4d991c125ca22f445c874d1162181c1998e988a77451c47680e3116a062462088d68977038c45a8189071612ec3d28b9116d60b5c44f833505a2502a25dc18901c622d4233838d11920cd441f889f09a222bc476846386a249da071c4631192146426288c1002a008c00e8b6b113e3fb489891d3117a22e444c80e3019e023467444639182118c29d88d70bc2239425d90850c8623b22f0c4630a76235c23681890dea230400a856f004a15a45cc912d028a473c32e85e08a77146c8e98d9a897711b42b981890dea158439886d90d5e15bc2b488d7210a23b432e87f9113e067c7664463917a062446084bb0a76118c45c453b90222064357813111ca2e6444f4463899a0e2c00a838d003a118a25dc64118d238f2231d23d07b206840cf808a8313230446e84bb0a760d6c85188ed114640c4551889b117a22e43d488e50e2e398c464864d238a203c403851507ca14ac1c9881908c6062420048a38976237429d90a311da230400a856f004a15a400e88d70cba190c451851b239e40443b788b9011a226444f8e63028a01c4464813119f9228e46b856f0ac222f448887a98e6242845cc851d14e643fc60881a1113e05fc354915d113114ee46e84bb118215bc2b488a31322197447688a311ae14ec3d4848b11c91ea645a88990a5e0054012801d0f5222f45a6889f0346398c8e8814519f514ee46b86430a752de65c78fdf122514ee46b856f0ac214ec9fc9363122318d45bc8fda8a770054012889f1cc614ec46448a3871600540129031154622f445c8911095a449444f88c9028a228a488d031117a2a8c00a8023019e38fc44f81a3122138fe2978b4c9c5306848ee490d8ade008c1c0932b065922760d0923c9137133c1c58015071a00748ee81a1033e39b444d889d088a243244dc43f0872226a539c52f071e119c28e9226932323742b785690dca198488544bb8976233a29ec0031d01141ea0389910fd513969d48a72891b10ec2838489091a14dc921906c897712ec46e853d09c9243e04490048a7705140988e4489cb15bc2b488d7118222f448788b50cc210ec89088ed0a76190c608928f10562034272490f8ade15a446b88c10876428c32e88ed0c863f4229ec4bb11ba2304551890f1c5214f49e68e3d8c9a23b229ecaa30a7938a6551890f1182190429ec8bd0a7a22e23a9c64d090f141c1f2848727ce1d4c41584890a6d388e6f580f11f0d2de645e860911c9223619d937e8f43418c415453b8a0e1e82272d241091a497a25dc8dd0976139444c44bb91ba223429a84e516f2388c460844911da12ec46b86431c7a14ec9fa882a9c47428c0d444bb954622e425d844901b61934a0b880d10564a3c8c38c1096f30074272802301c6230406d8b7916992236446889e96df051c863488d91ba139429a8015004a22340d281451c462a8c46481311cb22dba711c015004a051429a81a5003a33ee04688b9119201c40988cfa914304c471f44e5a28e230400a80251cb62284272889f111a23240a2813116de2a8c45c84411c452dbe47688c10ade15a432e8e2911ad13961c5838f169a139420b48a19cb6230405880c91162228445a8e9b06a60cdc5b78e5d82a2431a5b7c89f111a39741e548a1819222c405885351c7a0ccc5b7889f111a228472ec8c9105a04c498a4b6f871e2dbc5a688b909ca13c42798bd988822f6272dce5d002a0094188819b113e223425f88c9028a04c48f886a91cb5397629a88b51cba069a74dd3e111c922361c5888c9c830cd470348a187962282489c38b071e5002453c1a125c1211628591728bc317844898131114e211474d49139c8239142e0864312252476357891c9fbf032431b4fd987160e3c28f84169f1f0c241c04f1f81724ffa785c4c71c4314841c591da99d301c405c8ce89223005400e808d004a18fc0a28e21128642c44884e21871604c47108d6f072602e444d4ed58612314a761cf471e6e08847704eb58d5e399a759c4890ea93a6e3218fd89d330f9421c851523c602f49154e979e9e3de41098fb89d2303249dc4e8f8a3e2e32737c467071a132c4574e6d81160f62734c7a505b2)) (q (ReplayFast.packedGroup 6 0x2a6c17385ed18d632a45d98c9d1846078c3b58031037617fc3e08c9d08ce119423580a724020724013847b00a601643ed824f0ff61dfc07d8e2b00f23c8c64a45ed89ce1f1416482cf001231140dd85ff0f8213dc593818f176e2efc0f185ed240209045dc874f0e6627ca5cec26517392f8620d8cd8964f1f1454d82e7031e2e9a54dc7c5059213e427b832a8f8b0024622857d0f8a0c7463c47c58afa063c5d847c188d2119c2d585950aed15f617e8009188a15f418ec49f09420c722bec57d05fa002462285ff037611a423387c10b6e15dc2cf82de8f830bf43b6c4a11c791dae1328b8a8bdb09945bb458b97720ffc5da457d85fa0024622849f09420b6c18ec31d05ed155e111822717f115561a089f68aa347640e3858b19a5153e019803117450dc6232849d09260dc22a6c5810afa304a1b8d2d1202a010c1ef42c787f639b2004cc7503fe13e427b800906620cba12fc46908ce4a0a0e0c1e3180d00260e0825f00120b1c60f82c904ba308a163c25d17d100260e08211013206f40198009024a0b1c5d8425f8382084404c825f06e22ec45fa8031024a00221b8c25f042202641638031024a00241308b7b26f6098c60740098012153c10142c7842202645d98ba3059600cc5df858b038e0b1c3d6425f8382097c5d882c91765097e0e08211013200c4092883b04be0dc416482e719250dc613183711911093e59382c9165507061088099049e0704018812510760dc60d987db0ed61f14101855704ba1db40298b1f186107061088099049e0b1c3d68a9b08d2119c5d98ba3036e0b540e0876b0f8a4eec1018bb90bda09742cd8ba70b6e15da0e0c1c1177d0b1e3e0879f04061554161424f84c6084404c8bbd194a04941278c0f15361eb43e0879f04061554163424f842202642348467036e0b54671847b0fba1dac3f287c52776080c5f08cd70bda15342a8825d04be166c1278577185632bc2d88371199e27dc0fc86f7052e172a54dc03303d606fa4d7c0b109ce0e4427a841d08ca11bc4d78a9b02b20ffc6424fa18162139c1c884f5083a119459c8f09162d307e12e8c1e9ee71ccc5954f3b81da03c4047805916ed38fe27c8e3e9e674c9c2e64f2b87e63362793c10f19213c8e1df87949e3b19a415e4f0b80864b42766c5ab1d993c2623783ff15353b4e27384930a813b3623484670b1e4a0224ac49309291f0e07b83f90f853ac61fd89529b93083c6ed4db19b923ac46d8821d1b813ac6119821f1e6537266e48f3b04363dca74dc2230456302a74cc1cb05b93a3e720879d10b539be2ad855d0cbd39b61fe8cb695af116c22f8ad69cb7007401180e09c8312d489c4b3b8762482256acad508ae114c4b84ad592da117c56a407b80f6044c1bb8b3b0352195c15e42e189d210ba03dc11306ee068c72d83771c822cec0898151035244942688fed00f605e473683b11fde0f5c2ce85a105c139b602c8c3f011d23de7368de71f7e0ff47e2407b86ee044c0d484d10a8213b427584e909ce2cec7f6912502a239040ab8e5b02da30ec03d84a9076e018c47b407b987e14c41a784af085e1b6c1788e6f065e320c03d4e6f86820ad203dc641187e0e9c14480d9065e07fc053936b24020384105823700a601ec736907f146501ee7958fbf1ab63f0c78481e9078e01ea736ce6d1f9e0fec6f94e6d87f20ffc6f54e63814e038272dc37702260c2c0d14d5788a2355a72cc36b21261d5a720c3771676044c83a8e410d1e068c0d484d10a8213a4217830b0952054417c4e4595620e4c5634e4186ee044c15e4e3f89ee0cba71ec49f05f101ee01681bf163201ea5bec32516f9205601480fd00f11f0e67d83c3205220543e14c27984e370a71bd4291f6135d61c2830f034935c686a920e9a931abc8bb4d3982da500c90544d9897a13620d7c03b035d062625981889a4f145c7204d25814e338203fc50d00fd33f625c941099f716149e24ce98482415a673c10919cd315e25c930098230fb493c43978b120e5a539c38f14e515ae2b58024970f2e1c0124b45848a1a7a1f8c251168902b605683f096c32d84012475ba0821594837472b8e561d6a5ccc35305792e369ce9038970314747d040b3871202ca5bcc4b7227d2dae25b90169547144c62b43c9887a0f22539d3890049273628e92e492e70cec4b949918dce16c49ba498586663c8a4b7c03d24c924763969218835f163471b81ae922301241d6841125f249ca486c5871fc11e1648687851005243601983fd01e602fa32dc65b1f2123062c493c28cc72304486866303f207dc693490d9182349478e81fb1e4d2306460890d03c2078c6a4490d918234e40f48f669183077c0f381e51a8122f621d898491733aec1ff8eb09163161c9b748af9f0e37ac1158fce914737ac7e782311e1d22867678ebf0cda3b2a44fca19113728443578a168ceb18fc28d91d10ce922661a890be90230a843d4c33306d10a6e14d91888ea72474490467f867619fa32ec56f0ac22de22f0c2b306124a6229dcd771aea08846b845378a3a25bc2a344bb89a2068a23fd0ef05b211fa1afc46f1af5062609891f081c719341a88758804b00941af80e3119e0624460853b116a14dc472914711da0cd429b88e509760e2c38b85e1213d14de25d8343228e23b4392874b0dba14da29dc02506be038c46788c106a6) (ReplayFast.packedGroup 6 0x97c021800500ee06c40048c4500622784120823d018a063c5de8bb9049e16942bd812724224152127c465177a2ee45da85a519b21e541f983bf242503161448679018908f62328ca1194a3274a0a85ef0b4a15ec2e588411052049c3098f2b192900c624e849f0416089c11e90271766329464e859b0bda32540188673039a16f4020875b16562e2c07d82be836301dc002825f0012311424e849f0362082c127823c836301dc0218009188a278412081b1053b32840c78bb883630024622804313c209042738077000a097c14484f7282a06c4167874f053a0a7c163c18f19510a7e37a84650d2a2a1214ecbbd176e2ecc5d78bbf036a1a8c39988f3209906c602189e103961bd403b800508d2119414e86d903622edc5df86f7176106c637a846508d21b640c781b0853b139c27b80770012311402189e104821d3211ec227045632820d8cc9d18f21bdc6544077800a097c0048c4505aa0b2403b829d047a06c4665423d847a127424f824e853b01dc249800505aa127c164870f0012311411e804304be119424e9027150e071c127c59b0bda073441c85bc838f2ee466d846f196d06c666d86f7190901de1158009188a08f402189e0800b010c0048c450362001411e82d505922ccc03b822b13c101de24984a102f202c43b5846517722ce465b8cdb190a11bc0ac89aa800b32ac00280b103621dac0e08b330416010405884e7036213d43b5841d0086097c0c78bbd17722ed45d08585024e00d4425884d20521e1c1ca83bf1e76254c05f810f012e2dda002c0b103621dac021825f000a01dc0c78b1680ef02c40d8876b00ee070665f83ff19bd01de11380b103621dac12f818f177a2ee403b8bb50b0a049a03bc02901f621343c38267017e2e9c04b85b120822dda002cca116562ecc6528c95045603ec014858507fe049c425884d20521df43c38849017e00140988076836316540218009188a06ec05884f508d2119c27385f904824ce40d8937913c2409c11384170c7a0d0c5958c9519320f0c1fd8a70836306c40048c4519d20d0c65541b1801231141208043044e2782021c25f0012311424e849f0086071c0f081b1038217b412085bd16662d0a0e0c1c703ae30520d8c29d038e07840eb81df04be11940d88ba303822fd46078b1b18164d5c5ff858507fe049c425902920a2304c165818f17f106c60e381df04be06c41338c888363093c14e81c704be0b3c058876b19be06c40c78bbd176a2ebc5df85a90bde0e242c281270d461d42127c1c703c607840ef81b104be002462280b1049e0a7c5d98c791942329416785ef0b521dac6358ca9192a1a8c2c1846f071220943fd8848853f08f41648b3319010a760e381df044e08ac14e8e9b19420b24642429d844e082c0e381e103ae077c0048c4508ca0a7c2a78ba303822fd458d855705962fcc60993570b1e17e405884f509ce2ffc14e886f0e62105c31e429fa64a093a0e3c0431861049e33785ef07fe184a021c25f0012311423281c7006215f43b1804320ea16c414f8e9b072e07ac0f6846126ae049c41a82c70f6a2e5c65d8787012e03c41ff80be824f321465b82cb0b1a31c40938cda858f11949ab8587106a19bc2f787b7109e184c1ff82c7196911863e28b3c872f41d4607831d84da2dea14fc1bb08d2119c18e429d87f6300a021c7630afa071c12f8009188a26bc252820b04463a6c14e829f0eb6303c6038b7b03f22fd41658bf31826153409286a3166e1f6c3ee87fb102e1c4c1cb8bff0b32010a1cbc39708de171c35c404388ca010c1d592d1077e0fcc2308c02894b15f43b181c70062097c25281eb03de32041658c6d0aa22c3466944a5981e301c0fc8bf5059612941358bfc8ec715f40e387630b62063c5fc81ef193926be4d781ef03da2cd24d7cb1b03f6301a3b1c57d04be2eb44d7876305ce0b6a4d7c9af04d6303a4d7c1ed04d62cf23b1cbfd03da2cba2bec57d175a2a6c0048c450afa17b4587876316562ce45a0823d0456409c7d08b308ec72a6c5878009188a15f42f681c70942124c0fb81fb0ec608f41649027191a05e46428c7d045626ba3b1c031016232846548c9d20ea1dac6358b8b192a06d4092809700aa0e2423787630fe62122587c2d5059e2cac0fb8c789537063c0e347c584da2c4a3e0c73319a51dae27a846509ce2f822f6c1bb08d2119c2fc859b0aed15f60e385b10afa07dc0fd8c810592063c64e457d8b62071c2be8b3503f2063c127458b84da2e522bec009188a156c02081cd08ce11ac0dd805d27c5071e12f8009188a06ec233846b177a071c2c585b1176e07ec58b804100ba009c053857c8b17097c5de8bad162e07ec5db90750afb09b45bb41c7837611a423384650a9e2e8c11181ef03da2edc58b90750b624d5c5bb8bb5012e03c42c681c70f6a1e1c05f858b063b17e48cf425f97820024622825f031e48041a08caa8383075c0e0425f831e2e7418e85ed0012311414480b1068206ec611825b0b6e097c171431d8bda153c0048c450afa0c7472a8c22863b0c741658e55185e30745f48223161d15f62f6854f0afa00246228c8f037602c427a846509ce1dac0eb81e103c62fe46038b1b05963b349ab8c131d36302c20e8f0917fd1dae3b582cb04ca2dec5c28b9b04462c340df45ed8afa002462285ff03761f043e282cf0592))) (q (q (ReplayFast.packedGroup 6 0x2ef44cd432b89f613f41954bbd948a2fac5148a3f079620b45ff835306760c241c08bbd07052ffe85a87a327b6138496e4bfd89d213ec3a54beb97d62fd60e18fec97e70cec8a44beb87e605f451f4be19ef20ddc7cf4ac588ba329a561c313221d0a8605b82a12489246e27584fb082d1d9e04485e4868f0abc1a3434b855e0d2c1c24347868e0e02151c29706a219148eb889905461d5c34386850dbe1b8438e857b249505f63b38a291236142c0be8be117e6451c5f5914715862b145638ac9097a19146b8853897e728448488a471482290c4e4835117e627fa5f0ca1102fa46a40a89091218e29045228a47069e43c23f6c29706a20da43f387ed21a643b49fd91d682fb05f45f08a1121222fae5f58351148d2f8650891470c52148c3a38a4714860d4442886dd1056434c7a880e30c8228d41f3866523f2495c2a6417d82a214d48a38a1102fa431c1a78be082fb05f48664bf3a4060a8a5f5ca47148a47ec5214be986a21e125f3c351179d2f865238a4513d60cd41488784979f0cd43c249b38c8a290214dc33305351ad6199937282fb0c4c3748c2109ae0d144d990d9237218e41f487970d6a250c0d482b5054205f486f8bcd179e2faa35ac6290a463cb435a841497a317fc2da8666979706a47564bc7a68a2f064338b26923728a43b390cf061e0d4c5218bc7148a424452391610dba1c5c5e0891b23312f1e464830f06a64e740a88a290a460cfc0e182f31bee30f440b85b90c5e0082553c0db1c11029603080a48b930c6c2e44767954e266c5e3876714220f2c41b87ef148a290c19a830306da0a444f54767978e2a9c4cd8a2917960f2c4178837104e1fbc5088343148629041818c3713fe1d9c3548bb69797148c31491470e8e1aa41e5882f104e28443d4ca430f52291a5e3c99b154e2f1c5e18a11148a231c4619408978f4f845144bb9866e3782553cbb9133628a45538bc3a28e291a553caa706120d4c8b083cb1056434c5228a43241e2f06320864d23c228d25ded33703492a9e1a98309273a0bcc19d8327038614d485190c7154e291c0a383cb105e441c41690b5097e290452288c90e2e4e3c4ff8207040a21ec0e482dd05b64394096804d007e16c40ae93b113d601d450e4aa7954e0e0a5dcc99b177228a217dc3090d96425c17d4bb9879620bc41383532732290418491a30d52148c0b18a43176f2f9c4f54bb589c24e3a3d4c6dd274d0a8e15187a8976302dc0c842fb86121ba48dd8bcb0d962f0c38582fb09a6255c88e4baf833e13449ee4ba7a4d622523dec7bd15292e8e5d18ba71dfa08cc6d34ba7845e08c46ec4ba39bda3c441168fae973b40bc23f476585da0bac3b24b9b8c8a191c58241ab83563a1a5cbc655225d2e566a98f0503ea3eca5c5cde11f72087c7a74b8581be0f9c5bb4b7b897e4422597cb2f16f608841118dde96f74d1c7bb4b2f9e063bc41138daa96573b0c597821516552cbe5978efa86df157c1b74b77801a005c06a4b4380ae169c9764b3d9a7608546954b3196623c5469081fb1de52cde4d78f7926ee373248ac38f122902be27484ed015d2cd6276832e935f26bc7a782271b7d2cc65988d4b03d63512598c1f11ed52cbe761820f1dd52cae7a3820d1edd2c9e6398b271dda3de2593d2cb041e3bca58dc38d071e10bc0124b1797a22c5c58d820f04523b9258dceef043a3b6a58bcbd125b608bc6194b158daa1d22589c38d071e2c3c01249ab814226aa587c42f161b48049458430953b4b0c0e64a9b8a1a3902543c6990b561a7248ac38d08620092010c33f1229004e0108012950b14ac76b4a719e7a29c46ef82111e9929c6113820f1b7926be108820f1bc1084e6d88213135e08446e449af84263d2c1138dba842708a411582131b6526ae01e80d491e7099478d48b988ca4ff235fc2f10d4e2f1a31cc4d70c721afc9c38da890df000c73848498a421212422c5f30d1641ca41dd2cd0bcd20d605b89e0904b1aa495848178942127c17b47618512040407a8d6a8ddf156c9024355a1460d542f190450dde1d823edc5b1175a1f6a405c3470612435a3edc15102fa40042f447c59cde41141948e6f1fdd1ef654885c114ed1e1e7978fd08ecf1c9416ac52326a1053e0a7935a832b160c3de418386a60c3c0cd87508303115c30482d480db06440ca815b0052060c0c0806f00da1d9a3c2c3690fce1fb486990ed1c290d8e91a83628ed7082494581870a011d8e11887848ea30cec1c147138a2e47a235ccb91208641922f6cffb180916f626b8319234d16a61bd8e86806b161401a83948b1b39f468480fb1b1d15f634783de8aaf16040fa8fe08aa3156c58a454f9d7e3ae41fd8d988a9b148c20d44a5821a4bca233c4c9075511861d5851f2231100e2ca85e2872f134c1ec431d9172363a16ac4df09c2202c20142cb8dae43da164cf791c1e099479442bf8c5a0a7e064841a84bf17a47d9424f953a211211ec071264106fe1378e60818b0c44062909a8363164c2c890ee802300440474127834e3ab2062c5910e2101de0508d9c80870f9c90e91188063161c812861280130c2c0bc4005808600142a78009006206fc3d6879f178220ec63a4031800a3052004c223000a00246228e9b0416097c607939b063900160d88077000a010c12f8009188a00c44f08241047a03140c78bb6818b) (ReplayFast.packedGroup 6 0xbec8a3806d02f60d744a38a5502a2431c1a783190dd20be438b8335099e14bc1ad88d511a20a5443083690c9619243f387e921a642d43aa885b0dbe1aa4359870f107a0af42d887dd058631249e784ae85f71c4c1ae817b099e14bc036914702a20c4c3b382a90dd20cd41ad90c705f20d3c1b487e905f628241a082bd18a21f6e25785b9279d1d9e0368737a28e25321aec06d228e0d74529806d228e0d744a5830d06b6068c1548bb7057a39e21aec7370e26267c4a38131052a0d744f7473794aa2694098894d05520d744fa45078a22141a2c8c95f17623652283c73723ca315a1aec2ff00de462ca03417b80da0d6c0bd86e9062646e40a882f903521f6a0d5cfe5105a174c25990ad1a1611ca0bdc06d03560d740bd8a5286bb0d6c0d6830d1d3e3ab4445835d17323aba0d5c35b035a0cd4756817b151e267a0bdc35b06820a5c15d81aa80db1644267806d0a0e05441899363033a05ec86f914300d604b45298a3113e6262c512415582aa21ec82e91c68a0f451c0368a5b0a22268c52988df11c612e41a882970c8a2edc4f991171cb21f9c3f4871d0e36434c2e98d7f0dc2475a083c29706a227fc951836880db164437484cf228e11b4036815106264d8c0ce817b21be450c0359393025a141c3898335144228b41c981071d420d04501450794aa28cc4fa898b144d01b603687130e2e0cd44cf835113de0bfc14885070922430239dd2c508e9041e1a88717066a0a2c43083690c9a1fa451b87a3216a2ffc0c88d27145a02c4432406da28e29548a383350a22269447588e702620a5c4fa82ff280e1fa43f587a3216a441c8c7873b020e182403647138e2e0cd44ff4107820e4e3a2c8d1470e260cd43748a4d176a135c8dc815115860c4c2c886a9215a0be409689910ece05e25dac713066a2ed45268fe5106e1fbc5298351052e0dac5dbc9a305fe27ca5dac713160f0cd452d4adf8dc21b7c38e8d7e93670c34374815105f24fdc3d4c99117591c4e3d483190dd246e40a88ac30b221aa417c89910ece4fdc09690ad149e29245268713111e22623d4c35b0a221ea40d38ead151e26744d283511366267a547c30d0dd211b40988e2d265a0b5c38590970fa60be251ac64506a21c5c6fe49ff8c8a0d446fe49b3852e1bfa4c5c5c517d9261614b8291151d02d61a680b490d312d4434495f86660cd46ca448f852e262a1d7c3af0872123a49ec2950516257a17dc7a3216a0bea499d0350585217670f8ea108de3aaa067c03d276e033a412cb9513c11fc685b91868f5312cc25c899c8f231964073478f8d522b0a302c29708a61a1a26cc3431bee42bc3f88fea884f290c4cd9147061e18141f68427148e0d4452386dd147e0c0c86e84d922f60ccc2df829526d227fc4a186410c564d4a302c30f07da451c30246ed8e621bae9e48d948c0b0c0c213873127923654199828b06da1fac41391010f51109e5238a4506a21c5c19a93ca87db29041a5ca43061e451c5238c41060227aa187c0a514210bee28b8bb5130908f62e18bf1092230d2083d16d186d040e1f68604814b0bec05281030bc2250c11e8beb1452115405c830f06a631840698dea820708f4867823d05f6290c52288c9118a02945f58a29061e05441a98183233220b45ff833b187a070c19382f3020627fc103881705ee04f415782050b721bb4067857718be4b62081c3531a0219fa052cbeb047a041c8968a4714820c5419f8a2902a20d4c5f98c3d232a070c19382f3033613e427e80a50b7226cc4a190870532040c2198a34820f0cec11e831517d628a417d86eb1286109c41b879108aa02e41a9832705e60e041a5828919ca107c11c81071be636b46e981f1275d1bae0c1823c870b4c3412a434b945218ec069834b1be62c1c3068a0685f70bec5f9823c85f708f40cf8a3e847b0bec11e8beb14520e1439891c1279217846ca80d3017a21722eed359215d0e1611e82fb17d628a42ee923d0dd6250c05c8385055e1e3a1c2c6eb0bba0d4c5f58a29128602e417d923d104a0e12375c3530dd5215619d83868dd708f42ee82b3177117761a98855067a0bec0d0823d17d6177437584cd22620ec427492ff0862081461f8ce118311bae5f589330126250c5148d5f08a228722eec33d260a0abc0d08a29004a24f456f913109d64bfc2ee8867040e1bac34c8a870ccd2b7e0d080e7055e24cc0498cf91a8a09a46aa493d81ce0abc4a180b901f337346b680f91bd5177631385dd0d39217649992b490ab0cec17d81a117d628a44a180b906b624f45224825867a1e3e0698933176d153e0069402847b266c5208beb14520bec2a78d8712861c9428e833f0e9a181c8968457148e26cc14c868510ba44c43c7823d1439153e5228a410a9e250c5f58a290a2a0bec3049085148e26cc38b82991622214c42a90d3216a483439a882514852a7e8b0832b085d153e2a782fb17d6068491e8adf153e0cf415683530709153e17d8beb077e0684514854f1b32496c75c91dd1d7e0f041fc8c9e8a9f0efc0d08a2901623afc2a783fd23cd2ee619d8384976f024c6754a9f953e28a249ec0d3177224f254fc63b153e3b2a1a5ca290c76034c54f8df285f7266c5de8beb14520bec2f08943034a02e46cc80d306a60d2a17dca3f177a0d4c520830905f6468c3548a43079620bc4138bb6977b)) (q (ReplayFast.packedGroup 6 0x2e048228f84835703b40738a3906522a9a0cac12f0682082c0d58107024616f40368511066a1c5c18588d911b60a544ff836910c21f9c3f4864b0c92434c3d190b523d6381c39c86df0d5206544fc82de825f06ac083812301da026c036851112be24f41b487e90f9204bc6ca82a1026604b452b80b702fe1c941a1832f061607fc16d81bd046904be0d5806d024603b449e809b12be0da43f487e721a6041c2de871723d61b6c185815105f204bc5028a3917fe1c4c51741b5a1a647aa0d5c3510b7904ce6ca8591235a2042083c06d134201b40918107066a026c4af80ed02664f242478725066216f41ad88d911b6068c52881ab145e115c35e923b144506ae25c81310a220fcc16a82a30d5248c2099c107066a01b452b412380da048c4a4809b066a01b4099819d09a2426452b41338136257c19a809b00da04cc9e48a56826716f403689a114a227c417f91170fce1fac8699107274612448944123820e01b44a4809b033a4d8c26885bd00da0d4451789f105220da41858151213a1fa48a1812d0ba63014511410780da268408381310b7a026c03683510266295c28e872506864f243a58a050d520a2c091413380da16f41a88133112e1fbc3bb8368826704c425c85bd0e2e01b43aa849113e20bfc14891b0825f0d44326877710c1041e2de806d134201b4098810714a102d6276910c813718642de8fe5105a174c25986ff066a0ccc198806d0a2202d40da848d02a20c2c09b86b301361904326812f03921eac31581b70e4a37dc23688dd1472208c19784ed09fa3fac93086a914461e547208665145d04be1ad8796813714447f2882d0ba612cc35981b70e4a37dc1a8882b21a61f2c03687590eae237446c88db140a1ddc36d86e10dbe1c743d581c905f206ac41181cf026604bc19782870506417404d820300a61f1a246c06d0b7a1bfc19a861906a23f9441685d31056434c24686490c9612cc28888d911b626840c48d7f0d421b7c3aa448d80da236443241b580da1bfc19a8a56816b18642de8fe51062216441685d31056434c25986ff066a0cc40368511107a295c0da830b0d6606dc0e4887106161eac09b81510e4a02d46fb83510eb223745288a2f10461814246832f0bd628e427c8187114a135466141b58b7a0d44036835b0c321bfc19a81a71d2606d443288718c8a2942432cfe5105a174c41590d3096601b428887590eae236c56f89a0907b0ccc0368a048bbb30442ee46b38d660b722dcc32705e6325c40b82070b723002411c207040a15dc01386f317511f76193914f05e6325c40b82070b7213623d5c6d31d311bfe2de861900da0d4428884b30dfe1dde14889f08c3301b452545bda28e01b452c458981124fba043c9e71c822792036c5890632071426b806d0dd205443bb82f880db01b4043858882c704f40e482da810f0d6c18c81c5169a135c0a886e905f21f6c56186cd0d5213e427b84f509ce30840b181370b7a0cc419a8129065e29341038205215a447c09681d321be4fdc0138087035116f60e2831909ae054437482f90fb62b0c4d982d71955058e39286cb063216f48db834302c6176c8cd874909da18645ac8b1b22091dde3ed84e723e91b9e882938c8dc71b9c3718c5e8b130c34036835b0b12122c0d3835b274a0d0c3cb83331d591ab636593a506864aa4709458980da451c3bb87ab0d5a268c4c783350b111ab63748fe5105e441c09881890d5247343568bb7144a27cc03a815a8d5b14447f2882d0ba633f41c48189026242d43d1882b21a612cc33483350e2e381c35681910c0e0ffc05887dd069e43a43c291230eae0bfc11586e10bde22a40ca47dd8a223f9441685d319fa0e443ee82ff0832279a3eecb6f10e11eae8a3806d0eee1ba43d584cf20621e4c38686a90a221f744d189971d1e26523eecc57103a220c42d8a2513e604fc51847ab8dd20d6c0d3846d149a26744f683350262141c17f8e1d0d524cb48e68a1f268601d468347778eee293c52d89a513ea0cd417f887121ba051c1a790c68eef40c43c989a513ea28cc09f8a268ee702f409881848bdb08c46c4458985222fa21aec35121cd0b062288073264106162f6819082a702c420c412986660cd450341238a220d72036c123091601b2091c77708da01b43658185061a0d6c3d581a70dd23f9441685d30f4612cc39885110e4a0d0c16f82dd025a012c8568473028a1624091812902a64f8419782f92696107c41182c110ea3a22160c2c10d461dcc3ee482383223a9c1ff8a2c8f5706145244777a35201b20c2c06d235201b41ad8777228e26941a187250d96069c23681848eef01b4365835b034e451c236872506861ddc0c2c2970c8a1ba418682df05ba012c0a2818502a60cbc17c841f272e3a0a3c6c7db05f11dde2368297149e3f9441b82a90fde0d3c1b582ff13e91d9e89a8fe886bb0da43f387e921a61e8c2e9918f1d6611d217dc52321e50aa618686cb23450a8e098864506a212e428893a30eae124437086df09c21c746bf881f104621643f787770f560a8c0ae80fd27fd01b617d806d14a505ee27b84f922e901b6036817b06ba0bec4a582a906b60af418c84cf0a5e1ba40a882f918ca1f6a021c51b00850f3622b84b500e617141c993210f1a0f32150c95f05423652389c3e726da07541db85b723c11ace8c982da85f7) (q (ReplayFast.packedGroup 6 0x44940d8815b07da04c452a895f02be27d20c0c06d02661aa41818131010a1cc42e08b6b235e28cc3f5925d091d056e89281b1016602148ef819d084e200424c851d02b61c7c32b8b612192194c32793d312be470428e8dfb20f20d0c857874d117622fc16288b682b744940d880b3010a477c0ce84270cd214744d284c902624f246fd895f14660bfc0c241338a22060403640b38166451c14a894c81670214392851d0e6214bc03681b106b6451c059894d06860c2c0998d9512be02dc0a482bb18a237047f192bf262e0b6a099c30b228e0544268852f06b64f242d48a55057a27d418085c3189a4c247b340b3a28e04cc0ad895f134a253447380b282b702148a381330a221c9428e806d06b64f241a281cf069e0c9c4d281a3129a04c4181815b0d521d1c16a82bd0486208451941cf810a4f248a3806d134a253452a830306d61fac4139107047a27d20a4c3431bf6034c6f04133810a44940d89167084d02161b293f306ca13440e78149224a0d44522894b11c2239418581370542420c84e8a31025a04f405c820302660cc42a1862109d613b4512832f010a4f8a150c1cf00da0a8418089f28543073c03681490dba252c1b2830b052a44945228511096e0d445ae836b0c06406c51d87e70d5216fc869900709c20a841a082df13e605b42e38c3b14490d9689281b1084e01b425b81cf02921b741a889a3060627cc148917920361f9c3f485bf0b8e434c2e98a2501c61ab42668b3b14750a8e9d19093054506560368131060606520e7c149224a0cd4036846313d60d440a5c30105220d948f641498292451c52d4149a28e1ce403686af029605240a8894d26c606744fa830b14660c043809143144d0606098830302b5052e8a38b070295056e85384911b49052e52d814909a21ce4288814b14aa06047f68a32829701b428886af052a052c51981cf0fd20da41b6414b80da12dc3578295061605440a5834f05ee1b6c0ad8369860227d20adc8770df5052e03686af0a2212dc0a58369016202dc3f48a090ba618b4838414ba48a26dc1b441498d6e1ce2059c06d060604c428884b723620db4248814902961fa43f58da50f46174c88391af0d620644356815b078a02ca35bc9a50d6e296a39cd147224a291a17fc73114660bfc52a472b8c861a1c429880d21a637e21b1c36300d9121e21d84868e5300f469c471d80722302389c1db20d11bfe58d87288de7030c81645a9869a1eaa1bcc3790b511bae01787c2818b1ba40624097812e1d8a372d18900d91b860f48da08dbf45ec0364557805a155a01ac3ff00691b2639686a68d8f04244b746c1821e349235ed0310f251ade41f806c8d5b144467e464b805e33ea324c85100d906c637a81b0858b0fcc162462188da4fc230cc68d1c4518160538e248bd701ac6ae45bda1120b5c87a45918e5a494a1b1c6dd052a0d4461c83628b1303c467c45599c1e09947bc44d582a20022264d131144d12b6620806c891f30dc6ca415f8606170c0af8e64891b036c51c44058dae0e821e6c1a30c7d05e636d82f680db06c40bc806c877b13147f6435d8e4a05543b34179a24a05e2101c0b90406064217fc0bd0dd5080e3d18202854b108406d9020820719441038102846b14c4379931c82f305e417f8481046a0a940d8835114ae1ddc5e742ff836201b60368a42846b06c411a8a58858309847a74235a12205e60d889a100da06c42138179046a0cc41998335140a295c3158b14846b06c41ad81a700da109c11a87310daa0d0c7558e8b0d4624cc1ae4235854a08d40d888d911b601b42ac8a56846b451c17f41798362294411a81b106b60b0403683ed054a0bfc1de833522aa06a40a884cb08ca0714240814122aa0c2c09b8925124e05e43c689850c8a44f408d84a907de36021dec50b0fd90bfe0d88a588583424411ac06d03620fb48a382a50ebe06c411a83cb1056434c5288a591132295a152c1b1149508d60d889df13ba275c14b8be6836301b40d8823505fe0ea45e182ff15861aa481883130f2628a4256894313d6287415282c10f1642d442d848b14890bfe267912509160ef4374830d0e1a1aa44cd8a4513d6216c17f916d222d0ef6267854109d6449446488c5148e4924327865321ca1b9438485db0e550d7635186b6855312ac1f74235836244940d8848b00da29045228335228e28d452341b1846a06c4153c30d0d5906c611a806d03610a8e1a890ba83631b2c15184c90a42446c364812f1c4206c40a1830d0d960d0c1ae8e12854746a41518a4113d6266c153834f05510a9e1e582a705fe436a151c6cb061a28fc29083a905450d7618686cb0e8e497416e862124e606dc2ec86c085470d6c0d38a49133a27b417f82a71cf20a8c198833314021d1c12382dc85470d0c74a4235813608d2143c0890bbe491c2c442838c1e02f48ab92dd09be101211ac06d228e28fc11a8151218e0d3c56186a9148a0cd485e8a46846b291419a88c3118e291c2ac899a84071fa41ae41cf8f4642d43638bf6837b13243679162830302e40c087a6835717541de4195a58e43041b3849109124632097c6e9061a1c3a091c2711e9d041e1388f2881371ba4186908c80db026c083812301da16f4036914708da0d6c0978341032a0a541858a570f561c949e48a510c8a27c415e81ab139228bc22b83cd1446) (ReplayFast.packedGroup 6 0x3eea14dc0b7017a25fa14bc2971add021e0438a58852f36342378d96852b1b7438b8eb4852301b428a85171571090e0368a10847b138c506420387ca190c21e852d0ee2203c44793e508490716036893f017228320d8c0031d4d06661118e4a832f3a9c2f68e4a832b082c15d41939b9e3bd41188f9680e301c46a9803d1d9106160f08ed882ff157c2b6417997c23ab20adc3e721c6456a0a5c79d1a9104f609e860b0c1a2ae209ecacd0c1e2ada099c06d016e02f44b1412984c2383a037c06f129e01d44b0406f80e201bc52f41278c8a193455e40e39f3202d61bf8eac81670cf495b408794b629545199251144d021628b90aa80db02d407191a1010a192441b87ef00da021c05a830302520db41458085016a04a405989e081c70d6c05a812701c60ccc3cb40e3810a192441b87ef00da021c05a830301c5049e0428649106e1fbc0368087016a0c0c09480e3a1ba038c1b64085824e021405a8a010666021c0ab835b034e49a2093c085016a2804199808700da0c0c526916f0329038e1458351141102d60d8812700da038c09e834d016a192441685d3105e142c043830302ae1d7c8ca8427069e04c48d786ad0dbe2dec2df81fb07220f1403583db13c901466fb834d22be0144263835c81c70214093814b01c6292414b8085024e038c524871f069a021c0ab835b034e01b40d8912117aa0d64276832702f2109c09986a902b61d1a0bcc34d22be056e5dd823b02fe27b20a5c15b010a2334465808702ae0d6c0d381270e62082c03684c3060606c40a58a4f0dba3104524875f0c560ac421381330d5627b4148911720363a043f3904d19b9056e0428127069a021c0ab835b034e01b40d88945052a056c0718a4922422f541ac832709da05e421381330d521d1c4f682bd177605fe2e18e7e82f3292438f8945069a1b548af925d048608ec6e28a2a82b7021414a8127010e01b4261830302ae06c40a58a4f06d61b743f387e90c06434c3d186a90ebe401c92e842709c23c7c515414b86a2293a093d147024e052c32488370fde01b452d8351032d049e19a808702ae0214093414b810a021c0ab8127066a2932093c35b0682049a09ec08702ae06c435486d50312109a071c71f069a021c0ab81b116aa44ac3548133084d02568138418810f021c0a58649106e1fbc41590d300da02541a88f510c8a45e44f740958296192441b87ef00da142c04a81510616424452a89f522f206641a78178810f07141a880950616054403681c50dba04dc0a58649106e1fbc41685d31056434c285835b23f6401c7a887150c82056c1988333032e1e5c2d4813d090237dc0b18301115a22ac4f580e3104627a4197818509fa02d42ee86a9010d04f604a830b0b5218ac036814b0c9220ac8698f510c82401c2708151026e20dc3f7882f104e20b43d1850b097a4a1c1b586a90512247416f82dd025a04f40db8193016205fc12b4197a2f227ca0adc06d02960714324882b21a6401c27091fb012a0c2c0a88137106e1fbc41687a30a160d6c1b38eff032e0c0414480b113e622b4455815b068637dc3cb862b0b52058c4118256838b07140a58649106e1fbc036809502a20c2c84888ed11d227d414d9179016628241a78331066a1f7452d417f9636208a0a5c08504060d444f6814b149a01b418080950dba12041858343147e12dc0bf8333047a3344524423d86160a44180823d21860c2c5008a4d0c560ac47b48481147e12dc1a888cd1196401c7a8871b209a406a11ec30106b606a474f414b80da0cd40a54203810a06520e7c46f07d906568a38a4e830b148c314866523f2446492b874e82ff0c047cc415f8a3e45c20adc3510d69052638b938e812b052432488370fde01b404a835122f2263a0a4c0851339032e1ff8fb881670a443724095a28e2692042c095010a14742a28148812b01b404a80b30dba032c4af82a28197021405980cb00da0c04892809503620d2c25b815f13ca1c941a189c9012a02cc042912500da0a5c49d89e706a2115c169919102b627a20afc15f06a20a5c68292d5089e25020afc5c10dba4974354886b0df1052603680cb06020c0c4c740cb812a12b40594095812a1344042851d1b160214059809502920d0c036912503620fb425b8725128e057c0bf8a2101961b7414a835116ba406c51b815b8b7e2e02065c0b3012a05240bf8a2102be251c09b8085068644940d883ed0a22234c46b872500da1474398815b096e0b5431986a9250e21b42e984710722105420c83eb019641820bfc095029202cc0af806d224a06c41f684b706a206144f7415f812a0524036830113dd056e6ca895f016e0d8a0a4c4d1010a1cc47f693c927e636544af81490e7e04fe05e8940812b025489281b1084e02148e0815f1329025689281b1084e01b40ad899f06060254516813f13dd025604280b302661aa4098851124ba257c0ca834f232a05fc04a807513dd056e1df91250362109c04293c912be056c0e78393068633547d241cfa24a06c4213808502be265a0c2c5c70522406a0c0c4430b821caa0adcdfb010902ce042851d016615148a3815a82bf4404099415b934a44940d8815b07da01b452a81330d520c0c042851d06861d1c3038181144e057c92e8a3313ea0a5c2e191af0fd6215c8bc86890d020d3c21e86410656498451e415f80da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x185c75687190e62427c0d686a902be2992091cf2902d20d640918d5303b2123c1c481231aa60a243aa81db846e3d3c75682bd04de2f820eccf2906b2048c6a981d9091e1992091c1db03d207947828fb31f32165475683890226383c13f8fbb0ec6048a1c4cead06fe0af21acc1691e520d646a9848f0fda3ca43f78fb303ce3e6418b838886b307a40f28fb31f321a3c7dd827f1c1e3ab41bf8113063206b20b4cf29097a05a479487ed06b2354c24787ed0fe63ca21acc1b703d23ecc347859516c23eec989827f06b2383a25ecf29097a05a60b485ad0b5f123c6a945ad83b607a47828fb30f363eec75681130df505a679481691aa60af42d682731f66079c07142738b2a1e6c13945ad8de20af20b4ccad1956076c0f481e51e0a3ecc7cc84030b5e16b4756837f02d206b225ec06d001637843f684bd05620acc4fb9027017a106450644bd8fda3ca425e8d530fe71fbc7d981e70cca3e623f7c68f0b2a09ce70d8272897b01b40f481e51f323eb407e8ead06fe259c4b58965097a46fc42847ed9e523c140ec81db03ba354c7d9868f1f7609fc70781110ccb3ab41bf86648eab2c94599859f0e1516d69458329210e48042da474589d6413a375c4eb245d1536276925886c7432c27d854c8017002c1b187471e523eec375823905710d8e3a28f291e9e04341b1474580163ca47a782b906d61d521c4c6651d59002e1c487471e523eec00586eb821a1bea005c7471f763ee40508239257e03347828049007a3e946a981db00ae3eb43758e0f04fa002c9ea82b487131d1412280471d3a0e24794474584e61a3c7dc8f291e9e3c147d98fad04320774000874513c209c47d282b12622383a378c0b503b117f60328ee88bf71d1c63443578bfa16dc9bd81d506ae1bc4033875d09f617ec9a045fd8b560ca432f8e6f0bfa47fc82347eb9e823e5c10c8ef48b6b16d421847e988ba2b523f3c30d0e151f2e2db8b530bfe1a3c3e581d505ce451c195936d0ccd1f0e3e18fae8fbb34646a882191a591eae3d58fa88f971f2c77e8d1903fa3bd23e5c7cb03e207cc6a747cb9f2a07d46a347c9a08230fc2ad81cc8f8f169c2c085cb25e24d923e1cefd04323d223d5cf4704323bea3d3c4c517391e7e0db910521ca1a9a3c9c017001e024207ac79301e91e7634f81cd062e1b34385479b8b2a41123cbc6e9061a43622d9c5b30ccd09861308e0304ba3802130c26111e51e4e08080fb1bad1e2e2d585950bcd1e060208b668eef21ec17c416b805201e202dc05b02d6022c0b383868ee300145af40f599de03fc6af40f181ea33bc0788cf681eb03d407d8d688ecf32a464a846f17651d161e081ae8e37161c9b388b08d8f04043a2447b81ea1d121c4c1231c1d06ce7a7806b84ea3e7a029c237057100062bd83f30e8e3d3c0d985f100023c141228053190e409c7de8fa5071201ac6a98b531e52169c38d406ba04e3e940fe84291f321fcc166879f1c7611ec7c9405380023c1412287471e9e014c6a98b531e5209c4363405380023c14122804707e6014c79487471e9e09c474e8e0e80a701ac2db937b03aa409c70780531f4a4ecc214802f0ffa1e041a6807880031d1c7a785f107e608643b38d5316a63ca40ee8b531e521d1c7a782190be215ec7d686770c26211c425903d0f62243400091d48ecf15ec1f985570f6e213c1ae86128ec708dc2ff8a9c8eb30efc3be88151f591d561378f9e8e8f17fc38f473f84fe383c9b582728e7316946a983f308223eb47d293b30ce215fc79984288e570f1c7d6471b83ce3e64166871b1c75002e395810d0142002c7cc472b80923a72005cfad1f723e9432583c30ffa486c3c0800b1c750f466a983d11f49168670d82370b3e16844f08fbd1f4a079c8288f99059a38ea38fc239253d1c6e7c990510d464aba380d07505a50a061408f9e8df709fc70746f9821e3ab2363c6c71c1d1b9611f87b88dbf16dc2ff91470cbd1ade2fc86b58b362a72358cf9f05ce3e62355d1470ccd0f469d98429264e0f42344c25d1e9d19960b881ac8ca744ac66c464f82263ab2324c2651c1d190e0698245041604d609a8fac84c704a49bd82631ef118862f9869a835f0fe40d7444d889a180e22a8ad6895f156c0ea44a5917a25ea176c2ed095d0f463358c42826b3c146a98cad0c063e9402484a5172a076c0f8813507a20f3c7948f9918320bac1768922894b01242c38d53005a22c43da87b70efe213c3f28621094a156c2c98fb3078e1b8403c8f2900a60752252c0491aa648dc82583bf098e01e4029805500ae383c794907521721292310c0ed08aa117c64184c98992184a301cf050b0e354c01692750c9517b69d692eb0b9917762cd8247164915b611b920089c716ac3cd44c98be23d3a226c4c908a61132264c97b08b225b2256c599246d123e08d8eac88c709b47dd4425a0ea3ca21f6c2791f750fae1318f4e86db09dc7a7436b857a0ddc405436989d62cd21b3c0fd1f590d967d2864b1f590d8e1388e0e86bb19dc7d64299927e0a6450a435980f63ab21a6c0f71f590d2e9d98fb2866b147463740cb9f4a032c6f0433397ba2b6c2278aea8607113c4bc4301925a26e403989a685ff24fc06d8a0e85ab01ec70742d384f2383a162c2171bc10aee1848f98854728343048a1885433e6478281d903e22d4c6a9426384c6) (ReplayFast.packedGroup 6 0x5e67d987e31aa501961378f4f001609e42db8b5326f60754707806700ca05e47cc806b85ce01aa0bccd5300da32b4655830714d205e416a43079aa601b43478fb31f5a07f407b83c7129e297c158919c84f309e47a742d583fa3eca13ccfbb1d5a09dc13c82d51f3d09be7dc8f4f0be201b40058f05043227dc12c825504de451c183426f80da3d3c7dc8f05043227dc12a825904de002a183cf0500da32b465585b716a607546a98307172a1a3c73781e2860f27dc534871b05620fcc2a7427387e6190a137cfbb04f2383c08690750d260af2130c061198d097e9bd811e83cb35d41c041e38b621f4c03385fc83b7156c2ae8b2103a90176020805d0f024efc04741d9964a156c5d641798b2a3ba2014c0290a4e005c2574169a0ea1a3c1ab412585661f4c006c00d1d6d048e1058208817f0d4c7cf40998af61ee4069900f1f760fcc024803d07a10256137817880fb028411f92be80b73d1c99a8dd6805722c497886e08053091495f400b80163ca404c802b1f6600a403e805b1ef2078c6f08fb90cf23eb407f826512b21be4707405b9ef23ecc0f189e10052048c02d407d80163ca40158fb300523de47dc805b0082082c74b822b039a4a146f0405b9ef2078c7dc8f05044a278412d826519ce383a014cf7903c63ee433c857b1aa6016c04a807d1bc203ec014872b168501f60f1807c812b3de47dc820b1d2e08ac6f092850a4d016e6a98fb90af63de433c806d1e0a089401686c71f5900ae0058f2901323de47dc806d017e04944f0805b0056354c0b481af14d20c5c04a82570c0a192204ac9e1047e339c04a41af8cf63eb20b4c02b1aa63ee47bc80bf013204944f08f0504b63eb405f81d9077e0f4c0d78fa4805702647bc8fb902d200ac7d6407d82462782015c057024a02fc036867b02022a2413382ab1f761f44271877d0eb20efc03c807d00562e7c1e541699f723de405f81251e0a05a445883bf0f6a1fec1338fbb03ca411a02dcfb91ef202fc09289e1195a32ac03685e9077e076c6a983d307aa3eb47d2867b07f206bc5348a791e0a106491080c900b64fb20edc5e9077e3ee47bc80bf024a05a43cd81cf84ce3eea0b4c0571ef23ee4782802d11621ed43bf807902023eb2092c1d703c2077c7828d531f320b3c1668fbd1c763e4c35181690dea04941df83d30e3a3e920b4ce3b1f7a17a41e983d51f4a120c0e7409981321a747bc8fb900da177c05f812513c205a46a981db1966096c12b804104ca383c02c80a70122023c09b85c911e244f20edcf7903b31ffc32441698bbe049405f86691f5a040415587d10f9e1ec43b49029105222c43258f051f4a40bc1f9854b168d04966568cab03ae07840ef8f051aa63e6418c80410e0e1c0c7fe809081331a747bc8fb900da02640928d530d32099470786f91f723de405f8fad0b5642947d28169008227846488bcb062a1814673825682d327847dc8f0504b606bc1df87fe824b02fc4f0866900ae099c7dd8fad02020aac3e887b111623c143c587591bc2048e11f8688817f082c11582251bc21a7c78240999ef23ee40eb81e103be3c146a98f99059a16541678e3b1f263ef40928583150e3eb485285e71f4a0f541fc846f09064ed40ab8426812b09842a9403392d201cc558400b80163ee47948de1024602fc04a816900663c1404c82ad13c2409c48c80bd03b2182c20c8a7c83b3378415689e1017a106453c40999f7200cc78280ed00da29a453381db041608dc7a7809904e2383c0888d531f5a00a40ec83fd16521dea0edc9f71232182c536403380da08c4019880313c21ed4156877f14d2299c0ec8d530222383c04bc0971f590766076805700f211647d64169812a048c0058de11e523ee40ed8095017e1bd4091806d001637847dc8f050462200c4f087b30fbe0af4405837f060e3e6204ac12300da002c6f08fb902d20ac415989f7046202f4782809514c105a633480bf0dea048c036800b1bc23ca47dc81691e0a07643f78fb30b4e15ec2e5884110521fd412f894f055e0c5c3aa425f8af602dc05c85a1099105a633486f500da08c43e389e11f660abc2ef8a67129e3eb422d8a5e817f048c036800b1bc23ca47dc816906b20d9412f8a69017e354c139835d86ba3eca12fcead06fe0ddc17940bf805203b40368a6914ce29ac12f816b0ef61e0c3fa80351f4a409c10582371e9e026405f84531f590d966f08f291f72076e14481db13c2409c05b80bd12b2254c30586eb22fe25721acc169024601b40058de11e523ee47828231100627843da877f06b203b41568a6b04be16bc0b5c05702d5097e03683bf24f6097a1accf290246002c6f08fb91e0a08c44f0825910061eb481e87b50ff605a41ac8d5306d63e7c13d8d251c1d0d6678285871e52015c38991d50b463ecc2f181e58b260d920b4c12300da002c6f08fb902d23c140f282b1056627dc81380bd083229820f2cfb90016378409181691e0a07940ec87ef0cca3ca47cc93e90b3e386c7a782711d5a383c03d82f283b319a46f08f291f72354c01481d91f6615ec1ac82af13c2409c05b93b316850d660368367129d07666f081d91f5a013c07e8fa508323ac20f2c06d14d6256c157883483b301b42ca8fad039a03f4157894e82d319a403682311006161c4f087b705620abc4278a6714d6253c05c8a6117f6)) (q (ReplayFast.packedGroup 6 0x1abc25b887e80ab12dc14a4001812a0004030864f0579000604a8061056e354c7d680bf1f660f1c04a8e0f069a0154000820b048e3c145ca8557163201e205fc09500c20adc000858f1c1e32b4655823b1e9e078c08340959ef201846a9806d012a02fc794937b1f7603947d981fb0ce629a2072c095084a02fe7bc80611aa601b40f08a69017e3ecc33e8fac817f01840368d531ef207844778a6714d223c404a80010b1e3eb41338453088e3eec5308a630be616ac5dd83e70aee03d4882825d108a10340788f4e812b3de40308d5300da383c16480951f6607ec53486731f761b7c16040958002163c1648cab195a078a030cd530002025405f80e505661a3434882af1f763eb47d983c7039e278407b936b00c23d3c782821701d6378207bcfbb1c1e03dc21181b2839f02fc00080e50d223ecc6a981fd057506ce4a88ff312a9039605f8289012a32b4655800102523d3c072937b20ea01847dd8f05172a06cc13782b8836704341568de1042e2782072c001195632b404a80bf025203947a741298bf208ec0ed8b2d0c6e148c03340e59c1e0fb404a80010be61b7c09481b2817f039404a80bf1c1e4dec83a869a817f3de413480be81cb3de404a8d5301ca3ecc0fd81cf26f63eec33989ee839f3de470784631ef2383c04a80010be616dc13493d70cbd039604a8cad195600042c781e2812b0004794809501ca1a340f540e59e523de40e78f291aa602547bc81d91f660784334805700da00047d68101078e099470781e5055609743e88f4f0efa219c07241d980021a2c0e740959e5202540ec41eb8e7e3eea04ac289000207ac9b580951e9d07ae14480011c1e09c413d8f4f17c2219c11d811d057107667948f79039e3ca42ac8d531ef2078402b806d000207647d981e51f5a040433e83c705564df403c41e58416480459383f1135d0766000858f06aa211203cc001102a01e46f0802d07e23c12075c73901a5039640a8de080c341042dd85650b36091c0e6800f26f6018407586370c7a0acc8f080e481d7091c820859b039a003c1f8902700c203ac15987c881d7154417d80ea82d3156c0b441af85d60bb20bcc4a5131105a62b2863c826b17e412086b4825316dc82d40e381c633ba078c4690e4e03c43ae412597c62b84578843915f903d62f985ab20121984216839681e314cc5be40ef95a60cca071cd2d042e346204cc05f07ad025e036890280cf17e4033406b97f231441118b5e80cf1c943b5403b8ee23142018cd771baa11bc6ef402981ea34ec6e080fd1edd002e1a48d888003002c0008029083e00ec01885b7175a1b9412f835303c900c60058029000200ec20f80311ef100ee20f8f7900da00ec2db937b175a383c3728d5301e2097c4a781f704d21ac201dc41f1ef201b47dc8cad19563eec337803b14d20b4c7d9826b03f21ac201dc41f1ef23eec34a907504da383a018cfbb04d602fa014cf051f7200a47bc82250b0e0004005806b1f76019c01889e104b609ac1368f9f1c1e017417383868063019c7dc8f050b0e3de4112806b1f7617bc33781eb03da07bc7cc8d531f6616c418890a51f4a00ec7d683f90061019e7828fb90b0e3de4112806700d701b42db937b0dbe383c5d686691aa607b4016847a80cf3ee47bc806d1f7619bc033869914d1019e0bc8f788053002c000806d00522d4c9bd8e550e8e1b7c6a98e0f0562378415787cb01de253a014c00b00023c147dc8fbb0bde00a48a380e300ce3ecc335806b1526193453f80971bc208c45fd89e101720ab44ac409784721d6c945843280d70abc15989e101320192033c00b00023ee46568cab20ea383c03381e30aba1c7c04b8de080cf0abc09289e100cb08c46f040299f76002c036802900ca1914537406580da29a43498fbb00da41d43e98e0f00ce3eb421a842314c500a60058f0502523e647dd8029172a1a4c24782bc805341d417382811c1d000600080290cd23ee46568cab00160b4c1ae400180523ee400081af1ef100061448f4f1f723c1410c800b00ca01ac4f0880b04b20ab45f0836d1f7616dc0b481d51f6600042a740e39e0a038c00540659e9e3ee47828219005219a4036800b13ee09640358a6700ca3eec5a982bd019204d2035cf4f001607647dd937b054201ac70741d99e9e3ee4014800b00cb19ac3808fb280bb042c130402980523d3c00582631ef100a613980651e9e3ee46568cab001600a40ec85b716a64dec0ea8d5305a6383c7d9827704f20ab41228de101de256402e827527a909e613c89e084ef082c10f8de100022dda0ecc00b1f723d3c032827300523eec0ec827704f302d402eccad19563e6413c82ad05a63ecc0fe8d5300ba2eb2169c59503c509e67cc87d91f6607f46a98b250eaa167c9f48aa483b33eec7dc8f4f0416087c6f080471d3a0b4a014c5f1055e0acc81387d903b200a47d28fb31aa637849cf8585043e0ffc41942739f723d3c0058f05043209cc7bc825513c205e60f681ef02f109ce7a78fb91e0a0864032800b04f23eec5a9937b05aa09cc1ab8b9484e701947a78fb91e0a086413c8fbb00162d4c16a8d530be22784544871b04b20ab413942d58d1e0abc41242799f72086400580e304ef0a244f0826f901609dc5f040e381c604a60f881f302f101967a7800b00ca3de4137937b025109be03283eb1ef1) (ReplayFast.packedGroup 6 0xd1a059c30903961ba405984cf0e220d4c1fe41cb800e202c0599085033e263c184835313de27c44fa87f9054102ce003842d13d9007618480b2800f0cf400383530612108c003880b033e42141a9830919820e041578359003a072c17942f785ce0bcc8b08889272e10d20e5c67f03964cb41b282c0854300740524007800e202c86781a4800f10b45258309101610941bb8cc1055e451c1ac842d034a054400381c312e60a8400e81cb05ee4584096816d014a0b0436d85110d5244542ce8b7907ba171c2e18ae0885b0db41a98309003910961a98f8e8847133c37492ac87fb431c95582f283e33c547cd81f11ac10fb603c838687d73fc497443d18f8a49820ebc43108660edc843418583ae0f44792818487ab133460c43d39aca356c2378cfe83af0f4469081d71a510f466a28f251de50e5e6b8885087130db454543599cb615aa103c14112e504ee1ac8eac803b0bcc09d801d16a104ee1738207040a16440e582790582050c09d86d71719072e173820505ba06d498281c9039621ec15042bf86120d4c0da832b05ce3ffc15f8385204e0bb21c2c41510ce105a137c337097e09ba00cc1b506a646541848fff05ce0b741c084f9114a08ec033401180320042075c18b01d50dae0da835305e60dac1734379836a41621b6c1b5014a12cc285835306120bcc1738fe5105a174c1b5c28b083e0e021b3c3531119031618b835303860bcc37482dd102e1c4406281e286cb1bbc0ea4175822e05d21b1c1b51d59000e680800286bb0e1412d435b86f202d21acd2891c590d5e67a8dd303fa37ba064c62b01920d8a1a8c37f184e14ec1a88b2e86ab0dfc9a24351844211bc6d1434d88922a021a1cdef1ba61bdc6fa4341a7d23e620c8c0b7066e064205ac0b51ef10cee21e8e04824f19a40934333808e1e72198c1b5236504960da8e1281df03bc092432181da1fa218fc5190f4d040e397810282c706d40b1400d970a0032188c1150e510c1e0da8ed485f701e462d42ed836a4dc2121c0a504850bae0da915e85cf06d419342e5836a4aa2171c079243d0b7e03c89cc85bb06d461e42db836a2f2216bc1b505c50b560da82de859306d417242c1836a0b7215ec411095902060da8080857706d430842ab8376208a150c3410b710a560da832e851706d4359428383d22d0a001c003252109e60da82da83d7000c16d41cf866e3ab20dac3430005041632681048007000c0da835b04cd06d6001833b143105f699e868d2231000e19d8279228e000c19d815282bf425c863415380da286a001c3410676000c03689f680070cc40f5833b00061c5c284833102a6285c0e7909f0c1e057a0a9c33b0e2e14241988153048612cc3c7826e82a7271c72f8a0d07220a0a001c06d00f20cec0d381b513260d0419d89f7079620b45ff83310f46174c28490b51c0e181c0a9817d00062c4c190831f03764a2c506833b094e147c2de8a0b17b2283a0a9c153141907ae1a881ea8503044c34c415382621ab40c8839102a507ae1458784800714241e5800303d506d60da833b04f301e4138c06d142506d619d8267036a0cec0f0c06d142906d6140871706620784186827115861aa49ae81b504dd09c60f082810676026c38b806d04f20cc413889be83d7204c70341b58f3221f4244834f0369078614081e10676285c0f582808337066c8aa428180da0cec8a38a1a84e30d0413889f684f30d041e5827913ed07ae38b850906620d040f54279902605220f5c1eb13ed09de182917c84e738d47bf846f1f1509c6282860b269e3f92137c5090fe10996305828f0d01057e50686a902be227a0f5c60b039f4d3c8cc414b80063b2a03cd14700f1039689280a481af207c26f880880f30cec03c848b00da286c03c84cf0dd20c3438682d701ae054426a87a905f1035e036899300f21ba4267830d0e1a1aa407282910662035c03684b902621cec50c40d780f2026c12140858b1233d203cc33b04ca0d0c19d807901ae01b40728a3315a24494564808527e62712042c06d066207ac307855480f30cec06b833101ca073c03c93f304c501e638b829100da11b425b80f700f21abc368829502620bf404288870b7e206c238839104de067491e814a84df0d3c03689bb1a9226e4266916107ad073e03681cf224a2b1a0e7c0d7066201b49f981cf1385035e19d80d703f504ce71689311da1035e19d8343224a01b407280ed068227dc09980d3141a27dc0728a191136183c6fa8df31916035a131d125084d039628d916501ca098c97081a100da264a072c34304c60394136cfed099e4b840d0826580da285a072c2651fda133c892833101ca109a132c2631fda133c97081a104ca01b4567426584c64b840d08fed099e0cc48928427228e0992135c06d157d099e0368a1884cb01b40e78ad084c70cec130c1a325c1097691692068473017c7fa41078a1e041a0f5c6af03d5057625c813102b9086603688fc83f701b449f41ef80da282a0f6c55d25ed049e0938ac083d71a948a541e5887a3f320f0c3311469076632689d2839f28640d9c13101ed052e50c8a0b1422283438b814a82033af474281011a1d052e0a580ea820f144c51440f7896e1abc07ac50f0e7503c628b828281d7143c36840bf817e10d2072c6af0a0d02fe219849709d2150a04acfc11e0e08647a940798a1e))) (q (q (ReplayFast.packedGroup 6 0x50340d091dd0086474418140438342477c8ee84890566503405280070086021c0038489056606848ef940d008618ec8ee85e9014a060c21684a700aa11ec22f847f15ce129457b445f800e10b40c1940d014a12240d091dd23be0acc021863b00f2117c253447b952a0cdc23d4055895a015453b87f9135101562e084a500aa29f2256c5c300aa12b42528a30895b12b44e540558a220152256c6dd060a45ac51244a793de294451085110b8e129c4ec8055866e0152253c131060a4aec52944a5889e18347e44043981a39bc82f804289130c241f6447f85422c242e38ae28543170c150447b935a29d43b98a7a87db06841f6446386a61d4222fc3372691114e2298f11042a3d72229c22f043a3b8a226c8671a6507c60f8844d03e607d46a5444da32e3be2225c20f1a291126003929e871f3e247b882331b8d095e0038256871b001c9a2842c8413096487d8208871708bc1198d9e86db2a6412c435f80da28321a4caab155a2aec2218aca8447305c5ba822318cd0b166fa835f1bcd06fe0df8eae826704cc05242179bde3c5410b8f6084af38dc216419b869e001c0cd842c839f073c10a82c4839f3c1410d8dac80cb01947828dad04663c5a032c1cf00ca3ee20e7c22f039d066e0cd82559cae085473a41cf845a37ca0cbc349032d070e03b89ec82f3073c0e18179087e1124578417982f2073e3ba81cf088e112c4bc41cf8eea25dc22f8aea83872bf4252845515d9034e315842c81a306ec0db8cb325ae10b2066c255162e10b2030c4eb25dd008e00a81bb2571006e1f980bb0c1e18ec0698dda802b006c00a84530386388200ac453002a01dc003842d0ade158431e93290046248448b860f017a37ca011c01b071601e47348256802b01dc003842d003600540118061019a118ca068921066e0d8a030cfd9003500960da8060803701b423d801b1216001c216836d00f200542b78561004a474c0d089151636146c8fb92010c7a2742012c47b0036242c003842d06da01e40128015071e15bc1c68561039e1224587863d01a207345bf41cf803611ec485800706da15bc2b08637171e23e4068847e80370db400d8079089a29cc9f984270d5e2424003842d0342073a244c91325c2118c6cd401b86da01e42b9844d0ac211ec36c838b071e122400d8b1b094e146c5c783851f7a3d94316868d085a083c7c844a786da01e42b9844d0ac211ec36c856f004623fc003842d041218f47de8f65043a3f7200dc4890036129c012856f071a15a432f91e08037006c24484a78ae611342b0847b0db215bc47f86350959006e1b6847b0cba006a244c56107e612241b6844d004a12bc2538dcb1fdd12be2b0847b0ade18d42b9844d0db212b600388f51fb9129e2268909120223ec9288906891f483c8548d48891312241f98573089a158423d86d9071615bc7e38fd307f23f7431e800716451226012836d163624541f9838b0ac222047f7935f0d1623da241c1b51f710db61b6845288ff001c216856f004637cc0da8fb9043608247b1436d836a001c216847b06da248419b844d123e1d4c2b985610db23ef223dc06d116a451c53985e1170d006e0128573071a15848f0801b1fe9118e0858914889b29cc2268e2908a701b445a444d80da22d403b88ce886f08bc77942bf836a084a0d8c2bf0361095e2b7802304120962109c21304ae10b2212c4251d2e3cfc10e8f8c84b309645bf842c87d30fa481d8414885b01b44fb8077140201b4216806d22a227da216d12517b627da212ce97041e08a47b14423a716108c78b821d1dcd108e10a822f1ec50ff60368ab487ef148431843dd80da24121e8c1bb25790dae2f58d5e86930d24117822d1b250d266be82331ca50d1e1078d7308de36d219ec227043638bc2378f34860f08b410d8ee6857f14f4107886e8337395c8fe820d1ce901de1a980770336001c15f83090306070c17382f31ffe0d648d186d31072073215fc077061209e4160812d0d521b5485680a4818b0314110822f1d01031672482291ca501de03b819b03c60acc1b68007140e03141a4420784663e320f1c3092529066e1a98309036a14d49ef800715520db20a1cd831b1208846be407780ee029425985091fca20b42e9830906d501de03b8007040e0c240f182b303360c1c04d835305e60b9c15f8e550eb6458421a8007068e28244fd87a113f901de0f181b506a63ffc16e82e706121cc40038aa9038611941ac82c104f21b5c0a1833d05660afc1e8872f0c0218f403b43d1a5f61dac2fc8d9c86cb36748408b1683c70d94103809b000e278418481b508ca0d4c0e182f305ba45447ff835922c20b0417683810dae078c08d83d714ba07c21b2c09b0692081a1acd02708fd0d2618481b508ca001c1a981c305e60b9c16e91511ffe39543ad9161065610dc1c08119023604a420f88a308360b04176887317c50d1e1e588511369002e1a4931b0015081e103833d8a6a06948a843219cae3b2c1188d98855b061c1028d84803b174c3d193ff07ee1ab2003c007055a0072181d01309d20f420e5c1cb089a25c4181898885c7449417140078032001a157c1511a020b9c09b85a902c60aaa13bc4c304ed072e30181ca8037006c72d87908543171457341cb86422b842288af0810b45043b08084816719dc7b84007800e27cc059830906a6) (ReplayFast.packedGroup 6 0x14dc0318085092e15240d184ab06ba003c12d92e9008a0022070c45103dd00ce5588ab91c8a25a453680331aad021632b88450c29018e2648626802314dc036865700f231ec00885770ad216841dc83b1205e39a47318433010a21144b189690c02183c19b8fa28023018c2ca81bb0632010407080111fee1e2a008cff300221bfa18ccc7b00da021449f40e18376477426781a30c2a17fc18c4063814e03840319215187e33841208595037611fc1b781e30d310dbe2ca85670e5a137c1b7447f899a11fc60c86170c7d18b60bb862b89d212ee2a084bb0a8d066652f845114c1050e3158143044e0662315c1431cf608b4724462780f236741b294210092472a30ec48b20621a6434d84c98bf2163c29d43198632132230bc1a30d8a506a30ac4350866125c9524611a28e0062302cccd19961402301cd991d9608ac74341e38b56078a12ec589023d08e67518d8f045a393a046c23904ba023211cc059047118064a189610726258a181c303221505969a181651a391156514894308aa10fc57d41bf837e39d22fec66900da17f21a4c06d069117f6627844715651736287908e832304c462b8ffb032115ee2bd85a703d217322f7cb73044e31922f5c5231a0607340da8061188d10b60da8b3686db05a480e41e1a4fe14ea03bc2e7040a11ea00cc1e100ee0062105c20b06d905fe105817e855b0ab421643f787ee10b214fc29f08590d661058358802b005421642af855e10b21b2c20b06c90d761ae842c800f001c2164169841605a22f1c20b24650326064842c8b97082c7da45b5841616d20edc20b03b5172610589aa80cf082c03345278416149a2e2c20b21d50cce10583328b7b082c90d45bb8416217a081c10308590146028842c82c7058c21642ab855610b2261c4c3085905560aa842c8b5316a421645b9841640ca2dbc20b153916be10592fa8027082c009400d841600322d6c20b16ed168e1058b0c8b43082c5874551841615422c8c20b0ed505360a6842c894f129c216458984164e6a2c3ce91085915e610585788403082c100458384162c922bbc20b25150b7e16f842c8ae738cc2164571841615c2060c0c1085915be1058c2c8ad7082c3ec456984162cca2b2c20b240115861058a988ab74d4c216455984164992092c20b0249155e105906e8aab082c3dc42a184160a822a9c20b0c0103de07b842c84a309442164247848e10b20e4c1c908590d161a2842c847f08fc2164245848a10b2125c24b08590906120842c846f08dc216423b847610b20e6c20b03990ad610582b4856f082c15b42b984160ae22a5c61d08590ac6158842c8a7b082c31d453b841618f206ac20b01a9096e12d842c8a6b189c216425384a610b228fc20b0c6d0816102842c84c3275407682608a2718cc2164071939210b200dd2c10a81006600d801914a5006e5248baf0086251c0218079000e10b419b8731003602dc4cf8a2d239e37840388a208a130d4c173420d988a1424107820d17f11426628821517dd14161148dec880716c420143d186ee0c9a19ec33d05b225ca19ec33d000e409c4d8859b039a012c424800f07e20cfc21680a52066084219ec007204e26c42cd81cd009621241f8833f085a1c9405283d1067a0ddc99943d1800e1adc4d84347868e14147c44347841e08a47ae427387a209cc11382291bca37c42378d78867b217414b821b1cd6385c2378e72842329c419e8c1b00620844718846f1e8909ce1398233184d0cf619e8347184d141610e8f3889c7125c25584a90f190f4660d8031045638e47d1846f1f6d03160628ea71c96089473d42dd8bb6021a0f1c5ff010d015602a81b506120d4c7ff82e705ba0bcc195881703c60e0c15981190252106a00ac01507a10abe00a82ae89bf00543cf415b802a056a26cc0150eed132600a86e680a3005402842ab802a0aaa261c0150dc5055600a8154837b00540de44bd802a1362257c0150c7112b600a9104894f005462f4083802a020a252c015215d11fe00a93788663005419840c1802a030223dc01510f5117e00a905c87c3005432c43af802a1c8a1c2c01521c90c0e00a91328543005443c41e5802a0f820ecc0152015060600a862e81ef00547f44087802a15da013c015004d015603b8a2b008750340d08183014a1224159804300aa021c0c0813103ca07645818e2915fe03dc8ef8b0083b306848ee81d883cb021c02a804309120acc0d08007085a0cdc0f290a10c290796003842d066e5034052818309120acc0218055010e0604098889d0a22076456e8b0316022bfc53f85c70a3a0c1436e90ff0d521bf20ecd40d014a060c24482b3008601540438181026222743268ae515262c2c2e388a7075e2bd20c0c1d913b5021e02a889d09120acc0218329281a02940d08183000e10b4043833703020acc003842d066e06848ef85e9152211fc7604181a14248e457189d916022bcc0988818810f12241598043065201e40d08ea880ab06848ef848905660684003805525c218ea02ac89d09120acc021832900f2001c2168e290bd2015428d8edf066e2e6c0c08fd5045e0874043418185421ef2043cf131ebe409c945838480ab38a444e84890566010c1948289034201e4003842d010e2e6c02a8ec70c1a2bdc56c818115dd021e19b927c80ab2c1457c8b9b0c1a0792021c4890566)) (q (ReplayFast.packedGroup 6 0x2f4a14bc29710b9072e1e28429005e389a0bcc1791fe6072a14bce4d045a0a5a17ec33d19d10bee7288d91045a3a920e7ce4f1d7608bc7514069892e126c03441978f56064e0c9821d045e3b820c9cf59042a3c3209fcd15043a347a078cde904363d6205bc59b00960732022c0451b7208cc7ae4045843a086c6f64043800e04fc02181a12841010e09f80b7008a05fc00381930086001c03c85fb039e03c20c9c0b706e6064c2a4854709324a320c9c0b702fe0c64003413f816e01140038079027e064c1bf819683270d740c941cf800e44b429e413f800e04fc03c933e827f001c0bf853d0a3a02dc66490fe816f001c03c9345000e1224a10404380865082022c00705fa011405b83ed284102de022800700f24d12022c2fd008a068417d8042808b001c03c8045060e15e42fc9421039e02dc09f4307800e0114a10817f00f20ccc66483068667001c98f8333000d0c1e003817f008a14f417e94210a3a01e4297834106861d2c27b800700ce0c1a18fc53d0bee2ff42cb8862808b001c03c8044861315dc5be419988a61f0a0bfc19900f20c241c382b30106001ca10817f063e50b43488196863f05fc0cc807906120e1c18f869128590c7e0cc807906120e1c0bf82b30106001ca10923d0dea50b461285950b6e27420bfc19900f20c241c382b30106001ca10923d0c7e1bd41ac833d063e05fc4e84359833201e418483870566020c00394210c7e1bd48ef817f00c9084e4ba860f12d905fe0bf8c768333020c0038079034250840cc836d04260b3c9a242138dea067c0d08083000e50840cc836d042601e49a2800700f20d642138cd9067a0b34139836f8bf2166c29d4359800e131428c83588427020c03c81910426166c167836f0a3244c435c436f8322001c2138cd9059a08421b6c19906de01e41c081a10106001c1c58009015a17e42dc80ab18a60c941db853b06da0f362c7869a876f147424a8800871706840418007284201e40cc8b3686df06840418007284201e410980090d322a1c2ff8c530ccd06661bf837703320dbc20f82f286df06641bf81a10106001ca10819f00f2449403285b9265e09e21aec38b1ba208b477b431f8b3e0c7c64585b683330ddc0cc4345843a37ca199c307039f073c6df4307860e001a18ec51d000e14bc0108ed300cd0c6602182b8840f3de41038dcc84ab09547564301863612ba171cead1d9608bc72b42cb81065082157c4a309c50ab618582ae83cf079c8ea426d811240aa130c333000d078e0dd81e28207152c081425b868a0ab2129c123000d082628c824280a3119402841b38abe137a0c8cb3704a5058627684eb0529055e80a8cd924b60e942ae8208828f13ec73b854081cf367412d40e5891a2522041c0e72062020c4a480e701060394130814702c2055c0c8416183660cdc00381fa828f020c03680e705c62fd44b4408384c209b436e851b23a601b40728157206214bc165842708ca1314459840513c60c140b081ef22b20e6c87a8083028e0fa43629135010d0b2e28d91d300da0b8c50c826d0a36474c130806d01ca4b7c18289e284c301b48a3851b04c2474c50d426181ce1cda072c0e500da0982072c0e7228e146c81882e3000e229c3b78fed2262039449c8937126a12c4497850f0d5e1c5c36e83371cce171c49542619326039c9b181fa838b2cf468b419980f20c9a037c06d00dd039e076851b01ce0f9c8e78261000e3fb489284971fea30fc2ac91f2811b0f9c28d808c832340c421380e5079904160368ab081cf0b8c0c887af01da039c08291470a360b8c58291311c221114574410580da064428d82e3143228ec003876f22620a344d1810514490646076903100f2473c0cc81911446123407680e71472111419b8e0c832303b40cc851b0a8213448e780e70322400c7088999088a26520ccc51b0a82134497080070345064628d854109a2449481884270d5e06420bbc11b012501be037830081e31fac0788edd045e3d0a078c215043a3bda070c0e117de302c1148bf881c30384110822f18b90386650822518a1029e6148c2f0e66308a042c4f709ea18143e08c9c8023354c6b287331ac50026004851b09760f9c0038fed092e1682004c06d0022029c50885190cae01b400885370332283404284d1001201e4148815304ce07ec0e287170282506c16587a50d8a0e44078820502ee005444783b726b2195440383e3086a10046708c3b01c1029e0538199810a0044004806d2372285a053c0110a6e099c042801100da195c03c81530e2e28340538177111e174c85a80eb81d6328a0bbc6dd23d6483c1a7864106162a7a053c7170dba14b48ab83f5040a223c8f5920f069e1904195934c810b004403681a323ba285c042806d0022068c8ee85370012029c25d8549020313a473b40a7834618fc213893f014e30fc444906b19c230ec1d380330d5e040411d8a0d01c20c72080c58d0202066426d82cf0cc5021600881a30aee1684031c4970a9100460048079000e15dc2d084970772152440085411cc610cc2ff801106ee453a022d42100c90046a10869d0a76166c9a240098012001c2bb91250b42125c1dc85491cc6067c2198561265e25ca004c0090d1e185425d80a709d205da004c5370cae01e400880630012029c61f835d108a18b2004c0090c5610c2004c01100f2) (ReplayFast.packedGroup 6 0x9ac221810483e71a743c5869883bf340c2b4808a83bb011c2f1413f8fba04fc11782151a69076e6ff80f31b31071e6f78dad03ba36ba04ccf0f045a37aa045c0410126022c266809883833e741198dd283431c441688708833708b45b9417b808e17aa0bcc7bf0fca1eec3fa83c5085218342bd416b878a210442187f50efe10a405d816a81cb152408c9420814f028406a40799fba1bdc7eb406b80f20cd2018c03100d6089c1168bee810b1af41bf90d0807304640ca403589f213dc01a841f052900d63b68035036a091402381cd0aba13e427b871f065d00d627c84f7036a0b341678035026a0cba01ac4e709f21194002879509ee13d420e81c702f100160da84f909ee00d40f98465000a336427a84e7083613dc01a84f9044100d6681800589f213dc07281b5000a0b6401a80070336068401c808518aa318c10883ff04422d5a042c0e5036a001416682d9006a068401c817b0c0e13e427381c103b607e40fb81df010a029c2d88bad1ee62d020edc1c1034200e401a8007000a0b640da80e509f213dc0368a6103b6088611f832e838303940da8035034200e400381c1047e38fa0e0c06d0c0e2ae411081c116c508861fc83ff16c905ee0038c7918fa3234399817b188a08fc5ad83ff042301b455c41a189ee13e400281b5006a0b6427381f30e9d00e60cd8035000e001416c82cd036a119424f84a105f200e462282411942336c62e8c8506c206848e68a6503f207dc66587e3167106860cd8035007231141208c5d000a0b3464281b519420d8416c8cdb093e128417c800708ca1b7c66b81a114ca07e42018cca8343066c01a8039188a090462e8005059a127c25082f905b2124c38790750b15066e01a81b509f213dc0bcc237065d00ee2ca8124806b127424983d7093a124c2b483d8800b06840da84f909ee00140f9849d092615a41eb400582f2167c2c1800502f2167c0da83bf006a00e4622823704222eac0c78b56807306d40bd4035800e32546288ca1048a386c2c28b5f188a0ffc01a85f10ff621340cd861302363c72002c1b509f213dc19781a1000a0a240bc859f093a124c108803b169200e45b4933907ad00e65b18039077e11a424e8493045216141eb8b6503c60fe45b683950fee30220d0c49d09260f620bcc1a102f208460728ba48343127424983d9034213e40da859b008213dc0e681f384820cba01dc1b5007506860da80e509ee1194273874f038e001c03681a1042208845638ab9038207ca110c46503b61ccc3b38a2884230a745b441db83b60ffc65e87331929076e5af873316e1071e27b84e70e9e11940d081c7014a076c51441c78ece071c11981f3969211bc5b141db88ca01b405e8ac7066e2d7a0d0cbbf058e2dc20cdcb4b17a6063c5d04179836a38fa072c4f5093a139c2498415082e0f641eb856904a100c6110806a801706d4003819b00622cdc018800b00870df41e8403181ca010c00581a1000e00c4a1585f9063a001c108853a80630394018851d000e14bc0cd80ef96e6019a021c04302fe4d2a018c0e500f217e4005819b000e14ec2cd85970b322e4405280ef05920d4401840ef81ca17e4003853b0b2e16645c8800b033e4cbc2dc40e58bf2002c0cd800701ca0cfc1be853b0b360512072c0e50bf2001c2cd833d0a7503960bc800b01de06942fc81bb0336001c124837f0d1a4dac34885770b7210cc05580e506021c940ed8def1b5a374c0f981c283b750ac0ed8743030608b46558cad0a01060e60a8c170a01039600581a50336001c29d85970306076c072942b1ad909260cd838c84432d5c1108b4e82f3002c07781a503364d2c1c685f9000e14f489688630b2e163c9a585510016066c1bf936b0306076ca15908702f237aa0edc341068608b477c8f190dee3c52077c5f90016066c00382970b36163c2cb859904ae076c124833f225a17841c6837f26d6046c18f83410686075c1ed822d01de3c3a124c5f904920a5a12bc5f9052e166c005819b000e0c6c29e82b304ae255a18dc59b000e0cfc1aa8956852f001c43185e10a75076e12485e1225a002c19f85990b2e163c2cd819b000e0c7c1c6936b0236076c1ed81d721fe03bc290836b071109260cd8007049214f212bc37b26890926159859b037f001c0a2c1b5268902d600785b8801706d400585f9000e051429d859b0336050c00585f9000e051429d85970b1e166c29e819b05120acc346936b0aee10cc1088007016a06fa108c31712ad02d6003942d1b324cec05a41bfa8560d620c1c31b12ad051600381bf028a060c15c9126828b06fc0da8007001617e443185990b2e4d2c0cd85b90ebe003c00f80a5028a0a5a0dfc00b0bf2094c05585d1067e06fc1b992e2837f002c2fc8253001e188c199833f0336050c003400b800e06d40cd800b000e166c0e6819b036a08441c38257037e066c00382b3187e09249de435981ca359a108c59b06660b3c1b4832706e60842199c1cd000d095e2f9819b037e1a3400382570b3614ec2f0942684230644003930b009e012c10880a4837f001c0da853d03360cf499f419b87e2219c0038319036a001ca1081190336219c00381bf28420acc1f88319836a2c9a0dfc1bf000e0fc40da8bc0837f001c2a885ad06e60dfc43381d5037d07160e282210896345a0cdc19b07050c1e5ef8bc5045e)))) (q (q (q (ReplayFast.packedGroup 6 0xddc01d841f005e0c5c1794053849a05ba021c367005d00ee003802f04c200ec10d402f805e086c021812505fa001c029816e824b00ec0034043800e0fc403e8335000e0ae4017c02f07e2001c10d813500770b9c1bb842c805f086c003803b0b3e149c0178043057d00be003803b0b3e00bc293833d0436340c2db8c8b034a2e241b6837702dd00ee003803b066a01f40b740a5800e340c1ba82cd06da09cc24280a4807700bc10d8377052e086c1bb837f000e340c09282d500760b9c2ae841f0246005c5eb83e2805f086c0038d03033e020c0bf942b03be002ca108237049204ec11f837f083e00ec01742378106002c0038d031cd20cf42cf8c8b039a003c11b837702460b9a11bc253057d086e10d8237000e340c8de800b02c2105c48d837389fa0a5210dc373046e215410d836286e708dc09a80071a060b34167837306da12140994373800e0dcc30143e3805e009211bc0070a4e1574224823708c60dcc1734237800e0fc40d8421b800e3664119821b1d9608dc73a42498492373214bc07d05cd08de2cd85f9046d06d60da8296816706d405941f7836a07da0e2c1b5038900c60da803081c306d4070405b836a016a17dc1b505f5073e0da81ce847306d411c4143836a050a183c1b5060d04fe0da813e802306d40084157836a055a071c1b501c506660da8198832f06d40cb43dd836a45fa1a5c1b5069509ce0da827287b306d42b9420b836a082a1c7c1b5071d03460da80d087a706d41fb4365836a0d92064c1b5019100a60da802887a306d43294155836a0552195c1b506550f360da8ba2877706d46c24395836a2caa1c6c1b51dbd039e0da80e6871706d49824389836a2d621c3c1b519a90e0e0da8c58870306d4689437d836a2a5a1bdc1b517050dbe0da92fe832306d40c8436d836a453a0ecc1b503b10da60da8dd8869b06d46ea4343836a3e92196c1b51a990c9e0da8f6c853706d43a64259836a3eaa12ac1b51ee908960da8ddc842b06d47dd4213836a3c020fec1b504b103360da80cc83f706d464d41e7836a32b20e8c1b51955072e0da832c838306d47b741ad836a3eb20cac1b51f6506060da8e0e82f30894241415f853a350a0adc1b5084a001a0acc229086d04ee0da81ad171503be7ad821b1bd501c60da8523075e01c4361874a80e306d41d7818122fd00e60da803904aa01c201cc1b5007203bc1ba832681df00e4291813b21fe01c40da8279064e0ddc1a1409786fe01a60da825480734f840da8071164e057c01c815b00e201a41ee80ef036a4cfc208811702320f6c9708097067e116445b40ef80d2056c2b14069836a057c01c861f02b6020403885230e4a1d2c252933f01de102c2088159018e045c08c8413067e4b8422f83bb02f241dc03483d9069105e619f83db0691057e0da815b00e2065459340f582320c2201cc1b502b6033412c8071007206d407a415b836a01c4314842282b3031c998849d02b504ee0da842300e103d635d807081df08546224001836a0002065c1b5267d02ee0da933f0b724cbc16b40ab836a2f1a03cc1b5267e16e405585770a461c940c1822d16ea03ba02bc34d151900be00381c1005e0d5c11981fd1ac500be0038079005e08cc6b18fc51fae3cc402b81cb01760742017cde71be637bc67a8daf0b0a0f1401780570b4e343203cc00700f208cc6f38def19ea36bc02b817903cd01e66b1807902b20b64721408580ca02141e18d37041e3512042cf81041e3d52032cf87041e3d6a010c06500da0082032c08306d207ec003942100160db4042831702be1b3c36683a51286019419b89870536379a032c1b50016001c2418213096a0194065897e80cb06d4005914709061aa4003860f1302019407a82d9026204ec0cf892886db06d4a10897d131a50ac9ec436982fe07ea010c083127e1474005802081e306d407886e508490d860da8d5286bb06d47bc4359836a3ca21aac1b51e0908de2db823683eb16042d2867103ea0f1c2f643518a7a0f3429d434586de020c6744343836a0b641a19344841b06d4234820d037617e40434343836a0b645e04341857622e210ac1b5182a08546554069821a045c034433f836a3c3c7d682151eb506c60da81b0866b06d42124333836a0ccc21140c5836a06a40624333858a02842de82d6865f06d43a442e3836a0b8a0afc15f0e150c7e0da8422863b06d40624309836a1aea0afc15f049a0b020afc1b50bbe176c0af86e922260c74073825909de0b24950908b0e1a124c184831f0832149218fc04d278d0c760e6804b05a90b160da8064835b06b47b182331b7d06b610d834482df06d4078416b82de06b203ccd631f8a3f5c6f98f3100f205aa0fec1fd1fad03ee32d83d301f60b12123c2b7048d0c6e24c926286031c1413c42d18b2e081e2fc851e81e30924103405b80b603c4119821d1b6d0b1e1138cf2853b08a41198cec81670a7433d80b2853b3e9c33c8f6e852f2d2c5e6822717a509ae66c91d10f29087e697821f19e105ae2bf816a83a300bc1e280570ef2074212bc3291fa10216042923c84a30ac434e414b8232052a0bac2b5023205d2124c249045708ac1138482849337cc114823f836a37820b5c3c50b4e05ac2e74221878a3f2a0fccc691142006206bc0b90a2a21a4602839301ad07de0db81bb019904f6036813c820b) (ReplayFast.packedGroup 6 0x12a49ac858f0bf20e1400a401f86da01ea00ac01f0d92005203dc03d0d16150424b832b085d00f6003803d0d1a18549b5805d022601ec1b784ba80bb15242a3849705c100f601e869b00ba13a4052809326da2c7a052c05d09da139c01e80d70d3619542f9859b034a076202ec03d01ae1a6c2f98c3b0106449480a85410926125c052855f00ba0694054891d059e32c2054c69b0a82125c396829509fa4dec218405d807a020c34d8541092e124c2a380af0a5e024c02e886706460c94054811f001101760c8805d086213ec1b940d7837206dc04940a58caa17cc05240af8d3619542f98083007a30ec8929015015e035c2a084970716029625380870b46166c05240d78a3a13b427580af0d3619541c4836f094e0d140df40af86da02ba068c45101ad02be0038541092e151c23485750abe020c01e869b0caa14bc25d81e5015e13f4218810b05ce11a42af85f3034a097c04940af8152072c433811e8127136c092408b8212045405f403d811600f41f88100807b00f40418535059604542a480d5092e0fba045c08301a205e429a91251fde022c049926f02e205b413c408b82f214d404191251fde3c2c06880410482022c268926f0a82059c0b680af00b2023a057c4ed09d201040db80af08620ee4095802682f3020c0e38179036e177434d85f30caa0a840e1853a82f3071c04181d10d1a17cc0c8803102f1071e2cd81c703a3185434d936b0195071e2cd81be82a7001c0a9401f8bf2048c2c4800f003e1bfa068c0d10b3614d40df861502221a6a0dfc68d0155034630380d1036e177434d85f30caa021c0e1869b0caa19049f981be838706dc390851d094a440a0dfc1b7010e449432b819b23ea13ac0d941a5810609040bcc1a10a75034689280831fde4fcc78586070cae05e4087811b0c2a2e5c06881910c8217cc0438469034214ec0cd84c3099e0e1438441a18a5e034c28e80668337001c213815b02a6099c0c1c6dd0d5e143c0bec717172648920bcc179025104060be8109022a1524080854682fb44940418fef02fa49bc0b8831104f105f689280831fde5012078c2b127e61e4c2b040e181c202ec0b780bb01e203342aa869881e302ec07886988177340c05d804901c2015c0d240bb81c2153405d40e18176104430d8d0309e613e427f84ed0b22032a05dc0070176340c070817d0aee0aec162840d0faa060c0cd81d082fb038406540bb9a060384065800701c21d140df82b50d22166427b84f109d640ec68181bb26d616e400781e5034205f405d847908ee0b5a05dc4970c52166468183ab0dde09b405d417d800e1d142cc81e509d605f415a86910c52340c0e183ab0dde419c04480ba83870e6c09484f109ee340c176812502b61d940e385c703be06520d0c4ad0386068487c81c323061e5c92a41c389a6119a0dfcd03005d0386207841101c206fc3798d03038604642a98308838b12ac3ed41c38aa603320dfcd03082201241b2841100920696807831e81c3001c20881a50386038415a81a5037e070e23280050f2906fe20880e102320c1a0d2c0070812103c15d8500831f2e9c9b040a5814a0f6c094417f89d213ec14d4173870a1f9c0b982dc82f33b1475f83c11d71056e036815a811b04a422e808c82b7001c50b408d81da04a4046939082971c9414d414385621a62099c073024901de03b90c68253001c0f740eb8ba642d407583f481bf037c22f40d78262035a092c00700da278a052c39506fa0f1c0e2834a812f0d0c1b083c30359020600382b680f3001c541405782320b8a02ac00700da4b9a01dc007069100960a280070576167c216816f040e17e429187410b22005e2f781d080170fec0c78472800f0d4c0058025002e0cac1b680071a06105a005c025000e340c1b6800b0ea20b3416792f50265002e012800b05ce107c1bf82f28017002c012801717724a4c16780a4802f009459f8017000e05e40a5817902b500968a38007004a00ec00580390a46219c02b403b802e01e41598019000e00ec08c83090e8e2282012c01700f2020401281190076002c1f98054804b005c03c82b3000e009418483210aaa07e2012c01700f20acc0038069004a001a040c081002e48a403c82b30512001c18b837f06b60b8c72b8be500d2070c2e5822d0252219c83e81c680f3001c017c0ab02b1005e00b807906fe00bc0038145002e01e41bf802f000e0564433809680f301e4092802f000e0ae40a14079812e001c03c85b90b12049401781430d1a1a4411c82fb02fe4c646cc8e571bfe3b3c0fa8d1082ff0c5400b407980f2049604b802f000e219c1714079805e0c84003405780ae01e40f34097805e005c00380970631005e00b802f000e0c7c017800702fe005c092419f8aba4f0200bc02f000e002c0bc80170f12020c11b819f0bf20b44103812305920e849974057843600e200bc463005e001c11b81a5002e009616882c0802f05e411b81bf034a4dac2fc800b005e001c3468691267a048c00b802503e2026419b805712b9005e00b8bd703d506fe01781be846f002c291802f0072020400381790437019c03c81d083bf08b478a41a5833e05e6433850882b306940ac817906a905660ac8cb8834b0d740ac8f8c833f00bc065800682ff02842de8278824b001c01782c480875084162403b858a001a017c21b0086)) (q (ReplayFast.packedGroup 6 0x454004801b05b62f4200ac015003e219c08b8698803f005401191dd247a49bc00f86990d260ac43c98c250245007e937923d003e1e4c2dc401f801208ec00f4023802a06ec297811b033a008c8fa84cf218a187427384eb0d321a6c12084c30baa059425383010d4d008e00a801a804306e40be401b833a046c0dd91250d321a6c30385f90b7e163c99c801b01a60c0c0ad800900da109c0cd80210d5e01e2010c0830012056c0f28427033612dc0a9850d05ea01e200dc6990bf2020c1a88031034100568a380090bfe199c2d98015033a046c3208083015a06ec54386070042048c37682410066008c1918035003614fc24a401b8a5e006a01ac2e902aa00fc13c4023833a0db48928022806744942758023a3ea066a010c205030e05a439283b6802b0054004923d01e2007e01b8120802b17fc00488670e3e2a1c355401181d6223a004c0830cae005400f80110012008403680230562039c084808b022a19048ee91df02b600cc21884e900b500ce0ad863f076204a405481e502a6090c0d2803d1535008e0048021002a007c0088023010617242bb80e70b42046c0314023819a045c0fe4009804604a40768011003e00540418009099a0ec493383ea80470efc0768011003e005404180cf001300240fe4011811e04a40229125004601b432b80830066125c26784d10b46056c21386ed002216fc0a980350395004601984970022024a01ac1070d5e1b740394033811e01148928023003e005404180330e8e1a3c01a82b1001100d6094820b079a228c00783c707820e9c1968d1b045a33c2019c0230066150427584ed001200540118045003e039c2aa86510dda0ee42558655224a06ec32b80c127e60de41a7812b02e604b4213805d039500ce00f80150022039c01985410a9213a492640338012008a008c091008a008c2d186550dda023c328912500da06ec00a8083056200d40198011070a0102048c0450046168c102808f224a020c0ab8008811f0114892801f002a020c1d884cd110230642be804901cd01160118045001101ce80c8b79072604c40804045802a0114274843305020114274926102521474281912500da005432b808323ba056c05481e502a608240d381a51a921b7440e9019110616fc551855a808b0054011801f008a15dc0a1405d82b649b40a94045885e10cc24b85430226042c0734023a24a007c00a81fd0106008c92d804907620f5201ac021026604a2011c01f002a03340fe8035004620048ef84d1023201ba01ac035110204a400f801503fa03340418731008a065c09f80e5078e133c1cc8198808b00d44408129003e005406681fd01060ac4010854f024a01cc02091f509d24d640ea80450d1e1c1430a862504f10116349836b0ca211440e3838480830494398812902b60e648594035910204a400f8015019a0cbc0118011006a0ac40998020806b007c00a81fd019a0ccc0cb810d02320f1c1e180bf0d1e0252011c881003e00540fe80cd010601b401980f50561007e00f81610012007c2748023006a4d64275801500820afc34e869903e616540f186510365010600f84e90082008c09480830a32336428e82b1008a044c219868f0696016619b81ca808b0ac40208023025200d4041801f0a32336400a805d023a1a3c2b680448083007c274805908620ee4020405980b20106020802301224fcc0474023806a020c00f851919b213a400a83b1099a47fc440926107ae0164020868f0a920afc7938137004500d60418ba502c2007e03d8035003e0054128405b8c7e404c09481e502a6072c2478242807b42a49074035806a020c02d80dd007a016c01a801f002a05ac08881131a0630ec2a18129092e011490a855680b7005400f8035010607740fa8692808b0d2c02d804507820f1c10f8d5883eb05ac2b6813a82d71a5c2b282be800f001c0b540c5800e03120f8c007068105d6003817483df001c123413d800e04f2082c007020907ae003893e8067001c01941e5800e0d7a0efc00704e1076600385fc83a3001c1fe41cb800e099a093c007024d071e00382188387001c14c41bf800e0a8a0dcc007052106a600382fe834f001c11e41a5800e227a0d1c0070575061600381a882ff001c4594179800e0ad20bbc007034d05c60038a0c82db001c4de4167800e283a0a3c0071575040600389ba81bf001c4e040d7800e284a057c007142902a60038a18814b001c4c94035803e005434e8007006a0ac425d4035800e0ad40528147010644c48178129006a007c8fa80150a5e02a400780410696056c09285c7008a15842bb8432815306dc0e6855d0b220a5427e80de814b051c01a80830a5e011c2d782448127005434e401f803e44c42ca91f5172e179a00fd13123ea1e2c00f407b8a8213442a3806f800e068a00fc06f003e0022037c07b003e44c42ca91f5002a0afc89285470a82179c268935902ee05fc1cc8007004204a400a8083024a01bc9d58011042101ee00f8083008e4c3a00fc015003e1a6201ec04701a9007e0898546802b00f43458615002a034c39288010b12125c1b9842e802b005400f803d0d16017430a8fe7224a163c348807b242a10bc27a84fb09fa0a5436081a507321afc0c2812480f700f434580151fce163c29784970956127441d4015a3ea13a427584ed07120a5401e868b085e) (ReplayFast.packedGroup 6 0x148c02280070a42336400d80530052010c274851d00b6180c08791ff00f21a74308405b8036148c02280070a423364029802900862e9408a81b0805300041ed812900b62e94014834680b7000402a83c302be0a741634055809a08ac1198f7e80a7001c00d80528087006c291942102f205ba00dc5210a46001c022851d09d21d0c021803328420154094817900663364216934b00361a6c9308569016e03ec22a401b885a159400d405588b611440e840438a3a148c003804309d201142cd805500b304d42164055802a0804308807924c20152021c3f1000f011428e852309d201640218743000e016c08c80aa80b7032c0a2936b002a184403c91ff00a9001e16b80070581010e022851d0a4613a4021815880b300bc022851d0a4613a402c805b002a184403c805524c247fc10085c502220e041ed405b80665084065936b03b50166022851d0a4613a4021c043002a184403c805524c247fc625810d041501560948055089e0742022c0450162148c02c81ad044e02640778f870b36107c9b582010f0d016602280b1115e015e0bc804f802a0202022c5231bd61484022812924b63efc0d6804f00ae0cfc0328b450bba08846af405790ce013e0d68fcf070608bc5d28f0e808b37ac027852300ae17240224057800237ac0278523005e2e94032404f8a4650842908015022e013c1d683db168a163c596833e809f508408b8119009e0f6c5a281ce809f508408b800119b201240538192809b370c6f282290699011603281ac807b01d4092403b8526049201bc49d06160aba01acb31024900b603680a480570c341604029878e0f046ac821d1a5d005609282b10052020c9f991250012005402c91df0916470408d811902520e1c036842703ca02f41c98cf11bc601d421c816c802b00a41588001023600540b0854680530ac4014800102360d8a014c2b1066e01b405482b1005201b4240802d00560c3a016c62901c201841ee402b80520b94240830b02a2079415880bd005604b40ba890f02520e1c94b402b824a00ac8a1812923de077a015c11b02320d5c6bd869125a623da014c06d056205dc1b18337015201b415880a50ebe37ec1218171026202f471685bb1b31003e7bd83c51f05003608f858908590006007800d005200045a2803c8003003c01e800d02f200a400680010056015a000c00d0052046401b8000805300a4040800c805300a4162802b801e00b40064029801e0034014802b005b1a4401e402b805207bc0064029801e00f409d8029001a16540bc876306b2085413f805b030100a6007856b0079003e00681790052003400780bb1a0600ac02480a7063d00ae68180290589003e014800d0c22003c0248119000218fc01a802b0b26260c20486748057120c1c68747032e19dc0cc400f805200b419780290906184409e803b03fa120c45186770cda0f3401585930b56082c806800f18961182016c029058a00a4241802d027a00ee00091cf077a1e52016c59d0076013c36a8d23005a495201dc029007601ac000403b805207f430885b50906228c336802b844a08c41094029811e1664015808b10c6017401d804500521844031804d073e446c09481ed02b6170410b40638056022c02e8063005a49ca047c05d0b3200ac04585710aa20ebc1e8408b80ba00ec02285990746073401c405f80da049a02ec045005614f41d18599007600a402e81cd01c50176022802b0a7a0e6c2cc851f007600a40948d03033e0dec1e38216807701142cc800d00562cb41cd8407040e018c9b5846500ce14bc299806703ae00ec0fd4045805600a42cc80450f2a0eac1d2800f0b7204a41bd803901c60f1c2e585e5042d01160158045081a00b2022c045005700a400680bb0d220dc4015805d19b2032a015c691005606540f381ad06c20f1c094831b098e07141ef4029801a104415e8029008a1a4448840458a7a018c0164029875a119415e84110092166400684a3076a0ecc1e780290a7a15c403183af0b5d00a60ea802a801b00a400680450092104415e8599075a131c00980d5013e028c047808b09460ecc1e7803f1172017a047c53d0aa20ebc0f8408b805200340228911049a02aa03cc1d903a210f4036814680e7219c01c404580f200a2006c00d00660a341ae400d890600a4045808f0c22011405985ab00e6031c06180930b264f1c20780e9090602cc02285ab0c1607dc0de86cf001a0244082828f0381024e04780970251023e045808f090502461d79180811f00048e784cd100204f2045c02900e6038403cc02f049a00f2039c029005e2e9419a4029805205ba031c51d0001017e310853a807f13ac2fa83af03c100a6216825d005100b68988000805300a4019402b805a00ac094819506c20f1c0d6402d832a0d840f4835880570efc01e8669005603b41588d03032a0d541b0802d06b100ae0bc8033032a0d841ac81ad01fa08fc122803f06aa00ac241405d816a4b42016c581005a0a0a02dc11306c50116022867b0cda0952022c1c10cde0962020c1bf015d00fe0bc824a807b0f6c1a58128806f477491e85e8806b18fc13540318322088c0188066806701b40f54023a26204a200fc06d02cd006e07c801b01e603fc705401b8c32384200ac015092e017c2a4811b003600248a38bd10d3643140d5401b802a125c2a084ed0a92))) (q (q (ReplayFast.packedGroup 6 0x21a006c06d000e035c00482430966142c7f2882d0ba600340ad830b13660a2c16c8ac2801b001c004824300da035c7f2882b21a6054c185815102fe001400f86dd026e000c0e580011bee1c9415685a902c60d3c15591d7052a058400c84f9020608d425e40038dea1cc472391fb025a0d3c001400986160544002801f00da001c06b84cb0752120470c814102b6072c0c284d5021e42440a9803720460e5a003d147001a054c002801f00121844036817f0a3a0044019800700de0294809808d0252079400980d10485001e245815b0dba000412d8df7000a007c004861100da05fc28e815109a20c2c09b8163055a12042d482ab004e0d3c12183bb23ae2b1428884b709f2223c09482350ba6053c00382d90515004628e806d00221514052401180da05fc0008005003e053400981530916056c36e801080271c9428e80010a5e4a6c36a8b9107a6014482140118002001400f814d03ca1454245815b00121844392851d048604c488186a90da613045bc901f0251003603681cb001a004c004861102fe451c0a987170c8a00540ce80a5002e006c1f3802100221aa43678243097204c42838b1d066e181c14f402180da02940a986110396056c3fc91250485006e03680090c22451c00a819d014a054c322817f0396010400d8021002244940d240118012184426786e9061a1c3c01582d50b7e012c012814900ee004417c82a909b10096322871710fa221486988590eae0994011c34f00ed00860e587170a2e14bc39a802110fa1b6c36e90d302b61d5c267830d0e1e00ac1a782f3102e0b4a00dc1cb0e2e145c35487350042221c36e881b02b6315c3678242802f072c38b806d0a3614fc1048041030612e4098815b20a62c7200ac1530c8a072c004854709d20db40b081d7069e07fc06c8aaf11261f3401d828480230bbc17885410a5e139c3c6400d8026451c00486110066003403792e103ca115c0368041014a070c0e5815300221c5c3228685061a214c9c282f6801b01b400481c30c2200cc0e584d1061642440a982f70e2e19141a7875711262164588800c8027001400f4011801200640e5815b0ff2098a002c0050022061400882a5006500468a380170022184422386470842095a008d14702a6005c285801102524d5441590d3101a110400a84210c9a4e8421584dd0036063a008c00503be00440e582a702b6054c36e80150026142c3268421087631fc272801b84d209d413d8f851e6e4e0c790401383ca0004064401182a600441218013002f00140ef40138e2e1934036848702fe079409c839b21ea02942c386a904dd004600a800500da054c00885df002612e425980df02a20c4c0449005236a0b6401a40138bbe134c38b864d000a0c3409786a900261d5c1a7806d01ae062472e80a480271c5c28b888f112a174c85a90ed18ae11d423885cd025a0e4419b818b050e14e42c38a85139d0046326801502b612dc35786dd0e7a060c4488607104e48fc34e400580360fcc2108005002600ca002c01b004a008c8a38005224a072c0ad852b27e6109c0a98017002100162108019000a0ca421e8fd0804700940ad801b0a3a0494017806b0052181c323843d0526170c3418853101a4714011402f80021bb4092851d004a056c00d842100da0064002843d0526170c34383c910a6215c0d4880d104e054c8e286dd025209dc8d580a48053147400083d90c2100968a3848b0396009432384210cd20ca400d843d04b233140a98609087a0f9428a871704060cec0c68804804b1ba48a384cf003600648fa879702520c3488987110d5216fc03f82088037079400d91470032108403681270652473c7e884430251006e04181e4802f1c5438b81cb00020b7a009c0db087e02e46f5809d1c210046008873c801f0a9c308400d9fda0792003c001075e03dc927400580be0062000c0050002001c03d4005801a0014000800f00e65082007c0050002015c062400d800a015c01840058002003c03e800f001a001c002934b029500160068057000e0012007c057085a0fc4021400d805218a400094210346005a000c02900ae000402c802e800b009488840018052001415e81290072045402b8867010a0002002c029001a00142ec85d707e201cc2b74005805200342c78005003601c2002c057005200342c780050026068c0074005800a0832007c057008a003a009c029001a163c02b83af036e00ba007c0070b5d00360148039001a045400782bd08220eb4024859912220dc425183b30026131c003803f0b5d003e01c800d022a000402b800f041e0f6c0948029008e013402783c310ce3d5a027c8671ea5013608a8001041e1132023c1150002083c1ed8129008e0f041e388671a5d011e08a88671a61003e1ed8129008e01340078d3e809b0f041e38d3c808f0f6c0238128801b015c0068031800e00c4014400d8052166c2c1802900ae0032023cf831a820f0c7be404380ae0cd201cc057007206c401c8043008e015c5d2831c808f00e402b815902f6010a022c047005d00e6021803900860fc4034404380ae180c02b8007034650940da8066802f015c003801700ce10b201cc0a10b7100a6003814a803706dc0dd8038800f010c027801b0a42148c0038cd9008a014c02d8029025201741e0804d00aa08ac193405d871e08ac28283688053) (ReplayFast.packedGroup 3 0x54c1219007003a0d3c5504009800e01b406b8003005a0f2c41590d302ee142c002801f0a62072c004824308ca0034186815b024a11f409483b1098e06bc8a381530e2e0e5c803827d1cc1003600680090136090a006c007000600b40bb815b1d3e0c1409240098396001c03680d7000600b41e5882f220e12fc0bf8005003e11b40c486a9034a1ba4186802b05aa4cb4997804b0662009c23d815308d6431c1ce834f0252448c248803d02b9000e848800904860c2c0a8806d000e035c0bf8005003e054c00684d702b61b747f2882b21a604dc6588c9700060d3c0e591d7000237dc12d85a90032058c081802703a6)) (q (ReplayFast.packedGroup 2 0x360048001000e01b406b8003005a0f2c41685d30a26460417586a918ae090a002c0091bee0004003806d01ae000c01683cb1056434c0bf8005003e00442d4801302a6003400786cb0c8a0b043ab81c90045004e1f0912080230c34006c15b0012001c03680d7000600b41e5882b21a620b429491470ebe) (q (ReplayFast.packedGroup 1 0x1d7c00380090e4a00340f2800509c20004398806d01ae000c01683cb105a174c3d184bf02ee142c1218189049e4ffc350833900161f843eb82c31d19) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28869 : (runProg 6 (evenMask 217) (s28869,get4 s28869 0) p28869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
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
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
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
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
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
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 54] [40] 0 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h15 h16 h23 h27 h64 h78 h79 h84 h87 h90 h91 h93 h104 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u89 := (R u93 (R u91 (R u90 Z1281 90) 91) 93)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28869 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3654,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u23 Z1045 23),(R (R Z5217 u15 15) u79 79),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1965,Z6324,Z1965,Z1965⟩,⟨(R u113 Z2725 113),Z7086,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z172,Z3875,Z172,Z172⟩,⟨(R u23 Z1168 23),(R Z5401 u84 84),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2204,Z6550,Z2204,Z2204⟩,⟨(R Z2862 u64 64),(R Z7339 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z372,Z4568,Z372,Z372⟩,⟨Z1431,Z5848,Z1431,Z1431⟩,⟨(R u109 Z2328 109),(R Z6764 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3078 u64 64),Z7458,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4882,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R Z1673 u128 128),Z6120,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u49 Z2526 49),(R Z6919 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3359,(R (R Z7672 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3713,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1106,(R (R Z5281 u15 15) u79 79),Z1106,Z1106⟩,⟨Z1996,Z6364,Z1996,Z1996⟩,⟨Z2769,(R Z7181 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z226 65),Z4088,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1215,Z5499,Z1215,Z1215⟩,⟨(R u107 Z2234 107),Z6586,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u49 Z2898 49),(R Z7363 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z403 u104 104),Z4704,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u93 Z1501 93),Z5980,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2361 109),(R (R Z6792 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3137 109),(R Z7506 u104 104),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z823,(R (R Z4934 u15 15) u79 79),Z823,Z823⟩,⟨Z1774,(R Z6170 u16 16),Z1774,Z1774⟩,⟨(R u113 Z2558 113),Z6937,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3451,(R Z7776 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3794,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1128,(R (R Z5299 u15 15) u79 79),Z1128,Z1128⟩,⟨Z2054,Z6440,Z2054,Z2054⟩,⟨Z2787,(R (R Z7286 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z276,(R (R Z4228 u15 15) u79 79),Z276,Z276⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),Z5773,(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u43 Z2250 43),(R Z6656 u104 104),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u90 Z2976 90),(R Z7389 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4776 u15 15) u79 79),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u93 (R u90 Z1550 90) 93),Z6022,(R u93 (R u90 Z1550 90) 93),(R u93 (R u90 Z1550 90) 93)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6824,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3189,Z7588,Z3189,Z3189⟩⟩,⟨⟨(R Z905 u26 26),Z5016,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1849,(R (R Z6230 u64 64) u128 128),Z1849,Z1849⟩,⟨Z2645,Z6973,Z2645,Z2645⟩,⟨Z3517,Z7823,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3843,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1151 23),(R Z5374 u84 84),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2072,Z6484,Z2072,Z2072⟩,⟨(R Z2836 u87 87),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R (R Z4246 u15 15) u79 79),(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨(R u90 (R Z1357 u89 89) 90),Z5807,(R u90 (R Z1357 u89 89) 90),(R u90 (R Z1357 u89 89) 90)⟩,⟨(R u45 Z2311 45),(R (R Z6700 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3016 43),(R Z7417 u104 104),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z590 u16 16),Z4859,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1636,Z6068,Z1636,Z1636⟩,⟨(R u113 Z2509 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3262 u128 128),(R (R Z7626 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z995,(R (R (R Z5193 u15 15) u79 79) u84 84),Z995,Z995⟩,⟨(R Z1889 u104 104),(R Z6282 u16 16),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2675,(R (R Z7008 u64 64) u128 128),Z2675,Z2675⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3675,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1091 u87 87),(R (R Z5221 u15 15) u79 79),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1976,Z6332,Z1976,Z1976⟩,⟨Z2748,Z7115,Z2748,Z2748⟩⟩,⟨⟨Z185,Z3879,Z185,Z185⟩,⟨Z1201,(R Z5408 u84 84),Z1201,Z1201⟩,⟨(R u43 Z2213 43),Z6558,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2866 u64 64),(R (R Z7343 u16 16) u89 89),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z380,Z4580,Z380,Z380⟩,⟨(R u91 (R u90 Z1440 90) 91),Z5869,(R u91 (R u90 Z1440 90) 91),(R u91 (R u90 Z1440 90) 91)⟩,⟨(R u45 Z2332 45),(R (R Z6773 u16 16) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3099 u128 128),(R (R Z7473 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u14 Z676 14),Z4894,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6132,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6923 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3392,Z7678,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1110,(R (R Z5286 u15 15) u79 79),Z1110,Z1110⟩,⟨Z2021,Z6386,Z2021,Z2021⟩,⟨Z2774,(R Z7185 u16 16),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4189 u15 15) u79 79) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1221,Z5753,Z1221,Z1221⟩,⟨(R u107 Z2238 107),Z6594,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2946,(R Z7367 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4734 u15 15) u79 79),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 (R Z1514 u89 89) 93),Z5992,(R u93 (R Z1514 u89 89) 93),(R u93 (R Z1514 u89 89) 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6805 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3145 109),(R (R Z7538 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z827 u78 78) u79 79),(R Z4943 u84 84),(R (R Z827 u78 78) u79 79),(R (R Z827 u78 78) u79 79)⟩,⟨Z1780,Z6184,Z1780,Z1780⟩,⟨(R u49 Z2588 49),Z6942,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3456,(R Z7783 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3811,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1136,(R (R Z5303 u15 15) u79 79),Z1136,Z1136⟩,⟨Z2058,(R Z6450 u89 89),Z2058,Z2058⟩,⟨(R u23 Z2802 23),(R Z7295 u16 16),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z289,(R (R Z4232 u15 15) u79 79),Z289,Z289⟩,⟨(R u90 Z1344 90),Z5778,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u107 Z2271 107),(R (R (R Z6672 u64 64) u104 104) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2984,(R Z7393 u16 16),Z2984,Z2984⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4781 u15 15) u79 79),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u90 Z1558 90),Z6034,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R (R Z2486 u104 104) u128 128),Z6843,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,⟨(R Z3206 u128 128),Z7600,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u90 Z926 90),Z5023,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1858,(R Z6240 u16 16),Z1858,Z1858⟩,⟨Z2649,Z6978,Z2649,Z2649⟩,⟨Z3528,(R Z7833 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z139,Z3854,Z139,Z139⟩,⟨(R u23 Z1156 23),(R Z5378 u84 84),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6496 u89 89),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2840,(R Z7323 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R (R Z4250 u15 15) u79 79),(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,⟨(R u91 Z1392 91),Z5816,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u109 Z2315 109),Z6713,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 (R u91 Z3035 91) 107),Z7425,(R u107 (R u91 Z3035 91) 107),(R u107 (R u91 Z3035 91) 107)⟩⟩,⟨⟨Z597,Z4866,Z597,Z597⟩,⟨(R (R Z1649 u16 16) u64 64),Z6086,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),Z6892,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3322,Z7648,Z3322,Z3322⟩⟩,⟨⟨Z999,(R (R (R Z5201 u15 15) u79 79) u84 84),Z999,Z999⟩,⟨(R u109 Z1924 109),Z6294,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2679 u84 84),(R Z7023 u104 104),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1098,(R (R Z5271 u15 15) u79 79),Z1098,Z1098⟩,⟨Z1988,Z6340,Z1988,Z1988⟩,⟨Z2756,(R (R (R Z7162 u64 64) u104 104) u128 128),Z2756,Z2756⟩⟩,⟨⟨(R Z191 u84 84),Z3883,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u23 Z1206 23),(R Z5413 u84 84),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u43 Z2224 43),(R (R Z6568 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2879,(R (R Z7349 u16 16) u89 89),Z2879,Z2879⟩⟩,⟨⟨Z385,Z4600,Z385,Z385⟩,⟨(R u91 Z1446 91),Z5956,(R u91 Z1446 91),(R u91 Z1446 91)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3103 u128 128),Z7479,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R u14 Z692 14) u16 16),(R (R Z4922 u15 15) u79 79),(R (R u14 Z692 14) u16 16),(R (R u14 Z692 14) u16 16)⟩,⟨Z1731,(R Z6148 u104 104),Z1731,Z1731⟩,⟨(R u113 Z2550 113),(R Z6927 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3399,(R (R Z7687 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,(R (R Z5290 u15 15) u79 79),Z1114,Z1114⟩,⟨(R Z2044 u104 104),(R (R Z6398 u64 64) u128 128),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2778,Z7218,Z2778,Z2778⟩⟩,⟨⟨Z247,(R (R Z4196 u15 15) u79 79),Z247,Z247⟩,⟨Z1243,Z5759,Z1243,Z1243⟩,⟨Z2242,Z6620,Z2242,Z2242⟩,⟨Z2960,(R (R Z7377 u16 16) u104 104),Z2960,Z2960⟩⟩,⟨⟨(R u14 Z472 14),Z4743,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1519,Z6002,Z1519,Z1519⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6812 u104 104),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3158,(R (R Z7563 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4961,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1815 107),Z6194,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2605 113),Z6959,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3491,Z7788,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z87,Z3823,Z87,Z87⟩,⟨Z1140,(R (R Z5307 u15 15) u79 79),Z1140,Z1140⟩,⟨Z2062,Z6458,Z2062,Z2062⟩,⟨Z2816,(R Z7302 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z296,(R (R Z4237 u15 15) u79 79),Z296,Z296⟩,⟨(R u90 Z1349 90),Z5788,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2275 107),Z6680,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2989,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z4790 u84 84),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u23 Z1581 23),Z6044,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u49 Z2495 49),Z6852,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3210 u128 128),(R Z7612 u104 104),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R Z960 u27 27),Z5033,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1877,(R Z6256 u16 16),Z1877,Z1877⟩,⟨Z2653,Z6997,Z2653,Z2653⟩,⟨Z3547,(R (R (R Z7841 u64 64) u104 104) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z159,Z3861,Z159,Z159⟩,⟨(R u23 Z1160 23),(R Z5382 u84 84),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2176,(R Z6518 u89 89),Z2176,Z2176⟩,⟨Z2846,(R Z7328 u16 16),Z2846,Z2846⟩⟩,⟨⟨Z356,(R Z4276 u84 84),Z356,Z356⟩,⟨(R u91 Z1404 91),Z5828,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u109 Z2320 109),Z6724,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 (R u91 Z3044 91) 107),Z7432,(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨Z608,Z4871,Z608,Z608⟩,⟨Z1654,Z6094,Z1654,Z1654⟩,⟨(R u113 Z2517 113),Z6902,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3327,Z7655,Z3327,Z3327⟩⟩,⟨⟨Z1003,(R (R (R Z5205 u15 15) u79 79) u84 84),Z1003,Z1003⟩,⟨Z1939,Z6304,Z1939,Z1939⟩,⟨(R u49 Z2688 49),Z7032,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1102,(R (R Z5275 u15 15) u79 79),Z1102,Z1102⟩,⟨(R Z1992 u104 104),Z6352,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2762,(R Z7176 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z3984 u15 15) u79 79),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1211 23),Z5478,(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u107 Z2229 107),(R Z6578 u104 104),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2890 u104 104) u128 128),(R (R Z7356 u16 16) u104 104),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨Z393,Z4636,Z393,Z393⟩,⟨(R u90 Z1455 90),(R Z5968 u16 16),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2356 109),Z6784,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3113 45),(R (R Z7488 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R (R u14 Z697 14) u16 16),(R (R Z4930 u15 15) u79 79),(R (R u14 Z697 14) u16 16),(R (R u14 Z697 14) u16 16)⟩,⟨Z1756,Z6160,Z1756,Z1756⟩,⟨(R u113 Z2554 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3434,(R (R Z7740 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1124,(R (R Z5295 u15 15) u79 79),Z1124,Z1124⟩,⟨Z2050,Z6416,Z2050,Z2050⟩,⟨Z2783,Z7261,Z2783,Z2783⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z4220 u15 15) u79 79),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R (R Z1250 u84 84) u87 87),Z5766,(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨(R u43 Z2246 43),Z6640,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2970 u26 26),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z489,Z4750,Z489,Z489⟩,⟨(R (R Z1541 u26 26) u29 29),Z6014,(R (R Z1541 u26 26) u29 29),(R (R Z1541 u26 26) u29 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6819,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3181 u64 64),Z7573,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5012,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1828 107),Z6218,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2616 113),Z6966,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3498,(R (R Z7793 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1146,(R (R Z5311 u15 15) u79 79),Z1146,Z1146⟩,⟨Z2066,(R Z6472 u104 104),Z2066,Z2066⟩,⟨Z2827,(R (R Z7309 u16 16) u89 89),Z2827,Z2827⟩⟩,⟨⟨Z300,(R (R Z4241 u15 15) u79 79),Z300,Z300⟩,⟨(R u90 Z1353 90),Z5794,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 Z2300 45),Z6692,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2993,(R (R Z7410 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z579,(R Z4795 u84 84),Z579,Z579⟩,⟨(R u93 (R u91 Z1611 91) 93),Z6056,(R u93 (R u91 Z1611 91) 93),(R u93 (R u91 Z1611 91) 93)⟩,⟨(R u49 Z2505 49),Z6865,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3236 u64 64),(R Z7619 u104 104),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z991,Z5052,Z991,Z991⟩,⟨(R Z1885 u104 104),(R (R Z6270 u16 16) u104 104),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2662,Z7004,Z2662,Z2662⟩,⟨Z3559,(R (R Z7847 u64 64) u128 128),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z164,Z3866,Z164,Z164⟩,⟨(R u23 Z1164 23),(R Z5393 u84 84),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2196,Z6534,Z2196,Z2196⟩,⟨Z2853,(R Z7333 u16 16),Z2853,Z2853⟩⟩,⟨⟨Z363,Z4364,Z363,Z363⟩,⟨(R u91 (R Z1410 u89 89) 91),Z5837,(R u91 (R Z1410 u89 89) 91),(R u91 (R Z1410 u89 89) 91)⟩,⟨(R u109 Z2324 109),(R (R Z6747 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3073 u64 64),(R (R Z7452 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z615,Z4878,Z615,Z615⟩,⟨Z1662,(R Z6108 u16 16),Z1662,Z1662⟩,⟨Z2522,Z6913,Z2522,Z2522⟩,⟨Z3351,(R (R Z7659 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z1007,(R (R Z5213 u15 15) u79 79),Z1007,Z1007⟩,⟨Z1955,Z6314,Z1955,Z1955⟩,⟨(R u113 Z2714 113),(R Z7058 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1067 u29 29),(R (R Z5218 u15 15) u79 79),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1967,(R Z6326 u104 104),Z1967,Z1967⟩,⟨(R u113 Z2726 113),Z7098,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z174,Z3876,Z174,Z174⟩,⟨(R u23 Z1170 23),(R Z5402 u84 84),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2205,Z6552,Z2205,Z2205⟩,⟨Z2863,(R Z7340 u16 16),Z2863,Z2863⟩⟩,⟨⟨(R Z377 u16 16),Z4570,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1432,Z5849,Z1432,Z1432⟩,⟨Z2329,(R Z6766 u16 16),Z2329,Z2329⟩,⟨Z3087,Z7459,Z3087,Z3087⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4884,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R Z1674 u128 128),Z6124,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2527 49),(R Z6920 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3373,(R Z7673 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3715,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1107,(R (R Z5282 u15 15) u79 79),Z1107,Z1107⟩,⟨Z2006,Z6366,Z2006,Z2006⟩,⟨Z2771,(R (R Z7182 u16 16) u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z227 65),Z4108,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1216,Z5500,Z1216,Z1216⟩,⟨(R u107 Z2235 107),Z6588,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u49 Z2902 49),(R (R Z7364 u16 16) u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z406,Z4716,Z406,Z406⟩,⟨(R u93 Z1506 93),Z5984,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2363 109),Z6794,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3139 109),Z7507,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z824 u78 78) u79 79),(R (R Z4935 u15 15) u79 79),(R (R Z824 u78 78) u79 79),(R (R Z824 u78 78) u79 79)⟩,⟨Z1775,Z6174,Z1775,Z1775⟩,⟨Z2575,Z6939,Z2575,Z2575⟩,⟨Z3452,Z7778,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1131,(R (R Z5300 u15 15) u79 79),Z1131,Z1131⟩,⟨Z2055,Z6444,Z2055,Z2055⟩,⟨Z2795,(R (R Z7289 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z277,(R (R Z4229 u15 15) u79 79),Z277,Z277⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),Z5775,(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u43 Z2252 43),(R Z6660 u104 104),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u90 Z2979 90),(R Z7390 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4778 u15 15) u79 79),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u93 (R u90 Z1552 90) 93),(R (R Z6026 u64 64) u128 128),(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R Z2483 u104 104),Z6825,(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨Z3201,Z7593,Z3201,Z3201⟩⟩,⟨⟨Z906,Z5019,Z906,Z906⟩,⟨Z1850,(R (R Z6232 u64 64) u128 128),Z1850,Z1850⟩,⟨Z2646,Z6975,Z2646,Z2646⟩,⟨Z3521,(R (R Z7826 u64 64) u128 128),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1152 23),(R Z5375 u84 84),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6486,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2837 u87 87),(R Z7320 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z4247 u15 15) u79 79),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨(R u90 (R Z1358 u89 89) 90),Z5812,(R u90 (R Z1358 u89 89) 90),(R u90 (R Z1358 u89 89) 90)⟩,⟨(R u45 Z2312 45),Z6702,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3028 107),Z7418,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z591 u16 16),Z4860,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1646 u16 16),Z6074,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2510 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3317,(R (R Z7629 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z996,(R (R (R Z5198 u15 15) u79 79) u84 84),Z996,Z996⟩,⟨Z1890,(R Z6284 u16 16),Z1890,Z1890⟩,⟨(R Z2676 u84 84),(R Z7016 u104 104),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,(R (R Z5268 u15 15) u79 79),Z1095,Z1095⟩,⟨Z1979,Z6334,Z1979,Z1979⟩,⟨Z2749,(R (R Z7117 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R Z188 u84 84),Z3880,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u23 Z1203 23),(R Z5409 u84 84),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u43 Z2214 43),Z6560,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2867,(R (R Z7344 u16 16) u89 89),Z2867,Z2867⟩⟩,⟨⟨Z381,Z4584,Z381,Z381⟩,⟨(R u91 (R u90 Z1442 90) 91),Z5870,(R u91 (R u90 Z1442 90) 91),(R u91 (R u90 Z1442 90) 91)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6774 u16 16),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3100 u128 128),(R Z7474 u104 104),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u14 Z677 14),Z4898,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6134,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2531 49),(R Z6924 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3393,Z7683,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1111,(R (R Z5287 u15 15) u79 79),Z1111,Z1111⟩,⟨Z2038,Z6390,Z2038,Z2038⟩,⟨Z2775,(R Z7186 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4190 u15 15) u79 79) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1227,Z5754,Z1227,Z1227⟩,⟨(R u107 Z2239 107),(R (R Z6598 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2949,(R Z7368 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R Z455 u89 89),(R Z4735 u84 84),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u93 (R Z1515 u89 89) 93),Z5994,(R u93 (R Z1515 u89 89) 93),(R u93 (R Z1515 u89 89) 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6806,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7551 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z828 u79 79),(R Z4946 u84 84),(R Z828 u79 79),(R Z828 u79 79)⟩,⟨Z1781,Z6186,Z1781,Z1781⟩,⟨(R u113 Z2602 113),Z6944,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3458,(R Z7784 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3813,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1137,(R (R Z5304 u15 15) u79 79),Z1137,Z1137⟩,⟨Z2059,(R Z6452 u89 89),Z2059,Z2059⟩,⟨(R u23 Z2805 23),(R Z7298 u16 16),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z292,(R (R Z4233 u15 15) u79 79),Z292,Z292⟩,⟨(R u90 Z1346 90),Z5779,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u107 Z2272 107),Z6674,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u90 Z2985 90),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4782 u15 15) u79 79),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1560,(R Z6038 u16 16),Z1560,Z1560⟩,⟨(R u49 Z2490 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3207 u128 128),Z7601,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u90 Z927 90),Z5027,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1861,(R Z6244 u16 16),Z1861,Z1861⟩,⟨Z2650,Z6980,Z2650,Z2650⟩,⟨Z3536,(R (R (R Z7836 u64 64) u104 104) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨(R u23 Z1157 23),(R Z5379 u84 84),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6498 u89 89),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2841,(R Z7325 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z4251 u15 15) u79 79),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u91 Z1394 91),Z5818,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u109 Z2316 109),(R Z6715 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3037 107),(R Z7428 u104 104),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z599,Z4867,Z599,Z599⟩,⟨(R (R Z1650 u16 16) u64 64),Z6088,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),(R Z6895 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3324,(R (R Z7651 u64 64) u128 128),Z3324,Z3324⟩⟩,⟨⟨Z1000,(R (R (R Z5202 u15 15) u79 79) u84 84),Z1000,Z1000⟩,⟨(R u109 Z1925 109),Z6296,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2680 u84 84),(R (R (R Z7026 u64 64) u104 104) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1099,(R (R Z5272 u15 15) u79 79),Z1099,Z1099⟩,⟨Z1989,Z6342,Z1989,Z1989⟩,⟨Z2757,(R Z7173 u16 16),Z2757,Z2757⟩⟩,⟨⟨(R Z192 u84 84),Z3884,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u23 Z1208 23),(R Z5414 u84 84),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u107 Z2226 107),Z6570,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R (R (R Z7352 u16 16) u64 64) u89 89) u128 128),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z387,Z4620,Z387,Z387⟩,⟨(R u91 Z1449 91),Z5958,(R u91 Z1449 91),(R u91 Z1449 91)⟩,⟨(R u45 Z2337 45),Z6779,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3104 u128 128),Z7480,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R Z4927 u15 15) u79 79),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1742,Z6152,Z1742,Z1742⟩,⟨(R u113 Z2551 113),(R Z6928 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3417,(R (R (R Z7704 u64 64) u89 89) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1115,(R (R Z5291 u15 15) u79 79),Z1115,Z1115⟩,⟨(R Z2046 u104 104),(R (R Z6400 u64 64) u128 128),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2780,Z7229,Z2780,Z2780⟩⟩,⟨⟨(R u14 Z249 14),(R (R Z4214 u15 15) u79 79),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1247,Z5761,Z1247,Z1247⟩,⟨(R u43 Z2243 43),(R (R Z6628 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2963,(R Z7378 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R u14 Z477 14),Z4745,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u14 Z1533 14),(R Z6008 u104 104),(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6813,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3176,Z7569,Z3176,Z3176⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4962,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1818 107),Z6198,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2612 113),Z6962,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3493,(R (R Z7790 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3826,Z88,Z88⟩,⟨Z1142,(R (R Z5308 u15 15) u79 79),Z1142,Z1142⟩,⟨Z2063,Z6460,Z2063,Z2063⟩,⟨Z2818,(R Z7303 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4238 u15 15) u79 79),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u90 Z1350 90),Z5789,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2276 107),Z6682,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u90 Z2990 90),Z7399,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z4791 u84 84),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u93 (R u91 Z1599 91) 93),Z6048,(R u93 (R u91 Z1599 91) 93),(R u93 (R u91 Z1599 91) 93)⟩,⟨(R u49 Z2496 49),(R (R Z6855 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3232 u64 64),Z7613,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u91 Z982 91),Z5038,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1879,(R Z6258 u16 16),Z1879,Z1879⟩,⟨Z2654,(R (R Z7000 u64 64) u128 128),Z2654,Z2654⟩,⟨Z3548,(R (R (R Z7842 u64 64) u104 104) u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z160,Z3862,Z160,Z160⟩,⟨(R u23 Z1161 23),(R Z5384 u84 84),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2177,(R Z6524 u89 89),Z2177,Z2177⟩,⟨Z2847,(R Z7330 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z357,(R Z4307 u84 84),Z357,Z357⟩,⟨(R u91 (R Z1407 u89 89) 91),Z5833,(R u91 (R Z1407 u89 89) 91),(R u91 (R Z1407 u89 89) 91)⟩,⟨(R u109 Z2321 109),Z6727,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R (R Z7433 u64 64) u128 128),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨Z610,Z4872,Z610,Z610⟩,⟨Z1656,(R (R Z6098 u64 64) u128 128),Z1656,Z1656⟩,⟨(R u113 Z2518 113),Z6904,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3328,Z7656,Z3328,Z3328⟩⟩,⟨⟨Z1004,(R (R (R Z5206 u15 15) u79 79) u84 84),Z1004,Z1004⟩,⟨Z1943,(R Z6306 u89 89),Z1943,Z1943⟩,⟨(R u113 Z2708 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1103,(R (R Z5276 u15 15) u79 79),Z1103,Z1103⟩,⟨(R Z1993 u104 104),Z6356,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2763,(R (R Z7177 u16 16) u89 89),Z2763,Z2763⟩⟩,⟨⟨(R u1 Z206 1),Z4016,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1212,Z5482,Z1212,Z1212⟩,⟨(R u107 Z2230 107),(R Z6580 u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2891 u104 104) u128 128),(R Z7357 u16 16),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨Z396,Z4644,Z396,Z396⟩,⟨Z1458,Z5970,Z1458,Z1458⟩,⟨(R u109 Z2357 109),Z6786,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 Z3117 45),Z7492,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z820,(R (R Z4931 u15 15) u79 79),Z820,Z820⟩,⟨Z1768,Z6162,Z1768,Z1768⟩,⟨(R u113 Z2555 113),Z6933,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3436,(R (R Z7762 u64 64) u128 128),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1125,(R (R Z5296 u15 15) u79 79),Z1125,Z1125⟩,⟨Z2051,Z6420,Z2051,Z2051⟩,⟨Z2784,(R (R Z7264 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨Z263,(R (R Z4222 u15 15) u79 79),Z263,Z263⟩,⟨(R Z1251 u87 87),Z5769,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u43 Z2247 43),Z6642,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2971 u26 26),(R (R Z7384 u16 16) u104 104),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u90 Z495 90),(R (R (R Z4768 u15 15) u79 79) u84 84),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u93 (R u90 Z1546 90) 93),Z6016,(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6820,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3182 u64 64),Z7574,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5013,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1830 107),Z6220,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2617 113),Z6967,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3500,(R (R Z7795 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1147,(R (R Z5312 u15 15) u79 79),Z1147,Z1147⟩,⟨Z2067,Z6476,Z2067,Z2067⟩,⟨Z2830,(R Z7310 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z4243 u15 15) u79 79),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u90 (R Z1354 u89 89) 90),Z5797,(R u90 (R Z1354 u89 89) 90),(R u90 (R Z1354 u89 89) 90)⟩,⟨(R u45 Z2301 45),Z6694,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2999,Z7411,Z2999,Z2999⟩⟩,⟨⟨(R Z586 u16 16),(R Z4796 u84 84),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1625,Z6062,Z1625,Z1625⟩,⟨(R u113 Z2506 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3258 u128 128),(R (R (R Z7622 u64 64) u104 104) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z992,Z5053,Z992,Z992⟩,⟨(R Z1886 u104 104),(R (R Z6272 u16 16) u104 104),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2665,Z7005,Z2665,Z2665⟩,⟨Z3560,(R (R Z7850 u64 64) u128 128),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z165,Z3868,Z165,Z165⟩,⟨(R u23 Z1165 23),(R Z5394 u84 84),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2201,Z6536,Z2201,Z2201⟩,⟨Z2856,(R Z7334 u16 16),Z2856,Z2856⟩⟩,⟨⟨Z365,Z4556,Z365,Z365⟩,⟨(R u91 Z1411 91),Z5838,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2325 109),(R Z6748 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3075 u64 64),(R Z7455 u104 104),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z616,Z4879,Z616,Z616⟩,⟨Z1663,Z6110,Z1663,Z1663⟩,⟨(R u49 Z2523 49),(R (R Z6916 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3352,(R Z7667 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z1008,(R (R Z5214 u15 15) u79 79),Z1008,Z1008⟩,⟨Z1956,Z6316,Z1956,Z1956⟩,⟨(R u113 Z2718 113),(R (R Z7062 u16 16) u104 104),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3671,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1076 93),(R (R Z5219 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1968,(R Z6328 u104 104),Z1968,Z1968⟩,⟨Z2731,Z7109,Z2731,Z2731⟩⟩,⟨⟨Z176,Z3877,Z176,Z176⟩,⟨(R u23 Z1172 23),(R Z5404 u84 84),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2206,Z6554,Z2206,Z2206⟩,⟨(R Z2864 u64 64),(R Z7341 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z378 u16 16),Z4574,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1433,Z5852,Z1433,Z1433⟩,⟨(R u45 Z2330 45),(R (R Z6768 u16 16) u89 89),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3093,(R (R Z7460 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4885,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1675 u128 128),(R Z6126 u89 89),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2528 49),(R (R Z6921 u16 16) u89 89),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3375,(R Z7675 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R (R Z5283 u15 15) u79 79),Z1108,Z1108⟩,⟨Z2017,Z6368,Z2017,Z2017⟩,⟨Z2772,(R Z7183 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z231 65),Z4112,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1218,Z5503,Z1218,Z1218⟩,⟨(R u107 Z2236 107),Z6590,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u49 Z2911 49),(R Z7365 u16 16),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4722,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1507 93),(R Z5988 u89 89),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R Z2381 u78 78),Z6796,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7511 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z825 u78 78) u79 79),(R (R Z4936 u15 15) u79 79),(R (R Z825 u78 78) u79 79),(R (R Z825 u78 78) u79 79)⟩,⟨Z1778,Z6176,Z1778,Z1778⟩,⟨(R u49 Z2576 49),(R Z6940 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3454,(R (R Z7781 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1133,(R (R Z5301 u15 15) u79 79),Z1133,Z1133⟩,⟨Z2056,(R (R Z6446 u64 64) u128 128),Z2056,Z2056⟩,⟨(R u23 Z2796 23),(R (R Z7291 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z285,(R (R Z4230 u15 15) u79 79),Z285,Z285⟩,⟨(R (R Z1278 u26 26) u27 27),Z5776,(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u107 Z2269 107),(R Z6661 u104 104),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u90 Z2982 90),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4779 u15 15) u79 79),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1554 93),(R (R Z6028 u64 64) u128 128),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R Z2484 u128 128),(R (R Z6828 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3202,Z7598,Z3202,Z3202⟩⟩,⟨⟨(R Z907 u26 26),Z5020,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1853,(R Z6234 u16 16),Z1853,Z1853⟩,⟨Z2647,(R Z6976 u104 104),Z2647,Z2647⟩,⟨Z3522,(R (R Z7829 u64 64) u128 128),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1154 23),(R Z5376 u84 84),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6490 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2838 u87 87),(R (R Z7321 u16 16) u89 89),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4248 u15 15) u79 79),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u90 Z1359 90),Z5813,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u109 Z2313 109),(R (R Z6708 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3031 107),Z7419,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z593,Z4863,Z593,Z593⟩,⟨(R Z1647 u64 64),(R Z6078 u104 104),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3318,(R (R Z7632 u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨Z997,(R (R (R Z5199 u15 15) u79 79) u84 84),Z997,Z997⟩,⟨(R u45 Z1892 45),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2677 u84 84),Z7018,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3680,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1096,(R (R Z5269 u15 15) u79 79),Z1096,Z1096⟩,⟨Z1986,Z6336,Z1986,Z1986⟩,⟨Z2750,(R Z7139 u104 104),Z2750,Z2750⟩⟩,⟨⟨Z189,Z3881,Z189,Z189⟩,⟨(R u23 Z1204 23),(R Z5410 u84 84),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u43 Z2222 43),Z6562,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2870,(R (R (R Z7347 u16 16) u89 89) u104 104),Z2870,Z2870⟩⟩,⟨⟨Z382,Z4592,Z382,Z382⟩,⟨(R u91 (R u90 Z1443 90) 91),Z5871,(R u91 (R u90 Z1443 90) 91),(R u91 (R u90 Z1443 90) 91)⟩,⟨(R u45 Z2334 45),(R Z6775 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3101 u128 128),(R Z7475 u104 104),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u14 Z679 14),Z4901,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6136,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6925 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3394,(R (R Z7684 u64 64) u128 128),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1112,(R (R Z5288 u15 15) u79 79),Z1112,Z1112⟩,⟨Z2041,Z6392,Z2041,Z2041⟩,⟨Z2776,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4192 u15 15) u79 79) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1241,Z5756,Z1241,Z1241⟩,⟨(R u107 Z2240 107),(R (R Z6600 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2952,(R (R (R Z7369 u16 16) u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨Z459,Z4741,Z459,Z459⟩,⟨(R u93 Z1516 93),Z5996,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6809,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7552 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z829 u78 78),(R Z4949 u84 84),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1782,Z6188,Z1782,Z1782⟩,⟨(R u113 Z2603 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3488,(R (R (R Z7786 u64 64) u104 104) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1138,(R (R Z5305 u15 15) u79 79),Z1138,Z1138⟩,⟨Z2060,Z6454,Z2060,Z2060⟩,⟨(R u23 Z2807 23),(R Z7300 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4235 u15 15) u79 79),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u90 Z1347 90),Z5784,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2273 107),Z6676,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u90 Z2987 90),(R Z7395 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4783 u15 15) u79 79),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1563 90),(R Z6040 u16 16),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u49 Z2491 49),Z6849,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3208 u128 128),Z7603,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z932 u84 84),Z5030,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1863,(R Z6246 u16 16),Z1863,Z1863⟩,⟨Z2651,(R (R Z6981 u64 64) u128 128),Z2651,Z2651⟩,⟨Z3540,(R Z7837 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z149,Z3859,Z149,Z149⟩,⟨(R u23 Z1158 23),(R Z5380 u84 84),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2155,(R Z6514 u89 89),Z2155,Z2155⟩,⟨Z2843,(R (R Z7326 u16 16) u104 104),Z2843,Z2843⟩⟩,⟨⟨Z353,(R (R Z4252 u15 15) u79 79),Z353,Z353⟩,⟨(R u91 Z1395 91),Z5819,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u109 Z2317 109),Z6719,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 (R u91 Z3041 91) 107),Z7429,(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨Z602,Z4868,Z602,Z602⟩,⟨(R (R Z1651 u16 16) u64 64),Z6090,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3325,Z7653,Z3325,Z3325⟩⟩,⟨⟨Z1001,(R (R (R Z5203 u15 15) u79 79) u84 84),Z1001,Z1001⟩,⟨(R u109 Z1930 109),Z6300,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2681,Z7027,Z2681,Z2681⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1100,(R (R Z5273 u15 15) u79 79),Z1100,Z1100⟩,⟨(R Z1990 u104 104),(R (R Z6346 u64 64) u128 128),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2759,(R Z7174 u16 16),Z2759,Z2759⟩⟩,⟨⟨(R Z193 u84 84),Z3885,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u23 Z1209 23),(R Z5415 u84 84),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u107 Z2227 107),Z6574,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2888 u128 128),(R Z7353 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z390,Z4624,Z390,Z390⟩,⟨(R u90 Z1451 90),Z5960,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6780,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3105,(R (R Z7482 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R (R u14 Z694 14) u16 16),(R (R Z4928 u15 15) u79 79),(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,⟨Z1754,Z6154,Z1754,Z1754⟩,⟨(R u113 Z2552 113),(R Z6929 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3418,Z7736,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1116,(R (R Z5292 u15 15) u79 79),Z1116,Z1116⟩,⟨(R Z2047 u104 104),Z6404,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2781,Z7234,Z2781,Z2781⟩⟩,⟨⟨(R u14 Z258 14),(R (R Z4216 u15 15) u79 79),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R (R Z1248 u84 84) u87 87),Z5763,(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨(R u43 Z2244 43),(R Z6630 u104 104),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2968 u26 26),(R Z7379 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z483 u26 26),Z4748,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u14 Z1535 14),Z6010,(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨Z2435,Z6814,Z2435,Z2435⟩,⟨(R Z3179 u64 64),Z7571,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4963,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1819 107),Z6206,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2613 113),Z6964,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3495,Z7791,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3827,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1143,(R (R Z5309 u15 15) u79 79),Z1143,Z1143⟩,⟨Z2064,Z6466,Z2064,Z2064⟩,⟨Z2819,(R Z7305 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4239 u15 15) u79 79),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u90 Z1351 90),Z5791,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2277 107),(R (R Z6688 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2991 90),(R Z7405 u104 104),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z4792 u84 84),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u93 Z1602 93),Z6052,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2499 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3234 u64 64),(R (R Z7617 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z5044,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1883,(R Z6260 u16 16),Z1883,Z1883⟩,⟨Z2659,Z7002,Z2659,Z2659⟩,⟨Z3553,Z7843,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z161,Z3863,Z161,Z161⟩,⟨(R u23 Z1162 23),(R Z5387 u84 84),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2178,(R (R (R Z6530 u64 64) u89 89) u128 128),Z2178,Z2178⟩,⟨Z2850,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z359,Z4340,Z359,Z359⟩,⟨(R u91 (R Z1408 u89 89) 91),Z5834,(R u91 (R Z1408 u89 89) 91),(R u91 (R Z1408 u89 89) 91)⟩,⟨(R u109 Z2322 109),(R (R Z6730 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3052,Z7444,Z3052,Z3052⟩⟩,⟨⟨Z612,Z4874,Z612,Z612⟩,⟨Z1657,(R (R Z6100 u64 64) u128 128),Z1657,Z1657⟩,⟨(R u113 Z2519 113),Z6905,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3337,Z7657,Z3337,Z3337⟩⟩,⟨⟨Z1005,(R (R (R Z5207 u15 15) u79 79) u84 84),Z1005,Z1005⟩,⟨Z1949,Z6310,Z1949,Z1949⟩,⟨(R u113 Z2712 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1104,(R (R Z5279 u15 15) u79 79),Z1104,Z1104⟩,⟨Z1994,(R Z6358 u89 89),Z1994,Z1994⟩,⟨Z2764,(R Z7178 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z221 65),Z4020,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1213,Z5494,Z1213,Z1213⟩,⟨(R u107 Z2232 107),Z6582,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z2892 u104 104) u128 128),(R Z7360 u16 16),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R Z401 u104 104),Z4676,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u93 Z1494 93),Z5972,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2358 109),Z6788,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 Z3119 45),Z7502,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z821,(R (R Z4932 u15 15) u79 79),Z821,Z821⟩,⟨Z1770,(R (R Z6166 u64 64) u128 128),Z1770,Z1770⟩,⟨(R u113 Z2556 113),Z6934,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3437,(R (R Z7765 u64 64) u128 128),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1126,(R (R Z5297 u15 15) u79 79),Z1126,Z1126⟩,⟨Z2052,Z6424,Z2052,Z2052⟩,⟨Z2785,(R (R Z7277 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4224 u15 15) u79 79),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R (R Z1252 u84 84) u87 87),Z5770,(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨(R u43 Z2248 43),Z6646,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2972 u26 26),(R (R Z7386 u16 16) u104 104),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4769 u15 15) u79 79),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u93 Z1547 93),Z6018,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6822,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3183,Z7576,Z3183,Z3183⟩⟩,⟨⟨Z883,Z5014,Z883,Z883⟩,⟨Z1833,Z6222,Z1833,Z1833⟩,⟨Z2626,Z6969,Z2626,Z2626⟩,⟨Z3501,(R (R Z7796 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3831,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1149 23),(R Z5324 u84 84),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2068,Z6478,Z2068,Z2068⟩,⟨Z2834,(R (R Z7314 u16 16) u104 104),Z2834,Z2834⟩⟩,⟨⟨Z330,(R (R Z4244 u15 15) u79 79),Z330,Z330⟩,⟨(R u90 (R Z1355 u89 89) 90),Z5798,(R u90 (R Z1355 u89 89) 90),(R u90 (R Z1355 u89 89) 90)⟩,⟨(R u45 Z2309 45),Z6696,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3005 43),Z7413,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4797 u84 84),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1626,Z6064,Z1626,Z1626⟩,⟨(R u113 Z2507 113),(R Z6869 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3260 u128 128),Z7623,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z993,Z5054,Z993,Z993⟩,⟨Z1887,(R Z6276 u16 16),Z1887,Z1887⟩,⟨Z2666,Z7006,Z2666,Z2666⟩,⟨Z3561,(R (R Z7851 u64 64) u128 128),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z166,Z3873,Z166,Z166⟩,⟨(R u23 Z1166 23),(R Z5395 u84 84),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2202,Z6542,Z2202,Z2202⟩,⟨Z2859,(R (R Z7337 u16 16) u104 104),Z2859,Z2859⟩⟩,⟨⟨Z366,Z4558,Z366,Z366⟩,⟨Z1413,Z5843,Z1413,Z1413⟩,⟨(R u109 Z2326 109),Z6761,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3076,Z7456,Z3076,Z3076⟩⟩,⟨⟨Z617,Z4880,Z617,Z617⟩,⟨Z1665,Z6112,Z1665,Z1665⟩,⟨(R u49 Z2524 49),(R Z6917 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,Z7668,Z3353,Z3353⟩⟩,⟨⟨Z1009,(R (R Z5215 u15 15) u79 79),Z1009,Z1009⟩,⟨Z1959,Z6318,Z1959,Z1959⟩,⟨(R u113 Z2719 113),(R Z7066 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3672,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1077 93),(R (R Z5220 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1975,Z6330,Z1975,Z1975⟩,⟨Z2734,(R Z7112 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z178,Z3878,Z178,Z178⟩,⟨(R u23 Z1173 23),(R Z5405 u84 84),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u43 Z2212 43),Z6556,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2865 u64 64),(R (R (R Z7342 u16 16) u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z379 u16 16),Z4576,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1435 u26 26) u27 27),Z5858,(R (R Z1435 u26 26) u27 27),(R (R Z1435 u26 26) u27 27)⟩,⟨(R u45 Z2331 45),(R Z6769 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3098,Z7469,Z3098,Z3098⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4892,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1677 u128 128),(R Z6128 u89 89),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u49 Z2529 49),(R Z6922 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3378,(R (R (R Z7677 u64 64) u104 104) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1109,(R (R Z5284 u15 15) u79 79),Z1109,Z1109⟩,⟨Z2020,Z6384,Z2020,Z2020⟩,⟨Z2773,(R Z7184 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z232 65),Z4120,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1219,Z5504,Z1219,Z1219⟩,⟨(R u107 Z2237 107),Z6592,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2942 u89 89),(R Z7366 u16 16),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R u1 Z423 1),Z4724,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u93 (R Z1513 u89 89) 93),Z5990,(R u93 (R Z1513 u89 89) 93),(R u93 (R Z1513 u89 89) 93)⟩,⟨Z2382,Z6801,Z2382,Z2382⟩,⟨(R u109 Z3143 109),Z7526,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z826 u78 78) u79 79),(R Z4942 u84 84),(R (R Z826 u78 78) u79 79),(R (R Z826 u78 78) u79 79)⟩,⟨Z1779,Z6178,Z1779,Z1779⟩,⟨(R u49 Z2579 49),Z6941,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3455,(R Z7782 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1134,(R (R Z5302 u15 15) u79 79),Z1134,Z1134⟩,⟨Z2057,(R (R Z6448 u64 64) u128 128),Z2057,Z2057⟩,⟨(R u23 Z2797 23),(R Z7294 u16 16),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z286,(R (R Z4231 u15 15) u79 79),Z286,Z286⟩,⟨(R (R Z1279 u26 26) u29 29),Z5777,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2270 107),(R Z6664 u104 104),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2983,(R Z7392 u16 16),Z2983,Z2983⟩⟩,⟨⟨Z512,(R (R Z4780 u15 15) u79 79),Z512,Z512⟩,⟨(R u90 Z1556 90),Z6032,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R (R Z2485 u104 104) u128 128),Z6839,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨(R Z3205 u128 128),(R Z7599 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z908 u26 26),Z5021,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1856,(R Z6236 u16 16),Z1856,Z1856⟩,⟨Z2648,Z6977,Z2648,Z2648⟩,⟨Z3524,(R (R Z7832 u64 64) u128 128),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3849,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1155 23),(R Z5377 u84 84),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6492 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2839 u87 87),(R Z7322 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R (R Z4249 u15 15) u79 79),(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,⟨(R u91 Z1391 91),Z5814,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u109 Z2314 109),(R (R Z6712 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3033 107),(R (R Z7422 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z596,Z4865,Z596,Z596⟩,⟨(R (R Z1648 u16 16) u64 64),Z6084,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),(R Z6885 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3321,Z7647,Z3321,Z3321⟩⟩,⟨⟨Z998,(R (R (R Z5200 u15 15) u79 79) u84 84),Z998,Z998⟩,⟨(R u109 Z1918 109),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2678 u84 84),(R (R Z7021 u64 64) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3682,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1097,(R (R Z5270 u15 15) u79 79),Z1097,Z1097⟩,⟨Z1987,Z6338,Z1987,Z1987⟩,⟨Z2754,(R (R Z7144 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R Z190 u84 84),Z3882,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u23 Z1205 23),(R Z5412 u84 84),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u43 Z2223 43),(R (R Z6566 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2873,(R (R Z7348 u16 16) u89 89),Z2873,Z2873⟩⟩,⟨⟨Z384,Z4596,Z384,Z384⟩,⟨(R u91 Z1445 91),Z5918,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u45 Z2335 45),(R Z6777 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3102,(R (R (R Z7478 u64 64) u104 104) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u14 Z688 14),(R (R (R Z4921 u15 15) u79 79) u84 84),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6140,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z6926 u16 16) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3397,(R (R Z7686 u64 64) u128 128),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1113,(R (R Z5289 u15 15) u79 79),Z1113,Z1113⟩,⟨(R Z2043 u104 104),Z6394,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2777,Z7215,Z2777,Z2777⟩⟩,⟨⟨Z244,(R (R Z4194 u15 15) u79 79),Z244,Z244⟩,⟨Z1242,Z5757,Z1242,Z1242⟩,⟨(R u107 Z2241 107),Z6618,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2958,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u14 Z466 14),Z4742,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 (R Z1517 u89 89) 93),Z5998,(R u93 (R Z1517 u89 89) 93),(R u93 (R Z1517 u89 89) 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6811,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7556 u64 64) u104 104) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4960,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1789 43),(R Z6190 u89 89),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2604 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3489,Z7787,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3817,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1139,(R (R Z5306 u15 15) u79 79),Z1139,Z1139⟩,⟨Z2061,Z6456,Z2061,Z2061⟩,⟨Z2815,(R (R Z7301 u16 16) u104 104),Z2815,Z2815⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4236 u15 15) u79 79),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u90 Z1348 90),Z5786,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2274 107),Z6678,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u90 Z2988 90),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4789 u84 84),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1572,Z6042,Z1572,Z1572⟩,⟨(R u49 Z2492 49),Z6851,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3209,(R (R Z7604 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z936,Z5031,Z936,Z936⟩,⟨Z1866,(R Z6248 u16 16),Z1866,Z1866⟩,⟨Z2652,Z6992,Z2652,Z2652⟩,⟨Z3546,(R (R (R Z7839 u64 64) u104 104) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z158,Z3860,Z158,Z158⟩,⟨(R u23 Z1159 23),(R Z5381 u84 84),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2175,(R Z6516 u89 89),Z2175,Z2175⟩,⟨Z2844,(R Z7327 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z354,(R Z4274 u84 84),Z354,Z354⟩,⟨(R u91 Z1403 91),Z5821,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u109 Z2319 109),Z6722,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3042 107),Z7430,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z603,Z4870,Z603,Z603⟩,⟨Z1653,Z6092,Z1653,Z1653⟩,⟨(R u113 Z2516 113),(R Z6901 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3326,(R Z7654 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z1002,(R (R (R Z5204 u15 15) u79 79) u84 84),Z1002,Z1002⟩,⟨(R u109 Z1931 109),Z6302,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),(R (R Z7030 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3694,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1101,(R (R Z5274 u15 15) u79 79),Z1101,Z1101⟩,⟨(R Z1991 u104 104),(R (R Z6348 u64 64) u128 128),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2760,(R Z7175 u16 16),Z2760,Z2760⟩⟩,⟨⟨(R u1 Z195 1),Z3886,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1210 23),Z5477,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u107 Z2228 107),Z6576,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2889 u104 104),(R Z7355 u16 16),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z391,Z4632,Z391,Z391⟩,⟨(R u90 Z1452 90),Z5962,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6781,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u45 Z3108 45),(R (R Z7485 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R u14 Z695 14) u16 16),(R (R Z4929 u15 15) u79 79),(R (R u14 Z695 14) u16 16),(R (R u14 Z695 14) u16 16)⟩,⟨Z1755,Z6158,Z1755,Z1755⟩,⟨(R u113 Z2553 113),(R Z6930 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3433,Z7737,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1122,(R (R Z5294 u15 15) u79 79),Z1122,Z1122⟩,⟨Z2048,Z6412,Z2048,Z2048⟩,⟨Z2782,(R (R Z7237 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4218 u15 15) u79 79),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R (R Z1249 u84 84) u87 87),Z5764,(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨(R u43 Z2245 43),Z6638,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2969 u26 26),(R Z7381 u16 16),(R Z2969 u26 26),(R Z2969 u26 26)⟩⟩,⟨⟨(R u90 Z488 90),Z4749,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u14 Z1539 14),Z6012,(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R Z2457 u16 16),(R (R Z6817 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3180 u64 64),(R Z7572 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4965,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1827 107),Z6214,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2614 113),(R Z6965 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3496,Z7792,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3828,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1145,(R (R Z5310 u15 15) u79 79),Z1145,Z1145⟩,⟨Z2065,Z6468,Z2065,Z2065⟩,⟨Z2821,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4240 u15 15) u79 79),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u90 Z1352 90),Z5792,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u107 Z2278 107),Z6690,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u90 Z2992 90),Z7406,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z565,(R Z4793 u84 84),Z565,Z565⟩,⟨(R u91 Z1605 91),Z6054,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u49 Z2500 49),(R Z6863 u104 104),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3235 u64 64),(R Z7618 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z990,Z5051,Z990,Z990⟩,⟨(R Z1884 u104 104),(R Z6264 u16 16),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2660,(R Z7003 u104 104),Z2660,Z2660⟩,⟨Z3557,(R (R Z7845 u64 64) u128 128),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z162,Z3864,Z162,Z162⟩,⟨(R u23 Z1163 23),(R Z5388 u84 84),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2195,(R (R (R Z6532 u64 64) u89 89) u128 128),Z2195,Z2195⟩,⟨Z2852,(R (R Z7332 u16 16) u89 89),Z2852,Z2852⟩⟩,⟨⟨Z360,Z4356,Z360,Z360⟩,⟨(R u91 (R Z1409 u89 89) 91),Z5835,(R u91 (R Z1409 u89 89) 91),(R u91 (R Z1409 u89 89) 91)⟩,⟨(R u109 Z2323 109),Z6739,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3067,Z7449,Z3067,Z3067⟩⟩,⟨⟨Z614,Z4876,Z614,Z614⟩,⟨Z1659,Z6102,Z1659,Z1659⟩,⟨(R u113 Z2521 113),Z6908,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3339,Z7658,Z3339,Z3339⟩⟩,⟨⟨Z1006,(R (R Z5212 u15 15) u79 79),Z1006,Z1006⟩,⟨Z1950,Z6312,Z1950,Z1950⟩,⟨(R u113 Z2713 113),(R Z7037 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3712,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,(R (R Z5280 u15 15) u79 79),Z1105,Z1105⟩,⟨(R Z1995 u104 104),Z6362,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2768,(R Z7179 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4056 u15 15) u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1214,Z5495,Z1214,Z1214⟩,⟨(R u107 Z2233 107),Z6584,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2893,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R Z402 u104 104),Z4700,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u93 Z1500 93),Z5976,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2360 109),Z6789,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3134 109),Z7503,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z822,(R (R Z4933 u15 15) u79 79),Z822,Z822⟩,⟨Z1772,(R (R Z6168 u64 64) u128 128),Z1772,Z1772⟩,⟨(R u113 Z2557 113),Z6936,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3439,(R (R Z7775 u64 64) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1127,(R (R Z5298 u15 15) u79 79),Z1127,Z1127⟩,⟨Z2053,Z6432,Z2053,Z2053⟩,⟨Z2786,(R (R (R Z7282 u64 64) u104 104) u128 128),Z2786,Z2786⟩⟩,⟨⟨Z270,(R (R Z4226 u15 15) u79 79),Z270,Z270⟩,⟨(R Z1253 u84 84),Z5772,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u43 Z2249 43),(R (R Z6650 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2973,(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z500,(R (R Z4774 u15 15) u79 79),Z500,Z500⟩,⟨(R u93 Z1549 93),Z6020,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨Z2474,(R Z6823 u104 104),Z2474,Z2474⟩,⟨(R Z3184 u64 64),(R (R Z7577 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R Z904 u26 26),Z5015,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1837,Z6226,Z1837,Z1837⟩,⟨Z2628,(R (R Z6970 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3506,(R (R (R Z7822 u64 64) u104 104) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3842,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1150 23),(R Z5373 u84 84),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2069,Z6480,Z2069,Z2069⟩,⟨(R Z2835 u87 87),(R Z7318 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z333,(R (R Z4245 u15 15) u79 79),Z333,Z333⟩,⟨(R u90 (R Z1356 u89 89) 90),Z5805,(R u90 (R Z1356 u89 89) 90),(R u90 (R Z1356 u89 89) 90)⟩,⟨(R u45 Z2310 45),(R (R Z6698 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3011 43),Z7414,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z588 u16 16),Z4810,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1630,Z6066,Z1630,Z1630⟩,⟨(R u113 Z2508 113),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3261 u128 128),Z7624,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z994,Z5055,Z994,Z994⟩,⟨(R Z1888 u104 104),(R Z6278 u16 16),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2671,Z7007,Z2671,Z2671⟩,Z3585⟩⟩,⟨⟨⟨Z167,Z3874,Z167,Z167⟩,⟨(R u23 Z1167 23),(R Z5399 u84 84),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2203,(R Z6548 u104 104),Z2203,Z2203⟩,⟨(R Z2861 u64 64),(R Z7338 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z369,Z4560,Z369,Z369⟩,⟨Z1430,Z5847,Z1430,Z1430⟩,⟨(R u109 Z2327 109),(R (R Z6763 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3077 u64 64),Z7457,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z618,Z4881,Z618,Z618⟩,⟨Z1668,Z6116,Z1668,Z1668⟩,⟨(R u49 Z2525 49),(R Z6918 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3357,Z7669,Z3357,Z3357⟩⟩,⟨⟨Z1042,(R (R Z5216 u15 15) u79 79),Z1042,Z1042⟩,⟨Z1962,Z6322,Z1962,Z1962⟩,⟨(R u113 Z2720 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3653⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28869 ok28869)
