import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s43901 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 57349) (lf 57349)) (node (lf 99517413531813) (lf 1008885487810871312) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893197963) (lf 9371873829932193398836) (lf 13893197963) (lf 13893197963)) (node (lf 15906726061) (lf 107761669537806) (lf 15906726061) (lf 15906726061))) (node (node (lf 4899282953) (lf 3506559) (lf 4899282953) (lf 4899282953)) (node (lf 59926403964941) (lf 1144001175226662940) (lf 59926403964941) (lf 59926403964941)) (node (lf 12544200348022960848916) (lf 1004384090159480844) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 134706483601589) (lf 16375873652) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 9961593097067841052682) (lf 878296495940796446) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1098977826827436180) (lf 9371702681051725103134) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8389402717) (lf 127558315606120) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099197104318) (lf 130853293113386) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 86871553228934) (lf 1144013269854871604) (lf 86871553228934) (lf 86871553228934)) (node (lf 46734412161093) (lf 8265042157312772997160) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 17180983304) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 17181802604) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 127004935774343) (lf 8264898028930557345808) (lf 127004935774343) (lf 127004935774343)) (node (lf 121509793800333) (lf 9298077853035035983936) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438291535) (lf 93468420816916) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1006739467) (lf 864770297789153296) (lf 1006739467) (lf 1006739467)) (node (lf 12819193999) (lf 954857684640038940) (lf 12819193999) (lf 12819193999)) (node (lf 1827033) (lf 10738098224) (lf 1827033) (lf 1827033)) (node (lf 3080308) (lf 8560036937906308562980) (lf 3080308) (lf 3080308))) (node (node (lf 7600770206283894702214) (lf 878296496611885096) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819194011) (lf 9371756724247253647390) (lf 12819194011) (lf 12819194011)) (node (lf 778319) (lf 2097247) (lf 778319) (lf 778319)) (node (lf 3195139) (lf 2097200) (lf 3195139) (lf 3195139))) (node (node (lf 1269899) (lf 1008913531800387648) (lf 1269899) (lf 1269899)) (node (lf 8412634141899923931268) (lf 9297969755648862617644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 765699906978791436) (lf 7047274567) (lf 7047274567)) (lf 3326251))) (node (node (node (lf 13221568645) (lf 3178861) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402149) (lf 9297969740255699828752) (lf 128104447402149) (lf 128104447402149)) (node (lf 100949364644900102929465358) (lf 9371900862525073948744) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248936173) (lf 882795697656070180) (lf 17248936173) (lf 17248936173))) (node (node (lf 42333143932939) (lf 107212987154460) (lf 42333143932939) (lf 42333143932939)) (node (lf 11215908654132547092496) (lf 1008911876090232860) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15101272265) (lf 1004393987374891044) (lf 15101272265) (lf 15101272265)) (node (lf 2056435) (lf 127554355527716) (lf 2056435) (lf 2056435))) (node (node (lf 88520417976457) (lf 864785690951942188) (lf 88520417976457) (lf 88520417976457)) (node (lf 1581247) (lf 8265069173412979130398) (lf 1581247) (lf 1581247)) (node (lf 9445746397716005191840) (lf 738678308946083848) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195149) (lf 1507408) (lf 3195149) (lf 3195149))) (node (node (lf 105014166282391) (lf 1008918479804039244) (lf 105014166282391) (lf 105014166282391)) (node (lf 44535120453701) (lf 9298077842039919706156) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274569) (lf 107761535320076) (lf 7047274569) (lf 7047274569)) (lf 3350935))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (node (lf 10994736873683535806474) (lf 8265096187314162008080) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53331750395921) (lf 9372081009808703979598) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846315699) (lf 129753110380592) (lf 16846315699) (lf 16846315699))) (node (node (lf 112709673787525) (lf 112161125400604) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987412501) (lf 1135020364117164060) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810635) (lf 12348710960) (lf 1810635) (lf 1810635)) (node (lf 139104664527069) (lf 107763280150566) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1946329093) (lf 900818886352986164) (lf 1946329093) (lf 1946329093)) (node (lf 106115691389089) (lf 9371720700947792756776) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892547) (lf 1153012773199069192) (lf 1892547) (lf 1892547)) (node (lf 3408153) (lf 134153170223166) (lf 3408153) (lf 3408153))) (node (node (lf 123158188531856) (lf 1144030866671910996) (lf 123158188531856) (lf 123158188531856)) (node (lf 128106595131529) (lf 9298023803242437673012) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 882793497424855054) (lf 16040960235) (lf 16040960235)) (lf 3375433)))) (node (node (node (node (lf 1106053) (lf 3490133) (lf 1106053) (lf 1106053)) (node (lf 125906229469349) (lf 6641539514444890226704) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535388872717) (lf 9298167918430513791028) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 17181032462) (lf 15906676941) (lf 15906676941))) (node (node (lf 110512261111943) (lf 139651063988259) (lf 110512261111943) (lf 110512261111943)) (node (lf 59926403915789) (lf 900812289282998300) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311307415701) (lf 1004410478438940684) (lf 119311307415701) (lf 119311307415701)) (node (lf 134705544077493) (lf 1098986071956291652) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 113809185431691) (lf 900827138461597726) (lf 113809185431691) (lf 113809185431691)) (node (lf 20804157478) (lf 7527046288075924013086) (lf 20804157478) (lf 20804157478)) (node (lf 6241820701) (lf 14161576004) (lf 6241820701) (lf 6241820701)) (node (lf 141304359002337) (lf 1507376) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 2293768) (lf 900827140743299136) (lf 2293768) (lf 2293768)) (node (lf 97926681115943859833552900) (lf 8265060171711282511912) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 140746615816200) (lf 15906709733) (lf 15906709733)) (node (lf 3309861) (lf 140750239694910) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 7084324422609508073488) (lf 26940786663461) (lf 26940786663461)) (node (lf 990904631520952460) (lf 9298086860234290741312) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943823) (lf 12349243412) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403029131) (lf 918841536031588368) (lf 10403029131) (lf 10403029131)) (node (lf 16040583335) (lf 864790088797028380) (lf 16040583335) (lf 16040583335)) (node (lf 1728711) (lf 12349341791) (lf 1728711) (lf 1728711)) (node (lf 8523849851) (lf 11006246948) (lf 8523849851) (lf 8523849851))) (node (node (lf 44531361898509) (lf 927848736896958504) (lf 44531361898509) (lf 44531361898509)) (node (lf 104465551409306) (lf 7822284265248361283614) (lf 104465551409306) (lf 104465551409306)) (node (lf 1827023) (lf 720652915320127496) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 17180524592) (lf 3285391) (lf 3285391))) (node (node (lf 1279072873654468628) (lf 1135014321366990912) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 5302198343) (lf 7600923344060025405484) (lf 5302198343) (lf 5302198343)) (node (lf 6912794663) (lf 87970326118412) (lf 6912794663) (lf 6912794663)) (lf 3309873))) (node (node (node (lf 11074183301) (lf 3342701) (lf 11074183301) (lf 11074183301)) (node (lf 101716168319113) (lf 7600923328666862616592) (lf 101716168319113) (lf 101716168319113)) (node (lf 999912930287337614) (lf 7822347340931912024140) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753462198504) (lf 140748495519780) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 42334217707533) (lf 94568939094044) (lf 42334217707533) (lf 42334217707533)) (node (lf 1369129474381381648) (lf 927851479636181020) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1007709) (lf 14966620196) (lf 1007709) (lf 1007709)) (node (lf 14020088513050675347548) (lf 1153025969217847332) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 87970662170764) (lf 918841537910636588) (lf 87970662170764) (lf 87970662170764)) (node (lf 17114341567) (lf 9371900839435329765406) (lf 17114341567) (lf 17114341567)) (node (lf 876645) (lf 1044923083607834632) (lf 876645) (lf 876645)) (node (lf 3162383) (lf 16376070260) (lf 3162383) (lf 3162383))) (node (node (lf 8191210140627843104918) (lf 1144026463994478659) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259986953) (lf 9371873825534146887724) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047028777) (lf 130851279847436) (lf 7047028777) (lf 7047028777)) (lf 3506497))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 15772000427) (lf 9371954874934276915216) (lf 15772000427) (lf 15772000427)) (node (lf 12396644407632368042000) (lf 9372081019704308629600) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7852679253) (lf 104465953980478) (lf 7852679253) (lf 7852679253))) (node (node (lf 918813498284261508) (lf 116553869975580) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973740181) (lf 1144030862041055260) (lf 101716973740181) (lf 101716973740181)) (node (lf 2056415) (lf 1728560) (lf 2056415) (lf 2056415)) (node (lf 1153060609606910172) (lf 130853024677926) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 5704687637) (lf 954862082686615587) (lf 5704687637) (lf 5704687637)) (node (lf 106115624272032) (lf 9297969753449839362088) (lf 106115624272032) (lf 106115624272032)) (node (lf 1925283) (lf 1044909887320358920) (lf 1925283) (lf 1925283)) (node (lf 3522841) (lf 129755526299716) (lf 3522841) (lf 3522841))) (node (node (lf 417827) (lf 1144037463741677664) (lf 417827) (lf 417827)) (node (lf 1044945627757707400) (lf 7822320306140008218676) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16846282987) (lf 140748226936846) (lf 16846282987) (lf 16846282987)) (lf 3391821)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855906) (lf 9297870661063897497616) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 100344237589254090412032012) (lf 7600959383852160712768) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906480301) (lf 101165808386068) (lf 15906480301) (lf 15906480301))) (node (node (lf 110512261177481) (lf 711647910458277904) (lf 110512261177481) (lf 110512261177481)) (node (lf 130303739076749) (lf 1008898681950502940) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704470204565) (lf 116010825924622) (lf 134704470204565) (lf 134704470204565)) (node (lf 1103514964915290292) (lf 134151156957264) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10671497359) (lf 954870333990141982) (lf 10671497359) (lf 10671497359)) (node (lf 105565532881064) (lf 9297933719155262193694) (lf 105565532881064) (lf 105565532881064)) (node (lf 15101305045) (lf 15570985064) (lf 15101305045) (lf 15101305045)) (node (lf 141304358772929) (lf 17181376560) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1946378259) (lf 927848738507571264) (lf 1946378259) (lf 1946378259)) (node (lf 125908377215173) (lf 9371900844932887904296) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 828740406157099020) (lf 16443613413) (lf 16443613413)) (node (lf 3227943) (lf 140750642348100) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3260771) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128487) (lf 8264916043329066860560) (lf 57727649128487) (lf 57727649128487)) (node (lf 1062970472097415308) (lf 9371900858127027437632) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1958119) (lf 134150351650836) (lf 1958119) (lf 1958119))) (node (node (lf 11476787339) (lf 1008913528579162128) (lf 11476787339) (lf 11476787339)) (node (lf 130854635782310) (lf 954862082686615580) (lf 130854635782310) (lf 130854635782310)) (node (lf 2023647) (lf 116011631378500) (lf 2023647) (lf 2023647)) (node (lf 8523833451) (lf 12349374500) (lf 8523833451) (lf 8523833451))) (node (node (lf 26939175837705) (lf 1008898686447255592) (lf 26939175837705) (lf 26939175837705)) (node (lf 137450900242586) (lf 7822320294045380313118) (lf 137450900242586) (lf 137450900242586)) (node (lf 1585320401457348688) (lf 630578719991365640) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3350935) (lf 12349489202) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 927851487487967304) (lf 1302559) (lf 1302559)) (node (lf 13893181639) (lf 9371810775139363586092) (lf 13893181639) (lf 13893181639)) (node (lf 15638257831) (lf 91268860657676) (lf 15638257831) (lf 15638257831)) (lf 3227955))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 828755251310133384) (lf 9371810759746200797200) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535523156041) (lf 9371900864724097204300) (lf 44535523156041) (lf 44535523156041)) (node (lf 17181802728) (lf 140748629737510) (lf 17181802728) (lf 17181802728))) (node (node (lf 81000833945388945089052676) (lf 98966985670684) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148170899) (lf 1144024264971190300) (lf 12148170899) (lf 12148170899)) (node (lf 1007699) (lf 140752454975524) (lf 1007699) (lf 1007699)) (node (lf 14020088513050675347548) (lf 101166210220070) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10134659219) (lf 1008900885470511148) (lf 10134659219) (lf 10134659219)) (node (lf 17114325151) (lf 6641602578033813061672) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 828752500516749320) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326223) (lf 140750643200068) (lf 3326223) (lf 3326223))) (node (node (lf 106113677910161) (lf 1135020368882270286) (lf 106113677910161) (lf 106113677910161)) (node (lf 57729796874249) (lf 9298167914032467279916) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608430249) (lf 1153029266142167052) (lf 128108608430249) (lf 128108608430249)) (lf 3195205))) (node (node (node (lf 7305658333200028598407) (lf 3473789) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1925291) (lf 810734797835190300) (lf 1925291) (lf 1925291)) (node (lf 679955) (lf 1004392885984198664) (lf 679955) (lf 679955)) (node (lf 8389566517) (lf 134152767930484) (lf 8389566517) (lf 8389566517))) (node (node (lf 918828891648401540) (lf 123156241842204) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702322573461) (lf 6346436652957855711262) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728667) (lf 17181696048) (lf 1728667) (lf 1728667)) (node (lf 1720444884832075870) (lf 1153052357631524902) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 117110136283269) (lf 1008905279020367907) (lf 117110136283269) (lf 117110136283269)) (node (lf 140750441873568) (lf 7600923341861002149928) (lf 140750441873568) (lf 140750441873568)) (node (lf 8929278100447367282850) (lf 1098979473275912200) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473693) (lf 15838576720) (lf 3473693) (lf 3473693))) (node (node (lf 1466531) (lf 756683904920027152) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 7600977391653600460852) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 101164599607310) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539277)))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 7379454313390888255504) (lf 1368103) (lf 1368103)) (node (lf 130305886871749) (lf 9371846814931498893376) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127393965) (lf 1098966279941685268) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 900812293645844612) (lf 810727101253836816) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 129753983254668) (lf 864785690750451740) (lf 129753983254668) (lf 129753983254668)) (node (lf 9002984002601856041108) (lf 950349691261059092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783975) (lf 140753864228980) (lf 17114783975) (lf 17114783975))) (node (node (lf 13892706443) (lf 1135014319085289502) (lf 13892706443) (lf 13892706443)) (node (lf 105565532881064) (lf 7527082316872943042590) (lf 105565532881064) (lf 105565532881064)) (node (lf 16980353237) (lf 15973638254) (lf 16980353237) (lf 16980353237)) (node (lf 17248821441) (lf 15570108464) (lf 17248821441) (lf 17248821441))) (node (node (lf 10671579283) (lf 954870336271843392) (lf 10671579283) (lf 10671579283)) (node (lf 125907840311429) (lf 7084360466799689891884) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443547813) (lf 81373255860236) (lf 16443547813) (lf 16443547813)) (lf 3195179))) (node (node (node (lf 4630814725) (lf 3211625) (lf 4630814725) (lf 4630814725)) (node (lf 57727112224777) (lf 7379508356586416799760) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028331806735) (lf 7822338331533634011208) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114718443) (lf 765702107344224292) (lf 17114718443) (lf 17114718443))) (node (node (lf 7453250302387237781643) (lf 1135014318145765392) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737416605737) (lf 900825483422728220) (lf 35737416605737) (lf 35737416605737)) (node (lf 2023575) (lf 129756533358700) (lf 2023575) (lf 2023575)) (node (lf 2072827) (lf 140749837729828) (lf 2072827) (lf 2072827))) (node (node (lf 10035389073414974177288) (lf 810742501865848876) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8523358271) (lf 7822338308443889827870) (lf 8523358271) (lf 8523358271)) (node (lf 141302345474209) (lf 6051198663690790535176) (lf 141302345474209) (lf 141302345474209)) (node (lf 3227913) (lf 134152364916786) (lf 3227913) (lf 3227913))) (node (node (lf 88521357615255) (lf 1144024269602144328) (lf 88521357615255) (lf 88521357615255)) (node (lf 13893165191) (lf 9298059827641410191404) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 140746883989516) (lf 16577781927) (lf 16577781927)) (lf 3424567))) (node (node (node (lf 2617368583) (lf 3252619) (lf 2617368583) (lf 2617368583)) (node (lf 1044936279962452104) (lf 9298059812248247402512) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535523123217) (lf 8265096221399022469198) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846332147) (lf 1310768) (lf 16846332147) (lf 16846332147))) (node (node (lf 95117487743115) (lf 105564055535644) (lf 95117487743115) (lf 95117487743115)) (node (lf 1089970077883973778) (lf 1135019264605519900) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1007643) (lf 14161330214) (lf 1007643) (lf 1007643)) (node (lf 139105067245805) (lf 12349390886) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12013756563) (lf 1144021519279570988) (lf 12013756563) (lf 12013756563)) (node (lf 21475369022) (lf 7600833269868454576168) (lf 21475369022) (lf 21475369022)) (node (lf 1876163) (lf 747672308155727880) (lf 1876163) (lf 1876163)) (node (lf 3227925) (lf 140753059119208) (lf 3227925) (lf 3227925))) (node (node (lf 105563922088080) (lf 1135023667417153620) (lf 105563922088080) (lf 105563922088080)) (node (lf 110514274869385) (lf 7527136372163099492404) (lf 110514274869385) (lf 110514274869385)) (node (lf 1049465172316979368) (lf 1153055654421626892) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3342661))) (node (node (node (lf 1140924421) (lf 3383707) (lf 1140924421) (lf 1140924421)) (node (lf 26941055131661) (lf 927828389891653660) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728659) (lf 14161084424) (lf 1728659) (lf 1728659)) (node (lf 68727329169461) (lf 1310800) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 43432789811215) (lf 139648916504604) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702322458773) (lf 7527028273677414498334) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224371956932425629850) (lf 107764488233028) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204578824383) (lf 107763548586026) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 954862087049461892) (lf 1135006073083625524) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1614019) (lf 9371810772940340330536) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 9127460872) (lf 7047258181) (lf 7047258181)) (node (lf 3408159) (lf 129757942218856) (lf 3408159) (lf 3408159))) (node (node (lf 88255274414894044227608610) (lf 900799095143366672) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13893214411) (lf 9371864822732938641460) (lf 13893214411) (lf 13893214411)) (node (lf 68726792233005) (lf 97866064740366) (lf 68726792233005) (lf 68726792233005)) (lf 3211601))))) (node (node (node (node (node (lf 90117) (lf 3391829) (lf 90117) (lf 90117)) (node (lf 95119098552453) (lf 1134986279256293392) (lf 95119098552453) (lf 95119098552453)) (node (lf 8634004080183119200394) (lf 8265096207105371308084) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127639757) (lf 9530114062) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 79791760605864921497911300) (lf 3539327) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 774711497837576220) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308438262509879316) (lf 14161117196) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104664461525) (lf 2097312) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9961593097067841052678) (lf 878300893987373086) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1098979476296204436) (lf 6641602572536254922782) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510321693) (lf 130856045183086) (lf 6510321693) (lf 6510321693)) (node (lf 9445881518900173848766) (lf 134151828045866) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 18790645768) (lf 1144021519816441908) (lf 18790645768) (lf 18790645768)) (node (lf 97926681115943860034904130) (lf 9298059825442386935848) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564549) (lf 1153025967338799112) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 17181818990) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503515783) (lf 9297915697060171284496) (lf 15503515783) (lf 15503515783)) (node (lf 130305886822541) (lf 9371864829330008408128) (lf 130305886822541) (lf 130305886822541)) (node (lf 1648386740300103782) (lf 9932505108) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 2885787659) (lf 878307490117713936) (lf 2885787659) (lf 2885787659)) (node (lf 16040583339) (lf 1008900880973791260) (lf 16040583339) (lf 16040583339)) (node (lf 1777863) (lf 14966587440) (lf 1777863) (lf 1777863)) (node (lf 25233883240) (lf 1153012775078117412) (lf 25233883240) (lf 25233883240))) (node (node (lf 1187857) (lf 864783498371137576) (lf 1187857) (lf 1187857)) (node (lf 16845889707) (lf 7379562407478526738462) (lf 16845889707) (lf 16845889707)) (node (lf 1040479) (lf 2097375) (lf 1040479) (lf 1040479)) (node (lf 3227907) (lf 107757508788272) (lf 3227907) (lf 3227907))) (node (node (lf 15944730714125) (lf 1135012667535654947) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670170696942895236) (lf 9371756731943835041836) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 87970325856268) (lf 7047274535) (lf 7047274535)) (lf 3178801))) (node (node (node (lf 10000375941) (lf 3195245) (lf 10000375941) (lf 10000375941)) (node (lf 101716168335497) (lf 9371756716550672252944) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405532717255) (lf 9298167929425630068808) (lf 131405532717255) (lf 131405532717255)) (node (lf 17248936169) (lf 90170691551268) (lf 17248936169) (lf 17248936169))) (node (node (lf 15944059559941) (lf 92369915805724) (lf 15944059559941) (lf 15944059559941)) (node (lf 1369129474381414440) (lf 1135012667535654940) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 123159866671304) (lf 122606552743972) (lf 123159866671304) (lf 123159866671304)) (node (lf 2056427) (lf 129753378816036) (lf 2056427) (lf 2056427))) (node (node (lf 720655664502898824) (lf 878307491996762156) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12953575583) (lf 9298086841542593069086) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564941984) (lf 87970057420808) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244301) (lf 15570763880) (lf 3244301) (lf 3244301))) (node (node (lf 105014166282383) (lf 1135019269370642508) (lf 105014166282383) (lf 105014166282383)) (node (lf 57729259987013) (lf 9371864818334892130348) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274537) (lf 9395896332) (lf 7047274537) (lf 7047274537)) (lf 3375425))) (node (node (node (lf 11208302727) (lf 3506553) (lf 11208302727) (lf 11208302727)) (node (lf 1342130965958639626) (lf 9298113855443775946768) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 53331750363153) (lf 9298167936022699835476) (lf 53331750363153) (lf 53331750363153)) (node (lf 9224480056519836713138) (lf 17181179952) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112711552868493) (lf 112163272884252) (lf 112711552868493) (lf 112711552868493)) (node (lf 64324987297813) (lf 1144027563506122780) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056413) (lf 14161477680) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345131228) (lf 11140726822) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3557007381) (lf 918833290969448500) (lf 3557007381) (lf 3557007381)) (node (lf 141300197744825) (lf 7084360464600666636328) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892515) (lf 93467615510536) (lf 1892515) (lf 1892515)) (node (lf 3424537) (lf 17181425726) (lf 3424537) (lf 3424537))) (node (node (lf 303139) (lf 1135030259721961507) (lf 303139) (lf 303139)) (node (lf 128107668906121) (lf 9371810779537410097204) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846266603) (lf 87970460336142) (lf 16846266603) (lf 16846266603)) (lf 3408201)))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 7084261372214724771856) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928820162573) (lf 9371954894725486215220) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676909) (lf 1153025967741452302) (lf 15906676909) (lf 15906676909))) (node (node (lf 92918464454789) (lf 89619861569552) (lf 92918464454789) (lf 92918464454789)) (node (lf 95119232770189) (lf 918826688060915740) (lf 95119232770189) (lf 95119232770189)) (node (lf 134704738771093) (lf 76971384635404) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041812513980628) (lf 140750643003460) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 87420906365063) (lf 918841536971112478) (lf 87420906365063) (lf 87420906365063)) (node (lf 20804255782) (lf 7600833264370896437278) (lf 20804255782) (lf 20804255782)) (node (lf 8389369933) (lf 14966882372) (lf 8389369933) (lf 8389369933)) (node (lf 141304359002305) (lf 107764488110128) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 18790645768) (lf 918839888039215168) (lf 18790645768) (lf 18790645768)) (node (lf 117111747322053) (lf 9371864816135868874792) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 1153049057083326472) (lf 16443580645) (lf 16443580645)) (node (lf 3326245) (lf 1153049060707205182) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483101701) (lf 3539297) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 7379472327789397770256) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062962225558880396) (lf 9371873836529263165504) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958123) (lf 1098979474081218580) (lf 1958123) (lf 1958123))) (node (node (lf 11476770955) (lf 954842291477176336) (lf 11476770955) (lf 11476770955)) (node (lf 16040386703) (lf 900818886352863260) (lf 16040386703) (lf 16040386703)) (node (lf 2023635) (lf 1310803) (lf 2023635) (lf 2023635)) (node (lf 8389615731) (lf 1044925280483147812) (lf 8389615731) (lf 8389615731))) (node (node (lf 26939175854089) (lf 954855485616750627) (lf 26939175854089) (lf 26939175854089)) (node (lf 137451705614506) (lf 8265006123018195828766) (lf 137451705614506) (lf 137451705614506)) (node (lf 2089183) (lf 630578717843881992) (lf 2089183) (lf 2089183)) (node (lf 3293443) (lf 140753058463792) (lf 3293443) (lf 3293443))) (node (node (lf 1279072873654468620) (lf 1144019869408149568) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 6912811079) (lf 7822284272944942678060) (lf 6912811079) (lf 6912811079)) (node (lf 16040927463) (lf 140748226920460) (lf 16040927463) (lf 16040927463)) (lf 3326257))) (node (node (node (lf 13221666949) (lf 3162479) (lf 13221666949) (lf 13221666949)) (node (lf 128105521160357) (lf 7822284257551779889168) (lf 128105521160357) (lf 128105521160357)) (node (lf 1071978770998050958) (lf 9298086866831360507980) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 15973843176) (lf 11141382182) (lf 15973843176) (lf 15973843176))) (node (node (lf 42333143932933) (lf 94562496643100) (lf 42333143932933) (lf 42333143932933)) (node (lf 11215908654132547092496) (lf 954873077803057180) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 761883) (lf 90165524168740) (lf 761883) (lf 761883)) (node (lf 1711436586065756268) (lf 1153049058962374692) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 87970662170760) (lf 927848737165393964) (lf 87970662170760) (lf 87970662170760)) (node (lf 140200686117023) (lf 9298167906335885885470) (lf 140200686117023) (lf 140200686117023)) (node (lf 942181) (lf 140748226887688) (lf 942181) (lf 942181)) (node (lf 3211535) (lf 2097336) (lf 3211535) (lf 3211535))) (node (node (lf 8191210140627843104910) (lf 1144026468625399884) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874309) (lf 8265096202707324796972) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282128667113555558440) (lf 134149814779916) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3522881))) (node (node (node (lf 13355835527) (lf 3391869) (lf 13355835527) (lf 13355835527)) (node (lf 11611234443) (lf 9372080975723843518480) (lf 11611234443) (lf 11611234443)) (node (lf 696403) (lf 1004379691844468744) (lf 696403) (lf 696403)) (node (lf 7852679221) (lf 12349341776) (lf 7852679221) (lf 7852679221))) (node (node (lf 7527046280383705464964) (lf 116559171977244) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702591025331) (lf 1135030259721961500) (lf 134702591025331) (lf 134702591025331)) (node (lf 1826971) (lf 1826864) (lf 1826971) (lf 1826971)) (node (lf 1139548161054703836) (lf 17181229094) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 46732801187861) (lf 954862087988478004) (lf 46732801187861) (lf 46732801187861)) (node (lf 140750441922744) (lf 9371756729744811786280) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990851) (lf 140746615554056) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 130855037943876) (lf 3375389) (lf 3375389))) (node (node (lf 1351843) (lf 1144052852273938467) (lf 1351843) (lf 1351843)) (node (lf 8560262138234951729288) (lf 8265042163909842763828) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943819) (lf 90169483231246) (lf 16040943819) (lf 16040943819)) (lf 3440973)))) (node (node (node (node (lf 1138823) (lf 3473751) (lf 1138823) (lf 1138823)) (node (lf 8412490009117514285188) (lf 9371657637358869921808) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344827939109294114947084) (lf 7822320312737077985344) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 10738630676) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 756683911430455428) (lf 756694357259911184) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 95119165653132) (lf 1134999473395925020) (lf 95119165653132) (lf 95119165653132)) (node (lf 9003002018649834406084) (lf 14161133582) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298262528114529304756) (lf 17181179984) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 113810124972175) (lf 1008893184392323102) (lf 113810124972175) (lf 113810124972175)) (node (lf 12886417588) (lf 9371720695450234617886) (lf 12886417588) (lf 12886417588)) (node (lf 15101305037) (lf 15571083368) (lf 15101305037) (lf 15101305037)) (node (lf 17249050849) (lf 12751192112) (lf 17249050849) (lf 17249050849))) (node (node (lf 1946378251) (lf 954868679756480547) (lf 1946378251) (lf 1946378251)) (node (lf 117111478853765) (lf 9298167911833444024360) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 78074720927756) (lf 15906676933) (lf 15906676933)) (node (lf 3309863) (lf 1153055660998295662) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3309923) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241161) (lf 9297933711458680799248) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 9298167925027583557696) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 17181081620) (lf 17114718415) (lf 17114718415))) (node (node (lf 13624270987) (lf 1134986279256350736) (lf 13624270987) (lf 13624270987)) (node (lf 130853293572238) (lf 1008905279020367900) (lf 130853293572238) (lf 130853293572238)) (node (lf 1826967) (lf 10738098256) (lf 1826967) (lf 1826967)) (node (lf 17114833147) (lf 882806693040783396) (lf 17114833147) (lf 17114833147))) (node (node (lf 44531361882121) (lf 1008913530189774888) (lf 44531361882121) (lf 44531361882121)) (node (lf 1126004372394033306) (lf 8265042151815214858270) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1585320401457348688) (lf 1152998479547695112) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3547567) (lf 104465550524466) (lf 3547567) (lf 3547567))) (node (node (lf 1288081172555055118) (lf 954873085252239432) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 15503794375) (lf 7527172396562072010796) (lf 15503794375) (lf 15503794375)) (node (lf 16577847527) (lf 93467883945996) (lf 16577847527) (lf 16577847527)) (lf 3277107))) (node (node (node (lf 1006706695) (lf 3178869) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962468516) (lf 7527172381168909221904) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 53331750412365) (lf 9298167931624653324364) (lf 53331750412365) (lf 53331750412365)) (node (lf 1990771) (lf 93469226172458) (lf 1990771) (lf 1990771))) (node (node (lf 81000834017446539126980612) (lf 98960543219740) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16308936883) (lf 927853678659469340) (lf 16308936883) (lf 16308936883)) (node (lf 679963) (lf 122606686961702) (lf 679963) (lf 679963)) (node (lf 1711436585663037532) (lf 11140464678) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10403094675) (lf 1008913530458210348) (lf 10403094675) (lf 10403094675)) (node (lf 17114325151) (lf 7084324435803647606824) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 90169080578056) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 127555697705040) (lf 3375377) (lf 3375377))) (node (node (lf 123705863954577) (lf 1144027568137027662) (lf 123705863954577) (lf 123705863954577)) (node (lf 12101424440460528091144) (lf 9371954890327439704108) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15638241481) (lf 1098955282677628940) (lf 15638241481) (lf 15638241481)) (lf 3227973))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (node (lf 15771984011) (lf 864777994168942620) (lf 15771984011) (lf 15771984011)) (node (lf 1745107) (lf 1004393985495842824) (lf 1745107) (lf 1745107)) (node (lf 7852564565) (lf 17181376672) (lf 7852564565) (lf 7852564565))) (node (node (lf 1171471) (lf 123158389325852) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 6641584558137745408030) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056395) (lf 14161428530) (lf 2056395) (lf 2056395)) (node (lf 1720444884831944766) (lf 11408900138) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 98966046916740) (lf 1008905283517022260) (lf 98966046916740) (lf 98966046916740)) (node (lf 1597507) (lf 7822284270745919422504) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 140749837500424) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 15972810832) (lf 3490077) (lf 3490077))) (node (node (lf 1351717) (lf 774698303697944592) (lf 1351717) (lf 1351717)) (node (lf 5302231115) (lf 7822338320538517733428) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 9529851918) (lf 1941613) (lf 1941613)) (lf 3359055)))) (node (node (node (node (lf 1335435) (lf 3440987) (lf 1335435) (lf 1335435)) (node (lf 10847144904496058220550) (lf 7527028265980833103888) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 112713566560397) (lf 7600977398250670227520) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298226494919463764140) (lf 140748226986004) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 900812294115631238) (lf 810727102260609040) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 12819194023) (lf 900814488306286620) (lf 12819194023) (lf 12819194023)) (node (lf 9003002017000365523092) (lf 14161182740) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139654554599654) (lf 747687701318516772) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 10671480967) (lf 1144003926154002462) (lf 10671480967) (lf 10671480967)) (node (lf 12819259563) (lf 7822230222052832739358) (lf 12819259563) (lf 12819259563)) (node (lf 16980353229) (lf 16376291444) (lf 16980353229) (lf 16980353229)) (node (lf 1157564759124213952) (lf 15838576688) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 10671579275) (lf 1008911876090232867) (lf 10671579275) (lf 10671579275)) (node (lf 125908377182341) (lf 7379508371979579588652) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369543845) (lf 666609716033650700) (lf 15369543845) (lf 15369543845)) (lf 3244331))) (node (node (node (lf 9463472261) (lf 3228009) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 7527082309176361648144) (lf 57727649128457) (lf 57727649128457)) (node (lf 61028197523471) (lf 9371864833728054919240) (lf 61028197523471) (lf 61028197523471)) (node (lf 17114718439) (lf 90170691289124) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 1144003925214478352) (lf 1155085) (lf 1155085)) (node (lf 26941055115281) (lf 918839882200645660) (lf 26941055115281) (lf 26941055115281)) (node (lf 9076798002143725928598) (lf 134154579869812) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114816755) (lf 104464611000356) (lf 17114816755) (lf 17114816755))) (node (node (lf 79724190736521) (lf 878300894926897196) (lf 79724190736521) (lf 79724190736521)) (node (lf 69823350956063) (lf 8265060166213724373022) (lf 69823350956063) (lf 69823350956063)) (node (lf 141302345441441) (lf 666607514862911496) (lf 141302345441441) (lf 141302345441441)) (node (lf 3293449) (lf 17181327410) (lf 3293449) (lf 3293449))) (node (node (lf 88521357615247) (lf 927853686511222860) (lf 88521357615247) (lf 88521357615247)) (node (lf 15503777927) (lf 9371846803936382615596) (lf 15503777927) (lf 15503777927)) (node (lf 15503777959) (lf 12349177868) (lf 15503777959) (lf 15503777959)) (lf 3506487))) (node (node (node (lf 4764852231) (lf 3375481) (lf 4764852231) (lf 4764852231)) (node (lf 1342096881098178570) (lf 7822338300747308433424) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 53331750412305) (lf 9298113889528636407886) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662515) (lf 107762877497392) (lf 16443662515) (lf 16443662515))) (node (node (lf 112709673787531) (lf 105557613084700) (lf 112709673787531) (lf 112709673787531)) (node (lf 1482805) (lf 1144026463994478620) (lf 1482805) (lf 1482805)) (node (lf 104576584825608356753915930) (lf 140752454991910) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224719085) (lf 101166210482214) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7748434236364146507923) (lf 864790088797028387) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 175926223028272) (lf 7822194198753371848744) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876131) (lf 828753600028393480) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 12751339582) (lf 3277077) (lf 3277077))) (node (node (lf 123156108132496) (lf 1144030862041055267) (lf 123156108132496) (lf 123156108132496)) (node (lf 128106595147913) (lf 7600923348458071916596) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 81373390077966) (lf 7449976939) (lf 7449976939)) (lf 3162439))) (node (node (node (lf 4899020805) (lf 3408255) (lf 4899020805) (lf 4899020805)) (node (lf 59926672416811) (lf 954849988058529820) (lf 59926672416811) (lf 59926672416811)) (node (lf 1744981) (lf 855758701561626632) (lf 1744981) (lf 1744981)) (node (lf 112434676543674628493180980) (lf 15570567272) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 43432789794827) (lf 139651063988252) (lf 43432789794827) (lf 43432789794827)) (node (lf 828761849185206420) (lf 7822176178857304195102) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1810525) (lf 12348710992) (lf 1810525) (lf 1810525)) (node (lf 140204310388927) (lf 11409162282) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 116560313360516) (lf 1135014320561684532) (lf 116560313360516) (lf 116560313360516)) (node (lf 1630403) (lf 7527172394363048755240) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 127552476479496) (lf 7047258149) (lf 7047258149)) (node (lf 3440927) (lf 17181769832) (lf 3440927) (lf 3440927))) (node (node (lf 88255274378863047984037892) (lf 918813493921284112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15772262603) (lf 7822347327737772490804) (lf 15772262603) (lf 15772262603)) (node (lf 13429720636300764741676) (lf 12349194254) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3244369))))) (node (node (node (node (node (lf 90119) (lf 3424597) (lf 90119) (lf 90119)) (node (lf 125905692598437) (lf 1143993478645252112) (lf 125905692598437) (lf 125905692598437)) (node (lf 1679437) (lf 9298113875234985246772) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 129751902421006) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 92918464454791) (lf 89619861889040) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926672416805) (lf 810740295393411100) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544308434414017740820) (lf 14966423564) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 139104664461493) (lf 140750240350270) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 87420906365067) (lf 864780749256523806) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228276263) (lf 7084324430306089467934) (lf 4228276263) (lf 4228276263)) (node (lf 6241820749) (lf 17181376595) (lf 6241820749) (lf 6241820749)) (node (lf 9408965512754617893054) (lf 17181261866) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2293780) (lf 900825483422728227) (lf 2293780) (lf 2293780)) (node (lf 97926681079912863791333380) (lf 9371846801737359360040) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 1153029265873731592) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 17181868148) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (node (lf 1035920284480454790) (lf 9371702673355143708688) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306960629901) (lf 7822347334334842257472) (lf 130306960629901) (lf 130306960629901)) (node (lf 1648378493627318350) (lf 140747420860436) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 2885804043) (lf 900827137522073616) (lf 2885804043) (lf 2885804043)) (node (lf 16040419471) (lf 1135001672419213340) (lf 16040419471) (lf 16040419471)) (node (lf 2023641) (lf 12349341779) (lf 2023641) (lf 2023641)) (node (lf 3080296) (lf 93469494558756) (lf 3080296) (lf 3080296))) (node (node (lf 9346855575561) (lf 900812295390167080) (lf 9346855575561) (lf 9346855575561)) (node (lf 12013887643) (lf 7527136360068471586846) (lf 12013887643) (lf 12013887643)) (node (lf 778271) (lf 17180549200) (lf 778271) (lf 778271)) (node (lf 3252619) (lf 140750642249776) (lf 3252619) (lf 3252619))) (node (node (lf 1279038238836817932) (lf 1135012670153392192) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412670172895966150788) (lf 7379562415175108132908) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927751) (lf 101165808320524) (lf 7449927751) (lf 7449927751)) (lf 3211569))) (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160359) (lf 7379562399781945344016) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405532717199) (lf 9371954905720602493000) (lf 131405532717199) (lf 131405532717199)) (node (lf 17248919785) (lf 1044925284241702948) (lf 17248919785) (lf 17248919785))) (node (node (lf 24740957921293) (lf 107213658325020) (lf 24740957921293) (lf 24740957921293)) (node (lf 1369121227708629008) (lf 1144019866924613660) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 778333) (lf 122607895871524) (lf 778333) (lf 778333)) (node (lf 2072701) (lf 134151425392676) (lf 2072701) (lf 2072701))) (node (node (lf 720655664502898824) (lf 900814494413422636) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 17114341567) (lf 8265096195010743402526) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564909216) (lf 10738532360) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293453) (lf 15839199340) (lf 3293453) (lf 3293453))) (node (node (lf 105014032031895) (lf 1144026463994478627) (lf 105014032031895) (lf 105014032031895)) (node (lf 40136939708425) (lf 8265069181109560524844) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258185) (lf 127552744914956) (lf 7047258185) (lf 7047258185)) (lf 3408193))) (node (node (node (lf 13355786375) (lf 3539321) (lf 13355786375) (lf 13355786375)) (node (lf 1417387) (lf 9371900831738748370960) (lf 1417387) (lf 1417387)) (node (lf 12396576851988690042896) (lf 9371954912317672259668) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007157) (lf 11946688562) (lf 2007157) (lf 2007157))) (node (node (lf 112711552835717) (lf 113254932439068) (lf 112711552835717) (lf 112711552835717)) (node (lf 1387172460461588500) (lf 1008922871206674460) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1810587) (lf 14966784048) (lf 1810587) (lf 1810587)) (node (lf 1153060609606975724) (lf 127554489745446) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5704491029) (lf 918841538447507508) (lf 5704491029) (lf 5704491029)) (node (lf 141300197744801) (lf 7822230227550390878248) (lf 141300197744801) (lf 141300197744801)) (node (lf 1990891) (lf 101164196954120) (lf 1990891) (lf 1990891)) (node (lf 3473689) (lf 13153992772) (lf 3473689) (lf 3473689))) (node (node (lf 319523) (lf 1135030264486920288) (lf 319523) (lf 319523)) (node (lf 1044953874296258756) (lf 7527172400960118521908) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906726091) (lf 1044923084010487822) (lf 15906726091) (lf 15906726091)) (lf 3457353)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 7822131135164449013776) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928551661581) (lf 9372080995515052818484) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980484301) (lf 140747018469390) (lf 16980484301) (lf 16980484301))) (node (node (lf 110510650499205) (lf 79169333723152) (lf 110510650499205) (lf 110510650499205)) (node (lf 130303739125925) (lf 927833887449874460) (lf 130303739125925) (lf 130303739125925)) (node (lf 134705007206597) (lf 1044957718492545036) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135041812513980596) (lf 127554087092304) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9731956871) (lf 927848736225869854) (lf 9731956871) (lf 9731956871)) (node (lf 170428463464486) (lf 7822194193255813709854) (lf 170428463464486) (lf 170428463464486)) (node (lf 6241755165) (lf 1728592) (lf 6241755165) (lf 6241755165)) (node (lf 17249067233) (lf 12348686384) (lf 17249067233) (lf 17249067233))) (node (node (lf 1269787) (lf 918841539252813888) (lf 1269787) (lf 1269787)) (node (lf 125907840344261) (lf 8265096200508301541416) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 1153055654153191432) (lf 15638241477) (lf 15638241477)) (node (lf 3162407) (lf 1153052359242137662) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3162467) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 7600833256674315042832) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472097464460) (lf 8265096213702441074752) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114718439) (lf 9932767252) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624254603) (lf 954842291477438480) (lf 13624254603) (lf 13624254603)) (node (lf 16040583311) (lf 918833285130780700) (lf 16040583311) (lf 16040583311)) (node (lf 1728663) (lf 1728672) (lf 1728663) (lf 1728663)) (node (lf 8389615723) (lf 140748494602276) (lf 8389615723) (lf 8389615723))) (node (node (lf 44531361898505) (lf 954855485616971816) (lf 44531361898505) (lf 44531361898505)) (node (lf 137451705614490) (lf 9298023791147809767454) (lf 137451705614490) (lf 137451705614490)) (node (lf 1826975) (lf 828739306377019400) (lf 1826975) (lf 1826975)) (node (lf 3318163) (lf 140753326932016) (lf 3318163) (lf 3318163))) (node (node (lf 10478164980977407000588) (lf 1144021520621748288) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5302181895) (lf 8265006130714777223212) (lf 5302181895) (lf 5302181895)) (node (lf 16577798375) (lf 90169349013516) (lf 16577798375) (lf 16577798375)) (lf 3162419))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (node (lf 128104447385737) (lf 8265006115321614434320) (lf 128104447385737) (lf 128104447385737)) (node (lf 1071978770998018190) (lf 8265096220299510841420) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 17181819116) (lf 91270203179046) (lf 17181819116) (lf 17181819116))) (node (node (lf 42334217805837) (lf 107213926793244) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 1008916274136809500) (lf 1466419) (lf 1466419)) (node (lf 778267) (lf 1044951123033391140) (lf 778267) (lf 778267)) (node (lf 1711436586065756252) (lf 1153051257985663012) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 87970662154376) (lf 954857689941966892) (lf 87970662154376) (lf 87970662154376)) (node (lf 1564831) (lf 9371954882630858309662) (lf 1564831) (lf 1564831)) (node (lf 876647) (lf 6125057697579801018376) (lf 876647) (lf 876647)) (node (lf 3244303) (lf 140750240546878) (lf 3244303) (lf 3244303))) (node (node (lf 8191210140627843072142) (lf 954876383787122766) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535120437257) (lf 9298113870836938735660) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257865) (lf 17181016076) (lf 15638257865) (lf 15638257865)) (lf 3547567))) (node (node (node (lf 11208417415) (lf 3416479) (lf 11208417415) (lf 11208417415)) (node (lf 15772000427) (lf 756691601501437980) (lf 15772000427) (lf 15772000427)) (node (lf 680003) (lf 639585919447449608) (lf 680003) (lf 680003)) (node (lf 8389566565) (lf 127555698163816) (lf 8389566565) (lf 8389566565))) (node (node (lf 918828891648401546) (lf 116553870237724) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 99517816152213) (lf 1144037459110920220) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728715) (lf 5570691120) (lf 1728715) (lf 1728715)) (node (lf 1153060609204256988) (lf 1153049059096592422) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 83418980840616371454885892) (lf 954862082686738484) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 140750441922720) (lf 7379562412976084877352) (lf 140750441922720) (lf 140750441922720)) (node (lf 1990819) (lf 12349145096) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 17181474884) (lf 3391773) (lf 3391773))) (node (node (lf 1368227) (lf 1144052856904466556) (lf 1368227) (lf 1368227)) (node (lf 1044953874296258696) (lf 9298059832039456702516) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943787) (lf 91268994875406) (lf 16040943787) (lf 16040943787)) (lf 3457357)))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 6346436645261274316816) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827939107644646129676) (lf 8265042170506912530496) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127590573) (lf 882793497827508244) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 900799099506311300) (lf 878294295977984016) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129753983303844) (lf 1144006672784883740) (lf 129753983303844) (lf 129753983303844)) (node (lf 8117540287063797563540) (lf 14966439950) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041811574325428) (lf 140753058922600) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 13892722831) (lf 1008893184392585246) (lf 13892722831) (lf 13892722831)) (node (lf 12416614568) (lf 7084360459103108497438) (lf 12416614568) (lf 12416614568)) (node (lf 16980386013) (lf 15839420524) (lf 16980386013) (lf 16980386013)) (node (lf 17249050817) (lf 13153894448) (lf 17249050817) (lf 17249050817))) (node (node (lf 2080595987) (lf 954868685058244672) (lf 2080595987) (lf 2080595987)) (node (lf 125908377247941) (lf 9371954888128416448552) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 639588118269378572) (lf 15906676901) (lf 15906676901)) (lf 3326247))) (node (node (node (lf 2483200005) (lf 3342691) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 9371720687753653223440) (lf 26940786647049) (lf 26940786647049)) (node (lf 61028331806791) (lf 9371954901322555981888) (lf 61028331806791) (lf 61028331806791)) (node (lf 2089199) (lf 9002893894868871446548) (lf 2089199) (lf 2089199))) (node (node (lf 11476885643) (lf 1134996725959720976) (lf 11476885643) (lf 11476885643)) (node (lf 130854635782286) (lf 1135006070465789980) (lf 130854635782286) (lf 130854635782286)) (node (lf 2023623) (lf 14161281104) (lf 2023623) (lf 2023623)) (node (lf 16980599027) (lf 101166076264484) (lf 16980599027) (lf 16980599027))) (node (node (lf 44533509398541) (lf 1134999476013858856) (lf 44533509398541) (lf 44533509398541)) (node (lf 1564735) (lf 9298059819944828796958) (lf 1564735) (lf 1564735)) (node (lf 193520556818524) (lf 720654014831771656) (lf 193520556818524) (lf 193520556818524)) (node (lf 3178761) (lf 11946033202) (lf 3178761) (lf 3178761))) (node (node (lf 1288081174635470874) (lf 1008916280780783688) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 13490512007) (lf 7822320301741961707564) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 101164465389580) (lf 16040911047) (lf 16040911047)) (lf 3391797))) (node (node (node (lf 2617319431) (lf 3277173) (lf 2617319431) (lf 2617319431)) (node (lf 1044928033423917192) (lf 7822320286348798918672) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535523155985) (lf 9371954907919625748556) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679219) (lf 11409817642) (lf 7852679219) (lf 7852679219))) (node (node (lf 81000834017453136398098442) (lf 107214463729692) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 133602810945683) (lf 954875276826345500) (lf 133602810945683) (lf 133602810945683)) (node (lf 1007691) (lf 116010826121254) (lf 1007691) (lf 1007691)) (node (lf 141304224768245) (lf 1044926379994775590) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 12013707411) (lf 1135001672419213347) (lf 12013707411) (lf 12013707411)) (node (lf 1581121) (lf 7379472340983537303592) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 8560027915313891016712) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 134152767570000) (lf 3457297) (lf 3457297))) (node (node (lf 123708011454623) (lf 1008922875703066708) (lf 123708011454623) (lf 123708011454623)) (node (lf 12101532530700077023240) (lf 9372080991117006307372) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15638241449) (lf 140746884251660) (lf 15638241449) (lf 15638241449)) (lf 3260741))) (node (node (node (lf 1140924423) (lf 3539325) (lf 1140924423) (lf 1140924423)) (node (lf 1417261) (lf 900806791724777500) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 122604673695752) (lf 1728707) (lf 1728707)) (node (lf 7852564533) (lf 12751994942) (lf 7852564533) (lf 7852564533))) (node (node (lf 17043571204107) (lf 138549404860444) (lf 17043571204107) (lf 17043571204107)) (node (lf 134702591025317) (lf 7084306415907579953182) (lf 134702591025317) (lf 134702591025317)) (node (lf 1663131) (lf 1507411) (lf 1663131) (lf 1663131)) (node (lf 1720444884026638398) (lf 12349423658) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 116558232961156) (lf 1008905279020490804) (lf 116558232961156) (lf 116558232961156)) (node (lf 565315) (lf 8265006128515753967656) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 104462731952136) (lf 7315726437) (lf 7315726437)) (node (lf 3522845) (lf 16375513168) (lf 3522845) (lf 3522845))) (node (node (lf 29140078370853) (lf 810727101253779472) (lf 29140078370853) (lf 29140078370853)) (node (lf 7181279307) (lf 8265060178308352278580) (lf 7181279307) (lf 7181279307)) (node (lf 68726792478797) (lf 78070694674446) (lf 68726792478797) (lf 68726792478797)) (lf 3440975)))) (node (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 11342766215) (lf 7600815242275805528080) (lf 11342766215) (lf 11342766215)) (node (lf 130305886871693) (lf 7822338327135587500096) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 90169885884436) (lf 1957999) (lf 1957999))) (node (node (lf 900812294115631236) (lf 864770297587589136) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11476983951) (lf 918828887084204060) (lf 11476983951) (lf 11476983951)) (node (lf 188022797254726) (lf 122606553661476) (lf 188022797254726) (lf 188022797254726)) (node (lf 25233883240) (lf 828753601907441700) (lf 25233883240) (lf 25233883240))) (node (node (lf 13892706439) (lf 1144021518340046878) (lf 13892706439) (lf 13892706439)) (node (lf 12819259547) (lf 8264952079822667284510) (lf 12819259547) (lf 12819259547)) (node (lf 1135030266232471756) (lf 2097235) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3162371) (lf 15972810800) (lf 3162371) (lf 3162371))) (node (node (lf 1302683) (lf 1008911880586788928) (lf 1302683) (lf 1302683)) (node (lf 8412670172896167502018) (lf 7822230229749414133804) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 1153002877862707212) (lf 1892455) (lf 1892455)) (lf 3260715))) (node (node (node (lf 10000343173) (lf 3309929) (lf 10000343173) (lf 10000343173)) (node (lf 101716168335525) (lf 7822230214356251344912) (lf 101716168335525) (lf 101716168335525)) (node (lf 100949364644900102929465414) (lf 9371873840927309676616) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718415) (lf 101166076919844) (lf 17114718415) (lf 17114718415))) (node (node (lf 15944059559947) (lf 1143993478645571600) (lf 15944059559947) (lf 15944059559947)) (node (lf 35737416605713) (lf 927847081589604380) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101272277) (lf 17181179987) (lf 15101272277) (lf 15101272277)) (node (lf 17114816747) (lf 107763145932836) (lf 17114816747) (lf 17114816747))) (node (node (lf 88520417992845) (lf 864785690750451747) (lf 88520417992845) (lf 88520417992845)) (node (lf 8523341855) (lf 9298077834343338311710) (lf 8523341855) (lf 8523341855)) (node (lf 1153045214564942040) (lf 81372987424776) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326217) (lf 12752191550) (lf 3326217) (lf 3326217))) (node (node (lf 105014166282395) (lf 954875282128011340) (lf 105014166282395) (lf 105014166282395)) (node (lf 8486430125394151096454) (lf 7822338316140471222316) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 101164465651724) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522871))) (node (node (node (lf 4765048839) (lf 3408249) (lf 4765048839) (lf 4765048839)) (node (lf 1342130966025822242) (lf 9298077826646756917264) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 53331750395977) (lf 9371900865823608832078) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846348531) (lf 10738073648) (lf 16846348531) (lf 16846348531))) (node (node (lf 112711552835723) (lf 107215269134364) (lf 112711552835723) (lf 112711552835723)) (node (lf 29140480991253) (lf 954876376337989660) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827037) (lf 14161362986) (lf 1827037) (lf 1827037)) (node (lf 141304224719069) (lf 1044936279760633894) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1220629) (lf 864790095440904244) (lf 1220629) (lf 1220629)) (node (lf 175926223028272) (lf 8264916056523206393896) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925351) (lf 91268592222216) (lf 1925351) (lf 1925351)) (node (lf 3293461) (lf 127556100358206) (lf 3293461) (lf 3293461))) (node (node (lf 123158188531870) (lf 1144030864524427348) (lf 123158188531870) (lf 123158188531870)) (node (lf 128107668906181) (lf 7822284277342989189172) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742763) (lf 87970460073998) (lf 7315742763) (lf 7315742763)) (lf 3293511))) (node (node (node (lf 2751602697) (lf 3441023) (lf 2751602697) (lf 2751602697)) (node (lf 24741897609229) (lf 1008893184392282140) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135043605) (lf 140746615840776) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576213) (lf 15839002732) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9961376916589078724614) (lf 878294296917508126) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1098979476296319140) (lf 8264898036627138740254) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510321749) (lf 14161477712) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099734106334) (lf 127554758180906) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10671546515) (lf 1144013269854748707) (lf 10671546515) (lf 10671546515)) (node (lf 1663171) (lf 7600959370658021179432) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 129751499767816) (lf 7852630117) (lf 7852630117)) (node (lf 3473695) (lf 130857722298476) (lf 3473695) (lf 3473695))) (node (node (lf 88255274414891845003001860) (lf 927820693310242832) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980235) (lf 8265069185507607035956) (lf 13758980235) (lf 13758980235)) (node (lf 16980484331) (lf 101164599869454) (lf 16980484331) (lf 16980484331)) (lf 3293521))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517145063557) (lf 6346391609265000529936) (lf 99517145063557) (lf 99517145063557)) (node (lf 59928820162629) (lf 9371900851529957670964) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980484325) (lf 134149948997646) (lf 16980484325) (lf 16980484325))) (node (node (lf 110510650499207) (lf 13086515228) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926672416781) (lf 864783491727163420) (lf 59926672416781) (lf 59926672416781)) (node (lf 134704738771141) (lf 882782498349154316) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664330421) (lf 107762877595716) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9731956875) (lf 878307491057238046) (lf 9731956875) (lf 9731956875)) (node (lf 20804255794) (lf 7379472335485979164702) (lf 20804255794) (lf 20804255794)) (node (lf 8389369941) (lf 14161526846) (lf 8389369941) (lf 8389369941)) (node (lf 17249067261) (lf 11945787440) (lf 17249067261) (lf 17249067261))) (node (node (lf 18790645768) (lf 900825489529700416) (lf 18790645768) (lf 18790645768)) (node (lf 97926681115941660810297348) (lf 7822338313941447966760) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 1098953083654373384) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 1153029269497610302) (lf 3227941) (lf 3227941)))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 6641602564839673528336) (lf 1384489) (lf 1384489)) (node (lf 1062970472097464516) (lf 8265069192104676802624) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114718443) (lf 97866467393556) (lf 17114718443) (lf 17114718443))) (node (node (lf 9597722763) (lf 918813493921603600) (lf 9597722763) (lf 9597722763)) (node (lf 12819161231) (lf 1144008871808172060) (lf 12819161231) (lf 12819161231)) (node (lf 1777815) (lf 14161477792) (lf 1777815) (lf 1777815)) (node (lf 2056315) (lf 101166076002340) (lf 2056315) (lf 2056315))) (node (node (lf 26939175854093) (lf 900827139132686376) (lf 26939175854093) (lf 26939175854093)) (node (lf 16845791403) (lf 7600923336363444011038) (lf 16845791403) (lf 16845791403)) (node (lf 1843423) (lf 140753059438696) (lf 1843423) (lf 1843423)) (node (lf 3260675) (lf 134148203872304) (lf 3260675) (lf 3260675))) (node (node (lf 10478164980977407000588) (lf 1135012667535679552) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630279) (lf 7527136367765052981292) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 10738565132) (lf 7449927719) (lf 7449927719)) (lf 3244337))) (node (node (node (lf 13221601413) (lf 3309933) (lf 13221601413) (lf 13221601413)) (node (lf 128104447402121) (lf 7527136352371890192400) (lf 128104447402121) (lf 128104447402121)) (node (lf 1071978770998051014) (lf 9372081006510169096264) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140753462198504) (lf 1098968479770247204) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 42333143965709) (lf 94560953065500) (lf 42333143965709) (lf 42333143965709)) (node (lf 1369129474381414416) (lf 918844280247222300) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 761939) (lf 14161313828) (lf 761939) (lf 761939)) (node (lf 68727732084845) (lf 17181212708) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 79724123619464) (lf 900827139401121836) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953575583) (lf 9298113863140357341214) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 87970057682952) (lf 843877) (lf 843877)) (node (lf 3326221) (lf 15973417070) (lf 3326221) (lf 3326221))) (node (node (lf 8191075032088930599054) (lf 1144026466477916236) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729796874311) (lf 9298086849239174463532) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258153) (lf 129751768203276) (lf 7047258153) (lf 7047258153)) (lf 3440961))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (node (lf 11611234443) (lf 9298167898639304491024) (lf 11611234443) (lf 11611234443)) (node (lf 12396644407632502292496) (lf 9372081013107238862932) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8389566579) (lf 1507488) (lf 8389566579) (lf 8389566579))) (node (node (lf 774698310208405636) (lf 113262784528412) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101716973740197) (lf 1135023662652096540) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827019) (lf 679984) (lf 1827019) (lf 1827019)) (node (lf 1153060609606975708) (lf 129753513033766) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5704425477) (lf 927848737702264884) (lf 5704425477) (lf 5704425477)) (node (lf 141300197695649) (lf 8264952085320225423400) (lf 141300197695649) (lf 141300197695649)) (node (lf 1925315) (lf 9127198728) (lf 1925315) (lf 1925315)) (node (lf 3490073) (lf 127556503011396) (lf 3490073) (lf 3490073))) (node (node (lf 352291) (lf 1144037461594194016) (lf 352291) (lf 352291)) (node (lf 972888033719779464) (lf 7600959377255090946100) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906726059) (lf 1062937482520002574) (lf 15906726059) (lf 15906726059)) (lf 3375437)))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 8264852992934283558928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100344827939109294114947140) (lf 7527172407557188288576) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484269) (lf 738678309751390228) (lf 16980484269) (lf 16980484269))) (node (node (lf 110512261111941) (lf 107212047613968) (lf 110512261111941) (lf 110512261111941)) (node (lf 130303739125901) (lf 954855485616750620) (lf 130303739125901) (lf 130303739125901)) (node (lf 134705007206549) (lf 1099000914021089292) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135041812513849524) (lf 130852622024784) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 113809185431687) (lf 954852741804097566) (lf 113809185431687) (lf 113809185431687)) (node (lf 106115288703145) (lf 8264916051025648255006) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389369885) (lf 1826896) (lf 8389369885) (lf 8389369885)) (node (lf 17249067201) (lf 127555697705008) (lf 17249067201) (lf 17249067201))) (node (node (lf 2080612379) (lf 927847081589604387) (lf 2080612379) (lf 2080612379)) (node (lf 112713432342661) (lf 9298113868637915480104) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 720654015100207116) (lf 15638241445) (lf 15638241445)) (node (lf 3211559) (lf 1153055657777070142) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3195235) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 7822194185559232315408) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854107422429315212) (lf 9298113881832055013440) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911055) (lf 129752305074196) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403045515) (lf 1008885487811190800) (lf 10403045515) (lf 10403045515)) (node (lf 104465014505614) (lf 927840484519739420) (lf 104465014505614) (lf 104465014505614)) (node (lf 1827015) (lf 1826976) (lf 1827015) (lf 1827015)) (node (lf 8523833459) (lf 97867541135396) (lf 8523833459) (lf 8523833459))) (node (node (lf 44533509398543) (lf 954870334661230632) (lf 44533509398543) (lf 44533509398543)) (node (lf 137451705548954) (lf 9371810767442782191646) (lf 137451705548954) (lf 137451705548954)) (node (lf 1843297) (lf 76974940848136) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 140753863868464) (lf 3326211) (lf 3326211))) (node (node (lf 1279072873654419468) (lf 918844288233209928) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 98531217785703672605851654) (lf 9298023798844391161900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257863) (lf 1153011673955860492) (lf 15638257863) (lf 15638257863)) (lf 3195187))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128105521160329) (lf 9298023783451228373008) (lf 128105521160329) (lf 128105521160329)) (node (lf 8781650092016033906830) (lf 9298113888429124780108) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17181819112) (lf 1071947981517602854) (lf 17181819112) (lf 17181819112))) (node (node (lf 80999653353768227677749252) (lf 98959536447516) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11289920812058490978322) (lf 1135017065582231580) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 680011) (lf 140751649669156) (lf 680011) (lf 680011)) (node (lf 1711436586065690716) (lf 93469628776486) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 3422724115) (lf 954870334929666092) (lf 3422724115) (lf 3422724115)) (node (lf 2089151) (lf 9372080983420424912926) (lf 2089151) (lf 2089151)) (node (lf 942187) (lf 738665108900970504) (lf 942187) (lf 942187)) (node (lf 3293455) (lf 107764488208452) (lf 3293455) (lf 3293455))) (node (node (lf 8191210140077751713934) (lf 1008919579315667022) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259970569) (lf 9371900847131911159852) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257833) (lf 882782498147827724) (lf 15638257833) (lf 15638257833)) (lf 3178821))) (node (node (node (lf 13356032135) (lf 3441021) (lf 13356032135) (lf 13356032135)) (node (lf 1400971) (lf 774706000279355420) (lf 1400971) (lf 1400971)) (node (lf 942163) (lf 122606285029384) (lf 942163) (lf 942163)) (node (lf 8389566549) (lf 130854233047150) (lf 8389566549) (lf 8389566549))) (node (node (lf 918828891447050372) (lf 116561319460892) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322573477) (lf 1144052852273938460) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056403) (lf 17180549168) (lf 2056403) (lf 2056403)) (node (lf 2089087) (lf 1153051258119880742) (lf 2089087) (lf 2089087))) (node (node (lf 117110136283283) (lf 954870335466537012) (lf 117110136283283) (lf 117110136283283)) (node (lf 1153027620231119008) (lf 7527136365566029725736) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1597603) (lf 1044936277747367944) (lf 1597603) (lf 1597603)) (node (lf 3440925) (lf 15570108496) (lf 3440925) (lf 3440925))) (node (node (lf 1400995) (lf 711647907975233552) (lf 1400995) (lf 1400995)) (node (lf 1044953874296242312) (lf 9371846808334429126708) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15772246187) (lf 93468018163726) (lf 15772246187) (lf 15772246187)) (lf 3490125)))) (node (node (node (node (lf 1597575) (lf 3539287) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 7084306408210998558736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344827939109294114897932) (lf 9298059838636526469184) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307497500845) (lf 87970862989332) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7379454313395251101828) (lf 878296495001272336) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129753983303820) (lf 810742494416699420) (lf 129753983303820) (lf 129753983303820)) (node (lf 9003002018649834406036) (lf 116009215361044) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783987) (lf 140753461575790) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671480971) (lf 1008913529518686238) (lf 10671480971) (lf 10671480971)) (node (lf 12886417576) (lf 7379508364282998194206) (lf 12886417576) (lf 12886417576)) (node (lf 14832804045) (lf 15839518828) (lf 14832804045) (lf 14832804045)) (node (lf 141304224555201) (lf 655408) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 2080595979) (lf 954868679756505152) (lf 2080595979) (lf 2080595979)) (node (lf 117111747289221) (lf 9372080988917983051816) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 1152999579327774732) (lf 16443547845) (lf 16443547845)) (lf 3162411))) (node (node (node (lf 4630683653) (lf 3178857) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128485) (lf 7084360451406527102992) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535523106831) (lf 9372081002112122585152) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958095) (lf 140747421122580) (lf 1958095) (lf 1958095))) (node (node (lf 13624500363) (lf 1134986279256612880) (lf 13624500363) (lf 13624500363)) (node (lf 130854635749518) (lf 1144013269854748700) (lf 130854635749518) (lf 130854635749518)) (node (lf 1630359) (lf 127558315409512) (lf 1630359) (lf 1630359)) (node (lf 16980599019) (lf 1044936279626416164) (lf 16980599019) (lf 16980599019))) (node (node (lf 44533509398537) (lf 1135014319756378152) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362592287) (lf 9371846796239801221150) (lf 4362592287) (lf 4362592287)) (node (lf 193520556818512) (lf 78074452492296) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211529) (lf 129754318340146) (lf 3211529) (lf 3211529))) (node (node (lf 1288081174635470862) (lf 1135017070347386952) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 15503843527) (lf 8265042159511796252716) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 9395634188) (lf 16040911015) (lf 16040911015)) (lf 3359031))) (node (node (node (lf 4764803079) (lf 3342709) (lf 4764803079) (lf 4764803079)) (node (lf 1044936279962468488) (lf 8265042144118633463824) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 53331750412361) (lf 9372081008709192351820) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577896691) (lf 12349341744) (lf 16577896691) (lf 16577896691))) (node (node (lf 81000834017453136398098436) (lf 105557411520540) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16308920467) (lf 1008918473160097820) (lf 16308920467) (lf 16308920467)) (node (lf 614427) (lf 122607895887910) (lf 614427) (lf 614427)) (node (lf 141304224768237) (lf 140748628820006) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 12013723795) (lf 1135001672419401772) (lf 12013723795) (lf 12013723795)) (node (lf 175926223028272) (lf 7527046293573482151976) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990885) (lf 1153011673687425032) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 17181376592) (lf 3178773) (lf 3178773))) (node (node (lf 123708011454609) (lf 1008922877850550356) (lf 123708011454609) (lf 123708011454609)) (node (lf 128106595147973) (lf 7379562419573154644020) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638012073) (lf 1153051256375050252) (lf 15638012073) (lf 15638012073)) (lf 3293509))) (node (node (node (lf 4899020807) (lf 3359103) (lf 4899020807) (lf 4899020807)) (node (lf 26941055131685) (lf 918821190502694940) (lf 26941055131685) (lf 26941055131685)) (node (lf 1990867) (lf 122607895642120) (lf 1990867) (lf 1990867)) (node (lf 7852433461) (lf 13154648132) (lf 7852433461) (lf 7852433461))) (node (node (lf 17043571204103) (lf 138551552344092) (lf 17043571204103) (lf 17043571204103)) (node (lf 134702591025301) (lf 7379454321087469649950) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056347) (lf 1728696) (lf 2056347) (lf 2056347)) (node (lf 141304358953151) (lf 104465013653546) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 116560313360530) (lf 1008913530995081268) (lf 116560313360530) (lf 116560313360530)) (node (lf 581699) (lf 9298023796645367906344) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 107761266884616) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 2097232) (lf 3359007) (lf 3359007))) (node (node (lf 88253503491431971867082756) (lf 864770297587531792) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5167996939) (lf 9298077846437966217268) (lf 5167996939) (lf 5167996939)) (node (lf 68726792478765) (lf 140747018207246) (lf 68726792478765) (lf 68726792478765)) (lf 3457359)))) (node (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 15503532199) (lf 7822176171160722800656) (lf 15503532199) (lf 15503532199)) (node (lf 130306960629957) (lf 8265060184905422045248) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438324303) (lf 738671708118220820) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1138699) (lf 864780748316999696) (lf 1138699) (lf 1138699)) (node (lf 16040419495) (lf 927836086473162780) (lf 16040419495) (lf 16040419495)) (node (lf 1777875) (lf 122606687879206) (lf 1777875) (lf 1777875)) (node (lf 25233883240) (lf 91270471270436) (lf 25233883240) (lf 25233883240))) (node (node (lf 13892837519) (lf 774711505823563816) (lf 13892837519) (lf 13892837519)) (node (lf 16845889715) (lf 9297969747952281223198) (lf 16845889715) (lf 16845889715)) (node (lf 794719) (lf 2097363) (lf 794719) (lf 794719)) (node (lf 3187075) (lf 16375513136) (lf 3187075) (lf 3187075))) (node (node (lf 1269907) (lf 1008911876090257472) (lf 1269907) (lf 1269907)) (node (lf 7822338331541218279556) (lf 8264952087519248678956) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449944167) (lf 738678309214519308) (lf 7449944167) (lf 7449944167)) (lf 3309867))) (node (node (node (lf 11074084997) (lf 3342697) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 8264952072126085890064) (lf 92919941079177) (lf 92919941079177)) (node (lf 100948774286038799349235726) (lf 9298113886230101524552) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960233) (lf 11007164452) (lf 16040960233) (lf 16040960233))) (node (node (lf 24740957888523) (lf 89620801110044) (lf 24740957888523) (lf 24740957888523)) (node (lf 35737416572945) (lf 954868679756480540) (lf 35737416572945) (lf 35737416572945)) (node (lf 14564368585) (lf 17181179999) (lf 14564368585) (lf 14564368585)) (node (lf 2089211) (lf 11006509092) (lf 2089211) (lf 2089211))) (node (node (lf 88520417992841) (lf 864785697394393132) (lf 88520417992841) (lf 88520417992841)) (node (lf 1432213955031851038) (lf 9371864810638310735902) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 1013431976714764448) (lf 1153002877594271752) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178765) (lf 13154844740) (lf 3178765) (lf 3178765))) (node (node (lf 88521357582479) (lf 954875284275494988) (lf 88521357582479) (lf 88521357582479)) (node (lf 1646665) (lf 8265060173910305767468) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 140749837533196) (lf 1908841) (lf 1908841)) (lf 3244351))) (node (node (node (lf 9597689991) (lf 3424633) (lf 9597689991) (lf 9597689991)) (node (lf 10994736873683535806474) (lf 9371864802941729341456) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535388905489) (lf 9371954909019137376334) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880243) (lf 127554087092272) (lf 16577880243) (lf 16577880243))) (node (node (lf 95117487743109) (lf 109964249595932) (lf 95117487743109) (lf 95117487743109)) (node (lf 64324987412517) (lf 1008919572671741980) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810643) (lf 14966669354) (lf 1810643) (lf 1810643)) (node (lf 141304224653533) (lf 140749837746214) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1946329107) (lf 878307492533633076) (lf 1946329107) (lf 1946329107)) (node (lf 21475369008) (lf 9297933724652820332584) (lf 21475369008) (lf 21475369008)) (node (lf 1990887) (lf 8560036922513145774088) (lf 1990887) (lf 1990887)) (node (lf 3375385) (lf 130854635290686) (lf 3375385) (lf 3375385))) (node (node (lf 1008911880453079184) (lf 1144030862041055299) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 119310502109321) (lf 8265006135112823734324) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960491) (lf 10738581518) (lf 7449960491) (lf 7449960491)) (lf 3342663))) (node (node (node (lf 4899086345) (lf 3473791) (lf 4899086345) (lf 4899086345)) (node (lf 59926403964965) (lf 1134993975837704220) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544308438262509879364) (lf 140752454746120) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104664576181) (lf 15973220462) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9961593089371192508422) (lf 774708756708950046) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1098979476296319124) (lf 9297915704756752678942) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510321741) (lf 127557510299752) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099733975230) (lf 129753781469226) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10671546503) (lf 1144013272338382900) (lf 10671546503) (lf 10671546503)) (node (lf 1613893) (lf 7822320299542938452008) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 130851011411976) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 134156257230956) (lf 3490079) (lf 3490079))) (node (node (lf 88255274414894044026257412) (lf 954842291477118992) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15772278987) (lf 9298086853637220974644) (lf 15772278987) (lf 15772278987)) (node (lf 15906726093) (lf 140749837549582) (lf 15906726093) (lf 15906726093)) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p43901 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd0c08881caa2831c5c8a051458a5a0d447d251438e12450628a8540a27f11dc27c513d8d5242f283ac15d02ca41d45ad513b82c606a289cc07f030544de2c78210a26714b489951358d52446e88d81b4896312c425c913386863e92898c87910ee430a897c5030a6944b608881e0a257425c578512988e641d286cd0d90a691e063e68780a24f144c29f5125860e1ee643087b8a247140c29a9121830a447e411911d90c21d8a86ac87921a9446e7d790bca23321b443586cea22f145488ac6b90dcd444e24e875f10f22032888c7c30f9221e44148777104e06d42658534a21f424c0da510d867242e685c90c2a11f423c43b43578f860d5a885c52d2215442619c9108a2170d347d251098a4643a628190e8a20f18cc22351058a560d2c0e484f70dfd1aee35e86bb0ae1440e02181732203006407750ff88ee1aec33150fd8a561afc1a88704a1f7044c22450f988e6145c24b50f788e6125a87ac38b092543ce05d81aaa1e306ac877c0bb028543b62398492a1d720a441350e9a1a614d2873c1a921cb42743b050e39f620612870c52b06a618d4381409d876a12ea04dc09b0012027286fc5150dcd43760b290a588d6429286dc6270c5a15c286cc81f10f21ddc0da50d58a46435286bc535103e21e486ac8770de542be23590ae8f7b1f343de50d386b2209c41487c8a1a3207c867c87910ed433643c88772179432e09281a6a1931ae4863c51b0c1a1ba2862c6a92187148c19c86f2a18306742968fa5065a05f416c50bf903e3e8285ec523067a1bca85dc33b215542e643b88790f860d6285bc33b0a0242aa85ac3b107d942ce436886aa163202441488730d9934a6063807f1a511f8e401886d0fc520164308804a15f120c0c290ad900621b43b050ab8a461aa4846886b10da21ec37950a9869e1bfa853c77710f2207c29a50a589062014430876f0351428e36685351fa73f4c43550a18cca1b3284fc8290efd4276436876ca1371a8484cc8271052218a84bc337212b3ea4849c35921231ddc847c8790f85423635486cca01f149c80741fb807207ea845c517071612523c6c0830f1a219c39a50898b7616e425d406f83da16ec0375087808603ba842c2690ae1420e431908190521d9a83fc0ab01cd1e663cc88690f4a0b1a7f5c58d1fd6176283ec78510d241ee3d282c4a0630b04078d0310f0903b6076800b01e11bde2d6865f0dee1a6a83cc5970d1941de2ef825e9fe7128c2528ff284bf029412f50758a22125a839c375081a0e22838c4f91f36106c077506fa0361e0a836c1f105d6196c16c47d7903a1f5a835c0ef20d3107421284f8a0cf0ecc1f6506582aa418e0218172a0c3106c27c505f876a008a82ec37508fa0e1a82bc0a520ad416e3c2903105853e660f88f98a0b3028409380cea0af078c13b825aa0ab12fc25d4fe38c0215c2037c06f0449215e0258fe28e631cc442b50538f4e20ee42c883aa0a306840cf8022a09f0d04194474190d21d02826c79b0e4a403238ec71d000d412e09382c0a093067c19650478f1a219c3d182c08e431c840035045808a108c077504390b22112820d02705910e961bc8423074940fe1ba858308fa0e223acc75910b21d0a81ec4bf092d40ee20f841909f11eb643387ac8ed30624399c7330ed140e6279842c8dcb1b9427186eca06f0de41d2485580de12ea3eac375071219ec3ea884d10a940d68188842a0671d04818c8690f4921263988848a05f219c3c6479183d601342cd82148e4b1c943c8502d8aa21cc441a47978bba097238fc7970e3e1e8c161502b8bc6179427c50298586409e3c688670f4540963d182c4a047196c346502183d6196c2cc8217001a0b623d9c8690f311ca639487b2a03f406c39f501d86f201342cd83a08ebb0de4026859b07451cb6396875ca037219c3cb47af8f1e10c643487ae885710c4270842aa0330ff42164745903a1d1280bc743202b21643e9501383d601342cd82128f0f21643c350118bf61e5c4338840a01f144425e853ea01b079c02c821aa01721e43bb50098b261b8a803c49d0ef6218440850058cb60bbc348500385d60c4a800c0550b46086a7ffc0b709f13ff632d858b0d153fee31785709ff3128424f80af016613e27fbc35d1feb217c43087c69fe7149c29d86fd09e6111a3f2c8510fc93fc629384c10a7d3fbe2938473097a12ea6aac231045235527e6c5271f993fb62948fc49fd70f741eb84ba8cbb12ec27c865d0ae21af434d4fe986623f9e36186c10ae13f967d581cf07df066c01143e987de128c1f44fe386f212442cb83a48bd717ac2f484f89fc320847efc86d10053f7628484811fb7069c7ecc8051faf21843b74fd58eda3f4e43688209fa30fcc2084fcf8a520ec47e6c3f908913f2e13282b49f931ae47e3c265065d3f161d8844c9f870ec429384489f831afc3804fbf8a2214545a34fbd8a4e144c29e4fbb8d721baa7dcc3f9084d3ede152832e9f6b14940db8fb383123ec63bb88790ebd3ebe3bf882911013eb61e6838508d20cae3e888690ff10ca619584f706513eae0be8199039d180e30186130ae13ea6292818f1f453e9e30286150ae13e960ce81c89f470cdc0da44c588d613142414fa18a3e13f429a4f9f89fe11842084f9d89fe147c23085309f3702a405684f89f33055416c4f9783c607ea7cac04301d1) (q (ReplayFast.packedGroup 6 0x28d404d8a2b067202046c151c38a2a149c7d284a70e2615028e0c03b01cd46f68de877ea37f1c4c50a51bd8d7246f443188290ece469a8dec5150d42199438986e6a377199437351b98a56454a8dbc4d9099206a28dad11d0f8d46ce235816b0cee142424150f588e643d28d8c473211546be8d1835ea35b0ce41ac50e98a3e43a28a9c70722a546a628d860d0dc546768ce91a9161e147c48088ff0a561ae41a7912f104e20a443186a10cca1c1c38086ff0dca189c3038b52a3571f1c1af51a986a214ac35c91a109721c1c37f51a7830a06240ae816302ca02045cc8bab174a40f623985190d0e40f28d2c82910c61a928d0c19d225b14b48968fa48f6f2d7440f43578f6e21e41ab519f8a361ba28cec6b90efe467c5e98b13033a0d34196851f225e207c43c87b7104e20a443182cd104621843b1919ca33f1dfc291919f23424694587912f104e208c41488610f92218c3b186a10d4a19940ee835f0efe08ec11b8e67195a38fc0c5831920260bcc173816522d6126c58651a58d72067419682cd06721dfc18387b710f21f0c42d875f06ba468e352823b0311468619a877f0a460d34587912f103e209c43c88290f6e1f24431835d0d4a08c4185519f8a461ae45d68b05033a44bc40f882710460d3443c882910c20cb43db88630ec60b348cec6a523370c241198188a333183428d86eaa32f047c5d4510f8a4a443a8cad08d23271a848b9d17310d5464628781632276463e8728184a237148c88d518d82c619c48bb4fd78a1a031c3b18fd7034d462e2879158a3132d84350516788d605948b351878d021a242b8518582e205bc01151838a321baa8c0c0c7034d45fe38a836aa2fb0fe427c517b8d0619f42b851799f4219dc84d50d78a3e140435490d6a2ef0614841d0830d4145d63b581aaa2e721b442e51718ee620a4439516f8a120594857516d8ce21b328afc52b0e16457a8b5c4e309ca0cb28b4c46b22cf19bc2415165821a052a8b1c50f0cde4372848c1b521220d72847d08f06b545860ae81a8a14703cc8774e698a4e1c642a14b619fbe21725afc51f0a02428a5aec8790f6d2d6e31c8b5296b3433c42d4b558752203643c880d09392d4e34b86990ae12bc626c90bc950719943504a158a4e130429e47cb8f9a1f2a490c87f0fef21443fb491f8c1a10b23bfca831cd22d4c5aa8af1031e247c50a892116ba2d843bf8b5916be12f42878b5b22b3059483ac66f215d2d86388871716c244d45af4b5992422d74293818f0a4a1dfc5af9075226a21845b0877b036a06cc19a80f916b218f47e0477f8a2a1dfc5b086b322b2456e0c287671052218c5abc6a116a3199488a477f831e149419e81b50eee1dfc43c88290ebe22040c290bd0d4e4562490c18f0a4a140c29a881f10f21ddc0da81b3066a0cf407c8b6116b214ac31e870f1f81247e5aa8af1031e149448f892103ae2d742818535103e209c411912310f220a4430815d02c605943bb87b710c61d8c5a88b5b036a06cc3508189066a0cf4079866500e62d8429586bf16ae12948ad4b578d7e14ac239849709321394809832d065e0c0c16682d105a609c4137836706123f0437f82190c7612e425a857100e20e6e1cd802296ab07440ea8a1516ba147c28185351042209c411912310da20a4430815d02ca1db43f488630ec62d6c350818908e6199403f8b55097e422c24c8b5706fe031c7cfcf9f09ae06aa8afc6b30dfd457603f8188a2b3058c0b28b5116b644ae34385190dcd2d4e734912b16a628548ac8b5d0a7613045aa809b062e01fc6b951598a5e07825a9ce6922562a0c5a9915915e2074c18b8b5d0a3e44bc891881f104e208c0b28879105221845ad880d10c61d8c25f86a503122d541e483d119f61272895cb53150644ac5a98a8322ba2d7418b915f16be458483a88610f8e0d6419c870d16c141d642f87630d420614332866f20ea11cc5ad516196a614b41a68f4d06722d8435f9152a2bf1c4c5a9852d0d720d347a6833922a62d828aec52d16a639a4541851f0a5e44248978b61104e20a43e48359066a067431a90fd097244b689681cea2a718d43804e69950639a4578915322b22d4c8ae8b5d097a2d6c0b28509215e19943378b5f0a2a1c5c88a515da2b22d4c25284a1031e14942818535103e21e43bb81b5066a0cf45b086bf22b71c3c37f51598a4a3ea43bb88790ebe207c8978b5d097a2d6c8abc1650309454e541818f212e2d4c8a98b5d0a4e45045af913516c21c442a2515581da031c6d551358a4a0cf489a51539506425c5a9818f0a4a140c29a881f10f21ddc0da8335067a2d84387836ca2a319c4350514f868a0db22a2c5270a8939a65418e69094e453c5ae84c1097a2d545ad846b0a1205940c2876110da200c2409133030a1d9c41488630ebe21e44068317195212741e186a4a29f129c8998b532212453a734ca831cd2453e5b0914da28a12e48a5c63521f939a6734914d16ba453c43c87b710ee452c19a871906d9453e3af885b226612b435081850cca41d28a6c5230a5a247c49085030a6a207c413882310f220a443087b710ee218c3b1914b066a067489981cb095a05fc0be8111022e448c3508189142a008c0ae81650cca01fc5ad8b55072612628a5c5230de61a9c0ce8343065a452616683069cd32d4c19c8317069a39a28a3c52d033a) (ReplayFast.packedGroup 6 0x203e430880e8fd3218442f47c190da1fa23dac86d0f691cbe3e0872e905b1f04427481d8f8220fa3ffc7c10ffd1f663e087d88fbb20743ee47fd903a1ff23a7c81d0e9d1cee40e873a8eb721343ad481790ce205a1d7c867075d1c76433871c9037219c425474990ce1d222a8c8310aa1205e4168550902b20cc2a84813905e154226dc81b09b51276409849c9023205c24e480f902212723efc81509391f6e407849c875f1f6c1d747dd8fba0eba397c7df075d001e39780068e4f1c9c00347238e46001a299c51f0a6547e6175865b02ae0b6287ac4bf0a2e43d237ac5230de93e8e2928fa2a3731c4c90451758d6646e2734c1d71cd1450e2959142a283149c8a0503f806e40fa83bc1e720ed40162cc9004a0430bbc8104fc18a563f0210bc1eb042d08560f58214873b0de41ce43a386f20e8a331c4770cc5056e23c815a842307ac108421383d6084a107c1eb041d08960f682248a83149c2a0453f8a4e14fa24dc473093512562398494893311cc24c440386fa100a1cfc379073d0e861bc83a0889314a422443bd86f60ef2225c5290895111e2948446889b14a4226444f8a52113a382c52b0e091bf629586fc8e0314ac38042d983e20b620e6c52d0399071e29681c69f4b14b47d241c98a5a07220e5c52d03951bfe29586fe8e0714ac38151598982200a87fc69721fd454e2608fbc9f5714b47d5512f822a3f32893c0410125073e29681cea11706cc26b843e8a63147c0c4911f0a61410e3b48fa09c3f0fe421647698ed220aa665cb590d412d8601d8092928314048ca493d8d0619f486d48798bfa2d4a41ac5ad0bb11bb630386850dd9209e1718eb0903301cc1bf83e6901344d45d847778eee21e48ba48038a4e449a3e9c5fb20861f4a3f7c18f22691b1e43988290fdd171e40488728b87063c0d4453d8d52143c36640cba2a62ebc287877f019614f45d584bd097e2eb45d285358a3e47e429a453da2ce200c436882109262e942608bad092f147c89744938b92125a065c0cb09261c348a98baf0a1e14f450a851122b22eaa29ec0cb09261c343bf852b22a62ebc5d285c9092e2eac288853c892f19bc8b381a396c21a8a065cbad244607840ee877f22a62ebc28f912f104e20a443191c9174a2084436880322ce2eac23987e9103e21e440c893d128248842e185c70d4219943388667244e125c24c84e106fe404c87d8ba92116147c28783f308a6104420780cb0d8e17d42a888350f821e2c0ff8ccb1c3e068c26d52278a3e0574891410b820a042c011508ba1162e9a911d153175e147c897882110da200c8b38bab104e20a4431849322460574239877f23922e948458ba70d42199424b852b09c2441c5d48453062e39aa910c51f234a44ba8b3c50f22cd21de28f853490d7147c84d85348927454c5d7877f1762148c8c58bab092612f425f8bad174a47e489744939762124c9114767a1ce062a249d153175e1dfc8c58bab0a2211cc2878493145201f49128ba50ece1a84332849721ea05745d3818b018e1d843b6c86d0eda06ba3b3c4730d52143c42e886310da20a443587670316057491044938efe454c5d7918b1756403c28884730d52148c28781d3160a063c88d8335244a2e948ca86650926125c87a839102ba06143af876710f220a43bb887710c606cc37886a501e618742df82b50c9609c430d5225810217248f1d1e30311488e5d89153175e1aa42918bad0e3644bc40f882710f220a443b88630de21a948f5c61d23d548868508496a43f0fe42898426a43b13d42f852178d52143c3389216a4371aa428792198cde485e350885d242b21b443586cc836b14940da521388ae0f52908c82710521f241af513783d644da907c15d21ed483635b86b50ae1482e27284f70dd5481e30392068f9b1f1c1ac47758f9a1dd28dfc515237d482628a8542a40f17f42b85205831e4742901c6371f894806088814aa3971acc8e550a98e0e1acc85451ff8d660d4c8dc51fd8cfe1a1486d51fb8d4a435442d51f18a5618d48f850a98a5642a23d8c8590f6147e62e491a4a3ef031c69951f58c1a1b928e7d1cf1451150e29381d30a8546968d28826a1f714b41d890faa3e702ec20951f186a61c028f7c7f30fc13f162968fc4a3db03840114fc5823e3f12240c46b090147ae2df864ea357031c1f984128ec746ac3b151e982c614248f3c677215d469e293853ca2a7454c84b91a6a123149484851e5a13a1f128dec5e116a5469e8de91a6a3c746943b343d587520f528f0c8790eee47428c0c50d2301429628490a4a3bf07ac17e50a78a06063c29290a71f4547760b581a8a3770bf48dd82fea34f454c84b91a68e57001c40e872aa3ab1ae48ea51db8a06063c86cc52521b1476680983e8a3af02ec0a351d5869e46e28e9c07d03114746292833d0369473e5d380ed018e11846d451cd904221b43b681aaa3970cd48dc51a7975a140c8a985250efe14d441188610ec6469a8e4c5c90d4946ee0248212a20f0ec4883519d8fca1d928a9d19d0e26454a8d5c8612355454e8ce915323761dfa404c829101146ee28a85270d722854583853d010212f4586846b0a1205940c5876110da200c8dd8482a38f149c2a147f390f21fca8a9d1bd0d720d348e181d30e26454c18b877f0a2a285404d91c580fa35ca8a9c5150a4e1dfc3899153142a))) (q (ReplayFast.packedGroup 6 0x43ec7c8529d8d521bc294dc32709f142f666590bca53306740e75197807a02527fdc52303061d7c867880d0752465c7fd5297803205ca94ac03b08514a4e2af868a8feb1dec3fa8866a107420c0c4527f867a49fc85e52918d2a0782947c0130129483e332920e888b17ac2228402a51b0d340e7528587024a12933c3fd085144ee1d4843ea223204c41c50fb80820e7a852c4a7039d20261fd84f88d2b43ec404926f214a2e9c34a80cb101243ec8078bab175e43745d2845117522a648b3880120164a340a580732495437604885d7029a052c1f48047160b029c0774809a14a2e9c87d81d3160a2a6428688090a2a46fc3898ba5234e12f45d58165222244ea404d0fb03a62c1454c818f175e202428890dca14b43ec28990a5201e471c5d587130e1a2ebc5d885070cde499c35488011fbe2014867885d10de4a26378869d0d924a0630e85bf0be6192a93fc881213e06da93ed27f1001499e8b38a98a14b43ec28980cb127e250c0e98b051532063c4048baf0c1a1c4c32891a70baa173c25e920d17561b8c0b286652149202687d818f1012469c25e90dd9756459c9258fdb100201cc80590dd0365461e08a844a9fb7143c0b28fdb22cd43ee34a80cb175a461c5d3845d08a62e945d4809121f604540a550fb8d2a2eb48c38ba708ba2e9406580910bae0fa42298ba903ba43ec0898401028e011c0775187975a1a549338ba508ae2ea41fc928915324a040399187175e183428d842d02764a1a8c3c50307f224fc4a1927d10ee05740b28163103e2eac5cc900b251a112422584a3076e18a48c390f8a51b03cc0898b052517063c0d952818a06052c079811325022c12944c695175a499c5d2845717520fe40ee8113250f18dc225526781962eb404885d707d20dfc1c58bab09fa3e844108fdf24ce1202942c4fd0cde3e847f0847ea507140c940c877031e207c93fd00b036549f6280927d01e6044c582818f03063ec40d9527d889618743198bb10d5221dc40f927ba19e1bc293ccfdf104221da93bc7ed100d49d64108532a4e705f401152718d521bca92cd1b70d9948ce40783c50901390e03981829c2f1a1c24d47318b2e0e8234ac731019648cc92c900f1cd6390c70b869524df145438991c6a4d30fe42235259a4d21cc4919900f1cd6385c54c869524b246e4582469597562ebc3378e9105ee1a3e34a85570d1d49b6337926b8a0e42ba934c7312466403c5d5926782ca2a62931c46b0cde141c350885b10ba20347ef83c508fd48ce5d6926724c648cc0c55267a4c61cc40658e438246089c7358d47049e09240488e8d1c8639745d285c5006a40c47cb5265a23a0612931c0730e62498c9008b04a4c71cc40398bad153248b40c7881f2016052c930c0f30365497e2bd8f96a4b705f40ad47e38fc60f4a929c49b203a0c0a891c50d02ca455c1c09122a4131cac40a4731a4b62a64398920924a6074c582925d831e14240b28766a4b72eb454c85030a621cc69048a990e62074c5829259a222494e5d59245897a1c4c6aa511180e614240b29157031e4442398c0cb2412494c5d58a99175a48b4411911d0fd2207c281851f00e61b140918227030a05740b192450e622e9292bc3c910191cc635086a50aee0f24406846f19da19ec16587310f55495625f90f6a4a72a645d69251a45a493e411911d22ad49362eb83e8a49705948b39247a15a060a904cbaf1532462c5d5924724122a645d7850f0a622eb2924c0ab01dd48265d78a9923162eac90492478a22074c25e91a7160a20260c7870d101144463af876120164274888520981962a645d7850f00e6462c5d58bad245a208c88e81dd030a05749228ba5241202ec91688230fd2208484e881f0a3e143c35283c9101a134c0d5524590421f0440f87f3097e175c85a91b107da0fa45d48ba7074e0dfc1f9843f21ba1042921c6650935490638e8756a47f19bc350523da466062291dd02d0f5548e6026859b042d48ce88e9232a46f1acc37f52358b9e0952919c8230a6d48c635986fc927b24f437e522f87e610f2916c5030a6548ae87690f702e20e82914c04b0741488e10b8258a4430fe422452098222051a89dc3810306448e8568480a22306cc0d390dd81e6475a845c58d073941ce3c4874501ad4116430864e8197032c54c500187620f923b6c15d0ed93fee1d383a90de22ea430e844c9fcb00f402084949fbb019425d4fad8cca057424c4d558a22469a436c5f30d9d21a633285f30d911f9e207843d0fe61f9a433c521211521862f08ffa90bf0dd47d648598a3e448a428c51f2221213e28490dc8fab160c3ea484d85224112425c52d1fc9210e2358fdc907f143c89d41fb8b0e07ea12fc1e504bd20ce2bf9072906308bc6aa4829846640023cbc1e70f2d14de28f8536859f07a4167421b83ca086a12dc1e704b509860f3826084bb079c12e426383ce098a1c2c37507090e1e1ba838687070dd41c1438986ea0e22242c46b090907e60f181f883ff078c0ff443f8a4210fa241c46b090511fe235847e8de7148c37941b38a4a06ca0dbc525036d1bc629186f0887b148421e44418a4211020fec1e303f907de0f181f68fbf20a43ef477390521dca391c8590e451ce642c8738902721a4409472190d21c823e8c8690fa11e164348784905f21a442147ed90a21fb23aac8510ea9) (q (ReplayFast.packedGroup 6 0x46f63598345237a44529bdd135179d4ace0058094a197063c0b285092566120c400880b20161dd486581b2a4fb063c0b2850921ce455a7d8d1571f624812925c18f1fb6459c925812524f902f60b18858800f031c05e83850fb2001a9bcc04501cd4dde0588022a6eb493c7d053738b121b929b8c11f089d4da68168075000d42fe0c79135067a476c5e84b51819642fc0eb81d513e629bc550846b26d246fc54d807f0a2a1c642928b51031216fc3af880d26df0ea454f936d8c6e193a9b4c71926d22a929b5c71926994da63378a6f26a22a9c35490bca64318d4380531389c2469a85fc0cb26422a8c55090bf262629bc38a83431f42208c4a1911d152e4cd41b550bf95422a8c27e81b103b6048c85f86b30e2a2334464834522be1c0434b887921b61b9434286651ff62a5a9b3c461261d4cd6187933503114d965cc881ea6c72d743af5361808240da9afc37d09f14d763378b5ea6b7166434553598cde42f29abc30f04ad4d561e186a2a6a71c3c9a8c345269f18d47e0534d86820daa9a5c4fd0a654d26319844696a30624840886316a21a8a7d7cfaf0de94d1e3379082a68b12e40e753438d761bf28f0c169030a42bc3af84cb23c14d063dd87b9213e4cfe43e8af0a67b165499dc045042d1cbe3978006a66f087412850bf95424cdc85f509ba1363e828dec6e90b22457c8de8700a67316443485337a19e402c9898af1154d4c869908aa0a66b01f43bf5321a6422a92999d3170efd4cc635f832ca65f405c1c2532d8bda15c2995c271065d4ca60d881daa64f03e409c532581f206ca98bc823223a207c5ae8185031205740399316a64740541c2532195464c7e7d0931d90464c6e3f4923ea63316c40048224a62f0bfc12b9315859a0864184531393e607445375311846a3c42987c07d0a614c363ec878aa6173c9423e8e24a613164c1d05307831e06d2982c3bd09754c0e0b58e32882f11fc93b8416a60314147e8927708fd068e0d1847ea5ff068c24147df8fbe218a97ed13d25f7203c43e52f9877204747e652f78ce23e1297ac55f0d194bce2cb839ca5e3175c1f652ef8a064bba7eacfd510ed4bbe43192eda1d621da975c6590d194ba6306860707414b9e05380e6a5cb18d4971c6bf0e094b8625a83eca5bf0ec422352dd8fd21a8292cd09d2166496296dc4d508254b667db81ce90f3181c43c52d78c1a194296ac047073d4b4e27a842ca45f0ea49175279a4f2120a968c3a30b2610b2967c1cf259b045c08d8022a59718348e752c987f24a1a433c3a910cd473e3328fba976318345d7c51b1f752eae35492149753172434e4ba78c6e11325d2c59b206d2a6617d8ffd06051a561bf83ea8197032c5d3869524de2eba34acba701961a548078baa9453018c129469595321a545148ba9174a2eb603f924a97532e9c54c80cb09821514386921b17612e9e5d6869514522a645d3922d104644745d4915d17492ea65d68a990d2a2e9c0658ba9239d494625a844e97532a645d6922d10461fa45d48bab150643d25d4cbad1532032c34a8a2925924944231845b239e2e945d48fcf8c1a146c7e783f9085a109c053838f01cd49469288a98a5932a640b28bad0a062ebc5d3922d10423f7c8b452c789e61baa962c37f08214b0e30e86f0a583011c1d052bf8cc23e6295ec5c70d914aee29187df11021bc25d3c6951452118c230845b174a2e9c5d492b987620fe4490c637088d10f621e89210de14ade05380eaa56b12e40e452b3a48e120a958c15d09294abe2f98648a55b010404a52ab88264aa63f68770a54f017c04a486781f2219a952c095254700540b9529f8d7e1bfa948c7f70ef90276033809c9ff705a4857493fa41a13e2065c69514524a4406591bf0e2612745d58ffb174e2a640768165018e24fa7fdc6952522032c28a8713093a2eac51491bf174a01fc3068a990a1205943714d9b808200ec21546e3831242bc3b086651fbe1b8c24084f306fe109a6aac04301cd34c61fd8426991709bc1974b99a016433c578caf123a1250e33b816922ed24fe5d58ba70d2a28a45d2807f08be0e046988d9b1b9e00f41cf449d897a3552065c69515324a445d781d9127e2e9c07689431762032c288921b1755032e5d7929115321a540ec893f174e03b44a18bb10d5228a406380cb174a01fc22f921b253e322c5d5853b1ff6483c84140cb974e250c5d88523019613042eb921b093a2eaa3b6c3ff0c52111a21dc43b0271127634a8a29018e143c24e80732106062433287610eda43da24ec3ed07d20e9c1d8837f175211546458fd10fda12724a1c6951452031c293870d12863754270845f08aa2e948838ba8927f144c54c893f12862ec490d8bab097a2e9434a8a2900fe1aa45cc845917520fe40c4875f219e1bc430e811f08952e6634a8a29174a01fc54c921b1756420c3548695145201fc33290ed06fe06243af8765219e1f9437883d30c3a0e9c1d492691751250e386918b234e12f45d5493f8a2610140658227127e250c1df84c10bae28543868bb125462eac8d890f507160f941da83b3254a485c5cc52a58d121a048c2857107fa17fc21352a38d52143c337916710023f7c40290cf10ba21bc378869d0d92167c2ed85750b964a862fd882f10714a26354880f0fbe21f4437886325114a7e5d38ba5234e362425e8bab0702) (ReplayFast.packedGroup 6 0xa940e751d198b64ffc53d86b923a24eec57451d1867a4d0418382cd065a06348e884c50ef60b8496e53ffa7d625349ff54018a0221aa9ffcc5b15cd4ff60cc817d039149e627e9278a7f74c341c2525b8332496a9fcc17d22654fb635091730da54fae62d83c512862b929ddc34522e9030e1328296800f030c0034c5ba776316c1b393eaa7b7202c3999156a367172c041915b8e7620f2712c03b01d111061f9844098b74eec0b18e32878b4eec18793e106c20d9c0ea8e25078a316c8d9851502c6456a8d9c68f2365478633b8e30a36742fc0b187611fbe46cc9ed8b4698b7075c0c791e127da42fc8c8875f0ec2402c7ef81b32366298c07c8fc10c7a316a9fac66522ed4cd630786e8a3c3063c0eb8355217e058c8c884c50ec20cf484e8fdf2366319c5328515222a1ae437485910d22196c19482650dc603140d243c59c4a0c3c9f0836106ce075499a83c523c21b14338868f1f1e49ac5744f8f867a3e3a1e2ca7b150219dc0b48523215e0f142828a7522a629da8f0d1e10cca19dc88b8ae6a3c314949fa8515222a4fe40b491e1215e0f142828ad122a62b6a9fcc51515d21ae437485910d22196c196818d23a24b743bd53f595de478457353359c4a0c3c9f0836106ce07549f6868f25ee29fc57385250cee05a485783c50a0a2b3c8a98ad8a4d705a49354e25861e4f841b0836703ae07547128a7113ea4fd499a53f784ca0ca29fac61d0c6a2adc19e8faf036e03e431b8aaea7e713049785335a66a3f0455b53ef8d720cb299ac33d26820c2c1838219059a0adc8b580f3142a06dc555877b00fe4cd29e2c4f30e01389618793e106c20d9c0ea8e251636075c51e93ef0ef242740c7877b223a45745f4915327894fb628a93eca7e3067c16c53ef831e48140d98c0701f23f0431e8bfa9c4b0594284830f27c20d9c0ea8185215e1d7c3b086650cde402c84e8e25222e2c7a712c30f27764f841b0836703ae063c0d981a71c4a2904902851527da290a712c1271c494fb68af86b30d2e4ce637393390dd14fae0b18e12a7d3198416c527382fe49ca9f3c11103954f960b293e3831e13129f0c71927bf0d041b651058e2244129eec6b30dcd4f6e3388e30a7af0d1c08881cca20b4f5c2a084a5094e44129ecc7df0d494f5e27284e306964ad41a586fea7ab14845aa53d38cde46229e8c6350c914f3e0958e62a79b144c8e353cb81e602ec3bbc77703654f2628786a90de21874436c86d0c914f1e30786e4a78b2fcc9e1c0c70a1a06aa9e0c4c10a894efe08f81caa313462423f53bd880613e220bc5050702105a9ddc30f02ed4ee62fc86ce928319c44a053b78ce219bc60153b3a7664ee49db8ef2a77309dc1418db2a76f09f46db53b39d524ecc75253b584ee0a1477f427f84fe3c6a9d9c2791b594ec60a88180a75f157c34853ad80924d562cc8216878b11ac1e2880110163f7c406873310ba061c1e486a2a1c7183c14a44c5a1c606d2242c07f0a610f1623584c5090a0f140c3875f0e6620344329354878b0f141e7880d10b61a8a2d7c4c910ed16b62d785ad09754eae3e08412a6e7162c9b953a983ce09dc0fd53a79f0a3cec16f8ec6a71f4e3c7405381a70214ca9d2c5950522085a9d1d1211f394e7e9cf8b46a7430cf4603539f867a319a9ced11f10ed4e6e1b18e82a3cf14148f35399870212029cbc67714814e5635486712179332e33886a919961bca9c9c6a121334264299530187024c029c8c0a504b54e3e73282df1c7d4e3626584c922354e2e1a08fc6a6f7099414953618f7a220a892c3cf1d1541d6892887c8f671ecc3d240c182da03043954b518a063f522e1c5030b85214619b885106b1253628088618ce221aa371c0cb16a21b8c430907503ae28bc8df8bb500fe0754586894d179e3ece7d99204a66b44740c45075a0ea2f32999d36107c941d60ea8b0d031e1c649bd934d06c24d3a430cbcb10c22c340e8933320ea074499a80bd17394cd6517850310ee1ae441190c7223a2ef407693352713031c6df53878dfe1c0434b887921b64e1634286e4a70721242fd5075979a28bc5e5850310ee46344118b9d223a4cd483a533383a228bc28183670e1e1c5443b8bcf179a485c5ce9075904644743f486a50d42474c2df8665266521865e5907510c22f348ea8bcf23530cf48ed4861831e44d45e7886123b542fe0b18184a0eb1c3c38a90bf179d218619a934e8dc7032c43081d516a241d48df85150e3205940ea81d70a1246a47d88a07160e01fc8918b090c1a1b8a8d4d1bf0e3205940ea850924fa2c4c58386b3215e448c33291a9161141d60659075270542c68b386a90cde42c283ac1650a123ec483a53838e324e0a83ad07516214e0e0b28509215e19bc9a88bd4a703435440f537d85d60daa7f0cfe1236521869be938116a221849c1417b8a361834213417782f600340bb48618a460594284846b01964dd44a9895122ae42bc3af87610cca19dc805880d213a1f045cf9205074e2c3c37281d10be618343038a31177e031c0d3818d09ae104c22a86b9222a0d0c1968bc509c20b4c4308446a7072d449be938101960594284937512a625445e991570d6642bc3af866516ba1b94303887922be1bf419a90db060e0b3487f538181961c549be537f8cde1b329becb5102ca49b442c8bd0929b1c5c28a894d129e)))) (q (q (ReplayFast.packedGroup 6 0x12c0b9541186da129c899917ba2f62c7274bc4e309ca0cba4b4c30f1d2e0d041d7897312ee28fc4b48b1d06ce45ee8bd870f18154bc61328294a2f70cf473a4e97861e0ebc4b98977068228fc4b48b1d1d2e1d7c805917b181214645599205237a302a4b4c1d112d145ee1a0830f269e302c1a0830f12ee25cc1d7941303a22acc3f78b1c9f5f0cf47d792049d2f0c3c0c48073030a057451f834112ee25cc1d79411282a302c74b862b0c6218dc5fe92f1283645ec60452f1874e0ea45f584bf25e145ee28c917aa8371aa495d84d3197a44d4a0d517ba2f6445274bc30f075e25cc4bb8341030a0574a0a8e9718153e3610f85bc9d2f3e3474b833d2837074458e54198d522d663508b590de1505e90692eaa82b18d4a0a5411861e06140ae834112ee25cc1d7861d2822302ca0ac7030e02129434c84e3092a43dc2cb86baa8273a1419e8b1d12d325a40855411861e062451f8341044e0db40e88ab3163a0cf451f835503a22c74902877b0f720c2c02a85a7043640bc78987a30591503e00480e88273031c22f813898f714841d4807f22ba31ec889540d896e05fc224940b8802008aa04c44d089612dc27a81cea80b12fc8d853ff8bca100a9ebc4bf07d925a61a3811127ae072c4b484a709ca4e96021804709294afe042810d0285042e9fe810a97f74834374493d8d6621e449e4b5b865e4afc194496d8b1209524b5c21d055d042e08583efa7fa07340e5817f07dd25a69fe93d7022205fc0e581430336022c011466b820e043401143c58116021401143c1808a4e921d7c66b078a0c3c1d78c03078230248c58ab28e5b1bfc5ad8700890b118c2424639a4720952316c2cf10520c221fac4cf07e60fd4406881500ae1f721d7d3ff0c5a208c3f486a1075e1a92316c66b061e0f0460284718a0221da1d7c5bf061e19ac9ff83c1180a14044b5896f044e199c336847117d20ebc5f988770c72208c603911d0e1e0624328864f00e61784304862d07d22d4c35d84230dfe0d8439643af8cd60c3c1e08c050a02089c43b881f1046402c88e818900e60ebc31c8c070e1e1cb44b48a3d1b9a031c558496983a2051c5588b1b01e64a2a396c0731cc636ac098814d147918e62808877103e433c5f4896d12d244f435486f11636167c2e59203106e2fec30f8816875f0c3c3358be9080a0f04602850110ee208c88e8185031200a4039881f219e16fca0483af06c61c3c603913d1636067489981cb0c720444a0243af817621dc41087c1103e10145f485bf12da147c1138cbd0e5a203451e85a100ae11842e5883710720ebc3e883871fa15026335830f00e610145f483670e5a0fa4a02c0ed008e40dc07485930b3602ac14a472da3a2011c81b85930ca111c6335830f07824ffc60285012809030622e85010a3e14c40c28029079201dc1e7880d099e11c4208840f0bea205439680c0a80b147c43b881f104644740c483c907a22034692836719654ffe7d088230fd248fc1e0866b061e4dd455a53eb8122052a9edc5cb103a1e2a9cdc1d127ad4bbe0ed92d98e2a4f7a93ac1d123eb0d0c1b651ab8f8249d246ac5d70c9d0f0633583c5061e0f04559866b061e0f141e091ab11aa2c728d5c66b061e0f141e08c0327ca0cf49dd8c0a91ab1c541e2866b061e0f0460181650a1211ac46a92d923fe302c291880d25de28fc8ab90af0ec219943e091f517d6480c5fe86e50be618345fa8455235547d61e2866b061e0f0460181650a1242bc3328715224647d45fa52ef874e0d1c8e881d102222fac0e583a909ea11245fe52d98ebe455a8afc4f3084d235660181650a1223525cec343033a0cb246ac37f27b612023a5c19d039518e625384b707d50f061e08665061e19ac46a8ab1086f4bbc35043c18e2a0c3c33588d512da25a411383c11562140c24b8859103e2084411816102be2d743e087e9223a1a940c486b9033a0d0c88a916b0dca146c16685f317e60c242d1805504364e2c3c7836d173a1c840e880cd07ee28f40768db9026e104a1e0c30f0cd6235458d830f11aa19ac55891a9180e1acc38a896b12de125c8ed8823066a1fa488e915f0e021a940c491bd0c7216fc03986e509ca2d4c1978595053e095202dc4fd08d6147c0b29157031e1d7c3b0911d2016203484e8fdf104606cc0d38481269610dc02d80a1006604a41e0840901fe0e143e8874a91ab426c33986690cca19ac187822726ea235496c410f8772043c22452d9a5b24dd4235851f1f42410c40f882320162d74867880d0fd22bc41bb80570d4a16841e488cf14e21ae40ce8343065a0b34184821b0f1e1e4c40987dd0d62187c37852d9a6ea2ada46ac34511aa2344385915f10f21b92335d3eb22f219aa926c5650d214746048924c8e5f1684397466b8cd6316e1b0939a8ceb399470982dd1c7d19ae9ff93eb0a3e316c11388ed11d2474496c8ae90d72067419682cd280a0c24335887d11021fa488e90eb0d4a06240c288770a6e168c014882900aa131c1e88793101e1cec3ee845b010519ae35c819d065a0b34a028309043223a4476940910ee208c3f4911d0d421a940c4866b0cea168c414878f10261ac4378861d0c3e0adc08f8adca81313fc56a94078e2a431aa02c7bb16ba43ac42d88770d4213eca01c6650e2a1b9a96cd3ff22be12e4359870b0e0247440ce92d8a5bb) (q (ReplayFast.packedGroup 6 0x1f741bf837908de11048bd83f112c60ebc23d830f044e25e453888d111a6233c4fa8961279e2aac40f8821104612fc8d8839316ba1fa488e8fb7155a1a843528189030a139427d851908c201e403a8ab50cce0fd4184830b029e0cd40b693fd039607243ab80670e3a027c01147dd88de45ec1f883af061e1f740918961279e2aac41184bf0fd244747d6c6a11f5a06123eec46f0fb917d627f853288df45ec1f885f510b2125c411911d0312089c23745f5a2f60fc442c815d0882258c1d7830f086e19942fa91eb19de12622fac437092e208c88e818900fe21640ae88210f82427458b84bf236217d458c51eba2f60fc424b8823223a062422091eb026239628f5d17b07e210dc33283af10b205748f584a721ee139487c8441092e208c88e818912f248f41b181cb1b4e4f760238f9ea47b36ac02380e91cc6029c0958de8a3d711048994f9f814e03a2677c4a722652fbe41087c1213a140c7cf4be5815603a22fac0c70a06199424c837f1f3d11061b0917b07e20ebc187822708821f74091896111a6233c9e78aab103e208441184bf23622d743f4911d1f6e2ab43508185031213ec28c916b08c219940ae8ab5059a1264333830906fe1a941fac7c10a3e15dc2d183f50b96103c41b85f5102d2586231807f24791f76187897913e911068bd83f1044e125c42c8823223a0624237917b07e210dc24b88230fd21a942bb911d0312207c1b3851f044e457403a844108b604dc677880d0ca70ddc2d087dd107a172a220d17b07e2125c411911d0312457421b87e90d4a207c5ae9429219e1fcc4bc81db10b205741b38361075e0c3c11393dd12c22f94063830f17ca45ec0ed836706c247ac32980f3023e11045f34653833a3eac32980ed1b7204ac6cb496192c215dc0ce86650a2e43e488a84a5094e2fb40e78667253e2fbc35486f10b3e047c5f3861f222344442e553dd90461fa435285bf0d42199488e818900e606140ae881f16ba12fc7db849922d63a5c1c98391059a0c2410c825504ca085a9e7c49710ee14dc4fa84ff08c62ab48d88aaaa6a307b40f58254a28f012424d4ca18092013424a4c018ab6003c2b681730d1a43da4bcd17b07e2258c1878227194230040c4911d1046125c4bc4ca190b225e2600c12308de25e6538862d83a2451a237c0290a3e10dc24b815f103e208c5ae87e90d4a15dc237880f0b42015c1e491b288df50a41aa846f12f20b243d387b10e4a18b24bccca106ce33ba4b1d17b07e2147c1d7830f044e06c4a1289630a0225e49c68877103e208c80587e9223a1a940c281890b7e00a455b818f02be06cc9a88c0117de0f441e48d25101d3006091805300e625f44c083bf097e42d40418c01285e1cd29a8ca4303b64f3a4bcd42526a125961c591d092c70c3c4b1917b07e24e346069425075e259424b8ab492cb25e44bd8823223a06140ae83452829258e4b18965061e45ec1f8938d092e2ada9c6c33d13074e344bfd36510ed25968bd83f1075e1464a12851f08f60c3c40f882320162d743f4911d285206140c491bd067a260c4bf91150d72199433e86830dd21a8c2fe85bf283e15c24b1d42522f60fc41d7896309fe21dc4b28822a37b00a40da81b709a6063c0cb819500a6203c0b683772481259628c87e90d4219949ee49638d6650948639425075e1464187896312ca46f249ec6e9127a1b9aa17c0fb0e393ede3f4911d1f6d46c625f90f5236250b6332942b82ba45daa14c1e503d20c229d5d3ab104150968bd83f1075e0c3c1b387150e1e509460691a9156950962808877103e208c80590cf0fd2447489e86a5031216fc0398ab7031e06cc07994250296290aa13c5c101815096039807f01f22fbc6009423897e42d2a10c5cf283f18c4327541d8a0214ca3adc75b02d945ee1d7917b06ce1272a09c1f103de0ca2a08c77d0fee1dec29280f90752203c994c4cf087d483e31e8fc0a2f70ebc8bac4bd0a221c642a04fb78d42483c0c24c7d897a1444a0d865b1f3250724bac65b12e716443464971897a14444b4d0ed282643da329c26527164fa419443f192d20d0418783af0ca6302428c86b910260d9c8ba91150dd2302c33285f308e6420c8bb86a100fe057442d885d17d6402c86787c1097e2bc424a91b1163a0dfc5fa852d033a2acc27c80c70a1a0fc420a48138e2a0db2329c65312d20d0418783af10260d9c0918ab303b606744b886c105b20ca4132826f173e03147908f631e76373418280e71dd600ec14e8d81025638224b8cab302460cbc196938b04de41b45cf80c51b9a039c0768043008e145c24d486d833a076a409c65306ce25a41a0830f075e005400c800d033e204c58e8fab023e2ff44368c0b0d7e3edc7e0486d8d5225cc790897110fa21bc378861d10d925ce290812317d6025403f915d075231f4889486d8d522acc28785d710d925c609187e9223a1a840c4915d0cca04c45f590f501d23732409c65312d2048c994465386820c3c1b6865327f245ea329c30f06820db48bd830f075e0d044b494111cea25dc4b99133033a12c40bf81cb022e008c012865306523a5c5ad906d21ed194e08f8bfd12ea25c411382a5053a39fc87e8e4b0b4e302c182861f1cca0b6483686531d0219b4409902d0f1e1e2c10d81fd00ea38fc1248d44a83b1a342cb8494a83743dc87681552827) (ReplayFast.packedGroup 6 0x2662084c10908021122368d09d216646dc3684c6b8a0e4af424146d384ca0a5417783288d97144424a45e984ca083414944eb8b5617a42b844e78d96132436944dd98fe31c4a4f84e706d252a463584dd18de1dfc27584e9065e529c64a8c85024e33aa635cceb09ba51fc63f8c6f05b60b043d38787199251bc6354cdba6ca14ca651c4c909b2436226ec4dd09cf0d04a4f44dda95231bc63f877f18e2527ca3f84e709ba0da41b58ca319b6010c693825904a207b410e8d01027a1b8c32182b5015603bc8c28379084d3406a548c6f18fe1dfc638949f06d2336c693804304b20dac07392e70156190c15a4cdb994631c4a4f836b06d252a46378c7f0efe51fc27484e709ba128417d830303e2196c66d814104b20944371858b0b6212541bc86430ae233c613885f099b731c4a4f836919a7149c29681da99a302ac1974ca398e2527c1b58369295231bc63f877f1a4e191412c4c9f8606164464ec2fb0cb61a2a63fcc71293e13ac27484dd0942536c1a0836b065a0b4c63f855906f2327417886db092a1a2a64ecc7f06f2004427484eb293e0d0419682d118e21374250830321da05d263fcc77299202aca6d8c7f18e2527c1a08369294e528414f821d09d213ac19682d305a2179c0f793db29e931fea54949f18de0d04638836b2992536c63b85e70c8a1c546878c9d1a2612bc29585270a5a12841f28c7f1a1532762c994e098ff0f2c5c28af7271a2e0263bcceb29be337a638cd23293e0d9c6574c6fa93e31bc6698c9f18e131be63f8cdb293e31dc1b38c6e98ff336c63f4c6f993a31bc6514c7f99a231fc11a8cf099b7527c6808c9f993e0d9c66d8cf0a7b713ac274803b27b60ad4055802305a20cb2680ccc31a0153de9c68b78874b011c2c983a4a9eb096412885b1043a15c4011858b00860c0aa79c085266d53c6318862b0ae153be6188c2d271a2ca2a76c2ed065953ae1548256a9d307c40f78330a9cf233448091db12a5539602c90269053079441454e385a2056aa70c4230c3531be11a8c6e993f327c65154df84ee3322a6ec00f01dd536e68b8ceb050a3322a6cc13d056548f6022923ca9af091432554d58b1e534e0228212a9a30a8419854cfa0360972a66c655059d532664294c91991532e11b82830efd53261418ceaa98f1ce43cd54c58b1e5312a3fd47f195d531612694c3807e084a661c247198551fe1aa947ea983020ca5fc73b0f1152f619b8a6ea93b1e0c3d6c7ad059d519613c946484d309a413394b5293952ee53f8aeb271a2bbaa4ed49d044952e617490f69a4f149c296814103b533961338022996f16dc1124c9f844e32741148237193e330c65b4cdb844e3344114823719b6330c6934cc58c7e0ac263bcce5198a08d463b54b793de28149c68a00a96b15841118022a96716c411254b180c6017c15954af8c1e1baa837cb2907022c8a66bd06f03fd334e6728cd704523312661c5b11983018c1124c758bba0982639c2e7065931c66388cd318ea08ac6614c7198e608a41178c7098e731cc11a8cc0a95b176c2fd54a78162529aa55d38d14d9520e02c9482a953527c27484eb2715529e294852d053a094409f9470a94b048c0ed54a38db61a2aa50c2530c7e0adaa4fd47f195d527600b8570a9371d14067549980aa5232a4bc0a504c152561e885caa7b714a429680a727b552462ef8260a7b704eca38425d8bbe0972647c57b0b3e4f6c0fc4c8d8b3e172a644c1370589320609180e898d707dc0fc8585191e15ec6468587191200ac01a8c6b29223202a49c059291952462489448a91f016410d548d8b4e086aa45c0a528b952262ef945aa90f029c090548580b2168c10d54838b4e409aa40c18f0a06069aa3fc5270a5a0772a3ecb7516e2114c5b7547b81061ce43d354798b4651de10d94758b9651ce40e8794a8e3017c090545b814a516c160546f806207da680cd0119ca08dc662430d867a4d04186546d846e08e46b2546b80660e1480b80d0a8d300ac7cb54678b2a0a3438a861aa8c7167ca31546581465172a31c57b27b651860188f96a8bf40741d0804104b151762ef82c528b71ecc130545780b2515aa2cc2c52066034aa2bc5a3204f0b14813821aa8ab151c2a685faa8a7020c3ec873ca8a3028c13053e7868e07449f3544f8cb60b627cfc03b02763e7aa26c62f076e111aa25c51707f218241ca8426927f146c49f544987c2163402083a2a64f1154993544788ae14ca057c153015e008aa22cdb71d520a2478d5443808216341f083a0a8830a2c02280eea87f0a34220470b8e161acc990543d875e0daaa1dc5190a3640da6acc00f0036039a6a6c5930b2e1b923abc757046e08c411d8d4c8eaf1d5c11c822d1ab150e6a1c8f208eaf1d5c6a754399d8e0a0c6e65437801a03a2a1acefd1d8209dc78c54339d8237141418f18a86300f404c542f801600640ba5425801200540ba541f845a08c47545415803a004407753cf807e48f62ca8212a3d70c3c1b5517b8b32084284ccebf1b860a0c78b5009808a083a766c3af06293a6e03383149b5f3e6c6aa49798a321a0c80490ec92c71d8484e81a491a7473429948cf9d5a36bc1438ecc8fbb4264352475784663a6a237cf9b274a039a220c595042105e60218178835f144425e8540834b069426581ae87eb1c0438186990d750fc62eb90b480cf))) (q (ReplayFast.packedGroup 6 0x69c0798a41017602440a2560fa12e2ac2b06c33b0d5242e2b05d09715cd582684b8ab2ac0f099474b5605866e1ebab01c2bf06b94a4632092e2900f0ea4948447f900e11faafec38108fd57ae1f995ea88ff141423f4cfd90ca1f2c1ac4ce399fa338c0978c90a76f57f49db8c08a52303e41f99290aac70a2cab156018b260e72adbc3372b6d57fe28593b8abfb0b6c9db867718c557ee342867f0ae147ce14a82930be647ca948c1b7252257aa7fbcff70d4157e619795f78bde100aafac4551fa157ce7f384f8abe30cec93855ef8cde3b52af6c6c7082957ae22a843eab9b573420a55e98e1a4d3e1a7934ea25312f489455e784020c5aaf2c20d0529417e1bd905eabc71c4c99a48198792203a3efc46b10321a841d387deabc30e9c9f955df80fe420aaeec15d0d95576e25e93a52b1d56c690695b0a6670ec426093332a512066350885d10c63f7c840847f10320622aecc7410e6d103e2fc840eabaf1f1c1ae55978676565aaeac70d253d574e31b864a9c8705747214ff38e1a18cc8e38ff3234d574686d870d0df9573e3868a14ab9b0dfc3328ea0ab97175c32555c984ee3b1aae3c635056557161e583cd23c51ebe3f4911d0f721a94350818503120c1c1858655029e1ebaae1c82900aa1e323d7c2cf0f5e20a288cc50b0bf20d6488787c509b24462218c78f08620b3aae0c33527ed56fe31a8704ab7b0cdcad98358ab771cac3c955b9877616f2adbc50b2a5556d634186070dd556ce3e187c716ba1fa488e83070d420b840c255b18dd21b9c33e8fa6ab5f02441f648078fee201aad6c55b0ada1a32ad5c0452ab94bd62a992f4ab533ac479882dd1c51569e2ac856b0d1956968448224aa3315842b5869b2a31568e86786f4974b01345d255a18136352a26dc80f09b5567e6a6839cab3b0bccacdc049042956669a0833d060d565e350885b2a3f402c867951eab2b0124ab255938cae1a34ac8c5530d35563e25e91290e621b2aac6c6b906820cb2ac5c1eb03de0a4aac4c10d043a0acaac3c68724a554de38883452a6e15028a7c711229d56161008298ab07055417482d8ab030554196557f8b2a0852abec71906e155ee10e8254aaf315542b2868caaef017c0494ed58d523b52abac5550aca1a2a76aced524e155ce25084f8aae3196ca9a556f8b22164c24d556d894a1c12ab5c3b507d94e0619a938086df1c3c1b7556998e22beaab3c4530be955962ca8216a19b0cf48665173a2e61a82ab1c0ab01d55586135832eaabf1904158555d8b320852aadc5f3053155669128b32aaaf16443454551860e0c2c16785a90aa1555674d934ca67f1dec99f55538fd21ee435083070cca554616682feaa9f1acc37451878c6e461aaa6c2650561552e2e485050702068aaa4c11d00454abe2df92ae945328a412c53aba7564a7aaa3c20b053128a65148094aa8b1c549a6475b8eb61c9aaa1c30f06d155061a2929eaa7f17e40648412aa7b1c3ca9dc34506d554e63549380aa6f129494f410987620422a9ac5990d193ffe29586bf1ffe0cba929d0f7097e494a926c555249954ce0c486a500e616fc12b553184120c0aa97c4ff10ed54b62cc86eaa73b4e740c2552b86b2443c3e284d9216645b2a94c4c12169548680590cf2a41549e15e835eaa4b062409581b6aa470cec88784d9217143360c284c50ebe136486652db8d9e435626492daa1230cec1ae90910f86136486a55218676547e37984d9036948de3849236a2e745cc364551d8b9e175435d551baa3619c43378bdcaa372f8433b8c2eaa330dec23a84baaa2f544c2298ac8aa2b036406f8022aa27114422e8adea9973ae47888f59299636faa83c63521521c1ca8355118aaa15742ec550fa9520892a86c64507820962a85cf151e3e11f4711550987da0f9c2c69036aa0f193c32685891069541602f803b012d4b961a792e491d723ac47780228aa31ca42a855038c6e4b7aa80c50b0ce242aa8c4c505070219dc8c454ff869a1d2aa7ec6371fd953ee33790aaa32b19c48ca54f98a160e049e951e782d2479aa7ac1cd0396129c272853ea9c3128c29f54df822a18f422654b58a46433c40684d10de5515e29f84a3094e112427a81c6a73314149cc4c8f846e323a935c23128ad19e633c926a98e30c3c63854a983da52d2a53c27928a1519e01e8092a883179ca33427f84ee09fa9d8c0612761441e055944083f714ac88341e383c607ea419c03310651b2e25e86caa20b075488253ad85f24eb2a50c6b9225543fe16990fea817113422583b928154f6e387836aa7571a6434b86bb21b61c0282ac47320a9111627c80b308894d9603283d907791f9e1f987e6993b3274181534b833a14b435c851b09f14d267a28dbb081a3cfa95ec717035d25ee95e896f0cde25ea95ec6770ce2276276ac87b21661b22750c4bd0a2243b26afc0cd1151105e44788ef11c6237c064841686df0d241b745c78b8e139a635c66f18d533260798073028520c627b86e88eaf1d5c66488311d4208d46af4eab8022007468980ee86430c8427c4d698d721ba2693c6b909f126be4d7845308ba26c24d7c9bb08ae26ba689c37906fa05ea687c4ff08a60fcc9d5934a9a170de41be851b0c1a10ba680c37d06f64d22664c7571ad23aac1158ed4992b13f48e6934a98ff03340d24c7184020962637c98d0702) (q (ReplayFast.packedGroup 6 0x7e21e4d09707911bee42d94df10c50f26207926f212a149437d885115da0cdca90881910b61d7c26984d90d4a062437983c925f5583e1fc91869d0b20b43ca46fb881e1c1c854960f0b7e0cdc74286fb0c9d583e35288650f965882b02c4950e6243da976d2ed0f91206629295210676446c42d875f036a1344352818910321deaadfd58706b156f6937840eab5f0cdc0db5161a2c243daac3c7c30f92537e86790eb2c7d110e22184f8a6b3475420752338f8a42748db5095a466103c28a8ff1066e48dc84a9358a73b1a1c8945359aa462b4291bc34f2287450c2529236a4ab1994894523b84160a4a919c85124aa48cc91d933f031e2bb2930c22f293149561a783371ce948ee7d1877b246756f4b0251bd8a3249528c1c687230545c628c9586904b04545d347e58fca2092879c611053143c6083814a87a70ea422883d299670ad44cdc0690449136e2c9859121d9103e0a284db081e30cc4cd93cd0e1a136c0a28c3709b605142078c331336200c25e8c2f08d6456460b85251586063c2848165067a547c0da875f10021dec9198182933f010c0ba499b89b605142078c3318422b0c8078c2f0fbf05948ab86fd8a1a063c3af8761201642740d9962b034d136e0a287df031e136c37e900f2a56266a37ec4db0fbe143c0c7840f028a44d48c58c35185a145c37e81b301e6052497290f3094a3edc3b746fd8a1e1de43bd909d223a43cc8b8818889b71f7c0c7814509b6403c37e899ba2c644d461846fda01e063c386960f0d7e4f0474984a50dfe1bf419a8633036a1de47ef9167183a304c2288c2491b7080497846ab8a1e43c226dc145081e1f7c60f818f226a30d4287852511b62dd44cf899b02464b9425a94df184e39bc60a84510752136c6598e5d27b21ab435582c90b82171491d4e6f896a1294735c5d72b5d136e1f98451075232cc26d48db828a103c2928227062e329473592e50c6a12d473794df184e10d421c880f0ef606ca3efc145081e236c3ef952b201e2b143549359157d45c6039814ca1e317e4b1d8cc9a2e21b3a3efc145081e236c8078abb0a4a142c55f866f29f21f7c55c48db828a2b02207c40f11af063c2819646881f05145618471104644743f4881f2016051446b840f0a4a06140c4815d129a48fc350938d157e19948de8ac50a2e43dc19a86bf094a56fa207c94d0a02051443b8823223a1fa4207852511b62ae491f81890d4a329455f80730b7e203c25f83a707d9236e0a28abb250a236a207c40f199211c4410909d103e402c0c78501062e024493090f0881f33240a28abb081e4c7c55f440f828a140443b8823223a062403987e910421f049ce815d097e4e3435086a51f6e2b1433285bf093242d41bf8abd2c72114c1f9840f019533260a296491992592c238881f1042208c3e087e9223a59349ba8c1d1326265ca138436ac9b4dd4609564b95762afc9428ab8ac930b6c1894cc988f60514b2488db2c9611c4411911d103e402c664564b88e2208484e818f0a0243ca46dc5011576236c46b845d10ee207c410882327261f043f4911d284d33260c78189199206cab24c5011572063cb23c497103e2084411900b213a44740d9818901e601cc8785645872e10a286cc50121b14e76280939ca84f1a94333866d284d590e02f80229b4b031c6d25641840209941298645052958fe2d786f2ac7b16c42ec52d18e1a4f02429d2d10851205e40b8852ac771434b1d4fc389c23f0ab1dc0cd035558e61a79606828b051416d83372c0a1f32b1bc75f031158d63449633872a126ab18c6810cc558be3e591acac5b0d3c9fb454b859e152c0ff435b857a0d6ab15c0bb01e60522b14c0c50355589e7cd84028fbf13043ef447f870211fc9175625a74a03a2b11c3931fca4e94650804eac430cdc1ac561b9fe618cc27084e3088e12d437e52db8ee21dd43f6887525b5583635386cea45f1144917560987e64aa42084145ab7a58240a28c0d2c1a4e346044ca386765484651881f2c36446ab06d5bd2c1205148078c05181a54843af915715695826b069608a2d3141c8b45609828a56f484b8ab6a1a71c6c7414e718e4a52320a2ce7121a605144288c08828b39c486981452a562fdaa70c51329c249a2869ce71066e57a4b0490d308e1300600f8c00ac3f0e54750561d8ae217fc678c3fb19e139c642895b72bd239c2b0dc4cb10ed586634784f309c64bac1ca8591084d582e3f4869eab6f0cdc86a552b8e1a4f3286ad52b0996443a83cc49520f243da74cc5f901924354aff4145ac1656dc74c850b028a403c84b8ab310ee207c86795f1156d582eadb90972c16585e4288ab2ac17582c0a2561586520cbc34b93f0ac27398c6a582351c9156deadb8e988eef03e43bb4695874e1a5274cc8511d31582e38681ae9d333a6473851e5a3ca0d7a74cd00f028939c684b8aea828b21440a24e1189724b920a2c1450d1e384484b850b15ca2ac433891951d321c345744e11ac1605160a2868f1c2219bc7384e119c22479c8918becac1f1c342a251898e1a2ada708cacf23122ad20a2c1451c22583ab08c0c725564f0a708c1452c221a3c1aa86711c2158466028ae72303058c0c7850d21cf439c0c2414582ee0514337868f1ce30d54708c3131ce10516282835523ce2ad40b2818f030a38443af87610632402c84e81b32302) (ReplayFast.packedGroup 6 0x563a826c0dd01ca008a2a7d04d04bd07fe2a4854f293a07fab3fd56f093643dc21184bf25812956b3f808100fa2952b7ec58d0745525e2ee9496adf7101c1e68384adc310e4b7056f988721192b7bc4a72de1152e3cd87870f62152ab7ac5b12de15bce308842aade301bc112806d09755bbe1a093f6ada70f84b6956ed81ce02a40e356eb982a116461356e98026002c04b4f39851a5312757ce3f1cb208a47254e279c4e387476282e11d5d389e79c8e2705be38c279cc2e305ba3ce2b73c1291b4537a67318de9024e36aab72c6570cbe0c02b71c3e3013507f62c282e3006a07f2a5fc02d297e020ab70c0a520ee5b7e07f874f0f3d5b762bd81fcadb71e543d096d98436001413056d7a7ba3e7c1f356d586a618f408f9408a68718cc5a99342ada716342ec55a1824601fcad053bf868e4efab68c34b0e155b3e0cc81c6a48f491c9cc56cda016063c99256098a1a44a4750815d06fe58240d247d58caa1f52b65c22b046a3b5ab64cec71c660b7479d56c79b020f3c7b643eb87660faab62c2f11f315b0e1a08368ad8313f427f850315a95afe03782250b620faab5ec1ef03e2413aa5fd4bf03c542863c882150b1e0faa7f8c1d31fe1390685091289c7b390471e52dd86a2067494f8fc109724b72b5dc03f2d73163c10a559b85f2566ab5bc053004e049404154958aea168ca4a56b5870a1f443c756998b0e1e143e8969903f9395e8c291289c8f395c7234445888a4d12b11c4bf2c455ace3379596ad63057492a56af8e2206bab56c5e70bc60cbab55c2f52ab95a0611b9460a88b018c11f80989cdb3a9c75b82311d39395e72b94450506371a72bc289050a36da723cec32d025112720ce57046e39b2707ce471c1e11f47205305a1124c12b54c34106255a9e35985150e121b9ab52c15302e55a8e74d8312ad430e3c21384290c8a00ec1f454578226515c0e984e109ca112425b81c6ad3f16242ec569d8e324f3235ec70f0d795a6e41183390f5d5a660b48386ad2f0f3c1c25695851a5592b49c16b1b3159c619c908f218911fe30e847ea6b74d6c17f5505ace2207cb474ecd9d9a0c4aa2bc1d328ad4c861a49320a82304eca8252898a464a22134c1ed04d111be239846e8da3143c368540d88b2504297ec17d2819494629192fc90cf116443350c1a826430242fc02d10bd1af61a493210c6a4a7c35e864d0c122d4a381d2510e055a461fd85f08d27196c34952c3874e4b0c227568f88b614daa68d4d106595a36322842aad1718243285689869e4b8a90ad10f06b2136490a87c4ad0f166434956858d524432b41c2972afe0a4ab40c2871b592eae5d58820acff287c03f8b7eacfb087c12b567ba75a56543755677acee3c82b19d3552c66085ab3cc6b9065d37d635486ce9b2b36540988df4a80f1ae4a035677850a3b1a05cc26f017159d63af911d2016208cb3a5531861e54c2990c70f264159d643b84cb036959ce3358146ace3402c07c81b6acdf1634325566da9660adab35c5d32cd5558e0229562acd717342b85669866e0d72b33c5f908254d7e23a935eaccb18ccb2956638c2210b29add35b05f5568ead1881eac1b17ccb06566188b63042b2fcf7f1e0609ec78f565d8c321baab2dc6770d415966215842d09224b1a7e9cfd30d9d595e972871aacab175c1f2565387f2112aa25c4730a520fe4a26944aa2fb14a48be5651872e12527dcc52907f251347dc86090bfe312ab27c06727b5552620e844682330464aa4564b8fa220e2b24c3af262d591e0398c70abe71a94adec5bf262d56d61fc92de8e5b0d3c396544ba89657ca89fc3f9289a14a41d8876d189618241c68fb8989715c47f3913e94bb297422d8c4aa903175c80941fb87f207ea9acc3b708993f861d8882487ab1f941ea491f8a36247a7eac5031faa5202645cfe11f412ec68d48ab891af414464580228dfb1acc38390c6879356f41e4440f81c2414483443c98792235cb238bb1185a059420786fd0a3618349fa8fbaa5974b2c21b448382ca120a5d8d3592c8e063c1e48bb12b6a2f7c0b181850ebe1d84805909d036603cc0a480bb034956d605e965097631bf42078687176148ae14381aaa14702ec0a6401f801e007c0b946fd881e49bc37e4ff99f6e4cfa3efc2ab04ad1bf6b2383c92c924d6437e87df1ff2307c8918c2c9ff3591c1e48497104644748ab91a918611bf60c783c9081e592c1df964f1342267460f850d0dfa2f7c0b18185098a1d848518335213a021404581a720a203347e480ca8dfb1ae428c86871f7656d43078ff900e6022c974849b02ba1bf40c14ff9a456052c0a68ff9258203bc0b8849aac970f24207964b2c9f0f2405e964f2ca346a45f1564f831e125c40f900b036603cc207851908e61a1c35c8fbb293e183c0a58149011659367cd80eea1531294854564b983e3054048964d17be058cb25564d812240f40ae964b830a428e286818f0ebe1d84805909d0366428c0d3564987921f7c46b96488fbf0f24b23964b11ae307c3ef8c2c91af235cb23564b881e0f24b2388d7183e3054b25815d02c640f45ef564b8dfa0612b24d22516e946f633291bcac8f0f249ac8ac52b7a4e34560563fa1ee126c25f901cac570e5c24d56218b2640da919ce490452394285cd0b924660d62a6fc38113814bee1538142a12b038c96041f98b02))))) (q (q (q (ReplayFast.packedGroup 6 0x45ec372538586aa1b8c0ea9384ae8b45ec8a3820e8eef14343bb5191831e464296ed2dd2e355d0e332916eae832c44b9e8bcc927b1464359893cadbf0ebc1b081aea0e3011c838560d8b1a4b02131c0a508725b7c131500d8b46172ca39900c905b169c21c80ff0c4a20b43a85475846651d2a66ce5504f63962a3ac5a3079e15fca3a8828a0bb00dc82e54778a2e451a932c22d0b460164a3b51e5829e53328d0c041261145b639a902f105138e65e18da1a2da39626cfce391b4209dc6cf4e39850609e471c516d9b4e09e472a4c3b8aca186a5e1c27501d9297e1df8094939356cc3d749c795b6015eba28a5f06aa27244e3833515b6015c62b815d02c605945fc8c510d0e146487b84a72341297e4e48c5510b22b6a4e4c05718ae27248dc8a5e939330ec5e1805718ae2b6c4e482bd018a47940d24c3b80ae5c0c62b49c780ae315c4e38a5f187646e462a4c3ba1d22b6a4e3cadb06aa30ec62a89c7092d30ee56d805718ae27245c5c35924ca1f1a4e4c1652e812716966884a80af2b6c3628355231631444e2805718a92716807850f13922fe44e28163213a42cc8db916c93935d0c59f8c3b18aa074c52f850f2316314425e851113923edc5c587c710de0d64a9383351786067413288db2c1a0cba61dc6c506aa015a4e4c2bf06be1f1c88e91d2938b1d8485f405798462b6c8748c2315b6315c19b8b3f033a0cd4281852f0a3e27144e48497103e2084411909d21661fa488e81850312455c0b0815f18a244b4253871b1f6e10dc35296070cce19b42df8bc300ae1b3c2f98650938f5d1c62889c712c230eaba3c823223a455c56d49c78246208c3f48c230a5e078454189c72e862cfa4e3c4bf104644744e589c7030a057424c910b29fe0e4c08b92729feb3fd43505745a12e2cfaba1d09715b55d06628815d02c64e745fc531389824c4c96f530da61a078ab9fc4bf01354da603c9368a28f01348a353358e2a4cd2b9ec33727c95cee93984baa147428c7e8553f87e654fab9cd1b70de54ee628793b889030594240572383ba0f22ae6c33b23b5568ead184968287044408593a51fca050a363c6c70d9d1dc63b887750fda21d436784e709aa5732b66c1d106d14f16b1d84d92bfd218628788608907142424151b582c646d40d2876f213a44743e2818b026e0d7a8dac13502660d7c8da818aa64f21744318865213a42043e58163034a5c8c0c54703a78a1c0a3a9c0c72d9a1d4c993573782e2588ab9ac18f27855cce01d80952e63004c074572f82ba06920d3c50902ca069ab96c4bf09315cae0ea9140ae53143406395f4ae4f146427c53018cde4c02a27c329065e067ca275211a422125a3bbc18f018e1ddab92c5f12bf55c8e098835eae4317cc14a571f822253faaebd11d2bad5c762cc832905de408aacdc5992b355a5e2bc9696ae37067435f8351065d5b662d385df2db1097e817901b201a153412f57198a2e0e2c213562786a6047c38284f309ee113c25b81cea9f7141ca7d53b5a59a0a849fe52478102491a9c2ca6f276a2c3c9c295d18e2a52829dac717276a06baab0c71709394ed638a86b914de0d54371851922561b9c581866502c645da9cbc25904ae081c10e88d6a70b02f458151dda23a42fa752c15d2251368e0f881ef06652d5e28290ae94cb589c27c427d9c76394c13e8da294c329843564a6383da07bc1594a618cde4e5a263d0bf02c61d7c3b0880d213a134c26381a884ff29849da827f1de529867548ec304f63a920cdc19b038d292e5258e2894b73ac416f8f309497209c7a44a3d80464144ab04a2f8c0e4e12314c62925bd287e28491dc941b0914a5949ff8b020a24a3048ad8e664572376c6b30a2a5a9c37486ed0cfe21e4ae846ad915a3b343568f4a915b296c525834114b6292c356836d0d5a22b49a78a64915b296c52588ad14c2075450689ff0d5a0cf4902877b0f021fa43dc8883060e49c41668a6322d62d5a456c6ad13fe125c41187e9223a22b450f91a31e4122b652d8a4b0d5a22ae1a091ea8d5b296c52588ab0d5a21644ff46ad94b6292c38a8a5b1496298c35688ab8e322982356c9ff02c610dc24b8665103e208c5ae87e9223a1ab451e8a2e8d5b27fc24b88230fd21a942df911d03122084859909d103e433c21b86670cda147c2878a5b1496057c0b088ab115a015c36785f30e1e2994378861d0c95015e28784d909a21ab40d5880d017e168402b9208947b062403986a50b7e296c5258a3d02ba31c450f919b23460b3417f971786ce3962b8ac0cd0bf2371ab80c71927814abe36792af0d494bde34792f694b7296c4ff8a61092e5c04532970bac5e20aab81c19d2e295c06b80970314b6298443b881f201627fc7d491ff14195c0e52d8a610a0627fab80ca632e025a14532570194b60d540f09701229a2832b80ca5b06aa06c40ef814494b7296c506909713fd4f360c7963a94b75c5c53197032e2e298c38983552e02296c9e6970b0f8e46b2b80d71714c61c4c20297072e015c5eb4295e914c920264048570ae2b0d347e4571382c65c4619c90b8ae1f0d341965345a68a1c12b86c4ad08f213b40e78427085a011c966570b8fd20784b84c5150e262d5ab83c7130a2a183c6b45705a13a58eab81d1ff14c95c065178a5b13fe03b40668dccadff02ac9bc558f8c1215c2a4ec5111fca) (q (ReplayFast.packedGroup 6 0x1a2a21fc3a907020fcc1e991ef087d2d5686888768fc3148422883a908d614141c087db101a1f043f090a29623477c8dd4a279aa608bc74f497983de07b40888347055d22b603c872f2372015a3eec1d32e3d015e3978079115a015c1a691c28bd7199488b40578fba1c4c02b91170cca45bc841807f237e2ed202bc6b90fba1c4c0ea80cb0a2a149c23984bd12f23edca5087c7062617ac8d680568bd706749af835121c21c046d185eb16a51f7638981d501961f7496e8a348fbb0ce43ee8a272942445c552d7430d5928ce19c89c9235922b603c871300f21cbc0d888ad01964e144abccef2e5522b645689f292870ce48ae94b50ebd22b68df8fb515362a9c03f88ad0672478c3af94b50b7e4dba397c0791286255c28a81d70e2e1cba4abc0cb00f2255c389849d1466548c553973d179d28ce5198078939327243e3495780f23fcc4ab807894671c4c28a90a9234d255e3898a6f093a2c3489190c9161125561d7877e928749bc03c48ada2ba27ca02bc7131f7a2ecc02b4811823e4b223eec16321711cbe8e3849d2ea910460c296b10d410f1e0ae818483f713d4213407988221cbc03c8b1103f61bb41e492250efe0f1c1d7957c878f1cbc03c8b1103f60f2425e85112d5e0f1a397c079162207ec20881d701962a94ba085a19f5212f42888fb70ef5104603c8e1a83f701e40fd43c79ff22f5203cc079174210445e885a101960c4c1e381d314662a948da8f40878f01e42088bd10b420c4c0658ba10dda0f1c6548ca52a42515c42d8b55178d16862088bd100f22e844a18bcd099f07548ba441180f22d5c5d043f1869a3d3203ccaa500f20fc40e880cb03a62f448848bd507ef0d440ce8e1122590fc6b8f807887571a9492b818880f30eac5e8851f1466255c4aa896117720fc45e691b1097e2f0427f8f9d08c24e8c40f88210fba14c49c9815d0f8201e403a866509320dfc55280c72e52057c20884cf07ee1cbc40643f187562f449ba8aa487570b6c519924b01962a942d0887d0756351c74383f1102222b45dc4e878a4614845ea8817178d351e26890c31a8d0fc62d087eb10fa13041f8875f101a11ac2688bcd21861444ae78bd487e3474c8ab81890efe2f3403983f10bae46c49c483e88cf70dfcb9445a1a23a45748ab8bb9179a13042888fb6875728cc1d383ab10fa44748ae91d303122ee43bf807327e50eae1d382db1466492c0658aa507562ee42d0807300fa4fcc3bf45a185b628cc92580cb154a0eac5dc84c1074e255c4aa818923c6420c3b085bf0aee16847ef83e506fe19ec6a3cbd5197f1c3496e43ab92ae25548ae807f07520eac3b091e321062f1c7ef85c5078619ec5ea88178e1a586a33dd0c309921abc3588481102e19ea1e3ca330dda457403f875f0e66478c8678cbf1a8e20441d483c7178d351e2688cbd2186450265fc523228232fa1e3d00f077e0e9c1e383c31a8e3a1c87d8041254e3f32925c1d50dda48943bf871924955486b2d900f17994e265e3837f2e522f028a0c70d17a9386e5888bd103f64e345ea86bf1c364c840ee4e1b8d7e4c841e441fb83f62f545888e1b271a2f4270dc1fb17aa2c4470d8ca3897a14447fc41fbabd207ec0659141068a28cc5e881db19462f347d08823223a474cb27877ea28307ec8a08b5717a145060658711128612745e641fb94662c441aa81fb228207643765141abd245745ea95210ebd328e5889141201e07ee0658a3317a2328c4b081fb17a945065198b1122ea2f448a0846108c6116c5e08bb925722f1a8a0d17517a22d5c29b8823223a2a948e991db0efe0cd403383689c372c44af48e1b17a907ee19b81fa9c372f3419e93e515492ece076938896af02f455241fb83f6402c9838aa483f728cc5dc881f16ae2f44a97968f03f62f025abcbb903621bb45ab914101952d5e1aa81d8928b04440e346ed96ae386c38681af176a54ac5d98945128e2a6c8c591e717721bb45cd4e1b96ae2eec5ab8e1b019649bcb428bb8a2ab047ca7f5101808644040ba4b579c36032c5ab93c1237e1c348078aa5154e2a84888c33929f52d5e70d915901964f048df870d201e2d5c5ea918b179d2d5eb42895512ae2f340b2833922ae1d7c88e873316ba433ca5a87c710ca0c2c37986f50b4a0d7435282310d6219a45ab8bc08cd319cc33491109c37386c8a0c3550e325d2a70dca9b2a6e28ac8aa91410e2e12f45da81651c3650948cb81771a960b6c03e877f2497019c7395155953654dc5158bb922aa2c1c0c7924b176a5abc89a8bbaa2ab54dc6778a2b1536200c38c9155176554de38c9537160e33bc2a084e527cd54de54d818f2a6e14542888bb922c62ed2a9bd7592a6e2eeabacca9b031e0d041b68717226a2ee2851c3d300e6428a9c2c1d5270a2c423f1c5090fc61202a06d40d101e134c992575789a6203abaac1d906aa1b8aba0d7411549450e65093549fe746fc5834fb58a2a3fcc54f91bf153627cc03f91ff13e60d540ec8a6f228603e419a8fb4a60b07b40f5825290ab2154982484f831e213aba9c0e12df95b1632d96c4aea3138c2f84eb59e1a3b6c1148eb4a54b00f495250e5a1ca455ab4bc02d2d2d5a2e2e9968aae9f575c8ae574d9dba08dc768574ba782285428886e2a897145ca2552b586964c8487084f725695d262af85d883f707ec5e357478882) (ReplayFast.packedGroup 6 0x569c24c4cbda1362eae21b88ee96ab059493c4907920e131a4e6c3c70935241e4818907139a26b448e89a9033a14bc1bc88dd092e435c41183350fd2447489684a71f5927362978903120e06744e688fb092e20ac3e58359066a2d54253912c96ab23ec24b8823223a1fa41bc8fac939b241c48e89cd103e11c424b88f6939b433c862910911ed247628c89cc920f247448389b10d4e2734886899926ba26a248ec90713621a9c4e6890313da4c745af4907920e129c0ce852f12330d3489649079206239c483891913c2272cab38823223a455c47d4919920e239c0088021003a005c48c891d11c623acab388230fd2596cb4d491da21224664c688dd1332493cab3490789f6240c473837d08ea4d2c4838909123a26644d4891913112476290968511ee27644db849708d60ea4406881e9233511c3378baa920f0de4008837b002e0f941f389072e3e175c049490993c227b48c588fa920f0dec1bc83e707ca241c30e89030a5e0d344848111228124262969591037e5462483c37d08ea4d2c297890309f60de41bd890912320d341f283e70c7e10ac48e89072b2124760a0971e923315ac2ac868b0a5e1c6c7c9931d16aa4a7437a83391351242e98b89b29213240c473837d08ea4d2c297871b09f6148443b881f1046447446083a908ae34944064907854a3a5a481c52f07ed23f625c912c918326cc8ab88de8da30ce4adf44c7a326245c47384c71232230428086d10a66208c3f486a10cca48fc488837910b2057424d88fd0a2e242a47ec5010da214cc4108fdf22ce2444859881f219e1fcc1bc84990936129425f8909245e187447e9689123923f6354927127720cd4b0389008da30df422984571216242446084971042462c48890f5280a5c64332815d0be61b42263c917098e114c689890a898f23f438a89070e0e247448b85370022008446081dd098e24249b7891102ea059470944c7918214841d484c72d3523f60088021118223f4484936f122205d40b28e3691fb245c460922d104644743f4881f0a06148429a88fd1206077465e83aa920722ac85f8902a327464c48c8d27031a230435c851511ce344c8df87132bc6242c48486e9120217cc8e1519386f2004401096b10d963a8446081730cca0bdc7a5853d0e1a247229ed1930a795ac648888c1243657a448e56af85ee4daab47c5131cd2342a743c4c106f200441bd80172e023a1c1f381d70125595622a84511149349e293837d08ea145469349bb8a4211ac8ab875f219e203486283a9137626da3b1c7630309586e3208dd5024e3ca2ae6c6a924fd56460f094feaa6f0b64196552f869e1afc295837d08ea581c27c552b89fe25faa90c47d1c5d4c5698a8328a9bf0b341845389866a0d629c2c66f13ad4dbe25f91df8a320de4008802123be125295ac70f25694d7e3bb88b08ea723bc35689b300fe1d4a70ac1651c294c764f0866f13d94c5e33789b6a557092cace525789c61c12925c5112b9d44961bc801106f6005c2608e8722493fd67fa835ea3bf477c8765243a9be275a8f7c379002200843658ea123bf1a1c0b951cd86f212747c8838111dd470e1f984510a1a58ec06692aa9a170de4008837d003a342a8ddcf051e4209ec7c0518f81c65bca8a0ccc3056d449604983e6a1531844b8c50a383a646e480789a9231626627f9c1d3201d3f8e36593ad1d413ed629781dc9f2b3a846e7c6652105342e28984271a1610a2637c379093a31bc6e74e8786f20dec26096549a1718440734a5b818a47324e9c07f136d274622b88a4939f296c7a44967a7ce1ab24a5c98d03ae22a2494ceab1a1524368928e9491cf24a4486896713a6252c35f89b10a2a14444738f9513a126460c790e6925324a44c8894b11ce0cdc74393e292cf252c4b3875f030a3a1c47349bb8a2a27324b3c94b12ce274428a89bb121a273635c89b09377402c494899106764c1c473496792525a144c8494b925226444e7894b13a6259c64589d092cf252c4e989291322273c47384972b9a208c486911d0d7226c428c91571399252e4e78967139e27442388821216642747da88e72316273435f89b10a2e26ec9e2894a9f6b273c4948991121a259c70bc1dd0289259e473837926ea02f442c89cd12ce057428c8e16929758e44a54c8b8672435a4d8c52d033a4d7a494c92913a226c44b38fb50a2a14644e788e7191627327dac92913a226c47da89cf12ce0de4008802111ce05cc28191e910d6490c4e64fb58d720de4008856b0042156438b86e702e61b2c34849b1936227347da8fe30cca45bc4734fb59362273449489d10a2a3ed27f1c9b1139a24a44e891150e2e3ed64e7937511cd26c649489d106f21464343849b11ce3a840ae8859139d24a67da8823223a1fa47f189cd0d42199433889671fe612fc4d891c90d4a24a42df8067262d3fce1bc83c709313ed64738fb5092e273a7f1c8e71f6a273c98e84969f6b239c74383791f2a4fd47504f95a31627327a6c24d2d753a1e1bc815d02ca1b2c4e64e51a13a5cd270dc4ef09d212ea708c0e11a8f02340a64cef9cc608c47284ca98cde213a418c4e510612f5635c8bd4994b463c0d24bd5a2d61ba25e8c51921d92f36b828820978f182c7f14bc18a2a469a416c5db10592ee6150836a976b0924b554bb38bba529a5d0c2f31f2a0a4a5abc6572b22))) (q (ReplayFast.packedGroup 6 0x20843e0881f110e0dcc942894d284e1a82397c8eb0b7e19bc34f44fd882e23dc27e88f308e2208c88e83790e5e199433788ef0a2e2732397c41711ee13f4a0088f289fb5a3c263c8dd098e105c0e088f711e613f447d95f10e5e21f227ec1c1082e131c47984fd119a1cbc3bd8fa3031a54ba397c8f70fd2447491f841111dd13f647b852706fa11d4b4288fb0d7e0cdc88c910f11c6063428984f8898f070442888dc882f131c20b84fd0d720704397871510321fc44a94819838213f420b84c70e5e4eec40c938d12b1206638a86b90fe3183c418938a8e5f26848ea938d1359131e20b84fd038206c4473801d002e09d426381210e5e24a43f8935f13811fc640c818f0a062314469472f8e5e2374a0388e28e5f131c13a8011003a101407588dd0e2a223c07c80c91b2d131e39788dd2776131a397cd130e5e27044c693bb271a272a397c18f019a1cbc9b788a9002200840ba82751d56275c0b28d988e5f1cbc229845113691cbe0d8872f0e2a5c8a397c0cd031e344c39785190fe222a44eb924302ca210a454cbcd2acd1fc606689b5192a26ca397c0cd0a1a0fcc35c86e90be6104c3f887752c75105e27e86c5038206c447385150e26344c8df97070e5e3aac20b8e6911ba26344c480cd08a231ba20bc1c103621b14b83872f237e344c35c87130a2a239c00e8017024222a447191152caa1ba48f786650be6105a454d7071d5606c4362872f1a261c4c40c88a901f2365a454c7130a2a44548f78aa4903303146af48138a2a1f8e0ec91c689fb239c0e084fd0fc61c4c693818d237e344c24e881311520cec40c93e5136522a64e389b922462782409d5e909f91f8e38991bf1a26238c46f8451239913f60e091d509fa4e3485388fa89fb27a44798fa90676424a263c8f3271a23ea0e0c4fd0382131c3f188f3123a275c0b2837d08ea4d2c4e081850ec24274b818c7f12a51f8e0e084fd11e627943f1918b13ad1f8e0e084fd098e1f8c40984fd038223cc2638379002200741a191330c5a129c4588d251f261264876851722d6270407482e91b49204e27e81c113ca23cc409918d12ed204e26384fd03821f8c0e888b1068623cc0ce8011003a204c49b910d12a5204e27e81c1098e1f8c0e882db11620d0c0ce836700ce3c8449b89330576254a3f1c9e513425a141fb89e88ac322e447b89d9138626dc4e9845507520e043f141c19026239c26385610382129c45485450e32428c46e48a991ce131c2b084a70382204c401912527c2004400b8095003a03a44c688dd114634a44c44813898e0674693881311ce15840e0834d2e3e22a2460c6cb05ee3a82409c4c70ac212e41a895d4838312e40ce8d2703a6070440988a90d7e4a7c29c89b091530de445496850ace2422454c011002e22e44f68339224a025463d89b6902707540ce8d2706f226a446e918b1332159e365942d1d411586af484c7033a349c2969519098212f42b0856722663e944d48999135a0cd4a7d456783a6075445189a9133226245d688dc8ac3131c2969519097a13040ce8d2711ce15840e9853b0ace27644f689bb11ed159e263819d1a4e239c484834d1026159c4d9918b11bd204e19c8f888acf595422c8d0b1151158688584c689fb131c483881311ce13f40e889270a6e208c88e881f0ac214842b388c10752203423586ad129e23ba493c45b13a1159e1a1819d0ad600848a0856112f6426c4b788ef10c227622b0c91d102607441a1819d09fa0de4008801d126e039c49385612532129c69285671c8e0be4271916b29da0bbc24c42f9a1da0be424a456786f20df42b385590c36145c214493786f2004400e82651d2e0ca449b8895052a0a4c30880e88ac3247427e8011102607441a1819d003a039c493856106f224dc74b8329112a4eca49bc379002215ac01095a705b205cc19984e30935249e4a38961112d225617682ef0935158648e881303a213f4008856b0042156414e893706ce1584033830f2b4e0b6410b93a68ac3004400b80950ac215642ec82130eae249c4b08894926f204c0df891d03a20d0c27e852d06f20044010836b126e26c435f83272a3226bc89095a702e6126a4d7c011003a039c00b8095135e095a890c0110ab2084c588848b05f526be1bc85bf2d1a26bc8d28536926f004400e80e7002e02542b3855909f6145c43b89af0c36208c3f489370426095c75ac5bf0d4924de75a82511c8e1dfa409c34306f244cc2538813123a34947c9849921da45ac174836890270d0c31684fd1026004400b80950ac215648908369075e08942ec89370eae0b9c9fb8212926f24bc98f8936a2433b34b6144fd833a4f9c27e4cbd937e19bc4e144fd997a0d0c0ce856b004213f4890897b22831ae4a9b5121923a12fc69244fd997a1994473837909fa12fc87a849921da057427d88c5224214ca462c45b08a622a227eccbd11ce13f422d84530d5a22a4689866f117113f665e80110042007400b914111d6223c29b8823223a0de427e866f11ee4c3c0c288c508fa0ebc38a8f50a283125c411911d129e455c356494f892e208c88e87e90a06004400e9157261e1a940c4892f0b7e01cc1d78c71129e44360738e37818a36ea65ece3719793e4e1bc80211f261254884c2f706d13e4e8b5906d06d138de25f83792856125427d886a9a4b0de4008802102e6) (q (ReplayFast.packedGroup 6 0x10a463c8d091a1a0f342048b7a83cb034c66e82270e3a08bc0f2879d051a36923cec1e50e3a08a43ce8645199d079638e8229198e1c740f28d070176326c67b8d151a320b9c17a85db0b4e367c6798d1b1a1219542be847d06ea20543eb88329b4b4f3c63c471d8e3a3362672c5db081a17ea38ec71d19ca16c466382371a21339638e8227044a018c663823518f11c761138ce5198231e46d280d319ba33946af8c9b005e02ec68a8d1b19ee0b9c14e8d9f19e6324c68481e9029e0284029837508fa1c743e788329b4b0bd467b4d9f89da11cc26f8c7a9abf07bc23b84750bce16542b84ce58b62339411d8d1099cb31e42a9822701a633740f7847508f200fc0318ce50425341e0698cdd054a341a3cec2290f39356e11894849a0f341c64c8d5f1ab6331c13a82db045207dc3c287a51926049c1624d5b81a6356c66e4d5f81a633746ad8d07193233dc6af8229198d357e16d8473198e324c02c812701420a0c0fb877f0f061e241d787490e8a032c07e909720b1341e0698cdd054633dc17380d319ba0a7c6798d07060a33626adc29f19b134a6093926a9a4f0a0c6634d1384a61fc43bf4c99806200bc64c41ff88e612a424f81fe81a7034c64d41ffac42580402083ec81a707fc13c80a3005e344c6868d151a3e04d42ee840b01a61d1c32188491a2215d42fd4d1383fe335e3208d1e992b09e40518c9483ff326c0ff827901460b6c0178cf319ee0b9c1758d19198e346ca48858519ad34061778d1a999b15341304cc98386077265ec1351a191e761188ccc83ff09e405181ff198e33dc17a8c9b0f3a346a654c79b0a971ec417041ff84f2028c16d803103fe053c64d41ff83fe152c1304c95a036096a3cec2e10e521e7412d4c7f807e09240494c7b885a2e92637d02f24c131b609f95769847092cb5c4bcd8952127c1f64bb5808258825d6c57b045a168c2e5492788fa40fc493845d15c92eae1df809a954b0d341994a5382620b124f6c0530256020a4ecc03b08ea11e4053964293a7127cab949d1870a0cac23247fb825a101c3fd49cd8b4e524c4e5ce850c49270ea4987930e9e03fa4e0c3cd0812286c2eb8a5285030a044e08dc704f636ca4e0c281050e09e477f42819e3636dc1408ef29377271c61149b989c2111a4dbc7e9239126d660b8381185d0c8e40981de86430c8c19049b3804e04cc04147fb929e0f3480a87fb2df126c60aa8174935f0f2c454427d9b3e09f24d6c19d266126a6868929c931b19bcafe4387879e0e1a4c4c4b92ded1cb635f872c8d7b241c35e4035806a5a624bdc50727a522a601c88a88d1b142c346496f83623ed24acc4ff26cd255e25e949c929f15fcb7d494b85065a021c4c5870711251e13d9496926f07544ab462986c65b7a170c2e123c90ffe1ff86289253093cb7149278b06417248ec03f288905163628144921700fc5da4909852248f205bc0b72bed241e6808010800f0dd400348fb8a32596247bc5172c6523be285966691d706847ff48e78a5e545a46fc0e321e52376042916490e31454af147ed8a22576a1c4c0390711135628687ed09ae135466493c28fdb143406384132c221fb426c88710d9d234e063850b213a42cc9e181a509b223360ae8e40918b063cb1448b180764b9a454c58727f6078a452c04905e6083a451c047074a108c9eb9308911316047cb48878a2e5942427d30b1e5d206640c8d5b1da208ec76e4819903208bc1188d6e903335941198f0e8fe320643f88e6c90335d3474e47f1845208b478747538a5a13e425681c88e5f07bc005801d01620fba380c58128d11a3622a953e8b83416c4ff4561965a19bc5944531a28a131e25c90fc882f0d0c089874a86e71c1c9c341c18c7a589a060c6b30e0e1c02008c4c701820704473841700220dca27ec2b924210dce0c78497103e402c0d88fb50792051499288a28183070420b84c7002203041b989a9031e0de419b973d098a57744ec43738382105c263801101820de41b98567195226621b9c1c1212e131a060c1b11c2e2682008c1c1082e131c00884fd031e4d4c06089e5226a27a2060c47b06f20dcc24b80bd103e208441187c10fd244748d489ed111210dc3528fad030a19943368667097e05744dc849b0b82145c06089ca89fb13f42988497104644748ab938d26a62782298d38513c913f64278bab13ad00462b584170ab2004434683790d165abc36540119d0e0704263841711ce0de47508011004205d427e890b136605948658e1903ae229227ec3791d4213f4298968f197914c61aa85312d1e00441bc8ea1004205d40b290cb12963862298c3791d425a3c4df44fd86f23a8422884fd0a621d4c0eb8e908a6300441bc8ea1004205d41c081651c6913f62028011004205d41bc84fd0cde0e042b081d71c2913f6228875303ae1c6474944c7882e0de447b853111e6131c332866f1d4223ba263c4c70e5e237c20b84fd0a6223cc4718379002215ac010801d0ab2005c3f881d7068220647508e89070223aa40cc68b0d1a442436547f189fa238c473872f11be11441d481c103621484008801d002e0484447809501f201fc3fa8c6d101d1cbe26385311d0e23ca298c8e709fa238c20b88f72ace208c3f484530a160de4008802106f6007400b87f111be14c403983e707d212fc39747f191ee559c411911d0fd2) (ReplayFast.packedGroup 6 0x3bbe120899a99bf337c78244eb8e2a097c75c81d103d64dcc1aa86c5115a1b8c28c92851dde0dac19a94e709d63bc410892330b9e481c3744ef19dde07ac9b9912b22e205c490685cf04253bbe28c824b2e8e229480982f509353ae6a62837126ba053212fd2590e2a4ef49d98eb90efe4f5c75c825f24b24ef49d9871506aa0d8437183150d0e1b9431f82b1056a266e2d8899a9d73097c92c93bd27661c549b983af061e09141279285029a0d8449c8bfba4f20ac212fd259277a4ecc36288ad0e2a0d54091837106d60744371833529ce14649428d730efe2fec09f8cc306aa3c8416587a3203638247829077128e097c778863f1ddd35ce75c8d7319863c441148edea77b496438a8355277a0dc4755814127a21b8c28c928517f61dfc988ceb91ae74c446b94bfba6e6173c12881ed240e2feaa13c74f0f5150062a385490c494fee77d82771e2d4ef692c871527a24ef29f4ce3f27a7395413b8e58a7a33c14ae48f20a77b4ef431f85fd0c1a1c541aa93d10efe4f4c94286e327af47bc6619612a7a71c549de860d0bfa18fc9e892430efe4f3c9b992590ae216c4a6c91eea7a34f3c38a9373075e173c94292430ae14f3e1bd837d088e00429ded2590e2a1b9413f864d26ce4e1e98583aea6cf0d5418a877f0d0e1b8c1b682a923dd4d7612594d4a46707ac9198210a4b31c541aa826524b24b643728d690a321b8c9b3935d1c8e40841a08bd4a6cf1c5492c8650a6bb1c5492c86e504ca4a4c9b3864ca6633c246dd82871e89496638a934d0bfa181c490940703de1c549c392d906c21ae4a50826f26ba4c749a592792662193c14e925927330b448245387924207bc9c3492186f60df44908010a70f181c38a83151d9a4a1490392790b9e193a9c2c6310b9a193a8e6c0ab23994dbe9428570a6cf1c549b985ed03de3aac2b895fb269a4a14766531d8d724c729afc5cf0ae14d7635c82f705d24c5a9a5c6b905a619fcb728662a66315c493c82b70b62193a98ec2f505ce4c5e8b586e6a61714646b4530383de49e2951d2790c914a5e7588ef504ee3c22949c6510b561932942c5190d6a19f43734ecf9d9e09dc76942638bbe098a63cc37b0892004249cc1f118f224e2275c715218e4b5c30684eaa4f318dc00894f0a4b317f438a863f056e04fc09e8115021a0044011966b2b3e013a927c60f25e143960c790e5034d490e00d94dc89d713ac326523d9e3e372c13c8f02a467173c906522f828e33ae152864c99bf09e46e64c8599d6337c13c8c84a433006400680eea42311ccb9351efa466398a8f2c16327c50fbe96683eea3bb40bca4c51cd807603ba8d2d14711ed464e01d88b12dd945ee1fc944ca2cb146424d5143a28643b28a2c60d01d941ae006815920d5450600c800d01cd3cb679682891b7144de2cc933aa24b090489b5123807e083a890c0472df9443e0b18ca4a21b019c12c4d95826e04ac6ca4dd7919e0a141418dd6a213154c94950f39a4e5a949de50d185ea45ea34cc47d156118ee31d86992d11432e00a800d0125429e00c9436a1470ca49f4832e90e7146cb2e477390e61dcc0d24f0f85b6019c04d4eb78d72235a395c2d30cc51ca678782351d6d1c9e21b86a502be062402987270e561ca43c982e185c220a41844d059a0a0eaa84dc8211f39424e28790e6a0bb1afc199505b8a0e1aa490c503fa23a0f1caa9503382ee26c417e4fff9f36421a222c4ab08893ed628792589f273a8491491289e5f3f649cc49ad86a226b276ec2ef2ab93b462bf8033070934d6768812f026e34d2768cd43025a377274ec57b04723e5a748c2331d13009cae14e8780aa20a41e880290f1939b613d812b128e1ece3d982c48d8f135c26c86c7082538d67cf8d809c331a2487b454f8b46153a70bc4bd12d138560f681ef056136ceb51953a9b4b00249514d9f8c22038c2164d2780164a5a68cc7e922a1341e38793d09a0705a455f4d01894e25a267fc1690cee38aa672c4db0c9233562c6858b21d9287e50f91dd0edd333ea8d8e30997b003404b4c9983ba3a0a63dc4bd20f131e600f96c892db0aac77548478ce23d22419c293276601e240ac59512d9185e1028293052a185c074479d84663c6238ec34d259d0fae0bb930283cb11dc23994a281a707941f582db01a6326438e81f70f0a1e9465e82c48e3b034c66343eb81a6349a139c0592b75034e38e81e51a0e034c66e84f109de11cc25484ab093e09cc3ce82751066404c64d8d110b2a357c68482130b7a00fc63c83eb05360f3c1968b7f08fa34023cec0d319ba0794139877f051a1c746838cf70c9232b41b3831684e720541038d0701a633740f7847508f209cc058802300be02ec276847309be31ec3ce4273902a20cc10382090e3a079468380d319ba07bc23b847508f212a425584ad108e33dc11e85bd00e215c41398022992340cc1624847847e09246818c9119fe33542cf812729c920ce1438d14902b1c7468380d319ba12a42558d5f0b7a08f467b471d8176137c38e84ed1b3e10bc0f2847310660934a6282751a2a326c684840d102a05945c3483381761c746cf8d070f392056545820115391e7668a8c791936346468482870262009c2bf840d19ca211442390150e8a20cc0b280d68e3b07940698cdd03de02ec276847708ea137c2f38d5f051a3ce42e7966b2026)))) (q (q (ReplayFast.packedGroup 6 0x2494356854383a6150c2728545094e2512492cc49167224dc627892503aa3074b4295e918a130e650a84e323e1249656a93c11872048cad0807f044e352cb9990fb1b563a2c06289251c9200fc9538de8989339cc5c3904f183a312435681d718e24f049128c38a2e31c6460e4e73a09e30741d78c71209e307462486ad03ae39ca638d04f183a24dc627871118a21fbc56a4c49a09e307438c8c49187248946778b86989331c4624904f183a1c64721c637262531c68278c1d0e3224dc62780f90fea30e450a84fb15aa063c94587790ef6427488e883f118a2fccba591d3170e0ebc2eb82010ca231c47218c9e8feb03e42928459075250343fa4937926e2ce48278c1d237e30e438b851500de1ab403f8dcf222924de8b88c5123721c4c8df86ad187201fc49b8c1d23c6250c2df83a926da31228b8d3bb183a413c8ff8b38888b0674296835121c211147e050f38a5e31348b8917d21e6313a8d5cbc711b545f65f9849710561f2c35c89bf137a0d648d6833506e631428b8cad5017a3132879cc4d21e6322c62850f3a09e2ce4847c35507ed413e84b8ad4a08b0f243564fd1a11e430a34ad1ab2bd61a547e8500da03a0be242ac85521121a6a791c5111cd13bde042957a9ddb144c8be4925a61a0e22449c1eb03da4d441f487571126249423189309daf37ac1718dda8c5f18bc9ac4ecb808a5ae275cc7b32721340e0b18d029d57052c01d81489ca733141e2814a9a9f044c6a74d8bad8221da6a7c34d1a1d2da65b48b6b2d0a2d8a687c63728112a9635c8aa498f30c4c1284b7f89ca0cc257bcec51e3e0a0c6e5483188e64e94b2644eba7f63afa12fccb7055d05662ab974880df01bc92c860f0e2a1b9441890e30d7235a41988519200901be38a825f02b201bc02285b5145e084c1878371028213aa2dad56526aa1b92275c6510c9e0f0418794eb23d50716484830f078101be275806f0e2a097c0ac81c525ae16d43278af71b161d5a2dac06f09d6097c0ac81c50e2a16d457b8d4f24b209fc30385f3286a02ec96b864f18f238ec0eb8eab248618dca789285074a0fa45bd8b8116fa343c5bf4af7828238ea49cc231063901be92c871504be4b5c0ac81c50b6a50d413f860709d62bdc1aa81231ca6354c11d8eb91d3e01bc38a864f0552228c385862d1d760fa449c4eb9847641044144e53a86a0d54091814102760db43278deb05523a7ca0f831c95ef0efc9608ebd07963afa275d2590e2a097c0ac81c50b6a09fc303943525ae13ac13b8af7077e4b0477c83cb1df52bde38a825f02b207142da84eb04ee4964a1a827f15ee193c7298ecf00de0aa41b681411cc7228c1f44e53846e15ec0918bad106e40bca428def0276358c01589d295ef097c92c871502b207142da943509d608dc13b857b04fe181c96b812325823be401c864f15ee3b3c4e98bad1ac620dc09d902f290a37ba57bc2a90e1618b477b8939970a0cf457b44eba4b21c5412f8159038a16d449c8d67005650d4275857b04fe181c96b81230c9e31e44e98ecf1b1716dc1128d138012004c0774c79877e0f441e792c11e45274e02a85a3236524e638a9259286a13ac13f860725ae050409d836d0c9e0aa47678e530af637cc9fd900d077e0f2c9608f1489d708b411c84eb1d9d16d63bf85b512723cac11682391dae13ae2758d6a927308dc11a82291b1613ac77645b59d963ab411d82311aae3a8c275c14113a60db218ed0412909071638a825f038a0ebc942830f00ce056496b91032d92486416c41c598f20daa0acc25f24b21c5427593b302b2398c942831d2b06344c18780671272349c9d386830916477c0e286d9282e16d432481510b6e0f1412a41c58e2a13ac92c93b302b2097c7319285063a560c68980671a464e9c24591df0d060c3c69389390a3211cc96b86e90bfa4114903840321e613e4004800d01160954844818103a207141b645b58db2505c32485b50b66386a689c71504be13ac92c93b3063a398c94283150efe28bc689875723de0d8409f82ae9a2707b493c864e863b0dac4e98d1282b3496427593b30e2a097c731928529420c740ac836b299631e612989d38552193a0acc3612d465b2416c81592cf10c7638a84eb24b24ecc12f92d718f2398ca508939250a14642fe860706e20db4b5183152d92437416c831d0032003401086b92c0a411420189d29cc70d543718371075e1dfc7248e95046e398a63cd25909d64ecc12f87150c921b9498583550dc60dc41d7936691ab128c25285bc89d713ac8109259209d1f7e19884f518f24142275c4eb0e2a097c96b86e51d72013498492390122235418787df028d3ae638a86e50c0e07ac12f925906aa3ae4aca82f306e2193c8b8928524f145c63718cdf1e21414e35c83309d731c54275916519df0ebc9a64cc586fa31e2275c7152e8e28bc1098049007e0024809825f25ae49641aa812309d608942ce8cc519de1c547904cef9d7209e477e8d6319de3be275ccd2f1b823714677c3cf0af208ec2e59053059133161aa8cc506e245c43714cc586aa0bd48b286e325f60db2275c71504be5d1c5178213009200fc809835509d61dfc40c82f522ca1b8c6778e9489d71c5492c812319be36e478a8d671da63c641e78e9084bf496438a825f298a3ae4275954526ba0d840a382811dde3312778ccdf1e41) (q (ReplayFast.packedGroup 6 0x1c648a989d50dc62ce48d98b31018a01fc8f88dcd1162360259cc40f0e323ef4252954122a6501c59c8ae715d22b2c9128a8f068222ac3478ab10ce23e3a59cc40f0e32454c7de84a52a82501c0eb86ad167231043f78c3e967301fc9128fb319de2e424eac611224225e627984f52715103e202806d15ca103ca038c6313aa4ad46328979242e300a4bcc343033a072c9fe897921e647643568bcb075e2e3415d8e5893ab2d1457289d50fde31924eac70f1d05103e202806d280e2ce40e8922d06ce477c202806d13aa275c3568343033a14b4a038ae5081e2f2c0628ad51b7633dc7848b8d228248cc169923b064e09bc834937924833d141428eb0a4774a5c1038209259a49e415a523386520cb413786c101ce010c9ad522d96720744356840500da2b949a98c65280e318c90b8c030686275c4ea91eb081e2e345e582bb1e412ce6202806d280e24b65728b45031e318c9a9913518c9103e1a1819d04ca5bbc496840f05a24b3459c92cea3e33ddc704812f1e4144863288427224210b28f6cf2106ca3c4a8efcae502ee1a3c9db8c0302c638c28ecc34706d146ce57281d514f546be27184f3085146b6152814692f3583c008897903a2042c0888eaa9ceb0d9c73a517d9ae61fc28b8c0db07fa068408380b8a29701e4b428bcea1e7047c008834d21e6504c966511f8bfe563a879c611208b0394aa34e73867239ca7d4d0e906722d22739c6fb0d4137a6306851b123e5d4c2134d05986244d46174c73a31e1e4446f4c7183be3a0a5b2c61d2a99113e227801096372d1c4a68b1a95ab0aec78448ed8eba237a207c0e5247501b64928ad516ca01b4207892491bb038c061440f8a5e103c46e8ae7157e11c440f90cf218a0fdc57448dd881e14bc24b8823223a2374476818900e606741a6912d0972452c0ce834d225a05f40bf89dd13c21c6c6268c5183c23a0a626c111028e244606d91ec91db125c41187e9104242cc40f90cf0a0614bc35486f10c3a1aa4377871b255d23a612b8c7304a92376207852f185e1b441fb8c66881f0b6c29781dd081e23a44768ae7157e29ec23883372cea207c0c2818921b2402c0148195032e56bc0b680532481103e24b881f104620ac80590cf0fd244743e58c5118e234146268b291692062403986bf28fe244448786352d1212ac35285bf081e1ab4a938b0d0c22236a207c14d11ba103c3254c4d892e207c8058fa9250630c40799665184a0f246264d05892e20ac3e58823223a1fa46828b29235e2bea682c4971046447440f900b1f522dcc8e9904498e34e348628b2898a32d1c7d48c2e989b03e43564b8784ca4a6459cc2b5055e05fc65b406d80da2b9c2388823223a03ec53d819d13bf4f9c35691d3151e0ebc4edc8230fd22ce435040fba71a4d4c574406d81f601b44978497104644740ce93e70d5a474c9a98b9080db01b4497c3af125524b61a19413033a5bbc132820105a20a4c07280dd24e61c72495c49710461fa45c3406d892e208c88e819d27ce1ab48e9881f219e2e3c35486f10c3a125c411911d033a4f9c35691d3125e24ac496834328261fa441090b3213a140c036877f2c5210dc35281890d9e06440c986670cda167c2fb936881f731441a08497104644743f4881f16ba0b6c9a98c4d13be276c94180f3030a4b240b0872701f63172628c49710461fa421b86a50cca16fcb248823223a4e340c480730fd21a942df818502ba207c5ae8afb244a466c59882cd2dde47641804c4f968e476c9a9939e989b504c3f4891116921c3cb2793ab15f64724b458b30983b0994b8d4be983a2550a20bc1d1082d2ef6b8b8f2080db0d0c0ce96ef0c22030c46d954d05a2039406e950f00da1c725b2cad516ca2ac44a68ae696cb2b5424b8823223a207c867900b0a5e42fc6028b6517ba3ea48628b1b07ee301a5b2c4971046447485f87e9103e147c3d68c07068a1c3c766929f1a0a1a940c484a5096a2fa42df807307d91eb624b8823223a42fc40f90cf271a1aa458d86f1033a4f9c35691d316ca0ebc24b8823223a474c85f87e9103e2d7421b86a5030a2584333866d2a66167c2e5815f043220dc3d6830895ab249456a8bbd157e1b4437e8ae8937b0ce44de4bf3ae062f3a218c6af045e10c4a4c4bbd8a364b2a5c3c43716731a9433295bc95ab501c49249bfa17e2c6a4a2c17715d2301c0b190bf0ec2447484e8823034a48b409a8e22926f03140d24925924a313456a8937124a31344df86ad1b16208c88e894523a62e1c1d78e66937f2514879971f167126f67e8835d09924bb24a2cc71183a25146288925189a2ef44de8bf31bd2313cb8189be977b31c460e894518a224946268bbd03a226fa5decc71183a2ef456a86ad01da03146dd83af170e0aec6db49bfa71a2ce24dec265128a31444928c4d137e26f41a096ef05a239cc5c3830f0402236c14985f321e62ce40ce9703065e2b54b608c4f0d4e125c40f8821219e42cc37886c90c3a19947e5830300864b32879c94518a224949c68c4ca09f08641574e73928a31444928c4d271a2ce40e886ad1b16392688f91d2928b251459c904f26a630726f4c925129a3132638c925189a43cc56a494595aa24944a296d10a3a31263878444928b24946268937a1e63072492c9250e1a24948b88937189e5a1462844458d7e1112492cc491672) (ReplayFast.packedGroup 6 0x144c70f43738d7e0dca5a2c50922ae42b42404b399f560b620e0c35303824ff400883ee83830d4c0e0811f09720732598ce131cee11f47404b0d961a43f2302d2310c0a2d4a58dd0e1161b0d4425c929886670d440ce833293c300ecb7480e893bf0a54765829693bb18cc00849bf8c7a004486d49999e623b641828f3c932f13c40e34995aa2a17a24c9c1132441243e30585d50ca121d6362970711591fce1e881888d2b14848ae845907521d7c3f993291019015e34a95e900ad1716389881280af015c43a890f0b8a015c84b8b48921f171434a91bf0e26445c864866525e63ddcacb8f6d2b8a2cc243ac5c500ae277c84b8b46899b10147cf40578b8a1a5426691b90d5a1b14b818057057a0d7c3e387e92e111a8e38991168bd7184432544cd8b8a1a542668a3318cd13363ee86ad033a0d34b4289e113ba463460384cd229609949fb832f05a20b4c2778d07023e43cc96685eb18b913362879527018a1f0c3e287c7213a44740d5818922ba474c26684d300e631045c895e1101917ae492820b08aa0a542f984d48b8b01d434a95e90b8a1f7435686a30e2646fc609807f0bd6420a351c19d069a57a46188999132a30bc90b8bdd0d46032c13293f7065e0b4416984ef1a0e4b341058293052a010c5e3860b193e2fec10f83168d471f7435686a3124a30fc2fc876110f613548ae929d08aa304c30e8fc518491a8e29187dd0d5a204461286a31826031490b8bdd0d52143c43a81a502ba264c3af87610e66433c8598865121d264e3ee86ad033a0d344cc899523a606245b980730bae4fcc1f484b7071e073ca7192cc90eb1aa43b5876f0eea433c3f48875121f4a7435292810d9d1a8e287915d07521d7c3b0880d213a134cb1445c580ea30c4291899713262ca40c78d05067a43349a0933f0e2646fc351911b1a06057c60985c509a21ac43578551101d1a5634a890f137e2c3424b882b0f96208c88e87e91042427440f8b5d00da147c03a834d033a44b405e885903121a9435081610aee1b446038b1b0d722fcc196963b2a4e0b3427e84d306120eac4e94b1b93ba2784256834d0e36319c61f914b27ee3a0c16981bf1a0d2c365198c6495f727241ac4695937e243c03a8c2d186201b42818877103e208c3f987e9223a1a940c485bf00e60d340ce912d094e2bec0e5971f01e6047c3568c2512c21184063869518252bee03a834d033a44b4616850310ee208c88e818900e642fc5ee87e90d4a16fc40f90cf16ba208403681bf15f630bc35c832d059a0c248cd821911d22dca57dd29d187e18747e580ca937f01d41fb890f80ea243ca7790971f522d12487c9bf121e1ab48ea9097168a2d1c58d806d08c2256426a8afb0be617e446d8b0c937f243c3568075185a2ca43d6806c921f2ce4483863500ea07741e48b45121e01b424b8821104620ac3f4911d0f96475431d9689168e0d7c4df8697187e1a940c48b0d04762f1c46d8afa8d471fa42f586a2967301d4b918b2893bf425cb428b4892cf06c40ec8144928b08ec35247ad9f3a3944410440f97ca0a5203ac94500de1ab4207892512ce01d4b838aa1019203b48df8acb00fe1c5c1a0943d0f5a2a3a4a2c967128a1ab403a8719081e24944ef8a1509c2138c272950327162b7455080ed08aa03246ea49df92ce2b2c4b380750e322b9c9128a8f11564bdc558496780ea259c0ea89de95cb182c2e9865093bf4f8403a496780ea1c644b38637262619349b685890682277caa6943d2c79259e4b384e309ca4e2c4ef496780ea1c6450a840f124a251435680c7068250f452a809b1a66259c053940f0241277e2078925128a2f3a4b3c0750e32285420789250d5a031c1a0896704ca50f415a82af14aa026c65b8d3313af0024b98496781da25566cb8db9025e37524a2c075125f1c640eb93de907f33bc22347ad81360aec69540fb807e0a4a03ac0750f5a1ae4572840f01f606741a1832d059a362c40f882316ba1fa488e83090d4a062410c8233151e0ebca9947ad80ea2b9c57280fb033a103c6c5894d10462ac488e89de81f701d457280fb14f501d620780750f5a01d403792ee8f5b01bc38a834306aa4b64b8189d501da1b8c1d79439263a5d1a03ac0750f5a318c05e8c048f5b20fc0ce8967081e147441f8c4900ea24bc3d68944925f300c90b8c6480eb275c41f819d081e249403a93e70d5a25644978b8e80eb103c4eb883f124a125c4108c3f068606749f386ad12aa5bbc1668959092e208c88e87e9103e2d7421b89610d4a0624336830900ea51e24aac3550dc625644aa836893af103c41f819d27ce1ab44eb8343282624942868c4f2dde09949c582d105a613bc59c87c11a0e047c9668c5904160fcc22a91f29a0f09942969299056a0abc25384b90c6246acb784b3990ba1d8435291d3031216fc59c4c4f881e24945e7c6ad018e03b46d3892d9b760d9c6e6483f925a125c4108823213a44749a98bcf137e476c0c7939f107e4e825e7d353125a125c410840f124a313c61f8497104644743f4881f16ba2f3c8d48b0d2dde1a940c482cd0b7e466c0399568979f0d0424b881f16ba2d245e792832dde099407982cd209e0c22677c4f309ea0cb261fd0b3213a4f125e5c34706d52e363058d069673591c5c649d5868e45fa207c40f2d3a103c289840500da0d540eb81d50d5a))) (q (q (ReplayFast.packedGroup 6 0x4bb2195c50f0cca0ef49f6818d2455043eb4281d32bd201ac19583551376144425e810f1f6e1dbc43793c506e628d2087c34d033a343c96486a706aa26ec2878511097a031c469810f10ba1d841b98bc91f6e3eb41f984550fd64b121b9c34d033a343c96486c10022144425e847327ee09940f882d11a0e045c966962519420a4a195d5e900d60d34369881103a6342c25e922d033a143c28891b11f6e1f1c3b7886f06be0cac45d8a35057228941de912902ba46dc1b981a4877b4964288852708e6199434093ed29e220241cac5f30713173c325432b869a549c5e48bbb0d2a01fc22c80f31af24a640308094821f549c0628eec80d701acaf4810f06560e2489d818f2b2e0cec3328ea509890e261aa8c0d169e46044dd432b821e01ac0e9832b0cca0d3468790ad2bd20d546068a6b137631848da90fc865757a408781d306561a84b1788648657303453593270d41043eaf4810f0712057419586712126063c898432babd2043c1954389abd2043c89486650657463429e90971641043e28883951c2e57a403581d3021e05741c4867106560cd475083bd072205f402584bd283636940ce8c011a4a149c239835506260cb436186c11fce49e4b35908907660fb4aa68093042e094a195c35506b20cac3e1909d219e069493889bb018e290a1dec511021e0e54750806b2452155c2a98e1702fa3694af4869b1fde0ef4443c34d1a1d0e26087815d07110e56087815d0cca0e267da876103090cae3e28358821f06740e9806b0a2257a48948c7b0cca1b0432d810f066a0cb2087c3590a1e0d543e187c5219e427485992710d9a26ec26c93c3231a290a035c4050a5e11ec1aa806b03b2048c08783bf280a0e2c19590f4821f0d541c484bd1a4a1444600810f2bd2221c0ae83952619221e1aa95e900d6076489486650d4221943e5938916d101ae035940502ba43d40ce83892bd231f44438395866a0e52035c19d06aa12f469285111802043caf4852708e60c4c63e899900d5221eb0c832c872b0d6485c95b3181901ae63e95e9033a12f42888c011a4a149c3659129110e496c1ca866525ea55e4ac992f924e6008c7f7806b039e0cd44b2ccfd0d410e261aa84bd1a4a1444600810f080a14bc23d91b3077e50141c590f525f60764091832b92ca0c64acd8eb11e823cfc234832b07114bee0ce8355097a34942888c01021e46cc87a961918fa5c3a087d44b09ee067408781d8a36731f41aa8313097a1444af4852708e646cc0ce92fb13330d34196930b0d82385c0be8998a5f746cc63e84bd0a22300469285270d9644a4443925b072a4bd4abc961925f24aba4e6c439139946ceaf4835525f605748d98335261946ce287835923661f0c3e28671219e427493881a9031e2c82986cc7d0626144425e852708e64c2c70b819f02a20cb4360899990aa2662985c511097a1244b0c832d09ea5a949d28428a5f70d540ec95e9225219948d9833516d344a4b0c8c7d16d20cb28d9c3590f861f1480590cf1f6a49c498391b296d312f444385111802349482891292b264bd43658395097a221c63e83130a4e11cc46e88f729e656a45b496f10bb21fc297cc1a107fa312a355c7f70d55250e1d48942a5ef3edc3e352f390fa430a977d2391fc54bb68eb81a4a5af1a241c88ea0a5970d4c9d552c98a2211cc29384f9256b02dc19752afa4e643826cbc339069a30149fb86a7059a365a92cc6892c3d1b4e308826527ee1b4c14a923b85da44a2919c2d124b5050e0888fc5028548b60b888869ddb33c43e24d0f823e343a087c51108e60fe4776810f033e2444b22905099e3143c84e90b32e5e3902483c635069e385434b863b120e1afc28b911f19e2192c66a8b528d570fcc35552218a321a1c75b920582e243da70fc5590ad6387a8fecda311d217549af493d8e0e24f28f8c38b0855477e9068870a367058c59051aba5f24144776513bae262c7a4eec26513b91aae228913a89af17e406686ab2772135caf6516186524fc4197514b8fde302a898d685164139467288b4ca2435a1458050ffa1f22cea7e8c3391fa142b68569128a1fb031cb0450e1833a0d348704bef818e2fbc7ce50e19b464b3a404cfe71011436e1c984988863125c411911d103e433c5ae8339137a216418590c32b460c1c0c4815f08614336272818d22c142b60ae9710a09f43e48b89184a05b01341f45007872212627e3c517022245c41a68cc525323eac0bf8fc500463f946264fc583da07bc157443f88a210fa476d18f22b223b27e1c5132cc53ea6008866a9f1f139427b94ae9e63183c0614f2f821a19aca8a820b26f5237630888dc9ca35a145a54db9818e36e270fd27906fa4dc40084db99e5e0692310c4a71231187e30f86212059365e83a90c29b17099410582949a672f4c15c8b949a57190cb364995869a4fdc0f889949a0b1a9c8984cb387023db2633d73d26ea2d32631c1830266069a62ecfc31429313e100937a98930ce4aeb915697170ce45c54c4181ba039493992ce980f047cb294c05833a0d347e3425183da07ac1284bf38a46401c9024be58fba2d3a4cac265033a04441a689191f560abc19782b502fe26542db8fe6971705945c54919833a24625e7c5d70ca12e463868fbc971f19fc87f4b49a3fa5c924eeccb32a990dce14386ce81830dcc4ee80c0968f) (ReplayFast.packedGroup 6 0x2bfc61f8af88a971b1c24b882b0f960d7c411911d0fd2208484e881f16ba43a419a85030862005c19587af00f2462c42c84370d4a062402b815d0cca251435f92e5094a43e48668fad161239441bf8bef0a951b1e0038017169610c497284a50ec6424c00380170f5e2c3c2528763057a283c8c580570a1e10c4737890716662cec61f80cd0bf221743b086a503120f4445d86c72c751d8e8c58057000e1ebc00b8b0f06be3fd43b187c50cca057461f90fe886334cc0038355002e077419582db195610c46998497104644743f4881f0a3e2d2400b832b000e319c42c83ab00ae057481e8b369a67001c00b8a3316992d260038355002e07748694017802e0caa48bcdbb07ef3c241418eb0802f001c1aa89191692005c9ba891700ae14646cb4017869a2d240ce8355000e24640be817f094e0fdc35c8da3002e1ae4197826f04e20cb416982cd1b461ebc0038afb067227a4910805702ca455c3b1875f1a660af45ae8a6906120f1410c91fc802f0b6c3d7800712a62f4c910801700ad2d261aa8007123212e4253834d033a4b9475a8b4906aa001c48c84b925ca125c41587cb06be0af427e8823223a1fa4410909d26ea015c40f851f096e129c3688fb70a2e271c61f963b14d62e5c2698e6b0756311a5a4c7af000e0d5438d8079092e20ac3e5835f104644740c487e9103e2d7442c815d26ea015c3d78b49086e3edc35289450cca138c7288eed0a97086416283090a961e9a75ac00706aa246425c92e515f63ad41aa8007123212e497287af096e129c19c8c690a1e462c02b8fb506be549c6998a691cd6353c7e38c4518be271c22885f9019a1b1c8e14fb5a316015c00387c50f8e30fc7db851718a93ad63d7800700f25a145e94e5180e616fc11d8b8f91d21dfa195c00706aa2e3c72890b9065539465c78e511d6a10c45904eb5817a2e3a728c49710461fa4003835512320c4c9ba86a100ae19946cb85191f692e3e5c7800706aa39441fb8b1c9ca31bbc0038355231a39448278007211d39461fb8b4a971f001c5c78a3318152e3e0b18b8f000e0d548f480570a323944b898b4c9ca32464253817d27ea25a25c7c00706aa0c4c7da4b49892e208c3f488212166207c8678eb5279127ae0be8199225926561008254922f19943438b5500ad1ebe4ca8e51122e125c05e882323961eba48bd097132a3944359800704ca0d3cb818e97065e504c48b84f513d62e3c5a44e51932a394424b9375104643f402b50b9a6ea015c21b866510b2057400383550c6a42e287ed2e5094a58e47db4e51a12e394285cc353215e44b425384b924ae43da857c4e509ee55b487b4e51800e0d541fb92e503ba2d2c252918d23162c7402b962d2c72399c17594b89b2f129c91390f6932b26546cb8497086e02f441186650f5e0cd48564d97a12e001c35c9703169a5c4c00b8b1d00ae183c8c14995932a02f424b88230f5e0cd49ba8057000e0d5438d96071f6e129c48c8c98932b425c0038e51215e001c1aa871b1b2e27a44ca8c50a15f001c8578c092e2631a2857c007231a5a146054359892e20ac3e591cb06b12d2631d86b904ca3e9c5a450ad9f1e3f22849c63b069e18d457e89dd05722c3a5a4cb491f75413e8ea8b4ca033183c7dd4fef9ace04946f9471d833a1c727dac71b1e953cbe9fb82d304ca2fec3058d8a9ddb43e424c89c706fe2fba311c5a704363a143114ed184ea09dc13c8e3f267a369a237c0ed0a2e11ba624d30905312f9687c901c9717183432549eb800e0d54195c1dd0655167e0b885172c550f0e284850d1249005e8ab875f168a2d741ba94290785001e0038713002e167c02b477d8e2643222cfd743222d0f0e0b28509215e0ce462491570f5e1d7c39994b5168a21f45ae886521861bd418586a50d62167c11883c2800f005c02b8b8b000d19a610f8bfa87870f0c3344007a12e1df400395e917ca29aa3bed18b0ef9001e84b95e90efa001c8c58b4e800f1df4284846b110e462c4f58c6102ca45bc0c285210ce62d143af8761101a42741d483ad035206940c880068efb005c02b46ab8d561df2752d085065d005e92280169d3b4a944ab4e1f897a14449d280e91a4e1fb2312c5a70c49385e9e7940a9a4b036c80c4d0b8aa64eba3fdc02d0ff5341e09e92e6870f15e41c34989895a262267ec233292930061bd8e1e86671afc1994bc980563a725ddc40d1da11cae360872a916304ec45841e58b2207925b4c2ef2ae112062848480929f00b44a74abf83ae5a724a5c57b1295266603a8abe923709449cb48d789be5c323b8c50b0ee12316a0988d69177142c96d482d80b220b2369c57b24c91a6e22893008b4307bc9da453d8a1e23121b9c3392a010cae1aa810f8626399a00bc017201d01ae7cd9624802f28cc00b95e900d616845a7406b802e57a40e98a6b00d6144425e8fb70f8e0d7c1a682bd00f21b4c1b9401780d657a40879685002d00867f394f12c39005e1aa81d9093a12f4293832b137614f400b80210302546234ad3f704ca0b4479782b48a7b144425e852708e6425c7db891b0f8e1dbc4378359278a0cd458993f704ca0b441698f2f055e0ad4320863111b61a6cb7843bd833e4144335821d056d0caeb0780110a2212f484b91b11f6e246c59b87c70ede48941af938922421b4c589832b2252413c0ae810d010a)) (q (ReplayFast.packedGroup 6 0x3b45f58ca528092fae51f8beb00fe360458bc03b251e039a56ac77307ee001c5ef88d3893a05dc58b8bdc917712745ee477391a61dcc1fb81631c66135445d9275231a34cc5a548bb91a61dcc12e83f702c638cc26a827518d232ac33881d11f0a22ec9d680432871234e12e83f702c638cc26a8d2704ea35546e680c5188629a23b9c3f702c638cc26a800711a630ca26ac49d02ed0fde12e877307ee302c604850f09aa42c460144d584ba1dcc1fb84d515aa349c0038bdf04ea28fc6aa80c5199d135612e877307ee135456acb1d04ba1dcc1fb80070c5a2f7a507c007068e2f7a26ac25d0ee60fdc6058b1d147e302435484d5280a2fac03f80c504ea2b546d38d45232600ec5074ad598121aa426a800717be0d9c56a44d5947e0314287827517ea03b42fc84d509ae371c22f845506fe19145f58bfd097e400256acc3b280a145c13a8ad5226e469256aca3f17d601fc56a91e31ada2d9c2df8a29807628a261dce37147d2a0e8838e2091774fe40b943f7917630ec12e8a8307ee3964678816304ea05cc0aa8e6522ee443c16f82871c7e565473e4cf1808600f40a643f784ea0d9c88780bb07ee56549984a839176058c5414c3b9176058c12e877304ea30ec62180c51506349c6aa8ccf9b4e0d9c6dd4a839c260d9c71448bb84ba1dcc38d47af84ea001c52681e1018a384c6528da68ee71c643d7800711761dcc3d7800717c62f847f987ef16291dce00387af0ee622ee0bb8bdd02ca22ea3b9c0070f5e2f8c5f086a9146e031413a92ef150605746938d551b5a1dcc6db4a83800e2f8c5f086a9018a33c442e8a8322511ebe0b187af02ee3b3471448bb8d1e333a3d7c7190f5e368c3d781631a6622ea6d1c16304ea001c1898e291fe6349c6aa8dbb018a485c52747738a1e0a1414187730d9d365e1178ea299572d348c88c68994b349c6aa4c43a42e299a61dd18d18d12c766d18b1c97170cf462d4a1f8aae30ea3b0c6b906864fe489990c1094e19f44b4432b8ae249e42d68b8a861b001c06280cd148d099e9d68ec684bb0974133830d0656063c5cf913511590c365e98ba3232222b2133c25d04ce0c34133825d0ec2302c50f8cab1819287e287818f22c601d47918a43097a14440c796a31f6e1dec3b7928b035604a47a0476184ba099c50f8163031e46348f4910f030a31a403a80bb0ec2146484e87b50352143462a8619053207cc8e782e4986b2da4a0d4a1f831e30d450f8074986b058c25e851104ca0d041948c350e2e31f261ac265188638ca133c25d000e099c61a832b17bd30d600387ef06565c1c5f0432b82c634ca133c25d000e30d40038be302c60cac8bb93e30a2212f4332833528364fda12fc26704be0ad2186c34104ca0ca41668faf09fa0c3262dcd9718b632926d1d14b1811365e7338f4b06ca3cf2699c18f0ec62e643b591b68ec70cf488d406b88e601aa1cdc075060b1c6424e425d84ba1d8c182839b163a5c0c5cf439b84ba1d8c1828d33161e1ae438a839b0a324cd2699c25d0ec6058c35c8343033a0cb4aa28d33073638cc9428f989a670d0c35c819d065a0d9c766851922664fe425391f912d10c161828cab8e2e27a6b518f4a860b1c5c1cd92bd02c638cc9428f991e960d8418a8ca51e963cec18291771dd6199411e93a68ec7001c065825d0ec6001cb8380ca905710c450b8081148910c603f807d16d90976415843113d22c74b51825c994b39d47b147979fce3a9212ecb9f068e5b34003819d194a089c1b58b9f1e120b0c3d1826520363bd412e87971e8e19047a24ca5947e2d9c03e8d6d04ca432c8514c4386525b14a0d49e9905610c44f48b4b242e2d324f4cc4313d218b453349e99886485c2878bd313ce27a453486710686329418a96cc994b07441a1913327f2042c0bf95150406556c9f64c7ba36201d2621c163231a01e463491e900ea31ec62191b118a6031c6524c7b82c601fc0c5875f0ec21ccc867909d10ca46dc0d286a50de2031c2df861d0bd6314a5b2c07502ee2c5e0b28e328f8b05946dc443188621f1458f8b210a1e2d942888bef1e46282458b807f1e46282425e87191f7a31ec58c47c58862463403c8b4f23d201d425e8fbf02c631f47db95c10f8931ee74e8e1f23ed319e0bb868f1d9a33fa5f7c719142910c621896a316912d968588074969307548ec4af986865b32218c1d50861283e0bf80949057001c45d882b18662f7c469d217186922ee0038b15165a485c597482b800e0c4c415805702ee546c34781651c5520ae63e8511000e032c0ce834d0fba0cb435384f30d8231ec0ae882b17c228dc0c2876119e2234c05d8fc317b120ae2888c7d033a0d3419686c118f613cc3d7815d0fba001c06584bd0a22001c90b8a4f1f6e1dbc0d280bb018e3f0c61047cb9f6e21f23e2c76f10fa5ce23d7c00717c6463461b4763ae062caa363c19f20d9152e0ea8e8289fb08645b24431a3d245d403a43eb9e9a36021cdc3eb00e90d6628790aa8657001c5f191e91861005e0638b6e800f425c195843106b2001c00b832b08621bbc827432b8d8e43a419a854b086218d470a849710461fa421892e50d42199435285bf0972129435f84fd223a207c5ae8821002e0cac42c91570312057402b8073093242bc87c83790ec623a410c821d06120b340ad905d04e209bc1cd8b528ec7) (ReplayFast.packedGroup 6 0x4a1430d828f2a2a0b5c198462f9522242411a8ec687af36042da8f771e42096c01a8ad71f022f3c328864d080e2a447b68235045e011c1ee83d71d8e3bac7a590a1220e0aa417383288b6b096c01a88f115ae23cc3ea8acd15ca04ec01d8f772a2618bc2da93091eda0f2c7bd85890c7e3f9c2268e1700ca48641478bc705ae1f7a2dacf771f02194420385b4963b164c9604ae59b02096c01a8acd1eee1fe61e883cd1ef616d6b068f6c88d338241cec13d1d05096e01a8ad70faa373412d839d0122021c5488f211eee10247b694431ef6193c1188cb71dd50e766e6803515ae1f540918f77028e10247b6846915463bc4a1c839d174a528491c44699886360212dcdcd04b600d456b8f7704c7102c2048f8123423db212dc035159a360412d8aa3287240747b68169879a3dda01ac7d5024612747bb8169142a4f042348141027a3c846c08e0900a616d48808e33006a3c1474b82631f060aa4775822f1d0e39b47bd863f1f0100d63ea8169278211a40a08d81093a16d48808e33005204f47048f21077e02ac88380ef1d8e011c11a80351ed916d60b487d5278211a409e8cc5028236047908a1509c61394a7484c1093a2b9406f80d9206e54247b691d107d20ecc82f8265163a3fa416889de88d31f540b493c103ae0efc7bb849d024637342da8091027e2ed47908e0908d22aec54580a10ff20ae43a080d48b6b37343ea8169237e048c6c0802704b63c840a3839d1e0a337c05180cf192a1cfa1cec2a50c9a193c13885890c35096e6528dcc82d31f540b48d8117ea12740b48d8121f63db47bb8dcd0b6a2b1c1e58f7b04b62a74a62943884b71f5424e81691b0243ec7b68dcd0066096a0b4cf210faa3ddc24e839d1b9a4b547b6802d079a2b1c56584071f022c748808a9b1c6605a423e8e831e962aac7c281d7027a0bd455c8e091d8e0ae401ac0350e6e27b258ecf77079a00b40918275051e0a447828ec7046a34cca5f8e09000a015409e945d1dd6471c7c182a91d2d0e767bb849d163a16d456383d1079a3dec7b685d507392fd60a08e8284b7048c12d4b1d8b6a2b1c0408a8a8fab3c843ea8da31401278610f860b1fcd1f567908ccf0faa03b46e68dad13f627cc7789439050e00fc7c096950bce165430d91bf25d252844fc8cab1ed91f566678f2104ea36b44fd89e1142a14447bb8ae5176a37347cf803b163a382462e90371e0a27f47b693910872101c80d8f831f021e8c31f82910faa0b125dacbf508123e045da8f6c93c336b413a8ccf1e4236e46e68f9f0076278470480e9044e09ac75c8f049b7336b42da89fa9b5b3c846d1c32b1eed333e7908d81199e03b46e6813113f627cc7789439050e3e042ca85e70c3646fc2da4ccf9e4232946e68ccf2e0e28542888f77065627ec50186ad163a3a5c19a95e929f6281258ec26b051e03a47c08047163934ce4f694c72721333e790849d1eee4b541958f6d13f627e4655c3810d5932966c08f210262310e013825b84ea099478280a304b6407c0674bf588163dda5f5c9f100fe2a222dac49d0b6a3dda5b2c2a51c1104960508125019d2c762038f6c8b5348e47b6405d8b52017410d4639812247442eb86388b6b102c20485b495f7537c9fb4a5588fa295256ad02f20492a0e9358eea81d709d40754a0f807655da4bbd187022a18dc226891189c2128c8d348bb866e2bea195c135025e04dc19547d59ef608dc76343eb846208a41178f7b07d63b1a3bac07f17011dce0408a568ec329dc53a838114f51b6633789988b6b3e04b008f6c8657382471a8dcc8513001c286850f1841099e8378b24835b14248b4880b100a1dd443781ad09b24dfa12ec25d04ea0fdc362832b1a46347c3b082670ee605dc6d2801f08f6146424e89770512440c0218405122216d4b5281551d8e3cec6b4842320d23db436c80390faa3e123b9c2670ec20cac1fb80071c6605943b9849d00de2f7a3b9c00716ca2f72133c76106560fdc12e82750ee6349c6aa8dcd018a0334133860d14751dce13a8e3302ca1dcc5b2849d147e03146e680ed280a2faa3b9c00711762f7a3b0c32b07ee09740b18e330ec20a2402181732d4a0554ac6476186560c4c7a5428984ea37343b0826784ea3e04372828904cd1d86aca943886570cac1fb80070e261c545ef432b8ee609743b083f70e261c5419549a182e65a94ac047afa99a39f2245c34119dd0cae13a800713420cac3069103183e03341898dba865705dc28c801f1b4a09d45fa910300862444b528151065648e48af967a86571464a6d8fbb08e6122c341867d0daa48441fd832a8ee709741fb8163141e388c0b180570ee638bc3d78285050e09ec28d8e1d15065a4a507c2750a32388c58e8275050a0a1c70e8d99247244dc8b247af84ea38bc14282871c3a5a4c89b8fba8ec3058c1fb825d0e261ebc3b0817715aa01d23b0c25d02c60fdc38987af04ea14645078d271aaa2fd4aca87611877076c601ce591b4e0a0c71f47618a321d845fec367122d2fd613a8e470d7259ea507c51902c609d47118a0f163b38bc36d91652cfe48e46cc82831c39283e13a8285050e09ec70e8a0f1b312b567118ad50ee638ba56ac275050a0a1c13d8e1d2d26283eb7f8e208ee71b6c8f043f78ee62b541fb8b6504ba2fd47918b1d03a2283c1b64bf584ea127451f80c51b9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3db46e68f7704b60efc3ea41099e4207f404f8ec71eee04246e6943900620de47b6944323423dec1df894b046e518c3c4878b1f061d1440e9059175a160a1bccec700620cac0fe840901ae1d0c3c388f282133c847bb832b1d8e07f404f80351f3e00ec70483791ef615ec11b840d077e123407680ef01220424699448d84ea0a3c78280a5058a1e9c3d1883b203633342e5440d9eee3dec0fe809f006a46847b683cb158e4db4473437983fa3ddc7638f21013e00d45fa87df01d907f66c0809f006a3c840fe848d1b9a3ddc317840d1ef60fa411d8379174a12fc85a83ed07661f5c2c2854d0bce337a3ebc62f077e04c413a87f8881b36040fe848d1b9a3ddc317809f0b2a07ac79087d7028e215c31f93cf081a337c2f3861b0bae1734b35920d08820a8416995fb262d10367bb8f2110ae36040fe848d1b9a18bc20694811ed9215e6c081fd091a37347908131004e027c13a828d0c4a3c1439f80a3203652446dc47d79eee18bc7908131013e16540f5803513f6223c20484531eda27f45d2804d07ba0ffc2eb863f2cd655fc10992df0d020a3427084011e962e8487b462fa03a3db420483cd158d189613a828d019e028c782448d83fa3c846c0809f220e0a4402289091e0a50545828e090fae3ddc24683e911462e941d985850bc2193a2c2c59503d64dbc30d454d953a114c54f448d8c7e09047c18eeb0bbe10e431241fd9e42360404f8d1f1a463b1c11a854d024607f41df8f7711c63734a1c8c430c5e3db43c483790b26252ca30946f1ef6161416d83dd1f0a215cb6481f10cb63d2c8fc86910b5a12342b882d9033e40aa471cd810a9a07f41df8ec71e4232a47bd83e9008e238c13a924927a1238e11a802b11c62f22654cf771e423b1c11a809f006a32a413a93d12486486468994150156008c02391d11fc234ce5458453151932a60918d331d8d238e3c4873b1c6d07f62a681231b023c8476382351eee1f5c6e69439028e07f47bd83d1129618bc3c441fda87237340918f211d8e08d40fe87f98c5e1ea416241fd813e16240918235005600d422e8457079a23844718a8b01ae2a745698f6d0e861d14300860f0226173c91487870f524d0c56c8a771c6607f416590b715b51f5e7bb8d810ff200d456388e709fe221c9a78a7512fe2b422a6cd811e423b1c11a854d1b9a50e409889f10fae0efc7bb862f0f12252c2eb8f7a8faf00d44fd89f908ba3dda2a6cec71e42360404f803501da09d42a68f77065627ec22989fd076234cc731454d9e4236047bb832b0ff227e204fc09f1b9a3e0401a8f21050e3ddc205864d0ca21534a218f6d0afe2eec22b863715a5153604f8dcd1f023c841438f7708162a7414c86510b1e19342a681231b02051c01382ab01ae3bac3a1822f202a2a2c4a782030bae0e847b6454d9e42027c6e68f811eee0cac20589fa88d30a7c324409f813e2fd404f8f9f00763c8401a80e9015a3ddc19589fb08a64a1c4fe409f9e423e046c0854d220e011478291bb013e1f5c7bd823b1cda11a23ebcf811e4236042a691071e0a01142c787d7044e08bcb5c8eeb1e960bd4173959d1f0a3cec7198e351c1232a44a34e35855619323ebcf811e4236042a691071e0a46ec022809f1eee048c7368e090c9a0aac775805519560b141df87a70f461ce480d8083000631d204fc0350a5e03a404f80a71c1204ac02989470f3e406c3a787a301fa06c4163835518e115366c08f211f023b1c0158235050a1c043c487d70e7638d4790854d077e38de4f684689c6b36047c08f211d8e0a1411a87010f121f5c0768295015603a40238f6d129e3dda1ebc3d71dd5387e2bd85a3175a20dc41c902f0f0a086c0008f968fbf0a3c782827528863db43ef8db98c7e3e0a3efcdb9077e387c11487de9c3f4ea4454878508c241ea6dcc03b1b5a089c114809700c63baa6d6d3a90f0640bc80d96d920ee3bac70482472821368e016857913da456c6464d33877e08d4015863f0bae3e0c3bf828f1e0a5174162800528f5333e20388a8995740743fc8f6d005a514c4a74ca58b46172c40e96da8c4b49847428624991332247bb4c95853a3baa62ec12b058915367c08f77129e3db4b0686508a930b143d387a31076406c13085490a9a172a317c0270e8a1cec31780ce824b009c09295d913d9096e7908dcd1eee04d462e82751de253147bd864f04b60a940508e0898bb102409a80331776035c2a485790e7e3dec80d8f3928a23c124b6c0a112d92eee019813508124cbc06b496d8252096a4a4c0550b0725b4704440d877e3604098840d1f0216540f5803306fe3ddc1f4840901ae1d0c39f901520360e142a485831f0a514478285e7051a186c2e685d7129257eca1f440d80660a1c2068bbb202e035a621cdcd1e4204c40198ec7287208d40f194bf0f120014a4d4bb5854a3e0a3eac03304c61f543a1873f202a406c5da8f7b0af20f2c1c24bb58c7e3ce47c18ae59e0a028ca4848f39d8e078c4a588f28fab04d413180d68c5f00144d945b586763d8a1ebc29d1c11096e1e584090af251aa01ac7d5006a2b5c12d8f210b6a0f5c0488a910c5e2424763823711e708a47bd87df99863baa317cf771f02194420394431ed90f5e3ea85b51e42096c01a88f111e636041eb862f0bae474432783a50b26011c45185e107660ed42b88fe720a2) (q (ReplayFast.packedGroup 6 0x138c81c437d89ca4b4a1bdc56b06fa26fc1bd48e387a22e045be845b1431223e4478f6707a235da447c3cb079a35ea444c45f08c22e02115c22b1acd215e7f78db6908b053c39147df847e08f43ef4841825a37ca3ecc07f15a11e263ec8788907b1b6456143d783d60f5a41dc52d2e7520de93981ce8ffb0ebc18788f68ff317742ba8ca48fbf53ac1b547d9826e04c46e147d78b56163c2ec47d59bd637e416e8dda8a9315246bc812f1a6d1b4e3698dde8fa328a412c479fa4d2128c7de4793804e020a069c0d319051e2669781351af11d666ca8d2f024e34da3a7c5db13991d1e1188d5c8e8b04dc73c473f9a36342423e8c9a8e7b406cb6c4737a0524982369c12b1a8918be7a1823b1ad918961428f788b6b16d46a9823b1d8116d611b82351af5169e513823504523572227ce3f050a39f21bdc37b089d16161df83a08b070f3c6d1454d877e0f34b068f688a9304dc0958e02891b04f41b842638b4e272ca4c40fd83de3f9a078c0f118b9035e1f0842a81ab0efc39c89b31eed03462c38039045601541e696b52919027e029812d01fd00d604f80fd01ae00fc2ca803504ea084c051c2491e9500d67908f7704c63dec06b80d101fa027c01a8405091a373409a85491e0a028c06a87450f520b1411382311dd6018c65b45498b2a00fc14682a50426382411f8a82891b101421189091eda089c11f857907963bac1c2c5a30b9620dc41c902f0fa2086c000838481af03447bb80fd006a3b1c1318f7b01ae50e49e8829f054a108c7758e091eda0f2c36940d79d8e3c841318f7b046e3ddc07e8035080a035a131c0fd0c7e03467bb80fd013e00d4068827504c65314327426384ea3e0c79084051a3e348c763943927a2108c7b680390b0e098c7bd823703fb0f2c0fe838484c7109420e8321198622c415b40d19f0603443278f7701fa027c7908035080a3ce4a628f050522177c6e69451026a028c246879e81a33ddc07e8f21006a101476380d11ef608dc06bc2631b9a108c4d78f6c81a33b1c7bb8f211f0603f404f8035080a0344775822901ae373421185491eda3c1445483bf1b59035e01881351922035a2a4c28f0efe093c7a54547827e3a0a246c74501a903f607e8650881b22c470443d78b3249e21bcc063047e32da195c03f00c608fc04940fd81fa027c01a824d065619342d596d308550cae04f80fd298a09d4126858f1f0200d420280e305163c142ee8f771e96242cace89291f0a43e47198fbd0afa51242fd8f6d108a40544934263826a00c4839894a84b717749c196da81fb3e047908f77006a3b1c1428581080a03f47758229024a3e0c0b68e09054a3c142ee85fb1082211480d878718ea000c444416d825e5394162903528a9049611482850b0252b44208845205e1e1ca468001111103f67c08f211d8e0a142c08035080a1934155829f1c123c142ee9011128d0346661809f9e4200d42028d81013e03f409282751eee04dc0b68dcd19be096c7bd823b07a20344704829d1d123baa068c02701425adcaec80d084b7360401a8f21013e03f409282751eee05b46e6802719be04dc2028d1d1a4216fc12d8eeb045e098c7c182a51c12028406887430e4a01749ec4263845e015401a816d1b9a49843c9873b13660f347b681092025096e2f3859503d616c4120863f224a404c9e7829b0ae20b4c677916b085105b609b842312123db4113802d079a05b47bd857913a63bac11e8f4a824b03f404f8d811e4200d42028f77026e096c6e6802701ae1d0c39f87250e72406c131832b1ef608ec1e889b3024a2522195c0fd006a027c7908d8104b6373401384051eee04dc06b87430e4a1cfc80d863f04c737346c08f211f0649847758ae51f063c846c08f77026e0a3414e8e09028e594c21c8a2c84b736047bb8137006a1014211829112123db41e6825b07d22a6a12dc02d044e0904775805501061cd439b902f0fa20e142a3821a81fb36047908f8101fa19346e68287004e00d4202813101ae1d1c424873f0e861c9480d8bb31e0a515414f8eeb045e523c5b240fd9f02027c6c08f2101fa09d48dd8f7704b60a7c775816d1ef620a4a398cfc84b736047bb8137006a10147c1825b2026089c0b68f7b0aea0f446468837107a40bc3fe92612df20f5a12dcf6d0afe360401a840502da3dec11d96c72d2e07f6b258c8c81fb03f4328809f02db4d747a540fd9e4236047bb81371f02027c01a80e305163c14326865102da38240298947014a39b43cf901b045e1d3c3d186351dd603f41638a05055216d20b6c09f1b023c841558eeb045e27c4084c24b1e95027e6c08f21006a1014763802b046a027c0848dcd287204c406b87450f52294a084cf211d8e08d4015840508463ddc7b681370b0e0f34454838527a21f6439e89ed0106382402a8c94813f3c847c08ec7050a3604015823511121e143d28c88806b07f404f80351e4204242ca803f06f23ddc195826302da084c04889fb08a6193c31b89fc82db042420681fd013e098c1df825b1eda2e9423d8dcd1e420de47bd8f77065600fc2ca8275051a3c140518549044e5a0c7a582db2b3a0b9c7198f3b005e053c312875902d9098e2068dcd1eee0de47bd810903fa40741318f6d07962b1a206c379021207f404f82911212103404880ec86f3042479081fd013e5314a2182750522) (ReplayFast.packedGroup 6 0x3f323d4c5070f512ca60318098899313243b1498b897a3fe22e3c66f0b8d060e0b2818284bf3f1412f802291c3262c00388e094f72ca40038a7a96cb282c00389ee95cb2c8c0038a749507291400389f894a7416c03a4a2d9ba6361c0988f269367350c72f82391c75171e2e3916687df4ff41f7496382ca258c8ab47df87fa03747e147a98a1624923ccd52726361f1a3a4c0c50e7705940d645df818a439226bc50f09ad169e02b899888cb117c568431d889a112c25184e10a7d03fe00388ad028a29ba06ac3d129822f2201ac31d1b0200d400380d51e42169c39d823504763b1c7bd89090b6218fc6e68f831eee151c07f8e09053a3c1466f85df0f32514207fc595000e014c050843901fe1d443a487ff0f460b1c0668465077e176239dc5a7063a1cec70482ab1336193a39dc5a71e42360401a800702561cec7c182c90f4e1e8c39c87490c9e014c06a85891eee10e44d980ff077e0f340508f6d1b9a108c960473b8256014c01a800701aa18fc7bb8f7b07a226cc39d87a90591169e7908d810b4e04dc7bb45a7863a169c6c08a2d14a63dea2d3cf21063a3604704812b0b4e193c7048f2102561f7c2d3c22701aa18fc2d38f8294a73c8411d8035000e0a7415382c906d61e9c11e87871d8e4f445e447df9e423dec11d8035000e0a7c3ef93d11d8e40c45e44a2d863a0914153836a8b4f0904122836b05363c8401a80071e0a4f44a44431d9dd636047908a2d0c9e3bac6c08f21145a3dec2d1822f00aa00d400380d51eee04dc18e8e090b4e294a516c22f006a001c06a863f1f0628b47bb4a53a08e086a2d3c2a527a2169c66f49b381aa26cc0418dcd005624247634a2d826e289a447c46114311b4e44786d2933b154c4ce49ff8b2a0a4430d49d1894a33924cec55d0c35252e0b7903c899b133422e8453182123c621c89d0870f00b41c3487988aa1184613471f8e3e23c242bc007142d20be77c8e2108fa3c0a380c9731c4d1b4e7b78d79079e3d92302c6d30c0a1c023c4c03f04291cde13c8dc28e3f001c4ce417d82fa5b3a369c6d31b250fd60f782a107e91c066f981291e2d1b4e6db812f1b8518be25b85bc8c2b004c9594605826a049c70145c1818a16022dac321056d16a66638ce90506320a069c0d319d1169e1e09357121116066cc8dc108fa372a2a3c7891ace36dc0998f16899b30542288c26891b21e4918422b8456169c76943e38c2a181206ac3e301aa0a7c32643e39e0a00d40038f8101aa3c848dd864d055638244a3901b0f460f8c163440d8cae54d2165c62f1e1109862da8ea91ace08e478c41e38a92151c6b3412583ba39f2084c0090026039a06ac0d5044e00d47c08eeb000e0494790826103c6373414381091ef60b2c704840d10ae252a084cf811e42373411381091c1210341258bb8881b3e047908dcd050e00d400385c11d8d04261438035000e089c82587a70f0e27fc08441e39e4200d40038eeb1f02089c0f18f7b081a382424684cd135e04ec2c044cd9ef63bac1138ec704aa04ec01d8e1f077e4a9a246c2271dd63c847bd840d1c1209d414288b11d8e360412b9475061e16a2206c035000e0c741f1c12f1eed078e7c08f21044e078c70483e31d8e28b46c0824f17710f8e4d7824b091909867908035000e3e0406a82271e0a46ec2ee82611b9a1c7ca534261a3763c147908035000e3bac7c080d5044e09847bd85a30aea1b4c165825b1b021334704426184c20a547758f212376049401a800701aa089c126824b1b020dac1f187371c120ab47c14261a3763c8401a80071dd6035411382611ef61b4c165840d1b0109868dd8f051e423bac7c080d50bba00d400382270586078c3d387a30f4a38243c38725203620bc45880a704c23604002870104363b1ca2a8045080a03ba4a5cd291c1200d400385818b023602092c1250ca11b4e7908035000e46ec4a543e39e4200d40038f811e0a46ec2ee83e2824b00d40038f211f0204946e6828701aa032c14c824d052e3a0c91781e0824b03547758125049a36047c08f2103c6382411385d719d601547908035000e3e048dd82c30f4e1e94392882f1eee086c09b86d3195504967c08eeb1e42078c7048035000e089c763828501960a545168d811f3e101415281251f0528b61428035000e160639b8bb483c7089c0f1810982123b1a0f1c035000e0a142c082c30f4e1e943c38725105e51a40f1948f1b023db4a2a84052885215e1248bb88eb31d6442b4a2982823892513d04124c127362ba8cfd0bba4a824e5c045228205cc47b49af81560a2c9bc45fb8afe101c2fd46d3880a51522a3c8411e2d0fae3698e5881ab035477543e38256516a030c0611fb9035606a8650859740a46ad40d59e423e0401a800707c60fac06a8d810c9a16acb698f771eda101c0b68e090a8e3e0479083eb1eee16acb698f6d05961f5e01f957685971dfc7c08ec70532333c1df941081ab0fac3bf80550e6e3e0c7bb813705961e9c3d187870e72406c3808ec70fae0efc06a80831b9a000c1458c751e090fae13a8287050a3734a6a8ec687c73c8401a8229045e0fac7638d811e960bcc2c7890b1c663e1494996d30bb23db41f1847d0932015a4a5d029105125260a08e7c925309d407341fb89ca07ea115c5a704563aa23c9c0550f25249e598807491e71e443438ba48ad7))) (q (ReplayFast.packedGroup 6 0x474c5b58067030a1a940c486a12a660b8410c87bf067e0c2a02ec347092e208c88e87e9103e433c5ae84850a061aa4b5189d50de2187402e81910327099498a954c8323474c3bf8961030a1a940c4886b173605742df80730cca32944c9922280bb125c40f90cf0d521bc4411911d23a62084859909d16ba1214281851f018a32dc6d1908d1bea06942698193032219942be85f702ba0584407805d126a047c96192991f561384680405d8b4a0ddc1d6942924121c8432a878f00ba0c224eac49710423f7c8b3807492bf17a42428a431207125c410881f219e1aa4378861d10461fa485985031bea17cc4814935a23a2fc4a02915d17cd240e35285bf0c9522e613590a2916b253403c46218e2a1b922f4c621120617a2310d3530bd3125c411911d217e12143168497104644742f485030a5e001c0c2937510d605745ee86650a32188487b45e9817a17a2333c34d056917a6242862d0a0614bc003895f17c625745f084970d52435c40f8821066a044448c89eb219e42cc0bf86f10c3a0ad4132826f019649cc9dc86cf17b217cc6cd8c4c8287050c03a4485892e208c88e8667090a14bc00385e903c20d3448c856f13d6301413294ff2826129c0bf83ef21e61b041058f2f1b162f1c149821f141e4f74b5f882b031117a633384850a5e0d3448c81110ade27ac6028265282605fc36082b52a2a17a493c48338602579c17f4703a03a3122333c667090a240a333c4850a5e15bc1a6891913d6504c253817f0e063adc9ba866700ad1c0e24b8823223a1fa42978485123205fc253834d13d615bc00380cb0e36455c02b8fb71f5a138c462804d008e50e235ed15700ad199e3438519240919261a391eb0ade0c3cb5e8666890b24ac4f084850e2a2754517860f278e19fc17a90e303de49e4326448593c218b42b783470c92140c4198a23116a121435e8b97126a2e0c96585d317191af6987895908b622e438186bd14b922e66998c46916b29ac45c88b490670d1c28196bd180a0994b0396ef0d4e0b4443b881f1046433c3f4911d0de21a8430e8665056a36546c5820b1b2620cc174967f192122e631a860b0c9922d653588b9116a4eaa511c70f092e2e5c7248a6a93c3192400389e100f21c548fa94a10dc527861a3862d13c20674511871521921ae4076832d05ce50e2511c347033a361c31686490a0621dc42c881f104621ac0ae816516ba1fa488e81890cca01d43528a2300fa25845c18ca5132646c410980ed0c36391a511ca230a6a466c52c82cd194a264c109830093c30d1c316864922fe125c41187e9223a1a84352866510b2455c4f0815d00ea288c181896120265cb45c149e1892e208c88e881f16ba21646f9919a86970d2c9ed4667980a236c4f096408c9324ac324461f8cda199c30f46498686140c3248c0504ca581cb7786a713a20bac17482e7052a0a4c2f9967f00ea28ae337917293a35bbc1688c050d821a9c132834328264d344a282b508e236544108d8b1b2642cc43449458c82579493c46498362001c24b881f10462d743f4911d0c9210dc3528189030a0b843df833f18b50b863d8872505c1192624b88211fbe459c03a8823223a1fa440f90cf16ba06749f3834328261aa4378861d128a1a942df86490efe474c4db911d1456466c25f82cd22d63eda324c56f177a274414282870be619241b383ef1c7e01146d34945892e208c88e87e9128a1dfc8d18f08928b125c40f90cf0d521bc4411911d16ba147c5af89d10cda199c2f985f7128a296c2698193032220340c483770b4a50a49b44945a23a1fa40c48cf51e124cc41d5894501da46c450c4df9a02622520a1c1d1068e4e6c0a193e69be70574aa84ddb84762ef2495c30f1255375e41187e92be5374e0918c4293a314044e8448d8e0e12326dcc22d1c3d323666292fc87a711441e945838476160a600c575191929ee03a8a7a941f04ec50749898966262258ec423163915be2b78c008e4f1c9c0c2455186ee15421dece15077931366008c4c9383006c97c48d7803241aa099c133138111d623a88d693a708cc4e948eda01e23b24b3c35512cd36b67678e9e9b47143cb144d95823e00449664d9384160c0c02182929b0f1b0c9954d4382ba439a294c5292c1e20948c381150952138427981491d565932699d20318c134865408007165d347621090709a37116c60d4a25944a296c54a4cfda2fa330498848cf9bae3cb446747e58b6e193a299c45724261f942994cebaace511c56d8e1115a10ab6156864a96572cac0038a7c99cb30dc0038aee82871394253814299bf18d49a2496f92de0512667c85114d93336560814514f932de61f909a920f12944834cab83625c8a52dc50f14b611c22cfc6650cde167c03a4ca982e2264e25f90da8227044c4c984b7039927467e98470869318d41a48e150e1e18d49908349253e4eac27189d08d7b0d2435e86351c29329625f9006992b145cb1a4c91a2ae01d2644d54b0efd1c0e1a9863d023e1c0a633c47b18cd141633b8ffa87a70e0428283d298eb0d3c90748ef819a069495488ee988701f45f547e78f8e549a323d08b2c02191a1e9c3a90fcd062e750912906fe05740c583d2985329ccb428a8097eb2b840038c2897732cb40038a7e95cf015c573418ba33a062a5dad68514092ece31b879e975b4ab494a406580ca) (q (ReplayFast.packedGroup 6 0x2e1c1688be5022e046c6ca886f230a17da4e8c6f3207e21f227ec0fb26a62a44280801317da25344e88a84858f004c9a640fb95f603ec62d805d189a0d1c1638a6718d2474c3af8c0527ee2d7486786a709f90b1e07d8c5b068e004c4d98c0b180a2e1c271811b231a462c03a8c651e120b1c63dc07d1ad90b1e60286c1068e0994009836b00ba09d41aa8a3f058e25143d18ef5299e3d1a632c09b18da519cb114c4d989a316a631d411056d316e0ed8c0a81f703ec57dc01326d503ee605801303b60d1c62d8a0100fa03ec0c491e30ebe08c45ae8afa81f735941328b8718da283c07d4c5b9816076c624834718c6316c03e895912c2410c56c8c7b159d316e1a38c5a98c7280c62dcc5b0d5211c440f826516ba433c19484fd859a13f262dca05171a2bba626c01306953126009953c98831dec88e8182983b1c44a9d4c0b80265b0a5ffcbed0ab2288a5fdd36306152fdeb68825c88ff11fc5464bf183ae5c025d1cb3d248e2cd25cdc5b10451284e93e8a12944b017412e454b8e32152a4f2c52f07ed2756297825c9367006c00781eb03de562c074861105291b1e27a84e508520a44213419393661b1c6a0823b1c89004e4f2806f1736279400985150e2e289488a4013868227940098b9b2776064cb8193f713aa0b345f6855915fa56645ca4ba185e658fa009cb9b0026289617596ee80270d044f29703173627545cd81db06da279435c801310e601d47e4826527ee482c5d082e705260e947128645144908a61148ba32d96365a5f6c03d152127964f2834104ca3a5c734834104ca0ca4b5e89e503262e6c16982e705260a545f687190a96029c308860b13ae2fec09094b326d92fb615a860b24f12f766c68d8508fa34fa114cba31aae08a46b04ba39ad65b2c7564b5b956a53ec55b48b9803222e24f2cba317da2d6c0ce93e714ce064c5c9807d13ca0d0c1328329180a1b04ac182cd17ba504c18a89d505ce0b440c48075052631043af816513ae2d745b083091a7608a469c4bed97ba064c18a89d517cf462c03a4be5a23a45747db84bf17012f765d18b5b06864d4c5758aed04ca0ca40c9831504ca27541738075052a141c5ee4ba396b601740ce935303264f9c5d18be51526280c03e8b9b13aa410c03a4be58686099419481930a020c544ea82e700ea0a545eec5f314552e8e0ce93e700ba2bbc54a8a05171b39242384b5ba6a609945c68b5b06820ca45d1825d13aa0b9c03a8295052614242f980bb145643945a54ba398d22d348c88c0b231627546324b5b94fa0d0419482cd15da2d6c5754b8d971a15644ea8b9a935326a424b46f195de4e3453f44fd861213f43784b8d8682099419482cd26a62e345cd89d5263e01d2515c6a914552e6e0c98314971b2bbcacc8a7e96b70cf483a913c9643253455b4a5d817a2c82511cb9515fa2a443f78b92807b52ac54a401d807a2682009c01d0026002c00c8a22944b383c363c9b3046e08d46a4466b96ce2a448c68b9283270ebc1878193097a1444314866b0d721b1a335c1930c520ebc1878a5c83272894b818a25183a0d0c335806716b62bb4575867122a2506442d861d16ba064a5adca25068606743358067061e0ebc1328c0527ce3a5c5ad86c120f212fc4a68acf12c2280a512ca250cd6019c9a98b5f14fa29fc54091510ce214043548ccb2832217419a861d216655343648265047a5c825afca59271a25345774a5995da4e545754a3d86ce392a335c3410cd51b1e3638a3c8cd719ac9a98a59061e0fda52ecc7d27ed1b1e132938b0d8e0ca252cc0bd00cd28f6a0d904912d128961a0866b875e146435c830f0cd644547dd8873144a51044f04a258d7228944d0804326f5289628c8fbb2cfe4dea335c6b90cfa19aa46ec26511ba0ca45128b6913c128969bd92f1028254324f0ce97040658fcb528b5a926b099474b849b0f2224d24eac34104ca5bbcb0382eb05d20b9c87b849b052a0a4c25f8b1c92bf140c4af88771046063c51e89d5061e4d4c4f08a590efe1fbc5124a598fd2376c35249e18a0621dc410909d13aa01cc94180f313c1257e51e818f0ab2017429790d925060cd4079941304ca5bbc4af82b505a6076c4a293de947b28f4281807313a928f6297928301e601740c790d9066a0da40ed89798a0621dc410909d23ae06aa008c3412d7a4d34b61897904ca5bbc0ed918705a600444a286949447504c51e49e1831e140c297803503560d9c877437ba8261afc1bd9399118927563b4887692bf5bbcb0382eb05d20b9c49ac49b21ee4dec9788593097e425224cc2ed17ca12621bdc011022a0dea434d3030c951efe1438f168f1f0a6414b820d21091c8600a8cbc8cf725fc5d1466b84ca45822fbc20b060621a414a45e982ca1de43bd909d223a318a2d2c1230afb076cb614559a6ea01d21bdc55906f5134e01f803d060512161a082ff2a620c0c16982d1040e23143358085043a246c15b82af0b564cb2207d2790c950eb622e941c867f103c14c410f868e0fba02ec52f0bd201740f08485021d01769a984971046447485f848500ba1c54aaa4191aa660864185405d892e208c88e90bf00ba125c411911d0fd220843e085e9090a29044b0915717da01d490191b1097e2ffc5fb867b1f59017624b8823223a42fc24b8823223a1fa440f8b5d090a06c4003895f00ba) (ReplayFast.packedGroup 6 0x3041e380cb0bea2a9c9c68a6f033a4efa2fac3c70e1e032a1e3c61503162a8c4f983c7153a11842fa881f219e402c3838aa70c8e2bc45374647a2aa030230ac18b06aa030403c871b0c2a05142988a6e878f062c55189f3078e191c54d84631cf1191e0c58355018256d47e786158c661c6a1e3c0c1078e4ae454d43c783162a8c06589f308c60f1c38a8078878f032c280941d10461fa48e491510efe019c3878aa706d21aa49c0418b878e032c38c818a878f0f1c537854b910e03021e3c8ad078e062e4f980c10c6e1e7c989849d153a2a6c550845f0702191c7c840c183162a9caf480c0831727cc0c58a6f153e03e406095cd11590f1e03b85070cde42ec3868aa683170304456818b01960f1cb428aa6878f03044f983c715361c3461c43c780ee22b4182c66f2bbd062e060854b01822a7c0c5914f0dda0ea453788ad154e01dc2359250831727cc1aa80c103161b8a060caa301822a7c4f9845b154614dc411911d23a61dfc411911d0fd22a8c06586a103121994039830500f2253454b80671bad0c1638a803481832a7c4f98aa308b603045538197ae1614da060c9f3153e2a8c0cb8a6f08b618d41a98aa3119214c429b807b10462a843f4965b247e2a5c0608078832f0cdca8241399c12070c7b1407b80f62a8c0cb89f303c20b6c09c8a9d1f3a25643bf806713b5065e03d8aa313e62a5c0cb8a9d1f3a208c3f4911d030a25344b086a102ba01e48de8a9a832f01ec4f98aa302732584584407b800e0174065807b173e46345fb807880f701ec02e8007019628c48d88bbf01da031c49640ff80ba001c06580ff09c625444a9834322d63a5c9cc8139032b09bc957413982e20e4c4c986652042420c039804e81ff46c45df850d018e12fc7db876f0fd606940ae90f7092a19941bf90832bea01cc03e8bc52846175c3bf407b80f6017400380cb14622edc03f80ff06ce3c3c6c040ff80ba03fc4088bc481ff01745db8a3122ba1d7c67a93d480f701745df80ed00ba28c4063800701962edc03f82db12a2254c1a1886d22ba420c91287650cca1dfc3aa8067027234b4079861509a620da03bcaa1031601dc80781d303aa032c00389f280ef2a8403b80ff22ea032a03bcaa1031601dc5038a6f03ae001c0654077954201dc065818b1e4622b44f9807b0fde28d203dc18b1e46225c1a44077915a001c03b95b7152d01de0038aa11196231c25e851105b60c1454d83c7030a062403d80771f6e1dec7d18197032a1d6a182c007115a0c149258aa6878f1ccc432911d0f8e1d7c5ae900b03160cdcb3486a52b5e49ac1854305abe2565c43e8665223a0f1c894418b983a12f428888ad03161bb418280cb000e2a6cae78c6718c92c268d88a9a860b062c3768c1d0a2207545f78b06831712f403f8305183a11145c8881716122c2c6e7818a888b12f4288870d17221112182cc1d060a2c4c2678c5a860b307464883050196001c5374c91897a144445684cf0196319e3e590c498cb2c4c0ea8c5b8196001c5534c4d8156181260ecc1d060a032a60ec007183a3126af48aa6983b22b4af88881213e21f488e833b2a4a4242550c0750196001c5504c0b84f63bd2604c3d907be12ea5f2cc1f000e2b5a491c00715a523464ae800711a1230e4918007118520b6052882c977b2ef4093812f1b792ef66fe81351b210c8e191871303bd2d26008806f22892bee09f8cc50789113e1b3844e9397279415a497fa53a37d494086a4926b272c076444f889e2ef246ed2411e111266723907f04fd0b1e177849881f7404c17c4013a472450a008c0fb0c5a0b1c0098afb00210b1e5a482c7002654f412e80fb00de2bec16380132a7a25fa163c0fb00de2f940098559126a0b1cb61834111b92d7e12e8ab2926b24d45af935304b924d607d8b5f0682140c2ac886b10b219940ae893496bf2f9457d80fb00de2bac559935315da332c19a935315f603ec03780132d9a2d7c53e4be581f6004c57c80fb00de2bec9a986f11642253445c4b9383ae55f25c3c15d1321260e36d82fc917322e44c14b4981f6004c57c4a69834209ac82949e5822a3ea24c1ca711566260c55b49e18a3256c207dc2c70e2a03ea4e8ca050ab229a2413d1ed1cb11926606857da71a2c7a07dcafb01f515be7eb818481f703ec2b786490ade004c008456f8ade004c2be8c1d13c915be009857d169215bc55a80130afa30745778a7f18ce328c03a457d858e1c3c413825d104e004c02e857c904f03ec38789d10ade004c5018aeb156a52ec4b08343159e46c456c846109fe4e8c9c988270cca09944f049d18ade01d44e891e922f22baa4e8cab50ab23022499ce1d1d7a11f4762456f95f615ba45cc33d14e11e5e044956a8c2f3f9c8288023065a0b5c3cb456f8682185c9a9856f117209720c8d27110fa1fa488e87b9032122e6605856f00ba076a2b7c56f0682185e07d89b3002647ac9fb964111b60b4c10f8641279e2f1a2b7c93301f606741a189b3117209942b78c051b0e428c360800d0c2e19a42b84933a6a624cc4bfca7d14b22aca499d3530a022534498cab712fe29c2335c30302aa0bf227ec9db08e103ee07d84fd152619ac57d8b928cd7017462485f795fe4e345cb44fd95f603ec27e93530a1e004c62d805d126628844988b950cd61aa48c5807513a20cd4b77960704ca)))) (q (q (ReplayFast.packedGroup 6 0x59ca430c921227d212e4908c4a8fe72484a2547e192425472378c9212a291aee490893e815f2484057465d92424142085c921021518a6490920c8c0724848c245c392422d4a2cfc9210d7515f64908fe68ae3248432e45359242212a20bc9211fd10eae4908602868724847d342e1924215c2011c9210045044e294825d156629643168a7c817b18b405e40bfa4e24d8418540bd828600f405e80bf022614042918355024611c498f886b103e208c03a8b5d0fd244748d886a5030a062453a82e10a6a0eac1e887a7059233b2089c903007902fe0a1938d007902f605e803d0de215f424b8823223a1fa440f85030ab2148c35086a50cca43d49c68b350a6a0eac0c48aff07a20c3c67d40bd807a250405e86f0807b00f42948c6915de156405e8497236230344118c47136e24ac5cb403d8a5200f457683f7022607442948b4d0a4a2bb48c5807506865014622960f18be0ea42948aed231601d4a028c45017e2e541878cf51e8220349ec875f0fe50d0e2948b4d031e143c6a14113924214a401e8aed0a1e279c089815d19e226440878b4c822714a401e8aed07ee14a43148b95017f14a4576918b00ea50149128c44807b147c01e80bf0226156424b805d103e208c3f4911d23621a9459b85c907562c041878cf4822702fc54083431242074447c85010216044c2cf80e115c64e4c22b8d4715a102fe4908501003e02fc5408ab703a245441a1841710c6042c57190eb19d502fe02e8a5c807b1404008807710ee207c410882316ba42743f4911d007a2c844309283031e170c4be8981017d00f62808877104644740d8895f030a4c7c0ae8075280a2b4429a803d061e13f20a1c5290286315456d8c5710c201745fc895f167d050e294814318a62b6402e87e0828722b42948ad702861fbc59d4143924214a456b918b028522b62808471103e208441190cf21661fa44bf4897955a017458c47e198a62b648d48b3c8a533c8c03a846b03ae2e4c1d788970a522a543f08bf115a22ea442d885d27aa3f7c57195fd15b6200c251912e8fc314a444b8f2300ea075c337926f15dd14a60eb9701112e3c8c03a81d7002201bc38c969d06da0cd445694fb15b214a43f048ada9f62b3a44bc1d724de3c8c5c98075112e22b479183af172e3ec43168afe915b2afc44b8f2300ea075c0b2871906da4f0419a93e5068e2e8a44bcf2317cd216628395ee8fc31f8457047c7868245aa3dbc58d0be9189676086251e311dfe4ce969e84cb099403b475b85b6097238fcbb90bf21bb6592800714ed1a4e2c886928dc704d4a32427d802209f2348cdd91ba211f46ce46158a2e25cc24d427d84fa01da307d25b1b290cce3078076803f5af4199801f12ba02f446c4333803e001c30a86e30d22250400381b103de07c447c8333117d1b8e371800711e91b8e37686e3000e007c47c938d117d1bb60f781f1033a2a92371c01f000e07bc0f883330d23214445f456d800e23e200fd6bd0ada07bc0f5855b03e2234438f82950dc6007c71386db093a1a42371c01f2d7a23440f581f12b5a389a33dd6bd0e3d191e0f781eb2b164ecc03b4295852a09fc03b4615ad7a234205fc161035602fc39345f589c6457a2a5c92103de4dda14bc3372cea0622140c01100ee1c5477840ff850203b614b807681970a3c92440c1a99a39f472a8ed11cb101ee1fd902b084d01e619b921480ef030403b807900f60fdc06086bf000e4c84065407b8182001c06593bb018201e403b825c80f301dc0608007019601742ac8079160622d428c86b9280610da03cc0c1092e208c3f480070196156403c85190d421ae4a014079818201dc281849710461fa403c9151000e032c2ac893b069219ea03bc0770182001c065854b01da01ec58793bb17162f4a03dc0ed00ee152c060800700f61b8c00392d9019501ee0608007019625444a9868700f618543bf9225176e0d1c65483ee81db01dc2a580c100f2462c55085f500f6001c06586470efe18b49128a31176e46c407680fe8c8f001c0658629861e399a03dc0c1000e032c0e8807a8c2b030400380cb068e550c5f4807a8beb01dc2a580c100f2462c5508953000e032c58787ef06922f4a2a5c2db0182001c065805d0ab2125c41187e90bea152c48088ff0d422164332815d0c2a2c4c1a2964f0e1e1dfc9d59225194a2c1a30ac0c100ba17d42a58859092e208c3f486a5223a06243508007019601e440f8b5d0ab2435c17083350f4e1fa435285bf223a06240398b5d0c2a138c272916b059a0c248cd8219171d18563f486a5223a147c0658fb7097e2c1c4b085c907560b043bf830f19c117d600380cb2ba215622a5c0070196257c03c40778182001c03b847b0dc63a0c003871901950f1e0b2807f0ecd03061e3854b019652f4060854b01960f1c19a811106722a9c0ce86bf19bd0f1e1e3854b8182152c551862d14de4e349a98aa68a97030403780791e46075c38c969d15421bb41b8836d153a19bc3148c88878f032c1e38aa30a9629bc45680772d6631222a5c7dd01810f1e06583c72b7e2a9a1e3c3c700f2152c8ff8a6e8a97214406543c78196435c55383c70a961edc238454ba29226b21e3c85114dd062e28095388183062c551854b14de4e3455380c126a6077a060c5f5154e0f1c63a80c08beb062c5518647271a29ba1e3c18b1546) (q (ReplayFast.packedGroup 6 0x1ecc82b405980b2270a032c065175a0252032c05f00c916de2db96f09913170c948890098cb0efc04c4c598d5a29141c08a4697773c941e58f288af30f2c2bc8bba8e532494356846108aa316211cc72918ca08e4753406d800e01b461648a9846a22a263ac2371d6531ce2d585b10561319611d872898bf39746d481271bc5316e2e1968898af18d45864c55a71a2f8a629c05d1551313e0ce8836989706741a693ee98932b7467f8aae838f231c0e346bb8aba0fec35d4c45854620da61cc51b1382084c2fa952c983b044460581eb033a0d348b88836981b1c6c3264c0b808a00fc0a34c058b1e192a5fcc5bd05c12fde003805d18652fc62ca82130c212e7e5cf8a97084d2fa638d8ef097cf13cc2718045009a10a20fec57903f92f4e2bc83cf13a52f1e26d861a84eb07740a440e784ea039a5e2c27521a1287e13a8a1e94d309d4804477f84ea1dfa03bca6900ed2efe13a974481f709d407d495392a601da2f5c5eb00ed004e13a8012893309d424c4bb7acc601da30bc61700ed1b1e363807697534fdc03b49b3936601da4a8c95100ed2e8e8228076973f367c03b433f867e01da5ccc2751bf100460088076906720cc03b47038e0601da4cec27513392e5e13a8d1c972b09d495b4b8fab0a01da4a2c94500ed2c5e13a8b16971709d48e0425f84be01da3efc7df00ed2dae13a91cc96cf09d46ac493584ea24d2084c27502112d4e13a94c2969709d4a69463984ea18e23fec2750ff92d0613a8d54967f09d4880483184ea20c2237c27508dd2cf613a92ee932b265403b4b3b9f1e01da59bd0ad00ed2cce80c807696433cc403b49dd93ba01da4a0c94100ed2c6662780768d2b1a5403b4b13980a01da476c8ed00ed0f8e1f1807693bf277c03b490f921e01da588c2752c992c1613a8b04961f09d48914b0b84ea4862584c27524852c1e6398076960709d46894b0184ea4d7257fd24f00ed2bf613a8ffe95e709d46d74af184ea3f8a56bc275226d2a9e13a9378916309d44584aa584ea450246bc27511ad2a8e13a8d068187030c03b48a584ea229247fc8ff00ed2a868548076953f463c03b4a9d84ea5d1a54dc27520e12a5e13a9238950347cc03b4a7d84ea4cea537d54d00ed237e46f807691ef09d447b4a5d84ea4d5252cd60700ed236e46d807690e321c403b4a5384ea559251ec2752b291bc63788076946b4f1c03b4a3184ea5312503c27529a909a6134807693e709d4973444184ea11024f3c2752759278613a90dc93b709d488149c584ea421a4e0c275202526de7e5807686870d0c03b4291852201da101c20300ed082e1058076842f09d410b428b851601da147c28f00ed03960728076851b0a3403b426d84da01da06ec0dd00ed08061008076842309d4108421384ea084a107c275041d180630080768c23184403b461b84ea186a077c27501dd0a6614c8076840b081403b460b8c1601da106c20d00ed0a4e149807681b3036403b40df81be01da135c26b00ed21ce43980768c33186403b49938a46444c89c49819a9a1a0c75040e381c601da3c7c78f00ed25fe9be911492fb0b6c0af495fae0601da1abc35712bb0ce418340e78212039c32e8cd08337066c011495999ba33a413b8cc69243542c417827b2a423da21c3c24b049208f418783af04ea48e449083671cf60d9c6a2836708f639dc1c387cf205e20a451e492184ea4bbc01a49158e2a004403b80bb001a50e23d5caf316ce2a148d48b6a801b004403b87ab001a1664a6986210db64cc2310c7ab269900363d58011202601dc00686210b2a24241098b110092459438a836b00ea0c6c2c049139e12302c7a2400d8022083c00682110aae110490582d92b191eae0089013114a4344489844120121eaa489c011114a404c868916500ea0b9c1a0916b222a0d9c5984581a47a542c2c082791c4211f477c47aba2ca004403b86b100e91d8e510805d13e11cf6817873c8d63542c2c082871c5e3da423e8f7e8d5f00440c880768c3f3dc475f82851e2d0b26008807704fe391c8e68191002201dc01a836711b9064673e8e3f050a3962089cda5286102f62f682e0807b050c05e85290d5e18b43588191231601d401e8afd2362556201ec62d0a521ac40c8803d0d5e462c03a89151226143c354811306aa048c113830f1e1233d48d88b330592583c3d58b4107524aec30f92888d631abc0c887ef007906460898529007a1abc3168a7d03222a449128acd2362294a0c8c30f067a0642357c62d0a52278c575811305b600f42a8cb4b02bf063c291833d0ec62e6499f934127c6134435886af10b6057c40786a10d4a15dc2a84195924206524a9c92113c1185e49086168f1f24843c74119924204624a8c9212099043e490810e890b2484242434992420d221f7c92107dd097e490825e87eb24841fa448d9242123207ec92101f920ee490883a906f248441b4809924220224a0c92123bd24fe49089c08d2b248434a43bd92420ef249ec92123f900864908020927724848d5492d92422712495c92121c10f8e49083e29237248488f490392424b3a38ec9210e39240649093aa91ff24845e348f99242481a1e2c92107892346490893c9197248448d48c9924257ea463c92124e5168649085a08e5b248439648c59242231245fc9211cad22d6490966a915b24847dc486b9242) (ReplayFast.packedGroup 6 0x3da1e3c1d52d3903de07b812317661c6431b85d880cb0fe4289806486b70b6c1fb40f781ee1f9c091918b060b015c1cd81d9201d03de3f395e901ee0d6c61440f78fce144c5f7839b01ee0c1453a40f78a260e6c5f787e72bd203dc07c95cd0fb24d1a1adc0f701f21f9caf484d7066e56bc80587810f86220cb01835b218a18441e388db1529135e07b80f90fce57a4ae68ac4878f435455b40f78fce57a428980f715c6001c287818f18562fbc1cd83c7187903de3f3833d24e2220484f887d223a1fa43548525217a49fc35291d309ae457433680f70ca51f9eaf4877d0fce31845a18ae117ea217c03f8fb28fcf1f9c42f81230efa22a40ec915891532b3c0038c1690bf57a4289877d17de0e6c6238b351f622b3a3f3d5e90efa0ea43fa8b4f0fce0e6c53f846b02ca264a3f3c77d1771177e4b3875a8b0f2b7422c8aca83eb0bb451e416b810205ac0fa8a850b0e0c6455482b91e11161e3be816b03ea2ad42898719157e2fbc1cd849d13ea026c337868f1ba636320fac16b01022954289877d0bbe39a418c85871d62199434781f5097a3fcc5438b9114da259419d8a948bbf05ac0408a550efa177c1cd83191d6207d45498a8713e234643f3469994961b2c34745df94aa1df423d81770d1e3b34525416b81021df434c8719157e5a7424e81d502ee1a3c02b85df02d647822efc5df02ca19bc71845df963e177c520469994aa1df42978699097a2e4412e408194aa184404082988b0f292c4e7817702aa25c2040c77d14aa004418c858706fe02041c581770d1e292c34c8ab512f62ac234cc68f02ee001c02b951b12ad020652a88df00221a6442f88a917d60204541469994aa237c3be80110d32275638689d49153295446f8c4310bf295446f809b00220c646b64699863212748a981770d1e2d6c04d885e8b0f004418c8a5511be1df434c809b0b0e12740bb868f16b6217e525800713ea4714542458794aa237c34c809b00220c64202852f0e1a09747a08eb11e7e35b42c38c4310bd1a6628980110632295446f877d080a0efcae7915903b21a643658da516c23ac47848f3f115235b234cc011063205dc3478a4b144a3d2479f86991c51295628985270f222e1c3088b070856109c76595ab09da3a8452a84c1136929560bb8011063229525c3c79114d211042154b5b8d1e026ca8d882b1ae11f962d887e495df0c5c94b4a618546192a52ac09b1e7e35b47a48a551c51271e6638d15050a33a24dac3e907ca2d8425a80609333249422f8c12931b308422f8c1692af0c647158a4b02ca2aa2430c3f713ed20fe5de8db51be204a4786480598be20146c781351bb9201609796e68fdb1654a1c47219fda1c8470b477196b62ac23adc3551952348226bd757036910061018298876f397473084071cb5099e44382670c6e0edc48887132ca60c7440b886084cf18dc1db89110e321c4c22584e1089a0e9c251965329fa205c1338abb158a2ae4561888714e610047fc89988803148c235898d101a2002133c8870c6e0edc18e9653089610043f68a2912221c6438985ef09c2113425194fd102e1d6c6908b2517721aa413280cd0e3e135c6e38bc704cd1d6e40b8637076e594c225831d12221c4c38c84010fda28a422683b9074e53f40f7877104ca308461b852f0eb603345f088050c06255a402cc21136a43ec6438bf28ee3063c40b8637076e594c488871929fa1fbc4dd8c1904ca0334b1d85f90ede1dc4402898d18611fb640b8637076e594c22684a308961384279831d12221c4c38c883f028e53f41dc840103a61fb4430cca5000e2184a918aee90c3548c4e38265066e44623f6c52710c207bc5308d211772485c8c58b1500ae180c3f64a618a4e218414480bb21ca015c5c387ec90c32aec5628ac30a1609942fc88311456169a41fc637076e244438c831d110e07623cfc31304b104b66b68f41025a37ea3bfcd7d1ace0a146a945c596da117c5b743b78c6e047c08a83b729c21e7c38c81d8876f17141328115076e20fc31b811f054221840ec87192626193c455877f2d3e1454a26897f19dd21865e18c028b8b04541db8265107e179c31b811f0542171430386090b22164c2c48bc315ee3a849b68a610e32546c15e81d91cb120fe72384991786011c90f45c58b8a1c4c38c85d91786186c72345d983b253822e2c49d26261e7c326864f0c361ae428a85c5267250f40ac43b78c6e2d1c1508115023a09941388861076e176430d871317821ae428a92450dce128c802883e8bb3047408a886104ca18dc5a3864b180a1384a2695030bb2092c9984c0584ca18dc3258a310c9a1c64389811d022a21841508c0509e633bc5b48ceb0a964e6449d4ceb809201348a386b10a8e1ab2602c11f022a18dc22384a303b214fa5a3c595180924ee10b8a5318090ede0f792690a262d1c1fc84a9076e165421480fd009a24ea430c1ef008a558c32e85130fe621843ae88ac92231134488844a99c318642154cdf80ba2a1a668c0a700d2008a0fec02d03f9333e02a878d24c116ae32e8330817b16ac05e4cc584922c3a65ec11118ad32a600386ef194a29fc65e8ca920b629ea65ec6ef06aa434a654c00718ce29fa652c00706aa348453f81dd20b629ec633c4bd0a22319a651c4511f2132460038ccf15212eb6526805d13ed270e15281488f67))) (q (q (ReplayFast.packedGroup 6 0x35caf4851301da03dc7348ac516f2143c0cc8b2f1fe23fcc60c84930b4d0666562899124fa05742d3940502d7489460c40f781ae002caf48a51140a0e6c1e38a1281db035c00595e901da2944502918b073503b6af480d70a2639a4562850f01ee34844c8927d01da057492a85a681ef035c7f98c1d0b4e05942e381ad0be602ec72340ed8a5e1df4af485131cd2035c1c78ac5079249f42d384bd1f6e063c28789ab0ef61dbc437928b260e06ac27386cd01e60cd405d85f30d4e051c692939915f5035eaf4877d01ae22ec3ad40d78fba001c00595e90efa2ed450140818fde293a005c00b1006129c88580f680cb30440038ac88017019407680d7001603dc1e381230c0a0a2c0f1808105b64a940b58199025e3aa471182e305ba3c7c78490031e0d066675f8e2d05c60b747ba8f4120063cd20b5c7d51dae381c8018dfa810303dc1e380d702d6048c00581e3012a01440318081044e03b4032860505161844202821b03f237b46f581991c0907e60978f711d7e3b8c0fc87830f1640bc4249455291d086e02880630c2210147548f1b1da606660fc87830f1640bc424945504350206091808080cb03b430880d7001603dc1e38123052a019410080818136194c2a48d6680cb03b4308800b01020f6c03285491082359a032c00b01da18443be95e901ee0f1c04083db02d6048c113829501fe035c0328095047e093412492a5055e06f40cc87d9144a1a3c22c8c4887b7089c14a8f171c063dc477d85490bba08fc1268ee30a9e3dba1c7c3f71589066623985130a4e00546d285d920c21b2a0b5c0ed0c222e8c3c2808081db035c00581230c0a2c5c0f140d7801603dc28984c122a6035c076838f2d420f9427a84b7251903b60769153001603dc0b58641033231343334199824624a4302416b81ae03b400580f70246192c24c86310c5607ac0b585870546313a0b5c5130a4e0ff4213838d127d04b666e8ce904f6345206bc0ed22a6002c07b877d078e144c2eb816b0bae191409180d7140e12640219737062e2a62076c4c10246149c308859d02d626cc0768aa121ea1f9c1fd8681116903b63be95e901ee0f1c2ce816b0c222e8c3ef81231366231c00580ed0b9a174c06b9299062e06641ed812c8333454c33483170982048c2898527033212ec20d86f716ae0f9c17f942516c1066629381bd0cd215c206bc0d70eb103b607b859d02d618445d187df024626cc463800b0c9606641be80ed0546073a0ccc6110c9618c43be95e901ee0f1c2ce816b17461f7c09189b3118e130400585130a4e0c5c33489b5071a49e40cc8c090259066625a8b570cbe19b417f8199133d1f9e23991f1071626d2334c31719c516763ef8611001613041df80f7078e048c2eb879713661e14ae580231f56089c15482a30fcd002e07b83c70016184433482270b3a0efc2eb95cb05560a943f3c29504021f661898f451dea3d0c3fc8ed88cdb0f9420d85708b3b03dc091800b0c2219a43c292a7038619b429d864d0ca20a9414a820118461672336c0f7078e048c3088785254e3ef433682ab0c86095c4ca83128cdb1844336878581ca1002336c0f70236184432585d50b9e048c4d987df0c2d19a6005861101ee0f1c01883170b3b35b478481371e8100c66cd8c6c801703dc0e183c70246002c4f9803118da05ac03d859d0982454c4f993b303de365424c93990c12191483380fc8b3b048c4f9859d0ca7048c4158007188516766978d530506359a03dc9c117e210aa018c227024603dc00589f3037e06ec0e186530efa0f1c28985270c8e01ec24c93b30c1217fc14e82a5023624b4336864504aa094ca198073254e0efc3ec8cef24b6212c214815d02ee0bdc2ce837f05b62bdc2bb85cb10721e1433482bd1d5236dc01896dc8fb30b44189466d8c8e144c8a9864f10a6173c67782d7123501ee09180f7001627cc0e18547254e0cac8a9807b0efa03dc1e3800b024627cc2a3824900be01cc0dd81c30ca6144c152854b127648cc9cc815d09e610a41bf8669057a3c22334c5a708ea20f48414475818a06947ec848080f7557c07f400b8b8203dc0dd81c300f611d400781230016161c2ff86090a26149c9d9841d10951706022866c8b0f03fc553829488eb194c07b877d078e003c26b816b0a262bbc022847489af157c2a9866888eb11d418b832f09e615ac5f384290096327a23ac207276501ee03d87d901ee06ec0e1829d001e194c3be83c70a26149c23a838f0eba010402583991c8e32742ff84190fcd11d603d87d901ee06ec0e186530efa144c214842b19de1824169868b08ea134c2a3447581ee06ec0e1865300f610ac304877d0fb2144c2148cef05a61a2c1fd84f309ae0a741e383172b060b9c49e8af7011e11d400382bd0b0d11d62d385c1107901ee3ec80f70376070c091800b053a0a9400786530efa0f1c289852711622a9c5a08047102211d421385f50c9601ec6778a9905a624f418b48118c1217fc20e8c9f0fcf212c91a83168fb303dc091800b053a0f1c0b587d911622a9c63c47d981ee0f1c189879f9e1236ec09a8f408cdb00fc2a345879e2e542c2c3465381ee0f1c28984bd093a194c91693a5072e3f94650816b2d1a1e7a329c77d01ee194c08d88c5065a4e6463e4653824627cc28984f308520e2c95385468bb358644b844d79022) (ReplayFast.packedGroup 6 0x2aa43d6819886df08cc554836f17be01740cc812318e10dbe11988d315510d26319848c833306641a4836f04660f24b8f8b1483330d241b78233099e2f7c0e98233162a2aa44ad95e903322f8a267c4cf06de08cc13285df17c61afc1a7961525c9177e1b78233155201749c68b14899f0dbc2ef823315522f7c02e8b15099e19245ec86fd18a91926119836f1552125c410909d00ba4f3458a45df899e08cc1b78aa90692002c38991bf17b212744bb8bd705ba015c1cd8bda899f08cc1b78aa9099e14bc005825d17b21c34066849d12c6015a267c23306de2aa45f0850f06922f7c02e8b15031e11c4941882101e642740d580bb04e90dbe1a484cf26a60dbc03781d116be192428089310bbe2d7a267c34906de01bc9ef870f099e09742efc01100ba125c3248821187e00f2267cab72d46476445c436f8a52075cb51836e869308cc51b8011069228242ef800b0e32133c0ea8a3b13ea2f0c35693c1019a28e41c08667148217e46e396011b81199e3568a3b14720e0400880cd0ca7567c6e045df8692282451f805d13e90d261198a37069229049dd8a43113206644fa4349846628dc9a989f504ba27d41198a370ab21fbc1a48a42871f1b9c1c786e48b5f16bc86145d989ae15f22e9c0b727fe0a52119c007046629c4b0b95e9000e2adc2ec8ab3060a001c09c8aab00162ab422f85d31eed176600385d88467001c4f485d3156608cc2eccab70672435c55a86b92d361bec43b86a109fe19948cc8aac8467001c4f48707156a174c55989ad2d460b34238881f10462d743f4911d06121a940c48219046654cc54245d3800e02fc8c4459d8aaa1aea0cac1ef03290dee1a7837a8ae31ff400844d78ac6135a2a7c02d17a50e1e086896a81f70e1c008401381f6004a2a4cb99177d141e2838a2a89a307b466840bd83de02f2249c1f10cb60b821fbd3991195096e13d825a87b7089c67e43c788f2235a16ed601174a4b540d6429385ba0c1409180bf000e0d5400583c705260f6c56c4293860a099c09c8123017e001c1aa800b05262b3c1edc0d710250a4e091807f08be36247ab809b2e6609247788292878f0b743628305024602fc37785df01af047c06b42dd82720c1416e83c7000e250c82d8aca878f0b74182812306aa0f1c0ec8139060a001c00583db158e1fd453b43db860a02fc22a8e92878f0b74182819d02720d541e3894311510f1e1828123017e002c28a88750d722f0c15e86e70cca3fdc19a832d200a50e216ec139060a001c0058ac915ba2b4ca7c82dd15c104e61e380bf27820c14091835503b20ce47bb8139025e59c21e3c0bf237e0c14003800b15b20f1c57084551eed0f1e05f8e4287370e046514305817e1bbca9183050736150c3ad439b817e12740038355001646e48df959f0dda2b943b08f9108a225dc53c4305817e001c005839b140646fc18286ad2b3e02fc1aa91bf1506002c0038cb313f50c161aa91bf15061454003888b001602fc25e928513020c147c992250d0e27c474e8631043e173c12a864b00260cca1cdd11118ce1ab21cac6ab036d0e3e35a88f8860b23e431486e885bb01fc19c974f03120af43af8d0510e10a6626890c284370ceca8f963683f303cc06b41ad9c8e0a620c3c8ff0f1d05ae9d9829281db138c5bf40bf81da1c4c3778007017e05ac55a952323ce1d6c5738ff31406221c570845506720d347ad416b81da142c05f87130dde001c8ca833918ce1dc205fd685017d059e4a282b4817f02fc19c81670e2612f428886ef000e3fe47db875b10fa3fcc3798a030d4e0af45894167897a144419c92f706b902fe19c80ed0e26001c1aa816715ce49c435480bf10f621f48fd821921661fa488e87b90b7e57fc35083070cca0b34419815d030e01cc1198995151d059e19c91110dde001c38995230eb623d40b38a03069a27241ae9603057a2a4c1328b1309ae236c305857c82cf001c0b3945715c1059e09186ef0a46059c99f87dd0eb5059e23587e9223a1ee440786a10d4a06140c4830b075219cc0b389d281db1c4c003800b01da249482d8ad881ef156c0f585690c3609fa076c00700161c4c6338ad881af18dc488400b81ee03b406b800b02d61aa40d689f707360f1c33790bd13dd06b600580f70efa144c06b80ed02d6486c356852f2bd20e6c43084bd245a227c18281ad07fa231c279850f0d523edc4378e4102de24aa0d6c00b01ee1df428980d701da05ac90d86ad0a5e57a41cd886124b2227c25e8473060a143c3548527033a13e42be91b11f6e291443e886f244a4a743678a170c3a0e520b5c0f701da035c005877d1166280c52783c70332284207bc5131cd21df406b816b01da03dc4d18ac303330cf48f2815e82d703dc07685131cd2035c3be86a90fde42f44c5883c81ef03b42898e6901ae1df407b85a71fe629cc5dc816b15ea48948d88ae482d712f4297877d2bd2144c7348ff307ee48b4354850f01ae24148078fb70ede21bc8b88e4102ba05bc0d28afb017621aa07bc0ed0a2639a429180d70efa11ac07b8ac3165a05947f8945711522fd41d4880d27b21d7c4008187079e120207bc5131cd203b406b87dd243629ca076c0ed001657a4289877d14d639a467240ed81ae002caf480ed00222b1452888ed153e237c0e98d2123222f8c1008b792316169c1c5816a81db)) (q (ReplayFast.packedGroup 6 0x782096c47319ba04b41d2827881a70a0406982f319ed050e19986ea81a733a4140877105de0efc0f5862101a6337439b89d90286326c6848c931a2a343401b857f128e101c991879a828707ac4ec81e705222424518823f193634246888cf31926336401b8375029e02941398d5a81a70a040a180d28ee333a439b873f0ef607ac23c84a9093e0f9c1f28a310ee11dee0f584730952127c35683e71a1a27640978c928287050c8834771810e1bc239bc0d3050312a424f82810c43127c25483e685033d341f2427d99ba09e6641827919d1050e27684a909be127c213842907ce0f94518829081f709f40a180fb0502004450f816b0b2a186c2f180110e6e00440b58ef106ce1882140c14301f60a0239bc3651de1188600883291d2e45845b482ed24a601d45d2858081f7050c00885e70ef603ec30d87ed002103ee3bd8737068e0dac3b880fb0c411dee0a1827d28821d8239bc1d704fa076c2f387370b2a1dc613e81430ec300445fe94388e6f0044037861a86e31b343358155139e066213ec27d0bce004496c861b0b2a050c601427d86e209f400880fb0b2a2d4c0a1814d1c720042397cefb0e6e3c5a1b8c369066a004413e859506e2050c71c814d16a61b8e1138e7f104e39e472a86e31b4d17de0088217061e084a13ec14304f90dc62f08143002209f42ca861b00de38e20a1c011028622c45b583710c8217dc484823f056517de0088bc302860504584803b16d60dc4087822c86e300440a18bc302822dac1b881c527a1050e0088bc302862e4c01a85f7169227fc2f08011178601140778b05220e43c4380c365056917de0088b0902862d244ce8a1f0bee179c06582e10086164436645f780222f0c0a1855115f208b20a1c143002207149e8836727d1050e0088b49133a2c0c3808225178624bc50f81c51612179c9a9862d05c216243ab814317da288c24b8821187e17da380c011143e0714585830f00ce276c16c87008bbf0c0471381988aa34f4400844eb923a0aca116c011052a08b436d870f0bbe15444ce8405007a177c2a8829502d608b436d8011133a1074a26842325ea1914275870f0e32256463b81db0022042455281810e5e2d840c986ce8e5f0c3c12987d1097e4222367d48714462d841f48d35143a115c50c45df852a1c3c11685910db600444ac816b18ee1a3c34583550cb2196c21286f715e6327c1b183288aa3004414a870f045a1b6c4ac816b18ee177c367872f0dee0a540088c7702d6256411686db0e32177c367872f0e1e164433285f30c3640ac27d81430ec21dc42a88aed18d22d3461f8779260d154616d8ed513c615445754761852a08b436d801118ee05ac4ac85df0d9e164430d902b091e1d823b8c3352d591d8627d887710463a5c19a83632aa51cbe0088bc30dd31a040088b6712351b3e2c8897325d641a450f45df80220a5427586450e3208b44ac816b18ee139427b86cf15e6177c21186e903b60302374c5910bfe124ca02868105f6246c78788928bbf177c0b546cf80220a5427586450e1e08b42c886410db605ac63b86cf0c3655e40a186e908ba114c16d80a909ee13d4272801101de2c0c418803b2e6e128c8868447044a1d5c5be46e9852a08b436d80110b22186cabc82db02d602a4322870f0e3203bc581803b221a08943ab8a228d9f1c3c14a822d0db61bda35dc16b063f267c35d422d80220c7c1b380c1063e0d9c1b1829502d608b40088bc3084a042432287150e1e1c641878b6103262fb451183290ab20ba4b3f431f852a08b40b580111786109438c895918ee1b3c18182fd15e60c7c0ed83688d9f1a340cc46cd8606292c0cc46ab810e130c030422d8dd205ac14a822d084a1b32116c011052a1914a1a87150e1e1b3c37483030d56019c1b383630a5205ac4ce8b03044a3a5c6d6967f074a2ffc03a822d1c1d1ba61a0816b00860a54008870f0c821c5437486f7880a00f2374c16b16122c2c4e546cf8d560662366c16b2cfe1aee0b5801100ea0e94a85882f04ee24ca355c16b00220b6c346836701811a3616d89cf20ca292a336ca570ab227e2334c47902a640ea294c7110a51199e7d2872f118d11f66588c9708fa32ea08ec3b9023a1122319c061012501c625184a700e1177e5e180108b4b1654024821283af075c9f04355943e555a0ebc719001600440eb8bc326d60d542d2943886ab075c005801117864dac2ef8719287200441aa86330b4e2e941d7800d114a1ac4324c5e70b2a186a319c011097a144459e830f0025177e005816b01fe16542d285df0a222fbc7c945df82d600441aa85a7174a0ebc45285808b4b004417a8bc5167a0eba267c233155106661b7834106de066438c8e9b06d50c5618a80108697300c008431581562e2a0ccc36f0696019c18a85a503310d2e0cc836f00220c5426787ab0576048c0ed8e58862b0dbc18a806706962d7c1b78067179601740d8836f0022066438a8ab512c24c7c2388aab00ea208490191b10f822abc3468896862b0dbc0cc83150e1e1c545af805d150a2e3455a431586de0d1c18a836a899f0dbc3878db286df08cc1b78bd900162f7c554805d162a31541198aa906de2f640058bdf00ba2c540c781990d7e1bf431a9689069e2f8434b8a5b04ca45821b7c23306de133c5ef870d04ba2aa2267c233099e314c58a44cf8466) (ReplayFast.packedGroup 6 0x16440f28493080a1c3c322871922124bd40e5851705e212541a084a3094a129c1b485bd053a073c01e81da806301c401881c92d86079636d82eb12e90726357803180e200441b3803101f62f0c14a85290282187c055877f01de011c387871503920794312864b07d20f4411c861d17022e1454489a917050796038836506ce00c407d801116062f0c0a081c9027a34aa0e4c2950cb607c412c85cf0baa09c417040318022079414a94db138e0c9c1928b97080a0d9c38787190e2a00c414f86370392190c129803d0c4a187c14a80ab17161dfc1f488e280631c5438c801103ca0a540f880710cb6536c4e38327064a0ba41b286650c9616fc2c588b50926173c2d882b7006204f43bf81db0d3a218c8759081063e01742388beb23a6280a18fc31f00fa1dca174c3fb05d10c7e3ba876285d3155427c859d0a2e1a2a0f2c1e5064a067411641e580e2164436d836706ca0044b56849325ea079426e810f252d072632187f0821f0c9c834407180e203ec008831f08e6145c0878365039214b40e882e902d6108cb3f804315e643b44f984f721490ba608781c906ce01c43fe876083930c7c038822d0392072e008832501f6145c23984230832532494d41c9845a0c9c18f807101f6145c87684a1045a0c94087847320d21d82087c07101f60c7c008810f045a072c0e487168397108c60141c98a2e126c0aa82e920c6300a087c0fb0a2e043c1928347039607242d084a7072e43b2087c0fb0a2e07c40b5967f0086043a18fc31f2d8601c407d834b08461074212831f00ea0044346822d064e0c9465783c709f2267c23e468d86c601c407d834b083a109418f93fd0d760c94193875286970d2c18fc71900e20d9c18f868d122e0042346c0fb0d1a1ff40ed80e120661fe23fec0fb00220c9419380ab083a109429681d109f20f1c5a084770ff90c7e0388011045a05ac0e88aa5063d1ff618182d88e2f0c6c1b4444f8cee0662164c0ab24cd01c6008844f00e21c5c7dd851b059101c614a831b06d20c9419381ad015600444e394db03e21b340aa8043168227140118141027a10145cb90330a2e43b42528071053e4b8c01e47f9860606623f6c9c30c951f9e01f8a528fbf0a740a344a9895211dc5fc47db877219723eccd6f28da35423eac055079e00b48b680828997183407d44c999b6132c26447d1854a311213ac2a504e9085e022858f042d1eb64f581948803037c20047ab9b9a0a1c7c0478f860a281216ec007093a0a4c13382dd15d22b4456d839b15c51c9e00382bd05721bfe1828a94802f005c50b46f3833a0d349cc8195065d1a5646389028ce716443208c5a89072dd40038a90890349dc24041a789063f640d3465383d607bc14a4607abf213e22f0c23f1981140631a834f0d7e2c4c00894130d2a57a40ef41a9949a140444e812d13ee045c505818f16a21e3c94181a90356207c411802f014211165ae87e9223a1c9a139cfc10dfe17842e140818102045e1398117175a002c43a91bf0e260c345e18c590ca509ce4fb81170d5a09cc528921b149d09ce08b86ad13ee016c8c58a4e822f045c1398a50822f2eb42228607022d11163778a2513ed09ce2228bac822f27dc5d6900f00ba1bbc527835b146e002c52384bd0a2211cc354852d113e3edc43e886f0de64a749dc83350c3a29bc6878ba904ca0b4416982b5037e046c08b8d9510aa180cb11408194162944040938d149902064fb8a51010209cc43a405b8d5a1eac5268bad16aa282c339805a8f575d0cb534607897a1a1c9ce8bd102e2181a139c71304e5181e8df92e90c0d1e3e4fb849714991e2e384954e8f0b222439b845d14411e0ea5880928efb00fc81646078e261b92186c30d0c0d046608c8e168ef701145ca4771ab520bec0cc47379702223c5bd4711981e1154608462190f22f92303c9f701922aea2f6c3171e9517460f7827118b517160058bc289e32d2c5a98d2e89db1384ba844df96821b3226ac5c5142d127e0228c3888db0d3474b442d85fa06621bbccdf16e90dd604d882b1af10dbeb7584632cc10d1602285f6850317b42f0829484f323d400389a484e709cc303800b13ee0c345e191bf04f20dbc140960118b23702140d1bf00161a1c7c9427980162f0c16d816309aa3662139c5151ad104b613c88bd025a09cc8d4888c84f304b428f846d06ee223400388a1101a207c23893bb116d09ce096889100ba2232096c12d1142001c446412d915e223409688bd0a4609cc45b837508da0ddc3ed8fdf0902558435642738016223400880fb17865c54453412d911a441444885250e2222141ba846d06ee20345a2875f0d5a42fc0c283450a2212f444d815d1c322402069c0d3025a09cc4e0824904962f32139c12d04e60b9c0698473174a13c427784ed09be2edc145833084e7034c026812d0f22308c1248bcc825b034c09689c104f211cc5d280e3002209cc653427981a604b44e0847305022e92096c49f01a601342398ba503d613b423c84df04f2174409685d704ae022421680ab0045174613c849f01a611cc5d281eb0ba2175c12b45d189da11e426f808912a210b213cc49f01a611cc5d284ed09be0e945db80d3095212ac09682791abe335c2de449f8952127c120823f07d9096e2ba85a304b50a0627684df176d09e606989c1025a17446af42738016))))) (q (q (q (ReplayFast.packedGroup 6 0x3d4222422d831e03140038da31b4e1dac84e8bc3201620849459325092e03ccb328c2680b705d4003889f045a293c468805a845b001c0d44175a6a607844fb8a01229a21445b24113800e1e3a025c04b0652179ca0985950c923224005871b05e601242d283290b2a012ca4f9413022602ac494817503ea193c1e292790d824e620bac3290bce33bca09863f0b9e0ef442541138652012c67794390c92169402481130bae214a089c3290c92002c0248113183a09d4327411398e20ca4a0981e10ccd012e025836b05e603ec202942f284a50e40218b4106f600f2025c021064e0bf432087190b4a1914024801d01f6504c0ae85f300ea05d49cc81f50d4e01cc11f82b7116204fc1b3837f009611d4635904315d5012e03a8c6b168a280a010c59113ce0084323816b299216a42f381130c3608b41cb82f109160eec190868f05ee0dac88483670afa012c334817485e30bc434943bb93ce0084089822d28720026004801d06ca45aa1cbc9e7004205ac2f381130b22186c1168491091e50e41b3c009091610a2116c9e7004205ac2f38113287219042c8861b0016174438d411393ce008436d9438804300844f3811327a1008602180210c1a032a0e8c47712b207bc2f382e08227279c36d802118ee2564116811303a108b636d85910aca178c2ff8afd091e1a2a0e8c6db004219144f3822d003e2d9c17b81d106cd08b636d85910c3610944f3802112b231dc170865915e60e5c0e8c22d03a200721cbc6db0b22186c17086570016595a1b3c1ed260a1fc4461411393ce008497a82f7252d00862c881ef0bce186c20e8425004219cc0558b410042002c37b871a804307bc00580ab0086279c5a08367004203f41cb872d0086279c34784dd0de60bdc425934d0cba53cc08983db15ea2a1c5bb87ef16f10e5e23b86811a46010c19089a086cf07bc2af86310fca1a2c97a847309ba05bc19089e5056d0d8ea4f9210869712ac25442178f0a1cdc50d84631711083e38d93d083fb01141078227152e085c1e080c11cf639dc73e8e79080e07f46628e6683fb39e4091814b1a8a0a9414e87d503fa393a13fc1ad1786002c13f81e1032109fe13f81ac868f273c216427f89322f0c005827f01560d1c01d8034868f137c193c367003908e611c87d8863f09243c44131909e2f740988690839b0a9415181cc862b093c04c430183ba30740f040bd8ca2193448780bc85db157c2ab862910e5035601580d485d3129497042c9800e0a4c33c8ae8844331f45d441f584ae087c12c82090afa0fda0f2c4cd000e239a0c9c7ab1e41044e64882b91e2104260038ae510a22b3207bc1ef01ed040e1248b5282030404002810280f719f434182e080cf0d141798c94803b079411081ef003a01ec07d8071084610941a085e703ea0da408982e90cea019c0cc83010db6190433987190c8a064c0848b9d0e96442c25880fd053a18ba084c66501f6101420e842300222fb4511803d0ab2140c9c981090dd2513436741138442079403d834100e203ec0088caf03de010c0558b41003a052c4f2815308f241a49f784050d7e00f203dc1e5044200440c8807b2d8600440558aa7220e0bcc0bb90650a2e122c5cf407b83ca08840088191220e0114b618571068a27041078bc5192a249a00ec011059206441a0836905da01ec36d859105ee4bac00e407b8022079401d8221015624a4164819106820da417680fb080a00c49c78067022601ec4cf9425033e0dec9f7803c80f70044164819101f60bb411081e506820da4018938f00ce044c01d80ab084a108c0f790f50c0643b459484a50e5601ea089c17721ea044a176c22103ca0044164819100620c542ef822103de179c07d86db0ce61bda174c5912ade249a164c22103ca00440fa96c306c60d1466282e70b3633bc8b58253884e441a110c1e500221ebc9e98e3f03eb071473341e5802236840088cad195e072c0388c030b2a03ec24587c7064210a41b4804d0bed072e73e8e59050e369a0e4cba522b21d7203dc6450c8256e448d40718062004407d807100f607d4212967f00ea01140e489f3027a072a0e4c031002203ec038807b03920f0448481c5002207d40f88327090a26ba0e4c6410391072e07d84231661072603d8011006203ec03881f5084a59fc2118701124d01ee38a8009801201ec320831b06ca0cd400880310dc6270203dc0310392002432287190c8201ec07d81f105a6246c00889c104de135a03dc0fb05ce0da400889c1009a07c416982d11236008c1dd82210b7a095c25c83c500be4a640ed4009806203ec0e481e505da0b9c0088071080a16542f981f100ea160432285e7064a072c170870f0e321904193807b05a20c6c45682c9001101ee01881c905da004407d807103ca01d42c0831b039200c4176801101f601c40f280750b02072c16881f10b2a179c17084e1289a1c3c19386410e320c9432282e7080a17cc129800985d20a7401e801100121a542698207103217043b14009a8e204841fb800900f50ba603a82b72952087c269877d18161d644e8866d05d252dc283855914cd0ba6912876284a7004403a826f0b01079628b889483970b4c0e4c011006203ec0388a3d0882294ca3b83af033233fc03a407193ce196c17786db2d0e2a5c30a403180e200c40b581ad0bce0c9436d80fb0c82) (q (ReplayFast.packedGroup 6 0x3df4016837b000a18d40404005800a009c0168007060a00bc50240518a2a1e2a017c70d1f0100ae0898080800701140014027800a3c6c7b881351b8e04bc70281371afa002c7cf40059cfa0dec01681e080070a9414a4001800600047b8802f00561874016864b0c9a28c41208a071afa27046e3968d02663da2001c02b0c3a3b9c0018f450496192a001cf1b1ee20004017802b005a27047b48003026a04bc09b8dc71c0a35f4278877b2822281c2b98405077e0e147bc4003805600044e08f691ee23c6c017861d0c962d1c51882131afa00941e68cce80033dc40018dc7000204d478d4001800201447734001804e35f40018dc7002200bc015802d1e360b143d387a50e4a1d04a468f45000200141248857019d009e0018dc71ee200bc015802700a23b9c78d8ccf00720efc1e68405203a3da2028c0590006014202cc0031b8e3dc4017802b0c3a00b470280a1087204a402c8ee7010635f478d8c5d284e027a041c1eb007e08fc20040039ee200bc015828b1e363bfc0018e05025e522a001c61d000635f4325802b049a0492001c02b1e360a2c77f8f71005e04dca2e82c5000600143d387a30e721cf40418ee707a23bbc7bc4051853a03fa017c36f1c0a089c015802d1e3600bc7a280511afa014c095823b01e204b47bc828b13be163c9558eff05ce38bc0f380a520ee3cdc01483ba80a300ac01780451e36089c30e802d06563b9c1188f7907ee1e0a017cf4500560e5c6be803f06de381478d8dc7024e089c016842d0022111418f959d05ce38bc79b802f000e045c0ec8e7c805f053c0f4802f024e04b405090590e861c8c0288092888b00ac1b78e051e36371c09383971afa10b4016858f1ef249ac773806318fd10b64858dc71e36089c0168b53114a270415c8b0f0d621ab464a837b06190e5e78d80ff044e00ac11d822f1ef23b9c2c782652632084a1b7c36f072e35f21ddc8450f350e5e78d8227047608bc7bc899b1dcd0dbe1138125805600b43eb402b877600ac6be8f45035a283c09283bb005635f47a281ad06de3b0c7bc803b005a4a9c1df84991b710dbe1278a0e80573c6c1dd829506de0e5c1dd81ad1d8608d47b88137005600b466783cd1ed210a602389f2872f0a5476182351ee204dc1dd829d072d0eee7618e05035a3c6c14a83bb1afa00ac11a8f71087210a462e87a70f461e1c40d940128d110a678d8f711c0a04ac30e8d151a2e3d142148ee7199e0f441e68f791ed21534210841b0b6910a678d8f711c0a10e4095861d005a10a4b298bc28853535c50e43bb835a0a5478d8e050c3a00b47b8812f08720eecb29837b08510eee05583ba8853292400389fc88031c8450e43f7940e0a2a06ac05301a90f3e2c58492820308bc66740f1847608d47bc8a071d8500b67c0802d1e8a0c9c18b4039a8b20b140028e710f4d00b608082271e3600b476181ad01e23de42ea85d725823dc47b48039079e35f41e68e7d027a38144f68735205e3d141228ee724c210a21e7c02d07ed03c601681ad129203c2092c2431dcd03c62df81251c0a00b40d6829501563c6c0808d7d04aa03c414f8f7d0b063da417bc04701dd03c60928e05005a3b0c0158f1b044e03c492f4125805a0bdc0d6402d8202048c09283cf1afa00b47bc8401047a10b4773402d879e35f401680ff1b8e3c6c11381010246175c120901d1dce3da47b88147079a0a943c98f7d18de1cd2200c3cf005a03fc2df87df04ad0f3e01680ff1b8e3c6c0808123012208fc126901d1dce3de47b483cf12723814152864a879f001c73e813f1c0a25b47b84125805a371c78d81251afa08fc1268ee71ef234a4702813f1cf904960168dc7040a100408081231e8a092c11e8f791dce0f3c748402d9e36048c01689491afa3d14113824b047a3de477385a300aa409a016c02d129235f2016c02d0202048c092842d80e63de411382190b46153c41482571ed21e5480e8a97103a0efc17a85cb0aee3dfa016cf1b044e040409185d714620904b068d7d1dce3da402a802d1f02190c7be8f7124c20f343c644299efa190c7c043cf877e0f3c1d08f68877728a473e41259dce08f47a241018016040409242f7827a39f2080c3bb035a06c41dd8ec3085235f446f8f711f0210140918f1b052a480411a813d1c0a0bdc3218f7d2ca610e4080874d0ea21c943ff949308ce3b9c02e88dd048a2a3217bc02b1ee23de432583d10af6274c17b442987760fde4a481ac878f1afc38d43bb983a002c09243979dce2b549304125824a0dee7c083271e890dbe14e8ee685ef0a7c77342f180861bdc07740f58016192202dc05b01ea06c40ec923701ea06c40ec805b000e0bc4289830d1786369a178c0f500b6001c17884bd0b4e063c0d882f7018a07642e28da685ef001c8b18a4e85e303d40d881d900b61c342a040f581ea016c65f81d8845b5c6c4d6819d06a21afc295847318fa23ac27c93990bde1a54b6a922d080503d607a805b0d7e14ac8a68b65177203143a48a7b1b4e12f423740f580b61afc38490df25ba19940ec81af22de29ea02dc05b018a03d40f086fd0e0e2f0c6d540f580b6031400381e1229a03d44828b2b1772140c43b8cb710422c9484e8fdf1b4606948b3818d02ba169c3f9940506de39e207ac05b018a001c0f0822d134e268c6198fd5092e4a0c0b0881f1046) (ReplayFast.packedGroup 6 0xc607d800d03ae00840048011061e4cc2006c02100220d040188a7d0aae00348838b0b05b20ca2006c011004200c454b800d00ea012c0378341008a17d44d088f68063003403a8021009601bc01a8341003a05040f58011006207d44e08b4b00ce441c0fd85f529da3252033c01106523a5c2a44031801a01d41a0802100ce0b9c8838328801b0084025806f068200c4006834505ce166c8b5832919de094a006c021009607ac01a81d7068200740a0803103ea003423d808326a6081a018c44f006101be01a8341003a05040f58909038a07d41e04031806a01bc1a0802100224d4c01880fb220e0ca45b4965e809700d41a0801d027a00840088a0704820adc321811a80631bdc01a402183ae0d040258011004200c409394390106012c010803101f6044c28d812712fe4fbc05a818d222a1994a508075006a47ac48a94130c2604cc35c93990e1600740a0813d01c252a415b863f0eae069c5f640318096008435c9399035a460c4cf803106d62f5417586e480630c9c01882fa804300d40088021052a06b40559353014a0c9c01882f10ee102960f4802180960294008832700621dc40108346810718b401a404b868206640258011064e00c48b58cef03ce273cad481ad02ee124421389da809700449e880591a3e348ca1c8083021e03ea00ec01d06d9012604f8058806b00440248035064e00c4025403580920044a1c812b0156075c01a8010825701242a840599e420b747634035971600d2025c771068e00840d6804309310126008804b001a075409680490b322da4b8e916b025606745ce80fd0d820f5c8848013094e073c14e88d50c8a0162095c1d703b604aa024c1d7009601240088a69001101260ea832703ae0122103c2cb17fd012602580110092084c2ca93310b2a00444d7891280930114024807105fd07560eb8011009607542ca8b530069075600891bb135e064a0d0c01113820d84452916b0d62126c03a404b8682004402588ab03ae00241b58935075d046e0088b0106d5039e25b84b90b79012e08d82090096011400e81eb00222a8c4d780e70afa087c157411b809601140088a9707822b5c4d78aa71786597c69388f7124201d2025c719009502c61628f708097012c0ed801c809700740f5801103aa0024038827303420824103832922d615f418d82a50162183c08d860300960e2218dc01d03aa01c41948009040e21b40f5826f106d06860f58009061e01c419681a106d22e749cc832b0636190c0fa432b878a076a18dc009040e01c41968b9d061e0da41de81da84e71c5400488ab0019085e35f827280e300241738f4b00120b9c038821680130cac18d8011001200bc0c9400980222a5c22083af01f64d340048366865700441958193065600be017801086570c6c0088a9701f61f9c28b836700690c6e265800d042e0c9c9c34311850e000216ec28500010b163df8dc2842f4cc400841e9802259dc1bd41e7ab5200844e741338a3618a4099867f0dcd04ce31483ab233d04b61b2801c825700747414127864e01c44c14125982a017455c4117833a0d3419741138c1a0a52068c0070dfd027e06780fb0be650e49e880ab269e034404f80f101de27145b580470452044c36582670c9e0fa430e82dd16da2dbc5b983d316e1044e04f9439019e4f445b5822901e2034407d848328724f4405580ef008e2dac3278f7707d218dc08940f181e2033c06880fb062d044ea3e81e5000e2a2a078c0cf27a250e405580f10332044c4e283028227033ca1c93d1013e2f0c31f80210ee20c6c1ce82b681e350e49e880cf0bce162430d86b90c7e027c06880ab1a460b6c0418f77064a0c6c4e282b70d9a0f3c68586e1270a044c239849d14ca08a408a8216813f0344a1c93d10bce07bc05580cf01f603c42c485b1022e0b840cc809f0cb60c444e28a4a81e34f4414f864e81a350e49e885e703de02ac06780d101e20a7c10f81170b12193a08bc61b05c227149a540f18bce07bca108b6b102a186c17094a1167e4d2a068c0cf28724f4405585e70332020c4e2942101a20a7c3278245079e1b32068d4210332020c9e885e72872033c068849328724f440cc80cf0156271407d8313149503465b58814819f1844a1c93d11a46347c08780cf01060662067c61128724f4420e8d23084a002c68f8321019e47ac30485ff03de5084425819d1931033e067861128724f446918d1f021e034404f40cf8c2250e49e88d231a3e043c0f780ab084a107430485ff01e2027c05280ce822718c49c287e518c5043e192810e81e35084425819f078a2e2a067cd2327a2002c68f8321287200ec9e880ab1716033c74140d18c2250e420e8425014a108c30485ff022613749e8800b1a3e0c840f79439015603440cf80f113ca24a2068d3d103de101442586310fca3ddc7638d811eda3e0c0688eea8227002c0708c5081e34f44a1c80ab1252052c067d3d103de50e4055813d189e0772052c0fb099610149a7803d00224d349e880fb0bfe50e49ef81ef084a1074304800b09ba21b442593851e1e00d204fc1990882020e9d380212d9100ae0eb802b0e1a075c9a7802a80b30044503802f864e4cc2016c6290b3e1c6a013c027005a08ec3a3402d805a08bc77586431dc900b66c086431af5009e7908ed31ace190c3ce40058c6a1932000c0270002))) (q (ReplayFast.packedGroup 6 0x85c4e3822d88e6034c3ae42178836108427c82078012527a0fece811c7e0b8c70940c1818206440e581fd2ac507e636981f587d201920f4ce951d260f2c74541dba2b20192092c6350d7e18ec1a7826503b604948b041e78fe2005a0edc63b069e27720eac0090791065e100825882b354440ac85b10b1e0b82099c91b1785049610088ff0529042635f810881a332f406895e900ca0024b8d96d504ca016c5608a0115be0af41af8ce727aa1f0a084c6350265034629786350d7e06740994065821201940038ad12bd2034208fc6a7059a5c3a084c10900ca034443a8305017e0af4790410980ca001cb428ace818b236c00b4065801201940cb8ae480cb019400480c5021214bc12e8ab880cb002455c8065021207540f391172e86304a062c009021201944c3812480cb00240cb8b23021214bc55c80651506150c38681d504b90196004819716460d3400481090016303c0cb8b231a1e01941f987111572031460b852f2bd22ea4132835b08da2f5c0048ab90a1e04248c58c13097a0b1c7db87eb150103160048109032e2c8c3ee80091572065c5918109148a03140058bc30c0a370c08f8710800b18d4383848d00090756004810915720754609918b0e26305a0eac009032e2c8c08481d503a6291429c853b1572261c7db876f0fd621bc0f3822d0012079c60b850f1832076c005888704ca303c80680650e220fcc54041e7a73a1ae40b886f283b7143c35488cd126d0756084871300122ae460b900f2316304a0cbc00902122ae40cb81d52bd230620eac0090fde305a0cbc009157204244c28987024a30640cb8c130a1214140af4197801204244c38125183214544c54125869e1c2402896a70b22085a084c009021230640928ae517620752084d1d5001204940ee8009157207540928ae5182e002424b8821213a207c805818f250603cc8ed83350792291429e932500ca26dc9c6863d183103460ea8851000e04248ea80d1159d042600481d5000e04244fc8ad115ca564408f806508b6065a084c1db1a9e04220edc1d5000e019408481b101a2076c56781e7158e559c40f8c4b16ba0b344ae41e78d7246643328e7303a9076e0038ad08213002408441d786720d5a0eac009182a001c56640d1801203440038acd15ca11c440f882316ba1fa488e81d515a225343528189046616fc039819d135a0d4435f82cd23360c2400b821911d107560038c8b1599034600480d115ca001c56581d505262b420eac0092e3609943ee87991505034624e870d000e02fc568406580120192034c00903c1005e0048069000e034454a8339002e120c5f690d7069a067454993ef059a0c1c3dd87b921d621f42d740d1801218d4034800701a22a4c00b848312de29b418b8e6703c2044458640d180d2005c8ff8c9080d30024543801706ee120c24b881f201601a457a818f0c760d3c0d980f30c6a0adc4ee8cc112f2016a034c009002e0ddc57a94f70905005e00480d1000e005c5b981e903b5005e00480d1000e005c5b881d7201e076490181e70012075c0688007002e2dc480781d924060dd200bc00901a2001c0eb800b16de285c22a837500120344003800b16de075c50b845507e60754377852f03d22ddc1ad8b63002e143c46184c100d22dcc288900f2e6e07640ce86f3069a361c36088b503ea192c96b927883eb00245b785f308263edc3f5406980121304068800700162dbc0eb8a1708aa0fcc0ea81e916ee005c354852702ca1ddc4778af503ea49ec30e826516260d3423682b509de29bc034853e83eb05943b581a483d30024068800703ae46fc0f3809b142e10c46bc41e78012002c26a41d780120344003800b16de075c0f38af5031e46fc3898b6d093a2dcc0b283811086033443a41e7a372075e06881d70012001c5b981dba3162dda0ebd00f00120754068800716ee074c3f78af483ab0024068800716f21c342f640d180120344543871303aa3c84393887483ab00240058a8b01a246fc54488c32d4e0144468848d0692199423f8a8e81a300240ea8a932bd22a543548a87218a21fc44087f7213e034405f81391512219c93f81f9151907565368009150e57a454a8339038a02fc1f841c580120c5a0dfc6450149069e78b8d67079a3c520d0c03b007e06b20b4c00917ee2b0a092c009024901a603481bf2b4904ce004835311fa1c12096c00904860c5a095c00903ba300a093c0090d7e1ae438d8048823704f49f4410f8926105a07dcf9f04860aca05ac009060a0b2467240a59eda05a46c04083851e50441594075869a09942ec8b1280e305ac124875880df00246284067801218842308d1a8097002464c4035835a00d407f403d80122aec02e8be48063002407f81ad00161c343898031024602c420589bb060a308455d87ef0e3e074c01ac14d14621fb2018c0090e1a002c01580c9137602fc186402f80561c4c386800b01fe4ecc5a3861b07fe40745789575247a00bc0038021017e1192017c009131a19bc4cc4021800e002c38680bf15b50076377800915da28cc5604011801207746d0400d83d607bc08940098682007420281d700420034038832904e607ac01a80090b2a179c644803c801300740eb8021001a01c4677916b0012004421789c1005e47aa00ec00d01f600bc01880fb03ae00840068071002200741b58bc50341) (q (ReplayFast.packedGroup 6 0xde1e48d771a6e34f42bf8407006e23c21e4c5db07920f4c70080532dc10f4e2bf84070fa6253a1e4cef90ff637ba1bcc0d3040e163c5d28feb07ba44a487b903d09da0b3e2e18158829f3c5c7018efb1eea38b479a89470caa053c3cd87b1059d08ee0858017028208d60e28234846f24243228260846b35b475882351e11042e00b8e590216242432282368217396400b823b1a8a042c3258e7b046e08c41bc8e4a8217000411d8d451cf200ec32980170c8639fc1e483f703223abc071829b2886042c73b840703aa0dba1e4c0010bb639e409d8ddf0f5e3954071907728861e8473b88490bf508ee72c801700e608d411d822f1c7e39ec7258eef02950f1e0ea8a7a877b0a5405580ee877708bc77443b9827605f401d852d01b21bc4463899700c108de71f82371cf50ec673c8e77079639ea0dfc1bf0da5066e0be819a8393403c0e443af838a0804189431981120192183c3b100c906a63478f84810311cc01d973f0c6500ae0e28e66800b00ac0028081000e28143688a0082eb02ec58c400582ea0c640d48005060d05d6003817487571304032439d942a01921cbc2eb000e29e21c4cef91df60f341e58d631dfa28c41c2c645052904a64aa8385025204d46fb4385ac363832178cae3000e0bc2133c24f038900be133802e812f169c0d187a90cde025a1c0c0470359068e15787c50591025e0d192ff07020594162402f812e00bc14a402d8c960a9407f4009801200b2107c009041d0df600485ec80b7002402d430180120c021b1c00906c5079600481e486f700243d6406d801201b2040c009010106a600481a884f3002413c43778012133a1bac00919c90dbe00486ec86db0024595436b801220f21b4c00917c90c8e004832286cf00246904365801233321b0c00917e90d7e0048caa86af00245dc4351801223821a4c00919910a260048288868b00244f543418012246219cc0091a050cbe00489ba865b0024896432b8012546a193c009131d077e00481de863b00244d1431b8012236218cc009113d0c5e004890483bb00240ee41d980120762189c00906250c3e0048c1a861b002459243098012307a183c009149d0bfe0048abc85f7002461242f1801230aa175c009164d0b8e0048c2685bb002461642d9801230ca169c009185d0b260048c20858f002456042c580122aea157c009158509d60048ac484e3002418c419f80122f7a0acc0090e35046600489aa81d300245394097812e00bcae94097805e002c31b826701fe025c7f683b109823f84b6b409784ce18dc0f580970566035e1208158812f002c017826701fe18dc0f580450232006408a80e8805f035c0178645012e18fc989806500161274b0080a4812f00bc31f84e1088e0ee428a864504e24c4c488849d027e025c8cb824d049e09d43664097805e191431f891100163e7c138813f09c2111c1dc9313012e00fc0cf4275849e09347fe877084e73e1c1e68f8881af00240178645234e128c06b88250fc509c62a291c7094626e20f4c1ed03d602563ab8255002d00be017952900ca002c0f4809484670b4c2d54095812a067a0f4d01d0da50256017952900ca2c74369402f801600bc01d936d0c8202540f48f9f214e26cc70b41e98b8a025609d8141063900be9b6802f033e00fc320860b03d2002c1199333012a4a9c1dc844c8467002c28884bd0466403474e423380563fb402f8c7f0f3d00be017936d0e2614e41198267276508ce323800b0a4e165401f80f50c3609f43b687db205500be005926f005e1514251876d0c36165404f402f805e16540cf402f8c8207a4937800b0c36179c0b58103005e3d020f4c009102e002ca2b89770c821c4c0cf859503d2186c5a9810301ea17941ff945f08962bc409f8355247a0f243ad856083d3067c4bb8641051a3f8408a84ea833f099c0b5419383d20192037c153133d00d600481930c1a01bc01a800b0e3606740254193806a0df401a800b024e00240ce8192824f00d40548047125200244e08a97006a02a410b806f09ee13d4005812704660a940cf83011ca508ce004800b06021eba093c0090016192c60695cb230637a2037c217024e2704119829504e201bc31a966e8467085c2c985ff00dd085e32984230c8d049e00481270bfe189c01a84f709ea17c437e800b033a085c54b81dd039626bc3258cab16022ee427e8b2a842f00240c9c1dd0321049e01a806f0c12166c2cb858d073209fc77b865c81fb0b4c194406f8c6a316a01ac009001600d4306806f01fa0f1c0c940fd842e002c09382ae80df00d403780fd03270024116949f207503f6037821704e501be01a809f001200d430685930466085c00581eb00de30740c9864f0b9e1f8407e8be8832700240f5819304ea2fa20f0c8d520cd01be005806e83271be4480403580120b1410b800b032630740ee80348327078410b819283c3002410b800b03c2077c0e541e1842e15ac1628a9700160b1c8cc82f503c10b1e004823300161c6c31a95cb01a1078600481e11ccd0b1610b81ac84e7348c1394233842e270411982afa99206b42d4903a84e7233c68f903a84a719140784233938208ca10bc2170846002c12981eb0b3609cc15786290b3e002438d91ba855f18c412989c10b9e108c325427380121afc07e86b90c623032129c2170467002c09342178846) (ReplayFast.packedGroup 6 0x6b4055809d01c628a4329829f002a0f14037d1ef002d00563298295035a02ac04e80df01c628a407880d3014a190c1408207002a11e404c8315017a19ac33f86570cb21a0454c84c30a3a4ec403784bb08862992078c09d035a038c05294431f3e0a540558a290246194c1af80f1044e4fac1e2824700ca05f41b7836d076e11747478de329063932078c1ad0c9a0d7c04e80e3014a510c2df8f9f052a02ac514807301be194c10381010cca162c09b8015010e385c41a80f10daa460c26186ab077232c465c8cb5080e0dba09bc35f035a038c7cf8295015628a406f86530de202640be8fed06de0db41cb95672c16208a080c5bf01c63e7c51480df02021bc4133837082030d7c0398015010e385c03280f12416071c1b7836d072e13fc29940f180ca0564068836f06da0e5c1ab83ad004a0f52052c1ad013a038c14a80ab1452037c329864b014a034e46381cc814b06b41af864b013a038c7cf8295015628a409180a51bc63a3472e926b053e3932052c36d013a06b4071836f08a6574c1cb409d835a0a54052877f015602745c540a580e6000a04ec141032100961df81e508a2015200ec035235d002625b84a7138228c41f24003804a000c00e804708462c742c983a508e612fc5e18b09161603bc054800921e212dc25783b305e62a6c288871d03b900260128003003a108c5e18b1d074a12fc73588a3140e002404f405585c6001c56f401d803a000c01281bf00ca015412981f8803b000c012800503c607e40538aa704a5000e00e8005000200940f180a7013a2a9c4f985870efe011c00181371e2a3c744a7829d0f9e08ac8ee8ed2813b02741df8025003a00140f180011e2e35e430f82bb04f63bec1528f73053a3b8c9308795103a30047a08b011edd0276012801d000a078c0538065013a2a9c30f409d803a0274002802503c6029c09b8aa70efd027600281e3004a10a40d3403180023c5c30f827b220e3bea00ec025006200d400e80a500920154032401d806200d4012800923a20072018c02500620274326864b0bae002204ec025013a0a54018829f0456034c8e8801681a702ac17b409d8062009402280d300aa2e944e0859b097e089c5e785d7040e00443259067013a12fc73584b713c22c1407781dd01520aa40e7409d8ca61444077857d1f3501560fc91d1140d00c60128031003a012488391ba8063011c80e83bc803b01940128001003a002c0d3828504f60e24018809d220e3af2018d1071aa5007603280250012089c00081f9034e190c142803100020a14032801d079a187c5808f40803b019411381231eca3dac75e85db04823b8402a8a2704c6188c00384570039027601283cd220e187a018cd530482053c09e8d44804b009403280f1013a00040ff80b1034e0f341438dc0804b03c404e800103fe06b407f825502460efc0a381f9054a163c32685d704260a74012827d006236dc6e481011b6109f612a8147064a0532078c0f1013a06b44e08255028e175c01640f1813a06b401a901c815f1734032409d813a03c43228ef0813b09540a380f102d6165413e8c850c8e07e40268a97059640745d282e9097e419c04e82f305ea40f4057860301660d8a17ac0f102d6165416581f9174a407425f827d190a09540a382e9013a01340a6861b05ea40ac28883258222077217ac6470cb90bce27185e30c522f1a165c03503f1095e323903b012a013432e40f181e2095412b825b828e0a94327425781e209540fc8147006a0a740f040f181e219146c040f181e2019412a8147053a19142eb8f211dd608bc00b40f1837e0efc01a8645203a03c212ac547000908460918bc283ff359c1438d2e838701a40e5401183f20b2c12d82f3029a051c1bc81c303c205ac80e8ba513822a5c25f825707da08ec1a484b70022139419641e1828e00b42c981ff0c82179c30d81150d721b6c36f80b705ea051c01685e70c8e0ba40f082e10e56198c31c8211064a532427c41c383f20b2c12d82f306f2005c12a901d174a12fc3cb804d0b36051c0a68647038604140ee41c3a0ce07740e1861686f300d42f58611235a03fa179c1f905e600d407142f38012095c12a81f9203a2e941bc83c1109a0bcc81e90f103ba32f40ac43798012095432581f9203a2e9425f90670b364d44023862b05c218d40ac943b0cfa3eea12dc1f9000a078c2a3809527ba07e42a381e3014e21340008405006a0a2c1bc825b1e323b4c78b89cd1de5096e09b8ee31ede096c77d43799ace35746bd825b1ac50bd680e80948597002c0fc8017012a095c0e48ba50a720c4c11dc2f5174103d6152864b01ea0a3211bc49d1749053e6ae8d7f1af21d3c69b410b8292201400240d7894a12d41f34053854205aa01bc1591d0500260918017021604f40a0823b00120b2c50383f71e82190c6b68dfb00a637ec77a96e11e8d009e25396f4801308ec00b810b028208dc00481f9138208b407182070c9640745d2802705d212fc2db400984760114b5580170216050411b813d0246163c7658a0707ee567417380e3006e190c16d86530002005c0a780091afe0eec78e40098b1e000406b83c9203a2e941ee85cd225243dc1bc800909da12e4b1882e081af34dc6b1882d1ab900de17382db0b1e567432980010b62035c4c48643077e053c1bc80371afe3dac78085dd07a5)))) (q (q (ReplayFast.packedGroup 6 0x34e05e81ad01b6019480e812901ce035c06940e7879602c2070c0091f75036e05e8035085502f60998031817a1ebc05e81370062441c0c84031800602f4077809d026e038406d86531462127c1e28091047e1ebc23c809d093e0824103865300121ae45d7811b0cfe279c01881fb273220240ad82a301cd03be09b80e1017a2ebc52e8190817b183405e40cb840e11e41909398817b04dc001803b01de032c0a785951212024451880bd28be081c05480ad16062c2c45881390012064c36b86db1f360d8c256899f03361cfc1e3414f801231dc4ac8f9b0dae4f4209cc00d161104de0e58da118061ae4001826f0b2a191c01f8b530fce4afc1e2865d05a253440a44131837606f429a411b85de2972080c00508b2117c017805992460c3a018c75d0d0e2a5a012c2c508c20b1a004c0250a32146c02c8ba50062040408d800900ca034c1e581299b820c4478a40d39e320c446e2400980b20094080800301a6145408d81cb027e03fc27280910012077453081ce8237009428d80590006034c88381410f5d040602c80d79462000a069c0250a3614545e181c2804b146428d80590062145427086df0dc200940028bc3014601940028ba501a6193c96f8a310bae1694098872881a73bc415281288147118c22f8368804b016436f85190a362e94018851509c2040406b80d3014601942ca8ef1028e0a941fa802481a7035c03285150a36016436f810109c200c42ca8ef10a322e945a99507028e00968c3811105420094069836f067a0cba06bc51b00b21b7c08085951de2179c3708519174a07ac8e88a9d16a6096c06b872b1169040602c86df1212028c00140598202016436e827f023606b4099c1410005046e0c881018dbe027a018c101006202ec05840fba20e1eba018cf770a3600c407d41018dbe3dda07dcdd50dbe02c2018c6df0061034607d80d1000e046c16c87dd01a2001c0808375063a0d5c4be80d10202046c12e40fb81f60014068800702360b6400582c9005e0d8428884bd1f6e1facb94811f86fe159a07dc00501a2001c08d82d90202002c164802f06c20a241ba82d3023e0194260816502660dfc2b784d908d61154063852322ae03ec3af876500e649ec4068755087504ce06384812be9047e068800702360b6400581a2823704041ba80d100ba46a41ab410181a257a4003816906ae063c16c850310ee207c80581b525060cd40798635056a099402dc35f00b503ee1f483e70b7e0e9c9ec40d181a203ec1ab8101229a0dd2080c0d1055e040457580bf035e0a4a080c6d1055d03ee07d837502024e34575410181f60dd41578337020103ee06880fb15d600bc968836100ca1fd40ea800482030c1409c802f001601941b0880715b103ee42882ae81a30abc07d8357069a03441328b1317525c6c35382cd06ea25743dc92f281a303ec1ab819d069a0abc0808aeb00d20d1419684a7096e05fc08d83750d7e0344462808d0005046e28f82af137a0ae400b8d4f1cd60d8403283a908ae14dc40f90cf05322032080c19d03a6001415e95e906ea3f4408f81d681f70abc0d881dd03b2048caf4830506e903563de8733061608bc0c440cf9ec23aec16f8f32814b09b405240bd84922422041c20d0c160a52021c0bd00860664041816b0016275c853802f052a18fc24e80fb074a05e450686988087020c0b5800b13ae00bc14a80d5019e029405e863f093a03ec50685b11532010c07840fb85620acc1a6948681e30b842be8232817b020c0b5800b13ae2f0c14a80d5019e02f4037803b2e66024c9e0807503b102f60058bc301aa071403a81d9093a4f041d280652e6602f206ac6091786182a067cb671365020e06a8083019e03ea041d3d102d60a543f294210c62005c0418228819f0354032934f052a033c0f8827906a2504c0768335069a03c48e381d50cf60d9c22e818a81e305ac14a813d028203c453140fb82d64f4406c80df052a182c05282e10afa040407d811b0b560b5c011411b852a0214078958882030294170816b27a2036406f861701fa0e1c13883db002d03560b593d101b2037c14a860b02464e14080813d028203ec2eb80d526a255ec19a861681ab089c2eb864f01e2360c7c58e0b1d9203547c44101a70a03ec9f580910bae0254155864e81f7005c0e283da81e318fc154809481a709cc6c140bd921a352a052c2950aba15a42b288ff02d6029408d80bc814b0294140834f0569029605e82810aca15a42ae816b052a180448d8b03014a089407840a5852a180463b85550aba07442fe85690aca246c05285e3050205ac06981010c8a04cc36581f90d1603ec3664133874a011c2888b1082030a04069816b052a15742b485651236180458185fd014a02f42aa849d0c9e1a2c3668a0d01e3046c15940d3852a17f41078600814b0a542b285690aba034c0a980f1014a23fa078c5690aca0a542ae816b01a6109458588fe81a705ac02180bd050215a44e5834f052a17f42b485650aba0a54069820f11fd034e0698569052a15942ae88ff0a4e05ac14a85e30aba15540e88afd0a222cfa069c5ff052902f614a816b0aca15a42ae81330c01029614a85e30bca15742aa81d118ee13e204cc295013a09b2037c2590472005a00ac1ad013a038c14a80ab14520294078829f0c860054048806e802b02940788643052a) (q (ReplayFast.packedGroup 6 0xd40fa8319007e1f9c04880fb0216007406940fb8156084a022c0c10056072c3d78045015603ec15282630426024207dc17b0c9503ae060802b01d6082407d81ca841300ac06080eb001207546d0817b0422024413181f5014e2132075d3e9180602ac001803b01d60242060c02b04a603049f481910bce070c2ea826e8183094c01582770396030413980450412161213bc253001207542ca8da1008a1614139425384a600d4139c0d70761094e60181910846094c1d8426f8b260ec2090c5a10241099e0558c8084c70fac0a5425b9cce089c0e2421587f208520d3c3ab0a7d068e3f4911d082104361d5866f08d61a84841897b10b601cc931837f101a0e9c0d3404fa74a05c47f28ca10346013a083c107021a180a12cc307174d095e088814a84ab0024071891e8497165c0da4247828e06ba119c307089908be04d80050222077210ac3070891048e0918a5e8427048c49440938246024a075c12301d50486091812083b3048c5d54069824601a20a6c12303b100160a6800482930524002414b82960012046c08d000902460488004810f021c00240e381c6001209ec13d0009022e0458004822b04540024111822200120e9c1d3000902160428004827704ec002410d821a0012082c1050009036606c800481bf037c002414182820012083c107000904fe09f8004841f07bc3e8420d80122f1a0ffc0bf02b107e60048354832b00244a04117832a045a0f8c6c506b507960048b3a83c300241f141df8012030a0ebc1b911f500de02e803683ab192414641d180120bb20e7c00919c107360048b20838f002457f41c38012186a07bc00901ed06f6004895e8377002443a4077801201da0dcc0090c3106d61df83a280cb0fb403241af87ca01920d3c3e700c9068e1c9806483270e2c032408d811a01920c5c3d900c905ee2eb806481230244032408f811e01920bcc39100c905ce1c6806482d30f84032415b87be0192043c08700c9054e25f8064829f0ed40324147876601920a1c327000e239208cc56d023104e613b87b2826f002459b41338ed211c2098c23d0496004201ec265066100de01e80370a5e0d7a02dc1590091012e27984f5256900de29781df026200f4025852f006d012e1a794130a5e4b9434b805b024900f609880d10a5e001c18b804b25ca125c34b8821024a30fc483803c809714bc0988159009504c600485191666199421b403d800e00f41b7412b8d4e1aa40688129801221c2093d4251939046e00396a70cca45bc2d34101801218a40804081810200241d7410186861baa040d01d010204042eb88f2820301342cd943b020200240a14101a03a02040f586b70d6a22d2040c009010228d42cd8ba503d600240408953002a59f4479408183d6166c5d280810cfa1b6c2074081974a01342cd943b203a00540048333010103be3ac809b828e0012040c1eb097e1bac8338628806300245994015a8860104004803100d60054040839f013609ac14a409b813603bc51481ac81df0244080409b80120cfa040c0150062510c040809b01de0504080c01704e238f2077c031019701ac0d6409b8102005c00a80312886449c03182710fe1020603580310082002419f851900d6010404887311f75005603580310082002404083a10e6243ec2ad809b067e0a545c78085015622fc00a409b808243ec04d8703002a0504807408180d600c40208009011240dc040868505fa26c4181408980d61ae48c14081838a024419f406b80120cca018c009066640745d2859b03d60104004803100d60244043821512961bc2035c031203a01042cd943b174a0204044806b0daa1274034406b99a612fc0354089a03a02045d28031097e01042cd943b1d061b54657806a810300c480e83d90082166ca1d8ba503d6510c00486eb2c7e13a43148089097e41540408151040225a2018d01d174a01042cd943b03d6002407f80310122021c47982152c7e09ac3014031a03a0f64020859b28762e94a21803112160014016883e806312fc0f580090dd658fc314803102e6054470d80898b66192a018c00504760804abb883e80130224065800900621c4c0e140cb819602ac00180311715032e0018089034200c414a8bc31252049c1fe817a801302240048d68811303bc018860d01121cbc080811a811302240948003007e1f9c35c80ef00624a9c3798031000a0c8c40240898bfa183400181290fce165401f82130d7203bc32380090112032c069826f29fa100a094c0ef213205ac004826f299216a435c80310c1a0404094819d069a221c3034101a37e0404032412981de00c461d40ef8c1a03ba08dc0691b4103be0188bc2817b157c33f838e806300c405e80e78c8a035c02440cb84de032c01140d38a960a849cc4031806204cc05e80d302d653242d494390dae03bc032943321320f2c08180e7028e0a74086825703c1040e6e08ebd05063c52073c0d30206245c05e94390dae039c04581c48207034c389943881df03bc069816b028e0a7404a40ef81a605ac00480bd299216a4a1c86d704de191c018813f011a021c32e84f90c1a53f42e940e782d604ac1a6837a81a7034c05e85950006040c7a540e1837204c2069c713017a1b5c01880030fce00fc37981dc817b02f40d680e10b32034c073802d0efa051c048821281cf02f406dc0d70359) (ReplayFast.packedGroup 6 0x12c75082f91182199402780171e163d3c67c8b5918ea10d49ec404f812205ec0cb404b806e02f404e849d0e2603440669271066a012c062812b01560fcc2868511075603e4a0987eb10de105436480bb0cca026c08390f68097031401b812b017a027424e871301a202ac28683ab0a22013c0388433012e04fc0a080870c8e033493883350096197407c886f0d92199405c88be81f300dc05e809d0a220eac7db40cd806e02f404e851107561f2a062c09d017a05e42f98037017a0274095851108e6004c03880ab018a187432585bf015e1a948fd885d066a4274329850d086600dc29380c30afa02ec06c8607031a06aa062c037017a027424e871301a214441d587cb2539027601b80bd0756027406887131781027602b916710161ccc35e4013806e02f41d58071012e006c004800301a2050404880f90a22004c04e816b0bce083205ec071015600dc04b801b000e03140048003051201cc0a080cd061a02f40c784bd0a223f943b3815d0d9638642c240cd819a11446e140c5a44a005c04b80c502822c62062c017040201c401b80c5023612f428884db1632036406f81050b0a2304128411b96320e940df4105820a161436588c1266e180a082c511097a1a2466a957b117d02ae01b802f020a02aa08bc00b061d041608280d1022e063c08d916300ad046e01b870d0939045e01b801b000e00bc1754105806e1c24359912b023502ae0a1801b000e0bac16d815f05e1025e055809701a202ec01b900f0e76015a07cc00300e602f402b80cd0bf219bc00081f91b9502ae00280ab01ef024401540bd800e0c3492e892481570014039814901e602ac038801b006e403c00380bd124a0bec2288e78817b001c05e8c41251502f6175843f0619025e93780368037006c05e80f7012e037c07c803703a6194c46381110336052c042802a81ef00dc00d81d301ed03e604b803703a6041406c8148817b006c07c80bd00d6034207cc03703a6403c02b40bd803600dc0e980bd022253d205ec01b006e074c12b85f3066a216400d803703a602f407bc111029102f600d86c5006e074c80780370036074c09d817d012e0a3c14880df01b2182c05e802303da571c08c40bd810a07140934097806e074c00480d100e2403c04b85f30b8e015a04bc0f7001203440018001034217e449283ef038219bc19a8359065d01c6005803680bf0d345d4401b806e017c00d91291d4205bc0b880370016144425e800f00e2161408b871d0d8215f425b84b902fe49e405780651f1a024a038c4db0b36027414a81ad00db09ac640401b8d12199401b800b001e420c039807d0006006a02fc057006e002c007805f00e2025c068874900d9025e28a8a2f032a02f41ce85cf03b101b63628071006e0d341328a59010601b41ce407180ae01c404b82650105025e01b87130e920342038c057006e1c4c068805f0016003c3a48b1304ca01d436089452962071434584d30125017e01b800b001e00bc293805f0e26000c0ce834d04ca012c2368d870106212c036814718e60eac032405f80be000c04b820b012a01c43058469010501c601b800b001e017c05e8003012e082c03781c5012a01b40fa864f008e0aac14f8070812f00dc005800f00be02f4001809701f240dc03681f481f3154c2ab8186817b145403580bd145e4a8a04bc0370016003c02f8211190209ac041903703ea01b428a806b017a4a8a036c0370016003c00380970b92006e03a8016801f006c0078c810c8d017e2df8057006e002c003805f0d46025c01b86a301a219bc0bd81c51e91017e2df803700160f0c02b866502ca4bfa02ec4e1258d00de02f805d03ba00ac036805f00ba077424b8821213a00dc07c81651c2606940ba817681f3017c01b805680db017c24b8823223a2084004800301a201cc61f8037030601b2033c6b9026e099446d944e80bf03e4091806700be0db40888b1b144a3c8470482271e9604bc763804902720994782412f84020924001406780be0db4088806718ae0562091c06700be0db40348e83229a056207cc01701f20476034825a81f3001c02f836d00ce04440e2837d1bf60564b6a863505c63d1c21c8f40814716545a9406780be06f41b6405f8362077402f801d1cb1017e00380a300e6497416e81b103ba063c02f80671c261d9c286850f0612034407181d680cf06c40ee825b000e396402f82c10f4e1e1c00b816102c6067c0fb82011c7d017e0d881dd1cb2001c051807324ba0b740c78e7900ce04bc09a805f0366369c3bc803b1f3e42740918517034a054c0c992b0814706c40ee8d451cb21d1400180070362077400280a301c6143418440a3831e00149e5814a80cf001c07c80a304b2019a07cc1b103ba34d4402803b04b6005c0c78007080a0474171845901f24c940bd8ddd1bca17a430882c305ba379c3d381930aea40541c18de0823b08541fc811d0245048629781f08217002c02c40fb88c60152075c0471189034e0fe8155271d03060488004815704540a440458b0a037c022408f852a108c0b54061829e01840324045800a02440458584803b00ac06080eb003a4fa460181910156011415280d300060c64048808f0241034e1839548808b00749f48c03018200ac1318091011e03ea00ec0eb018200ac022801d1b42000c04888b11cf204bc6ef401d82f6))) (q (q (ReplayFast.packedGroup 6 0x5ac04784730b0a054c01c94b102d200540c5864f002e02440a68c81201e00641678181006d00e600080a70136018400b82a70002029c14d80a5043e08740288001009a05ac0f680390152036405680cf0a4e144442540cfa94a098a01cc05103da0b8401182d7007102ce2c2817a814f011c020816b053a03ba04dc001014a005c10f809b04ca01440f682e1011e0ad405384d1190204f4194849305aa034c0cc409b800200a2040c091013501860308017069a087c0288001014a07b41708b130002198432c80cf03320bf412282431e263d7c6ba8f5d1d763d6c1e88c8e80c3018410f801680c30cd40f68051000202941708017043a0994194857d05ae03ac0b540518b2659ba026c295074a05aa01bccaf097500a6132816a802700040d64011835a0a5402382668003004c0088037005225c400c80f1009a00040408791001603440cc8671190202fc7aa8249145900a60088037039200040a680f10a72166c02680510a4e004c0408791045a07ac2488c35081a55e4975925b0052064c017817b00c203840118a6509f202cc302402980161612008c01301021a3c009808101a2066418988468003004c01b81c90f2203c42cd804d00520a441458141027a038c2c2817b044e0004008823d1ada3bd47848e6d1bf500e632e84168053004c18980290026020406881990ce200dc3c8859b009a0144293822d03d63d24206902325d6002c2c2809100c203bc07a85aa8053004c040803701e21e4406881990ce2089c0f985bf04823d346b6869f10ba1ed4859810b1e12139c7148ed91e8236ec20580290072190c7a3410b8332057417240f18b3601340288fbd046d00de01b80f1002602043c8859b02b2044c8118117135a042a08bc2270261044e113813101a2211c0cc410b83ba399a01bc59b00260c7c7a0859b00260c7c01b859b00260c7c3c8823f049a089c02680910b0a038c202861101fe192c0008ed91e1205b41528dfa81e3004c2cd80f1063e3d2a078c01b01e2038c180800481e3004c3c8801b009a166c2c2809102f61944148822e81db03bc0f180e281ab253405e4081805a020203ec2e701da08ea012d68501a1004e07d8ba50b3601342c282010026005c06a80690a2208ec11b80bf01e201f46b680251db608c478640bf8e1a00bc0838021017e115417841078156115406240f19ea605a463d40d58402004c0e48104810f077412d40138b36013407d8ba5010216140858201002e096c10081530226077408c8511234e045c00983350402005c0a98265010e58fc33280d500e23fe404e40d58d423fdc06a8864810f005c0f5815d020e021c10c8bfb0309021e0f582b30c8618c43158819010e03c208cc2ef2475045e1328ba92e3a48ea089c1d3069a0d04088834502fe097a085c2010389041608e8016820323248cc40fb81f6080400b800b023903ee10080e3009a2fc4061402580c6024a003c007004903e6003857881d3001c1b540e5800e0d92066c0070db1031e003831a818b001c17f40bd800e0b1a05cc00715d102ae00382c4813b001c13a4097800e2bb2038c00701d101461d584bd036900b60168051012e173c038409780a206e4016855f0aa621a407f4051805a45ec0dc8051015e025a028c00901c6002c0288056812f18c4325402d8016146c0dc8009003e00b40e8919900ba482c080856b0bea09541cc859b0b1a03740b981130c96574c03dc20f00a200f6a528e78805b06e400f802d007a073c48f83fb00f6092c02681ac807b06e401e864b0c5606e401e800901c6002c00f807b0012099404e81c6807b0024072802d0372007c2c58629218e190c04b83cf00f606d40fd803c812f06e4004826d2d21014622c80fa805b002c0dc8009003e00b40bd8097079e01ec4ef807105160144071402d8372007c325862b00f600240168265022500b6004802d01c606e4005828b013b40140348e670652242c1568262805b06e40d68071005a03bc048890b107d025e28d81b9249a064c69840718372073c3c881ac80af01a473c4051800e0ddc0bb80690ce900de0348e66803701a47414013869e2ea2003c057000e004c01b852f003619f4341825d0026007c01b870900a226fc0f0401b8036015e06880372bd2004c0cc8121006d001e02b8013006e14bc003825d0d7e04a419581a880af004c4ea803680971454389839c80371a8c01b40138026006c0a6804b00ae117c73c4057809600dc009801b029a00bc1d580c7000e39e402b8455031e0baa02bc037201e14fc02b85151fb60342025c0130036053401b80070096076c186818f006e076c017810b201e39e499285e91249012e009801b006e001c005804b0fea0c32025c037000e00bc08b40138026001c038804b006e025c00d830d017a027428883ab1ff21404197404b806e02f404e849d0e1a012c08c8511075602ac87b810702ba006c1b3818f0026131419a826501fa059a055c09d017a00dc009849d0e1a012c08c804f02f21994340927901720bbc0558645015e0b84361826d243a00f2055c119006e0eac32588ff028e02aa05cc09d0d02199405e803700261274386804b0232013c0bc83ab014a0b840a380af015701940399082809f14441d58ea105f21a0434480a505c2051c05781ae809700dc04e811f006e02f404e812b0a22004c1d580ab0a42) (ReplayFast.packedGroup 6 0x7473c401f822253fa00ac00b0156005405e84ff003a21dc411911d031201cc00f81150295007e00a80bd003a007a00ac00b002a02ec055801d24de00bc80780d1018a169c074869b034e0eac27185450e1a027409590bd0a0e01c42fc8b12802b002c055801d0052066400a926f005e403c002814901a203142d3868f00e603cc21f8091006500560058029033202ac00e8005002a03540684015801601ac0658015269209241384029803a00940148201002e007412d401f803e39e2012c00b0012072c6d081d51805008e28c8030803f002c011401d803e007400180250a5e00d458c813d01be036402081dc806b00d4068802508e2208c3f4801f003a000c280852f02b2099404180170d4a16fc2e481e903ea193c0009279012a0aa407e40358016007c00e8025001201ac0e3808911b60004b60801710ee208c3f486a50b7e17240fa4025806a00940e98305007a00e425e8511066e3edc3e64039806a0094182803f03a600f40dd80d10a4a02e40058039065d00feaf48024807b002c0dd80d1005e0dbc1cb83670a421c3424e8a7b007353e4086402583ba067408481bd012e009401ac03503a602f201ac071017a57a404e812b0376034485e933f03460332013c39b0b4d008e05584530189007e0138199003e00740018265005a008c0ee81bb01a200d401c849d04425aa401e838500dd00f625e8511003e000475086cb194255e4b52810e8073002c06887a9016a14142d340358332182c14a8599040a00ce13888468047017c5898661004500b631a81250d2e5a22013c63b0c62157c00e80030032008c0ee81bb03ba066497a80d11d4202d42d3833924d9008e088805f069a2ce200ec13f02820074011802700d600b40e280350066191432081590a7609940b582b3296200fc2f08c65048d00ce7ab8dbf00663d4201ac00b00020064a21816b053e079a019cdff01423c4407c803308123d64a2c863f198635cc79c82b2805b002c0358141014605ac2f381c30b22164c57b805b00d63a8406880e90cde027c0ff80b8804f008c0a08027038a4cc2013c1410185008e0488141027e008c01381ad02d619040248264804f002c0a0813f0122008c315808b049a092411f802d01fe19042ca85850386009c6ff8edf24d63d62016c00b039a075499882648047002c0e68023049a08fc32581d50565008e00581ad02d6179c13281c30baa0144011401d827e050431a834f0c760ad415b85e104ca17440318cc3044a01440118090801b002c004872f21320754058400b8016007401686110ca200340ac8635005a17ac00ec01d001600d40348e58803b002c01a8069003900b6005800d006a01a47418159005a190c298402d801a03440058035007a529412d801702f6118c0724013a94a0392006c00b001206e400980dd005a2e8c00680350072192cae9862b0c622324080862903ca17d4041807b02e500e600481b9002600b45d1851b0072002c0dc80350132011c2e78104808f06e4006802d02021edc314403981f6080414586c7084e17d402e8edd066100de04381dd0182005a01ac00b006e011c0018039006a077401583b10121011e01b811100120d3494c94ff09724b940ac8301009101061a6819d1f8a20da01bc611006d00e601c861101ce00e601b80390082000c0a081908083035c01b403981b600de0718013802610aa013cbbb1e55008e84c8103079650ca00cc0010032009c0118041014e1d5a011c0270032089c0008023038a08e2011c019004e00dc01c82070446089c0118c6502b5008e01380510032089c01b855f000200e402385b9044616ec2b184bb00a605ac026802301260362029c00104d201360a88157025a1dc2023c00108f211cc134804c8073089c0008038806f009c00c8227000200dc01cc1c50fe100de02880270c960064113864f0c2201ac81b858502a600e401b85270a56056201cc4b51982019201bc0270c96184401b8051206e16140a98001014a07b41708477003212ec0c58260806f014481b858502a6000405281ed05c211dc00c8227096612e4b7840278032089c0288001014a00e401b9443206e11cc023805303da0b84030806d0966009a036c473044e081c7f540618cbe195c0e2834680a7000411540478072014401b8585015d00de0008037003218440d6811d01c500e600c8001008e010405381ad0c8a08a201bc00b006e00640288001007202bc32283810b0900e6a218b9a806f006411380012da608d200cc01914de018400c8001002e00dc0368039011e038c15081e2807300dc03680470002025402880b2806f14b40288001014a010404084730072510c00a80370b0a191c0b5805302a6062c119864f04d620ec05b82cf0a220c8201cc473008214b40288001014a023c10b8c0704d6231c2f5824f007216b49b282e11076195c32f8346810301042968051000202940269449206e07bc325834b083e1064190406d800206b4036816a80c30064000801700c2020404782a101d902060008061012a014404d82a1010203ba04dc09500a205ac040c047016501b614782a101dd01860288001008201840b582a100da1614040814d100901b600080610c2206b2030c001006e09940474039890e12243664037808201442c28f9f012201b4159401980a2000405281ed00c2029c04d829b009a)) (q (ReplayFast.packedGroup 5 0xc004807f0e2603440078f950b4d0006004800300ae012c0688005013a031c006800f0b4e1274000804f0332332c19a82208003002c001801900021904008400f8012001482d809c801b002c108800c8013003c06881cd0016004c12d8017002a00140dd80970012000c0e38203190201dc0de82cd2b320db2009c1bb000606f4a52400f8026003c00b801b0006005c15f800b00063c8405f8f168037096c03480028027002c00a800304220af46db8f21019200841b4400f8016000c007826500360a543058075000a004c1b3814d0289004e3628015000a000c0ff80430025006e0058003001e0014102820100ea0664338801b0a160dcc03c83668037002cb42832e802b002c0018005002a218c8758f9d08e221dc7d0832f124a034427d86fb001201ac0e381df011200c419a80672b55005600d86a1002a26f40f5866500060af415f8017040208140cc86710cee034403a80310a324e3453d4015801619940018005065e11847ce88210f8242cc00a801d057e005c10081990ce219dc0688023017100760058005065e000c2308f9d10421f0485980150cca14bc00e8335026e0994068815922a219bc788819900fa02e200ec00b000600141ae87c92b0e43ac7ce832e8037000c2978005038e056400d40158006002474c80d0800b002c001800f269e1c3400294a5005a002c1088024800b18d40ce84c706a64d3c386832c8007007400a800300e6007c002870d0e0e034409980e4800b00747414003803a0014001817b0055000e0018005003a07d4000825b1cb2351473d8e3f20fa2f22002c003003a00a412d8017000a00d40008033012900d6014801d1ced001600e8e770016163400280df0b0900ce00e803b0556052a014c01d1cf200741e68d44802b002c00a8029006603cc01a809706d200e41b6833b006e0e5408a80548077002c0288044806f007401b808d000a000c06f4037801600540148035012e00e41b6833b006603cc0438037036e005c7cf8b050f0205ec44181f50dea187400c4039822200ca01ac033002a0074937830501a2051408883668067002c014801d00660cbc04b926f005e403c0a480d105e202e405d869b006900ce00e94ff00520054182836d002a00740a58073043500a6005801d00520cbc01c8059007600cc1b7825b002e00f422b84c8806700ec019403d803a02440a5403b8222002c014801510a20dba01cc115001600a41a88015003a05240a5803b00e6096c00b808500720a5c1b74039991a066a014c01d0052052c12d8e79002e11740484029822a007c01483972a560bc200fc01d003d00d607b814a80670074a7f402988a6) (ReplayFast.packedGroup 1 0x1001600240018007005e041a000c00b000a002404e80ab0006015c017812b018a0fcc00083a9001a10f430e8019001e1274013400f8032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43901 : (runProg 6 (evenMask 217) (s43901,get4 s43901 0) p43901).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6541 := (m.poolC false [27, 33] [40] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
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
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h27 h30 h60 h64 h76 h78 h87 h88 h91 h93 h94 h104 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u60 (R u27 (R u12 Z1423 12) 27) 60)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u60 (R u43 (R u12 Z2252 12) 43) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have good : Claims4 f s43901 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z920,(R Z4763 u78 78),Z920,Z920⟩,⟨(R u109 Z1931 109),Z5637,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2764 120),(R (R Z7138 u30 30) u94 94),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u12 Z161 12),Z3885,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1105,(R Z5072 u78 78),Z1105,Z1105⟩,⟨(R Z2177 u44 44),Z6036,(R Z2177 u44 44),(R Z2177 u44 44)⟩,⟨Z2982,(R (R (R Z7368 u16 16) u30 30) u94 94),Z2982,Z2982⟩⟩,⟨⟨(R Z324 u23 23),Z4196,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R Z1358 u94 94),Z5207,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2332 45),(R Z6552 u28 28),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3261,(R (R Z7602 u30 30) u94 94),Z3261,Z3261⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4467,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1742,Z5385,Z1742,Z1742⟩,⟨(R u49 Z2529 49),(R (R (R Z6855 u30 30) u64 64) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3467,(R (R (R Z7793 u30 30) u64 64) u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z972,Z4794,Z972,Z972⟩,⟨Z1987,Z5766,Z1987,Z1987⟩,⟨Z2804,(R (R Z7218 u30 30) u94 94),Z2804,Z2804⟩⟩,⟨⟨(R u1 Z195 1),Z4011,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1188 87),(R Z5096 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2227 107),(R (R Z6245 u16 16) u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R u60 (R (R (R Z3075 u28 28) u44 44) u59 59) 60) u64 64),Z7406,(R (R u60 (R (R (R Z3075 u28 28) u44 44) u59 59) 60) u64 64),(R (R u60 (R (R (R Z3075 u28 28) u44 44) u59 59) 60) u64 64)⟩⟩,⟨⟨Z348,Z4256,Z348,Z348⟩,⟨(R u93 Z1506 93),Z5246,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z6599 u30 30) u64 64) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3319,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4572,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1780,Z5441,Z1780,Z1780⟩,⟨(R u49 Z2578 49),(R Z6919 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3810,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1019,Z4836,Z1019,Z1019⟩,⟨Z2020,Z5806,Z2020,Z2020⟩,⟨(R u120 Z2868 120),(R Z7300 u16 16),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z256,(R Z4124 u78 78),Z256,Z256⟩,⟨(R Z1222 u23 23),(R Z5152 u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u107 Z2273 107),Z6296,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7456 u30 30) u94 94),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z390,Z4331,Z390,Z390⟩,⟨(R u93 (R u87 Z1600 87) 93),Z5293,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨Z2484,(R Z6764 u16 16),Z2484,Z2484⟩,⟨Z3373,(R (R (R (R Z7735 u28 28) u30 30) u94 94) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z756,Z4632,Z756,Z756⟩,⟨Z1838,Z5486,Z1838,Z1838⟩,⟨(R u60 Z2636 60),(R (R Z7002 u30 30) u94 94),(R u60 Z2636 60),(R u60 Z2636 60)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1067 u29 29),Z4889,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2064,Z5852,Z2064,Z2064⟩,⟨(R u113 Z2937 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z286,(R Z4158 u78 78),Z286,Z286⟩,⟨Z1317,(R Z5176 u78 78),Z1317,Z1317⟩,⟨(R u109 Z2315 109),(R (R Z6453 u28 28) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3201,(R (R Z7532 u30 30) u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u12 Z470 12),Z4435,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1657,Z5326,Z1657,Z1657⟩,⟨(R u113 Z2513 113),(R Z6805 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3433,(R (R Z7774 u30 30) u94 94),Z3433,Z3433⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4692,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1879,Z5615,Z1879,Z1879⟩,⟨(R u113 Z2708 113),(R Z7061 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z924,Z4771,Z924,Z924⟩,⟨Z1956,Z5645,Z1956,Z1956⟩,⟨(R u120 Z2772 120),(R (R (R Z7144 u30 30) u64 64) u94 94),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z177,Z3970,Z177,Z177⟩,⟨Z1114,(R Z5079 u78 78),Z1114,Z1114⟩,⟨Z2196,Z6076,Z2196,Z2196⟩,⟨Z2992,(R Z7381 u16 16),Z2992,Z2992⟩⟩,⟨⟨Z330,Z4220,Z330,Z330⟩,⟨(R (R (R u27 (R Z1384 u11 11) 27) u28 28) u59 59),Z5214,(R (R (R u27 (R Z1384 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1384 u11 11) 27) u28 28) u59 59)⟩,⟨(R u45 Z2336 45),(R (R Z6574 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3293,(R (R (R (R Z7643 u28 28) u30 30) u88 88) u94 94),Z3293,Z3293⟩⟩,⟨⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),Z4556,(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44)⟩,⟨Z1756,Z5392,Z1756,Z1756⟩,⟨(R u113 Z2549 113),(R (R Z6873 u64 64) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3495,(R (R Z7807 u64 64) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z990,Z4803,Z990,Z990⟩,⟨(R Z1991 u104 104),Z5772,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u120 Z2816 120),(R (R (R Z7248 u28 28) u30 30) u94 94),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u65 Z225 65),Z4020,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1192 87),(R Z5117 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2232 107),(R (R Z6255 u16 16) u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3108 45),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z357,Z4288,Z357,Z357⟩,⟨(R (R u93 Z1513 93) u94 94),Z5271,(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6715 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3324,(R (R (R Z7677 u64 64) u88 88) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4584,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u43 Z1789 43),Z5466,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2591 49),(R (R Z6926 u16 16) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1029,Z4861,Z1029,Z1029⟩,⟨(R Z2044 u104 104),Z5817,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z7306 u16 16) u64 64),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z263,(R Z4130 u78 78),Z263,Z263⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z5158 u78 78),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u45 Z2300 45),(R (R Z6316 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3179 u64 64),(R Z7467 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4340,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u87 Z1607 87),Z5302,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2491 49),(R Z6774 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3382,(R (R (R Z7739 u28 28) u30 30) u94 94),Z3382,Z3382⟩⟩,⟨⟨Z773,Z4647,Z773,Z773⟩,⟨Z1847,Z5493,Z1847,Z1847⟩,⟨(R u60 Z2648 60),(R (R Z7006 u30 30) u94 94),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1072 87),Z4897,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z2075 u56 56),Z5868,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u60 Z2949 60),(R (R Z7354 u16 16) u28 28),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4165 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1336,(R Z5182 u78 78),Z1336,Z1336⟩,⟨(R u109 Z2320 109),(R (R (R Z6458 u30 30) u88 88) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3208 u94 94),(R (R Z7536 u30 30) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u12 Z475 12),Z4445,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R (R Z1672 u88 88) u94 94),Z5350,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u113 Z2517 113),(R Z6824 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3439,(R (R Z7778 u30 30) u94 94),Z3439,Z3439⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4708,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1886 u104 104),Z5619,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u113 Z2718 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z931,Z4782,Z931,Z931⟩,⟨Z1965,Z5754,Z1965,Z1965⟩,⟨(R u120 Z2776 120),(R (R Z7178 u16 16) u28 28),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z186,Z3983,Z186,Z186⟩,⟨Z1140,(R Z5083 u78 78),Z1140,Z1140⟩,⟨Z2201,(R Z6130 u28 28),Z2201,Z2201⟩,⟨(R Z2996 u124 124),(R (R Z7386 u16 16) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u87 Z334 87),Z4232,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1461 u91 91) u124 124),Z5220,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 Z2356 109),(R (R Z6582 u30 30) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3300,(R (R (R Z7651 u28 28) u64 64) u88 88),Z3300,Z3300⟩⟩,⟨⟨(R u45 Z625 45),Z4564,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1771,Z5407,Z1771,Z1771⟩,⟨(R u113 Z2553 113),(R Z6891 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3501,(R (R Z7822 u64 64) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3771,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z996,Z4808,Z996,Z996⟩,⟨(R Z1995 u104 104),Z5778,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u120 (R u87 Z2820 87) 120),(R (R Z7263 u30 30) u94 94),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4032,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5121 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u107 Z2236 107),(R Z6266 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u45 Z3119 45),(R (R (R Z7444 u28 28) u30 30) u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z365,Z4294,Z365,Z365⟩,⟨(R (R u93 Z1517 93) u94 94),Z5279,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6725 u104 104),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3328,(R (R (R Z7688 u28 28) u30 30) u94 94),Z3328,Z3328⟩⟩,⟨⟨Z724,Z4596,Z724,Z724⟩,⟨(R u107 Z1815 107),Z5472,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2605 113),(R (R Z6950 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3557⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨(R Z1036 u88 88),Z4867,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2050,Z5827,Z2050,Z2050⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R (R Z7319 u16 16) u64 64),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨Z269,(R Z4138 u78 78),Z269,Z269⟩,⟨(R u93 Z1286 93),(R Z5164 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2307 45),(R Z6348 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3183 u30 30),(R (R Z7502 u28 28) u88 88),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u65 Z434 65),Z4350,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1614 93),Z5314,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2505 49),(R Z6783 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3390,(R (R Z7753 u28 28) u64 64),Z3390,Z3390⟩⟩,⟨⟨Z811,Z4668,Z811,Z811⟩,⟨Z1856,Z5501,Z1856,Z1856⟩,⟨Z2664,(R Z7021 u64 64),Z2664,Z2664⟩,Z3633⟩⟩,⟨⟨⟨Z139,Z3877,Z139,Z139⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z5060 u78 78),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5972,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u60 Z2959 60),(R (R Z7360 u16 16) u28 28),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4170 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1343,Z5193,Z1343,Z1343⟩,⟨(R u109 Z2324 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3232 u59 59) u64 64),(R Z7565 u64 64),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨Z505,Z4449,Z505,Z505⟩,⟨(R (R Z1677 u88 88) u94 94),Z5375,(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u113 Z2521 113),(R Z6846 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3455,(R (R (R Z7783 u30 30) u94 94) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4752 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1890,Z5625,Z1890,Z1890⟩,⟨Z2731,(R (R Z7108 u28 28) u88 88),Z2731,Z2731⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z936,Z4790,Z936,Z936⟩,⟨Z1975,Z5760,Z1975,Z1975⟩,⟨Z2780,(R Z7186 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R Z191 u76 76),Z3997,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5092 u78 78),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2205,Z6174,Z2205,Z2205⟩,⟨(R u107 Z3042 107),(R (R Z7397 u16 16) u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u87 Z342 87),Z4248,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5239,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2361 109),(R (R Z6590 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u120 Z3310 120),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u109 Z657 109),Z4568,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1776,Z5433,Z1776,Z1776⟩,⟨(R u113 Z2557 113),(R (R Z6908 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1005,Z4829,Z1005,Z1005⟩,⟨Z2006,Z5790,Z2006,Z2006⟩,⟨(R u87 Z2828 87),(R Z7294 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z244,Z4044,Z244,Z244⟩,⟨Z1212,(R Z5148 u78 78),Z1212,Z1212⟩,⟨(R u107 Z2240 107),(R Z6278 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7452 u28 28) u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z375 u16 16),Z4318,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u27 Z1579 27),Z5286,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨Z2477,Z6749,Z2477,Z2477⟩,⟨Z3353,(R (R Z7703 u30 30) u94 94),Z3353,Z3353⟩⟩,⟨⟨Z751,Z4620,Z751,Z751⟩,⟨(R u107 Z1828 107),Z5479,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2616 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3854,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1041 u88 88),Z4874,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2056,Z5838,Z2056,Z2056⟩,⟨(R u113 Z2924 113),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z276,(R Z4150 u78 78),Z276,Z276⟩,⟨(R Z1304 u91 91),(R Z5170 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 Z2311 45),(R (R Z6366 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3189,(R (R (R Z7522 u28 28) u30 30) u94 94),Z3189,Z3189⟩⟩,⟨⟨(R u65 Z449 65),Z4368,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5320,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2509 113),(R Z6794 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3415,(R (R Z7762 u28 28) u64 64),Z3415,Z3415⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4688,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1867,Z5609,Z1867,Z1867⟩,⟨(R Z2678 u124 124),(R Z7036 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3641⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3881,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1098,(R Z5066 u78 78),Z1098,Z1098⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5994 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2965,(R (R (R (R Z7364 u16 16) u30 30) u94 94) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z309,(R Z4186 u78 78),Z309,Z309⟩,⟨Z1353,Z5200,Z1353,Z1353⟩,⟨(R u109 Z2328 109),(R Z6541 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3252,(R (R Z7598 u30 30) u94 94),Z3252,Z3252⟩⟩,⟨⟨(R Z510 u78 78),Z4462,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5381,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2525 49),(R (R (R Z6850 u30 30) u94 94) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3462,(R (R Z7787 u30 30) u94 94),Z3462,Z3462⟩⟩,⟨⟨Z905,(R Z4759 u78 78),Z905,Z905⟩,⟨(R u109 Z1918 109),Z5631,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2754,(R (R Z7119 u30 30) u94 94),Z2754,Z2754⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z921,(R Z4766 u78 78),Z921,Z921⟩,⟨Z1939,Z5638,Z1939,Z1939⟩,⟨Z2768,(R (R (R Z7139 u30 30) u94 94) u104 104),Z2768,Z2768⟩⟩,⟨⟨Z164,Z3886,Z164,Z164⟩,⟨Z1107,(R Z5073 u78 78),Z1107,Z1107⟩,⟨(R Z2178 u44 44),(R (R Z6066 u30 30) u94 94),(R Z2178 u44 44),(R Z2178 u44 44)⟩,⟨Z2989,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),Z2989,Z2989⟩⟩,⟨⟨(R Z325 u23 23),Z4204,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R Z1359 u94 94),Z5209,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u45 Z2333 45),(R Z6558 u28 28),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3262,(R (R Z7603 u30 30) u94 94),Z3262,Z3262⟩⟩,⟨⟨(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),Z4468,(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44)⟩,⟨Z1752,Z5388,Z1752,Z1752⟩,⟨(R u49 Z2530 49),(R Z6862 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3488,(R (R (R Z7795 u30 30) u64 64) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z981 87),Z4797,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1988,Z5767,Z1988,Z1988⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R (R Z7229 u30 30) u88 88) u94 94),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u1 Z200 1),Z4012,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1189 87),(R Z5097 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2228 107),(R (R Z6248 u16 16) u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u60 (R (R (R Z3076 u28 28) u44 44) u59 59) 60),(R Z7410 u64 64),(R u60 (R (R (R Z3076 u28 28) u44 44) u59 59) 60),(R u60 (R (R (R Z3076 u28 28) u44 44) u59 59) 60)⟩⟩,⟨⟨Z353,Z4274,Z353,Z353⟩,⟨(R u93 Z1507 93),Z5268,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z6600 u30 30) u64 64) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3321,(R (R Z7667 u88 88) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z676,Z4581,Z676,Z676⟩,⟨Z1781,Z5442,Z1781,Z1781⟩,⟨(R u49 Z2579 49),(R (R Z6920 u16 16) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3811,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,Z4837,Z1023,Z1023⟩,⟨Z2034,Z5809,Z2034,Z2034⟩,⟨(R u120 Z2871 120),(R (R Z7301 u16 16) u104 104),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z258,(R Z4126 u78 78),Z258,Z258⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5155 u78 78),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6304 u88 88),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7457 u30 30) u94 94),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z400 u88 88),Z4332,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u93 Z1601 93),Z5296,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R Z2485 u104 104),(R (R Z6767 u16 16) u88 88),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3375,(R (R (R Z7736 u28 28) u30 30) u94 94),Z3375,Z3375⟩⟩,⟨⟨Z758,Z4644,Z758,Z758⟩,⟨Z1840,Z5487,Z1840,Z1840⟩,⟨(R u60 Z2637 60),(R (R (R Z7003 u30 30) u94 94) u104 104),(R u60 Z2637 60),(R u60 Z2637 60)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3863,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1068 u23 23) u29 29),Z4892,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2067,Z5855,Z2067,Z2067⟩,⟨Z2942,(R (R (R Z7342 u16 16) u64 64) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z289,(R Z4160 u78 78),Z289,Z289⟩,⟨Z1327,(R Z5177 u78 78),Z1327,Z1327⟩,⟨(R u109 Z2316 109),(R (R Z6454 u28 28) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3205,(R (R (R Z7533 u30 30) u94 94) u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u12 Z471 12),Z4438,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1658,Z5342,Z1658,Z1658⟩,⟨(R u113 Z2514 113),(R (R Z6809 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3434,(R (R (R Z7775 u30 30) u64 64) u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4701,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1883,Z5616,Z1883,Z1883⟩,⟨(R u113 Z2712 113),(R (R Z7062 u16 16) u104 104),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,Z4774,Z926,Z926⟩,⟨Z1959,Z5646,Z1959,Z1959⟩,⟨(R u120 Z2773 120),(R Z7151 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z179,(R Z3978 u78 78),Z179,Z179⟩,⟨Z1127,(R Z5080 u78 78),Z1127,Z1127⟩,⟨Z2197,(R Z6077 u104 104),Z2197,Z2197⟩,⟨(R Z2993 u124 124),(R (R Z7382 u16 16) u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z331,Z4224,Z331,Z331⟩,⟨(R (R (R u27 (R Z1385 u11 11) 27) u28 28) u59 59),Z5215,(R (R (R u27 (R Z1385 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1385 u11 11) 27) u28 28) u59 59)⟩,⟨(R u45 Z2337 45),(R (R Z6576 u30 30) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3294,(R (R Z7645 u28 28) u88 88),Z3294,Z3294⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4558,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨Z1768,Z5396,Z1768,Z1768⟩,⟨(R u113 Z2550 113),(R Z6877 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3496,(R Z7811 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z992,Z4804,Z992,Z992⟩,⟨(R Z1992 u104 104),Z5773,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u120 (R u87 Z2817 87) 120),(R Z7255 u28 28),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4025,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1193 87),(R Z5118 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2233 107),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3111 45),(R Z7429 u88 88),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z359,Z4289,Z359,Z359⟩,⟨(R (R u93 Z1514 93) u94 94),Z5272,(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6719 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3325,(R (R Z7681 u64 64) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4586,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u43 Z1792 43),Z5467,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2602 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1030,Z4862,Z1030,Z1030⟩,⟨(R Z2046 u104 104),Z5821,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z265,(R Z4131 u78 78),Z265,Z265⟩,⟨(R Z1227 u56 56),(R Z5159 u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u45 Z2301 45),(R Z6325 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7482 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4344,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1608,Z5305,Z1608,Z1608⟩,⟨(R u49 Z2492 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3384,(R (R (R (R Z7740 u28 28) u30 30) u64 64) u94 94),Z3384,Z3384⟩⟩,⟨⟨Z774,Z4648,Z774,Z774⟩,⟨Z1849,Z5494,Z1849,Z1849⟩,⟨(R Z2651 u56 56),(R (R Z7007 u30 30) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),Z4903,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5956,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u60 Z2950 60),(R (R (R Z7356 u16 16) u28 28) u104 104),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z296,(R Z4166 u78 78),Z296,Z296⟩,⟨Z1337,(R Z5185 u78 78),Z1337,Z1337⟩,⟨(R u109 Z2321 109),(R (R (R Z6460 u30 30) u88 88) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3209 u94 94),(R (R (R Z7538 u30 30) u64 64) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z478,Z4446,Z478,Z478⟩,⟨(R (R Z1673 u88 88) u94 94),Z5351,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u113 Z2518 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3451,(R (R Z7779 u30 30) u94 94),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4729,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1887,Z5620,Z1887,Z1887⟩,⟨(R u113 Z2719 113),(R (R Z7073 u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3721,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z932,Z4783,Z932,Z932⟩,⟨Z1967,Z5755,Z1967,Z1967⟩,⟨Z2777,(R (R (R Z7179 u16 16) u30 30) u94 94),Z2777,Z2777⟩⟩,⟨⟨(R Z188 u76 76),Z3986,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5086 u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2202,(R (R Z6134 u30 30) u94 94),Z2202,Z2202⟩,⟨Z2997,(R (R (R Z7387 u16 16) u64 64) u104 104),Z2997,Z2997⟩⟩,⟨⟨Z335,Z4233,Z335,Z335⟩,⟨(R (R (R Z1462 u76 76) u91 91) u124 124),Z5221,(R (R (R Z1462 u76 76) u91 91) u124 124),(R (R (R Z1462 u76 76) u91 91) u124 124)⟩,⟨(R u109 Z2357 109),(R (R Z6584 u30 30) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u120 Z3304 120),(R (R (R Z7652 u30 30) u88 88) u94 94),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u45 Z627 45),Z4565,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1772,Z5410,Z1772,Z1772⟩,⟨(R u113 Z2554 113),(R (R Z6892 u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3505,(R Z7852 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z999,Z4811,Z999,Z999⟩,⟨Z1996,Z5781,Z1996,Z1996⟩,⟨(R u120 Z2821 120),(R (R (R Z7264 u30 30) u64 64) u94 94),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4041,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5122 u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u107 Z2237 107),(R (R Z6269 u16 16) u104 104),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3134 109),(R Z7446 u28 28),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z366,Z4296,Z366,Z366⟩,⟨(R u93 Z1518 93),Z5280,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6730 u64 64),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3339,(R (R Z7697 u30 30) u94 94),Z3339,Z3339⟩⟩,⟨⟨(R (R Z746 u11 11) u16 16),Z4600,(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨(R u107 Z1818 107),Z5473,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2612 113),(R (R Z6962 u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3842,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1037 u88 88),Z4868,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2051,Z5830,Z2051,Z2051⟩,⟨Z2893,(R (R Z7320 u16 16) u88 88),Z2893,Z2893⟩⟩,⟨⟨Z270,(R Z4139 u78 78),Z270,Z270⟩,⟨(R u93 Z1287 93),(R Z5165 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2308 45),(R Z6356 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R (R Z7503 u30 30) u88 88) u94 94),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z437 65),Z4352,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u87 Z1618 87),Z5317,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2506 113),(R (R Z6784 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3392,(R (R Z7754 u28 28) u104 104),Z3392,Z3392⟩⟩,⟨⟨Z812,Z4672,Z812,Z812⟩,⟨(R Z1859 u44 44),Z5502,(R Z1859 u44 44),(R Z1859 u44 44)⟩,⟨(R u120 Z2666 120),(R Z7025 u104 104),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3635⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,⟨(R u87 Z1084 87),(R Z5063 u78 78),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5976,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u60 Z2960 60),(R (R (R Z7361 u16 16) u28 28) u64 64),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z300,(R Z4172 u78 78),Z300,Z300⟩,⟨Z1347,Z5195,Z1347,Z1347⟩,⟨(R u109 Z2325 109),(R (R Z6498 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3234 u59 59) u64 64),(R (R (R Z7569 u30 30) u88 88) u94 94),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4450,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1678,Z5376,Z1678,Z1678⟩,⟨Z2522,(R (R Z6847 u28 28) u64 64),Z2522,Z2522⟩,⟨Z3456,(R (R (R Z7784 u30 30) u94 94) u104 104),Z3456,Z3456⟩⟩,⟨⟨Z883,(R Z4753 u78 78),Z883,Z883⟩,⟨(R u45 Z1892 45),Z5626,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2734,(R (R (R Z7109 u30 30) u88 88) u94 94),Z2734,Z2734⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3737,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z959 u23 23),Z4791,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1976,Z5761,Z1976,Z1976⟩,⟨Z2785,(R (R Z7187 u16 16) u64 64),Z2785,Z2785⟩⟩,⟨⟨(R Z192 u76 76),Z3999,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u87 Z1185 87),(R Z5093 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2206,(R (R Z6198 u30 30) u94 94),Z2206,Z2206⟩,⟨(R (R Z3047 u91 91) u124 124),(R Z7399 u88 88),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R u87 Z343 87),Z4250,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u93 Z1503 93),Z5241,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2363 109),(R (R Z6594 u30 30) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3313 u124 124),(R (R (R Z7656 u30 30) u88 88) u94 94),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u109 Z659 109),Z4569,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1777,Z5434,Z1777,Z1777⟩,⟨(R u113 Z2558 113),(R Z6911 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3795,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1008,Z4830,Z1008,Z1008⟩,⟨Z2015,Z5795,Z2015,Z2015⟩,⟨(R u87 Z2831 87),(R (R Z7295 u16 16) u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z247,Z4046,Z247,Z247⟩,⟨Z1213,(R Z5149 u78 78),Z1213,Z1213⟩,⟨(R u107 Z2241 107),(R Z6286 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3143 109),(R (R Z7453 u30 30) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z380,Z4320,Z380,Z380⟩,⟨Z1582,Z5287,Z1582,Z1582⟩,⟨Z2480,(R Z6752 u88 88),Z2480,Z2480⟩,⟨Z3357,(R (R (R Z7704 u30 30) u64 64) u94 94),Z3357,Z3357⟩⟩,⟨⟨Z752,Z4624,Z752,Z752⟩,⟨(R u107 Z1830 107),Z5480,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2617 113),(R (R (R Z6992 u28 28) u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3858,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1063 u23 23) u29 29),Z4877,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z2058,Z5841,Z2058,Z2058⟩,⟨(R u113 Z2928 113),(R (R Z7336 u16 16) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z277,(R Z4151 u78 78),Z277,Z277⟩,⟨Z1307,(R Z5171 u78 78),Z1307,Z1307⟩,⟨(R u45 Z2312 45),(R Z6400 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3195,(R (R Z7525 u28 28) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z455,Z4429,Z455,Z455⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5321,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2510 113),(R Z6796 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3417,(R (R (R Z7770 u30 30) u94 94) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4689,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1873,Z5610,Z1873,Z1873⟩,⟨(R u49 Z2682 49),(R (R Z7044 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3882,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1099,(R Z5067 u78 78),Z1099,Z1099⟩,⟨Z2155,Z5997,Z2155,Z2155⟩,⟨Z2971,(R (R (R Z7365 u16 16) u30 30) u94 94),Z2971,Z2971⟩⟩,⟨⟨Z315,(R Z4188 u78 78),Z315,Z315⟩,⟨(R Z1354 u94 94),Z5202,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2329,(R (R Z6545 u28 28) u104 104),Z2329,Z2329⟩,⟨Z3255,(R (R (R Z7599 u30 30) u94 94) u104 104),Z3255,Z3255⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4464,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5382,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z6851 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3463,(R (R (R Z7790 u30 30) u64 64) u94 94),Z3463,Z3463⟩⟩,⟨⟨Z906,(R Z4760 u78 78),Z906,Z906⟩,⟨(R u109 Z1924 109),Z5632,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2757 u56 56),(R (R (R Z7128 u28 28) u30 30) u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3710,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z922,(R Z4767 u78 78),Z922,Z922⟩,⟨Z1943,Z5641,Z1943,Z1943⟩,⟨Z2769,(R (R Z7141 u30 30) u94 94),Z2769,Z2769⟩⟩,⟨⟨Z173,Z3895,Z173,Z173⟩,⟨Z1108,(R Z5075 u78 78),Z1108,Z1108⟩,⟨(R Z2179 u44 44),(R (R Z6068 u30 30) u94 94),(R Z2179 u44 44),(R Z2179 u44 44)⟩,⟨Z2990,(R (R Z7376 u16 16) u64 64),Z2990,Z2990⟩⟩,⟨⟨Z328,Z4214,Z328,Z328⟩,⟨(R u27 Z1371 27),Z5212,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2334 45),(R (R Z6565 u28 28) u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3263,(R (R (R Z7604 u30 30) u64 64) u94 94),Z3263,Z3263⟩⟩,⟨⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),Z4553,(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44)⟩,⟨Z1754,Z5389,Z1754,Z1754⟩,⟨(R u49 Z2531 49),(R Z6868 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3489,(R (R (R Z7796 u30 30) u64 64) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3761,Z35,Z35⟩,⟨(R Z986 u91 91),Z4798,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1989,Z5768,Z1989,Z1989⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z7237 u64 64) u88 88),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u1 Z206 1),Z4016,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1190 87),(R Z5100 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2229 107),(R (R Z6253 u16 16) u28 28),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R u60 (R (R (R Z3077 u28 28) u44 44) u59 59) 60) u64 64),(R (R Z7414 u30 30) u94 94),(R (R u60 (R (R (R Z3077 u28 28) u44 44) u59 59) 60) u64 64),(R (R u60 (R (R (R Z3077 u28 28) u44 44) u59 59) 60) u64 64)⟩⟩,⟨⟨Z354,Z4278,Z354,Z354⟩,⟨(R u93 Z1509 93),Z5269,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6669 u64 64) u104 104),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3322,(R (R Z7672 u64 64) u88 88),Z3322,Z3322⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4582,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1782,Z5464,Z1782,Z1782⟩,⟨(R u49 Z2587 49),(R (R Z6922 u16 16) u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1024,Z4859,Z1024,Z1024⟩,⟨Z2038,Z5810,Z2038,Z2038⟩,⟨(R u120 Z2877 120),(R Z7302 u16 16),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z261,(R Z4128 u78 78),Z261,Z261⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z5156 u78 78),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u45 Z2297 45),(R Z6312 u28 28),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3158,(R (R Z7459 u30 30) u94 94),Z3158,Z3158⟩⟩,⟨⟨(R Z401 u104 104),Z4334,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u93 Z1602 93),Z5298,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R Z2486 u104 104),(R (R (R Z6770 u16 16) u30 30) u94 94),(R Z2486 u104 104),(R Z2486 u104 104)⟩,⟨Z3378,(R (R (R Z7737 u28 28) u30 30) u94 94),Z3378,Z3378⟩⟩,⟨⟨Z762,Z4645,Z762,Z762⟩,⟨Z1841,Z5489,Z1841,Z1841⟩,⟨(R u60 Z2642 60),(R (R Z7004 u30 30) u94 94),(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 (R u87 Z1070 87) 93),Z4893,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨(R Z2072 u56 56),Z5856,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2946,(R (R (R Z7344 u16 16) u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z292,(R Z4161 u78 78),Z292,Z292⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5178 u78 78),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u109 Z2317 109),(R (R Z6456 u28 28) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3206 u94 94),(R (R Z7534 u30 30) u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u12 Z472 12),Z4440,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1661,Z5346,Z1661,Z1661⟩,⟨(R u113 Z2515 113),(R (R Z6819 u28 28) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3436,(R (R (R Z7776 u30 30) u94 94) u104 104),Z3436,Z3436⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4704,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1884 u104 104),Z5617,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u113 Z2713 113),(R Z7063 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,Z4778,Z927,Z927⟩,⟨Z1962,Z5652,Z1962,Z1962⟩,⟨(R u120 Z2774 120),(R (R Z7162 u64 64) u104 104),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z180,(R Z3979 u78 78),Z180,Z180⟩,⟨Z1128,(R Z5081 u78 78),Z1128,Z1128⟩,⟨Z2198,Z6084,Z2198,Z2198⟩,⟨(R Z2994 u124 124),(R (R Z7383 u16 16) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u87 Z332 87),Z4228,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u27 (R Z1386 u11 11) 27) u59 59),Z5216,(R (R u27 (R Z1386 u11 11) 27) u59 59),(R (R u27 (R Z1386 u11 11) 27) u59 59)⟩,⟨(R u45 Z2338 45),(R (R (R Z6578 u30 30) u94 94) u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u120 Z3298 120),(R (R (R Z7646 u28 28) u88 88) u104 104),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z618,Z4560,Z618,Z618⟩,⟨Z1769,Z5403,Z1769,Z1769⟩,⟨(R u113 Z2551 113),(R Z6883 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3498,(R Z7816 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z993,Z4806,Z993,Z993⟩,⟨(R Z1993 u104 104),Z5774,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u120 Z2818 120),(R (R (R Z7259 u30 30) u94 94) u104 104),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4027,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1194 87),(R Z5119 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2234 107),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3113 45),(R (R Z7433 u64 64) u88 88),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z360,Z4291,Z360,Z360⟩,⟨(R (R u93 Z1515 93) u94 94),Z5275,(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6721 u28 28),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3326,(R (R Z7684 u64 64) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R Z696 u30 30),Z4588,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u43 Z1802 43),Z5468,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2603 113),(R (R Z6937 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1031,Z4863,Z1031,Z1031⟩,⟨(R Z2047 u104 104),Z5823,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R (R Z7314 u16 16) u104 104),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨Z267,(R Z4132 u78 78),Z267,Z267⟩,⟨Z1254,(R Z5160 u78 78),Z1254,Z1254⟩,⟨(R u45 Z2305 45),Z6330,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7485 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4346,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u93 (R u87 Z1612 87) 93),Z5306,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u49 Z2495 49),Z6779,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3385,(R (R Z7747 u28 28) u64 64),Z3385,Z3385⟩⟩,⟨⟨Z775,Z4652,Z775,Z775⟩,⟨Z1850,Z5497,Z1850,Z1850⟩,⟨(R u120 Z2660 120),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),(R Z5057 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5957,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u60 Z2957 60),(R (R Z7357 u16 16) u28 28),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4167 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1341,(R Z5186 u78 78),Z1341,Z1341⟩,⟨(R u109 Z2322 109),(R (R Z6469 u88 88) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3210 u94 94),(R Z7560 u64 64),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z484,Z4447,Z484,Z484⟩,⟨(R (R Z1675 u88 88) u94 94),Z5373,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u113 Z2519 113),(R (R (R Z6839 u28 28) u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3452,(R (R (R Z7781 u30 30) u64 64) u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4732,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1888 u104 104),Z5623,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u113 Z2720 113),(R (R Z7086 u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z933,Z4784,Z933,Z933⟩,⟨Z1968,Z5756,Z1968,Z1968⟩,⟨Z2778,(R Z7181 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R Z189 u76 76),Z3988,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5087 u78 78),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2203,(R (R Z6136 u30 30) u94 94),Z2203,Z2203⟩,⟨(R Z2998 u124 124),(R (R Z7391 u16 16) u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u87 Z336 87),Z4235,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R (R Z1463 u76 76) u91 91) u124 124),Z5237,(R (R (R Z1463 u76 76) u91 91) u124 124),(R (R (R Z1463 u76 76) u91 91) u124 124)⟩,⟨(R u109 Z2358 109),(R (R Z6586 u30 30) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u120 Z3305 120),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u45 Z631 45),Z4566,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1774,Z5411,Z1774,Z1774⟩,⟨(R u113 Z2555 113),(R Z6895 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1001,Z4812,Z1001,Z1001⟩,⟨Z2002,Z5782,Z2002,Z2002⟩,⟨(R u120 (R u87 Z2822 87) 120),Z7276,(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R u65 Z237 65),Z4042,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5125 u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u107 Z2238 107),(R (R Z6270 u16 16) u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3137 109),(R (R Z7447 u28 28) u104 104),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z369,Z4306,Z369,Z369⟩,⟨Z1572,Z5283,Z1572,Z1572⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6732 u16 16),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3351,(R (R (R Z7699 u30 30) u94 94) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R (R Z747 u11 11) u16 16),Z4604,(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨(R u107 Z1819 107),Z5475,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2613 113),(R (R Z6972 u28 28) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3847,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1038 u88 88),Z4870,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2053,Z5831,Z2053,Z2053⟩,⟨(R u49 Z2902 49),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z271,(R Z4140 u78 78),Z271,Z271⟩,⟨Z1290,(R Z5166 u78 78),Z1290,Z1290⟩,⟨(R u45 Z2309 45),(R Z6362 u28 28),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3185,(R Z7507 u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u65 Z440 65),Z4361,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1625,Z5318,Z1625,Z1625⟩,⟨(R u113 Z2507 113),Z6788,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3395,(R (R Z7757 u28 28) u104 104),Z3395,Z3395⟩⟩,⟨⟨Z813,Z4674,Z813,Z813⟩,⟨(R Z1862 u44 44),Z5508,(R Z1862 u44 44),(R Z1862 u44 44)⟩,⟨(R u120 Z2667 120),(R (R Z7026 u64 64) u104 104),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3637⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3879,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1095,(R Z5064 u78 78),Z1095,Z1095⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5984 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u60 Z2961 60),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z302,(R Z4182 u78 78),Z302,Z302⟩,⟨Z1348,Z5198,Z1348,Z1348⟩,⟨(R u109 Z2326 109),(R (R (R Z6533 u28 28) u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3236 u59 59) u64 64),(R (R (R Z7588 u28 28) u30 30) u94 94),(R (R Z3236 u59 59) u64 64),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4451,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5377,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z6848 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3458,(R (R (R Z7785 u30 30) u94 94) u104 104),Z3458,Z3458⟩⟩,⟨⟨Z894,(R Z4755 u78 78),Z894,Z894⟩,⟨(R u45 Z1898 45),Z5627,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2742,(R (R Z7112 u88 88) u104 104),Z2742,Z2742⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z968 87),Z4792,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1979,Z5762,Z1979,Z1979⟩,⟨Z2787,(R (R Z7193 u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R Z193 u76 76),Z4009,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u87 Z1186 87),(R Z5094 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R (R (R u43 (R Z2225 u11 11) 43) u44 44) u59 59),(R Z6236 u16 16),(R (R (R u43 (R Z2225 u11 11) 43) u44 44) u59 59),(R (R (R u43 (R Z2225 u11 11) 43) u44 44) u59 59)⟩,⟨(R (R u60 (R (R Z3073 u44 44) u59 59) 60) u64 64),(R Z7401 u28 28),(R (R u60 (R (R Z3073 u44 44) u59 59) 60) u64 64),(R (R u60 (R (R Z3073 u44 44) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u87 Z345 87),Z4252,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u93 Z1504 93),Z5242,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R Z2381 u78 78),(R (R (R Z6597 u30 30) u64 64) u94 94),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3317,(R (R (R Z7657 u30 30) u88 88) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4570,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1778,Z5437,Z1778,Z1778⟩,⟨Z2575,(R Z6916 u64 64),Z2575,Z2575⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1017,Z4832,Z1017,Z1017⟩,⟨Z2017,Z5801,Z2017,Z2017⟩,⟨(R u87 Z2833 87),(R (R Z7297 u16 16) u28 28),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z249,Z4047,Z249,Z249⟩,⟨Z1215,(R Z5150 u78 78),Z1215,Z1215⟩,⟨(R u107 Z2269 107),(R (R Z6289 u16 16) u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3145 109),(R (R Z7454 u30 30) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z381,Z4329,Z381,Z381⟩,⟨(R u27 Z1591 27),Z5290,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R Z2482 u104 104),(R (R Z6755 u30 30) u94 94),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3359,(R (R (R Z7733 u28 28) u30 30) u94 94),Z3359,Z3359⟩⟩,⟨⟨Z753,Z4626,Z753,Z753⟩,⟨Z1833,Z5482,Z1833,Z1833⟩,⟨Z2626,(R (R Z6995 u28 28) u104 104),Z2626,Z2626⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3859,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1064 u23 23) u29 29),Z4881,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z2060,Z5842,Z2060,Z2060⟩,⟨(R u113 Z2930 113),(R (R (R Z7337 u16 16) u88 88) u104 104),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z283,(R Z4152 u78 78),Z283,Z283⟩,⟨Z1315,(R Z5172 u78 78),Z1315,Z1315⟩,⟨(R u109 Z2313 109),(R (R Z6414 u30 30) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3196,(R Z7526 u28 28),Z3196,Z3196⟩⟩,⟨⟨Z459,Z4430,Z459,Z459⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5322,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z6797 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3418,(R (R Z7771 u30 30) u94 94),Z3418,Z3418⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4690,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1877,Z5611,Z1877,Z1877⟩,⟨(R u49 Z2688 49),(R (R Z7056 u16 16) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3883,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1101,(R Z5068 u78 78),Z1101,Z1101⟩,⟨Z2175,(R Z6025 u64 64),Z2175,Z2175⟩,⟨Z2978,(R (R (R Z7366 u16 16) u30 30) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R Z321 u23 23),Z4192,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1355 u94 94),Z5203,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 Z2330 45),(R (R Z6546 u28 28) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3258,(R (R Z7600 u30 30) u94 94),Z3258,Z3258⟩⟩,⟨⟨(R u107 Z551 107),Z4465,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5383,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2527 49),(R (R Z6852 u30 30) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3464,(R (R Z7791 u30 30) u94 94),Z3464,Z3464⟩⟩,⟨⟨Z907,(R Z4761 u78 78),Z907,Z907⟩,⟨(R u109 Z1925 109),Z5633,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2762 120),(R (R Z7131 u28 28) u104 104),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3712,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z923,Z4769,Z923,Z923⟩,⟨Z1955,Z5642,Z1955,Z1955⟩,⟨(R u120 Z2771 120),(R (R Z7143 u30 30) u94 94),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z174,(R Z3902 u78 78),Z174,Z174⟩,⟨Z1111,(R Z5078 u78 78),Z1111,Z1111⟩,⟨Z2195,Z6073,Z2195,Z2195⟩,⟨Z2991,(R (R Z7377 u16 16) u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u87 Z329 87),Z4216,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R (R u27 (R Z1383 u11 11) 27) u28 28) u59 59),Z5213,(R (R (R u27 (R Z1383 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1383 u11 11) 27) u28 28) u59 59)⟩,⟨(R u45 Z2335 45),(R (R Z6570 u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u120 Z3292 120),(R (R (R Z7634 u30 30) u88 88) u94 94),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),Z4554,(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44)⟩,⟨Z1755,Z5391,Z1755,Z1755⟩,⟨(R u49 Z2532 49),(R Z6872 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3491,(R Z7802 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,Z4800,Z989,Z989⟩,⟨(R Z1990 u104 104),Z5769,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u120 Z2815 120),(R (R Z7239 u30 30) u94 94),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4019,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1191 87),(R Z5101 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2230 107),(R (R Z6254 u16 16) u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3105,(R (R Z7424 u28 28) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z356,Z4280,Z356,Z356⟩,⟨(R u93 Z1510 93),Z5270,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6688 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3323,(R (R Z7676 u88 88) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R Z693 u16 16),Z4583,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1784,Z5465,Z1784,Z1784⟩,⟨(R u49 Z2588 49),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1025,Z4860,Z1025,Z1025⟩,⟨(R Z2043 u104 104),Z5816,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u120 (R Z2887 u104 104) 120),(R Z7305 u16 16),(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨Z262,(R Z4129 u78 78),Z262,Z262⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z5157 u78 78),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u45 Z2298 45),(R (R Z6314 u30 30) u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3163,(R (R (R Z7460 u30 30) u64 64) u94 94),Z3163,Z3163⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4336,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u87 Z1606 87),Z5301,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2490 49),(R (R Z6773 u16 16) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3380,(R (R (R Z7738 u28 28) u30 30) u94 94),Z3380,Z3380⟩⟩,⟨⟨Z772,Z4646,Z772,Z772⟩,⟨Z1843,Z5492,Z1843,Z1843⟩,⟨(R u60 Z2643 60),(R (R Z7005 u30 30) u94 94),(R u60 Z2643 60),(R u60 Z2643 60)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1071 87),Z4896,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R Z2073 u56 56),Z5862,(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨(R u60 Z2947 60),(R (R (R (R Z7353 u16 16) u28 28) u30 30) u94 94),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4164 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1335,(R Z5181 u78 78),Z1335,Z1335⟩,⟨(R u109 Z2319 109),(R (R (R Z6457 u30 30) u88 88) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3207 u94 94),(R (R Z7535 u30 30) u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u12 Z474 12),Z4444,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1670,Z5347,Z1670,Z1670⟩,⟨(R u113 Z2516 113),(R (R (R Z6820 u30 30) u88 88) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3437,(R (R Z7777 u30 30) u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4706,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1885 u104 104),Z5618,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u113 Z2714 113),(R Z7064 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z930,Z4779,Z930,Z930⟩,⟨Z1964,Z5753,Z1964,Z1964⟩,⟨(R u120 Z2775 120),(R Z7173 u16 16),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z183,(R Z3980 u78 78),Z183,Z183⟩,⟨Z1131,(R Z5082 u78 78),Z1131,Z1131⟩,⟨Z2200,Z6096,Z2200,Z2200⟩,⟨(R Z2995 u124 124),(R (R Z7385 u16 16) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z333,Z4230,Z333,Z333⟩,⟨Z1450,Z5217,Z1450,Z1450⟩,⟨(R u45 Z2339 45),(R (R (R Z6580 u30 30) u94 94) u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u120 Z3299 120),(R (R Z7647 u28 28) u88 88),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u45 Z622 45),Z4561,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1770,Z5406,Z1770,Z1770⟩,⟨(R u113 Z2552 113),(R Z6885 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3500,(R Z7817 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3767,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z995,Z4807,Z995,Z995⟩,⟨Z1994,Z5777,Z1994,Z1994⟩,⟨(R u120 Z2819 120),(R (R Z7261 u30 30) u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u65 Z231 65),Z4031,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5120 u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u107 Z2235 107),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3117 45),(R (R Z7435 u30 30) u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z363,Z4292,Z363,Z363⟩,⟨(R (R u93 Z1516 93) u94 94),Z5276,(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨Z2435,(R (R Z6722 u30 30) u94 94),Z2435,Z2435⟩,⟨Z3327,(R (R Z7687 u64 64) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4592,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1807,Z5471,Z1807,Z1807⟩,⟨(R u113 Z2604 113),(R Z6945 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3555⟩⟩,⟨⟨⟨Z87,Z3825,Z87,Z87⟩,⟨Z1035,Z4866,Z1035,Z1035⟩,⟨Z2048,Z5826,Z2048,Z2048⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R Z7317 u16 16),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨Z268,(R Z4137 u78 78),Z268,Z268⟩,⟨(R Z1279 u29 29),(R Z5163 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u45 Z2306 45),(R Z6346 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7492 u30 30) u94 94),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4348,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 (R u87 Z1613 87) 93),Z5312,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u49 Z2499 49),(R Z6781 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3388,(R (R Z7748 u28 28) u104 104),Z3388,Z3388⟩⟩,⟨⟨Z776,Z4656,Z776,Z776⟩,⟨Z1853,Z5498,Z1853,Z1853⟩,⟨(R u120 Z2661 120),(R Z7016 u104 104),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R Z5058 u78 78),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5968 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u60 Z2958 60),(R (R Z7359 u16 16) u28 28),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4168 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1342,(R Z5192 u78 78),Z1342,Z1342⟩,⟨(R u109 Z2323 109),(R (R Z6489 u64 64) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3211,(R Z7563 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z495,Z4448,Z495,Z495⟩,⟨(R Z1676 u88 88),Z5374,(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u113 Z2520 113),(R Z6843 u28 28),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3454,(R (R (R Z7782 u30 30) u94 94) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4751 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1889 u104 104),Z5624,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u113 Z2726 113),(R (R Z7098 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3724,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z934,Z4789,Z934,Z934⟩,⟨Z1969,Z5759,Z1969,Z1969⟩,⟨Z2779,(R (R Z7182 u16 16) u104 104),Z2779,Z2779⟩⟩,⟨⟨Z190,Z3992,Z190,Z190⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5089 u78 78),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2204,(R Z6170 u16 16),Z2204,Z2204⟩,⟨(R u107 Z3037 107),(R (R Z7396 u16 16) u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u87 Z340 87),Z4236,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R (R Z1464 u76 76) u91 91) u124 124),Z5238,(R (R (R Z1464 u76 76) u91 91) u124 124),(R (R (R Z1464 u76 76) u91 91) u124 124)⟩,⟨(R u109 Z2360 109),(R (R Z6588 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3306,(R (R (R (R Z7654 u30 30) u88 88) u94 94) u104 104),Z3306,Z3306⟩⟩,⟨⟨(R u45 Z633 45),Z4567,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1775,Z5417,Z1775,Z1775⟩,⟨(R u113 Z2556 113),(R Z6900 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1002,Z4828,Z1002,Z1002⟩,⟨Z2003,Z5788,Z2003,Z2003⟩,⟨(R u120 (R u87 Z2823 87) 120),(R (R Z7282 u64 64) u104 104),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4043,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5126 u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u107 Z2239 107),(R Z6276 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3139 109),(R Z7448 u28 28),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z372,Z4308,Z372,Z372⟩,⟨(R u27 Z1578 27),Z5284,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z6739 u30 30) u94 94),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3352,(R (R Z7701 u30 30) u94 94),Z3352,Z3352⟩⟩,⟨⟨(R (R Z749 u11 11) u16 16),Z4616,(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨(R u107 Z1827 107),Z5476,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2614 113),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3849,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1040 u88 88),Z4871,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2054,Z5837,Z2054,Z2054⟩,⟨(R u113 Z2921 113),(R (R (R Z7333 u16 16) u28 28) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z273,(R Z4149 u78 78),Z273,Z273⟩,⟨(R u93 Z1299 93),(R Z5167 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2310 45),(R Z6364 u28 28),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3186,(R (R Z7511 u64 64) u88 88),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z446 65),Z4363,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5319,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2508 113),(R Z6792 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3412,(R (R (R Z7758 u28 28) u64 64) u104 104),Z3412,Z3412⟩⟩,⟨⟨Z823,Z4676,Z823,Z823⟩,⟨Z1866,Z5608,Z1866,Z1866⟩,⟨(R u120 Z2673 120),(R Z7033 u64 64),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3639⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3880,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1096,(R Z5065 u78 78),Z1096,Z1096⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5992 u28 28),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u60 Z2962 60),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z305,(R Z4184 u78 78),Z305,Z305⟩,⟨Z1349,Z5199,Z1349,Z1349⟩,⟨(R u109 Z2327 109),(R (R (R Z6534 u28 28) u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3244,(R (R Z7597 u30 30) u94 94),Z3244,Z3244⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4452,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5380,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z6849 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,(R (R (R (R Z7786 u30 30) u64 64) u94 94) u104 104),Z3460,Z3460⟩⟩,⟨⟨Z904,(R Z4758 u78 78),Z904,Z904⟩,⟨(R u45 Z1899 45),Z5630,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2743,(R (R Z7117 u64 64) u88 88),Z2743,Z2743⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z969 87),Z4793,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1986,Z5763,Z1986,Z1986⟩,⟨Z2801,(R Z7196 u104 104),Z2801,Z2801⟩⟩,⟨⟨Z194,Z4010,Z194,Z194⟩,⟨(R u87 Z1187 87),(R Z5095 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u107 Z2226 107),(R Z6240 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R Z7402 u30 30) u94 94),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u87 Z346 87),Z4254,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u93 Z1505 93),Z5245,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z6598 u30 30) u64 64) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3318,(R (R (R Z7658 u30 30) u88 88) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4571,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1779,Z5438,Z1779,Z1779⟩,⟨(R u49 Z2576 49),(R Z6917 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1018,Z4833,Z1018,Z1018⟩,⟨Z2018,Z5805,Z2018,Z2018⟩,⟨(R u120 Z2867 120),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z255,(R Z4122 u78 78),Z255,Z255⟩,⟨Z1218,(R Z5151 u78 78),Z1218,Z1218⟩,⟨(R u107 Z2270 107),(R (R Z6291 u16 16) u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7455 u30 30) u94 94) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z384,Z4330,Z384,Z384⟩,⟨(R (R Z1596 u23 23) u29 29),Z5291,(R (R Z1596 u23 23) u29 29),(R (R Z1596 u23 23) u29 29)⟩,⟨(R Z2483 u104 104),(R Z6763 u64 64),(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨Z3372,(R (R (R Z7734 u28 28) u30 30) u94 94),Z3372,Z3372⟩⟩,⟨⟨Z755,Z4628,Z755,Z755⟩,⟨Z1837,Z5483,Z1837,Z1837⟩,⟨Z2628,(R (R Z7000 u28 28) u64 64),Z2628,Z2628⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1065 u23 23),Z4882,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2062,Z5846,Z2062,Z2062⟩,⟨(R u113 Z2934 113),(R (R Z7338 u16 16) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z285,(R Z4156 u78 78),Z285,Z285⟩,⟨Z1316,(R Z5173 u78 78),Z1316,Z1316⟩,⟨(R u109 Z2314 109),(R (R Z6416 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3198,(R (R Z7530 u28 28) u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u12 Z460 12),Z4432,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5325,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2512 113),Z6801,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3432,(R (R Z7773 u30 30) u94 94),Z3432,Z3432⟩⟩,⟨⟨(R Z827 u78 78),Z4691,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1878,Z5612,Z1878,Z1878⟩,⟨(R u49 Z2694 49),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3884,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1102,(R Z5071 u78 78),Z1102,Z1102⟩,⟨(R Z2176 u44 44),(R Z6028 u64 64),(R Z2176 u44 44),(R Z2176 u44 44)⟩,⟨Z2979,(R (R (R Z7367 u16 16) u30 30) u94 94),Z2979,Z2979⟩⟩,⟨⟨(R Z323 u23 23),Z4194,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1356 u94 94),Z5206,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 Z2331 45),(R Z6550 u28 28),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3260,(R (R Z7601 u30 30) u94 94),Z3260,Z3260⟩⟩,⟨⟨(R u107 Z556 107),Z4466,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1731,Z5384,Z1731,Z1731⟩,⟨(R u49 Z2528 49),(R (R Z6853 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3465,(R (R Z7792 u30 30) u94 94),Z3465,Z3465⟩⟩,⟨⟨Z908,(R Z4762 u78 78),Z908,Z908⟩,⟨(R u109 Z1930 109),Z5636,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2763 120),(R (R Z7136 u28 28) u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43901 ok43901)
