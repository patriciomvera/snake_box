import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s30705 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 125905692565637) (lf 9372080975723843518480) (lf 125905692565637) (lf 125905692565637)) (node (lf 99135754527527676485877828) (lf 1004396185324437524) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047028777) (lf 90163711967268) (lf 7047028777) (lf 7047028777))) (node (node (lf 110510650499205) (lf 107213927727134) (lf 110510650499205) (lf 110510650499205)) (node (lf 130303739125925) (lf 6862999535715749363752) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465358) (lf 1062972120760156228) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657385143260479568) (lf 1062953978281427006) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1187857) (lf 954862082686615587) (lf 1187857) (lf 1187857)) (node (lf 134702859460757) (lf 116559776055380) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038938879508502) (lf 6567779557548658819084) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 14093884496544902398014)) (node (node (lf 1237127) (lf 6198817656675055681552) (lf 1237127) (lf 1237127)) (node (lf 106115691405471) (lf 7822320312737077985344) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826975) (lf 9002893894868871446548) (lf 1826975) (lf 1826975)) (lf 3162411))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368199) (lf 94568603975710) (lf 1368199) (lf 1368199)) (node (lf 7969930299079227113608) (lf 14161510560) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726091) (lf 855787294299766820) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403029131) (lf 89620801650718) (lf 10403029131) (lf 10403029131)) (node (lf 12819193999) (lf 7822284270745919422504) (lf 12819193999) (lf 12819193999)) (node (lf 53331750412361) (lf 666607515399782408) (lf 53331750412361) (lf 53331750412361)) (lf 13724936101521842143284)) (node (node (lf 88520417992845) (lf 954865381221621818) (lf 88520417992845) (lf 88520417992845)) (node (lf 35737953542185) (lf 7822284277342989189172) (lf 35737953542185) (lf 35737953542185)) (node (lf 794713) (lf 103363622862862) (lf 794713) (lf 794713)) (lf 3227907)) (node (node (lf 12550660251) (lf 756683908678221840) (lf 12550660251) (lf 12550660251)) (node (lf 1441187619047669808) (lf 7600977402648716738632) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876163) (lf 103365502828586) (lf 1876163) (lf 1876163)) (lf 3227961))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128485) (lf 7822257243650597011486) (lf 57727649128485) (lf 57727649128485)) (node (lf 1679437) (lf 1004407181514620964) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 1098976173398310960) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552868493) (lf 954870334661230632) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 9372080988917983051816) (lf 1466419) (lf 1466419)) (node (lf 114912858284177) (lf 7674593206973476683784) (lf 114912858284177) (lf 114912858284177)) (lf 1908953)) (node (node (lf 3422724115) (lf 107215269396544) (lf 3422724115) (lf 3422724115)) (node (lf 138001260109995) (lf 9371900851529957670964) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827019) (lf 1071944682177413140) (lf 1827019) (lf 1827019)) (lf 3162383)) (node (node (lf 88521357615247) (lf 810727104206766096) (lf 88521357615247) (lf 88521357615247)) (node (lf 46734143692805) (lf 9372081009808703979598) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315693637) (lf 127554087092280) (lf 7315693637) (lf 7315693637)) (lf 3506497))) (node (node (node (lf 11208351879) (lf 734173610343907344) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 954849988864278558) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 122608297689136) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718443) (lf 1062947375842525234) (lf 17114718443) (lf 17114718443))) (node (node (lf 9961593089371192508422) (lf 11543511107) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 29140480991253) (lf 900825490133680192) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632852) (lf 8560226073697495678984) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16846250171)) (node (node (lf 117110136283283) (lf 954876383787122766) (lf 117110136283283) (lf 117110136283283)) (node (lf 139100905971885) (lf 7822338323837052616762) (lf 139100905971885) (lf 139100905971885)) (node (lf 8389369941) (lf 801722101290909716) (lf 8389369941) (lf 8389369941)) (lf 3359007)) (node (node (lf 417827) (lf 9371810759746200797200) (lf 417827) (lf 417827)) (node (lf 8412670172895966150788) (lf 1099000913752653832) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 1071971071261786192) (lf 7449944167) (lf 7449944167)) (lf 3457357)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 7084306415907579953182) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595147973) (lf 1044957719029415956) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241481) (lf 1098968476816900132) (lf 15638241481) (lf 15638241481))) (node (node (lf 7379454313395251101828) (lf 837756396606275614) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103915460010125) (lf 810740298346299432) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532717199) (lf 1062977070374420584) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657384043480219696) (lf 1062963873886077008) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 26939175854089) (lf 98966986031156) (lf 26939175854089) (lf 26939175854089)) (node (lf 1098981675319574676) (lf 139649520484448) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1777815) (lf 801717703244398604) (lf 1777815) (lf 1777815)) (lf 17114816703)) (node (node (lf 1261056275651919880) (lf 7084261372214724771856) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1564859) (lf 7822338327135587500096) (lf 1564859) (lf 1564859)) (node (lf 1585320401457348688) (lf 90170691289124) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3309867))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 7084360459103108497438) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443753096) (lf 122608701145156) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 91263223595046) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 1134996726899245086) (lf 13624270987) (lf 13624270987)) (node (lf 16040583335) (lf 7822338313941447966760) (lf 16040583335) (lf 16040583335)) (node (lf 5436465169) (lf 87970057420808) (lf 5436465169) (lf 5436465169)) (lf 139104664576181)) (node (node (lf 114909770817679) (lf 1135014320964337722) (lf 114909770817679) (lf 114909770817679)) (node (lf 1405158271937314856) (lf 7527172400960118521908) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1777865) (lf 8781587005880947834894) (lf 1777865) (lf 1777865)) (lf 3350935)) (node (node (lf 156132396138508) (lf 837764098355052560) (lf 156132396138508) (lf 156132396138508)) (node (lf 175926222979120) (lf 1135017065582428232) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990891) (lf 114359947362352) (lf 1990891) (lf 1990891)) (lf 3359035))) (node (node (node (lf 13221798021) (lf 3441021) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061833) (lf 7379562407478526738462) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928820162573) (lf 122606686961702) (lf 59928820162573) (lf 59928820162573)) (node (lf 1067481769849749676) (lf 114361826410544) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 918828891648401546) (lf 1144021519011135528) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12148170899) (lf 927840490828185652) (lf 12148170899) (lf 12148170899)) (node (lf 114912791167120) (lf 936823494652854280) (lf 114912791167120) (lf 114912791167120)) (lf 8389615731)) (node (node (lf 12013723795) (lf 927851487487967304) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 7379562422871689527354) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056403) (lf 846766899831537684) (lf 2056403) (lf 2056403)) (lf 3522833)) (node (node (lf 8191210140627843104910) (lf 7379535378184181071888) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681115943859833552900) (lf 1144052852273938528) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 104466222415934) (lf 6778560549) (lf 6778560549)) (lf 3195205))) (node (node (node (lf 1122313) (lf 878300893047848976) (lf 1122313) (lf 1122313)) (node (lf 1342130965958639626) (lf 1144001175227203614) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 130305886822541) (lf 1098994319501459506) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718415) (lf 9002947954557074407474) (lf 17114718415) (lf 17114718415))) (node (node (lf 113809185431691) (lf 138551552737404) (lf 113809185431691) (lf 113809185431691)) (node (lf 64325255864357) (lf 105564659777600) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117540287063797563540) (lf 720654015100207116) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1711436586065756252)) (node (node (lf 116560313360530) (lf 116559172075604) (lf 116560313360530) (lf 116560313360530)) (node (lf 1135011022429913260) (lf 7822347331036307374138) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1024093) (lf 103364025581588) (lf 1024093) (lf 1024093)) (lf 3522847)) (node (node (lf 1466531) (lf 7600977371862391160848) (lf 1466531) (lf 1466531)) (node (lf 13893181639) (lf 1004393985764278284) (lf 13893181639) (lf 13893181639)) (node (lf 7449927719) (lf 1071986464424575084) (lf 7449927719) (lf 7449927719)) (lf 3457359)))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 1335429) (lf 1335429)) (node (lf 1324080283297005574) (lf 756691605259616286) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 128107132035269) (lf 116009618112550) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 7674647265562168016932) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 900827138461597726) (lf 1138699) (lf 1138699)) (node (lf 846771849111306380) (lf 7600896320263237877800) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8781650092566125297806) (lf 846753704886501384) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315699) (lf 8707908152260916215888) (lf 16846315699) (lf 16846315699))) (node (node (lf 44531361882121) (lf 1144021519816441908) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819259543) (lf 7527109350565335220276) (lf 12819259543) (lf 12819259543)) (node (lf 1826967) (lf 936852085981970444) (lf 1826967) (lf 1826967)) (lf 17114833089)) (node (node (lf 1269787) (lf 9297870661063897497616) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 927847082797678656) (lf 17114325179) (lf 17114325179)) (node (lf 827459) (lf 936838893184614436) (lf 827459) (lf 827459)) (lf 3244337))) (node (node (node (lf 2483200005) (lf 3506545) (lf 2483200005) (lf 2483200005)) (node (lf 31339370061863) (lf 7822230222052832739358) (lf 31339370061863) (lf 31339370061863)) (node (lf 5302214667) (lf 130856850292846) (lf 5302214667) (lf 5302214667)) (node (lf 8389501029) (lf 1044926379994841126) (lf 8389501029) (lf 8389501029))) (node (node (lf 1140957189) (lf 94569274605603) (lf 1140957189) (lf 1140957189)) (node (lf 130854635782310) (lf 927833888658145320) (lf 130854635782310) (lf 130854635782310)) (node (lf 53331750395921) (lf 1062937482117349384) (lf 53331750395921) (lf 53331750395921)) (lf 16443547829)) (node (node (lf 114909770817673) (lf 900827140743299136) (lf 114909770817673) (lf 114909770817673)) (node (lf 11585104751532957909018) (lf 918833286473154612) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1007691) (lf 801728704534691860) (lf 1007691) (lf 1007691)) (lf 3227913)) (node (node (lf 1279072873453092876) (lf 94567664451600) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1597507) (lf 954875277631717452) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 97867272749106) (lf 1990819) (lf 1990819)) (lf 3211583))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402149) (lf 900806793335734302) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827885064449117683724) (lf 1044957720237375526) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 1044949469739221040) (lf 1957999) (lf 1957999))) (node (node (lf 17043571204107) (lf 105564660326464) (lf 17043571204107) (lf 17043571204107)) (node (lf 12550824083) (lf 1144013272942362676) (lf 12550824083) (lf 12550824083)) (node (lf 679955) (lf 9002812823478508863496) (lf 679955) (lf 679955)) (lf 17114833147)) (node (node (lf 172051) (lf 954875276826345507) (lf 172051) (lf 172051)) (node (lf 106115557187757) (lf 864793389479493690) (lf 106115557187757) (lf 106115557187757)) (node (lf 2056347) (lf 765693304271880212) (lf 2056347) (lf 2056347)) (lf 3473689)) (node (node (lf 105563922088080) (lf 837748701971038224) (lf 105563922088080) (lf 105563922088080)) (node (lf 125908377215173) (lf 1004392885984198664) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 129754989854828) (lf 15638241445) (lf 15638241445)) (lf 3342661))) (node (node (node (lf 2751602697) (lf 927848735286345744) (lf 2751602697) (lf 2751602697)) (node (lf 11611234443) (lf 864785697729937448) (lf 11611234443) (lf 11611234443)) (node (lf 8707800064226900869260) (lf 122608298721342) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976881) (lf 127555966140472) (lf 7449976881) (lf 7449976881))) (node (node (lf 10671497359) (lf 837768491234181172) (lf 10671497359) (lf 10671497359)) (node (lf 103915996995749) (lf 109962706288712) (lf 103915996995749) (lf 103915996995749)) (node (lf 729159) (lf 666609714423037964) (lf 729159) (lf 729159)) (lf 16980549821)) (node (node (lf 1237015) (lf 1144030864524427348) (lf 1237015) (lf 1237015)) (node (lf 69823350956091) (lf 954865382027067450) (lf 69823350956091) (lf 69823350956091)) (node (lf 138553297895628) (lf 1044916484390191124) (lf 138553297895628) (lf 138553297895628)) (lf 3260709)) (node (node (lf 88255274414891845003001860) (lf 9371864802941729341456) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893165191) (lf 122606285078542) (lf 13893165191) (lf 13893165191)) (node (lf 15638257831) (lf 747687701855387684) (lf 15638257831) (lf 15638257831)) (lf 3424597)))) (node (node (node (node (lf 1204363) (lf 3309923) (lf 1204363) (lf 1204363)) (node (lf 1384615) (lf 837764099294576670) (lf 1384615) (lf 1384615)) (node (lf 128107668971721) (lf 14966587440) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960491) (lf 103365099323428) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885804043) (lf 954852741804097566) (lf 2885804043) (lf 2885804043)) (node (lf 1062952877763625100) (lf 9371783751342576058408) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535523156041) (lf 7674485120582419595272) (lf 44535523156041) (lf 44535523156041)) (lf 68727329300565)) (node (node (lf 10035389090457605750796) (lf 918841538850160698) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12752142486) (lf 9371783757939645825076) (lf 12752142486) (lf 12752142486)) (node (lf 6510288981) (lf 87970460073998) (lf 6510288981) (lf 6510288981)) (lf 3162371)) (node (node (lf 483355) (lf 7084306408210998558736) (lf 483355) (lf 483355)) (node (lf 17114325151) (lf 9371900858127027437632) (lf 17114325151) (lf 17114325151)) (node (lf 942187) (lf 103365234393126) (lf 942187) (lf 942187)) (lf 3227955))) (node (node (node (lf 10000343173) (lf 3342709) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999399) (lf 7084387480700872769566) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758980235) (lf 950357388916310052) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 103365501976618) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112709673787531) (lf 878304193193394216) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362477609) (lf 9298113868637915480104) (lf 4362477609) (lf 4362477609)) (node (lf 5436416017) (lf 846766899026231304) (lf 5436416017) (lf 5436416017)) (lf 8523800691)) (node (node (lf 936836693155233932) (lf 954868685058244672) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 105016045559987) (lf 927840485727911988) (lf 105016045559987) (lf 105016045559987)) (node (lf 1827037) (lf 882793497827508244) (lf 1827037) (lf 1827037)) (lf 3195149)) (node (node (lf 10551960982613777399830) (lf 7084360451406527102992) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630403) (lf 1144026463994642508) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 12617777208) (lf 7852597349) (lf 7852597349)) (lf 3375425))) (node (node (node (lf 10134560903) (lf 3506559) (lf 10134560903) (lf 10134560903)) (node (lf 127554691580068) (lf 9298077834343338311710) (lf 127554691580068) (lf 127554691580068)) (node (lf 114912724082829) (lf 1044957720505810986) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927759) (lf 1071984262045827120) (lf 7449927759) (lf 7449927759))) (node (node (lf 43432789811215) (lf 116559776604244) (lf 43432789811215) (lf 43432789811215)) (node (lf 1482805) (lf 954865387127341114) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 936852085713534984) (lf 1728659) (lf 1728659)) (lf 17114816755)) (node (node (lf 696341) (lf 112161125564492) (lf 696341) (lf 696341)) (node (lf 139100906021037) (lf 7822320309438543102010) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510321741) (lf 81367618945044) (lf 6510321741) (lf 6510321741)) (lf 3440925)) (node (node (lf 12886220944) (lf 7527136352371890192400) (lf 12886220944) (lf 12886220944)) (node (lf 125907840311429) (lf 1004407179635572744) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443547845) (lf 1062953976402378814) (lf 16443547845) (lf 16443547845)) (lf 3457353))) (node (node (node (lf 79791760605864921497911300) (lf 107212048171024) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15772115115) (lf 954857690277511208) (lf 15772115115) (lf 15772115115)) (node (lf 1695823) (lf 129756533588076) (lf 1695823) (lf 1695823)) (node (lf 7315726417) (lf 1098986069003108408) (lf 7315726417) (lf 7315726417))) (node (node (lf 10671480967) (lf 864790088998453300) (lf 10671480967) (lf 10671480967)) (node (lf 134702322573477) (lf 1135019267827138636) (lf 134702322573477) (lf 134702322573477)) (node (lf 778263) (lf 87970325921804) (lf 778263) (lf 778263)) (lf 9335178535360133824700)) (node (node (lf 10671546515) (lf 139648916504672) (lf 10671546515) (lf 10671546515)) (node (lf 1432213955031851066) (lf 1144016568389992506) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1040479) (lf 855787293226024980) (lf 1040479) (lf 1040479)) (lf 3211559)) (node (node (lf 99517145063557) (lf 9298113855443775946768) (lf 99517145063557) (lf 99517145063557)) (node (lf 40136939708425) (lf 1004417075643023374) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 6567806592340562624548) (lf 1908841) (lf 1908841)) (lf 3359063))))) (node (node (node (node (node (lf 90119) (lf 3375457) (lf 90119) (lf 90119)) (node (lf 125906229436549) (lf 774711505487986718) (lf 125906229436549) (lf 125906229436549)) (node (lf 99135164195684672269221896) (lf 116008409301012) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282128667113555558440) (lf 103365099257892) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 110512261177481) (lf 878300893987373086) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915460059277) (lf 7084360464600666636328) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644900102929432590) (lf 1099000917779185732) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1657385143260479536) (lf 1098982775300456510) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 9346855575561) (lf 954862082686738484) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322458773) (lf 1135023665873649748) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777875) (lf 9002749775282748817420) (lf 1777875) (lf 1777875)) (lf 14093884496544365527102)) (node (node (lf 3825393673) (lf 774706006990241808) (lf 3825393673) (lf 3825393673)) (node (lf 1581247) (lf 900825485033406528) (lf 1581247) (lf 1581247)) (node (lf 12986944728738600517712) (lf 8781587009179482718228) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195179))) (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (node (lf 1892519) (lf 1135001674701570078) (lf 1892519) (lf 1892519)) (node (lf 8560226109437932765320) (lf 12617777247) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 1062952877159186468) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 86867861594142) (lf 11476770955) (lf 11476770955)) (node (lf 16040583339) (lf 864783493874843688) (lf 16040583339) (lf 16040583339)) (node (lf 5436465225) (lf 846758102933078024) (lf 5436465225) (lf 5436465225)) (lf 16980549875)) (node (node (lf 114908697059469) (lf 954870335869190202) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362543157) (lf 864790090944610356) (lf 4362543157) (lf 4362543157)) (node (lf 729161) (lf 9002812826777043746830) (lf 729161) (lf 729161)) (lf 3252619)) (node (node (lf 12550627475) (lf 9297915697060171284496) (lf 12550627475) (lf 12550627475)) (node (lf 175926223028280) (lf 918844281589432392) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925351) (lf 1044928582776586282) (lf 1925351) (lf 1925351)) (lf 3277113))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (node (lf 31338833158153) (lf 837756398552432670) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928551710789) (lf 1044957720103157796) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127393965) (lf 12616925232) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552835717) (lf 92369916264488) (lf 112711552835717) (lf 112711552835717)) (node (lf 32439150206995) (lf 837768498280611892) (lf 32439150206995) (lf 32439150206995)) (node (lf 114912724066449) (lf 7674611221371986198536) (lf 114912724066449) (lf 114912724066449)) (lf 16376463576)) (node (node (lf 10134659219) (lf 1135012670153392192) (lf 10134659219) (lf 10134659219)) (node (lf 7010609527555859234970) (lf 1135006070466150452) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056415) (lf 1098966279941685268) (lf 2056415) (lf 2056415)) (lf 3211535)) (node (node (lf 105014166282395) (lf 9297969740255699828752) (lf 105014166282395) (lf 105014166282395)) (node (lf 46734412128261) (lf 1135023662652194900) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693605) (lf 129753110380600) (lf 7315693605) (lf 7315693605)) (lf 3522881))) (node (node (node (lf 13355835527) (lf 878288798419763216) (lf 13355835527) (lf 13355835527)) (node (lf 58827831861259) (lf 9298113863140357341214) (lf 58827831861259) (lf 58827831861259)) (node (lf 121510062301325) (lf 127558314950704) (lf 121510062301325) (lf 121510062301325)) (node (lf 140203773452495) (lf 1098976173398360114) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9961593097067773902854) (lf 13087637600) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 64324987412517) (lf 918839888643194944) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206549) (lf 8707800026287440527368) (lf 134705007206549) (lf 134705007206549)) (lf 2072701)) (node (node (lf 117110136283269) (lf 113262784675918) (lf 117110136283269) (lf 117110136283269)) (node (lf 9298023808194401697964) (lf 918836585008037946) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 761941) (lf 846774596413046804) (lf 761941) (lf 761941)) (lf 3408159)) (node (node (lf 1351843) (lf 7822320286348798918672) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 1004380791624548364) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 1098992669026058320) (lf 7986815079) (lf 7986815079)) (lf 3490125)))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (node (lf 8412526037914533249156) (lf 7527028273677414498334) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107132035271) (lf 1062965520469164052) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241449) (lf 801730897383931940) (lf 15638241449) (lf 15638241449))) (node (node (lf 900812293645844612) (lf 878304192522305566) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130304812884133) (lf 9297969753449839362088) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405532684431) (lf 1099005867393450088) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986913395) (lf 1071971073140834384) (lf 7986913395) (lf 7986913395))) (node (node (lf 44531361898505) (lf 98962489499700) (lf 44531361898505) (lf 44531361898505)) (node (lf 1098977826827436180) (lf 1144052855360962684) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728711) (lf 9002812825677532119052) (lf 1728711) (lf 1728711)) (lf 17114718399)) (node (node (lf 1261056277933637652) (lf 7526983229984559317008) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12819325087) (lf 918839883542921280) (lf 12819325087) (lf 12819325087)) (node (lf 1585320401457315920) (lf 801730904363253796) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326251))) (node (node (node (lf 1409392645) (lf 3375473) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174565) (lf 7379508364282998194206) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 122609506451536) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 936839987327270950) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7453250302387237781643) (lf 1135014319085289502) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040386703) (lf 918826689403387944) (lf 16040386703) (lf 16040386703)) (node (lf 53331750395977) (lf 87970057486344) (lf 53331750395977) (lf 53331750395977)) (lf 16980549845)) (node (node (lf 88520417976457) (lf 1144016570873266234) (lf 88520417976457) (lf 88520417976457)) (node (lf 1531963) (lf 7822320306140008218676) (lf 1531963) (lf 1531963)) (node (lf 761931) (lf 738678309751390228) (lf 761931) (lf 761931)) (lf 3547567)) (node (node (lf 1279072873453092876) (lf 864785696119324688) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 12953575585) (lf 1144024264971386952) (lf 12953575585) (lf 12953575585)) (node (lf 1925315) (lf 127554087092272) (lf 1925315) (lf 1925315)) (lf 3391803))) (node (node (node (lf 7231862348606289805445) (lf 3473789) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57728186064937) (lf 7822284265248361283614) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928551661581) (lf 122606687027238) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930401964) (lf 127555966140464) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 918828891447050372) (lf 107214464712756) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308936883) (lf 954862088592457780) (lf 16308936883) (lf 16308936883)) (node (lf 114912656949392) (lf 1044909887320358920) (lf 114912656949392) (lf 114912656949392)) (lf 8389615723)) (node (node (lf 12013756563) (lf 109964249792584) (lf 12013756563) (lf 12013756563)) (node (lf 9224218816401005428890) (lf 7527136375461634375738) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728667) (lf 7674584206371291693076) (lf 1728667) (lf 1728667)) (lf 3375385)) (node (node (lf 8191210140627843072142) (lf 7527109330774125920272) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111747322053) (lf 1004384089891045384) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 107764757299268) (lf 15906709733) (lf 15906709733)) (lf 3227973))) (node (node (node (lf 2751537159) (lf 878304191582781456) (lf 2751537159) (lf 2751537159)) (node (lf 10994736881380117200906) (lf 9372080983420424912926) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306960629901) (lf 1099000916571226162) (lf 130306960629901) (lf 130306960629901)) (node (lf 1144045712696983758) (lf 9003074055346641010738) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 87420906365063) (lf 139651064365182) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864341) (lf 1135012670757371968) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406036) (lf 846754804666581004) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1711436586065690716)) (node (node (lf 954862087049461892) (lf 116561319559252) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1135012671898681516) (lf 927843784262795322) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 14832804045) (lf 855765297222058004) (lf 14832804045) (lf 14832804045)) (lf 3178789)) (node (node (lf 10773132748219717271556) (lf 7822338300747308433424) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15503794375) (lf 122608164110348) (lf 15503794375) (lf 15503794375)) (node (lf 108203214782563847118569510) (lf 1099008062188847212) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3539279)))) (node (node (node (node (lf 1597573) (lf 3195235) (lf 1597573) (lf 1597573)) (node (lf 1324114368224616482) (lf 9297915704756752678942) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 114912455598217) (lf 122606687879206) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 8707664933691781955620) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 918841536971112478) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877763674276) (lf 7822257249148155150376) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8781650092566125265038) (lf 7674476113383164837896) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1126034063570387122) (lf 8781695128555888640080) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 44533509398541) (lf 864793387331960867) (lf 44533509398541) (lf 44533509398541)) (node (lf 12013854871) (lf 7822257255745224917044) (lf 12013854871) (lf 12013854871)) (node (lf 1630359) (lf 1062952875548573708) (lf 1630359) (lf 1630359)) (lf 2089153)) (node (node (lf 253979) (lf 9371657637358869921808) (lf 253979) (lf 253979)) (node (lf 140200551866527) (lf 9298086860234290741312) (lf 140200551866527) (lf 140200551866527)) (node (lf 876647) (lf 1044925284241702948) (lf 876647) (lf 876647)) (lf 3309873))) (node (node (node (lf 4630683653) (lf 3178869) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 810734800788160542) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291179273090748661770) (lf 134155385176180) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8389501005) (lf 1062952877293404198) (lf 8389501005) (lf 8389501005))) (node (node (lf 5167521805) (lf 94569275613224) (lf 5167521805) (lf 5167521805)) (node (lf 130853293572238) (lf 9298086847040151207976) (lf 130853293572238) (lf 130853293572238)) (node (lf 5436448785) (lf 1098966279136378888) (lf 5436448785) (lf 5436448785)) (lf 16443416757)) (node (node (lf 720655664502898824) (lf 918841539252813888) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11585104751532957843482) (lf 9298077846437966217268) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 614427) (lf 87970862792724) (lf 614427) (lf 614427)) (lf 3293449)) (node (node (lf 156136825323532) (lf 1135001673762045968) (lf 156136825323532) (lf 156136825323532)) (node (lf 565315) (lf 9298113888429124780108) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 103366039699506) (lf 1597603) (lf 1597603)) (lf 3244351))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (node (lf 128104447402121) (lf 9298059819944828796958) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947084) (lf 122608164356138) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735147) (lf 1062963868517138480) (lf 8523735147) (lf 8523735147))) (node (node (lf 43431850270731) (lf 107215270019136) (lf 43431850270731) (lf 43431850270731)) (node (lf 16308986035) (lf 864793394579767354) (lf 16308986035) (lf 16308986035)) (node (lf 1745107) (lf 103363220275208) (lf 1745107) (lf 1745107)) (lf 16980599027)) (node (node (lf 5704425491) (lf 954875282128011340) (lf 5704425491) (lf 5704425491)) (node (lf 139101174472891) (lf 9298023806540972556346) (lf 139101174472891) (lf 139101174472891)) (node (lf 9224371956932425629850) (lf 846770198366470164) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3522841)) (node (node (lf 10805821584) (lf 9297996761853464100880) (lf 10805821584) (lf 10805821584)) (node (lf 117111478853765) (lf 122604673695752) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 130854501482606) (lf 16443613413) (lf 16443613413)) (lf 3375433))) (node (node (node (lf 4899086345) (lf 954852740864573456) (lf 4899086345) (lf 4899086345)) (node (lf 15772000427) (lf 900814494748966952) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132620) (lf 122608701374532) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449944145) (lf 129754989428792) (lf 7449944145) (lf 7449944145))) (node (node (lf 113810124972175) (lf 878304193998700596) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915996995733) (lf 1135017068803883080) (lf 103915996995733) (lf 103915996995733)) (node (lf 974937) (lf 8781316788803793485836) (lf 974937) (lf 974937)) (lf 16980484285)) (node (node (lf 188435) (lf 1144030866671910996) (lf 188435) (lf 188435)) (node (lf 69823350956063) (lf 9298113878533520130106) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826911) (lf 1062930883168108564) (lf 1826911) (lf 1826911)) (lf 3309861)) (node (node (lf 10773348927598900822020) (lf 7822347307946563190800) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486430125394151096454) (lf 122605076348942) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 846768000416923684) (lf 16040911047) (lf 16040911047)) (lf 3473749)))) (node (node (node (node (lf 1597579) (lf 3539303) (lf 1597579) (lf 1597579)) (node (lf 15503532199) (lf 864785697058848798) (lf 15503532199) (lf 15503532199)) (node (lf 128107132035209) (lf 14161281080) (lf 128107132035209) (lf 128107132035209)) (node (lf 7181262891) (lf 936838887815708708) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885902347) (lf 954849988058832926) (lf 2885902347) (lf 2885902347)) (node (lf 12819194023) (lf 7379562412976084877352) (lf 12819194023) (lf 12819194023)) (node (lf 53331750412365) (lf 720657313366704136) (lf 53331750412365) (lf 53331750412365)) (lf 68727329169461)) (node (node (lf 10035389090457605750792) (lf 927848738104918074) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11946737814) (lf 7379562419573154644020) (lf 11946737814) (lf 11946737814)) (node (lf 5973385289) (lf 103364831592462) (lf 5973385289) (lf 5973385289)) (lf 3187075)) (node (node (lf 3959676955) (lf 7527028265980833103888) (lf 3959676955) (lf 3959676955)) (node (lf 17114325151) (lf 1135012667535917120) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 936839992696242214) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424565))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 7379535385880762466334) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772278987) (lf 1004400584444756004) (lf 15772278987) (lf 15772278987)) (node (lf 130307900154029) (lf 1098971775351849002) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112711552835723) (lf 864783498371137576) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288670225) (lf 9371900844932887904296) (lf 3288670225) (lf 3288670225)) (node (lf 6510223377) (lf 7674584199774221926408) (lf 6510223377) (lf 6510223377)) (lf 8523800679)) (node (node (lf 936836693155233928) (lf 954868679756505152) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 103916399648939) (lf 9298086853637220974644) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810635) (lf 936836693356052500) (lf 1810635) (lf 1810635)) (lf 3244301)) (node (node (lf 10551960982613777399822) (lf 7527082309176361648144) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1663171) (lf 9372081008709192351820) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 104464342564920) (lf 7047258181) (lf 7047258181)) (lf 3408193))) (node (node (node (lf 11208302727) (lf 3539327) (lf 11208302727) (lf 11208302727)) (node (lf 1044928033423917192) (lf 7822347315643144585246) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886871749) (lf 1099000916034355242) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523735119) (lf 1071986461069115440) (lf 8523735119) (lf 8523735119))) (node (node (lf 43432789794827) (lf 116561320181844) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339638579237) (lf 102266124894266) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 1062952875280138248) (lf 1744981) (lf 1744981)) (lf 17114816747)) (node (node (lf 5704687637) (lf 112163273048140) (lf 5704687637) (lf 5704687637)) (node (lf 106115557138605) (lf 900822186498523194) (lf 106115557138605) (lf 106115557138605)) (node (lf 8389402717) (lf 103364025516052) (lf 8389402717) (lf 8389402717)) (lf 3473693)) (node (node (lf 303139) (lf 7822284257551779889168) (lf 303139) (lf 303139)) (node (lf 8412670172896167502018) (lf 950373879711924232) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 1071961175657136190) (lf 16443547813) (lf 16443547813)) (lf 3293515))) (node (node (node (lf 92918464454791) (lf 1135014318145765392) (lf 92918464454791) (lf 92918464454791)) (node (lf 8633913990596238000266) (lf 94569275064360) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 61028197556239) (lf 129757338894444) (lf 61028197556239) (lf 61028197556239)) (node (lf 7315726385) (lf 1062963868517138488) (lf 7315726385) (lf 7315726385))) (node (node (lf 13892706439) (lf 878307492533633076) (lf 13892706439) (lf 13892706439)) (node (lf 134702322573461) (lf 1144026467081896012) (lf 134702322573461) (lf 134702322573461)) (node (lf 974919) (lf 103364831576076) (lf 974919) (lf 974919)) (lf 2089087)) (node (node (lf 1237139) (lf 139651063988320) (lf 1237139) (lf 1237139)) (node (lf 1432213954964701214) (lf 9372080998813587701818) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 778271) (lf 1044938477575929876) (lf 778271) (lf 778271)) (lf 3227943)) (node (node (lf 125906229469349) (lf 9371900831738748370960) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259986953) (lf 1044957718626762766) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274569) (lf 765702100364902436) (lf 7047274569) (lf 7047274569)) (lf 3359067))))) (node (node (node (node (node (lf 155655) (lf 3408225) (lf 155655) (lf 155655)) (node (lf 6641602578041397330052) (lf 6641584558137745408030) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 99135754527527676485877768) (lf 122608164175892) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257865) (lf 936838887815643172) (lf 15638257865) (lf 15638257865))) (node (node (lf 756683911430455428) (lf 837756396002107422) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130304812884139) (lf 7527082322370501181480) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405666967755) (lf 1044957723055947856) (lf 131405666967755) (lf 131405666967755)) (node (lf 1657385143260282928) (lf 1062957276816310340) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 26939175854093) (lf 954870335466537012) (lf 26939175854093) (lf 26939175854093)) (node (lf 846776247694688404) (lf 1144030865128407124) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1827033) (lf 103363488645132) (lf 1827033) (lf 1827033)) (lf 14093884494345342271550)) (node (node (lf 3825377289) (lf 6641539514444890226704) (lf 3825377289) (lf 3825377289)) (node (lf 12953575583) (lf 9298059838636526469184) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600517712) (lf 9002947938064399990804) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244331))) (node (node (node (lf 872488965) (lf 3244397) (lf 872488965) (lf 872488965)) (node (lf 15503515783) (lf 1144008873956327454) (lf 15503515783) (lf 15503515783)) (node (lf 8560262138234951729288) (lf 14966816928) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846282987) (lf 1098981674178215972) (lf 16846282987) (lf 16846282987))) (node (node (lf 13624254603) (lf 107212987695134) (lf 13624254603) (lf 13624254603)) (node (lf 16040419471) (lf 9298023796645367906344) (lf 16040419471) (lf 16040419471)) (node (lf 6510223439) (lf 7674512142180183867400) (lf 6510223439) (lf 6510223439)) (lf 16443662549)) (node (node (lf 88520417992841) (lf 107214866743354) (lf 88520417992841) (lf 88520417992841)) (node (lf 3825639465) (lf 9298023803242437673012) (lf 3825639465) (lf 3825639465)) (node (lf 14564368585) (lf 1062952875682791438) (lf 14564368585) (lf 14564368585)) (lf 3293443)) (node (node (lf 12550627467) (lf 9371702673355143708688) (lf 12550627467) (lf 12550627467)) (node (lf 175926223028272) (lf 927851480844189768) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990887) (lf 10737877040) (lf 1990887) (lf 1990887)) (lf 3309881))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999397) (lf 9297996769550045495326) (lf 57728185999397) (lf 57728185999397)) (node (lf 42336231399437) (lf 1098994318561935396) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135037413930598604) (lf 127550328602672) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 774698310208405636) (lf 107213658783784) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11289920812058490978322) (lf 864790096044884020) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 114912791199944) (lf 74770549178376) (lf 114912791199944) (lf 114912791199944)) (lf 2056315)) (node (node (lf 10403094675) (lf 1135014321366990912) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029098) (lf 1144013269855109172) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826971) (lf 6567779561946705330196) (lf 1826971) (lf 1826971)) (lf 3293455)) (node (node (lf 8191075032088930599054) (lf 9371756716550672252944) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681079912863791333380) (lf 1144030862041153620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 130852622024760) (lf 7852564549) (lf 7852564549)) (lf 3547567))) (node (node (node (lf 11208417415) (lf 107213927612432) (lf 11208417415) (lf 11208417415)) (node (lf 1342104577679573002) (lf 9371900839435329765406) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 130306155323533) (lf 130856849883184) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 855787295239290930) (lf 17114718439) (lf 17114718439))) (node (node (lf 87420906365067) (lf 138550008840227) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987412501) (lf 927847087897952320) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 8781587002582412951560) (lf 134704470204565) (lf 134704470204565)) (lf 14020088513050675347548)) (node (node (lf 98966046916740) (lf 1135020368882270286) (lf 98966046916740) (lf 98966046916740)) (node (lf 1135012671898730676) (lf 9298077849736501100602) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 8389369933) (lf 8707664924895688933396) (lf 8389369933) (lf 8389369933)) (lf 3473695)) (node (node (lf 1368227) (lf 900799096754339856) (lf 1368227) (lf 1368227)) (node (lf 5302198343) (lf 950340894631034892) (lf 5302198343) (lf 5302198343)) (node (lf 7047274567) (lf 1062977066146562152) (lf 7047274567) (lf 7047274567)) (lf 3359055)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 7600815249972386922526) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455614601) (lf 1062972117538930708) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638012073) (lf 846774597486788644) (lf 15638012073) (lf 15638012073))) (node (node (lf 900812294115631238) (lf 864780749256523806) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 130303739076749) (lf 7084387486198430908456) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 1099008066416705644) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852679219) (lf 1062977068025610344) (lf 7852679219) (lf 7852679219))) (node (node (lf 44533509398543) (lf 107214464090164) (lf 44533509398543) (lf 44533509398543)) (node (lf 1098981675319459988) (lf 7084387492795500675124) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1728663) (lf 103363488710668) (lf 1728663) (lf 1728663)) (lf 1148555359906676926)) (node (node (lf 1261056277933637640) (lf 7822131135164449013776) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 17114325179) (lf 9298077853035035983936) (lf 17114325179) (lf 17114325179)) (node (lf 843877) (lf 90170691354660) (lf 843877) (lf 843877)) (lf 3178801))) (node (node (node (lf 2483134469) (lf 3457393) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 7527082316872943042590) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302231115) (lf 127558315409512) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 1044926379994775590) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 1144003926154002462) (lf 1155085) (lf 1155085)) (node (lf 16040583311) (lf 9371864816135868874792) (lf 16040583311) (lf 16040583311)) (node (lf 5436448841) (lf 103364831543304) (lf 5436448841) (lf 5436448841)) (lf 16980549813)) (node (node (lf 114908697043081) (lf 1144021520219095098) (lf 114908697043081) (lf 114908697043081)) (node (lf 34638576115755) (lf 900818887963639860) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007709) (lf 765699907515662356) (lf 1007709) (lf 1007709)) (lf 3178761)) (node (node (lf 156136825372692) (lf 918828891647868944) (lf 156136825372692) (lf 156136825372692)) (node (lf 12953559201) (lf 7822347340931912024140) (lf 12953559201) (lf 12953559201)) (node (lf 1925283) (lf 129753110380592) (lf 1925283) (lf 1925283)) (lf 3506491))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (node (lf 57728185999369) (lf 864777996316704798) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114947140) (lf 122608164323366) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298226494919463764140) (lf 129754989428784) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918828891648401540) (lf 102266124582947) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102816485367955) (lf 98967590010932) (lf 102816485367955) (lf 102816485367955)) (node (lf 696403) (lf 801715504221143048) (lf 696403) (lf 696403)) (lf 8389615675)) (node (node (lf 7748434236364146507923) (lf 1135017070347386952) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 7600923351756606799930) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056395) (lf 9002749779680795328532) (lf 2056395) (lf 2056395)) (lf 3408153)) (node (node (lf 8191210140077751713934) (lf 7600896307069098344464) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125907840344261) (lf 116009215262728) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 114361827065936) (lf 16443580645) (lf 16443580645)) (lf 3260741))) (node (node (node (lf 4899020807) (lf 878307490117713936) (lf 4899020807) (lf 4899020807)) (node (lf 10994736881380117200906) (lf 810742502201393192) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8707854109071898132676) (lf 127558314950712) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976937) (lf 9003083062545895768114) (lf 7449976937) (lf 7449976937))) (node (node (lf 9731956871) (lf 837768490630152227) (lf 9731956871) (lf 9731956871)) (node (lf 64324987297813) (lf 1144019870012129344) (lf 64324987297813) (lf 64324987297813)) (node (lf 9002984002601856041108) (lf 720657313635139596) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1711436585663037532)) (node (node (lf 954862087049461892) (lf 1135023665269669972) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 9298086856935755857978) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 882786895388934164) (lf 16980353237) (lf 16980353237)) (lf 3195173)) (node (node (lf 10773348927599102173218) (lf 918813495263854608) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 13490512007) (lf 1044957718492545036) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 747687701318516772) (lf 16040927463) (lf 16040927463)) (lf 3375445)))) (node (node (node (node (lf 1204359) (lf 3228003) (lf 1204359) (lf 1204359)) (node (lf 10847144904496058220550) (lf 9371702681051725103134) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107668906181) (lf 122606956314666) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742795) (lf 8781451909986754379812) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885787659) (lf 927848736225869854) (lf 2885787659) (lf 2885787659)) (node (lf 1062944631225090188) (lf 837761896110571560) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8781650092016033906830) (lf 720654014831771656) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 8781713142954398154832) (lf 2007157) (lf 2007157))) (node (node (lf 44533509398537) (lf 878307492936286266) (lf 44533509398537) (lf 44533509398537)) (node (lf 12819161239) (lf 837768493180338228) (lf 12819161239) (lf 12819161239)) (node (lf 999917878626533526) (lf 8781587004781436207116) (lf 999917878626533526) (lf 999917878626533526)) (lf 2072769)) (node (node (lf 221203) (lf 774711504548462608) (lf 221203) (lf 221203)) (node (lf 1564831) (lf 954868680561950784) (lf 1564831) (lf 1564831)) (node (lf 942183) (lf 1062939682751217700) (lf 942183) (lf 942183)) (lf 3162419))) (node (node (node (lf 4630814725) (lf 3228021) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128487) (lf 9297969747952281223198) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893214411) (lf 1004393987374891044) (lf 13893214411) (lf 13893214411)) (node (lf 13429788191944845590604) (lf 801734195918815274) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9887797105876965343236) (lf 94569274826792) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130854635782286) (lf 9371873823335123632168) (lf 130854635782286) (lf 130854635782286)) (node (lf 6510223433) (lf 738665108900970504) (lf 6510223433) (lf 6510223433)) (lf 139104664330421)) (node (node (lf 7674566190327676371080) (lf 927848738507571264) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11585104749883086422042) (lf 9371864822732938641460) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1007643) (lf 103364831641620) (lf 1007643) (lf 1007643)) (lf 3326217)) (node (node (lf 1302559) (lf 1144008873016803344) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 9371900864724097204300) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 936846589766008882) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277119))) (node (node (node (lf 2617368583) (lf 3408255) (lf 2617368583) (lf 2617368583)) (node (lf 128104447385737) (lf 7822338308443889827870) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114897932) (lf 1004410480452206634) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449960527) (lf 1071971067906097200) (lf 7449960527) (lf 7449960527))) (node (node (lf 17043571204103) (lf 112163273670732) (lf 17043571204103) (lf 17043571204103)) (node (lf 16308920467) (lf 900822191598796858) (lf 16308920467) (lf 16308920467)) (node (lf 1728707) (lf 936823494652919816) (lf 1728707) (lf 1728707)) (lf 16980599019)) (node (node (lf 172037) (lf 954875276826345539) (lf 172037) (lf 172037)) (node (lf 103916399665325) (lf 9371810782835944980538) (lf 103916399665325) (lf 103916399665325)) (node (lf 1810525) (lf 9002776801278559600660) (lf 1810525) (lf 1810525)) (lf 3375389)) (node (node (lf 12886220958) (lf 9371783738148436525072) (lf 12886220958) (lf 12886220958)) (node (lf 125908377247941) (lf 122604673761288) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 134153036365940) (lf 15906676933) (lf 15906676933)) (lf 3408201))) (node (node (node (lf 40134926016521) (lf 954870333050617872) (lf 40134926016521) (lf 40134926016521)) (node (lf 129205167038635) (lf 918828893258481704) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854107422429315212) (lf 122609506680912) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449944113) (lf 130854501072952) (lf 7449944113) (lf 7449944113))) (node (node (lf 13892722831) (lf 864790088797028387) (lf 13892722831) (lf 13892722831)) (node (lf 134702859460787) (lf 954875282731991116) (lf 134702859460787) (lf 134702859460787)) (node (lf 729111) (lf 9002677717688710758412) (lf 729111) (lf 729111)) (lf 16980353213)) (node (node (lf 253975) (lf 138549404860512) (lf 253975) (lf 253975)) (node (lf 69823216705567) (lf 9371900854828492554298) (lf 69823216705567) (lf 69823216705567)) (node (lf 794719) (lf 1071938082557067284) (lf 794719) (lf 794719)) (lf 3326245)) (node (node (lf 99517413531813) (lf 9298086833846011674640) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 122608164126734) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 7674593222366639472676) (lf 16040911015) (lf 16040911015)) (lf 3490133)))) (node (node (node (node (lf 1335443) (lf 3178857) (lf 1335443) (lf 1335443)) (node (lf 11342766215) (lf 918828892587393054) (lf 11342766215) (lf 11342766215)) (node (lf 128107668906121) (lf 14966587448) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 1044925280483213348) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033517067) (lf 954870333990141982) (lf 5033517067) (lf 5033517067)) (node (lf 11476983951) (lf 7527136365566029725736) (lf 11476983951) (lf 11476983951)) (node (lf 5436465229) (lf 666607514862911496) (lf 5436465229) (lf 5436465229)) (lf 13724936101522781798452)) (node (node (lf 10035389090457605734408) (lf 954865381221548067) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12752044182) (lf 7527136372163099492404) (lf 12752044182) (lf 12752044182)) (node (lf 729173) (lf 936836692953399310) (lf 729173) (lf 729173)) (lf 3195139)) (node (node (lf 10671579283) (lf 7600815242275805528080) (lf 10671579283) (lf 10671579283)) (node (lf 1581121) (lf 1144019866924875840) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 1062940782262845478) (lf 1925349) (lf 1925349)) (lf 3178809))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 31339370061861) (lf 7527109338470707314718) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893197963) (lf 122606552809508) (lf 13893197963) (lf 13893197963)) (node (lf 139104127590605) (lf 1062952877561839658) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95117487743109) (lf 878307491728326696) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362477585) (lf 1134999473396383784) (lf 4362477585) (lf 4362477585)) (node (lf 114912858317001) (lf 747672308692598792) (lf 114912858317001) (lf 114912858317001)) (lf 2007273)) (node (node (lf 936836693155217544) (lf 954870336271843392) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 103916399648923) (lf 954862083492184116) (lf 103916399648923) (lf 103916399648923)) (node (lf 2056413) (lf 1044923084413141012) (lf 2056413) (lf 2056413)) (lf 3293453)) (node (node (lf 10551960982613777367054) (lf 7600869285471334072336) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1613893) (lf 954876377143345230) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 107762877497400) (lf 7047258149) (lf 7047258149)) (lf 3440961))) (node (node (node (lf 13355786375) (lf 107212987195422) (lf 13355786375) (lf 13355786375)) (node (lf 127554691580040) (lf 927828391100006430) (lf 127554691580040) (lf 127554691580040)) (node (lf 130305886871693) (lf 14965735472) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438291535) (lf 103366038847538) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 43432789794823) (lf 11543511075) (lf 43432789794823) (lf 43432789794823)) (node (lf 31339638579221) (lf 1135009372222488634) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 7674701293364533772296) (lf 64327135043605) (lf 64327135043605)) (lf 17114816699)) (node (node (lf 5704425477) (lf 1135019269370642508) (lf 5704425477) (lf 5704425477)) (node (lf 139101174472885) (lf 9298059835337991585850) (lf 139101174472885) (lf 139101174472885)) (node (lf 794717) (lf 1071938082557001748) (lf 794717) (lf 794717)) (lf 3490077)) (node (node (lf 319523) (lf 864770299735310352) (lf 319523) (lf 319523)) (node (lf 8412634141899923931268) (lf 1004417075240370184) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 1044949473497514064) (lf 15369543845) (lf 15369543845)) (lf 3375437))) (node (node (node (lf 110510650499207) (lf 1144021517400522768) (lf 110510650499207) (lf 110510650499207)) (node (lf 103915460059301) (lf 1135001675372658728) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929465414) (lf 130856850522222) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315529777) (lf 1098992666072973368) (lf 7315529777) (lf 7315529777))) (node (node (lf 13892837519) (lf 918841538447507508) (lf 13892837519) (lf 13892837519)) (node (lf 103915996881045) (lf 954876382243618894) (lf 103915996881045) (lf 103915996881045)) (node (lf 581655) (lf 936836692819181580) (lf 581655) (lf 581655)) (lf 69826975227967)) (node (node (lf 10671546503) (lf 1144052854756982908) (lf 10671546503) (lf 10671546503)) (node (lf 12953575611) (lf 7527172407557188288576) (lf 12953575611) (lf 12953575611)) (node (lf 1827023) (lf 1062952876085444628) (lf 1827023) (lf 1827023)) (lf 3309863)) (node (node (lf 99517413499013) (lf 1134986279256850448) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120437257) (lf 1062972117136277518) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274537) (lf 9002776810074652622884) (lf 7047274537) (lf 7047274537)) (lf 3391835))))) (node (node (node (node (node (lf 548875) (lf 3440993) (lf 548875) (lf 548875)) (node (lf 8412526040113757855906) (lf 6862945487022662680606) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 99135754527527676485861384) (lf 950373880517230612) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257833) (lf 1044925280483147812) (lf 15638257833) (lf 15638257833))) (node (node (lf 900799099506311300) (lf 837759151492251678) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739125901) (lf 7822230227550390878248) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405666967695) (lf 1062972121565462608) (lf 131405666967695) (lf 131405666967695)) (node (lf 1657385142991847472) (lf 1071964476071067716) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 44531361898509) (lf 98962489376803) (lf 44531361898509) (lf 44531361898509)) (node (lf 1098981675319574692) (lf 138550008840288) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1777863) (lf 1062926485121531916) (lf 1777863) (lf 1777863)) (lf 17114816751)) (node (node (lf 1261038683465875464) (lf 6862900443329807499280) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12953575583) (lf 9371846814931498893376) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348696) (lf 9003074038853966594068) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3260715))) (node (node (node (lf 2483101701) (lf 3342701) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 6862999530218191224862) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769480) (lf 122608298491966) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 9002947946860493013028) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 1134993975837745182) (lf 11476787339) (lf 11476787339)) (node (lf 12819161231) (lf 9371810772940340330536) (lf 12819161231) (lf 12819161231)) (node (lf 53331750412305) (lf 9002677715489687502856) (lf 53331750412305) (lf 53331750412305)) (lf 16443662517)) (node (node (lf 114908697059465) (lf 1135009371618508858) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362543145) (lf 9371810779537410097204) (lf 4362543145) (lf 4362543145)) (node (lf 1777877) (lf 8707800029585975410702) (lf 1777877) (lf 1777877)) (lf 3326211)) (node (node (lf 837756402512576650) (lf 810742500590780432) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1441187619047669808) (lf 954873078608461896) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892547) (lf 12617777200) (lf 1892547) (lf 1892547)) (lf 3326265))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 57727112224777) (lf 9371783745845017919518) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710733) (lf 1099000915631702052) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135037413930598572) (lf 134148203675696) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 918813498284261508) (lf 1135014319756378152) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550840499) (lf 918833291573428276) (lf 12550840499) (lf 12550840499)) (node (lf 114912791199888) (lf 103363220209672) (lf 114912791199888) (lf 114912791199888)) (lf 8523849851)) (node (node (lf 12013707411) (lf 1144021520621748288) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029082) (lf 9372080995515052818484) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1728715) (lf 738671706507608084) (lf 1728715) (lf 1728715)) (lf 3457297)) (node (node (lf 8191210140627843104918) (lf 7084387473004291375120) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681115941660810297348) (lf 9372081013107238862932) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 134151156957240) (lf 7852564517) (lf 7852564517)) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 810737552788455440) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1342130966965346338) (lf 1134993975838244894) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 130306960629957) (lf 122607492333618) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911055) (lf 1098981675117740082) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956875) (lf 138550009159804) (lf 9731956875) (lf 9731956875)) (node (lf 31339638464533) (lf 954868685662224448) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 9002947931467330224136) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1711436586065756268)) (node (node (lf 116558232961156) (lf 1144027568137027662) (lf 116558232961156) (lf 116558232961156)) (node (lf 1135012671898730668) (lf 9371864826031473524794) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 761933) (lf 9002812830075578630164) (lf 761933) (lf 761933)) (lf 3490079)) (node (node (lf 1400995) (lf 9298059812248247402512) (lf 1400995) (lf 1400995)) (node (lf 6912860231) (lf 122606285062156) (lf 6912860231) (lf 6912860231)) (node (lf 7047274535) (lf 1099005863165591656) (lf 7047274535) (lf 7047274535)) (lf 3408207)))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 7822176178857304195102) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 122606553661476) (lf 128106595147913) (lf 128106595147913)) (node (lf 1049465172316979368) (lf 7010564478907416199204) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 900812294115631236) (lf 878307491057238046) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 130304812884109) (lf 7527109343968265453608) (lf 130304812884109) (lf 130304812884109)) (node (lf 8191291231262545068174) (lf 720652915320127496) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662515) (lf 1071986466303623276) (lf 16443662515) (lf 16443662515))) (node (node (lf 26939175837705) (lf 1135014320561684532) (lf 26939175837705) (lf 26939175837705)) (node (lf 12819259559) (lf 7379535397975390371892) (lf 12819259559) (lf 12819259559)) (node (lf 1827015) (lf 1098955282677432332) (lf 1827015) (lf 1827015)) (lf 2089213)) (node (node (lf 1261056277933621256) (lf 711647912404434960) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12819325087) (lf 7822347334334842257472) (lf 12819325087) (lf 12819325087)) (node (lf 876645) (lf 103365100175396) (lf 876645) (lf 876645)) (lf 3211569))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241189) (lf 7600869293167915466782) (lf 57727112241189) (lf 57727112241189)) (node (lf 7181295691) (lf 129757338665068) (lf 7181295691) (lf 7181295691)) (node (lf 8389501035) (lf 103365233541158) (lf 8389501035) (lf 8389501035))) (node (node (lf 1140957195) (lf 1144021518340046878) (lf 1140957195) (lf 1140957195)) (node (lf 104465014505614) (lf 7822347321140702724136) (lf 104465014505614) (lf 104465014505614)) (node (lf 6510223437) (lf 936836692550746120) (lf 6510223437) (lf 6510223437)) (lf 16443547861)) (node (node (lf 114909770817677) (lf 900825489529700416) (lf 114909770817677) (lf 114909770817677)) (node (lf 67624193450027) (lf 7822338320538517733428) (lf 67624193450027) (lf 67624193450027)) (node (lf 761883) (lf 87970862727188) (lf 761883) (lf 761883)) (lf 3211529)) (node (node (lf 156136825372684) (lf 954857688666898448) (lf 156136825372684) (lf 156136825372684)) (node (lf 106115624304800) (lf 927853679867445324) (lf 106115624304800) (lf 106115624304800)) (node (lf 1990851) (lf 134151156957232) (lf 1990851) (lf 1990851)) (lf 3162431))) (node (node (node (lf 1006706695) (lf 3539325) (lf 1006706695) (lf 1006706695)) (node (lf 89464347790445215167578120) (lf 9298023791147809767454) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 100344237589254090412032012) (lf 1004417077253636134) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413527748780) (lf 130854501072944) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1171471) (lf 107214867365946) (lf 1171471) (lf 1171471)) (node (lf 133603213615283) (lf 1135006073687605300) (lf 133603213615283) (lf 133603213615283)) (node (lf 942163) (lf 7674647250169005228040) (lf 942163) (lf 942163)) (lf 8523833403)) (node (node (lf 1220629) (lf 1144024269602144328) (lf 1220629) (lf 1220629)) (node (lf 106115557187765) (lf 7822284280641524072506) (lf 106115557187765) (lf 106115557187765)) (node (lf 1663131) (lf 6567806583544469602324) (lf 1663131) (lf 1663131)) (lf 3424537)) (node (node (lf 106113677910161) (lf 7822257235954015617040) (lf 106113677910161) (lf 106113677910161)) (node (lf 112713432342661) (lf 122606285029384) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 127555966599272) (lf 15638241477) (lf 15638241477)) (lf 3293509))) (node (node (node (lf 4899020805) (lf 918841536031588368) (lf 4899020805) (lf 4899020805)) (node (lf 12550774955) (lf 837764099965665320) (lf 12550774955) (lf 12550774955)) (node (lf 8117504253868195217548) (lf 134155384815672) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976913) (lf 104466221613112) (lf 7449976913) (lf 7449976913))) (node (node (lf 113809185431687) (lf 837768497676632116) (lf 113809185431687) (lf 113809185431687)) (node (lf 11363716797751741415444) (lf 918844286689706056) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9003002017000365523092) (lf 6567707499954620760076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980598973)) (node (node (lf 116560313360516) (lf 1135023667417153620) (lf 116560313360516) (lf 116560313360516)) (node (lf 35738356244511) (lf 9371873833230728282170) (lf 35738356244511) (lf 35738356244511)) (node (lf 16980353229) (lf 936830091722686484) (lf 16980353229) (lf 16980353229)) (lf 3227941)) (node (node (lf 10773348921001831055364) (lf 9298077826646756917264) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15503843527) (lf 1071979316256817164) (lf 15503843527) (lf 15503843527)) (node (lf 15638257863) (lf 6567788577942053109796) (lf 15638257863) (lf 15638257863)) (lf 3391829)))) (node (node (node (node (lf 1597575) (lf 3260771) (lf 1597575) (lf 1597575)) (node (lf 10847144904496058220550) (lf 810742501530304542) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595131529) (lf 14161281072) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 9002812838871671652388) (lf 7315742763) (lf 7315742763))) (node (node (lf 1812062219) (lf 954849988058570782) (lf 1812062219) (lf 1812062219)) (node (lf 1062952877763674252) (lf 9297996775047603634216) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1712209) (lf 846754804398145544) (lf 1712209) (lf 1712209)) (node (lf 68727329415253) (lf 8781713156148537688168) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10035389073414974177288) (lf 900827140340645946) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12752142502) (lf 9297996781644673400884) (lf 12752142502) (lf 12752142502)) (node (lf 1777753) (lf 846758103335731214) (lf 1777753) (lf 1777753)) (lf 17047716032)) (node (node (lf 221195) (lf 6862945479326081286160) (lf 221195) (lf 221195)) (node (lf 2089151) (lf 9298113881832055013440) (lf 2089151) (lf 2089151)) (node (lf 843843) (lf 1098968479770247204) (lf 843843) (lf 843843)) (lf 3195187))) (node (node (node (lf 9463472261) (lf 3277173) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174537) (lf 9371756724247253647390) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772262603) (lf 122606552743972) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 9002812842170206535722) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 95117487743115) (lf 107213927809064) (lf 95117487743115) (lf 95117487743115)) (node (lf 130854635749518) (lf 954855486422417448) (lf 130854635749518) (lf 130854635749518)) (node (lf 53331750363153) (lf 738665109437841416) (lf 53331750363153) (lf 53331750363153)) (lf 9298262528114529304756)) (node (node (lf 936828446616682632) (lf 954868679756480547) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 94905178124557991190806554) (lf 7822347327737772490804) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608356753915930) (lf 855771900063236116) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3178765)) (node (node (lf 10551960965571011592206) (lf 6862999522521609830416) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1614019) (lf 1135019264605683788) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1098976176351641650) (lf 1876069) (lf 1876069)) (lf 3350935))) (node (node (node (lf 9597689991) (lf 3473791) (lf 9597689991) (lf 9597689991)) (node (lf 92919873962120) (lf 918821191845249054) (lf 92919873962120) (lf 92919873962120)) (node (lf 114912724082885) (lf 1004417077522071594) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735143) (lf 1062977062656868400) (lf 8523735143) (lf 8523735143))) (node (node (lf 43431850270727) (lf 113262785298510) (lf 43431850270727) (lf 43431850270727)) (node (lf 8929061900174174208146) (lf 918836590108311610) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1990867) (lf 1098953083654176776) (lf 1990867) (lf 1990867)) (lf 16980598971)) (node (node (lf 434197) (lf 954875284275494988) (lf 434197) (lf 434197)) (node (lf 139100906021045) (lf 7600959380553625829434) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510321749) (lf 801722100888240148) (lf 6510321749) (lf 6510321749)) (lf 3391773)) (node (node (lf 105563922088080) (lf 7379562399781945344016) (lf 105563922088080) (lf 105563922088080)) (node (lf 117111747289221) (lf 122608164077576) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 936853186835775550) (lf 15906676901) (lf 15906676901)) (lf 3424585))) (node (node (node (lf 4899282953) (lf 89619862126608) (lf 4899282953) (lf 4899282953)) (node (lf 12550758539) (lf 927836092513239080) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898083468) (lf 127558315638888) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449747505) (lf 134153036005432) (lf 7449747505) (lf 7449747505))) (node (node (lf 10671480971) (lf 864790095440904244) (lf 10671480971) (lf 10671480971)) (node (lf 99517816152213) (lf 112161729544268) (lf 99517816152213) (lf 99517816152213)) (node (lf 974931) (lf 87970325856268) (lf 974931) (lf 974931)) (lf 139104664527037)) (node (node (lf 188423) (lf 138551552344160) (lf 188423) (lf 188423)) (node (lf 1432179870104240158) (lf 1135009369001033786) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 778319) (lf 1098959680723943444) (lf 778319) (lf 778319)) (lf 3162407)) (node (node (lf 95119098552453) (lf 954842292282884112) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259987013) (lf 1004407180038225934) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 8560036937906308562980) (lf 15503777959) (lf 15503777959)) (lf 3539285)))) (node (node (node (node (lf 1597587) (lf 3211625) (lf 1597587) (lf 1597587)) (node (lf 15503532199) (lf 954857689606422558) (lf 15503532199) (lf 15503532199)) (node (lf 8560262142083443769540) (lf 12617777235) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846266603) (lf 1098968476816965668) (lf 16846266603) (lf 16846266603))) (node (node (lf 9597722763) (lf 86867861331998) (lf 9597722763) (lf 9597722763)) (node (lf 16040419495) (lf 7600923341861002149928) (lf 16040419495) (lf 16040419495)) (node (lf 44535523155985) (lf 6567707497755597504520) (lf 44535523155985) (lf 44535523155985)) (lf 13724904574675183108148)) (node (node (lf 79724190736521) (lf 954865386523361338) (lf 79724190736521) (lf 79724190736521)) (node (lf 104465551376534) (lf 7600923348458071916596) (lf 104465551376534) (lf 104465551376534)) (node (lf 6510288969) (lf 6567779558648170446862) (lf 6510288969) (lf 6510288969)) (lf 3219847)) (node (node (lf 10671579275) (lf 7822176171160722800656) (lf 10671579275) (lf 10671579275)) (node (lf 35738356228145) (lf 9372081002112122585152) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990885) (lf 1071947981517602854) (lf 1990885) (lf 1990885)) (lf 3211577))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 26940786647049) (lf 7600896314765679738910) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634004080183119200394) (lf 122608164306980) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127590573) (lf 97860293378096) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112709673787525) (lf 900827139132686376) (lf 112709673787525) (lf 112709673787525)) (node (lf 1369129474381381648) (lf 1144006672785342504) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 114912858316945) (lf 846767998537875464) (lf 114912858316945) (lf 114912858316945)) (lf 2007257)) (node (node (lf 1204243) (lf 105564055797824) (lf 1204243) (lf 1204243)) (node (lf 138001394393267) (lf 9298113875234985246772) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810587) (lf 1062937482922655764) (lf 1810587) (lf 1810587)) (lf 3326221)) (node (node (lf 88521357615255) (lf 7822230214356251344912) (lf 88521357615255) (lf 88521357615255)) (node (lf 46734412161093) (lf 1135020364117311566) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 114359947362360) (lf 7852630117) (lf 7852630117)) (lf 3473729))) (node (node (node (lf 10134610055) (lf 107214866432035) (lf 10134610055) (lf 10134610055)) (node (lf 127554691563656) (lf 9298086841542593069086) (lf 127554691563656) (lf 127554691563656)) (node (lf 130306155323589) (lf 14966816816) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773485263) (lf 882803388063350834) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9961376916589078724614) (lf 11544060000) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 64325255864371) (lf 1144016571477246010) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762089264516544363790356) (lf 7674728314962298044424) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16846315707)) (node (node (lf 5704687637) (lf 1144026468625399884) (lf 5704687637) (lf 5704687637)) (node (lf 139101174472877) (lf 9371846811632964010042) (lf 139101174472877) (lf 139101174472877)) (node (lf 6241820749) (lf 1098959680723877908) (lf 6241820749) (lf 6241820749)) (lf 3522845)) (node (node (lf 352291) (lf 9298023783451228373008) (lf 352291) (lf 352291)) (node (lf 8412670170696942895236) (lf 1062972116733624328) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 1062963872007028816) (lf 1892455) (lf 1892455)) (lf 3391821))) (node (node (node (lf 92918464454789) (lf 878294296917508126) (lf 92918464454789) (lf 92918464454789)) (node (lf 95119232770189) (lf 1144008874627416104) (lf 95119232770189) (lf 95119232770189)) (node (lf 100948774286038799349235726) (lf 134155385405556) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7047094321) (lf 1099008059235991608) (lf 7047094321) (lf 7047094321))) (node (node (lf 7600770206283894702214) (lf 927848737702264884) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134702859460773) (lf 1135020367338766414) (lf 134702859460773) (lf 134702859460773)) (node (lf 974871) (lf 1062937482385784844) (lf 974871) (lf 974871)) (lf 14093884496544902529118)) (node (node (lf 1302679) (lf 1144052856904466556) (lf 1302679) (lf 1302679)) (node (lf 12953575611) (lf 7600959383852160712768) (lf 12953575611) (lf 12953575611)) (node (lf 2089183) (lf 1098981673104474132) (lf 2089183) (lf 2089183)) (lf 3424553)) (node (node (lf 125906229502117) (lf 1143993478645809168) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 122606285127700) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258185) (lf 801730896981262372) (lf 7047258185) (lf 7047258185)) (lf 3473755))))))
set_option maxRecDepth 524288 in
private def p30705 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x78477f8cc1058a1e5c38f87791e0a084a77fccd5199203141cf829b19b903160628cdd1e1e332477f80a3014e324c09b8c99020a0e0c4d54eff818a33741518f311d450316062871b0eee081c1138f171dfd03163c68f2f040e3c740fd8f0f1992078c06288d31e62338c751867b0c52338413d85ed0b6a0b3c128836d062d3cc61038f1d03f63c3c0f1862304f6191c1ab8cd89e5f081c1138cc90146029c6498c991e57041415f40c59e561e341038f1d03f23c3c1138cc9057e3a8c08082a5018a32640828c929e57081c78e81fb1e1e078c311827b1e5e191a78ecf0f19aa081466481e31e56174410680411e5a0a941508cdd073e2b1475186230c8e3c74797c35319b13cb664982051992326409b8105134d3cae1038f298432097278fc71d00113c76006827a9e0b17a47824f1783ba084c10885e900aa33941528c9887c30edc23483e09e130ecc2e284dd07911d4e0f1804505fa0832233c52509d5116e233845b0aa5081e1038cd88e571cac3a94f0585463392781c54d08e53be63cc883b0f09018e0318514906f0edc1f047cd8bda183a3cac7cd0c9f20a441b426b85523372103c26b19ce33240f18bdb040e0bf46528cd50c9e010414482091dbe174466f8ce109ba092c7758a788c9f324c3278edf19be09ac67385c5040e0bf465284dd040a0bc4667868d1df2081c17e8ca505e2333c0a0826b19ce1a340f082050f293bf60a0868d03c21f1c77bc71b0f2b1e54162464f840e0bf465282f1199e05041358ce70d1a0784102827d0516330c6718617012a09a43c287230f320b12103ccc9040e17442eb8f02840f09ac6738f2319be17141d981e3040e082c13e82890516008c0228cc31926338c65281df012a185c22584dd04d20f243c0883f0f8d17ce420878e84d7176c0f1826b1ded08162f982051e3d09ae7848f1c840b0b6413581e30c9e082c0228ca50082324c01185f31e46337c1d98efd0b8a336413e828b1986338c1028095089609a477289ac8c9f175c3274f0399c23b6633d8ce28be709ac16c81e3040e175c782426b9dfa09ac19582d903c63c0c66a85f3199e3b6467382eb1e2d3b660f18ed89e2f32940228147041a167c16b4f0399aa3c0c783cf0919c53c0e7838ccf05b23c0c67382eb1e2e3292781cf0319913c1e77e8f0f04d6330c66c8289192602541458ce3065a33746648f071986185c1138cc104d21e0c38f8779042608442f4805519ca3c9e1568c98904f1ca44134f0d907e1dda77ec1df19863c3c0f08ccf03be3c34661426b85b23bf40f1826b0bae3c24103426b85b23bf47918cdf0766078c6718f1d19ce16fc1028f051e1e330c327820b004601040228c93194a025422589ad1dca09aa327cce30c9e3322792cc9305123362791c1e3009217741054f218b7e0ecc017844b07921a6c31a4f0599c60b6466481e3040e193e2e88f04840b338c16c8cc903c6184c30b8ce519863c3c76f820519be01046498471054a112c3274efd9dfa333c66a82df0be63c7e66c8ce705163c766718cc90cf61af4670477b8e461dea78dc041041917ce16c81e305ba0b7c6528ce7008a176c106448b8772018c24585f307e53b6e76d8cc29e33185c1334621873e335230fc61f0c42154a77ecefd194a0b6478bc1471e2b01140b24f138eee20fc3c642258b6a008411280211e23060418e4efd9dfa330c7868f0f84fa3362786c2d903c63c342ce859f19b20cec16b801904f53c3616c81e3041a00340078edb05ae16a413d4f098516336277ecefd1e123352785cf0104ce324c30b828d19c53c2666482eb19b2339c1458ce31e073c0c783c2511e0b19ec6704f038d7a097277eccd505d63bf46734f01812a099277ec22705b2078c2ed868f041a004c01180410092324c66f809504ca1e043c1871b0e3e1de477e8eff8432330277ec3b3042616342ef85e9135a16d4672844b0c3a338a77dc8410f053b9e1968ee7199d3be638d88330d3d3bde10382ff19b13bd641f879c9de73b9439b4ef1876e01242ee83dc9ddf136c26e8cdf1ddb0edc02485dd07bd3bae29384ec9dd307741094ee785e23362772c83f0f013b8e3bc88410f2d001600282c488ef0c6c28486c288e311dc29d84708e7b200439e47cb90761f2a770c68f05ad3b7e0f180490bba082276ec83b0edd3b6e19d8cd89db3176c34782d7001e08324d6c7c702be0f2240ac723102a166a327cc93193204dc08289ac8c97192c2ce864e9daf077c02a82149dab214c3b04ed38a6611f2214c05108511f6641787d89d6f15f475b4415882a102428a4ed18dc21b7c2da4ecf9d560734766c19f004110a62f38216884710a428384228bb30edc27285d907c1189631386250aa53b2e4028ec9908e1fba763c7f1107a1d62762c55d03561614761c7571d83211c4024ebf885a113a75ec57f0a2913e627f84f90e013aee2be83e9086a12f42474eb98dae09bc1ac83489d6f0fa42494eb58afe1b7438682a506913ace36e869105ad3ac63b088530e953abe2bd819b0d9e06ec756c7010ece203442c434583320cc21a1c3450aa20d0a755c179033a073231bc6370c7a16d2754c6390c7e16d2753c1a1038d3a962ba85190aae161a751cce519c619c46644ea18aea12ec290858a9d3f15642ba84b11d3b14842c140a5814202942a94e9b83b607ba74cc03f018d) (ReplayFast.packedGroup 6 0x67c0e341ef806a07ba103c56b079613a20e8c5f70a2905b62d485ad02960b5a065c03f0195031613985b48147336406281410202028c664820719ba001465d8cd5047a0e7c147876b107e1ebc1bb81b5195e0eb40e840c5800a32ec06680c5199d0506664820719ba188466a8cc9019a333c0028cbb05b608f415f816d051d028e0028cbb199205040668ccf000a32ec2ec8cc9040e33740668ccf065a330c051829d1932084c64981050126001465d802d053e339466c876f10761cec05a8ea30cea1104311828519c2172c3244213840e33740668ccf065a330c051829f03ce0cac22e40a3840e33740668ccf065a330c66480051976076c6608229014632641528ce50bd2084c3bb883f0ed60bfc66a40a39992001465d8cc104520334667820719ba33641968cc30656076c0678055056e084431487770ef220fc420876b0e3a0a3c16180a3192600b404981ef0b220022051c1e701460a0c13d42ff819a333c0028cbb05b608ac147420785fe00141038cba85ff033466780051976076c17f8cc105360aa41538cc319ca32643a9878510761dbc2ec42ff819a333c0028cbb018a17cc661800519760a3c10a876b193220fc15682fe8be70a8c67285e91dd21ddc41f876b019a333c0028cbb0bb30314147c0051976076c0f581ed004600d4018802d0b86171c66f8ca51926338c67384690bb103361478cc1019a1e5c3ce876b107e1e043bb8cd5000a32ec664823d03b63c5c10982111986164c3cc428f851e337406687970f3a1dac41f8781000a32ec0ed829b05520a9c3c18cc288bb3a8c31180a3050e09ea147ccd519920e7c0668797000a32ec11e879d0eda21043cf832882db17cc3b640cd9db633640668cdd1992001465d8cd5073e0cac11e81db17b62f7419f833d02da1e743b5876d107e21043c0878f1e023c6415f8c9319c6040422e828f019105b666480051976335411e81db17b62f7416c82e705d23294673816d0f6a07bc3b5883f0f023c0478c82671926338c308845d051e1bdc2e9864c8f6b001465d8bdb17ba20723ceccd919aa001465d8cc9047a1e743e740cd86723362064c0c9001a03323c3c7b510521e1a41cc5290a2920762e485c319be338c023845b0bb11f3e0028cbb03b607b40f585c702da339a3cec0051976076c17a82f319ce32942e3803103e11e5e66a800519760b9c1748ca519ce0bee0f482fa8f07339464c87538c321ca210ac05503b61d4c10a858d0b2607b431a87288ea7076c3bb8779107e21043b5878303da163c39442fb828e0bec7704729813209a2391c5290e3f1834361471b8766112c1e446359dca1daa2f0c8010f9d11ae786876a88bb117423585528b73051c01f81648b33185c31a4595876613741e3416d800a32ec01180350062337c65284e5028e05b217fcce50bd21864771426b8a4a1452103ccc9028308f466a40c585b63352003c0470bb1001666c8207000e00141288ce119920a2c76c4007800a031466181e3000e185c30c8ce319ca175c0a0820d00820aac7964141800e164c66c82f10282333a102c7291071001e103800504a2338400385e119ca33240f1820505563cb4020820d0bae3b62102c207000a094467080070bc23394135820719aa031466181df044e0814664839f1dce099c1948ef50f01001e66c82ff05e2001c66742ff99aa33242cc8cdd073e33641028eff158905060628cc303be081417e82ff194a339c0a0868d1dee16522ccc005040e09446708cc9055219d46724007840e00141288ce1018a330c0ef82fd05fe3294673868d0b72165438d8781102209a4003859a8b2b081c002825119c216e41138205103a20cc301869f07ea3bba1b1c1a503460082131c37f068500160628cc11986077c103822704ba17440028263199e084c3bc871f0f061e5c66c8363018a330c0ef820503c61d4c6528141058a1664346826919ce025417f8f1b19250d8e0628cc30f3a3c3a131c207044e3354660826319ba0814664839f018a330c0ef8005042616543bb4263840e09742e881e304c60d8c66c82f1041a0ab40208f2c86c7098c10283630e463362771c1df0eee1e0410a8799800609a2391c2f107062b121b1c39d19b20bc419c83630de63a8a131c005018a330466181df040e089c1318213018a330c672861903be1de438f87830f3a09a2131c0c51986077c3cc8f0b1dc6098c3914ee3818a330c0ef87991e0d1ce642087388f33081c00280c51982330c11387830e3e1de476b8f268e47031466181df0e45001600280c519861e643cec0951e491e661038cc10bd233942c980c51986077c11382690f061c7c3bc821100aa32641568cdd018a330c0ef8207044e164c13487810e361e7466a82051e0a3322002ccc10bd233942c9820719aa031466181df044e08146648005008207e46498f2d012a0ab41348cdd0f020e7c2cac71b0f3a0ca2002c595040e09742e880c51982330c0ef8227040a078c1068cd905e21d4c6678ca5000a05040018ee28e4709a404c8f26800b03146608cc303be081c11382050b26165413487830f0a1c7c39187790f3200141084f0f818a330c0ef8f0784d2185c7834f05873e0ca277fc3ad195d3b8e1628ee304211c6638c8008818b081c1138205199233547878f1d03f603141cf8cd919ba1d4c17f82f1194a339c66781410d1a)) (q (ReplayFast.packedGroup 6 0x3c640dc4f4394e2023c53f857914f615747a18a0306e6064c77acef519491da63e287689ea70b1c7a8c38906313d0e53d855d14e2023c53f85790b0205fc7a18a6f0d9e0dc40cc8ca517b7200c42987a906620b045ed4f4f9b7237541748d8e9e9715742908ca503163d1e4038f0f907a1d3a422c847108a1baa53acf0f14e916462c881b8906b20ec41a4f43871e3a9a047c08f0e2629c2773cee70ec13bae36d86d90b69162626b86d90d25023e3b7870f14fa29ec2ba855b011e29d431984af0b12201442387570fbe211437586ed0a6a14c40d6844d029e0ef426e8a7907ef134c775408f8afe023c7a1876f14f61c3c53e855b011e0fdc7a38a03032629bc366836f1e76214c3b087a90fe20cc40b882c1072e0c627a3c575194a201442387571da63d2a787cf4914f13b4e2bf8ed287ef1c3c53e83f714f6156c2ba839d0afe145c293858703aa29e44028159108e1d5c0d6819914de3b4e36e83930e19023e3878a7d07ee29ec2ad8575011e0e742bf86511e1e1624401880510a6211c3f287571e8e141c76981d514ee12fc21a8f4d81e6123a7a3ca7b0aea1c3c53e855b1e1e162440288470eae1dbc7a38f4b94de06640d6814f1e92056453c4f4989a63d227a3c70b011e15fc7a38a03034205fc07881cc9e9315ac2754f4787ee0e747a2c1b503a93c3e53d84a51e1d3d0626984ea87ef1c3c53e8a7b0ab615d43b783f71e823a942c4858714f212bc25a851709a629d4539856b09cf0f2c2734f418afe3d045378f438dba0e443864f41900a211c4228a7d073a0cac36683670dd6374c3388da69e7f12fc21a846e9e77156c2ba87b91006210c1d285890cfa1baa6ebc42b08e90fde385865114f61c3c53e808f07ee3c3c2ad85750ede12942c48803100a202c4038853108e203441e87e50eae20c43eb8ed30d8617e434086870c660e7c53a8f3b1bad3cf605681ae9da7149c2948a7914e605641f28ed303590fde53e855b0aea0fdc1d487c10cd2203453b880b094a16221fbca7d0ca2156c2ba86610cd229dc2528dbf0b12200c402880b100e214c423880d107a1f943ab884510621f5c1fb86330cf629d479dc4c314e60f9428f840508fa120c0348533019e06bc79cc0ad02650fde6df8a7d1b861bac340864b0c8e175429884c31b7a11f41fb8a729e6f18cc3764f3589a6139a799c80d10153cc60cc81ac9e2f06b43a6c5d90e993af60c98175058606e2758ceb1031504660ba87f0811f26541ce857f0ede1c3c53e8a7b0ab60af42ba84bb0b12202c40687c11062023c08c870d0ca21a1c2fc86c3132a14a40468a7300e6076465441199e2e280c3878a7d132a0af453d84bb0aea156c2c4880b101a1f04047880f0f8a1d244028847108a15fc3b788b3116e14f42a486c50a9a154436d86d90dd618b43198a7502fe0c740e68221019e03f408c8ebd015a14a426484729d7b1b0c75e85f10b6a18241f9408f86da0e92046c08d0016023a78bc99502ea3c5c36e8a6f06de1fc43b088530f723c9615e83a49e2f05d44ca857b0afe29ec75084bb1006214c3b087e50fe23c94537836d1e2e1c340db86510cd214cc2408a769e5f1d844298f2d8f720e92793c5cb0c1d3c962bd87f1037a3c5c5374f1b8ca21a1a78cc4f50b0d3c5e2bf80d914ee0e44334870c9db719842da4e718d4a1abc3cfc6610cca16d23b7ca7b0ede155c2ad8eda8edf14842ba86950b0e20144058847101a1fbc42287c10ede29f435586ad14f229b4266815b09c11dbe3cf8a7f0afe1a5478c8eff14de0e4438686950f3e29fc78b8a711dfe29bc1c886bd0ede3c6c37683a90cf639c278ec6a70d6216d278dc32314da0b1c18b829f06853c6636286e89e2f1e7c3898a7e9e1f19a453b4f0b82b21c76266871c9e0f0b1c1a14f059b720e7c6d34eff8d9a1ba277bc2c7068d3bd640188530ec23bbe0ba81b8998315e46604ee790a6200a3bbc5790eed3b8e2c0838519ab05fc0e34cc18b0e200c42987778ec221443bb47798af21de23cfccd514de1b3c2bc86951dc61e7c53e8cc114f51e7e7718cd514de066434a879e9dc7158c2b48edb94f21aac53e479f8d561ab453c8a6d099a057c3cf4ed9833e03940e24ec18746339e405880d0f8133566738a0319aa29e434a87b49d47200c67fc85310a1339e53d8cd514f21a546708a6d19cb0e2c0bf8ce3858e0c62670c15f0f0133261c585811991337e4018ea499ab1aac53e8a7b0d8e15e434a8cd499bb088c66cc2790b6933562ad8cc0999305fc7534cc384460c7a660c6e9108a211c4028ca499770e0c18c476f8ede29e43558a7d0d661a541b585690e2629fc3638a7b0dd2211442388050af23296290858699331c0442888530f720e8a3bcc55b05fe1de442284f3108e20142c34c9382fe2f6e1ca8318903b211c42247f18af60dbc0cd81b88f9f21243c184e08f6b05642b184cd03261e7e37b851d09c11e7632580b30c6633fa3ccc4070f2f1fbc42387d48f0720f43f847818ac6133428c84e11d963a923bcc5790d8e0bfc3808845108e21523bbc1b909fe1c023b7ca7b0ecf14642b184cd0d2a3a9440288470fde0564270471d89c21bde3f8883d0eb206b2326c6e90b0e188676088448bef20343b345f39d8606b22ecc8470ead16461d1845d8ec2214c3dc42ff8d8e1ba2161c1ad0ec20a3e42987548427) (ReplayFast.packedGroup 6 0x3c5c0c3474f8af63bba1d0c5631ec50696387808f02820c9c0a0808f034a3e7c7bd8b090d9e0dc415c83a119321ef427f84f3107a1d3c4594f9f95b63dee2ba8f7a9ed7053c7a046d58daa1b4c2da4ec78a7e154437c47d7907a1f5a26fc4cd02b23cc476384de90a301dc19388509ecb3d1c0c347c5901e3cc43afc7c50ebd21462b18159030e1d34798480b90a615e442887008283050457446fd864a2b12233c807107a1f5c3a78f6a8283023c0d28ad302821c3c57641418a4215d47b08807107a1f5c3a781410a4e14a45738ae102b201dc25a86011ed505062ba8f611006214c428855d100a211c3ab8a7f158a1ab47d48a1b02fe201c41e874f0fae202c40688310ff61604367852103321b0c2fc8fad15c23eac1b6831d044205047c484a51ec905061b685f902fe1b3c0a081d913563e7c15d86fd0d0d05062fc858111a2234c08080f1039a3b3c2a5854f010214547a6840b15ca050432d86ff0d0e13fc12484669f5b148403b84b5080a0f8c27e85150312134c0ac8ae69f5716042bc87010e0613dc328865b0a6e2b9421580fd07d212527d4c55d1f4f1b3c0cc83751983330427a8a7389e629ca7d2c57f0ca20e5c3864dd78d0211f43168dd69e9b16041f484c11e993e862c08fa09f4703cc5724fa18736071a7cfc6cf0af2160438086ff06da196c7b281ca9f3b02fc0104f9b899a137a7ccc58106da03c40e545ef8a2a17bc3074f97835a3a8e2ec87ba94f7158c75a47c187ca1012275c56714f506963e08193011e0694751832702ea3e5c3b088530e961d5445985170a4614745788b0109a61aac2b684e715ee159c2754f97832615ec0dc83730e1e2c22459c8b303162c047cac14f1e87149c7a14ea3811e1f040d28ea30af61c3c7c98ad106ae1ab4163832702ea0c240a78f4a9f270dcc7c34ea38a420c842ae819302ea3a8a7c8c1e3060d3e3e2f78514834b1f042bd808f11a62ba4468855d02ea14846528f87100e0db441e874f08ce0c9456283570d5a063c16381a3034a0c641838309030233547c6c04502cd3e2e0af81ac9f1312bc25a84a515c62b8475d8ae49ee30c1c7b883088e3b057c38e4725801220043924f878aba064c77ac57b1de93e160ba818a89d715b40d6814f09d53e0e266814f09c13e0640288470eae06ba7b8c04504113bde0a780ad03551fd640687f48e931f143a447e590a61f920c7c6d706ae3bda0c3c18f09ea061a3e0c08f1ee20d5c7ac8a1b1442285c2ba855d06421f027bfc5350a5a06b27bec18b1ee73c3c3de4f4389a63d0a273c4d309cd081e2698206905b20bc4164f718e1e3dc2233c18b031a053c0ab815900ee2b145738ae109a615b435a84669ee33dcc7b88a249eb30e2c0bf8f589ee7023c2bc8f731ee228847bdc55d064e1f06652880b101a1f047bcc2b907513dde0c881ac9e871aac7a14f59834216047ac8ea69eeb14744594f7394363dc60d086d7071e3dbe1a48cab02fe0a7418e4f6d901620343e083a89ecb03f45724eb582b206b22c8c57b0b2111761b78175074611743f84ead8ad23a8e0ab87a30e9a062a673c38d03423ad46554cd986ea29ce2bc8a72993315e464c4cd582c605840104cab8b0205fc0d081cc94ff06643d14a7d8ada1be253dc0b3035529e621a8552916315d42ad86c7116129de3aa81ae94eb1d74406884c94e73ab40dc4a718a7a14fc1a34a6f829e06b2536c53f0a7233523fcc38d19c51eae42387aa8a03214c3fc8500874f339c1d347c38f8a1f0a3f4c82f0fd1280e0398caa932b01cc0c648b7829e1a5418448b5857a0ea2459c159031522c63808ea30b0d20a62c083931d4d1dbe768876e902f0b1c18445838a3e12d42c1477781e63aea3b7c389068e0d241698cd88bf712dc03980a2811f29ec7b28a71011e29fc2bc876f116622dc2ae871507560eb46528a7d100620143638853108e1d5c2fd8a0303261ddc1ba8a6f0f4629b4163831906860c24183817b030209dc02280208f47055c0d645fb8aba023c53f8579194a201c41e874f0fae201442387ef1006214c4288a710e2a29f436385211eca0e7445888b5039e265453a85270a523db453c8a73099a056403985ff0bf613840c781890d361a5c27f86ff0652194c3d1859b1052205a53ac55d011e29fc2bc8ca51006214c3f28a711eca0eb41d58a7514ee29ba53acf6514e2073c4ca855d011e29fc2bc8ca5100a211c3ab876f033206b40d7814f02b202cc53a4a778b0206840bf831d039a29dc14e854906913db67b28a71039e265429085270a5229e4539815900e612dc7b5c4051ecf13f40c44f6594f63d945018175032629c40478a7f0af215746528803100a214c42387610eae06e41b6837514de3d9c1d74f6980e606227b3c193069e06b40ab8a6c9ecb29ec2c08a71011e29fc2bc855d194a200c4028853108e1f943ab83851dc605fc0c8854b039606b40ac8a770a4e29e253bc0cf0b02023c53f85790a2a0f8c07880fd132a29dc25d865b09053d8e0ac8f30851f064c3638375035a0a3c3bb4f5f833a00827adc51f096e16127a1c56d09d529c67a181d514e23d6c5378199011e29fc2bc8f5f14f63d862ae8ca49ebf05fc0478a7f06e21b3c5ed4f5d85820c627adcf4303aa3d0c2c0817f071606847acc1cd1eaf03c40ec4f558ca20ad278cc7b90f82214c40687611016))) (q (q (ReplayFast.packedGroup 6 0x1bf637e8ae88a6f10ac21a853715ca1fa43abc65b08f91bf657381590a3a075437e80ad024220440cc8dd68dfb01a40ea846781e204da123c60d08450506390873a80bb01744d5814109762ba20a0c247011e01744d5807102822bac2b484670eae0aec654808d1e9626b2123c1d900bb32140a0808f08ce2bac2b4824715c201dc02e85230c023c7c1de86fd0c962b8c3198de5196230bc26985271dde1af4045803909d9321602e8247190a2b8237ec4970ad61bf47a5cae91e1e201c7844f1f892e101c3eb88071d3b16145744c85811e180424b814115d615a4233852715d207547848581100e1f5c787817f1f591bf62938f350dfa13a2429c6b3158901761238ae110a6091c0478ae100ee3a7423385270282321435e805d1e33022c01c803d09d90176269852700b2017428a8f0b8afe1c5a642c08f048e2b84300814115d6119c642856b15c6192c3198e90990b023c1238ae10c0201dc74e8c8508ce134c2938eef01163c0601c803d09d13bbe0c0805d0a293a7657080a310a712d4574440d87aa3cd2123c14115d615a423384d30a4e023c4298247092e130c571864b15d218cc7848c2f101220b47778069081a106c6d685151bca092c0b88e9c9ddf023c6588eef0bf21a241248dc29ddf32c40478de5049a370a123c853048d26b6293820709ce1bf60a786b30dfa061a123c46715d205045758569011e3d84402880710121f7c787882d048e3bbc2578f8915c6047c4d64eef95d63bbc571864b1dfb18cc6ef4eef80d2149c2b582071d5e053c6ee8187049636a2123cae90a4e091c25784a515c62b941e583e90841091e293808f195e211c12386bd1b7e139c1248ae30c661a22429c14115d615a4233852710a6125c26084c315ca2b8c574842d0c663c2440285d90fbe207422683bd0dd61bb47bf86951d9f053c2764ec58c5a1baa6ebccab15a5214e429812500fa02046eb4ebd82f60082757c5270d7a105c79a4dd78282234446981d50e2e0e6c0bf8812935b15ac1e584e708e211bc2e984370c8d214e57481d510a63e8c051485382822bac2b484670a4e023c57481d51f463d8440288090fbe20b442385f90d7a139c571864b0c663bbc73d484788463efc1de83cb1f7521062bb8dd6907f0ecc4d6483d8aee3f02147c569051d20ee2ba8f4a905f15ec75e48218ac63c2a40dc5751e31206616f8efc9027160476748118aea3b123d1c5690f4520361ba8eae8e5315d47ad41ef8b9207ba38dc1dd0e5110a62e0871a847708ec214480183be3c020ddc57b037508460ee82108b1715d42c542c583c20b12134c1df04d109960ef826484cf077c133426d83be09b21e2c3b307890f1e1d983c687930ecc1e441ed83b607b20f9c1db03e511fe2bb847e89c3133427047018af21c020dbc57b036d06f62bd81bc8e0715e438146ff8af21bfa241c577090511f62bb847c890315dc24041f183b607c20f5c1db03d51d76406875c8e4320ec390473190761cc23d0c83b0f411fee42087fa8fff210478f47c990821f223b6c8410ed91f8641787e08e8f20bc3a3477f907a1dfa3cdc83d0f351c9e42387268fbf211c3ef47db90a61f6a3d4c8530f511ede3db88208fa31edc3e84433900210ca3a2c8010e891cce40087328b3720fc2cd4719907e1c623d7c83f0f5d1d0641f87408bd7206c2f5459b9022166a3fec8190b351fee409859a8a6f1ffc29b47db8ff614da393c7fd0a6d10ce3ed843280131c9c00447218e42002266cc6cf033633627e4c5e7042f077410b45838aea160a0dcc57b03713c2629085858aea1612273c5250ad6139a382c5790e09084e2c08212806700cc784475383be1d4a770c1e91dc13ace0f48eb2841b078c106420b83c6082a1edc3b707b50f7e1db83de8d27135c349414d89b20532104c1e3041113be26984ee89d3134c27444ed89a613b221fc3bb087d0f761db83dc891f15f424743f387720fca13dc1e704f512462be8490891b15f424644938afa124a24ac57d09291c362bf870c999f033466742d783d20b5a0e5c581039507162c081c49d4f160475341c78b02071a0e4c581039132ae1c58caa9d57160475542478bf2091c2118edf1b2107362c081cc9f8f192c3198dc29f8b0b2c2da4fc387d614527e0c1b70a6611fa7dfc3e90982109a7dec4a51f1203d45724fa3894a3e8c7c44fbb95c62b943198fb9885a113274ec5210aea06347a38e9c9f6f00dc0424f998d9e1c040bf8f989f6b15f41f485149db717e42034ed985d60bb470c4d078b023b62652c40f0a2929de1c587ef82fe0c623e7c69b0f9d1d863b0885314ed1d5e0d28d07011d119e2338ae7099a0694575856911a2234c57485750a3205647da86050c12329440288470eae1fbc7d984e115a61a5434d8ed1158a0b1c38b857f071a162476d870c9f6b056428c85750a5213342b48ca5100a211c3f784e10d2a1b0a7d9c5691e61119e2338ae68e3b1a6c38e47e3909a20343f147cf899a15a43e74fb18fea2132233cae10a3606945758569011e2ba40ac80770c02161c25a84669f5f064c0d64fab8ba2183a7cfc6c70ad21ba27bdc5f90d8519362ba864c8f9f1ba40af87ce8f2f1e5c2004f618aea3d82683c9ab0576341a7b1c0e501d60082683c9ab15d62b8c32580c90c6602cc6834eef84921a2238ec5690e39161e2ba85869167) (ReplayFast.packedGroup 6 0x234c1028ae701e605c40ba8a1b199239ec6838ad301d63ecc53f8aeb158a33547a140f395d2091c1028ae703063a74402881d0bb2083402e83fb14361a2c57187a70fee3c7c29380f315d615b479a804707ba182c42940f39f662b4c0d086e3098a03cc0e483930e2d1fde5748f1f1e6d1e9e1068f431fb11a2e2ae868b0d2a1aac575871f9efe1ba2345c56b0a4e3cd423080f102650fee74e88031daa14841068193036e20440678f3887f318cc34242059d3a20142ae85d9041a08140ba8a1b19923f32102c05d0a42060c74e88071e1e2014764855d09c21a547cd872315c20efc57184bf15ca0f942e284cd0bb2200c3f28ed50aea08340c5850107f21a2c50d83fb15da196c1028483019e32121fdcae507ca0fec3878aea87f73ecc6428ad3019e3b4c328848287f3064c1fc80ad10210fe641e80cf0265091e0c1805d11a2234c0a7815902ae2b9c56285271e8614dc359853b0a7e15ac276824700f601fc0418127025a3bc4186830b06ce0cec16680ab0041091e0ac8ae715d23a7440387d7048e06142908f5a848f053c106815915ce3d0c29b856b15c63f1c575418387f2083469d824715ce2ba4290805d11a2234c2ae8e9d100a201c2ec8f0f030632bc0c4807b02e205d450d8cc91a0e2b4c66a8a7f1589060e574820d1fa6091c57383f91a763a7440387d710063b54293852100ba01a40c18fd714361c7c2b686ab1e6a0fec6f18047158a059416f81471b691c7e1068ae90a420fe47e981831d3a200c76a80691fae286c40285d91fb10fee29386b30e3e2b8479a83bd07f63dec20043fb95c21acc29383fb0fee37743058f4a829b0b240a643f980ba08347e98185029e32bc041807f048e2b9c2938f4315d614dc0ab856b158a2b8c35984ed07ba175477e424795d2091c0ac85570a4215d4106805d11a2234c65785851a7601ec03f8803100e33fc787818902e213fc0ba8a1b1992341c5698021028a3e640e3839915d9091e0ac8ae90aae133429085751fa6083402e80690306161440188051daa176476484e11f360ef42e2824715c20fe4280868b1fae286c7ec86e3040b01741138cc915a629fc34e8329040a1e9a7eccaeb1f6633245694fd7832620440db80ad019e04d27eac53308fd3b2e2c28ecb09c13f4e1068dbe9fa313bc778830c9f9f1c943fe4fcd9e622b4a7e5c66d08f93f062b48efe9f7f049403f88129f77086415b4fad84320c72788c21d1e213e8e0c985690be53e263198680908310b423e420d841a2ba21ffc5d90f4508364208131025208341ff855d0a423a740ea8805100e17643eb8f0f1eb639ec0c44f5b8a4e01740a781570a6e2b142b586b309da0ef479b8ae11de2101c2fc825e9d3b1574784484190822ba26ebc2c7062d21061ff8841041a148478481d5100a201c2ec87d71e1e375c0c480f11cf5375e1ff88411e12201c3eb8521041a149c02e814f02ae14dc562853b0ad61acc27683bd0e3e2b84778840306160f8c1f280cd15ca1cae092848e841b2ba41ff820d1bae04a40ea8e9d0aba3c244028ae3103a149c02e8f1f1e6e214c3058f5b1e8615b43954f5b8aba3c2440285d9190a2baa7a5cf351e82058c1ee4f378c1a214a78fc55d0d2a1aac79b8aea9cf7017427e8cab15a629fc7d98ac515d61acc2b687231cf62b8274ec3ff041a14842ae8f09100e1f5c40285d903aa04a42b584c3097e2b8457283e51cf7149c6558ad314fe2b143598f351bcb1b0c1de85f90801375e293814f02ae14dc7a18ac50aaa15ac3598ae909da3c241de88050fbe20745718aeb0c66211e22685310dd50836574852104191cae79a864b808e0f72106c05d07fe01a44208f09100a1f7c4238ae1041a07543258ae30e560f8c1fc83e515ca03cc2478137085602b4227472b80ba0ffc4208f09100a1f7c4238ae1101220b440387d70bb2075457185270e562b1435988530bf210041de8f350ada2bac7d9863315a61a043288ed30e2d214e29386c2908f149c306884715d61bf635586c28c97053c0c28f4315d62b8c32586331cf508361ff884100d2017437e8ae10a460832420c55d15d108365748069041905060a080b4841b01741ff81d51e12201c3eb88050bb215ac293872b158a1acc79a83bd04191cae53f8ad308cf03c4655420d8dfa2b843fb84010bf215ac293872b08ce3cd405f86b30d5e083412f47f787c60f9457280f3086a123a395c3d507ae1bf45708527080217e412f820d0d661b0a37ec3cb048d14de293814f02ae214c7a043ff95ce14742b188410a6e04c41ff8ae70ac6147402e84c3097e2ba45708ae51e120f9440387d7080a17e4794453787fe2b9c0ac85630a3a017429b8ae30dfa020c57083bf1f361fcc3fb87d90e563d9c20145378a6e2ba2658c219062d14de1ff8ae702b2158c28e84cd0aea3c240ea8805100e17647648f0f1f3606241de84fd01e232ac56981991f66204457580ad0ade1c3c2378aed0d9e14da1ffcae70ac614741ff88419d3a2b8c57381590ac6147402e88051d923e6c27083bf0d2a1c8c57046fd82b2158c28e805d0dfa3e6c76488051d391bf61de83bf048e2b821ffcae702b2158c28e86fd025204bc26184bf15d207545708ae51e120f94401880510121f942ec8ec9105a3e6c1de83ff190a2bac2b7870f15da196c4204c859f66375a4d6c5330359)) (q (ReplayFast.packedGroup 6 0x1e8a2fec071201d17ae3ed875486531f4400440a7814e0082107c05d0e2a083a127c385069e32ac1638317053a0d0a107c7a100ba0ca45818b01143e15a47b081cf1006201440389af0f5233fc2ec881d0efe12ec1c2817f06320c74160820f0bd62b640cc8fb30d9a29fc7e081af0dd60cd40aa80af0c6218bc3898b0504d208643c2808f1dba20d415d807103e61a7c12786b9201517ae3898cab160a033c06480fd15f90ca63d0877500ba0ca45108b07070a05fc18e820f06320b0447088dd02b2158c26687a515b606647d986cd10421d543ae875f0d2e1a643d4884d066a1bac319862f0e262c242bc87db013a0864134808f0f0a1e2440a84330bfa1aec32b83e70bd51e9638982c716122b34329c6c70f9d0ca602e81590ac63d8440288070bb23b243eb8f0f09c23e6c34a83b30b8a40d40e7838502fe0c6418e865311ca26cc25d88cd030e2b240c48add02e605dc0cc8a7f035602c405980af00121c943e887a5078a0ca43008f6695930b1c8088ace919b01c4039808f0e462bca329c05d1ec2201481a856302b23b242708f9b0b8a0ecc34a88071e1e17644018cff1f663f7c34b8ac9119a26a438990330d8e2b54329818895ab01c4039808f0e462b52564c38502fe0c643898cab058e033c4d38ad10976032407e8ac8a06b158c0ac8ec909c21a542ec8a231f663f7c50c8a170ff70df41a790128ca713fc45886ff0cae194c3fd87b106ed236614f870c8f43064c02e87a116062c047c38f61100a17643d18acb11b22b647d48713160923661b688d911b633761a78cdc8f4306d40e987750f4140c60ac8563204d1e860ac8563032601741d683ab0e2640c481a8f610f42201438e85d914fe2b7281acb07161240861478ada8f4305d40ac8563099a04040c9857b1ec220ec4018805100e3b542ec8ec91e1e06dc0d58f9b0312033c0568093004a01a409b90331f4e2b7436387db088a2b5c05a84c30e761e84810503396163ecc56f503180ba064c81588e311be2c1c38e8acd19bb0b1c809831706861ac43538cdc8f431e8403b8328a027404c16386c3062e0c2418380450ba20944104502f9f6640b67618f60a0570564814c5631ec220142ec8faea04f17cc7b050259e1e0622811c3bb0aa540867d38ad4a03f203c3a4811aa03b155c2c2501b8d363bfa80cc5f90d0d09de1be834f058e0d0c18b831904ee09e4111822102f6008478e8309008a0c1a80bc2191e220c5c1688020a02b0884010501184324042809c50906fa338a808c325011d063e0d0818ea01f08640474f8d858e063c1848307028a3e32806c18900d2095a805c66d0dfd071606c81c50901402613c8348a00f03640db500584a20c5a7f4c19b1fd11dd628e85211601198e3e887748cbf198c32f85b4a00717541ee5001832606e27ffc3f30a293ff621c84749ff73ebc7fccec30b0d3fde06c8d1c9feb1b743864ff387d212327f8c8050e3f176440e871e9fdf14c42294fed909a3ccc7844fd3885a1f6a79bc0d903753b6e1f288408957155c28c84ab077e091a345c68b09c12bb60e68aeb81ee03e40104ae99fa61be2573c6d706ae1be230ac6150fb52b96773858495c70b4c3494ae18c1616d250dc5dd106d26ae3f488088f3b126c42047978986108409b83cf0172008229bc65b0906120427e81c58a6606da079c3e9098d032667f87e50d8e196c37f84fb0905017602e8ae7019215b407989ab15d212ec74e8807100a148435585270a6e3cd41de81c515c6139c570807315c907160598f36819303cc4d58ae909762bac06481c515c201cc02e8ae70ad63a74402855d0a42149c3cb8edb077a3cd20e2cae91d3a01745738aed0a4a081c0a781c48f2f1a5440e85d915d215743cb871e81932bac07989ab15da2b8c064879c80bb0564574855d01e626ac25d8e9d100a17647bb8ae90a4205642ae80f3135612ec74e88051d92138434a88071e1e2bb402e8ae100e606240b8817514350176391805c9fc3153437c4a1b9fc2286a3ccc3bf0abe1e647cd4ae58fae3c3c5724feb8ca21bfa7f4c3750e9d3f9e02183dc9fcb3ec43724edb95d2161440386c30fae3b6a7f1c7d708053d9e203840509ba3d9a7f0c395038d3f7e2b0815b0d3613827eec6ab1e693f6e0bf839906313f660a784e89faf13f40c64fd38a9a11d21e8c5250d5e0f4479a4fcd815a11d27e3c3990e193ef622987e10eb53eb6306860b07b93e8e02b80869f33021c7c1c01502c93dee3f487649ed71b542a94f5f8d2a3e0a7adc5f908493cde2b385d90fbe06ac299844e9e3f10dc2da4efd872a3eb275ec2cb0d2539ee29886fe9bbb06840e64db58072021a683c01902c932163348490829b05ec0a64aed81e60762572c5271e861aac0a78f3503120ef4569c4fd0805189634a8f6a89131894244843e958b0fa424748d387ca11fa468c4370aa520f60c08ebc8fef05d40c981b68fe715742c381930f4f200c76a81b681e72ba47de80f28f2f0564573856b0a6d1a2e76488050b0d0fee1df8f9b089a1f843f942479f363b24106c8050b0908162af83bf0f2e3e6a0e2c8050bb23ecc5698cc91f46286a0c1c179004103ce57485210306083402e88d111a6091c74e88071e1e03cc034807b00fe049c0c4817102ea286c6838f5f038903ce57482470aba148474e88070fae20142ec820d11a2) (ReplayFast.packedGroup 6 0x131c080812f024601e40278bf0812331cc01a85c90c5a026c33b826708ca03042be858118ae2f7430c875304d22fe404890b284cf15f42c08677098a315c5ee86190ea609a45fc8091023f047c859409b98e60fd41e383c5099a157c2b98c530c321d4c13382690006027404d8a910cee114c3ee87db065e31c45fa82a7189911a6003804308d217541ee86350cea2f82003c2d903d6001c0f64be18baa010c23483dd180218642c0876b1dca09a404880c702020afc1ce867703aa30b4848841117b918d616c8675180218640138be10c6a07aa5f0c2d9004e07ac3b987330cea2f84600cc59082219dc62b4be187ea010c1348091000601e408080c69797075461240078b8e16f42e485b70046009c0188c7308d20f745e58007191642445f04bcb9796105c604458f83b61e443c68edd1dca07bc0f581ed0002009c01885b70b1e16f42e385c3181a0a1c1348c551802316c23484e5207d30366068c8897e71dac78682a105360a8c5f98c4918ca42b602a8a90843b087466a507780aa08427e4ca8d140e32061b98a98981b2f7c6068c8d1902139484e4f8180aa085a61fd0770ed5283604c8a0c956b0d6c8564aad8bda15f42bf861d0cd5283650690ad187d2a462f48216941b0d6c61f49a386aa0d224cec63b0b69266e02a8fc88133026413e827f17d520360c9855d03550d2e2be899d094a268204cd0af0b0202641ad81d481332fac1448c5f215e02641a5880d03ea0a345488a0d051215142a18581133603040eb8715032615744d186c71f4e33044cb836d0691266e2be8aad1336131c63a4aad825e04845fe867d17f12a462be857f156a269409780c102422a445564a0d8afa16045068981025e03040908a0b1523126c5fc480d8696026485781f50afa2ac44d0812f01820484555849d17f10d2e04c81f50afa3e041a5819b15220dd436781bb0ed2216c4068ab1203b196c381480d83360dd40dd8ed51006203427984bb0b152a460cd857d0afe2afc55a84a71522200c76a8175036d2a462bf8e9d157d233628c901c86970a240fa85450a8615fc466834b1531233614481f50a8a150c466834b152923360808289051a07d40fe81e30afa15142a18511119a0db41a48a911172129c18c831d05920884010809f0176131c5fc48cd8afa15142a188cd09fe06f476a8803216a0d2c54850b589e6129c2c548cd8afa42d454884a721762a5c2ad86c7119a3c2285dc5430a7242e635686f8a16b15142a1834a9f030a240fa85450a8616047c08a0706970b1c1a54f818b0207d4508857d141a129c2c08a11033215747c08f08813342d404c8289051a42bc85b839d2176040485c50bba15e16040e950b9a026185c63d50b78b02075285ac28918a542ce02b80fe933715f44d0899d0936266a858c0992027404c15f50af97ce0a2461250ad86c23c2a636c02d03d5310e6218c6d18ba090461e4c6385ce3892621cc4318c6091461b4c43847a092c62150ab805a3a6a809d01304d142a604a8268a0a30e1c82850a782ae0c9441d50a587ca128423f50a392ae254c0105051839e4142850c0fd195541fe01b811f20fd2e862578ba0974712742518ba29743129425a8ba0a13f18743224fdd8a4e15b47ee4f6b8ade3daa84ec4170b9e00f41ef509b8a521b0a84cc51f0942161284bc51f0b15216627884fd0b0a3b9c0dc4857894a196c42b86ff09e613ec2c289ab08f9215e42b88590fd23ccc23e84f10b0942562ae8ec10b0d424e30586c2a12300f42e7841707b9423e095813108dd42362b6856f106d422e01c808a9d97003400c81669cc7175c1044e178a323b2a6b3c749101d3586059811c841b17641064d45a05a29fa0d9c1b31ac2385c1758d449ac30ba41738d668367398c6b082ed1c1506a60d4852f0365422624090878a561612842c5590b09420e2ac84af0b094206021907f813e031a83ec69509cd0ca619483c6a0f7011402484e8a0f320b434250779dca099a83acacf0c662b1a839c26f068641b4838503da07a2012837cf3520de3d02838cf411e6a051c837c04702c941b629e853f069141ae1378292840f14941035069807e010c2744f6380f603b40994ecda0ba3d8c0e4d05d039607240be8ecca0cf039c0768020a0cb01fc03d8020a0c714842c3504f839e413a830c1a1039103be1f880ef091d417e7738f08a0bb06740bc81c68f031a6c3c0468b8aae1a2a82dc26f052d41660ba883aa0af20147b04487890e131a82ac42d0901414e13783429f97055c69a418382fa060a3abc4ad085a0f943ab43fb895a10b47e583faa0a303c40e4504f870e03c40e5504d86a240da3b0c0cf015a1d840db504b83261d3a823c633208d41260598567035d411e36686eaa08b18cc3755043887e154a820c6db0e193ac60ba8eb10e9d40fe0238836883310642058514a07b1f7c2295039a072375281dc3bf1f353ec67d882fea07336cc1718d8ea06f0dfc1378348a06b09bc148503384de0d2a13ac2750b69404e77d878ea01706642b481ae9f5f33a464a810f1a312bf625d8f0895ab15747d74ac9862e0bdc12b4a7182ae20ea472c199035d23861be834f058e29c246ecf1703112336405880282df01c40c3416982de003c0b44835896202cc40847a582b220ea3d0c0fd1d751dfe03888b28eeb26ac241465786fa404a318c84d0eba)))) (q (q (q (ReplayFast.packedGroup 6 0xc6a016c02d0a223d4a028c05b010900b6016839d03d9010e0208e62805b0244016839d05b214e4282809901960bc417a82f31e8242dc613830f17fe303c6098031008607c43b58f0d0422014402a8bcf023e2fc2021c5b70b92171c2e18c83191a010c1f040cb8132000c288900f06350266016839d0006150c2a085390a0a089c04c82fd06020bcc01f869306ce0cbc1338c4303ca0884111908b082e106c79a81670032007c065863708d90266113802d073a000c2c0836703aa026400185050d5a1b0c18585d10082082204cc09105e2309c6078c1d04560c3c6094091873a14442c0836d063a086404c832703aa3072016c02d06960f145f88be7184e0244153825a81230a8415682a7182a30c460986190bd242a4048878486970f141a5454583361d3a234c5d108d100b61e2802c88d3095401d8208878b0e7485b421585e60c62016c0cf042a04e4099839d184a3c2c3788c330de630bc2df86e317ce0b642be85410a721414361841b098a11d484e84db1e861a8417e864f181e1dc4016421597ce309460c8105000615fc2c08983136a26c40c983730aba3ea466089a90d8e0d5c4d94003842a14142a280030d860be42888cba800708541c1851100060c72112c42d0d8e215a001c4690006089c10a8ab50a8a07fc2f8860f0d7a0ebc0fe81e30a86143c28885810a0a088418c8ebd05920f1417b82250b1e0a5c55681d3056a039c0948021076e10822c7c50f0a0a163c21083b7106e02ec010458f8b0204bc0e944698006089c10a8ab50a8a07fc2f8860f0d7a0ebc0fe87150a86144429c805b1d5e0c6475e82c905ee0894042860f082e04ac0928469052e15ce84f82b48a8b085455a8003044e144429c8c43065e099c02d838306320b2435e830d0072022c757816684cf099c2a28c3704862f4a2a2c249047a2f42133cc5d187a08fc5ea408988360222112c1e304e609c413f8281044a0edc29c854108ea30145f58c7f18f6099c639425b84b63062235c271202911a62a08539018211bc23a841b1e4d0d2e60c839f18390cbe1978c5d186e08ac624432f865e30d411e8c4a865f08c41148c3c84cf137422590a283e7185c134402d805a07ca12dcc1304623072001c469156a000c056821504b60a440fa81ff03fa078c2a18545206e0e7462f8c7118a602541338101020a043c5fa8bd700ae0212133c5450a82404c197861104ce0d2a234cab5042a0eac612426781ce02aa12dc26704e2085455a800305b211a412d8c3718c22fcc636425b873a0b6423583ab04b511ae2be8581188231b43b6878f1e560afc5fb8101021e03fc02b8bd884b70ebc60782a105360a8c6368bf11826096c618446984ce2ad410a828118e20a8c1d58c19185e19c461843c58a72141417b82f91e81099e13882730a86151455a8215206e000c056826708d20f1414c446986da099c13981e70a221604282846b10fe11a2235c46b06da099c13981e70afe14442828375119211a2235c21506da2ad42a18545206e099c13981e70a22141445c846986320c7416582230b6a174c2e586c2878b079c0fe81ff06970db42888581078a11a443f834a88d30db42bf851106ea23241a543c586da144445c834b86320b241658224865f15fc2c08981134a0dd44cb426786da09c455a821503ea0ebc133857d0b020a7412b81252165099e0018ab503ea02b414c821904b22ab415b425b88d642b211dc21904ad086e10d8258842f156c7d34215956a07b62c08bca813315fc2c08fc90afe160404c8a0901370dd455340998afe16041b78371142902463bd8ee8809b3e1c003c36d0631000e55a8a0d01320b6462f8003000e009c0f5876b1e1a0134048829917de2ab404d8bec812302645068c5f0006001c16c802703d61dac786876d0f1e013414385430afe14e404882bf073a42e438b409182122fd41528c7c809b01a40ed8293052207b463e8aad04b6013430e8aad0afa15fc33585df012208ec33f8c4f08ca304c09784c6809b2ab4034857d0a1e141410a804d01820484091842718562e845d18ab0809b0d2c026421582020454026c5810afa027c07f804d0c3a15fc33585df042e313c232848683db07b463e40078006317c506809905b2001c1498291042a31f208fc57d0b02047a10ac215155a31da10acbd70afa16040f68267042a047e04f811e84cf15f4232812d098d085633f8c5717f2085462741ed8c3a15f42bf85f50cd5001e0018a0d05b2001c1438bef155a2fb42de81ed0ed63c3404dc09b053e2fa204dc5e7042e01541528be2800f000c0038c5e812331447c08bfa800f15f42bf8c7b18fa19ec314866b0bda31da001ca0d18be2fac0018287000e0244338809b17bd0246048867117bd02460968090813715f433886750122132420d8c88800f0a1c00380918cee19c4643400785b2009c0f587730e661784143800707ea024404d8101024601e4338804f17f9026e2be84c6812311040608461004e16040e98c2f1852170c1e240078afa099c06084c880070b645068c5f17d6163c04c8293000e1dac3b98f0d1dca1784399846918e6172401a80910136000c1fe8c7508ca099a001c57d0b020f14220826700060404084811517f2027c07f804d00c22a44627400380f219dc0018c570c3209a2133c57d0989026e034857d0a1e14141fa842108ca) (ReplayFast.packedGroup 6 0x1c3476a87e50ca20712868c4a71e1206f440143eb8c0a0fac20f480b8ca2314a382c80b0f7116de76a8cff0e061c1429a85b6a19f194485a50cd820e3c227a3cf470311432e36f86e106021b0a864c3bb076e11d2863c6c70dd51ff633490b487830ecc1e084890e4a196432a87fc8d3b166c34e503f896a40fa862c5271e912f5e2908bd6a17b31c485e4fd58c121b0a3fec6970d321ff20dec7e51daa03640de81bb09fa3f52861c3971f7a31da249c4c109252fa62608be898330e24833826f206a0a5c5ff8c18a18312944f950bf894a2cda055c4390155408e26a9022a17b3a942c584bb13f142ee25a84bb13ad42e623a8471086a132285bc55b05fd2f660f48bd89f4b17e47d250b581ea12fc21a84909fc3190c37c44e588e211cc2728fe0a1671b342ad8c71215f18843754a798afa29e2854c3d709d1425e06c8536838b425c0e250a583fe428e3208298838b129c0e2509981b2426284ec83d063942660e2909789fa120a845c1f704ad42263208474a10f19a47f9c435097a3fca830c7651daa1fa4401908708fd411e3b28ed50fd2200c8444c73894231cc84c5041905a3c6a7fcc55d1ff2203281fc4a516fd40ee39d80b4a06f033c5f84ffb8aba3fea661c389198540ce0ac84e0a053056456a50158c8603041b08c24a01f004400e81649fdf0d846154589a0e216227c6c3571f1913be7a084ef0a4a3bc27f2c3d709dd3e967d28680906f175441b4fa19f420e8a7f1c35920a53c4e1f6813284233c4c1084c8186de32027efc3e5212e200c3f2879c97e30e245f84fd18ade03043218c889f9f3af431b86f89f9309bc1574a6f94de3d027dec1e903ca0c7a7d0c7bb1e6f17647bf4c83858e320a797c6771b7d3be60fe82909deb0e246e44ee98ac63dd40ac8f16983b060460e449387d2124a076c07d030203b2773c1e903ce0d0a53ec6b514f93b6e0678bfe9d6f053c7d94eaf81de0d8a749c8050bb22b523f5c7eb0ed206da748ca750dd5398e63a8ab100fe2ad270bc69509d93536816900a96af12d42528b5699b3156c77a4bd78ab62f5a627c0b319f120ce5ae8c4f16c9166e2cd8832991b0b0419843e1897e0f82645c19b0b8d31661aa8c58991310d425f8472990f066c2c74c8387120d548294c7fa0d2031a0dccf2f03712e8e3198569016612cc0d7875b0ebe1f844278ba298fb126476d4c778f3e313263ac219072e0c7206dc0db1f9d31ce7f1880698e3156c2c34c6d84de2ffa632c66918990b161628ef904d1211e2b2884698c729d40d74c6184de0a5262fcea3075131761b783971b91316e0598fbd20913166137906c982b0e3460a4c5787123eea629c38d1fe90f6e2ea83da87bb3bc462983dc87f70b1c1fd4c558ca23fd2629c5d50525314610c8ac4989f0efc5b94c4d872e1c32625c6691f75312636386cd16a93106216855e956308645584c3789823ada61ac261052130ce6198b5106e62de2619c36f06ea2e72618c485098930be0208bf69437012450d4c2d808a082a19bc08304b907860ef81e1066d30ae0fa830c9853051c16b445583c6079c148445188a214ac22a4c278832132a612c1f505313076110831e868f051c1a34c198bae082a60ac6691fe9188e31186449827142418c4c0f81b211fa606c21918130c5c18e817b05ad30160ba900698030c4428a48d991b20c5a5ffc219055d2ff615d821915112fee24b813a8f37126c84242ef8f360bba5fcc62d052d2fde2ed820a97eb1a545f9c2c106112fc613782b484d715f41f4826a97df188477f4bed83fa0a621a0c30506820a4a235c383075d108e15b846b056903ce21280f308452fae0db80cf09292fa61f483e097cf19a4386854d092212541f484ca97c7427c820864497c308645644bdf84463baa5eecf410a4a3f425ecc1e306092f5e7c28f4720c52f56284832e97a705d466c4bd19ef611fa5e7c2b9011d2f2e36b903297471bac2968fee95c318cc0f84ac58712375a55ac219107a09c41574ab183ea095a556c3b909aa14521f6c0b7017a0082076c0ed04420fb2553c1e903ca0c6a1f6c3ed00cd157e266855f0e4d2a4645488ab004128561c79060941b03d42608ac4936b05fc1ca81ca892703d43348492934b127434249978abe40ea4c1c565208d1e6628d8798930312945d14821807202123eec5571c2d1eb61758c6288670ed4219477382fe3e820c7c38b031d07be28e8fde83b7076c0f74429805e10a2123c5190aae091a3b8c2cf0b111dae160833504c20a5c17882948ea7057c81445f78d8e0dcc66045c786621eb43d585f710aa171a135c4d304d5122625083e508f902a62a980a909111d3e38e85350f9d1bb60d085810dae15bc2a946e7885a4292350c6cf10ad193e290851d12d518d61bf83ae8c2323a431988d48bd3235c32d88ea8bcf3a4472886711d2517860d98d7705b635322efc0690265171e0cd85bd86ea1c042dbc4ff0371163e1ba8f368a73066415045058a4e13a2236ce9d1d8629fa21ec17f0639105e4af894f077e25ca1fdc35507f307d418343e181d210f4247420587ca159c29183bf02b23e6c10287ed0fca0fea1e2c5611fca13821a5c4b307f10cbe10c838906390c3e1aa826f03fe0a42180c60715c10a8628e882083e31b9c29686ec823f064c66040cb9e123b9c0dd40998a5a14d477a40918432)) (q (ReplayFast.packedGroup 6 0x53c892512783ea40d2819c56320653dce7b981868f8f02c4057c0af0e321f1c1e451258d66431288fc35b075d430604380a2a17b158c0ac81aa8bd715e42b184cd03320e8436785eaa10b05642ae85210f8a1612840ccd51e8117de0c985f6a02f1d542ec8cff100a1c04279858698c7318c17f4a7594ea06c2313c695216d10fe313843e9f6b03c450a4f8b83360dbc66c4f658a523ed279dc54f0a7e130c1e780bf08dd2ba62b7864315d13b6623090808607176c181834320da0be43478f230d6d3b5e2ed83028e3707a40f283168b273c347728ed70b261c6a760c5cb0c8939de1cd80fd0e1a15342a884950a26073272ecf650b0d38367608f609be7040c0c44d7b898e139c26440a18142031a67bc2db1cd527ee0f481e7069927e626b82d693ef1134336840093c733dc0818ca893b707940f382b287bf3e3c20a852707bd20e641c860e846f090c11b8df2935f26bc6b449bf937e0b7c1748e0c937f38641718e5c935f3b6473b499f8ac63e2a4c6c4a9202d21d62da8ed10d4e0b3c34948418fca33fc420887389f61bfa27cc9af09f2276c43a8873131a09dc4df498d89f2276c4d789e3131a33241d684f913b626bc38989fb1e7627e436389e3131a27dc2ae852118e2201440e86eb05fe055c1be817f063a0b640b48d69064a0ba46ad899f1a9219ec1288d7a9e7713e438a89da93c7055c4f188050bb22b544fb4c35815a30d24d7c9af13ed273e1c18cb0935f13e44ed89af0e2627ea310c621210926be27c89db135e1c544fc49af8ab613e44ed8f3b139e1b3c1c18fa7131a05fc18c81991ec2200c40287a90bb220740d786eb015a26bc316876a8b8f1b3c0cd83750b8d40be0ab902e9e7713e44ed89cf07063cec10c831d02fe1c4c4c689fb03361c544fb837519b227e279dc9bf133e0c9427c89db137e05a40ab8d69075a34ca5edc56921d527ce0ab9026868b1b341a2469f8342447a27cc4f90d3e1c3c4fd469f93ee0e7434f81d91f0e2634664817f17b6273a34fc69f13ee0dc44f989ce97b7278c40186cf0b7a06645ed898c93c71a7c83189f68d3f15744fb459b8646166c34f44f993c613e44fd49eb8d2a3e7a4f1c9f713f2156c85e89cf0d9a0e5c4d789e3100a203c40e87c3130627ac892898d02fe430479d89bea18321d4439817f072e430418c831d0cc2199416582c904420a7c88b85b4a24b200c76a819b06de1fc40b88f5ca1830e5c386817f22160c6418e80f90592088c14e91171dd5278e7848583218212bc4f186691fe627aa85ec9f70a4242f440285d9135e27dc1ce81d9190626fc0ab8ad519922632891cfc1029e0b0434a830a84b307d41808258a2430c8c2c848d191a216d288fc38f1d71268e13789a290930a5c17e829485df212412082ee9e773cec190c3211ef144761558caa9e7731d44cf44f993ee27e42ad86c709f2273c1b88fa7131a3cec0bf8cff03321c0427983951eba42f227cc9f713f2156c27c89f386e6263465590a1019e27cc860865b094a446e240880289f31b1c79d8ed519fe1c0c27c865b200227cc850898c8e4b1c943c45119858e0d32639c51f07ca31ca88bc1ff0c820a5488ac0bb01860082889c17f038d3d5e24d90851fa6200a0e3c1c71eae0732782cf051b91375669a8dd505d636e23cad0610e19165626e85950f2a1a7a888cdc9065a3682887c61704d911a61408468a21b363c6d382291b31041e0838cf6a21705fc3868551039944261b9882e932b148c4ca484581fa07644da47578c6615a43638757108a1f9a079d10901e6132a884c529099505160a281a6a1a70dfc86951078cb612023d3c1930f4e3c22882c5670ad22eda881c55d101a44062ec88051e1143c62b2903c8197064c065503d885a126c319903d1e1143b687690f0a1ff3b0c7d950fd909a3ccc46650fb807630b62e8820a841b1594059820d20150c0e1818c2ca1f3013c012810300f143de25381bc9ccf13d427e84049c4b399c71282db1ced3d7640187a91eba0cc2382c6c706e6064c0dc83a509fe1c12240c7e519fe120287ac56121bd1ade28286b6a1e7024c05a4e1d9c02387411a8df0a1e336246c6824b1b2543be6a382e51c3d43b68768241047a3702876cdab048a36927ffc1d11ffd43ae0ab882ea1d30d6482d50d386a20eba418c82b10621f947998f090b1614ac278847c9fa715dc2ac8fd2890705140b244818906120427d8e7a8fd7129c80b880321a61faa41fc5c1089620fa873c101217612e45c150e5832606e27b6c2bd1eda2bf2871c37306460e8a870c55d0b0d437e0ac882e97d705c42898beaa1bb3aec7f982ab055a0c7284cceeb18ed418630486051dd5411e32d8b54a02f1f9476a9098932f1d9482387e909e2120a3f5cf090b1614ac3f541bd8ab63c220ddc1bd100606ea206c6af0a4e103228dc51b132d3d9e1c4901690b3148c7b3483f805e20fa2fbc55b0bed081624e82048b1f0dd40cd80d9094e163c42c9060a1b710dc3154bef8ab62fbc63850d98d56139a86bc60d0849435617c90d18d1e1ada7f5c601023610140678f7b87c613ec7f58494981f156c85745bd833633fc76a86cf0b7914be1b9865b0b6d06ee06c84a721a2162c297852b09e206ec7bd8c0e8fd713d43f550d38a5e3c223f5c0d90fd61202860cf091d4a43020e2c0d9094e4344784836d1006) (ReplayFast.packedGroup 6 0x3892572cae52001387e1db8013003e006c00b889d1fba2a4270bc55d0ad2158c2174c8f8e2a21b24b3c6cd0ad2402c7d986eb0056025405a8ef303e525861b882c490a3126c7e988030379078642881e1042d24d60fa88c483c307841b781190ed2216c89e896112c60b16367901c83c324d40cc81e112c61b3c21785210cc63d842ae8323100a176479881af02a20b124b1c3b712e63f744bf42c5900633fc3d4819906e20cc419987030e02025430c86b9058910be1db896283c30ec41d085d9100a3d844bd86cf0aee0e843aa8563099a06643ed842f0bb21eec3ac878319fe1ea428e83710e06078438083a30cba1ae434ec3230d3924d64b389350d9a16040bf8cd5155a145c4b5897318e20dc41ca8f5c92cf1b341d087550bb233fc4028f6112f60dc480e49658cb63502428c85112ca1c3c4558935926a20147b088a4926b0edc2ec881d07423ecc7e08935113925961db836f12c244f47c3896392ee3f744b5496183360dbc66c81190ec620742ec83b707423ecc7e0896b126b053c460c69507ed21464608851074217644028ea50e1e25da428c8c10a3a0e842ec880519aa31c4294894b1c56214446248c199ce1c3c4b7896b0c9e31c440787c31c56230448dc3271ef123fe359816491af064c78b8f84912b14743e7421792c6148446b896518e220142ec8e1711fe387c4b08217112a33941d0891a842f323c4b38217126a3e4c4b14e1f991e259c10b893512c6387c7c988949c3f085c49a8e1711fe00b40bf8aad8a4e2ab270bcc8f12ce235c4b28217126a258c2908c71101e1f0c4028ec903de438c4b0889519cf149c66a48d7991e259c10b893512c63d847c98805112a176446b8f591235235e1db83a111ad323e4b18c8f19ce1c3c4b24ce7912a148463888050bb20edc0c98ad50f46053c0ac88ff12c2333e29386b309d9323e4b18c8f1236085c0d083932225323e2908c8f112a1c3c4b28c71100a176466a852707422582647c217126a25261b78f8691af3f744b048178b02068481145e1869e205a170c1b30bc20b741708e1e842f1c5410b47ef870a1fba438c25521f5085e46b8961042e23fc4b289630e2314643a74217991e246c43888950e22085c4b2471190e22254647891b11ae25842b1871112ce3e9c4b142178e26259c10b896290e333744388013002e05fc1c28cd5063214a416089631292021c03984b70992333a66ec1cf227d323e1a788d712c2004c00f816712c614740ac868b0d2a205a46bc3b71fba149c4b28c8f0d663cd427689630a7a14fc0a78f61100a17647d9891b209a235a647c3b71fba25942938c8e99ab16040bf8aac991f258c2ad88ff076e004c00f81651c2e2c1a3d9c7210f6522ce03b88b29617157423647878ada3cd2136c3790f0e09b2583cf6102ae3fc2581c5db21a92bfe2ad90fd20352be61ad830895bb04146474acf9f223dc2511c03b011526ce32d884091cf08ac72247f18d5244e234ed0331f36171434e47779956068462986dd19ce0a9488c836a8bfb2c1c1c5c38b144617f43bb8add0aba3e9c3898b0a8eef17f41c58a231ec220142ec88e911ce3374567865782ae2b522fec38b14463e1c0ba8f6110063b5402e8f930fe2453c5858add0ca219a48a58aff0cae1fac4d9438b8eee2b741c58cc902fe15742908ce5159e055c57c81cf063a17f48088e5c8bfb17f44d94af999ca2b3c02e836b0646339c7da477782fe16047b088050bb215741958a7f159e1ddc1b383a11e622c0c0a784d30d66149c2769125061a14543618af388123bc23bbc17f209e26cc2ae8f61100a176453f8acf1c56023c0388385063a08841ce880f0e9223a447387770576358408d8af9019e26d4409820f001a33548924777897612bc25284b513662be457f877715e5453e1b7837315ba314c5854df59bea3a7a66fc0b31d3e3b0c0d445b78b6e337a66ec37f19b945362c384f50fe13ed65858b070a420e747c9866314463d6456e4a719c56023a32bc6571f6a288c5388acf229a2c2c389805d18a22f3c6d2514d9f6a288c1b9863500b929c60ba8a708caf119c51181750cae29c4567465794464534585837300ba083c1a786b30cad453638981d4a2970c9c191808f18a22b3a86fc65b1082210a7b4c843130518d61a786349dfb056428d4e2b82fe3bf20adc32302b63e12702c5231ed137d676190488e4b1c941344cbd997a38141188df4997b08ac11e8e2a8e9b1d340c44cb7998a32f41148cb69f3309e41a64e99864634ca718c0391f3138a604f8e98848338c41208e28997f08dc65f479980ee05643cc4fe78ac6437a756c19302ea3ab2758c1931d6120662e78fe68853137440c8428a2930bac6d2433f87ea021a178c33f05e21a4416b4fff84423ffa8a3c7bd0fae3c3c7338994a28b2bac4095143864629c284acedf09d916de1b985b69ebb06647ae466386e242520edc66303b51fb63f6851aa2831dcc2a88fc6a27f03c44da513d8ac605641b7882e9e5b0dcc2de8f2ca237446c466513b832606e41d284ff0f721eec67f85d91efe1c0289cc6d31d7944de137905b02420ad273dce7b09113e6e0ac8f9aa26b40b479851338aba3cc2898c1cf1f69025e0498097217944be027817703111fb63f687e518f93b360788ecd20d23c0409947e38fc61baa896c1cf075d44ae8168ad4a253))) (q (q (ReplayFast.packedGroup 6 0x1b429b871510f514de03680a30a6e085c2f0886d10c6156c83188050bb2200c1c486e30a5e21f436e864718a517862ad806d014614dc10b85ab0b4e1c4c43e85e1100619ac4318013003e23fc0e9816718f9178610b84a51e11028e29b806d07761354376887b0a4231c44028ec919ca21a40f788ff09f1021e3d2806d0026005c04385e1042e129c71586a10992028a3d2c4890bc314dc03682170026007c47f81d302ce178444e815912ca1c3c54845e18a42129c70b858510063b540ba8193200d14de03680cd042e21ac1e089170a42122444580d902ea1fca244c52919a90f06066821707ea13241fa886b094e004c00b8073218101b60368537019a085c00985ab003e169c25284890782245c26188ff02ce248c0ac8d830e2619aa1e0c217019a14dc03684890aba3d8447f8803100a248c3f285d902b20f02244c65b0e2624b21e0c9ad091101b629b80cd0a42217c10b89151c2e23fc49181590bc2161c3d2868b10062014403832706461a543f285d91e1e22e447981890e46245c03683c11252405446743c182b21294123894b0a6606541e045e182ea222c66a8529122e128474e88050bb2200c67f87e502b2091c3ee817302ee13fc42f85e1125a1c3c494894b0a660f060cb83c08bc3196c73d45378bc2119c4fb82170b56169c47f891103aa064c7b08803100a3b543f285d9094a19ac4b9839d0a6e033c5f8820e9223004c4fb801f11fe059c2f08e17042e16ac2d38911092e3c243358803100a176457f8c7d8cb614bc6a0815902ae24f431a890495ff064c4b9c94b12e5244600989f7003e23fc0b382170b56169c33584a51a76378432d89108bc3119c4fb8013003e178447f889d02ce05644b2c8af042e16ac2d3866b12c9220e30087c08bc3119c0ea84670026007c2c788ff0a4222740b3874f02b21a2c44186950bc127de233870f13ee2a4654888aa95f30d548934a9191fe148444e874f1102320c44149f78e1e385c36e839118a623fc4fb8f611d86191a4fbd02b12dd23fe1db8013003e149c2b58f3511fe26aa323c193076e16ac2d08ad5035e053c05689ab13ee0b1c6418dd70c8e0a7c864853f069927de0ac87a3120926ae2b585049223055c548891087ff0ffc402494b8aba3ad2460d1410556072a45fc14f0d2a1b9a170c56d076e004c00f82e109d1217624f8ff68fdf0db488f47c7a05a0e82373c5691f661d7c4278efe85c30b8479a446da10626ac63e4429894a233440387d7100a1f7c2ab851f07ca10b41df89f71fbd0b8635a816484f7194437380cf03c30e64885411b80e61fbc2948930819b078413d80cd085211b417089450ab6046c10b84a71e12200c76a87c68fdf0edc1dc806900e6435c49847c798ea38ac0b8888f0336401a08dc217094e3c2440787490202004c00b8085117a01c405184c9057614a408d8cd501b2223a350c07300e222fa236c713019910a606681e10e262502170c70f019b085c13d82e10fde129c290858b100616f423684290b1e1c540808013002e33541c2817f0a520c6404388c10199163e38a88aa88db10a4350821704f61fbc253846d05c21b3c08083b70762006c00b855b1f4e163c07f81d310ba066478488051102176440e835b035e3ecc7e086eb1a36372c0ac81510b7e035c3e348db829e1a5457c458f8fde085c13d84a70b020b842368429070a05fc556858f0631033626480cc8b1f156c7848805103a176440187a90d9e06640d78fb30dd602b40ac862d0ed6236a214c21704f61fbc0f082e10b1e25142ad8fa70851163e3f781e10a4209ec10b82e1076e3f7449e85570b1e10a64478cd50a5210a449846a18fde085c13d82e10ab210b435048c180e625323f7c21704f60b843f781e104f611b466a89410202004c00f80170a4e14a44b58167010e252c0ac80731946326c1ad820e8fdf09ec10b88a51c8a321a236c21703c209ec170846d0026007c70b816519ce129c00f832b0b5e0b5c7848fa7100a207446088fb0fde220a460c3b715fe3bfc4608e7499cf24340cc87a30eaa1d6476a8783190e07bc4528ce712d511b60f0846d1197250438a897688db085c13d84a71196243c70b846c9197085c13d84a703c2385c465846d11f5232e25383b71fba39d478488051d9217642908e87033242f4819815909d602b4465869511fa0d7c5744e87894e11b273ac46d12090b864bd84a705c138960cd8c0485c306642ae8e2484f7085c13d8e1705c225ec0cc84a51c4b3a742368805122217640d68a91876e053c0ac8ccf12e50b863898a9083670b840d982df05c643ba548c27b03c2251c0f08941042e385c21489310a523d8440285d9103a2a44387894495230edc7d98fc1029e056434a84ed127910a61db84a108523a742368fdd0a4e201447d89450bb21acc75b427b83c2085c13d8e25111e16044a0817f19aa2ab42948931094210a6842893c84f73bcc71286fb042e004c2d5801f0b4e19ac13d886302fe33542c084a50cb62ab429484f902ce13240ac8d8284f733741c18e170d9e0cac1db80130b56007c00d80170332129432d8f6108da200c40288830f5212042ec881d019e0ad4130827b06b61c545488fb320161bac7e08e871cea10a419a4ef39c4a21e466e88a49d6f3adc2764e458ed2216c1624e259fd21da442d8217058b0dd416249bf937e) (ReplayFast.packedGroup 6 0x2b8a0a5c2f5067a052c77042398ad642a2117c6bd045308bc1148e1d046208e4703422f845e090411e82451c5908be6f88ded049637da114c229045e239a1e7ce691b0a0b7473e43c799ae329c16e8cd0878333c467a82df19dd0ec623984c9079e11d21c5ce9b0b1a3e021a9c7410e6d032e2ae80ca8697260c4b343418cd239da13dc093044b03740a041bb8eaa267a0aec563016205740d540db8aba2c1a066c1510e41006e0ac868a802f005c06680db12f61c4c4a0801b0026007c0dd890d03aa059410bc1571d3106ee0dd8924831b07546e840db802e006c45280db02ea064c37d80cd124a16ac2d3866b031a06dc3b185d90f4624340ddcc8311c506360678bf111c5036e00b88cb042e196c06d8017003622941b980cd124a0e2437d85ab0b4e19ac6ed40db803601b61ce81d48037005c03680cd124a006c04cc39d0449006e00b894101b6005c06689250e2625ec0368879042e0eec2d584d50b4e19ac254865b00360634059895b0dda23fc4bb896b0c9e1b1c3e7809880370d44389897b10f2004c1dd84d5003e006c06386ed11fe25dc4b581670c9e1b1c0ac87cf1b06243423184651aba205c1a082bb1269063600b8879042e12a4009801f1a2a131c47f896b02ce056467940db802e238a04ccce5121901b600b80cd08ce249200bc06d002e026406d818d08ce033410b892d0376122448b41bb8a42126c2ac858510061f9413d8fde831b085c03680170132036c066818d0cb6126c66a85291fbe245a0c6c01708ce026206dc0cd08ce246204cc06d019a085c2d585a70376026448c84a501b619ac4af865b1d3a200c24080cf17e2235206dc217094a033448c870f12ba06f440285d911aa064c64187a311f9026603680170376033410b8099031a036c387892881b718cc24d8559085a3c2481e88050fbe11340178713122a0d4c32886550cb2064c24d842d0ab23c2440287df089a20744018ed510be0ec462686c502ea214437281b7099e13442e280dd01b5063603680170132085c0dd87130e1e314c328834b0c66126c2ac83b707723c247ef88311006201c34286810fca3c3c2fc879d09fa13c41a989310a5210940348083031a092c45e43538c66126c4188681085a156478488050fbe11342dd903d005e200c3f2879d07ce13c440e85d90d0a3f7c2bb82b90c06207c3e483c70326157c38e8f7f03e21b242ca434b98a619441c88713093615644a28f091006203c3f287c30bfa415413780cf19062ffc4878321118d02662d585a70cd6085c0dd80cd06960f0404c849b0ab20edc1dc8f091fbe200c40285d9082e14bc496894f11d614a41a9863312fe0e2c4b144178936156478488030fca4154067891517e2017204cc5a10b56126c2ac842d076e18b432286490dc63f7420b88570132245449e9037223502661b98098882f126c1db83b9128e258c2148831129e1a14294846d0572109404188c8878316842d585a70cd6085c24d8559085a03341db83b90cb624b44a38f09100a20243ef882d078218b43228649089a3f7420b852908da107c212812717e111b62fc860d0d120ae446443c18e2e085c24d85591e1220142ec80cd0cb624b437189630bd20e2e87480ad032642f21a5c5ab0b4e19ac1a5838b078216ac2d087150c890f06066892d06fe16ac2d3866b0bd20d4489b90d2871716ac2d3866b0696168410b849b076e0ee438a8fdf0c8a25fc4a786330a520d4e74a88311bd21a040988f5a8697085c24d8559019a028c32d87151e12200c24080cf12522fc447441bb8b56169c10b889309361564066888b0376223c1a586510cd61c2c38783c11e1220c440186850fca220415c905504de3b6c43f434b8936314c45780a30cb6387c88d80cf17e222020ddc2170e2622bc051858e810f064c3d140858a3e11b200bc06d010a085c04384a7076e0ee4263838b03761b8c00b80d91126223c70f870f057a10a446688af1122202432d8529083e20b480c401783760e2c2638017003603fc10b8087094e16ac2d3870f0cd634a432d88af12be075c42e41bb8716131c00b801b01fe085c04384a7019a16ac2d0864506a61c5c1a58d27094e0f040dd87eb06da31521e0c8930c6622aa1a5c4a701b2224c455888f18a60af4328883106950e2e2638017003603fc10b8087094e03342d585a70e2a0d4c389866b0716036444988af014622aa1c5c5a10b5619142538d2717e218421a9c5a10b56191448c8929111603643198d26810b01b410b83c1010a068429b85b707161b5c0d0838106a63dba1c5c97f12ba10b42ac88570d8a41341c545e183b228522dbc06d044a021229bc0850782085c04384a7076e0ee4389870f1da6131c4a2895d0ca20af4290846d10621a1c4a685f90a52107a042c0cd076e004c1dc8017098e02121e0c0cd076e004c1dc8017098e14dc042c3c1122e14a4210841f0c1a021229bccc9098e156c10b8087094e004c2d5801b0b4e0764389866b018e14dc4af8f090cb6200c2408d15020a395229bc55b016640f2112c1d91991021e10b886f093616ac2d084c7010e21ec3228633014621f438981d91bbd028e2ac8224810f085c066886b076e3f7427c870f10fa323c32d85b710ca1a7c431406d842e0edc03680870146218c29b887b1fba13e42ab85190bc221b42528585100614bc387887c8bc3)) (q (ReplayFast.packedGroup 6 0x1de2050c18f171202843098cc914a9063e05090d315e902865d8855d01422e240c78b2f06462ec470685f7176a2ec42df8f6d09f1063e3098a550bee2ed40c7859a81430eb444184f90bee2ed438a8bb30d8e0df45d8855d12ae254c25d81bd100a176440e86eb0c5a2bd41378343052e0a4c16880ad008206bc05081930f4a2952441c71517662ec42ae85f7176a073c52a819320c620142ec881d0f462cbc1a782c7216e22dc56a46b980e239722ffc81d1dfd17de35c8a550bee17fa3bfc62d0ef31dac18446b9830e17fe3898b88830f2ec40c38f61101e1f0c1d482b911cd061e19388e6815f22d43df87470f7a3c3c15e8073110626540c3811d0efe17fc0b9817702aa02ba309cbb10bee3e4c5da45f78bee1c3c5d945f7976217dc5b08c530cd22eb425281bd100a176457a8c83010e2cba2fbcf8b1761166e5d98bb10b3617dc52a459b872a05fc2cd8b6108ce42846ee84f9175a033c25390f70192200a2cdc37112aa25442cd8bb08b7f0dc41b98b6108ce29522cdc6c70ab614843bc8c711162200c402880f0d721aec67f881d0f861c0c86383a30b7e184c2cd48e79c562aa2441c073228e0ea218ac3151ffd076e2918077110500d60ed803484c7079c0f4826291ab0a4404748cf808230b2465c13b006e04e2354c0170afa408a246c3b90776123400b42cf8dae0b3c35486929193004400e816717b1231e2bb8c40843f2b3c18481f9043e059c0bd831a8b6316c401082d50d2522be5668ad115863ea450b41c995d60722449c03f008206ca448c8911aa238ec1728e34912322446aa82dd1c6d224617582df1a9d22060ab912a90ff0dd47f3487d82ea429a437c2df187121a601c816490cb1a143aa485f8cca314a226c1750a42113242ec14f17e9214625d901f1d41212e7bd8404906f05fc460831c90631b5c40fc56f1fc1205e0228c290b3e082a3ffc2c718391f8e2b585271e691f76261864308e11f3e321856f21711f260ba8f610fe63fe4403810320491d0e2ad8983095e3fb236fc4b30c661b7a071c0e30ffe1d0a365c4af1f11185636586150dd5050636e834c80d706a40d68187004a065c0ca807100d605023e2c55d0f8a3a923d6c1690b160c1a3d3c7a70f5a390416d8e088f5b0ba416f8dfe8f4f391c70082e31c7d1e960bf839515d91c7e2b4871e8eff148c3eb8f0f1fae100a3b9c2f917ed042e085810d022a3252085cca90216346238ecc0b0892301a351c6a30d251c662b784728e13149c28a46ed8a521082372c55d220206a236fc5330a6a1f8c22946d183322e8a35bd06f02d101b6389806c8d0b1ea419a46479cde0eb46dd4621a22236ca308c62d0529002e0058f828bd3055c192877e8b930304239432d89760cb223dc4af0c42260a196c5691e121894402431f9dae1842036c06d063e1b4436e8365065a05a459081590d0a34d2196c31f00da2c8c2f485c903321ada18fc5e90b9206642b4806d0f460c7c3ac875f0f06213c0f7902f0d8a2e54206904517150c7e03685c90bd21b4436e836502ae0cb429e81990c8e1b7c34281990f461d5476a86d90db616d40ab85690dba15442a686c5183e308c69a87730fb630a45268bdb02ea06dc1b6879f0446374c18f847b17d62e4236fc5e9205e1722323c9410c8e148438e893c865b07a40f3900f1aa634d46b1832d03aa0e646bc46c9801a341a2e4c06d0dba17243898b0c8b9301b42f485c90e26064c36e87a30bb220147b08b508d6f149c350c62520ad172603686dd0e26172451c468ba15e1612342c55103aa0e6488943df87be183a32cc5cf0b9a3cd22f4c5e900da1b4436e86590aba1c4c6a28b528cb31c4c03686d11735193e2ae8d448bd31b4403687131649176e2ae872880db176c1b6806d0da21b741ce83650db2302432781d51b7208642f4836f064e28122f4c3271501176e36886dd073a0d943848dc90e120e742a8911303a901b636886dd073a0d9403686d90d0a07a47598c29003e052436c86db0dba15242bf87090bd230246bc82eb05ce3a0c71086bf0bb61962342c6d10dba0e741b2806d0e1217a473282dd05b635e4710804502ca050c18c465983a216d2036c39d00da1b4436e83650cab0c8c6dc406d80da193e1b68551073a444a324c569033229d47e04631833218c47e04647803e004c1db81650a0918962b486c50a7a176440e81ad0c4a1ba2308cf230bb61ada2f4c7091cdd17260bf83990aa2071a2cac5d70ba616522cbc17f01e20732285c4d913f1109e1b58f5306cd08d611a899a83bb01540ee8f0d0e32165c7c043db89a6142c281883707b600f421345c58492023a2ddc3f50c1d16de26181368b57176c361404f809e042403c45a785d233da2ccc595067206ca2cac9af0f5a35241748d7e8b1f2e141df8b968b1b42e4265458b828e059a2afcc0f0b1514de1cf8dd88a63158c875452f8aba1e9a106c4b10419006e28c801a89e314747cd44e58b86166201ac5c9006913560918ed889a3147481944cf8aba4412146c3971839010e1468042881b15ac20644c999063062244c56f1f9d108e4ed842288db15b427243c98952425a17ec2fd1e2905ae0a382f302d500d601a83c8889b157457244298ace10a429985311d224122214c5670166114c62d87e10a6a212c37544259d52105e111831c87cf09847aa42418dbe) (ReplayFast.packedGroup 6 0x227453186cd1dfe1bac34a862d143e00cc27c8f6d064e283c3b58cb080670e5c1d8876b01ce0c6418581fd107900267b088050bb206642ae870f035e02b40d6815102aa053c40387d7103a200c3d48ed50c9e14840508939127a24dc49d8b2114962e5c3fb86cd0dd21bac06780930d2a18b402e83b109f212ec712810301aa2e3c00484350cd2125475d87d107c62e04019840287630e5c731876b027204cc146830b0986288a112c76b0615087e7b0880f0f86200c67f806b00ea028410f85ab072a444c29f854f0aa206740cf8f61100633fc40787c3043e16ac0bf8395100a20742ec87a9033215747158fbd044a0c6418e82c10442088c30c893d1732008436785f7172e06bc19a86eb015a0d2c3168101108a0ec22fbc6ad0bed186640787c307b2246c55d45f7927a12242efc36100b916ae5328a4b0d9e0dc44b087031e4a296c32890b509f10f6636783711eb908963278521038a2c8454383270cc5087e7b088031daa3ea408c8b9880eb01ac050871300e9034e40e85d90d9a034a03ac55d1ec220142ec821f103a200c3d48715090201d40e28bc7160a0d6c069cfb30dd2217406940758e2a13e41c1871b0c9e0e747d485ab02fe38ac18c831d05820884111807505960894047820f00e20aec2fb89b4844b3d84407874910061ea4402855d06b6034c4b78ab9097601c415d811d10a202b40678595039a204c2da853f0a9e0f6484440d38332089419a40758aba3d8440285d9101e1d2440387d7100633fc3d4864f0a42066459f8903120201d425d81ad0abe0cd406480d301ae05540a8862f0e4916ae0e98a31223e287a10fcf61100a20742ec88030f5206642ae810119ba1c5424085ab1f5207145e3834b1f661ba410f8b048b573d84402881d0bb2200c3d4864f033215745188a6306963ecc3748a1f043f087c19a44c9991a0c22240c6cf0d9a2f1a112c2610199087e16088da838b193c5a0418b81862fb20bbc359106105ce2e885aa81ef125400b407589762a1c59b82bb086a4374595851f00ea3faa066c5d9103a06bc37580ad17f1021e0618ef880d7021c0358b4f0a4203345b98c71101e1f0c07b852100d6021c5a780cd16e631c440285d910063b542ae8a411f2605d40c98cd90fe62b545ba81af06da033c0aa815102e613e47b69007064e2da46258a9282e7024c490891d014204043fe822516d103360668a411ec2203c3e18b4f01ef38ac06ec91b152503365a78f930e1e2dd2043c06b1eb201ac07b855d0142021c1638f61100a176438b86dd18a60e346eb8c130e3617d43308669053e005c0a08f1d0a7e06442a787710d8606bc63b85cb0b9e3f32043c06b03aa03dc290855d02d2087c24086dd18a60e347b088050bb2021c0b98903120228c40ba81930fe619a456a81af01262cdc0aa81c501ba033481d41739ec2201c78788050bb214842ae8157064634dc0d4818b1cba3e140d6837b004a05cc0bb889b112e065c3d94087972e2c840438a4a89032e645328b41178e0c8c756421f8df61c5a07bc0a11eb215bc07b82c70fe20d5c35688c915ce20c47c683070c7a0db410f8f87113a18da07bc1d50e1e05a407b8b99042e2d0207bc0f71f2608be10b8a3081ef3d844038f0f0a422c84525815702ea1fcc7fc87c90312033c05685df09f101ae050871501ee2dcc117806b070a05fc18c82cb063a248c48f852118e2203c3a48cdd1c56088411184f9152601c425d82bb15b2214408e835b019e02b42ca88130b6a07f4851426d894a1202035c22f0e2a03dc5b98b1302ae248448e85210aba31c440288070bb23c3c7158a93064a01aa117c71501ee02845208b7304da29040c981751246247c2908c7119b21fcc403836d019e3c3c26481d315b20d6c0608595045e0c6418e82cb044642942da422f81821654491891f0a12144c0bd8181045e053c0b3818900722f843cb8a9300ee2d62117c923123e08bc11183131e3a0c222cac63b04e60a5a117c18102f6248c48f8317055e0adc16582710c52008412c81fd152608bc18644c9a23e2b62136c19316e6148458987a30bb2201487040f78e2a0284264824f02d203dc66481cf09f232ac0bf837d073a1574389831d1682055c715829d05562aec19285e91ad635446ba81970c3209b207bc17f0342332465581cf2142005c07b80f909f2033c1be83191c563ef418e82d100420a7411186b9075a148463888050bb2200c00b837d20da0d243b7854d0b2a2cdc85f80c88b2b055c2ca81a9015a0ec235cc5210aba2cfc55c8157064a1ae2264c0a1099222c61be871b058e0c5c1a783430c6a320c13c8223053e074c3fd90b5002e3c72264c0a10e2a1322066c155019913260b48f6110063b543bc8a310fee033c264835115951326482837d0e362b2c13790d306860abc0e982d105a6088c06084c9052e40d4100899c8ef33d8440285d902ae1de41a88ad5143d1de61be871b1ec220142ec855d0ef22204531889d141e1e8c5838bd503221a5450f90cb2099220e5e38a65010e2d023bcc157064a35a2309c1d3075d17de06788508b7f02e47ce459b81820c3c4ce905a831f118414c418783a6447a050c0a11712184c0c38a54814317dc5da80a116c21b3c5d8855d0332193c7b08b2f100620143d485d9103a1c545d98fb320163f04375814f15ea02b434a862d06b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe740ea81590a3a04042b1839100663d844018805100e1f942ec8ec9103a3c3c1d084f1147a29144428889077a1ff47bf8a3f035a06a437584a50a6606540cb80ad005e18b423880b509861cec51d8721225e234a019c3970e3605641ce81d5072214742b184cd14ce22945218a570742066426f86cd0dce1ff43aa875f077a1a5452e87a9109e15dc37587db144218b421580c10ed600cc23a88490a7a2362213d02b073a075421384db02d23f9c0ba819302b2158c0d687591e1e3dd41cf8d2e89232efc3a78b38884f44f40ba819302b214742b1839116ee43d41cb81ad0eb23c3c7ba8189064e0e7c0348a9504322b246974391990631445e78da5064e023a04bc70f084e025c2488a6702b214742b1874f09a206b40c886dd146628841c889a289a31d6c4168a330c66314c3348c51190619442688a5c8923109c04b84908a031a5457044d1979e2692248c1930ac6056424881ad02b214743ac8f0f0f063e14268851b064e1a5455e8723175112460ba81590a3a064c2bd81010ac6133487a87b5035a0db434c87550eb21d6c7fa8ed51e1e1e0c41686510fee3e140c484f10a3644bc193839f005201e439a87b70922124e31986828923180c2f185e50a01109e04b83ef084e1d7c4278a671306290a213c3a114850fbe0c985630a3a056489e81ad05421d6434a8f0f0f063e1428d8327152a1c8c5ad40978202025c1f743c39efe06a4225855e812f146487088071e1e201476485d910061f94213902b1016158c27883bf02b2126c28c90550f3a44bc27e856309e205647ba83c303120c9c03c872d0e82025c06f4427895e146487088050bb2314c334902b084e297a1f7c51921c220142ec83ef09360e8428c90e1100a17648158a45084f05643198f7f0abd0fbe28c90e1100a17641d0851921c220142ec839d03aa0fbc8148a3e87df146433480f5189a0fbc2a6849709210fbe07a84930cd2438440387d7073a0e5c62686c50a9a1b6c03684950a0e144c1dc83e307de0fc455383191e3a0b2436185f90c5e109c782462f87da04cc03484050c762d72315c34522463eca24fc17f0b2e03c40768f3b102502be25c80ae885310ec31542779da23e642da41178eca1d1c08b416f864a05ba035c71500d501d631984b3085101ae035807504ee093c0508cc9039e13e424f862f167e055c66f462f9992073c27c8cab019e12c40598e9f101e1d2408b8071214233240e784f9016605fc19790f1155d127e03a8277214201ac66481cf09f202845e18bbd093e18cc214427780ea18bc331896f12da298c13b8881167d198e31787131ec220142ec866311061b1c0b4806b014201d42b38779159628c41a8826f03260332342c5f92135198e03a839d1906083c31a462f94c2064c5e1806b0142159c03a8713178a1b1c580863319062cf474887a280eb1c5403a8b730c5e148403580a1095e18cc3898b750d8e157a03ac62f00ea1c54035868b0d0a01ac0508f610bfa0d6c40787490c3213e42588e2b0cc62ae203ac06b0d161c5403a468b8a4211ec05040758e2601d2317c71517862dc40cc806b0142260c421884d1daa1d7482484f919ba18ba342c64f167d198e15d86628c33073c30c466380e2358231ecbff19622ac413882c920c918ee319855e8c53055c70243ab8a9a153c826406b80d611040048b71075633242208009075601ac5b8863b02d22cf40ab8d3506a22c021d5c441001201ac5b883ad075633940b48b3d02ae35a4192862887571104004806b16e20eb4530819307561c545e1863b02d22cf40ab87a30eaa35a476a83250fee2adc0678c6d160118ee220800900d622c45b8435f86123bdc14b406b88820024035835f160118be5308fe90c5d0d7e1ad81690c5e0d7c1ad8b3d075a055c5e1896b06560a3c530817f070a3b8c82e81cb04260c6418e855102960b5c03085b10c76337427c463b82ae15a40cc85e90dce34cc55b82e903ee34aa035c06b08820024580462f8e262f12035c71300d518661c383ae890309845fc406b8c321104004871509022f145e1846b0ad2073c5308375209601ac3b144818c321c54240862f0706447a317c44100121c545e1819903a605fc1c28319063a0b04164862f029e059c7d980870eaa0984342462f978613e4317830d03fa07d455b82bb00e20144663462f858215a40cc869516063f04421884d0f521d7419a8c35035d18660b48441001218bc30c863b075e1c541b6838517862f6c530463b839e2f1453086cf075618ea317c6190c5e05a47e5462f8c5e186231dc375191635e416e8e6e8c5f1104004871509f22f0c0e98569033217a4314ce2b156d18662208009167917de2ad86cd0d150ec6110870d21860a7c88b40cb833215741b7881b074a087c0d78113020a032a10fc7550bb23b54402914c81a73ea45cc4075978e3ea4531406b8f56034a004c06b0aba028403a864f1ec2200c402880f0f52176440e87c3043e0e5c0049113072e154438686650cc20d0400b819d02fe3ef40cc832b0e1e38ac0d681af029e02b41d885ab1e3a20dc18e8ebd0382088414f8c771026080c88b8367061916ae48d8a8687630e5c0cc8b21172e1b3437583190c5a1dac02e4009843e01ac03a81d5072e3d84402881d0bb2200c3d48ed50c9e06642ae80a10e1e06b40d7814f015a002408c8a311132) (ReplayFast.packedGroup 6 0x213c3e1891b02fe31d455b445b840e22fc27343d783ca079c15741db8066076c22d86e308821c3c34e89631e863f741eb814f0d7615747b08805101e17643e18f31125638ac35c868c8d770e744bc85e509061ae60bf863a88b715bc2208581073a1c3c0d086d70d3a134c3558f431fba149c22d8ae720de050c1c746a9829e1a6e34a90c487d7130c1f541db83b6137a318cb79179218c45a2449f8e3639c20edc0f107363aac3fe8017073a1a6c3fe801707361104019800912d22ef4715849f156e2e9c48d84a30f7a1f5c0ed469b8a4e10342b585e502fe07847de855121861a6c7388ebd02ca3d0234ec00917891a6e1eb8e710fc5146e2b1851a8c6f1b1c44a454b802e419a182c305060d13261ab8ef4874304bc0ec42cf873a17920d2c1990d9e0dc40d28f3085430b3c356856f15ce18dc30386c2832f030457441959e62291a071c5330a6a065c0ca885701c506960a784c8806700cc0d284db02d204041ce81d9057a1a6a0d2c0330a96069434e82a11d4a203c3e188051d921764356856302b240ac27883a1077a12ec080891b19be1b945038a3d015a1c8c3e78a1885431b8c150469d89b60e2423941a58a9600cc080839d03b20e547158f0506c20692346ca9906422c6231dc39506320c741648221228918ae0c9913b035a0ae43aa85bd15290efe51d83bf14790f9e1ca817f07ce17922f5c3271b490f9e2128ec6806718ec1f3854b0dc600cc2b1815905423a94815801b100a203c34a85d91d921f0c1d0894b1efe06a4278891b148e261c29980ad077a281c42b8723147e28ec33184ab14790a8628e81590066158c34e91091486228c44f8199074217ac1b886cf05421d543ac85d90f5233fc3c187bb06620ccc38083a30d1a186c315469d94d244f45bc43e78c760f9a341c36103fa0c321fcc36107f10f9e2b1839d02b20f9c71585e5032206b42ec87bb100a246c75289a087cf05640198563073a03c471583950bca06440d687550bb21ea467f87bb100a3a9448d8abf152a0dc4367870307ce0cca331c56f1e7d18ee2a584db073a18ec34181d90cc51a6e0ac8d2e8d07119c341468b86e644ea341c39d03aa136c331c159071211cc0b48d2e8c77136c1ce866303b218ea331c4db073a119c0ea863b871218ec0b481591a6e0e7c699463b86ae3c12239c6ad1f190f36231847108e60f3478f43059ebe0c12317c3891961030e19380711ee622d205dc0bb0186060c576462b8d761a721ecc39507b1180e0c885e5872a444a28dc6f70a35178e7d884e08b370e241ce8219065e32c4782871b02f60dac19d8bff01ce419c832908a8a9700cc26f4513864e284a26fc39d0e2d0e3e0d0838f038d0f0e2ec87ab0785118e320899c887b0e6421e4393872606841a6445988b2118c2a94491852630bc14b416783d2004400e81e302ce0c2a213c4191ffd0fbe33480170f3d089631682248787207431543a58486380a1c8c57f0cc20aac3cf8f1d039a1b0c2a586091ffd0dee15e82b9134109961b786cd03320e943dc87bb0f52176440e834b0665056e29487950d8500ce01983c302b60e5c38781590a3a0e740ec856304ca3d8400d902b100a1a542ec83a1148a261c3a782bd1eda289c50c832706f6281a132c3970e1e09943348c4d0db61b64036871b07220e8489e85d9131e22943dd88b514420c9c508821904b10e460ac8563148627440c9817507de06b45b18759210e3c3c7028b5a84cb056428e839d03b2158c13283a1227a06642ec898f0a260a843dd82bd0d2a22d41938a2114220dee7888ab10e4636d46974265948627441328b6a82b70f0c0ad4265832605d4161900682b7314c334865106560e5c3878159073a076437d856309b60e440b48d3702b63d84815880506f6176469a87b1035a0dac77d819704de0994696415b82b214742b184910a26064c0d687550eb22634787815b13810f0e1ce824783b20e6c41b40bf96ae2d6c5ab84a316d5012e5b68b5d0fda2d92019c0330096119c12383990b2e0644818839902fe3ef43fe8017093e165c2a781910a7e38ac89f81590a3a1c3c2b183c30742137c3ac85d905420ef43eb87bb0d2a423c05f8491084e1a6c1908abc884f2cb454483db8946076a05fc3990b2e15440bf8fbd0ffa005c24f854b01e23aac0f08e2b0e1e15fc1ce8ebd063a1e7c1d88221053e3ffc1b38bcf10261b047258cc7075202fc101824d11a90f0e54a8b5b064e22ca123c3990b2e38ac0c8903116c62aac1d082b9064e317a075c5f5063902a62b880a880970564387839d09b611042b8804b0882056428e83990e1e05fc7de84db01d63d8400d84af100a202434a82470bb220b41d083c3125220cc3918a970572426c2fc8f1b0f2903ae0ac83990e1e158c07883410b2e38ac0f081910ca203ac1d085d90ebe1eec427898312362af2075cb7716d62a5431981ad093a0ae483c875a809711041cc870f02fe3ef42bf8ce503421b746ee8ea71da61ddc0b486a9024203ac09280e5025202a426c8be50e3a00845f1861d1d820f6c100804a80671c3c019409786aa166a019c097073a075421381590a3a040437d856309b600cc0b485131ec220142ec8ec9074213c469a85e306ca1cdc1c687af06f634da2f1c1ad0352065c01780b48a27299c3a78a3289a30e3462982c71bae0a7c0a04033884e)) (q (ReplayFast.packedGroup 6 0x3d8440285d90fbe20742d58611092615ac86284e70fc629e42a9814f08ae3cc405f8dcc892728f43278a2c88bb01b46268669002e149c2b5858908b9091e1ce81d518a60e3433480170b36127c6298669002e217c1c6806d0afe090412342f3873a075417984930a6f0e741b28c5d0caa2c52249c2f3073a0754249842f1686055c4ba819318a639c42cd8241157a117448d84cf1f2d124e179839d03aa0e3424986a50d5e140e38d83a28927090462981930cd2005c2cd845d09250c8659883211d461e8a249cc530cc20904328838d0ad2149c361871b0bf23b041d185cf09da053c0d6875b0bb220b43dd83210c66124c29b8dc286432cc41908aaa88bb01b420690c5201e31da179c39d03aa28cc19182f306ca36e2179c8a51142314c738839d03aa09046298651114a299c450859b074619a4508840d14ba246c15c8a57093a1efc3199078845f1a9435783a2826b0e7438b8099073a075411780a108ba050409a8f611f0e203c1b787c305e6246c54b41358142026411785270d661b0c22e839d03aa064c2ae852102ea3d847c386a10fe620141b68ebd0e1a033c2ec871b15aa06bc0a780ad1e9213b41db85cf2122197c09a8411098911761ce81d5028211747b0880f0f86246c1798a1288bb0bcc1f3cf61101e1f0c402881d0fbe1764290855d0d66149c308891b1416281c8948f30848f157429385211ec2201440785d90fbe20743e185ab0c22246c4fd86d9141508be05080990066091c1ce81d50e2e1acc2938141045e2ddc217897508ba0c9c10b8abc845f050417985690d66149c1178327152a0dbc08c882f0ec6053c40e8f4913062aaa179c3970e361acc293821719623c141db82f309d908be1cb871b08ba249410b822f1529050635985270d860b1c1c68c53062e1c6c1e1829f0cb214fc0a043c38ee20e8e1f78c52848f026405086b30a4e0e740ea8717114a228410b8a11064e08be15c8da4842f0e5c36190930c0e32c477582cb18ed059e7c982cf168102a60b4822e814300cc0508099042e0024054816702ea3e1c8a1836f162502a6004855d073a075412384af1e12201405485d90cae2cfa054c39d01521c5a167c175228502a66298651071a01b42bf8193001211042ae84af0c663c2440288090bb2207441681af15c21a0405686950bf215c43618f050a0614a4609833d0aa602a46188138848f00245318a31095e18cc2908f6102ae157c79b8804842f00cc04c80a101bb2cf41ce81d502d2085a050c03301320284123800901ba059e0b38a6281bb3d8440787c310063b542908f8702ea1fcc08c836d019e248c48f80dd0c7a2b62123c033014202645308bc3043b2dc41b7854508ba0c9c3b18ab7078607d458040a1873a1c5c019809903b6002422082c7073a314c1c687f903aa375c38d81810bea1b743308669053e0aac00b834d1e3a0d8c3b880a1098a232a0edc2c714c22f0c0ed8bc50e0a0ae43178ab683b70e740ea838d058e32c46418ab7179e17aa0b3c7431481028629481670d8618243cf4099814200cc1678099048e0e7433281db0aba13e40048e9f0746157400480b31d3e20142ec88e5123e248c1ce86ad0fe22b641b083e683b7076c1ce81d9043a149c2b686ab20de0e5482e421d96e22cf40b4837102ae0e5469b41db8dc610bc10e81da8d3b149c3599080859f02840198099048e0b3c34e46659e863f7402383b7043a199234ec4f90e1e1a745e28b75033237d2123c4df073a02841234099814202620e8c1d10db3134c206856b1da223421e9c3d309d91aee05986df17450cc61b8855d0d9e405c79840a180660cc405046b98bca16ae29f819114dd0cc619885ab059f1ae47a18fdd008e120c16746b98a4e0b8410ecfdd1e861aac2b6852709a616040bf87f10d863e3c55385cf082a1b542da860f1e96122421b82f31ed60c6c0cf821c8d070c8c1938a888b571bec26f439b9f420e6a1d1c80f0f8620142ec85ab07460c8c1938e2b150d16ae1ce837116260f662f281571eed0cc61988f61101e1f0c233817f0b560e8c19383d91c562a4a2d5c17f06da0dc418e821901b90e6e64c83a309fe13cc7be433188ce076e5b8819906e21b3c0bf83951c560c6455b82c1064e0cc43d5839a838b1acc7a586590d8502860ed8033014216ac35c81c51e863f7402386ab0a4e134c2c0817f0d863e3c20a85cf1f5a183a0e2c9710aba1b8c4b18f61100a17642338b75038a3cc4356814f160a05fc341863a8d731b8c4b18bc51e863f7402386ba8ccb120c2f241c5978a07145ba4391895e0e4478445ab8142137a1c8c8050bb21f7c40e85aa81431c3c1ce80a107220e64036870d02fe3ef42c08aad0a4e03c42f28e711d5614fc83745018a0218421cdc7bb07450e4629380f107360d0400b817f1f7a078421e83190cca0b2c1c845ab95c21a5431985ab0dd51a3624780168c2312bc319855f0b57211c7bf8203877a3b3a050c1db099e00cc0508467040618447158f61101e1f0c2d5864f01b9184659e8bc316e2260c426875d14fd080e019846701421a342338f61101e1f0c40285d90a4205fc1cc831905920b2c21e8fbd099e0e7407885e51c560d04111822103c206440cf80170042198414f83ef035a06bc1c88f1d0406053c0568529061a2e841b3861101ba17dc48d8ab88d1b00cc5e18b711306) (ReplayFast.packedGroup 6 0x2661118316806709041c48ac50ffe088c1b180ae805b0fb409b400781420264019802d0152001c061404d882a0f7a003c0071e86403c7ee83b7008e1b2441e86ab0ada149c838804c800f3d0c8078fdd076e011c364883d0d5615b429390710e1e053c0658f5102820c8c003839a81973d0c8078fdd076e011c364883d029e28dc7b08331101e289c3e1891b065e2812061c02d01523d0c8078fdd076e011c364883d09061aac2b6852720e20e7406581930e1e053c06180dd1866124c5a2839b01221a0a061c193159a030c58440dd86b22f2a065cf430e1e29a43558527029e28cc2b6907106460e6c1b6837114863f8c51040a98152032c016870f02cd02a6016839d03aa02a2065c02d167a29840c9870f178a030e1b98492805b00b435680c30e1e032c26985270ada3d0c7ee86c305c219640a78163023204d40bb81951f2603720cac55d043e3cc206ec0dd153105de2ae81410662281c19385211cba20ec03b8171082a28ea0a0c55d226a291a09ac6ad06ae0b1c0a08ace82333d0c0b1814f0a4e1ab4361856d0cb20b847ee87f11f5a181c09a912b0d5a149c1708f43029e134c2ae802d02320cc44438f610b6a201421b85d90b563daa09ac6ad06ae0b1c7c882a0823315747b088ad100a0a842ec819481970464061870f01963e4c7c3836d06de11cc5ba40cb8e1e2994507813501950466061870f0aba002435684af1e1220142ec88030f523b540bb8f93160a04641fd8b7482ef1ab45328a1f06c20fec0d28a40826b0db41b8847314810376193905881973d8415c8327074d030e371839d085e1c3c0618f43029e0754065813501b9050635682c715ce05dc18386392006078c3028874826b064c7a1814f026a1a2c5e7837309923d0c0a7868b02c2058c29386ad005a18ac1bd82b90ace230c555906721b203041798132826b0e7455f8175064e16446dc8357186503761ce81d514d228441938db907360d5c1b88a4281973d0c0b185270d5a1b0c2b686591fba3eb406586ad0a4e1b0c2b686590c0e3f747a181631f5a05043918161026a03720a0c36107f2207c0f486d4826b31440a78adb15e2237c0ba85230b7a1b5424482190e960bf480640dd8d5a1b0c30389790daa12241b08b0881971ab4361860711421b5424483611441030e38786ad14c22f140c980c3156e0ae41b981b91e5a05c47a98b7081870dcc6288b710d9e322c16083f9160102be1638ac50712079413b40a18132028401980c3015e0e7438b80cb0326087406e81350aba01b40a08588826b0b3c4e140dd826a14040c9838d0a4e01b406e832c826b01b46268527048e0b3c33480171376219c738845c8197157409a80cb146a26441918f6c8197032c1ce845700da15740a0cc530ca2149c15e8afd09762024416868701bb17e42b886c28197149c123898b130a1574583869508b902be1ce8717018601b40198099014203741ce81d7019602bc2178975057a31343348e71177e35ec2548da8815f00cc04c80a1018602bc06580dd073a075c0c985370ad21aec629838d0cd2005c24f852704821174190895921260e8a065c0330132028406180af01ba0e740eb887713fa270443c81930a6e314c1918ead0f46148c2ec89e50f7639c41d4872306f502be06e8a33131e299c2b486bb14ae0af444f88a30646055c1d480af0f76294483e871e81870264050803301860e7438b855d03b6064c10e85270d66050413283e7019624a449382171eda0c9c54b43e79292274a132c19304ca149c35986c30bf20e5c196c55d057a2bf425d832d1012410438642658282149c0c9824712920e5c38d86b30a4e272c350840d1d7a0fbc386421d8abe13e209ac13514c5076e2ae81db115622a453189911eda149c35982170a25076e09a821d02820e5c38d85270d661b0c2fc855d057a2bf425d8809105a1a1c328870d0a7a3cd41db81da843b0504359852710c621840edc21707cd04d62ae84f90d760022061c39d0e2e17ac0c980a1006609940618bc3057a05d40a081b906de2dda061c5eb00660284132809903b6149c0c9839701860dbc09a870d0c4a1d8c2a24135872e1c6c35986690e0e005c75e8135057a05c487240c3872e1c6c0a086b30a4e24945d1821716c62a54892814f0185076e0ed821c84cb13e443c89fd10ee149c359814113a2099410b837a8bd7028404c803314c2263c4508a67114a149c35985690d76295c892814f0186085c508459b8d4a0e8a2afcdf50011126600b857d1559124e0ba91208723126446942f389a63bbc78c42478aba0e4209ac31d0afe149c26986691ce20fbc7ea8ffe81430e7438b8099026a028401982f3048e124c2af858982ea3e1c8a1836f162d15c635286af0a070e5c2818c4c8abf028409a803301320bcc12384930a0301b4293852102ea3d847c39143100a0db41b788f311de17643ef881d0e1a39c422e85011621124e1ce81d5092605d47b09143101e243c3e1859b12362a2a249c39d03aa124a281c71b07dd124e293852102ea3d847c39143100a203c1b685d90fbe20743e18ad50a02246c0a78493081a4314352850289272a1447e859a848f0bcc1ce81d5048e387c51a8f610c9e203c52287c31236166c5094247873a091c22bc36508ae1a542ae8f61160e20142ff8a2688af01b42bf839d03aa157429384d30a42))) (q (q (ReplayFast.packedGroup 6 0x41ca179c52706da18cc1798b62862b0c545a243238e2a2d1a18ac2ef0e2a2f24170806b0a4e002c177897b12f2064c0da86e317b61e8c1b687550ebe3b5442787f7019e0c8c23581d3065a2de431889830d2a0c52196c26f1f920d0c8368bff04420b44838830307da40d2191c00b05de064c3d1875f109e2f6c1b685690dc6149c1a88b790c621b3434a86eb0c660c565dc82f38ad60ae683882b920dd0bbe00581b5000e0754591815705de2e6c18a8b9502d214c41798d34862b002c10e800716460bbc5cd8157036a07542b685271fba1aac838906f02f602445518f23064a40e416782f386b230ca177c6e30e2d0b3e0ba8193105e3ac42968a72857305ec18c42a184de0e247e48bff04460a8210ec007173906ee7a18b2082db1c542fe40eb83a6434a04ec1930b7a06ea005c09d0e2a001c591800700ba0274526800b01d6001c192821c81d7001c15c8b9502d2055c6b48c0306b22d440bf80eb1fa22e2c0b68f65170505b60cc851a81d705fc0038b9d1722196c6ba83950bca03ac18c816d0cd50ae62b684d30b0205fc2938f431fba1aac83885150d860c6c18c84090cb20c547e8864a8017001c04e8a4d02ae01744ee81d9001605a45ca8d350ac60d645a881990bd208767158aa2801702740038a4d02fe15b42698581000e250449f8157043a0c9455185271e863f7435587230d86424c28a906f0016181c32583f3033a1b5453c421d8ada07646dc8d330de21b2410e85251e6a0f2c00389dd171631fc627421d83b2001c4ee8b831c62280a0f9c1f3133201dc4eb41f380e601c454d4141a08e2d3204ec717028228cc5a28b4302fe0e1404e831d04320e1489689c10ad21aec598817f063a2ff4544807103e62c541108cc7011a208422d8d5b02b201aa0f9ccab0556393c32d90a116710746768821c813b2d147158acd06a22c540cc838502fe2d0c36385790ad2241c4858a8919ba2704038831905820cb403584cd0a3a05642f186990d2e3ecc3aa87590ebe1ea467f87db1e1e1e0c4278335013a186c0c481950dd607cc27f84430f0a1e2437f88150cba10ca0b3cb31028b053c0ac90c500d5050638b81410bfa299c0ab817f070a0c640a2912d13fa0bcc1928e2b15790516715835116ee06644ba8977157a33744fe85e90aaa158c15c806a82831c5c0a08a2114d2059c4c786c7112a01ac293856902ae0744521814507063ecc373875f0d2a213c36186eb130618b452b80c10ad61f8c14c9071200a3c8a0dcc0ad090105160e88a43033229a40b3898f0d8e22540358527070605146588219181a0b04352872320e229442b58a5713061d5c4218a5d0f5203d419a8261055d05165348167131e1b1c44a806b0a4e0744521838302ae0eb40cc88a5114215a45088325059e1b240a282ef037209841418323058241c419a856b0f523da452b432386320c5c41e829d007204ca0dcc5270d86002c36486c7114a22840dc8319062e05ec41e822307da0bf48378039052a15ac09e862d14ae125c79384c10dd6437c52e41b9801630a40dc814720e2167c2d483ed0ad6191414a42ef89a61a5435786a50d7a3b5c27186491812310c05682230b6a09cc30f8294859f149c6ac82cf0d863d2427690911e46328411f8d46859f1a5435e8f9f05de35c20e8ca6902ce263c363889500d6149c45288a106a20df40e88a1104de41b45ff80e7014107461a8837d065622944508157000e0c946b4864700160ddc13787b1068638e477d82d110020fb468641678202074c363889500d6149c2b4815721a6290c0cc8fb30dce17a43ac869514221f5c78786c30e4617e452880730972399c70241418282059c0e88cdd136107462b481d115b606642f48a7083a3237c47186c7112a01ac29385810ad20e040d0817f059e0c740e886bb15ed059e0a086c7112a01ac29381570646059c0bf838506320cb489689d11f661b9c3af8695109e41c44c1856b13d90c8e0a086c7112a01ac1918385065a05fc293831902ae0bcc1928e2b0ad22a5437386bb0d2a2aac197c56b20e10bce6b4814705e50cb60bf8385064f0c64293814b875a3b8c536905d029641ba191c6c7112a01ac0b3c527070205fc66a831905a2059a179cd691c860594434803f19a6043c686416786a20e0477381a1209a1e94137853d20d2059a0a0c2f313fe44c45bc86cd112a01ac29381cf12f60e1c828853f02810bce2b481570d762ee4170806b05e62de43188fb308b61a543ac8bab0fc61f5c787852300e612e41de832195a63812179c2e100d6149c4bd89790b020e040d0817f063a0b3c0e8c4d303a10b8628e874e859f0b4c53b42b98a4e0e1c0bf831d04460c642858e2b0b0241c435786a51dc216d40ce905d04e6187c1d6849081530e24054426b907a09aa10fc179033a071a08cc1f506c2087a077c435097e03bc08c42a187120d641378fe31d720b4c75484911d8d040e66381031a4109de7a48ef084db196c13642658ad63f92123c1590a35087e3d68fee843b09d41a4421781821f720edc6dd072506e617b8816834b0e542cb41958ac613c20bbcfaf13c6042456e4167a0f60a420a0c0f107ae3b3209ac1630471028610c80a11ecd04662df813681bb09041d140cb885a0e42061c3b9077603da057c6b51fdd02a66588bd520e10286780907b04ad00ce1c4871b0065) (ReplayFast.packedGroup 6 0xd54818806a87330d042ad8fa707320d9c1ad83c300d614645f7869507350f0e359839b8a4211ec126814514390e661b383ad02fe0e1418e8a6d0396084c030835500d60e4e28c815904990d5655384990d390d060ad84df02b60e4c1aa8341069e2b7a1a0c15b06810d561ad835516a90e4e0ad836706b6071a1b3c15b0e2d0c560c99063100a176453d831515a90d0625c8b54862b053c892800886171a54359853900d50bd634a8144849b43fc63841c78332156c2908f6108f62fbc4028afb0d2a17640a281ac82b7001c0ad419b87461a9c1e1415b8e26056c25c8b5102b6071c526819b02ea0c545518941173607542b482f5172a0e6c1fc8077049209345c181e11b550bd64a082f51546134c29384c903c22e0c291807711ba053c89284ed1e8214f418541c782b60d045c8857702fe24fc4a0863b001a10f41108fdb05960e645cd86cd06560d9c0e3853f0aa21a747e38393172a059c5c543b18ab61932188c52903c21b0a17ac3970e361ac417a83b1091907861cb871b0621056e0f0831502b6124c27084b986aa0172249cf61100a157429386b30bb216ac26484d11472064c56a814f09da173c5a986250919056e1cc817f087a33947ed871b151a245417a8f610aba201440385d90fae3c3c1128b4f14f6006c0c88205039a2d24155815a844b149c35c41e1862a07840ea8225154a10442ae84b9172e056424983f9058617640348071019e20144ef8bfb1d3912e620886b30a4e13247b088050bb22b540a784ed1e82173c29e848c86231824830848c8617173c2bf8ef10c1e1f341858f8f06221c32112c32b06ce127c290855b0b0e201429381990c4a08941f781ff0a05081603b84b50c0221620f0c17f073210f446081d91f7a0cac1b383410bca03c410f8221002e14fc2a8819f03c20fb425c8fdb07de1a74330829f03fa0bd41c982950c5a3b0436185170a5240fc2fb8b97040a2e32278cbe90a761a72271c3bd199d127e2908f61100a176423d849e862b1c4c18a8c75072e32c428482f50d8513865a7902b1471132635988528973204c01080e503b2084a24fc4930011123628183ef8d4e3af218ac315072e1c6a18acc510c161834303836704322ac41cb83170596140c1f78eeb1f76004c18a848c892706644a544818a4e37943f142258d9a06642ae8f61100620143d485d9103a3ecc8058fc10dd6053c05686950449080e2038203031111f60038b9a88e713342b0872688cb058c1e9c52507a509967e089830d2a099457b445b815a116a03ac4651ec2201440e8075130626a2232c9b108bb1b4456d445ba05a06ba102c007085e08145c242c383260b0a22bc6cd03321f6a221c007057d10be0038b928823001c52744098fa61f543f28ec9081211f21fcc19302ea0fe2204c52b09c1012e5b68b730cb6012a1feca170c6e287a1fdc51d02b206221fcc51d14f605643a643f3800e271a1f3c00713110f5e0038a48877f001c4eb414196aa2d2c0a0884116990ec65ef83168753064c51c409b9412026c546426b97d209aa1d3d0491719072682e81c8873705d40c98ee887270e640bf82ab1d560ec21c8c3bd0fbe207442342cf8c660b3a1c6c633103a0b3a1c0c4a9220d0dee0ba85210fe50dde36a86931d510bce5d082f286c3001c49f411187720eec3464005800a331c68281111c9103ce23280f2842301541088f2a82070d8408143498692369a1b9c3f509950dc629385291dd908de29e8f02845b17443e640f78b5e0eec1f780f6845708ac65f8e2e845708ac11682371c3108ae65c822b19a5045626987088207040c6824005800a04540878d1086930d2468d436f8076014218dc83d0635018e020804908e9017e07f805f00c50d8e0128078800b3244089800486c30d846488105192d0d86084810f19d5017e02f80fe86af04546e64349821232b207bc3b901ed0d1e1fa83fd10323a12198c12f1ba10cb620d825484a7016c1298088864310447784089806e04b40444315824e3e8a12ac5ed04aa3eaa181c5f11f550bce4c08ba5095a2eba177c3bf14810b3e2b290c6819b10b432d849d019906c603985230fae3c3c190416782b213340cc85691306210c42687db0eba1fd40d88445032903362bc87270fce2154439847c815315a463140a182ca120c1a3409d897e10d47578a788017002c04e8b09159a001c02e815701422b6c147816c8143001c02e816d000e01740c985690d8e0b843d1806b0ebe149c4278f9f0dd61a54361863315ee10342b590c509ce02a483790710c1e050c661409d8016064c2bd82ef062a02740508b1517a61b3c7f485bd09ee1d8c3aa88430e2a2d0c2b4900b051e3e7c3758727088e1a540b340a1813a002c1778315121224340c981b506a20dfc13783430e2a0b4416990d31686074c2b486c7019a1d8c3fb80cf17e20abc2fa822107da416c14885d708c6427a04ec31505de002c0ba819305e602840358531133e02741b687550eb23b5478787f71eea033c192871516ee31b455e40a185e6002c177831502ae1c540508b7706ea171c16782c1064a273c55e40a18e2a25d429384db085e06d41a8837d21a6074c137832d068641b4073812120e20284181903485870b0c3fb42f380160bbc18a8157032615a436382e117b61e8c147806b06da1d7c4278f9f0dd61a5429382f306a2)) (q (ReplayFast.packedGroup 6 0x1a6c54241b982fe12642938387063a088418c82c10e363d84402881d0bb2200c3d485210aba01c41f781b9057621441e180cf162208e440943ef958608347e0869b158d0b3e7b08805103a06ac00283ef0c9e036c170869500d605fc18c852720e22754167856b13950fbe7b08805103a14844db824d1f82260c34a814513750f664e9864f13850f567b08805103a148458c8b47041a09347e082f516690c9e0bf832686ab1a541d8422582be1f120d5c46703560d5466e80070e1e3d84327880516a61764112435588ce33740ddc0050376001c5868f61100a20742ec8b251f823ecc4c1849f0d2a053c8628b1c835705fc66e838f1ec220142ec8cdd0aba0f640d5800519ba06ee7b088050bb2001c58681990aba06ec0d641ab99ba3d8440285d9000e06ac3278b53044b180c3d141ab99ba00140d58f61100a1764290855d000e2c9458686c707620e4c34a8225164106ee003814f02b206ea0d5c007164e193c5aa400587aa0012026c075184900161aa858102fe00142698f431fba13240d581630b9e0132002c3ef0d5a3d844038f0f0fae1fc40028075000e38ac2f284250a9e005c45e893d108a3d3400d8205126110960bf83950bca077c76344238ed60c221aacf61100e3c3c3eb80050b02001c0bf8e2b072a179418e853f033e08841aa8433084624545468b4f00361a541028425169110ce7b088071e1e1f5c0038945154a2e5c00d8695040a2e14212c3110e2d108e7b08805103a14847e0824d093e1a540a7852709920454276830d224a2bca1eac1a1000a17920d5c6ad0e462a9c2b68fdd0932132404783d50c0e1b540d543ef800e001402e43eb85960c621e1ce9f1ace0f0a1e9c007041d0cd634a8334878712c46b042ff8bb21eac40e82fe876b053c19a40058e26001219ac2c1061106e60cc900b0d9a1bac0dc8334800b1c5400240e38aba038a1cec56908ad0e6e24e89b286df01d45ee436b80ea002a1b4c07518550d9e29483ea86cb01d4464435f80ea29f21aec0751e0d0c2603a8308861b01d4186430780ea0c1a1a7c07506d10d2e03a836a868b01d41b243058da61a8a0f6c07503d909ee06c827a83bf1c6c21241c7954e18ea0e2c07b1f7d06ae03a848882bb030c211415380ea0c12081c3831819023e29381c4810f16bc2d84005849e021c002808f09763d844078749020625fc4be838700ea05fc20b8e2b06322b04165863b057601c40fe8d61023a054c5dd4103843a12ec7b0880f0e92040c496892b070e01d40bf84171c560c6454c82cb0c760aec03881fd1ac204740a98b6682071b34081408f8bfa071c56f4005810e0d14002808e82073d8440285d910061ea42908075033235347d985f7015a053c3bf4005870e05fc18e822106320b04715871b043a160403a800502ba22e431d81fd01920c3414e810282bb05fc15d807110a2033c0e6853f0322067c1cd408f810e087425d8f610a420e1c0bf871b06320b2418e822104ca38ac0bf880f0e92201c3eb8581000e023c10782bb00e2126408a84c90a4e35848a283e30bf204d40b1840507a62bba043c345010e28040ae824f13a905767b08805103a17642ae839313063ecc77f806b0d5227c2043c34b049e021a07ec0fd002e2baa064c07503fa0c3401f8290810f3d8440187a9100a176440e8345070e0574764855d0aea01d40bf871b082e087418c82cb063a0884043887b13a60d0431d81990d9e073400681fd0a7e0ccc1868355035600fc0358299099a065423187db088a27ba043c38702fe0c7411083190596105c38d8f61100a207476485d9100615d43638087039a14fc0c8854f033e0d540358393217a0654239886b015a0ef422289cb08c611d2043c0cf01fa03244e68983010d05762ae8075094a12bc25a815d0d8e0d3c0cc81de869f12bc252834f139a1e844e5408782fe01d407e829d002e27a4043863a86970d14127834a86b71b848044341819e09b41a0434b9ec2201440e85d910061ea42ae8075135217f40cc86cf03bf3ecc77f834b029e1a545f9833482bb27d44f787a113cd040e01c803f0205035e05690f0800b157475088050bb206640d6814f035e02b440187a900ea1b3c19a80d704c201ac148912509a613241b78c270009054e05684630531035e75088030aea15743678199099a1f6c1da88050bb205743d48df5066a06bc0d681df012a186c0a982690f0a1e24390843301ae0e02132c38704c90d161c381cf04c90bfe363807503320bfc1a2433380ea053c0ac830d0d6601aa17fc2ff218e0ccc16086950c5a09841af434f897612d44e4426580ea0eba10ec6950d66006c0354075800e01d2109c55d062901d603a835d0bbd072e003894082b70fbc2da4075839601d423e821300eb056c0e58075043a072c0ad807506b62c2203ac07506cd08560038a4c80eb0d6c1a781cb15b60d6c03a81cb042a01ac3598a21051e16f40a28843059e2bda10ac35b10fe288203ac367039601d41a7835b15b501d61ad834f073a072c46f88e3061633744d8807515ee05147d9875f109e0e1c0bf8e2b0c76085404782650576083c6974399800e2e7a0e5c1cb06cd0d0607e89f48397072c109c35b0bf9072e1cc834102b61c5c1a7835b075a156c0e58f61100a20741678ad7062a28620e5c17f070a3b8c53681cb04260c740c880610737) (ReplayFast.packedGroup 6 0x449409a84e701fa05840c3906702ba132431e87cc8007054c00280ef130e29140608005009615ac2908f61100e1f5c08a8a270d66139c51d84b5000504560028f61100a2074363855d0372431c299862d10ae322451f40038a4e1acc09a80031116221c24083e307ca045451f83e1107903be0258527000a23fc102899111520684290821d1ec2449409a84e70fc6201c0b08a53077a13243eb84b50bf2120420383e500d2419c0778a5e840b148412682f517dd08061e584e706ce130c0f7c6a5079906ae0dc8b1882a700140a981ab032617f40dc88ae83a3053c81341c996ba06e61ff8f608357001450c8153000a193c4574153809644940a781530882084a0a9c005143240b489940c585320a5c0ff80c480971c54017c06b00961d4c035804b005e1c442fe822505b200140d5835106fe0404309404b80d61464017804b1d4a038e4038f0f100a17644018ed5032605640ba87f71be642f2025c04b000a00bc08081d301c6434c50b40e3805e001408081b8809701ac002804b146a0e4c513404b805e01d4002810103a611aa017c06b01c61d4c025802f02a6001407589a681c701ac0a98005005e261438989930a32194c38a8990805f01ac815871500961c4c0a9806b0a3200142ae81690b0e201440385d91d923c3c0e481d102b206540f788a7206214cc29a885714be03d41d981a91a2e00bc89780e283df006c28c855d0b0e201c78787d706fa001438886c7142e09bc1d590310a66215c51780f5141a2ffc5158205140907460028159146e1e0453541c982a6012c389800506a228941fe85fc81ef168407b41bb807600e418641b983a618d20a9c55d00d6146475288051d92054c02580c386fe375c641835d04460a7c3fd829d04f2030c78e415383d2078c0a941ab800a289c3888a44834300143278a3480971c4c025418b85d234aa025c18b009601ac81580051d4a20147648a2703de1c54522418b809601ac0c58fa9044a0e4c191418b80d61c54002864f072628d20b8cf1d04e60a42070c07508d5012e38a806b0a3200140dd804b0f8e3a944018805100e3b547648f0f01c229140ac81750fee06547fc8189019e02b40348137097e130441940e180d6001402587c71d4a201c78788051d9217644018ed503761464266855d0aea0384523819302ea1fdc0ac8195217a06240678f7f015a01a43ed8137088a12fc5b340e180d606ec02587c703563a944038f0f100a3b244018ed508f21464266855d0aea1b1c0ac821d032a05c40c987f71ff21f6c8978093005e11140704171800a3a944028ec906ca06541de8159100e3c3c2be85191116062c22082ef0a520fa45f4872309821bb4040841f00d201f401086050c12062426c81711071062e0028ea5100a3b240ca83bd0d8e20742ae8a3d097e03047628470809701ac28c800503163a9440288091d9220b40d081b90882126c0e48a4502b22dec0c9821d032a196c408804b08961a1434041c9800a3a9440285d90a3213340518a47032605647bf8f568343001475288051d9214642ba81a116de28fc5b68159032a064c36384af10221114239418b80d6146426680050332062c0dc8ea51eae201436786cd0bb240a453541bb800a074c0dd89871f0e1fbc4d441bb800a0e4c4c88fa9140106e6035800503721f1c8158a3c837301ac002855d0f8e07240dd81b88393001475288051d9217644018ed5000e291c0c98f870fee065485e802f21e61cdc3d7837883771b1c2ae88570a6640c20dcc315148906ae03a8007041e11aa0d0c519000a3a944018805100e3b547648f0f031628fc0ac81950fee3fe4049912f005e038605a835301c1062e7528803000a0e4c52f85bd178105be358830c82bf057c255414b80ea062a08ec4d30d563f7420a86c281fb07a40f1830681f30e1c0e440f38cda3952002c1ab000a076466480f302ae001c7b0864f100e271c787816f1c562a32079c1ab000a076466481ba800b1c4c38a800481632dec25d8b0a800b3d844038f0f000a055c07980b1100606ac07c816f195642840678e2b158209b455940f994020d04655400581e602c40d5800513862d1c7b08803195642840678381167503ce05880f305c201ac06d8695000a052a079c0b1023a00140dc8cab070e05fc18e829d1c56105c18c81e905a203f416990a1002e03e466481a11ec2201476487df0bb206ac002855d00d60f4c00d819506a2074434a83bd06b608041488293015a02ec7db862d1d8203cc85e909b0bf614cc25d8453165106e60bf8387082e0c640f490a1002e06840a583270d5e1dba08ec005023a036c170869500d6052e655817f070e0c642939071063a052c14e906c823b3d8440181ab000a271465590a1019e09b44de40b18356001405883d91ec2201c787811d02ae193c0b78e2b152d04762ae8b1702fe06641c38f61100a176418c8e2b151601c415d811d0786033c0d68b331d563b840a240b1870e3d844038f0f059e02c40ab864f01b60b840b78cdf0d2a01ac0028527070e05fc7158319065e2a3a058c387059e001405883d4823b01c415d885081630e1c1678f61101e1d244038f0f100a17642908005036a157471581b9049a23c44768a8109760aec0388851023a44bc05880e3035906e671583871ec2201440e8521000a053c0ac806b064e06e4540820d1f82)))) (q (q (q (ReplayFast.packedGroup 6 0x3ae25686010f31030e01785270006026402880c30d6603f41bf826f20a6316406482cd06de3cd410e82f707ba0ad483583d1213d030e0928002817f098c061409980a204d413b87130132299c5bb8bc91fd21da442d8b7717921b3c5338375058a1c0c8678bbe81330144235826b026a09dc38980c108aa16541c181150132081455883b90776005c098872a813301442b480c108aa01ac0ac826d0d8e02640cc828f1f660c2c45287550ebe1ea442786eb0c5a052c0ff8422813301ac1c180510182165422a8925017e07f40ff80eb05f2026478e41ff8b163b2c41e8cba81d707f41c180510182165422a830903fe0b24111821d01d60a0415740bf924a2a5428e80c108aa0a643168641078a1a54183830d0596162c12681bb008e088c1b3822916b61f3403b82b7216a32dc09480bf197909b60ac856914d22afc1fc82c300d201dc06785b7175504d6135826d00050456293912511fe04d408a816120cd09de135826d80a2030422a80c284d71c4c0f78713024a002a122c6b30fc508ee007801f028e0c6a10ec0f50a95047e2ae811e841b11941354125824a00ba07bc5b301ed014638a8050840f15242a18f8f0da9081638d821919620b2c12c41ff861a0c240ff8fc481d7052c14b815d04e20a7c84e405180a203ac00183831c561c4c0e9820481d7014471580ea80a30144103820d157a00140e9420780a20874002838502fe23144d088c30e26105c0058ce507d618ec54a824d0da22aaa0dec56b030d014610683ad00a105c619a8fc080a308740028713037a002c028820705760e140bf831905821c6c00289fd10f22744363863b061606640fe80c9066609844328fb280a308740bf8385000a1c4c0de800b063a08ec038817100a224920b8c21d047600141c2871b02fe105c0de871300160fac038831d04420c6431d81fd066605c46628cb5193a091417d803f19960324062827308c63b020b8c1fd1f6e05c40dd424d88c6052a11dc0050e2606f4005838502fe0c7438d887913a218ec721805103fa0e920dec713000a06f2028c30b198e06ec02842258a523f0a10ec1d30419084e21e911d18a50836869846b00060826389836a840f0aec4ff420586d60eba0f8cca50bdd07be001800a83930014005418f88be063a0dec24f001504961a8837f21a609bc0e9906d0686149c83886a50d5e1af40de8bff024a3ca20dec26f20da124418f9035018204842b940b1861a02c418441458a4205d47a3906282070bdc13b84ec81ef005c07a80f681630bdc84a40a986fa01d477380c280071c4c0a280a9000a29142ae800316ca12bc78488030706201c7878ed501622c5c025852102ea055c3fb90a70312033c54b80690bfa08ec5ff810319623c440fb82710d4a1a4404340b1828a00141c180b103a6447c2fe40b1809605140548f61100a17640028a4502ea000c5b284af0a5e033c26481930aba02c20d8c4af0c6606f440285d9103a2b540d5c1f10d2a06860a7839109d905160d08003015205140c981ab000602a40a28193034203840dc8b108343000c05481450096132403a8193000a15742908f6102ea20143f985d9019e11ac05881d2828b001451e8a4701c33d841c688048153000c05480e11f522eec0cc81451bea28020a2c0e10152000c7d48199009615742908f610c9e05d44028b470fe6176426480cf0161038605481990006001452c80e11bea2642070c0a9000a29ac367800500062964025855d095e3c24401880719fe0e6c3eb8a5f0bfa0e0c07a86cf000a22ac45481a10a4218f450980e1141a03b427840e1899217e40478a530a7601dc42540b18d66149c0d681af029e0ccc05684ed0642424409b40a98162000c7d480a90a42193c23d8b348163000c054864f000a1d0c51640a980961acc36681990a4e157426485211ec235341268803100a02b40a783330f52207427683090ba21bac77880490c5a1c8c3b5820880071c4c001404d8326157436390b701520ec4421884d09ea3b5479990cd036d000e058804d0006012c2ae814516f612ec7848803100e3b543f28f0f07922db41c180e1040e139c7f98ebb05f60aac18b40e18162038458b804d00062d740a9c1750c5105160268193037202c4026819301c2012c2b5855d16321b1c660836d030e03be2908354816301347d480ef01c2000c38980b1168d03be001804b01de2014750404d800a051452280e1144e000c025800502ae036c34a84e70fc60ef4026414581c208140d040ef8bb220747d986a91f81038600280030202074c070404d94763a8425d81b1100d000e389800302a6012c077819303922dec4ea80c10a4205d47b081b90fe6201c58c80cf1e1e1acc27387e3028a2d7c0c4806900ee04dc54c845f0099072602588ff040a28044be85211f0e05d4327836d0fe62d1c067811481df0014523820514d5000e0018fa902a6012c2b588ff01de274c49385211f0e05d41b687f3019e045458b8187214e1a940818a96822b103429386b3224a04d4264863d09ce05843e6815c81df000c7d4819302a603bc08a81b9136d045602588ff1f52064c2b580c10392045410383cb09ce0d9c261900f03dd07262ae8583100a20742ae81930d8e33041b6804b0c4e061e29382b8822b072458740ef8aba000c0c986c719820db402588ff02a6103429380050d66) (ReplayFast.packedGroup 6 0xb7c6fd405d84020c72009c01300b9081e0098206822b004c08a405180260142062c013018909de009911484eb004c84c426f802618ea0f0c01303c109b6009831084d7004c1bb409d80260272132c0130635098e00982a08067004c019425980263c4a127c013228902ee00980ba838f004c0e3424d80261a72120c0130c79025e00980968453004c2df41df8026077a0c1c013030508760098258841f004c865420d80262ad2102c01307d90806009883c83ff004c18041fb80263daa0f7c0130da9074e0098f1c839f004c40941cd80263aa20e5c0130b6900860098020838b05940b480470f0d06f614c8002831709bc001416f85b2002a0b3d03f1706128c5c8415f82ce057c0a5871702960d1435285d300ea00441d1416782be059c0a5834b05160d142cc90c50a4e13b42ea8be30e2d057e0b3814b06960a2c0af81d502de055c6988d3305b634aa0b7c34b051601d40c580b082bf004c0af81a102960d2c142834500ea00440ed818b0d863b4c2e585ed0c3a09042da415f802606840b3814b06960a2c1a280750022142435f86c10b32057c12f80b1105207140ec40b183aa055c0588d4282bf052c1a2834b0516059c35f81b3067a068403a806d0b321c34360850902be08a415581cd03aa43b20afc1a102960d142948213000e05bc5518aa102be2a6a0d0c14b0e2d062e2e990d082cf01d40b3816882df001c0b78aa282cf149c0b3814b068a01d400887170d86174c2cd41678026059c2f680750022172c30e85b502960d1435e8240830f42ec87389dc82df001c0048753141105b60b6886f188905b616d82e918d1059e0a5834518a61c5a0aec15d1a1e0b8c684415d85b60ba4685414d829a38ec16d8e36829b0ba41718e34822f045c0a68e6105ca39fa0a6c11705d60b74735411b853a04ca08bcd871aca0b7c6b9402d805a1c541a7401d9c22389c16f8e1a8023052c00388f7022e078c00e801103d214840b28157000a157444681d51a6234ac16d88d6822f052c1b0411188aa000a07bc2930005029e06c81171809007e00981e7014d005e0038b228027052c08d801701ee12fc2d98013003e044207bc007076e03dc7ee81cb0236005c1dd8933127a12bc46688051d92283477e89308223087408840f78e2e03dc08dc14b029a046c0a783b7000e05640ab893d199e23ea0a6c00710d9046e08d814b000e22f4038814c8237052c003811b029b072c70b8005028a223a0a5c02d000503e614b800281330e241ae405d858e0c1c1c48033182605ca025c1fb02dd000e003805d029a03e4584800b0e2a17f40018a2100961acc3fd8adb051e0ed42e3404b829a001c02e80f900161c542fe800314422c240a5815d10fe2b6a001c14d01f2002c0258ce50005012e0a680f90016012c003805d070a05fc18e830b01320ccc1b88edf04a21b0a04cc14d033215a407c800b00960ef40d687590f06065404c814a82bb052c0a680f91612001c02e824f041e0572025c04b01f3001c389805c8097001c02e80f90096002c00380f9041e001c02e80f900962c240a5826502bb001c02e816d1442001c02e887f0c6a000a07cc5271fba05740a68b0900161acc2768f35029e058c2fe800700ba03e4510828f11c2000a07cc8df11c6001c07c805c82bb001c02e802f000e01740ae81cf1fba17f42938b091442002c35984ed1e6a23840a7902082bb3f742fe800700ba057435981d30fc6001457b89b1049e11720aec00b029b001c0a640038dc6001c02e800315b5056e1ae829f1bad0536017805c829701ac003805c817f02fc0614135800e2e2a092c007117504560f38274820702e421c871881e7001c50440ed81da394472b866f1cb103b607686790ce6396a076c0f31ca5030e2f386770cfa3a5a05fc6750cfe3a52058c18b1a6502a60348144811f0b8c6c6402f8e2a00bc01685fc805f1b8c0178005011e02a4371800306fa1c4c0168a17144a036c0708695037a2872054c08f032606e4389802d15a23d84402881d0c4e00b47b08809105a0dec06788050dc6000c1be85270ab61b0c0c385f90ad62b1c83a84af0d9606843448651028a2f5c62b85c48133149c66a817f0d6603f4715863b02c602c2047c6e30152000a016c715011e1c4c1b5802c811f00b41a8800280a303042b58200805b014430c80c30132014426780bf005a25d45338b7712ee2edc2bd81930e2607bc5e486cf17a616f47f484f309f613dc3e98763019a1c9c1c18bbf085603d4506863d17522af4256860100ee1012016c0bf0186026438981ef011e295c5218a69114a1b344c1857902ce2134035875d005a3eca047c4cf032605d408a812516c624941c1871b0d8e0144319813500d61acc26485f9005a03b45b580f5041a023c5ad853b095a040c31e80771529040e29181890e961d4467f87d9109503b624e839b0cb620ac340402d89921acc29383830e3601440a78333061213b40fe810305920c8484880ed043a00b209ac633124a1b1c266851d02b203341e28b6b0d2a03d431e8a9501d62d6c2948a0d186e1b0c2a6843b0cce18240ad412586ea3fa417f8762822b064c2bd84cf17722de408a86cd108621340b3830b1daa1ea43ae806b0fee402c7d985270706033c056814f066605cc2d5842303fa053484f815c822b2ee44c18b78817f02fc06187130015)) (q (ReplayFast.packedGroup 6 0x357c16f8d568413082468582dd1a1d082617582e51a1105c619c8ff482c7051c17e403383c6079c07b402f805e13e401982d9005e13e429380a51312064c4ee8f8710fa06e41b6899913be32c42b686ab20e100be4ee802f09b6058c4dc8ce10d2a02940eb81691ba9058e4ee80a50ece058a019c9b90d6600ca0b1c2c5138e058c4ef856113c226247d389dc806727840b189df0a4e02944c48171138e0b1c019416393c2277410484f91e8602940b1855d13123e9c00989c6841327744f084db0aae02944c48fa71f0e271c1b68f8c840f026c64080f284070014551402f805e27820fdc007128500be0fd8203005e0764664816707cd080e10183f3040607ec00380a51f522622101c02f03f71bec1b5406b80d62d3a0fcce0b1876000207dc3f101f6123a033c5070a12019a0f4c06b16410746067837a838f126c7dc41ab853e03da0d2c06d189903f607e820e80bb1c6c02e41a3803208ea0cec6070435056e1c4815a80c3079403040fd81fa00420cbc1e90d1e072a0c3ce670405060e148826a82db0a14131415d82fe071a083c00716fd007e02b801e813b02740838ce902263462083c10d020d05360858da91a3a0424657409f83ee06f2030c09f00c20082063c6ad0619029600289dc803b121421f4001800226fc05c8e13014a05743d3867d003a052c1d08d8a814b26fc05c80ad052a26fc3d380010172384c3388e15014a08c414f8dee814b0a9468f82a3053e383c6f7839f042100064df82e905b602e42d385c3000205740528e370f4e08f433890ab1cda1db4152878f1a46001c79540a5937e02e41308294800326fc05c85a705b60ba400089bf0366052c1a287a711260a0c16c86710e2e39b436e870b09060d32000c2e905b626fc05c85a70f4e0004449816d0cfa39a437786f5014a031c0978db6800326fc05c85a70506053430b87a7047a170c0a5844103060d14371800109c9060e4df82e905b6052c060818305060a5c0ed87168307075c6db415f82be0ba416d8c6a82bf311c16f8c3a82bb05740af416f98de0b8c61e4001904620947728edd1d3600041344167832615744f9801681b7001c0a586f10e2e0d1434a80750022036c10a87b5045e2e5206dc695002e036c0ab8f611d261042045c3f50115057e68082df1a05047e0038186811f371c0478db08207052c26e8009800e00245ca40e185a60e8a061cde31b7e0ba46c840bf817e352c71382eb1c3502fe05f8d8505d235ba05fc2e705da39f205cc0b9002e0a5c0af40b98de6039204ecda919fa041468e4051800e2a8a026c15f002d00b610c860d066d005e0168075002e0824016c0bf005e01d4003802d164a156c04e8b2700a226e402681930d2a37d40708b1d1642139c8628b1b029e17cc2ed402d852e00b204ec0bf005a01d4003802f00a226e46298c150ca21fac58f4051800a02e40c9802f000e01d406180510a4e134c01686dd000a02e40c9855d00ea001c01788f511f200443878b2506f63d8440285d915aa06bc0a7802b02a203bc58e827b0ad608e404e8b1e81df207425786330355014600280b90326157402880ef03a23d0a077c007005e01d459080e1800a40ac05c405180ea001c01780050172064c02880c3a0622c82028c075000e00bc5928b270d8e00b429380510a7e068c077906e80a3149c016802f000e01d4593800501722c940c586c7023e0db40c9801101c22c74028856b1636147c1d886a10d2a41c41a6402d800e00b403a80bf018603b47d48b2681db1c3c072c02d0689030e03a8007005a2c3205fc005017301d405c8075005e28ca05cc007145102ae0038b0c802b001c5a8400399ba000c03a81c88007000c00a871700923f740208663000e00140b380ab173a2e0c5c8851d02b20f9432d80b915460f6c2048695032d02e600381f902de2c8a00ac7170006012410b40038e2e0054261856f03c616041498217055e000c0818547086e060c11284150cd602fa00ac0150ade0a4c06084750a9e0692055c0051729005600a80b901ca067c13880aa802b3bb438b81e30306030c07683710d5615ac14980c1002a08dc1af8f2281db1aac1b8856b0bba078c22f80151e460d7c10386c2802b00540fa906e8187078c77687170d5643141b8856b09a617742c0824d0042082c0ce8147060a07ec14040bf81da02fc33d80c283f7168c21b81fa859b001c0028b9a85931ab4162c2c706120c1c0228012800717240014115822a000a028c05100050b0e829800284ef09dc001418f831e000a064c0c9000509ae135800284c7098c00141198232000a160c36900050ae657c8002856f318400140af815e000a12cc259000502ee05d8002832f065c00142418482000a04bc09700050abe7e88002842f085c00141df83be000a155cae90005087610e800285432ac4001420d841a000a102c20500050a661878002839b073400141f783ee000a0fec1fd00050a261448002852f0d64001427f84fe000a141c28300050a1e143800284fb09f4001427384e6000a138c271000507d60fa8002852b0a5400142918c7e000a147c291000502de05b8002817b02f40014171851e16f42e3814f108605c2149c643000505ce11181d280670c1c1848173008a00ca060c0c100050316062800285171a7c00142859906000a140c1ff0d8505360a68df91bfa) (ReplayFast.packedGroup 6 0x40403c804f07ea08b40fa809f1ce606146be8087057e1e340ee813f02c9021e000808680f31ccc3c98442804f00040268033010a31e463d8027026e06f407c803b04aa103c20e851504e20802013c0011d1201340428d251c9a04040958cdb0466030404880271c4609fc71e85930f1a110a013c23300aa009c03c872d0e5e3c343b6838a812300041a3408f8b9a065a026c001009a3a32043c39f05463a02026c0011c9a021469282350efa1d1402a81011ba2021c689809301be06d40264087800204bc33f8e88810b0004042800100be048407c8e891c9a0a9433b8e8e810b04a46e84075849239ca032c1311ba1018e1188e7280bf00046e8404d8002052c0c640318002373a015c0010379000e0ea800303b100760e982cb060d005e5c98b8d173602145c240119c9a3a3433a8e8e801b19fc7264001829600740ea8001001a005c05c802b002200c48a48dae806300c4175804c8063379c33d8dea802334f4697867b1a7d00060008163002200ae00e80da802300ac10c800d08ed0006008802b003a003412f803901b6005c000885302d5004600880e50316017c05c8017006234fc1738dc280630044072832b00c600342e1867b1a7a368c30b803080c7005c69782e71b4900c60158227006230fc74d405f817200346c48d930cf63652015c0b9005600740ea800d00bd00ae00e802b064a005a02fcda5009b370433d8dc2805701440b380f2804731243678b52803b05fc008838f01c9004600382970e2a004400a800502ce28e2008c0170c9e1c3c1b5400f83320ea2006c6c10d7a00340a5801d0056003c0a48075038a018a007c01d00560524007860d0d821af4006814b068a013438b80fd06760cf401185110a1a01d40088295010e017c102807b00ca095a02fc01703ae017a043c017018211640eb811f0185008e0a4817d182a05c419c833d00ea004415b80bb05e6008a015c01d001e183436086bd001a052c0768075002200ac1a28f0b0e2e0ce40b880871bba122c28a84d70745021e05883450676013403a821080bf047c26580c28057007400786c10d7a00340a580751c5602c40a381c4803b003c04886bd002e00340d9800f0c0e1b040a580ed00ea0074015853d0dea1a4c1a28717022a076a00ec6bd001a052c10b400f8d821af403a801d01ca1bd4043800f02861ada007c00d0d7a007404380e50d8203b400b807500be057c007405f8d7a007404380e50dea1b0402f400f838a05a400784d91fba04741ef4087803a039438780750392052c00686bd0161018e0bf80b080bf01d40a386b6803b052c00e82970e2d00ae0bc86b6804701d40088017040a09dc2f084871c5202fa00ec0ed0d7a01d400880dc801b00740a5802303aa1604360802b00ea021c616800f05e200347918289017221c40a580ed02fe07e438b86f5052e142c16b85151f1e16a4307840b026e070406940238d7a01d40438f23185a01141fb801d0202008c144827d10e202e400b805f1a6633e46e18dbd0206371a02fc05f1a860614659405f85d633b46968d3f1a72025430b844b016a1cec39f87cb104e3c8200ec0750056052c0768011003a1c3c0708344803b01d40438f23185a1b04007802b051202e413e814b01da1c5c37a829705ae1694307808f001e01d416b85a90b4a142c178800d10e2069c069840b003a018c25e85410cd6017c60082b4803b131c2be8f651802154c189801d0561034e23886ed0a1e0fa4821408780560a2405c827d00ea21c40a5801704a207dc08b860d0d7a1b0438b86f51c56075483881691dda021c08f858d1a7636fc1758de2810f1c5c37a860d027a04cc043805d01d23ff426240878e2e1bbc35e82ad1ec6039c04380d2822f00ac0a580ed034a17b4387834500ea00441698274805701d40158045185a094403a801103460bf2015c0070055034e03a80110c1a07fc86d8429098900ae649811701ca1bc4015807502961c3c7a1800b002e06640698a4b1d4a3b0c4cf40d3802e1d4c069411786561af4015c289017209f403a8871002e05bc08b8891012a185c88787850f121e2c77287cb0e7a209c0158209194235dc6ac8025021e3c8405a8d6d088211241908d6e8413005c05c811704fa224430b828902de025403a88710416084c16f8c9f0492043c1044213878e009408780b50882112422583cf06423602015c017051205bc05c811700ea21c441f802b05d60b740c28cd08057005c144816f005602e408b827d1122185c04a807510e2084c1e38e471cf2043c05a844108920c841e74213812a01d4438801705ca38fc72f8ccd1e46043c1138209800e404a0b7c2090781057e0af816e81db052c2e885cb0b9a173c10980ec842f086c00b42138b3e084c00b821704370754000421380ea07e438b8fdd02d107e63878213068903b6058808f80ea072410980ec8003023c0fc8d9705b6057c000421780ea085c61440b18162005a10bc33b042316e414a41a580ea06920b7c16f18cd040e2258102813f02f404f420f841e10bc5cd8005082203641bd420f973612ec00284110aba04041078b850e52147c40188071daa3c3c0ba844d01c61fdc0a98e0506da2e5c0678b25029e1c5c8928be6841f2e6c25d80050822064c74e8803100a3b542ec87f7019e3aec1d341f985d20b7c0fc420b84160bac16e8e408417))) (q (q (ReplayFast.packedGroup 6 0xcc1b68f110d660b041bd80cf032615740a78161028a13ac0348259005d059e02a80410c02001c0b784b50aba147c2c388071e1e1f5c03b85270d66061a099c00702de01542ae851f0b0e2014764816d037a065204ccac50266026200ec21903ea059c10e819d0039059e139811a803300ec00c82d504c904ce162827902e5046e2d485a30b3a16b413a85a30b5a16a400881cd0341036e02f804081a7377c6f086711b5102fe087809481770aec15e8166813f04e404e802e810b04cc042409b82360a74042c177005d018e031867d0cde034a031c09b0ce2036a02fc05f00c60214121809e80c7092411e80be80bf017c05d823f00c500c6018824b004d05f6124802682bf00ac31180e0814b0fa402a402f814a001c01740a5800e1c3c05281b303260634290817d02be063c36683b11ff640c434a814f09f2431423d818482bf05f405281b3032606340dc828502bd052e05682b8814b001c05240038296000a0ecc14b041d008e0a58022801f052c00740178296005a004c14b001102960a580a4805f052c01741d7829607ea0eac14b073100560a5801483a7052c10a40ab829602aa0e8c14b085d07160a58410837b052c2c741b382960f9a0a0c14b028106ae0a5821e834f052c61941a5829607b20d1c14b127d066e0a581d4832f052c5c5418f8296271a0c6c14b13b906160a589d882fb052c4ef417982962e420b8c14b172905be0a58b9a82db052c5cb416b82962e320b3c14b150505960a5891282c7052c5a5415f829626e20aec14b1649056e0a58b228293052c5254147829628e20a1c14b145104fe0a58b54826b052c5a9412f84020faa094c14b000a2e72092c14b000e2d32077c1930aba265c0db84f509fa1dd42c240d78bb205647bf88c6811b052c2f24055800e052c02a83d7011a035c5a480ef02963ea43878b8681af052c077852100aa0f5c04682c91636025e0ab8ffa811b04940a58b8500aa0f5c0c980ef1ec206e44028b1b103a02345c389eb058902360a580ef00aa0f5c5c2819303722c6c7c3836d125e217c7fa819b0ca219a404687eb077e052c2cf892f012e0a6406b8b7c824b052c5c2805507ae064c0ea80ef0a4215d45a480b11ff642cc8188f610372053c5c08803100a2c6c1ce85d92016111c8928b7c820f07d412f40ef8296001c5c1408d8296041a028c14b03b10106003814b00a23d84402881d0406023454e80ef024a04a43878aa5182a260c020412982963d8440285d914120dec0678f870326081c0948285150504a60a587a302da2a92046c14b01de080c504819300a2157421a8f611f0e0dec401880706da033c76a8f0f1d762a6c25a808d0e1e081c0948a8302ae054c8818145027e2662094cce302b62faa046c0ef029601441018a0906f6033c75d843503aa04a425f81f3011a021a094c14b190a1c5a077c14b00a22a7c0778497040628242ae8193025226640e8814b04060754504819300a2157422d813881df052c54f80ef1536080c50480511d3a201c78788050bb215740c98129133207540ba812f153a04d409f880d217a053c0ab8aa1224a2a0a09fc14b00d2080c50480511d3a200c76a87f7019e075479c4135829614842ae8c7307f606241de8aa1029e26aa097c14b1d3a200c76a87f7019e20142ec855d03262a7c0948999088204d426280ad027103be0a582031412014474e88031daa1fdc06788071e1e20142ec855d032604a44cc81d502ea1484294812f09862a7409a80ad026601a420983fb03122a840778fdd154904d60a58193101a42f4878814f15423d0c552412f8296080c0ea804c825305d4253905f200d04860a582cc80ab052c02a411f8296001409a403382962e6c2268a4e80030004019411d80020aaa088c0010221031600080c4822f0004161411580024432081c001031d03f6000834881f300041ab40a18002028207bc0011e9d03ce00080f881db000431040e9800211b2073c0011dcd0396000906c81c3000414740df8002372a06ec0010df1036e0008e8a81a7000472740c38002363a05fc001197102ee0008e188173000469a40b18002307a04fc0011c05026e0008e48812b000467d409380023662048c0011b4d021e0008cac810b0004663407980020d0a03ac0011b4101960008d1a80c70004721405f8002334a02ac005170501360008dcc8083001c5464027800236e2012c0011841004e000822a801b00046e8814b001a0762008c00101ed0036000800d1d1e393400881bd0cee0cc4744401180020214726800d002238cc15980630002021469280551c9a003474790ad0efa1d1433b8e8904fe019400080851a4a040468981330126052c7a280de8023004c01280011a2602146928e4d001a3a3c080867700223a24128830307ea106c66d807921f10096000800d1d1e3934113867700223a24181841b00ea336a009c001001a00440008041001a3a3c726803318f231ec12885d10be2183c05b82010cee1064744400d800239340198c7918f600947198027001a094414f82a9045a03e474085290082233c0a580b7002639cc1248201194a336a009c0010d7a39cc1cf81e10026057404d400d80023a340128e3300be0a7c07c812f001a3a22013c001004a06ac7194025800237440008027025e344c0988cdb004a393411980851a4a024c07c81bd009a) (ReplayFast.packedGroup 6 0x104000c09102fa00040188227010e009c00f801101e61744010812d0112006415d8059182e07c2010c025003e00846ce8dad0462370a012c021012219f46cd82311b7d007e11380250086007a013c02104b500960488031010e000407088710222172c01385ed0c3a072c165802500ed009e01082bb004e00ec1188d9f0cee366a01dcf2f1b89009e04380010042049c1594025865a0ab404f40018096000400fc0210229000601080190002304460b8231183500663608030800300c443881a5007600041138024800300c401d827f01de027c00f846903ce05ec0188871034a00847c7801900010096777808a804300c4010804b004a21c42f8803b03ca09fc234829b04e204bc0004025844e00c4010804b004a009c43881a50be2174418985bb022e20e2025c0550121008604880310be2012c00885cb03ca089c02f806100c6046c0e580e1006e016c013808f05aa0b2c07b8021017602da030c031009600442e580e1044e17c40f282a700ee046c189808f039603dc1f582d5017602f4030405f8062012c00885cb01c2089c2f881e504a616ec15d812101ca02dc05e826700be0804213405f979a092460d404b806217c4113829d00be021404f804b01dd017e14f82870062017c12980d30cfa19dc6f44063829a04ea018c031012101560be8086804f01dc15382a90122088c01380650062092411e80870186174403180550129018e021825300c6003203bc0ed00f2005202ac105027216ec077404b8056172c2dd4033814a048402a4015800e0052011c08100fa073a00ac04b0066008c00a8005018a0dec06784af094a0374092806b886a058a025c023002a00140cd804c8067008c00a8005033600cc25b804c8067008c00a8005018a0dec0678f61100a1764007819b0aba3cf409c4023804600cc0508099092e00547b088070fae14840a7815702b202ac035804b008201dc30084e3080d012e0ac806b02ae02ac0a782a1025a02bc02540998142056404c806a8143005400280c50aba148405481648133053c0ab9125015500ce0118015000a03140ba8f61100e3c3c70280e302a6053c03580ab224a04f2011c497002a0014062837b019e3d8440287df0aba148404c80230066038c0b580d901aa034409280a5028e125406e842b02ba02cc0a8815502bd00ce0118015000a03147b08805001e04d409080dd024a1c3c072801701ae06c40354023814200cc07280228067005400280c51ec2200c3f28ed5001e0f240928147020d008e00a8005018a028424b81751ec2200c09a81210282008c0198041214e02ac05186ad01de1b0a019c0330432020c12e416b8ca219a43f5812482bb003c41a41079bea0372051c16b002a148403586b3014604947b08005100a066c07a87df010a04ec0b280ad0182125c0a780dd1e860fdc00b83bd0c661142035c00700d5028e00a8521020e03743cd88050fbe028c050870f002e05b41de863302b905b605180a10e1e005c00a8521020e03743cd8809105a126c35985271e6a14f43198fa50d85028e00a810701ba1acc293816d077a1e1c051801682db0054290810701ba1e6c40287df1006126c0ae862d0cb6210436286c706be005a083c0150a4209141de813709420f9408387d7100e3a72083c401080617e403b8107008105ae0ac851d02cb0054002816b018a066c056816506f505ae0028ff90189059e060802e82bf114c22785c107660ca2025c1f50096057a0b2c0cf010901b6036802f01e2066a0b1c0a5091d0406080833e827b04041b940ff820203fa028c10100a100be09e802e827304e4017413b827600ba09ac135005d0486090802e810302040174083810600ba03ec07d005d0306060802e82c312fc0174123824600ba093c127005d04c6098802e825b04b4017407f80fe00ba07ac0f5005d03c6078802e80f701ec01740b7816e00ba05ec0bd005d04ae095802e82bb15640e340e38a3a038a074c29301d1008e37d802280ab108402a4147897a015209fc41300a904de1e58054826b130c02a412189820152040c08100a9020e0418054822f103c02a40ef8836015203ec07d00a9039e292805481cb14a402a40dd800e058a062c007028d0286003813e8133001c0b240018002031204bc17f04dd011e023828503160e2408b82d10a4e039483780e7045e0682023c389050a1b5c7ee8f43008e0282019c60d00a900b650d86ab006600b40248fad1e4500b650d80490bba423427780331de2078c17b802d01ba18140c1402d9de200cc2ee81e3005900ce50d80331de101b609b802e8067149437e401b837e006a016c60503dd006e0e081c3039d005e003801b005e005c0ea816f024207142ae8fa7026a075c04c815d005a001c0eb801703aa05bc09081c50aba3e9c09a809902ba015428f80968037001c0ec4017803601b4003815d024207140b7855d03ae313463281d90ca20744252802f01de033c019801710fa010463a819b030205ec0ab8229028a04ce03480848067001c0b7801b03b200bc0ae8121038a00b6016887d0081006e003803302de001c0f0826d09921a5400d816c80670e5c0038055006605bc2ae851f0b0e201c3eb8121038a075c0ec802f0ffa07441bd83db019e09040204033800e05ac003816f00aa12d42ae851f0b0e20142ec8121038a075c09981670336)) (q (ReplayFast.packedGroup 5 0xa005c001000a066c35681f5018e046401c803f0192026c12b40038aba0dec0a280cf0265000600681d31c560104001800100a201c40434001801a074c003808d0a7e00041ca81ab1c5601040bf80170006068c0788019012e093c0ad800b04420a3403382e100261dcc83881708033001c0008017000600340e9808d0a7e00640fe8049008a056c28282e102e1006671580da8007000c00f8019026204ac00681d3000e03c40d1839502fe02340d580230a7e06442a7819f003600f4282846f02e2091c08f401b82fe001c1ca81a3049e016c02e4003801a074c00381a30072023404b848280031c3c003800d03a6068c0e486ad000206ec04b4001803601040008007001a074c0e48129003e1ab4001811f004a00b401040258ace001c00681d30516005436781991fba05c426680eb019a03940198178804300340e981c9004200ac1ca817f0fe2077a010c007001a074c0e4801f034602f404b40038006030408e810300d9006e00681d303920a8400c8007001a074c00f81a300f601fc00d808c803f014400cc0010082003471581d2801b001c00c806907f205c40da819b02ea064c00080910082007c0418523004202e40c488dd0ea2159c2b487d9032e005c06080e902c20a4c24b8179001a19ec3e04021836a066c00080070122007c15f87911dba01040aa815702b607ac0fa80c2803f06d40cd8091000e006403483f902e205d40c98021009a007c086811300ae06dc04a8763006e41fc2ec81010ad606a407381371fb100860da819b000201040488007003201a41fc8171004202540598105032e01942b58057004a07dc0fa8101027e039c0a384e90d9203fa012c0010186040c01a80de8043125c0da819b00020104003801900d20fe40b88193015a029c0bc8021035e1d5476a87f72096033c1b68bff1f76062c33481a68043001c2b38569032e005c2308fdc803306d40cd81750326001c043809100420064039810901fa03e408781b709aa1d8c2ec90bd035e06a40b88555029e039c2744021800e06d40cd8175004200bc01280c10ace065a010c1b50336021c0ba800700020084037804101220afc3c787390f221dec0c98497004e048c032821920ee024a013c095010a033c07a81b702f21d941f287e9019611fc21880b48043001c04882bf0f221cc404381930042065c2b38025092e04840bc842d004e025487c8363036e014c5e84027892e159c0568123035e01943ad804f0fc200a475f4025832600bc3b0813a804304d40b3401f800e007c2598196803f06d40cd810b092e027401b8007003e12a40bc401f80d610d407d81008033024405f80868023) (q (ReplayFast.packedGroup 3 0x142ae800700060054007864f035a06bc05681110012002c0fa81f702863e540d0837b1f0e033c1b6820d18e9002e290802b0c5a42cc7ca801680130004002855d1ec220142ec80070006003c0d780ad022229ec00a864f003a07a2001c001000a066c7b088050bb2011c0018159017206a40a581688007002400b8001008e001429080070292064c7fd81570005002600080050336062c03a8047012202c41138f61100a2074401855d0aea001c00580090292064c1bd86151bea42c2005cf61100a17642908005000e0564814874f0352052c0a1400380023d8440285d9000a066c003800b028607a40ac90bd015a) (ReplayFast.packedGroup 0 0x4002819b002200047b088050bb2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30705 : (runProg 6 (evenMask 217) (s30705,get4 s30705 0) p30705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h12 h14 h16 h22 h30 h56 h64 h76 h78 h87 h88 h91 h92 h112 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30705 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z928,Z4903,Z928,Z928⟩,⟨Z1858,Z6184,Z1858,Z1858⟩,⟨(R u56 Z2647 56),(R (R Z7424 u88 88) u92 92),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z180,(R Z4196 u22 22),Z180,Z180⟩,⟨Z1128,Z5341,Z1128,Z1128⟩,⟨Z2020,Z6640,Z2020,Z2020⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7772 u30 30),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z353,Z4445,Z353,Z353⟩,⟨Z1352,(R (R Z5494 u22 22) u112 112),Z1352,Z1352⟩,⟨(R u43 Z2225 43),Z6935,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4768,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1601,Z5755,Z1601,Z1601⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7276,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 (R u87 Z979 87) 91),(R (R Z5217 u22 22) u112 112),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1885,(R (R Z6258 u16 16) u30 30),Z1885,Z1885⟩,⟨(R u113 Z2713 113),(R Z7453 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4234 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1188 87),Z5376,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2054,(R Z6754 u92 92),Z2054,Z2054⟩,(R Z2972 u60 60)⟩,⟨⟨Z381,Z4531,Z381,Z381⟩,⟨Z1424,Z5611,Z1424,Z1424⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z7109 u30 30) u88 88),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z3321⟩,⟨⟨(R u109 Z660 109),(R Z4794 u112 112),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5789,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2509 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1002,Z5262,Z1002,Z1002⟩,⟨Z1943,Z6320,Z1943,Z1943⟩,⟨Z2779,(R Z7641 u88 88),Z2779,Z2779⟩⟩,⟨⟨Z289,Z4292,Z289,Z289⟩,⟨Z1254,Z5417,Z1254,Z1254⟩,⟨Z2082,Z6800,Z2082,Z2082⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u1 Z414 1),(R Z4572 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1510,Z5642,Z1510,Z1510⟩,⟨(R u109 Z2319 109),(R Z7185 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3382⟩,⟨⟨Z752,(R Z4833 u112 112),Z752,Z752⟩,⟨Z1746,Z5852,Z1746,Z1746⟩,⟨(R u49 Z2528 49),(R (R Z7357 u16 16) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3982,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1042,(R Z5298 u112 112),Z1042,Z1042⟩,⟨Z1982,(R Z6464 u88 88),Z1982,Z1982⟩,⟨(R u87 Z2828 87),(R Z7693 u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4351 u22 22) u112 112),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1315,(R Z5464 u22 22),Z1315,Z1315⟩,⟨Z2178,Z6869,Z2178,Z2178⟩,(R u109 Z3151 109)⟩,⟨⟨Z495,Z4652,Z495,Z495⟩,⟨Z1563,Z5726,Z1563,Z1563⟩,⟨(R u45 Z2335 45),(R Z7238 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3460⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4867,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1782,Z6024,Z1782,Z1782⟩,⟨(R u49 Z2576 49),(R Z7385 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,Z5198,Z932,Z932⟩,⟨Z1866,Z6216,Z1866,Z1866⟩,⟨(R u124 Z2668 124),(R Z7432 u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z190,Z4211,Z190,Z190⟩,⟨Z1138,(R Z5347 u112 112),Z1138,Z1138⟩,⟨Z2038,Z6676,Z2038,Z2038⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7783 u30 30),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z359,(R Z4450 u112 112),Z359,Z359⟩,⟨(R Z1356 u92 92),(R (R Z5502 u22 22) u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2230 107),(R Z6982 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 Z3241 128)⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4774,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5762,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7295 u16 16) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z990,Z5237,Z990,Z990⟩,⟨Z1889,(R Z6268 u16 16),Z1889,Z1889⟩,⟨(R u113 Z2720 113),(R (R Z7502 u88 88) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4246,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1192 87),Z5391,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u56 Z2059 56),(R (R Z6767 u16 16) u88 88),(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z2979⟩,⟨⟨Z388,Z4548,Z388,Z388⟩,⟨(R (R Z1435 u27 27) u60 60),Z5617,(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7160,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3328⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R Z4802 u22 22),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5809 u112 112),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z7337 u16 16) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1006,Z5268,Z1006,Z1006⟩,⟨Z1959,(R Z6356 u88 88),Z1959,Z1959⟩,⟨(R Z2783 u120 120),(R (R Z7654 u30 30) u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z297 u78 78),Z4312,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u91 Z1283 91),(R Z5436 u22 22),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R (R Z2100 u112 112) u120 120),(R Z6823 u88 88),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u65 Z446 65),Z4596,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1516,Z5708,Z1516,Z1516⟩,⟨(R u109 Z2323 109),(R Z7193 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3399⟩,⟨⟨Z774,Z4850,Z774,Z774⟩,⟨Z1756,(R Z5868 u112 112),Z1756,Z1756⟩,⟨(R u49 Z2532 49),(R (R Z7362 u16 16) u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3633⟩⟩,⟨⟨⟨Z141,Z4000,Z141,Z141⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5306 u112 112),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1988,Z6526,Z1988,Z1988⟩,⟨(R u87 Z2833 87),Z7721,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z330,(R Z4364 u22 22),Z330,Z330⟩,⟨Z1322,(R (R Z5468 u22 22) u112 112),Z1322,Z1322⟩,⟨Z2203,(R Z6885 u16 16),Z2203,Z2203⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4674 u112 112),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R Z1570 u78 78),Z5732,(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7248 u30 30) u92 92),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3467⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4876,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1815 107),Z6048,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2588 49),(R Z7392 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z957 u23 23) u27 27),(R Z5203 u112 112),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1875,(R Z6238 u16 16),Z1875,Z1875⟩,⟨Z2681,Z7438,Z2681,Z2681⟩⟩,⟨⟨Z194,Z4220,Z194,Z194⟩,⟨(R Z1142 u88 88),Z5366,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2046,(R Z6722 u30 30),Z2046,Z2046⟩,⟨(R u113 Z2937 113),Z7833,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z366,Z4468,Z366,Z366⟩,⟨(R u91 Z1398 91),Z5600,(R u91 Z1398 91),(R u91 Z1398 91)⟩,⟨(R u107 Z2237 107),(R Z7003 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u128 Z3294 128)⟩,⟨⟨Z618,Z4782,Z618,Z618⟩,⟨(R u87 Z1613 87),(R Z5769 u112 112),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2493 49),(R Z7301 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3831,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z994,Z5241,Z994,Z994⟩,⟨(R u45 Z1905 45),(R Z6284 u16 16),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u56 Z2745 56),(R Z7526 u92 92),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u14 Z258 14),(R Z4253 u22 22),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5398 u112 112),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2064,(R Z6775 u16 16),Z2064,Z2064⟩,(R u124 Z2987 124)⟩,⟨⟨Z397,Z4556,Z397,Z397⟩,⟨(R Z1489 u30 30),(R Z5627 u112 112),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2309 45),(R Z7177 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3353⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R (R Z4808 u22 22) u112 112),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨Z1678,(R Z5823 u112 112),Z1678,Z1678⟩,⟨(R u113 Z2519 113),(R (R Z7343 u16 16) u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3608⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1019,(R Z5280 u112 112),Z1019,Z1019⟩,⟨Z1966,Z6384,Z1966,Z1966⟩,⟨Z2787,(R Z7673 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z302,(R Z4330 u22 22),Z302,Z302⟩,⟨(R u91 Z1292 91),(R Z5442 u22 22),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6837,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4625,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1547,(R Z5712 u112 112),Z1547,Z1547⟩,⟨(R u109 Z2327 109),(R Z7217 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3436⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R Z4854 u112 112),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1771,Z5972,Z1771,Z1771⟩,⟨(R u113 Z2552 113),(R (R Z7366 u16 16) u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4024,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u87 Z1071 87),(R Z5317 u22 22),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1992,(R Z6572 u30 30),Z1992,Z1992⟩,⟨(R u56 Z2844 56),(R (R Z7736 u30 30) u92 92),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u87 Z334 87),Z4427,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1338,(R (R Z5476 u22 22) u112 112),Z1338,Z1338⟩,⟨(R u43 Z2212 43),(R Z6907 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u128 Z3197 128)⟩,⟨⟨Z512,Z4690,Z512,Z512⟩,⟨Z1576,(R Z5738 u112 112),Z1576,Z1576⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z7252 u92 92),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3493⟩,⟨⟨Z907,Z4882,Z907,Z907⟩,⟨(R u107 Z1828 107),(R Z6108 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2605 113),(R Z7401 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3773,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 (R u87 Z967 87) 91),(R Z5211 u22 22),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1880,(R (R Z6248 u16 16) u88 88),Z1880,Z1880⟩,⟨(R u49 Z2694 49),(R (R Z7444 u30 30) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4230,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1147 u88 88),Z5372,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2050,Z6742,Z2050,Z2050⟩,Z2963⟩,⟨⟨(R Z377 u16 16),Z4524,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R (R u91 Z1409 91) u92 92) u123 123),Z5607,(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R (R u91 Z1409 91) u92 92) u123 123)⟩,⟨(R u43 Z2243 43),(R (R Z7056 u16 16) u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3317⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4789,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u91 Z1617 91),Z5778,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u49 Z2499 49),(R (R Z7311 u16 16) u30 30),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3849,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z998,Z5258,Z998,Z998⟩,⟨(R u109 Z1925 109),Z6306,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2769,(R (R Z7588 u30 30) u92 92),Z2769,Z2769⟩⟩,⟨⟨Z277,Z4272,Z277,Z277⟩,⟨(R u56 Z1219 56),Z5406,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2068 56),(R Z6784 u30 30),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u43 Z3011 43)⟩,⟨⟨(R Z403 u88 88),Z4566,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1493,(R Z5633 u112 112),Z1493,Z1493⟩,⟨(R u109 Z2313 109),(R Z7181 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3373⟩,⟨⟨(R Z747 u16 16),Z4828,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5831 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2524 49),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5290,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1973,Z6432,Z1973,Z1973⟩,⟨(R u56 Z2793 56),(R Z7679 u88 88),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z309,(R Z4346 u22 22),Z309,Z309⟩,⟨Z1307,(R Z5458 u22 22),Z1307,Z1307⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6850 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z4630 u112 112),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1554,Z5719,Z1554,Z1554⟩,⟨(R u45 Z2331 45),(R (R Z7228 u88 88) u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3454⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u112 112),Z4860,(R (R (R Z829 u76 76) u78 78) u112 112),(R (R (R Z829 u76 76) u78 78) u112 112)⟩,⟨Z1776,Z6000,Z1776,Z1776⟩,⟨(R u113 Z2556 113),(R Z7373 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3656⟩⟩,⟨⟨⟨Z164,(R Z4032 u112 112),Z164,Z164⟩,⟨(R u87 Z1083 87),(R Z5321 u22 22),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1996,(R Z6586 u30 30),Z1996,Z1996⟩,⟨(R u56 Z2852 56),(R Z7752 u92 92),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u87 Z343 87),Z4431,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1342,(R Z5486 u22 22),Z1342,Z1342⟩,⟨(R u43 Z2221 43),(R (R Z6922 u16 16) u92 92),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3209⟩,⟨⟨(R u107 Z551 107),(R Z4706 u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z5746 u112 112),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7257 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3500⟩,⟨⟨Z923,Z4892,Z923,Z923⟩,⟨Z1841,Z6148,Z1841,Z1841⟩,⟨Z2628,Z7412,Z2628,Z2628⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3758,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z929,(R Z5193 u22 22),Z929,Z929⟩,⟨Z1859,(R Z6194 u92 92),Z1859,Z1859⟩,⟨(R Z2652 u60 60),(R (R Z7425 u30 30) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z186,Z4204,Z186,Z186⟩,⟨Z1129,Z5342,Z1129,Z1129⟩,⟨Z2021,Z6648,Z2021,Z2021⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7774 u30 30),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z354,Z4447,Z354,Z354⟩,⟨Z1353,(R Z5497 u22 22),Z1353,Z1353⟩,⟨(R u107 Z2226 107),Z6944,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u12 Z573 12),(R Z4769 u22 22),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u91 (R u87 Z1603 87) 91),(R Z5756 u112 112),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R Z2456 u64 64),Z7280,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3519⟩⟩,⟨⟨⟨Z35,Z3810,Z35,Z35⟩,⟨(R u91 (R u87 Z980 87) 91),(R Z5220 u22 22),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1886,(R (R Z6259 u16 16) u30 30),Z1886,Z1886⟩,⟨(R u113 Z2714 113),(R Z7457 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4235 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1189 87),(R Z5377 u112 112),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u56 Z2055 56),(R Z6755 u30 30),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u124 Z2973 124)⟩,⟨⟨Z383,Z4532,Z383,Z383⟩,⟨(R u12 Z1425 12),(R Z5612 u112 112),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z7126,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z3322⟩,⟨⟨(R u109 Z663 109),Z4797,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5791 u112 112),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2511 113),(R Z7327 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1003,(R Z5263 u112 112),Z1003,Z1003⟩,⟨Z1949,Z6332,Z1949,Z1949⟩,⟨Z2780,(R (R (R Z7643 u30 30) u88 88) u92 92),Z2780,Z2780⟩⟩,⟨⟨Z292,(R Z4294 u112 112),Z292,Z292⟩,⟨Z1260,(R Z5432 u22 22),Z1260,Z1260⟩,⟨Z2088,Z6812,Z2088,Z2088⟩,(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩,⟨⟨(R u65 Z434 65),Z4582,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1513,(R Z5645 u112 112),Z1513,Z1513⟩,⟨(R u109 Z2320 109),(R Z7186 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3384⟩,⟨⟨Z753,Z4836,Z753,Z753⟩,⟨Z1749,(R Z5855 u112 112),Z1749,Z1749⟩,⟨(R u49 Z2529 49),(R (R Z7358 u16 16) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3984,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1062,Z5301,Z1062,Z1062⟩,⟨Z1984,(R Z6476 u88 88),Z1984,Z1984⟩,⟨Z2830,(R Z7695 u92 92),Z2830,Z2830⟩⟩,⟨⟨(R Z326 u23 23),(R (R Z4352 u22 22) u112 112),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1316,(R Z5465 u22 22),Z1316,Z1316⟩,⟨Z2200,Z6870,Z2200,Z2200⟩,Z3158⟩,⟨⟨Z505,(R Z4656 u112 112),Z505,Z505⟩,⟨Z1567,(R Z5727 u112 112),Z1567,Z1567⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7239 u30 30),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3462⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4870,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1784,Z6032,Z1784,Z1784⟩,⟨(R u49 Z2577 49),(R Z7386 u16 16),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z933,Z5200,Z933,Z933⟩,⟨Z1869,Z6218,Z1869,Z1869⟩,⟨(R u124 Z2669 124),(R Z7434 u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z191 u76 76),Z4212,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1139,Z5350,Z1139,Z1139⟩,⟨Z2041,Z6684,Z2041,Z2041⟩,⟨(R u49 Z2895 49),(R Z7784 u30 30),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z360,(R Z4451 u112 112),Z360,Z360⟩,⟨(R Z1357 u92 92),(R Z5508 u22 22),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2232 107),Z6990,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u128 Z3246 128)⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4776,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u91 Z1610 91),(R Z5763 u112 112),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7296 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z991,Z5238,Z991,Z991⟩,⟨Z1890,(R Z6272 u16 16),Z1890,Z1890⟩,⟨Z2731,(R Z7506 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z244,Z4248,Z244,Z244⟩,⟨(R u87 Z1193 87),(R Z5392 u112 112),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2060,(R (R Z6769 u16 16) u92 92),Z2060,Z2060⟩,(R u124 Z2984 124)⟩,⟨⟨Z390,Z4550,Z390,Z390⟩,⟨Z1466,Z5619,Z1466,Z1466⟩,⟨(R u45 Z2299 45),(R Z7173 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3339⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R Z4803 u22 22),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R u128 Z1661 128),(R Z5810 u112 112),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u113 Z2516 113),(R (R Z7338 u16 16) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3591⟩⟩,⟨⟨⟨Z87,Z3877,Z87,Z87⟩,⟨Z1007,Z5271,Z1007,Z1007⟩,⟨Z1962,(R Z6364 u92 92),Z1962,Z1962⟩,⟨(R Z2784 u120 120),(R (R Z7655 u30 30) u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4320 u22 22),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u91 Z1284 91),(R Z5437 u22 22),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R (R Z2101 u112 112) u120 120),(R Z6824 u88 88),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u65 Z449 65),(R Z4604 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1517,Z5709,Z1517,Z1517⟩,⟨(R u109 Z2324 109),Z7196,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3432⟩,⟨⟨Z775,Z4851,Z775,Z775⟩,⟨Z1768,Z5964,Z1768,Z1768⟩,⟨(R u113 Z2549 113),(R (R Z7363 u16 16) u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4008,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R Z1067 u22 22),Z5312,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1989,Z6528,Z1989,Z1989⟩,⟨(R Z2834 u120 120),Z7728,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z331,(R Z4368 u22 22),Z331,Z331⟩,⟨Z1323,(R Z5471 u22 22),Z1323,Z1323⟩,⟨Z2204,(R Z6892 u30 30),Z2204,Z2204⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z509 u76 76),(R Z4676 u112 112),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1571 u78 78),(R Z5733 u112 112),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 Z2360 109),(R Z7249 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3488⟩,⟨⟨(R Z904 u22 22),Z4877,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u107 Z1818 107),(R Z6068 u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2600,(R Z7393 u16 16),Z2600,Z2600⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3767,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z958 u23 23) u27 27),Z5206,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1876,(R Z6240 u16 16),Z1876,Z1876⟩,⟨(R u49 Z2682 49),Z7440,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4224,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1143 u88 88),Z5367,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2047,Z6725,Z2047,Z2047⟩,⟨(R Z2942 u123 123),Z7834,(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨Z369,Z4513,Z369,Z369⟩,⟨(R u91 Z1400 91),Z5602,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u107 Z2239 107),(R Z7005 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4783,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1614,Z5772,Z1614,Z1614⟩,⟨(R u49 Z2495 49),(R Z7302 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3842,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z995,(R Z5242 u112 112),Z995,Z995⟩,⟨Z1913,(R Z6288 u16 16),Z1913,Z1913⟩,⟨(R u56 Z2748 56),(R Z7535 u30 30),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4254 u22 22),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5401,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u56 Z2065 56),(R Z6777 u16 16),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u124 Z2988 124)⟩,⟨⟨(R Z400 u88 88),Z4560,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1490 u30 30),Z5630,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2310 45),(R (R Z7178 u16 16) u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3357⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R Z4811 u22 22),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5826,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2520 113),(R (R Z7344 u16 16) u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1025,Z5283,Z1025,Z1025⟩,⟨Z1967,(R Z6416 u30 30),Z1967,Z1967⟩,⟨(R u56 Z2789 56),(R Z7674 u88 88),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z304,(R Z4332 u22 22),Z304,Z304⟩,⟨(R u91 Z1293 91),(R Z5454 u22 22),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6839 u30 30) u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u14 Z466 14),Z4626,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1549,Z5715,Z1549,Z1549⟩,⟨(R u109 Z2328 109),(R Z7218 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3439⟩,⟨⟨(R (R (R Z825 u76 76) u78 78) u112 112),Z4857,(R (R (R Z825 u76 76) u78 78) u112 112),(R (R (R Z825 u76 76) u78 78) u112 112)⟩,⟨Z1772,(R Z5984 u88 88),Z1772,Z1772⟩,⟨(R u113 Z2553 113),(R (R Z7367 u16 16) u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4026,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u87 Z1072 87),(R Z5318 u22 22),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1993,(R Z6576 u30 30),Z1993,Z1993⟩,⟨(R u56 Z2846 56),(R (R Z7737 u30 30) u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z335,Z4428,Z335,Z335⟩,⟨Z1339,(R Z5479 u22 22),Z1339,Z1339⟩,⟨(R u43 Z2213 43),Z6914,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u128 Z3199 128)⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4692,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1582,Z5741,Z1582,Z1582⟩,⟨Z2382,(R Z7253 u92 92),Z2382,Z2382⟩,Z3495⟩,⟨⟨(R Z908 u22 22),Z4883,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1833,(R Z6124 u88 88),Z1833,Z1833⟩,⟨(R u113 Z2613 113),(R Z7402 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3792,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z969 87),(R Z5212 u22 22),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1882,(R (R Z6254 u16 16) u92 92),Z1882,Z1882⟩,⟨(R u49 Z2700 49),(R Z7447 u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u1 Z211 1),Z4231,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u87 Z1185 87),Z5373,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2051,(R Z6748 u16 16),Z2051,Z2051⟩,Z2965⟩,⟨⟨(R Z378 u16 16),Z4528,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R (R u91 Z1410 91) u92 92) u123 123),Z5608,(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R (R u91 Z1410 91) u92 92) u123 123)⟩,⟨(R u43 Z2244 43),(R (R Z7059 u16 16) u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3318⟩,⟨⟨(R u45 Z634 45),Z4791,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1618 87),(R Z5781 u112 112),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2505 49),(R Z7314 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,Z5259,Z999,Z999⟩,⟨(R u109 Z1930 109),Z6308,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2770,(R Z7595 u92 92),Z2770,Z2770⟩⟩,⟨⟨Z283,Z4274,Z283,Z283⟩,⟨(R u56 Z1220 56),Z5407,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2069 56),Z6787,(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u43 Z3016 43)⟩,⟨⟨(R Z404 u88 88),Z4567,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1497,Z5636,Z1497,Z1497⟩,⟨(R u109 Z2315 109),(R Z7182 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3375⟩,⟨⟨(R Z748 u16 16),Z4830,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5837,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z7354 u16 16) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1038 u88 88),Z5292,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1975,Z6444,Z1975,Z1975⟩,⟨(R u56 Z2795 56),(R Z7682 u88 88),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z315,(R Z4348 u22 22),Z315,Z315⟩,⟨Z1309,(R (R Z5459 u22 22) u112 112),Z1309,Z1309⟩,⟨Z2155,(R Z6852 u30 30),Z2155,Z2155⟩,(R u109 Z3145 109)⟩,⟨⟨(R u12 Z475 12),(R Z4632 u112 112),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1556,(R Z5720 u112 112),Z1556,Z1556⟩,⟨(R u45 Z2332 45),(R (R Z7229 u30 30) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3455⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4862,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1778,Z6006,Z1778,Z1778⟩,⟨(R u113 Z2557 113),(R Z7374 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3668⟩⟩,⟨⟨⟨Z173,Z4044,Z173,Z173⟩,⟨Z1093,(R (R Z5322 u22 22) u112 112),Z1093,Z1093⟩,⟨Z2012,(R Z6588 u30 30),Z2012,Z2012⟩,⟨(R u56 Z2853 56),(R Z7755 u92 92),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u87 Z345 87),Z4432,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1343,(R Z5487 u22 22),Z1343,Z1343⟩,⟨(R u43 Z2222 43),(R (R Z6923 u16 16) u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3211⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z4708 u112 112),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R (R Z1598 u23 23) u27 27),Z5752,(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7260 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3501⟩,⟨⟨Z924,Z4893,Z924,Z924⟩,⟨Z1847,Z6152,Z1847,Z1847⟩,⟨(R u56 Z2634 56),(R Z7413 u92 92),(R u56 Z2634 56),(R u56 Z2634 56)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3759,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z930,Z5195,Z930,Z930⟩,⟨Z1862,(R Z6200 u30 30),Z1862,Z1862⟩,⟨(R u124 Z2662 124),(R Z7428 u88 88),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z188 u76 76),Z4209,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1130,Z5344,Z1130,Z1130⟩,⟨Z2025,Z6656,Z2025,Z2025⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7778 u30 30),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z356,Z4448,Z356,Z356⟩,⟨(R Z1354 u92 92),(R Z5498 u22 22),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2227 107),(R (R Z6973 u30 30) u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u12 Z579 12),Z4771,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u91 Z1604 91),Z5759,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R Z2457 u16 16),Z7281,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3813,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z982 91),(R Z5221 u22 22),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1887,(R (R Z6260 u16 16) u30 30),Z1887,Z1887⟩,⟨(R u113 Z2718 113),(R Z7459 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4236 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1190 87),Z5380,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u56 Z2057 56),Z6758,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u124 Z2975 124)⟩,⟨⟨Z384,(R Z4536 u112 112),Z384,Z384⟩,⟨(R u12 Z1427 12),Z5615,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u107 Z2270 107),(R Z7141 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3325⟩,⟨⟨(R u109 Z664 109),Z4798,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5797 u112 112),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2512 113),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1004,Z5266,Z1004,Z1004⟩,⟨Z1950,Z6342,Z1950,Z1950⟩,⟨(R Z2781 u120 120),(R (R Z7647 u88 88) u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4296 u112 112),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1278 u27 27),(R Z5433 u22 22),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R (R Z2096 u112 112) u120 120),(R (R Z6819 u88 88) u92 92),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,Z3105⟩,⟨⟨(R u65 Z437 65),Z4584,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1514,(R Z5646 u112 112),Z1514,Z1514⟩,⟨(R u109 Z2321 109),Z7191,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3388⟩,⟨⟨Z772,Z4837,Z772,Z772⟩,⟨Z1754,(R Z5856 u112 112),Z1754,Z1754⟩,⟨(R u49 Z2530 49),(R (R Z7359 u16 16) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3992 u22 22),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1063 u22 22) u23 23),Z5302,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1985,(R Z6484 u88 88),Z1985,Z1985⟩,⟨(R u87 Z2831 87),(R Z7697 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z328,(R Z4361 u22 22),Z328,Z328⟩,⟨Z1317,(R Z5466 u22 22),Z1317,Z1317⟩,⟨Z2201,Z6871,Z2201,Z2201⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4668,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1568 u78 78),Z5730,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u45 Z2337 45),Z7244,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3464⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4871 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1789 43),Z6034,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2578 49),(R Z7388 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,Z5201,Z934,Z934⟩,⟨Z1870,Z6220,Z1870,Z1870⟩,⟨(R u124 Z2674 124),(R Z7435 u30 30),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z192 u76 76),Z4214,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1140,Z5363,Z1140,Z1140⟩,⟨Z2043,Z6696,Z2043,Z2043⟩,⟨(R u49 Z2902 49),(R Z7787 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z363,(R Z4452 u112 112),Z363,Z363⟩,⟨(R Z1359 u92 92),Z5598,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2234 107),(R (R Z6992 u30 30) u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3263 u123 123)⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4778,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u91 Z1611 91),Z5766,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u49 Z2490 49),(R (R Z7297 u16 16) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z992,Z5239,Z992,Z992⟩,⟨(R u45 Z1892 45),(R Z6276 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2734,(R Z7507 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z247,Z4250,Z247,Z247⟩,⟨(R u87 Z1194 87),Z5396,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u56 Z2061 56),(R (R Z6770 u16 16) u30 30),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u124 Z2985 124)⟩,⟨⟨Z392,Z4552,Z392,Z392⟩,⟨Z1477,(R Z5620 u112 112),Z1477,Z1477⟩,⟨(R u45 Z2300 45),(R Z7175 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3351⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R Z4805 u22 22),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨(R u128 Z1667 128),Z5817,(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R u113 Z2517 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3595⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,⟨Z1009,(R Z5272 u112 112),Z1009,Z1009⟩,⟨Z1964,(R Z6368 u30 30),Z1964,Z1964⟩,⟨Z2785,(R (R Z7656 u30 30) u88 88),Z2785,Z2785⟩⟩,⟨⟨(R Z299 u78 78),(R Z4325 u22 22),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1286,(R (R Z5438 u22 22) u112 112),Z1286,Z1286⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6829 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u45 Z3115 45)⟩,⟨⟨Z455,Z4616,Z455,Z455⟩,⟨Z1518,Z5710,Z1518,Z1518⟩,⟨(R u109 Z2325 109),Z7200,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3433⟩,⟨⟨Z776,Z4852,Z776,Z776⟩,⟨Z1769,(R Z5966 u16 16),Z1769,Z1769⟩,⟨(R u113 Z2550 113),(R (R Z7364 u16 16) u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4012,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R Z1068 u23 23),(R Z5314 u22 22),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1990,(R Z6552 u92 92),Z1990,Z1990⟩,⟨(R u56 Z2841 56),Z7730,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u87 Z332 87),Z4425,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1327,(R Z5472 u22 22),Z1327,Z1327⟩,⟨Z2205,(R Z6901 u16 16),Z2205,Z2205⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z510 u78 78),Z4686,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1572,Z5736,Z1572,Z1572⟩,⟨(R u109 Z2361 109),(R Z7250 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3489⟩,⟨⟨(R Z905 u22 22),(R Z4878 u112 112),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u107 Z1819 107),Z6084,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2602 113),(R Z7399 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3769,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z959 u23 23),Z5207,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1877,(R Z6244 u16 16),Z1877,Z1877⟩,⟨(R u49 Z2687 49),Z7441,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4228,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1144 u88 88),(R Z5368 u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2048,(R Z6732 u16 16),Z2048,Z2048⟩,⟨Z2946,Z7837,Z2946,Z2946⟩⟩,⟨⟨Z372,Z4516,Z372,Z372⟩,⟨(R u91 Z1403 91),(R Z5603 u112 112),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R (R u107 Z2241 107) u123 123),Z7024,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R Z4784 u22 22),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z5774 u112 112),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u49 Z2496 49),(R Z7303 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3845,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z996,Z5245,Z996,Z996⟩,⟨(R u109 Z1918 109),Z6296,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2759 u22 22),(R Z7578 u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4255 u22 22),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5402,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u56 Z2066 56),(R Z6781 u88 88),(R u56 Z2066 56),(R u56 Z2066 56)⟩,Z2991⟩,⟨⟨Z401,Z4564,Z401,Z401⟩,⟨(R Z1491 u30 30),Z5631,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2311 45),(R (R Z7179 u16 16) u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3359⟩,⟨⟨Z724,(R Z4812 u22 22),Z724,Z724⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5827,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2521 113),(R Z7347 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3882,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1031,Z5286,Z1031,Z1031⟩,⟨Z1969,Z6424,Z1969,Z1969⟩,⟨(R u56 Z2790 56),(R Z7675 u88 88),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z305,(R Z4340 u22 22),Z305,Z305⟩,⟨(R u91 Z1296 91),(R Z5455 u22 22),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6842 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4627,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1550,Z5716,Z1550,Z1550⟩,⟨Z2329,Z7225,Z2329,Z2329⟩,Z3451⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u112 112),Z4858,(R (R (R Z826 u76 76) u78 78) u112 112),(R (R (R Z826 u76 76) u78 78) u112 112)⟩,⟨Z1774,(R Z5992 u92 92),Z1774,Z1774⟩,⟨(R u113 Z2554 113),(R (R Z7368 u16 16) u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3653⟩⟩,⟨⟨⟨Z160,Z4028,Z160,Z160⟩,⟨Z1077,(R Z5319 u22 22),Z1077,Z1077⟩,⟨Z1994,(R Z6580 u30 30),Z1994,Z1994⟩,⟨(R u56 Z2847 56),(R (R Z7738 u30 30) u92 92),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u87 Z336 87),Z4429,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1340,(R Z5482 u22 22),Z1340,Z1340⟩,⟨(R u43 Z2214 43),Z6915,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u128 Z3200 128)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z4702 u112 112),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1588,Z5742,Z1588,Z1588⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7254 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3496⟩,⟨⟨Z920,Z4887,Z920,Z920⟩,⟨Z1837,(R Z6136 u30 30),Z1837,Z1837⟩,⟨(R u113 Z2614 113),Z7405,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3793,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z970 91),(R Z5214 u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1883,(R (R Z6256 u16 16) u92 92),Z1883,Z1883⟩,⟨(R u113 Z2708 113),(R Z7448 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4232,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1186 87),Z5374,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u56 Z2052 56),(R Z6752 u88 88),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R Z2968 u60 60)⟩,⟨⟨(R Z379 u16 16),Z4529,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R (R u91 Z1411 91) u92 92) u123 123),Z5609,(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R (R u91 Z1411 91) u92 92) u123 123)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7062 u16 16),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,Z3319⟩,⟨⟨(R u109 Z657 109),Z4792,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1625,(R Z5782 u112 112),Z1625,Z1625⟩,⟨(R u113 Z2507 113),(R Z7316 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1000,Z5260,Z1000,Z1000⟩,⟨(R u109 Z1931 109),(R Z6312 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2777,(R Z7601 u30 30),Z2777,Z2777⟩⟩,⟨⟨Z285,Z4276,Z285,Z285⟩,⟨(R u56 Z1221 56),(R Z5410 u112 112),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2076,(R Z6796 u92 92),Z2076,Z2076⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R Z405 u88 88),Z4568,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1498,(R Z5638 u112 112),Z1498,Z1498⟩,⟨(R u109 Z2316 109),(R Z7183 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3378⟩,⟨⟨(R Z749 u16 16),Z4831,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1731,(R Z5838 u112 112),Z1731,Z1731⟩,⟨(R u49 Z2526 49),(R (R Z7355 u16 16) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3906,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5293 u112 112),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1979,(R (R Z6456 u88 88) u92 92),Z1979,Z1979⟩,⟨Z2804,(R (R Z7688 u30 30) u92 92),Z2804,Z2804⟩⟩,⟨⟨Z318,(R (R Z4349 u22 22) u112 112),Z318,Z318⟩,⟨Z1310,(R Z5462 u22 22),Z1310,Z1310⟩,⟨Z2175,Z6857,Z2175,Z2175⟩,(R u109 Z3147 109)⟩,⟨⟨(R u14 Z477 14),Z4644,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1558,Z5723,Z1558,Z1558⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7235 u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3456⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4863 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1780,Z6008,Z1780,Z1780⟩,⟨(R u113 Z2558 113),(R Z7383 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3671⟩⟩,⟨⟨⟨Z174,Z4048,Z174,Z174⟩,⟨Z1126,(R Z5325 u22 22),Z1126,Z1126⟩,⟨Z2017,(R Z6592 u30 30),Z2017,Z2017⟩,⟨(R u56 Z2856 56),(R Z7757 u92 92),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u87 Z346 87),Z4440,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1350,(R Z5488 u22 22),Z1350,Z1350⟩,⟨(R u43 Z2223 43),(R Z6926 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3229⟩,⟨⟨(R u107 Z556 107),Z4730,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u91 Z1599 91),Z5753,(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7261 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3505⟩,⟨⟨Z926,(R Z4896 u112 112),Z926,Z926⟩,⟨Z1850,Z6156,Z1850,Z1850⟩,⟨(R u56 Z2635 56),Z7421,(R u56 Z2635 56),(R u56 Z2635 56)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3760,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z931,Z5197,Z931,Z931⟩,⟨Z1863,Z6210,Z1863,Z1863⟩,⟨(R u124 Z2663 124),(R Z7429 u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z189 u76 76),Z4210,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1131,Z5346,Z1131,Z1131⟩,⟨Z2032,Z6660,Z2032,Z2032⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7779 u30 30),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z357,(R Z4449 u112 112),Z357,Z357⟩,⟨(R Z1355 u92 92),(R (R Z5501 u22 22) u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2228 107),(R Z6978 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u128 Z3239 128)⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4773,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u87 Z1606 87),Z5760,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7288,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3817,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,Z5236,Z989,Z989⟩,⟨Z1888,(R Z6264 u16 16),Z1888,Z1888⟩,⟨(R u113 Z2719 113),Z7477,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4245,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1191 87),Z5381,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2058,Z6762,Z2058,Z2058⟩,(R u124 Z2976 124)⟩,⟨⟨Z386,Z4546,Z386,Z386⟩,⟨(R u12 Z1430 12),Z5616,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7159,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3327⟩,⟨⟨(R Z665 u78 78),(R Z4800 u22 22),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5802 u112 112),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1005,Z5267,Z1005,Z1005⟩,⟨Z1953,Z6344,Z1953,Z1953⟩,⟨(R Z2782 u120 120),(R (R Z7650 u88 88) u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z295 u78 78),Z4308,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u91 Z1281 91),(R Z5435 u22 22),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R (R Z2099 u112 112) u120 120),(R (R Z6820 u30 30) u88 88),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u65 Z440 65),Z4588,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1515,Z5652,Z1515,Z1515⟩,⟨(R u109 Z2322 109),(R Z7192 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3395⟩,⟨⟨Z773,Z4849,Z773,Z773⟩,⟨Z1755,Z5862,Z1755,Z1755⟩,⟨(R u49 Z2531 49),(R (R Z7360 u16 16) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3632⟩⟩,⟨⟨⟨Z139,Z3998,Z139,Z139⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z5305 u112 112),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1986,(R Z6496 u92 92),Z1986,Z1986⟩,⟨(R u87 Z2832 87),(R Z7703 u30 30),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4362 u22 22),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1321,(R Z5467 u22 22),Z1321,Z1321⟩,⟨Z2202,Z6872,Z2202,Z2202⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4672,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1569 u78 78),Z5731,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7246,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3465⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4874,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1801 43),(R Z6040 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2579 49),(R Z7390 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,Z5202,Z936,Z936⟩,⟨Z1873,(R Z6236 u16 16),Z1873,Z1873⟩,⟨(R Z2677 u120 120),Z7436,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z193 u76 76),Z4216,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1141,Z5365,Z1141,Z1141⟩,⟨Z2044,(R Z6715 u16 16),Z2044,Z2044⟩,⟨(R u113 Z2928 113),(R Z7791 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z365,Z4464,Z365,Z365⟩,⟨(R u91 Z1397 91),Z5599,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u107 Z2235 107),(R Z6999 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4779 u112 112),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u87 Z1612 87),Z5768,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2491 49),(R (R Z7298 u16 16) u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z993,Z5240,Z993,Z993⟩,⟨(R u45 Z1904 45),(R Z6280 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u56 Z2736 56),(R (R Z7522 u30 30) u92 92),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u14 Z249 14),Z4252,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5397,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u56 Z2063 56),(R Z6773 u16 16),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u124 Z2986 124)⟩,⟨⟨Z394,Z4554,Z394,Z394⟩,⟨Z1481,Z5626,Z1481,Z1481⟩,⟨(R u45 Z2301 45),(R (R Z7176 u16 16) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3352⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R Z4807 u22 22),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨(R (R Z1672 u88 88) u92 92),(R Z5818 u112 112),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u113 Z2518 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3606⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3879,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1012,Z5275,Z1012,Z1012⟩,⟨Z1965,Z6380,Z1965,Z1965⟩,⟨(R Z2786 u120 120),(R (R Z7657 u30 30) u88 88),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z300,(R Z4328 u22 22),Z300,Z300⟩,⟨Z1287,(R Z5441 u22 22),Z1287,Z1287⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6833,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u45 Z3121 45)⟩,⟨⟨Z459,Z4620,Z459,Z459⟩,⟨Z1546,Z5711,Z1546,Z1546⟩,⟨(R u109 Z2326 109),Z7216,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3434⟩,⟨⟨Z811,Z4853,Z811,Z811⟩,⟨Z1770,(R Z5968 u16 16),Z1770,Z1770⟩,⟨(R u113 Z2551 113),(R (R Z7365 u16 16) u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4020,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u87 Z1070 87),(R Z5316 u22 22),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1991,(R Z6564 u92 92),Z1991,Z1991⟩,⟨(R u56 Z2843 56),(R (R Z7733 u30 30) u92 92),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z333,Z4426,Z333,Z333⟩,⟨(R Z1333 u30 30),(R Z5473 u22 22),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2206,Z6906,Z2206,Z2206⟩,(R u128 Z3188 128)⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4688,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1575,Z5737,Z1575,Z1575⟩,⟨(R u109 Z2363 109),(R Z7251 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3491⟩,⟨⟨(R Z906 u22 22),Z4881,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u107 Z1827 107),Z6092,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2604 113),Z7400,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3771,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z960 u27 27),(R Z5209 u22 22),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1879,(R (R Z6246 u16 16) u88 88),Z1879,Z1879⟩,⟨(R u49 Z2688 49),Z7442,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z205 1),Z4229,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z1145 u88 88),Z5371,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2049,(R Z6739 u30 30),Z2049,Z2049⟩,⟨Z2952,Z7843,Z2952,Z2952⟩⟩,⟨⟨(R Z375 u16 16),Z4520,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),Z5606,(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨Z2242,(R Z7044 u30 30),Z2242,Z2242⟩,(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4788,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5777,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u49 Z2497 49),(R Z7305 u16 16),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3847,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z997,Z5246,Z997,Z997⟩,⟨(R u109 Z1924 109),(R Z6304 u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2768,Z7586,Z2768,Z2768⟩⟩,⟨⟨Z276,(R Z4256 u22 22),Z276,Z276⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5403 u112 112),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2067,(R Z6783 u92 92),Z2067,Z2067⟩,Z2997⟩,⟨⟨(R Z402 u88 88),Z4565,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1492,Z5632,Z1492,Z1492⟩,⟨(R u45 Z2312 45),(R Z7180 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3372⟩,⟨⟨(R Z746 u16 16),Z4827,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5830 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,(R Z7351 u16 16),Z2522,Z2522⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3884,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5287 u112 112),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1970,Z6428,Z1970,Z1970⟩,⟨(R u56 Z2792 56),(R Z7678 u88 88),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z307,(R Z4344 u22 22),Z307,Z307⟩,⟨Z1305,(R Z5456 u22 22),Z1305,Z1305⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6846 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4628,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1552,Z5718,Z1552,Z1552⟩,⟨(R u45 Z2330 45),(R Z7227 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3452⟩,⟨⟨(R (R Z827 u78 78) u112 112),Z4859,(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨Z1775,(R Z5996 u30 30),Z1775,Z1775⟩,⟨(R u113 Z2555 113),(R Z7371 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4030 u112 112),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u87 Z1082 87),(R Z5320 u22 22),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1995,(R Z6584 u30 30),Z1995,Z1995⟩,⟨(R u56 Z2850 56),(R (R Z7739 u30 30) u92 92),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u87 Z340 87),Z4430,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1341,(R (R Z5483 u22 22) u112 112),Z1341,Z1341⟩,⟨(R u43 Z2217 43),(R (R Z6920 u16 16) u88 88),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3202⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R Z4704 u112 112),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z5745 u112 112),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7255 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3498⟩,⟨⟨Z921,(R Z4889 u112 112),Z921,Z921⟩,⟨Z1840,Z6140,Z1840,Z1840⟩,⟨(R u113 Z2617 113),Z7406,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z971 91),(R Z5216 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1884,(R (R Z6257 u16 16) u30 30),Z1884,Z1884⟩,⟨(R u113 Z2712 113),(R Z7451 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4233 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1187 87),Z5375,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2053,Z6753,Z2053,Z2053⟩,(R Z2970 u60 60)⟩,⟨⟨Z380,Z4530,Z380,Z380⟩,⟨(R (R u91 Z1412 91) u123 123),Z5610,(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨(R u43 Z2247 43),Z7071,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3320⟩,⟨⟨(R u109 Z659 109),Z4793,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1630,Z5788,Z1630,Z1630⟩,⟨(R u113 Z2508 113),(R Z7317 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1001,Z5261,Z1001,Z1001⟩,⟨Z1939,(R Z6316 u30 30),Z1939,Z1939⟩,⟨Z2778,(R (R Z7633 u88 88) u92 92),Z2778,Z2778⟩⟩,⟨⟨Z286,Z4280,Z286,Z286⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z5411 u112 112),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2079,(R Z6797 u30 30),Z2079,Z2079⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨Z406,(R Z4570 u112 112),Z406,Z406⟩,⟨Z1499,Z5641,Z1499,Z1499⟩,⟨(R u109 Z2317 109),(R Z7184 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3380⟩,⟨⟨Z751,Z4832,Z751,Z751⟩,⟨Z1742,(R Z5845 u112 112),Z1742,Z1742⟩,⟨(R u49 Z2527 49),(R (R Z7356 u16 16) u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3930,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5296,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1981,(R (R Z6460 u30 30) u88 88),Z1981,Z1981⟩,⟨Z2827,(R Z7690 u92 92),Z2827,Z2827⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z4350 u22 22) u112 112),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1311,(R Z5463 u22 22),Z1311,Z1311⟩,⟨Z2177,Z6863,Z2177,Z2177⟩,(R u109 Z3150 109)⟩,⟨⟨(R u14 Z478 14),Z4648,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1560,Z5724,Z1560,Z1560⟩,⟨(R u45 Z2334 45),(R Z7236 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3458⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4866,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1781,Z6016,Z1781,Z1781⟩,⟨Z2575,(R Z7384 u16 16),Z2575,Z2575⟩,Z3672⟩⟩,⟨⟨⟨Z179,Z4192,Z179,Z179⟩,⟨Z1127,(R Z5326 u22 22),Z1127,Z1127⟩,⟨Z2018,(R Z6596 u30 30),Z2018,Z2018⟩,⟨(R u56 Z2859 56),(R Z7764 u92 92),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z348,Z4444,Z348,Z348⟩,⟨Z1351,(R Z5492 u22 22),Z1351,Z1351⟩,⟨(R u43 Z2224 43),(R Z6928 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4732,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u87 Z1600 87),Z5754,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7263 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3510⟩,⟨⟨Z927,(R Z4897 u112 112),Z927,Z927⟩,⟨Z1853,(R Z6172 u16 16),Z1853,Z1853⟩,⟨(R u56 Z2640 56),(R Z7423 u88 88),(R u56 Z2640 56),(R u56 Z2640 56)⟩,Z3738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30705 ok30705)
