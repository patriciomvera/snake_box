import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s28935 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506485) (lf 57349) (lf 57349)) (node (lf 8191210140077751713934) (lf 711652306961285144) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7822338331541218279556) (lf 122608164110348) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876647) (lf 1062952877561839658) (lf 876647) (lf 876647))) (node (node (lf 92919001325703) (lf 3211625) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447402121) (lf 138546787123228) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162573) (lf 7674638242969750470664) (lf 59928820162573) (lf 59928820162573)) (lf 7449960491)) (node (node (lf 7600770206283894702214) (lf 123158389325852) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 92487031319406406334308386) (lf 1008905279020367916) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1008921229322191048) (lf 97867272699924) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2023543)) (node (node (lf 1677910023) (lf 1135017070347386952) (lf 1677910023) (lf 1677910023)) (node (lf 1414162721943142426) (lf 8265096208204882935862) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101272217) (lf 103366039699506) (lf 15101272217) (lf 15101272217)) (lf 2089213))) (node (node (node (lf 1597587) (lf 3473729) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 6715425574329711493144) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 12751994963) (lf 13893165191) (lf 13893165191)) (node (lf 1876069) (lf 134153036005432) (lf 1876069) (lf 1876069))) (node (node (lf 2885787659) (lf 3252619) (lf 2885787659) (lf 2885787659)) (node (lf 102266058326154) (lf 7600869293167915466782) (lf 102266058326154) (lf 102266058326154)) (node (lf 130306960629901) (lf 747685508469276684) (lf 130306960629901) (lf 130306960629901)) (lf 110016824868412175078228012)) (node (node (lf 10035389073414974177288) (lf 10603487262) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1482805) (lf 1008922871206674476) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 114354578456596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2007257)) (node (node (lf 31337759301653) (lf 1144037463741677664) (lf 31337759301653) (lf 31337759301653)) (node (lf 7010609527555859234970) (lf 138550948364346) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056413) (lf 129754989854828) (lf 2056413) (lf 2056413)) (lf 3178761))) (node (node (node (lf 13221601413) (lf 3359055) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 10201071640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 110514274869385) (lf 116012436914256) (lf 110514274869385) (lf 110514274869385)) (lf 16443547845)) (node (node (lf 15944059559941) (lf 3539327) (lf 15944059559941) (lf 15944059559941)) (node (lf 3288686607) (lf 112160789856286) (lf 3288686607) (lf 3288686607)) (node (lf 114912858267791) (lf 6494019602851450667020) (lf 114912858267791) (lf 114912858267791)) (lf 140203773452495)) (node (node (lf 114908697043081) (lf 954862082686738484) (lf 114908697043081) (lf 114908697043081)) (node (lf 134153036538034) (lf 102266661453876) (lf 134153036538034) (lf 134153036538034)) (node (lf 778263) (lf 1062939682751217700) (lf 778263) (lf 778263)) (lf 17114816699)) (node (node (lf 2080612379) (lf 1134986279256293392) (lf 2080612379) (lf 2080612379)) (node (lf 105015844192414) (lf 1144052852273938496) (lf 105015844192414) (lf 105015844192414)) (node (lf 6510321693) (lf 8560036937906308562980) (lf 6510321693) (lf 6510321693)) (lf 3326229))) (node (node (node (lf 7305658333200028598407) (lf 3440987) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999399) (lf 1134993975837704220) (lf 57728185999399) (lf 57728185999399)) (node (lf 7181295691) (lf 747685508200841224) (lf 7181295691) (lf 7181295691)) (lf 1621353597059760168)) (node (node (lf 112159850864772) (lf 878288798956634136) (lf 112159850864772) (lf 112159850864772)) (node (lf 4362477585) (lf 918826688061112360) (lf 4362477585) (lf 4362477585)) (node (lf 53331750412305) (lf 792721504877281294) (lf 53331750412305) (lf 53331750412305)) (lf 68727329300533)) (node (node (lf 12013756563) (lf 13087719478) (lf 12013756563) (lf 12013756563)) (node (lf 1107986125593821334) (lf 138550545711156) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1630359) (lf 104465014456362) (lf 1630359) (lf 1630359)) (lf 16980353213)) (node (node (lf 10478164980977407000588) (lf 9664200720) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1614019) (lf 123159127523406) (lf 1614019) (lf 1614019)) (node (lf 1040479) (lf 1062953976670814244) (lf 1040479) (lf 1040479)) (lf 3490079)))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 1106053) (lf 1106053)) (node (lf 123705863905425) (lf 7822176175558769311768) (lf 123705863905425) (lf 123705863905425)) (node (lf 1630279) (lf 122608164126734) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 103365904629808) (lf 1925349) (lf 1925349))) (node (node (lf 92919001325701) (lf 3178861) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104984289417) (lf 13825064988) (lf 128104984289417) (lf 128104984289417)) (node (lf 100344827939109294114947084) (lf 936852085713534984) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15906726091)) (node (node (lf 927828394254614662) (lf 1597468) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 100617462112403) (lf 927841584031383596) (lf 100617462112403) (lf 100617462112403)) (node (lf 1008921229187940496) (lf 114359947362324) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 8523800631)) (node (node (lf 3691241495) (lf 13826023502) (lf 3691241495) (lf 3691241495)) (node (lf 11585104749883086422042) (lf 138550679928886) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 761931) (lf 1062947379332612146) (lf 761931) (lf 761931)) (lf 3162371))) (node (node (node (lf 1409359877) (lf 3178821) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414891845003001860) (lf 7822230218754297856024) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 40136939708425) (lf 122608164306980) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 114361961513040) (lf 7047258149) (lf 7047258149))) (node (node (lf 9597722763) (lf 3375485) (lf 9597722763) (lf 9597722763)) (node (lf 1053944578863022218) (lf 7822239229252087496734) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8707854109071898132620) (lf 87970325921804) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 138554371817700)) (node (node (lf 79724190736521) (lf 1134996726899245086) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638464533) (lf 16912449580) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 134153036005396) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8389615723)) (node (node (lf 10330573028832560988180) (lf 17046683683) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9224218816401005428890) (lf 954873077803057216) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826971) (lf 129755124072556) (lf 1826971) (lf 1826971)) (lf 3195149))) (node (node (node (lf 1006706695) (lf 3211601) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981128999074) (lf 109961363914776) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128107668906181) (lf 122609506697296) (lf 128107668906181) (lf 128107668906181)) (lf 7449944167)) (node (node (lf 42333143932933) (lf 107212047613968) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449485327) (lf 123155906297886) (lf 7449485327) (lf 7449485327)) (node (lf 131405532684431) (lf 846773496364531724) (lf 131405532684431) (lf 131405532684431)) (lf 139654017663182)) (node (node (lf 97317584773257) (lf 1144021519816441908) (lf 97317584773257) (lf 97317584773257)) (node (lf 31339772796967) (lf 1008905279020466228) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038938879508502) (lf 801732003874881574) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2072701)) (node (node (lf 2080595987) (lf 756683906530738192) (lf 2080595987) (lf 2080595987)) (node (lf 139650796011678) (lf 9298167929425630068808) (lf 139650796011678) (lf 139650796011678)) (node (lf 8389369933) (lf 8707628904894762926116) (lf 8389369933) (lf 8389369933)) (lf 3490073))) (node (node (node (lf 13745036271621) (lf 3375457) (lf 13745036271621) (lf 13745036271621)) (node (lf 31338833158153) (lf 360476) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758980235) (lf 87970057486344) (lf 13758980235) (lf 13758980235)) (lf 1621353596925313064)) (node (node (lf 5301739535) (lf 10200834072) (lf 5301739535) (lf 5301739535)) (node (lf 11879645328) (lf 113260972589096) (lf 11879645328) (lf 11879645328)) (node (lf 53331750363153) (lf 846770197963816974) (lf 53331750363153) (lf 53331750363153)) (lf 112434676543674628493180980)) (node (node (lf 29139004497941) (lf 1008913531397734458) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813353) (lf 102266795671606) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288981) (lf 1062942981286101034) (lf 6510288981) (lf 6510288981)) (lf 2089087)) (node (node (lf 1279072873654419468) (lf 7600977371862391160848) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 46734412161093) (lf 9298167936022699835476) (lf 46734412161093) (lf 46734412161093)) (node (lf 2089183) (lf 855780697364103206) (lf 2089183) (lf 2089183)) (lf 3326245)))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (node (lf 123156108083344) (lf 837753097467297816) (lf 123156108083344) (lf 123156108083344)) (node (lf 6912860231) (lf 90170691575844) (lf 6912860231) (lf 6912860231)) (node (lf 1990887) (lf 1062952877964492848) (lf 1990887) (lf 1990887))) (node (node (lf 110512261177481) (lf 3285391) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044931881915957384) (lf 16912449564) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130305886871693) (lf 8560226073697495678984) (lf 130305886871693) (lf 130305886871693)) (lf 16040943787)) (node (node (lf 44531361898509) (lf 878300893987373086) (lf 44531361898509) (lf 44531361898509)) (node (lf 102816619585683) (lf 954865381221548076) (lf 102816619585683) (lf 102816619585683)) (node (lf 1745107) (lf 103365099159572) (lf 1745107) (lf 1745107)) (lf 2023655)) (node (node (lf 10268893319) (lf 14228676692) (lf 10268893319) (lf 10268893319)) (node (lf 138001528627387) (lf 1144016568389730362) (lf 138001528627387) (lf 138001528627387)) (node (lf 679963) (lf 127554087092280) (lf 679963) (lf 679963)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 3293509) (lf 2483134469) (lf 2483134469)) (node (lf 810740302977712260) (lf 7379517368183718068248) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 57729259970569) (lf 122608164405296) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 1062957276816310340) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 3506557) (lf 11476787339) (lf 11476787339)) (node (lf 24741897609229) (lf 102265185058846) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028331806735) (lf 1044923083876270092) (lf 61028331806735) (lf 61028331806735)) (lf 1957999)) (node (node (lf 88520417992841) (lf 13087604776) (lf 88520417992841) (lf 88520417992841)) (node (lf 11363716797751741530132) (lf 7527091336166825705524) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1098999269653364932) (lf 765702107344224292) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8523833403)) (node (node (lf 119307817394313) (lf 1144052856904466556) (lf 119307817394313) (lf 119307817394313)) (node (lf 138551150198964) (lf 13825065024) (lf 138551150198964) (lf 138551150198964)) (node (lf 2056395) (lf 1098986071956291652) (lf 2056395) (lf 2056395)) (lf 3408145))) (node (node (node (lf 2617368583) (lf 3473749) (lf 2617368583) (lf 2617368583)) (node (lf 1384489) (lf 8265096191712208519192) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769540) (lf 7674476113383164837896) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16577798375)) (node (node (lf 81000834017453136398098436) (lf 107212047908880) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7449403407) (lf 954855485616783400) (lf 7449403407) (lf 7449403407)) (node (lf 8781650092566125265038) (lf 104466222252044) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16443662515)) (node (node (lf 6493974569610265067656) (lf 918841538581725238) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11437512781245968597014) (lf 112162266251316) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 2023641) (lf 936839992696242214) (lf 2023641) (lf 2023641)) (lf 14020088513050675347548)) (node (node (lf 3959644171) (lf 810727102059282448) (lf 3959644171) (lf 3959644171)) (node (lf 21475369016) (lf 116561923440716) (lf 21475369016) (lf 21475369016)) (node (lf 15101305037) (lf 8560081973902582349860) (lf 15101305037) (lf 15101305037)) (lf 3440925))) (node (node (node (lf 79790579942186610048679940) (lf 3490145) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728186064937) (lf 1008905279020367900) (lf 57728186064937) (lf 57728186064937)) (node (lf 8634004080183119200394) (lf 1044923083607834632) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 128108474212521)) (node (node (lf 87420906365067) (lf 1135014318682636312) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879645328) (lf 9298167911833444024360) (lf 11879645328) (lf 11879645328)) (node (lf 114912858316945) (lf 1062952875682791438) (lf 114912858316945) (lf 114912858316945)) (lf 16443662517)) (node (node (lf 46731190509573) (lf 109964249595968) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339772715033) (lf 954863182198341686) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288921) (lf 103365905481776) (lf 6510288921) (lf 6510288921)) (lf 14093884496544902529118)) (node (node (lf 1288081172555055118) (lf 116557896908816) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 97926681115941660810297348) (lf 138553498501216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457348696) (lf 1071947978161717286) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359023)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 417827) (lf 954846689523761176) (lf 417827) (lf 417827)) (node (lf 13893181639) (lf 116009886548010) (lf 13893181639) (lf 13893181639)) (node (lf 1925283) (lf 1062952878098710578) (lf 1925283) (lf 1925283))) (node (node (lf 7379454313395251101828) (lf 3228021) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3020251147) (lf 9297915704756752678942) (lf 3020251147) (lf 3020251147)) (node (lf 130306155323533) (lf 87970325626892) (lf 130306155323533) (lf 130306155323533)) (lf 1941613)) (node (node (lf 26939175837705) (lf 900827138461597726) (lf 26939175837705) (lf 26939175837705)) (node (lf 8929061901273753084066) (lf 918844280247222316) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1744981) (lf 104465416192020) (lf 1744981) (lf 1744981)) (lf 17114783975)) (node (node (lf 10671546503) (lf 15033720928) (lf 10671546503) (lf 10671546503)) (node (lf 138001394393259) (lf 116560715481146) (lf 138001394393259) (lf 138001394393259)) (node (lf 104576584825608356753915930) (lf 12752224416) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 3424585) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682161262724) (lf 7822257240352062128152) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99135754527523827993837576) (lf 14966816824) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638241445) (lf 1062977068025610344) (lf 15638241445) (lf 15638241445))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 1134993975837982750) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929432590) (lf 6493992581253686394892) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7449927759)) (node (node (lf 114909770817679) (lf 878301994975412276) (lf 114909770817679) (lf 114909770817679)) (node (lf 134702322573477) (lf 9297978767246163886132) (lf 134702322573477) (lf 134702322573477)) (node (lf 729111) (lf 104464611803172) (lf 729111) (lf 729111)) (lf 16980599019)) (node (node (lf 118757524684936) (lf 9297843639466133225488) (lf 118757524684936) (lf 118757524684936)) (node (lf 105015911309471) (lf 1144030862041055296) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810525) (lf 1099008062188847212) (lf 1810525) (lf 1810525)) (lf 3178773))) (node (node (node (lf 11208351879) (lf 3424599) (lf 11208351879) (lf 11208351879)) (node (lf 31339370061863) (lf 9298167903037351002136) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560262142083443769480) (lf 87970057191432) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040911015)) (node (node (lf 918813498284261508) (lf 13087408144) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288703017) (lf 8264961092519480180776) (lf 3288703017) (lf 3288703017)) (node (lf 53331750412365) (lf 8707800028486463782924) (lf 53331750412365) (lf 53331750412365)) (lf 2007157)) (node (node (lf 3422724115) (lf 1008913531129298998) (lf 3422724115) (lf 3422724115)) (node (lf 135802505322663) (lf 9298113875234985246772) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728663) (lf 792727003643379754) (lf 1728663) (lf 1728663)) (lf 139105067180221)) (node (node (lf 12550627475) (lf 102264245534736) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 139651667968076) (lf 1597507) (lf 1597507)) (node (lf 16980353229) (lf 104466222448676) (lf 16980353229) (lf 16980353229)) (lf 3359007))) (node (node (node (lf 79791760605869320014209030) (lf 3228003) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 92919941079177) (lf 102258876825628) (lf 92919941079177) (lf 92919941079177)) (node (lf 42336231399437) (lf 7674584199774221926408) (lf 42336231399437) (lf 42336231399437)) (lf 7449976939)) (node (node (lf 113810124972175) (lf 107214597963804) (lf 113810124972175) (lf 113810124972175)) (node (lf 32439284424723) (lf 837768490630152236) (lf 32439284424723) (lf 32439284424723)) (node (lf 123709085556937) (lf 90170691190804) (lf 123709085556937) (lf 123709085556937)) (lf 16443547829)) (node (node (lf 83418980840616371454885892) (lf 548928) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11511025036863824265240) (lf 109963377180726) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1777877) (lf 1062946279820984368) (lf 1777877) (lf 1777877)) (lf 17114783935)) (node (node (lf 8191075032088930599054) (lf 810731499300290584) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 112713432342661) (lf 87970057707528) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101304993) (lf 855780697632538666) (lf 15101304993) (lf 15101304993)) (lf 3309875))))) (node (node (node (node (node (lf 90117) (lf 3522869) (lf 90117) (lf 90117)) (node (lf 88521357598865) (lf 86871619387416) (lf 88521357598865) (lf 88521357598865)) (node (lf 8412634141899923931268) (lf 122608298328076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942183) (lf 1071960076816597034) (lf 942183) (lf 942183))) (node (node (lf 110511187370119) (lf 3260777) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318121808009) (lf 13422362652) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928551661581) (lf 7674647250169005228040) (lf 59928551661581) (lf 59928551661581)) (lf 7181262891)) (node (node (lf 927820697673220230) (lf 286748) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 92487031301390908245950482) (lf 12080021548) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 941365585509941392) (lf 10737877012) (lf 941365585509941392) (lf 941365585509941392)) (lf 8523800691)) (node (node (lf 3691192343) (lf 1144024269602144328) (lf 3691192343) (lf 3691192343)) (node (lf 1414197357163462698) (lf 116560447045686) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1777865) (lf 882803394237464626) (lf 1777865) (lf 1777865)) (lf 2089185))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 6862999526919656341528) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 14966833312) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 114361960628280) (lf 7315726437) (lf 7315726437))) (node (node (lf 5033271307) (lf 3449251) (lf 5033271307) (lf 5033271307)) (node (lf 128655344099490) (lf 7822230222052832739358) (lf 128655344099490) (lf 128655344099490)) (node (lf 8707854109071898132676) (lf 765699906978791436) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104127639757)) (node (node (lf 10035389090457605750796) (lf 10940039198) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 31339638579221) (lf 14227767340) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762089264516544363790356) (lf 12752224276) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 135256306680024)) (node (node (lf 31337759285257) (lf 16912449571) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150620029098) (lf 139650460008506) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810587) (lf 130854501482606) (lf 1810587) (lf 1810587)) (lf 3211529))) (node (node (node (lf 13221798021) (lf 3408207) (lf 13221798021) (lf 13221798021)) (node (lf 100616656707719) (lf 1134990677303099416) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912455614601) (lf 129754989428819) (lf 114912455614601) (lf 114912455614601)) (lf 16443547813)) (node (node (lf 24740957921293) (lf 107212987195422) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449485355) (lf 113260301500446) (lf 7449485355) (lf 7449485355)) (node (lf 131405666967695) (lf 846770197829599244) (lf 131405666967695) (lf 131405666967695)) (lf 1144045712696983758)) (node (node (lf 97317584773261) (lf 1008913530995081268) (lf 97317584773261) (lf 97317584773261)) (node (lf 134152566751396) (lf 900818886352961588) (lf 134152566751396) (lf 134152566751396)) (node (lf 974919) (lf 1071946882005975076) (lf 974919) (lf 974919)) (lf 16846315707)) (node (node (lf 1946378259) (lf 1143993478645252112) (lf 1946378259) (lf 1946378259)) (node (lf 139650796044470) (lf 112163608428616) (lf 139650796044470) (lf 139650796044470)) (node (lf 6241820749) (lf 6494019616045590200356) (lf 6241820749) (lf 6241820749)) (lf 3375385))) (node (node (node (lf 1122313) (lf 3490139) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 92363272028188) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291179273090748661770) (lf 765699906710355976) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13282128667113555558440)) (node (node (lf 1171471) (lf 878301993096364056) (lf 1171471) (lf 1171471)) (node (lf 35737416605737) (lf 11274813480) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750395977) (lf 103364831592462) (lf 53331750395977) (lf 53331750395977)) (lf 68727329169461)) (node (node (lf 945853788618670227) (lf 1135014320695902262) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1107989974220062870) (lf 139650057355316) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2023575) (lf 882798996190953514) (lf 2023575) (lf 2023575)) (lf 139104664527037)) (node (node (lf 1279072873654468628) (lf 1134986279256588304) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1630403) (lf 138552290541646) (lf 1630403) (lf 1630403)) (node (lf 778271) (lf 846770199574429734) (lf 778271) (lf 778271)) (lf 3522847)))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 1138821) (lf 1138821)) (node (lf 88521290481808) (lf 92369177608216) (lf 88521290481808) (lf 88521290481808)) (node (lf 5302198343) (lf 122608298344462) (lf 5302198343) (lf 5302198343)) (node (lf 1990885) (lf 104465416257584) (lf 1990885) (lf 1990885))) (node (node (lf 110511187370117) (lf 3244397) (lf 110511187370117) (lf 110511187370117)) (node (lf 792726454291169416) (lf 14227767324) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100344827939107644646129676) (lf 1062952875280138248) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 15906726059)) (node (node (lf 1187857) (lf 138551552344092) (lf 1187857) (lf 1187857)) (node (lf 133602945179827) (lf 12214255660) (lf 133602945179827) (lf 133602945179827)) (node (lf 696403) (lf 127554087092244) (lf 696403) (lf 696403)) (lf 7986798647)) (node (node (lf 3691175943) (lf 1008922877850550356) (lf 3691175943) (lf 3691175943)) (node (lf 105016045559987) (lf 139650191573046) (lf 105016045559987) (lf 105016045559987)) (node (lf 1007709) (lf 12617777208) (lf 1007709) (lf 1007709)) (lf 3187075))) (node (node (node (lf 2483101701) (lf 3195205) (lf 2483101701) (lf 2483101701)) (node (lf 99517145063557) (lf 8264952076524132401176) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874309) (lf 950357389721616432) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852630117) (lf 129755124301932) (lf 7852630117) (lf 7852630117))) (node (node (lf 10403029131) (lf 3391869) (lf 10403029131) (lf 10403029131)) (node (lf 26941055131685) (lf 100066161770526) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854107422429315212) (lf 103364831576076) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 138554371817676)) (node (node (lf 88520417992845) (lf 1135014319085289502) (lf 88520417992845) (lf 88520417992845)) (node (lf 64325255864357) (lf 17046683692) (lf 64325255864357) (lf 64325255864357)) (node (lf 990910679573217476) (lf 114361960628244) (lf 990910679573217476) (lf 990910679573217476)) (lf 8389615675)) (node (node (lf 10330573028832560988168) (lf 17046986878) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9224227823600260169882) (lf 13422362688) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728715) (lf 936856485370658884) (lf 1728715) (lf 1728715)) (lf 3244301))) (node (node (node (lf 1543577607) (lf 3375445) (lf 1543577607) (lf 1543577607)) (node (lf 1035920284480454790) (lf 112160387203096) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128106595131529) (lf 129757338910828) (lf 128106595131529) (lf 128106595131529)) (lf 7047274535)) (node (node (lf 42334217805837) (lf 878288798419763216) (lf 42334217805837) (lf 42334217805837)) (node (lf 2886000655) (lf 138549069316126) (lf 2886000655) (lf 2886000655)) (node (lf 8781650092566125297862) (lf 7674638245168773726220) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139654017630414)) (node (node (lf 114909770817673) (lf 100066497396790) (lf 114909770817673) (lf 114909770817673)) (node (lf 11437233557518980268054) (lf 12080119860) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1777875) (lf 91270202982438) (lf 1777875) (lf 1777875)) (lf 1711436586065756268)) (node (node (lf 2080595979) (lf 7600815242275805528080) (lf 2080595979) (lf 2080595979)) (node (lf 1144019321196298398) (lf 138551887888456) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 6241755165) (lf 792723698129174564) (lf 6241755165) (lf 6241755165)) (lf 3522841))) (node (node (node (lf 22541666230281) (lf 3408225) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999397) (lf 819754091852234780) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772278987) (lf 103364831543304) (lf 15772278987) (lf 15772278987)) (lf 15638257833)) (node (node (lf 43432789794827) (lf 10939990040) (lf 43432789794827) (lf 43432789794827)) (node (lf 1450152) (lf 8265096200508301541416) (lf 1450152) (lf 1450152)) (node (lf 12396576851988690042896) (lf 846773496498749454) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 13724936101521842143284)) (node (node (lf 46731190542357) (lf 12482723875) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772813337) (lf 9297996782744185028662) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973385289) (lf 1098971778305130538) (lf 5973385289) (lf 5973385289)) (lf 1720444884832141406)) (node (node (lf 1302559) (lf 8265060158517142978576) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 9371954912317672259668) (lf 55531042086981) (lf 55531042086981)) (node (lf 1826975) (lf 8560081975002093977638) (lf 1826975) (lf 1826975)) (lf 3162407)))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 1138823) (lf 1138823)) (node (lf 303139) (lf 900803493190008856) (lf 303139) (lf 303139)) (node (lf 5302181895) (lf 116009483894820) (lf 5302181895) (lf 5302181895)) (node (lf 1892547) (lf 1071960077219250224) (lf 1892547) (lf 1892547))) (node (node (lf 110512261243017) (lf 3482023) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044931881915941000) (lf 17046683676) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 130306155323589) (lf 8707800026287440527368) (lf 130306155323589) (lf 130306155323589)) (lf 16846250155)) (node (node (lf 26939175854089) (lf 819744752982736926) (lf 26939175854089) (lf 26939175854089)) (node (lf 133603213631667) (lf 1008908577555300396) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728707) (lf 103365233393684) (lf 1728707) (lf 1728707)) (lf 2023607)) (node (node (lf 12282175639) (lf 1135023667417153620) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648939) (lf 109963645616186) (lf 103916399648939) (lf 103916399648939)) (node (lf 1007691) (lf 129753110380600) (lf 1007691) (lf 1007691)) (lf 3260675))) (node (node (node (lf 4630618117) (lf 3342661) (lf 4630618117) (lf 4630618117)) (node (lf 1026919682362613922) (lf 7822239225953552613400) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 57729796874249) (lf 116011228856368) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 1044949475376562256) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624270987) (lf 3539325) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964965) (lf 927828389891932190) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465414) (lf 1062937482385784844) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8523735147)) (node (node (lf 97316511015049) (lf 98966985670700) (lf 97316511015049) (lf 97316511015049)) (node (lf 11363716797751741415444) (lf 7600878312461798129716) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 729171) (lf 792723705108496420) (lf 729171) (lf 729171)) (lf 8255266875)) (node (node (lf 87971199107208) (lf 6641512492847125954576) (lf 87971199107208) (lf 87971199107208)) (node (lf 16912982202) (lf 1135020364117164096) (lf 16912982202) (lf 16912982202)) (node (lf 1663131) (lf 1098992669026058320) (lf 1663131) (lf 1663131)) (lf 3457297))) (node (node (node (lf 9597689991) (lf 3490133) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663461) (lf 116558433779736) (lf 26940786663461) (lf 26940786663461)) (node (lf 7969930299079227113608) (lf 8707493781512778776584) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15638257863)) (node (node (lf 112709673787531) (lf 1008913528579162128) (lf 112709673787531) (lf 112709673787531)) (node (lf 1360147563826987022) (lf 11274649640) (lf 1360147563826987022) (lf 1360147563826987022)) (node (lf 8781650092016033906830) (lf 1062952875548573708) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577880243)) (node (node (lf 7674638247921714299016) (lf 954863182198259747) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 105015642841255) (lf 7822347327737772490804) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777815) (lf 1044926383753330726) (lf 1777815) (lf 1777815)) (lf 1711436585663037532)) (node (node (lf 10671579283) (lf 98965710602256) (lf 10671579283) (lf 10671579283)) (node (lf 21475369008) (lf 123158993305676) (lf 21475369008) (lf 21475369008)) (node (lf 16980386013) (lf 8707655926492527198244) (lf 16980386013) (lf 16980386013)) (lf 3473693))) (node (node (node (lf 79791760533807327459983364) (lf 3514795) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128457) (lf 12080021532) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 1062937482117349384) (lf 1679437) (lf 1679437)) (lf 15638012073)) (node (node (lf 113809185431691) (lf 1144021517937393688) (lf 113809185431691) (lf 113809185431691)) (node (lf 1466419) (lf 138549740404776) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 1071960074937548814) (lf 123709085573321) (lf 123709085573321)) (lf 16980549845)) (node (node (lf 46732801187861) (lf 116561319460928) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953542185) (lf 12214337590) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973286937) (lf 882802294725836848) (lf 5973286937) (lf 5973286937)) (lf 17114816751)) (node (node (lf 1288081172555022350) (lf 123154966773776) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 97926681115943859833552900) (lf 139653010145376) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348688) (lf 104466222465062) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162419)))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 1204363) (lf 1204363)) (node (lf 1351843) (lf 1008889885857513496) (lf 1351843) (lf 1351843)) (node (lf 15503794375) (lf 122606956314666) (lf 15503794375) (lf 15503794375)) (node (lf 1990851) (lf 12752224312) (lf 1990851) (lf 1990851))) (node (node (lf 7379454317793767399558) (lf 3277173) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3959775243) (lf 900806791724892190) (lf 3959775243) (lf 3959775243)) (node (lf 130306960629957) (lf 103363488415756) (lf 130306960629957) (lf 130306960629957)) (lf 68726792478797)) (node (node (lf 44531361882121) (lf 918841536971112478) (lf 44531361882121) (lf 44531361882121)) (node (lf 8929043885775664726162) (lf 1008916274136809516) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972254741) (lf 103366038798356) (lf 48933972254741) (lf 48933972254741)) (lf 17114783927)) (node (node (lf 12282224791) (lf 15033172035) (lf 12282224791) (lf 12282224791)) (node (lf 105015911276715) (lf 9371900854828492554298) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827037) (lf 107764757299268) (lf 1827037) (lf 1827037)) (lf 3326211))) (node (node (node (lf 11074084997) (lf 3342667) (lf 11074084997) (lf 11074084997)) (node (lf 3691323431) (lf 102264782405656) (lf 3691323431) (lf 3691323431)) (node (lf 99135754527527676485877768) (lf 14161526840) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443613413) (lf 1071986466303623276) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 1144001175226941470) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644899552838074382) (lf 846766899294666764) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8523735119)) (node (node (lf 114910844559503) (lf 98966985769012) (lf 114910844559503) (lf 114910844559503)) (node (lf 134702859460773) (lf 9371765743541136310324) (lf 134702859460773) (lf 134702859460773)) (node (lf 680007) (lf 882795697656070180) (lf 680007) (lf 680007)) (lf 16980598971)) (node (node (lf 972865490711134344) (lf 756683904920027152) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 140200551866551) (lf 15033172032) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321749) (lf 6494001601647080685604) (lf 6510321749) (lf 6510321749)) (lf 3195157))) (node (node (node (lf 13355835527) (lf 3473751) (lf 13355835527) (lf 13355835527)) (node (lf 26940786663433) (lf 138548666662936) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443753096) (lf 104462731608072) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15503777959)) (node (node (lf 918813498284261508) (lf 1135014318145765392) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4362477613) (lf 100066832859176) (lf 4362477613) (lf 4362477613)) (node (lf 44535523155985) (lf 738678309348737038) (lf 44535523155985) (lf 44535523155985)) (lf 68727329415253)) (node (node (lf 3422773267) (lf 12214255651) (lf 3422773267) (lf 3422773267)) (node (lf 855784546461073558) (lf 9371900851529957670964) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2023647) (lf 801734202898137130) (lf 2023647) (lf 2023647)) (lf 16980549869)) (node (node (lf 12550627467) (lf 900799095143661584) (lf 12550627467) (lf 12550627467)) (node (lf 565315) (lf 8265096221399022469198) (lf 565315) (lf 565315)) (node (lf 1135030266232471756) (lf 936852087592583204) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3408159))) (node (node (node (lf 79791760605869320014209028) (lf 3309923) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128104447402149) (lf 12482723868) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551710733) (lf 846767998537875464) (lf 59928551710733) (lf 59928551710733)) (lf 7315742795)) (node (node (lf 113810124955787) (lf 13086752796) (lf 113810124955787) (lf 113810124955787)) (node (lf 63225878470707) (lf 98960341893164) (lf 63225878470707) (lf 63225878470707)) (node (lf 114912724066449) (lf 91270202834964) (lf 114912724066449) (lf 114912724066449)) (lf 16443416757)) (node (node (lf 1237015) (lf 1597504) (lf 1237015) (lf 1237015)) (node (lf 11511056563710483300376) (lf 112162400469046) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 14564368537) (lf 1071953479075741744) (lf 14564368537) (lf 14564368537)) (lf 17114718399)) (node (node (lf 8191210140627843104918) (lf 819738698689249304) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111478853765) (lf 87970057805832) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101206689) (lf 8707655929791062081578) (lf 15101206689) (lf 15101206689)) (lf 3326259))))) (node (node (node (node (node (lf 155655) (lf 3359031) (lf 155655) (lf 155655)) (node (lf 123705863954585) (lf 6641584554839210524696) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670170696942895236) (lf 950373879980359692) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 1062953977073467434) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 84122371432581) (lf 3309929) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104984289445) (lf 954875276826345500) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344827939109294114947140) (lf 936823494652919816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040960235)) (node (node (lf 927828394321764490) (lf 1335324) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 92487031319405306755432466) (lf 1144013269854748716) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1008921229322190992) (lf 12617777172) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 7986896951)) (node (node (lf 2080563219) (lf 1008918479804039244) (lf 2080563219) (lf 2080563219)) (node (lf 1414197357163462682) (lf 9298113876334496874550) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 14564270233) (lf 936846589766008882) (lf 14564270233) (lf 14564270233)) (lf 2072801))) (node (node (node (lf 1089541) (lf 3522881) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 810731500105793560) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 129756533358700) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 129755123646520) (lf 7852597349) (lf 7852597349))) (node (node (lf 2885804043) (lf 3187075) (lf 2885804043) (lf 2885804043)) (node (lf 128654337392778) (lf 98966650126366) (lf 128654337392778) (lf 128654337392778)) (node (lf 8117504253868195217548) (lf 792721504743063564) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104127590605)) (node (node (lf 10035389090457605750792) (lf 10603749406) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64325255864371) (lf 1144030862041055276) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632852) (lf 127555966140436) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2056315)) (node (node (lf 10330428896601853558792) (lf 16912449603) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227824150620029082) (lf 918844280247222336) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827019) (lf 134153036365940) (lf 1827019) (lf 1827019)) (lf 3293449))) (node (node (node (lf 882795696314450053) (lf 3440975) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 127005875314855) (lf 1143997876692058136) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035269) (lf 129756533588076) (lf 128107132035269) (lf 128107132035269)) (lf 15369543845)) (node (node (lf 42333143965709) (lf 116561319460899) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288653839) (lf 9298086841542593069086) (lf 3288653839) (lf 3288653839)) (node (lf 113813078204559) (lf 855777397084340236) (lf 113813078204559) (lf 113813078204559)) (lf 139654017663206)) (node (node (lf 114909770817677) (lf 1135014320561684532) (lf 114909770817677) (lf 114909770817677)) (node (lf 134153036538020) (lf 918833285130879028) (lf 134153036538020) (lf 134153036538020)) (node (lf 581655) (lf 765703206855852070) (lf 581655) (lf 581655)) (lf 16846250171)) (node (node (lf 1946378251) (lf 711647910256951312) (lf 1946378251) (lf 1946378251)) (node (lf 1144019321196298398) (lf 116561655005256) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 8389369941) (lf 846770199440212004) (lf 8389369941) (lf 8389369941)) (lf 3408153))) (node (node (node (lf 13745036271623) (lf 3539291) (lf 13745036271623) (lf 13745036271623)) (node (lf 31339370061861) (lf 11274616860) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893214411) (lf 792721504474628104) (lf 13893214411) (lf 13893214411)) (lf 13282128667113555558440)) (node (node (lf 2080514063) (lf 954870333587488792) (lf 2080514063) (lf 2080514063)) (node (lf 35737416605713) (lf 109962437656616) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535388905489) (lf 936836692953399310) (lf 44535388905489) (lf 44535388905489)) (lf 13724936101522781798452)) (node (node (lf 46730922074131) (lf 1144021519950659638) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653868811560468630) (lf 837769590544482358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002143725928598) (lf 936842191719497770) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 139104127525053)) (node (node (lf 1279072873654468620) (lf 1143993478645547024) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1663171) (lf 139651802185806) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 792724797640802342) (lf 1843423) (lf 1843423)) (lf 3178789)))) (node (node (node (node (lf 1204357) (lf 3178809) (lf 1204357) (lf 1204357)) (node (lf 123156108132504) (lf 810731499300421656) (lf 123156108132504) (lf 123156108132504)) (node (lf 6912811079) (lf 950373880114577422) (lf 6912811079) (lf 6912811079)) (node (lf 1876131) (lf 1044931877552980016) (lf 1876131) (lf 1876131))) (node (node (lf 92919001391241) (lf 3342701) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044931881915957412) (lf 1135023662652096540) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 130305886871749) (lf 936853185225162760) (lf 130305886871749) (lf 130305886871749)) (lf 16846282987)) (node (node (lf 9346855575561) (lf 139651063988252) (lf 9346855575561) (lf 9346855575561)) (node (lf 102816485367955) (lf 1144014369366392876) (lf 102816485367955) (lf 102816485367955)) (node (lf 942163) (lf 129753110380564) (lf 942163) (lf 942163)) (lf 2023667)) (node (node (lf 10268893331) (lf 14227767331) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559979) (lf 954865381221597242) (lf 105016045559979) (lf 105016045559979)) (node (lf 761883) (lf 107762877497400) (lf 761883) (lf 761883)) (lf 3219847))) (node (node (node (lf 4630585349) (lf 3227973) (lf 4630585349) (lf 4630585349)) (node (lf 125906229469349) (lf 98966247473176) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120437257) (lf 116010288349232) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693637) (lf 130854635929710) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476770955) (lf 3416479) (lf 11476770955) (lf 11476770955)) (node (lf 26941055131661) (lf 9297978755151535980574) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898083468) (lf 882793497290637324) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1135037413930598604)) (node (node (lf 97316511015053) (lf 1144021518340046878) (lf 97316511015053) (lf 97316511015053)) (node (lf 64325255864341) (lf 6863008549512073887796) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269854716114) (lf 130854635290644) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 8523833459)) (node (node (lf 10330573028832560971784) (lf 17046683715) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 139100906021045) (lf 13690830912) (lf 139100906021045) (lf 139100906021045)) (node (lf 2056403) (lf 1044942876427747396) (lf 2056403) (lf 2056403)) (lf 3293453))) (node (node (node (lf 2617319431) (lf 3391829) (lf 2617319431) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 7822347312344609701912) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107132035209) (lf 1071972723750453328) (lf 128107132035209) (lf 128107132035209)) (lf 6912794663)) (node (node (lf 81000834017446539126980612) (lf 878300893047848976) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449436199) (lf 139648580960286) (lf 7449436199) (lf 7449436199)) (node (lf 8191291231262545068174) (lf 8707655913298387664908) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1144045712696983758)) (node (node (lf 114910844559497) (lf 107214598045750) (lf 114910844559497) (lf 114910844559497)) (node (lf 11437512781245968695334) (lf 1135006070465888308) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1827033) (lf 103365234393126) (lf 1827033) (lf 1827033)) (lf 1711436586065756252)) (node (node (lf 3959676955) (lf 810727101253910544) (lf 3959676955) (lf 3959676955)) (node (lf 175926222979120) (lf 139651399532616) (lf 175926222979120) (lf 175926222979120)) (node (lf 8389369885) (lf 846773497975144484) (lf 8389369885) (lf 8389369885)) (lf 3375389))) (node (node (node (lf 40133852274697) (lf 3440993) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112224777) (lf 837768490630152220) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893197963) (lf 882793497022201864) (lf 13893197963) (lf 13893197963)) (lf 15638241481)) (node (node (lf 43432789794823) (lf 10201096216) (lf 43432789794823) (lf 43432789794823)) (node (lf 1450128) (lf 116559507521576) (lf 1450128) (lf 1450128)) (node (lf 114912858317001) (lf 103363622928398) (lf 114912858317001) (lf 114912858317001)) (lf 16980549875)) (node (node (lf 46730922074117) (lf 12482797626) (lf 46730922074117) (lf 46730922074117)) (node (lf 35737953558569) (lf 918834384642506806) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973385241) (lf 801737501433020464) (lf 5973385241) (lf 5973385241)) (lf 1720444884832075870)) (node (node (lf 10551960965571011592206) (lf 112159850332176) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 46734412128261) (lf 138552693194836) (lf 46734412128261) (lf 46734412128261)) (node (lf 1843297) (lf 103365233541158) (lf 1843297) (lf 1843297)) (lf 3162411)))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 918817891967926296) (lf 319523) (lf 319523)) (node (lf 6912794631) (lf 90170691674148) (lf 6912794631) (lf 6912794631)) (node (lf 1990891) (lf 1062953977476120624) (lf 1990891) (lf 1990891))) (node (node (lf 6198790635083801870468) (lf 3178869) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1400875) (lf 7822176178857304195102) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 8781587002582412951560) (lf 114912724033677) (lf 114912724033677)) (lf 15772246187)) (node (node (lf 44531361898505) (lf 878301993499017246) (lf 44531361898505) (lf 44531361898505)) (node (lf 133602945163411) (lf 12482723884) (lf 133602945163411) (lf 133602945163411)) (node (lf 1990867) (lf 103365501861908) (lf 1990867) (lf 1990867)) (lf 17114783987)) (node (node (lf 10671546515) (lf 1144030866671910996) (lf 10671546515) (lf 10671546515)) (node (lf 138001394393267) (lf 112162668904506) (lf 138001394393267) (lf 138001394393267)) (node (lf 614427) (lf 130852622024760) (lf 614427) (lf 614427)) (lf 3285391))) (node (node (node (lf 2483200005) (lf 3293511) (lf 2483200005) (lf 2483200005)) (node (lf 1026913085091496068) (lf 100065759117336) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99135754527527676485877828) (lf 122608298623024) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906709733) (lf 1062963873886077008) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476885643) (lf 3359103) (lf 11476885643) (lf 11476885643)) (node (lf 59926403964941) (lf 954849988058808350) (lf 59926403964941) (lf 59926403964941)) (node (lf 100948774286038799349235726) (lf 1098966279404814348) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 69826438291535)) (node (node (lf 114908697059465) (lf 139648916504620) (lf 114908697059465) (lf 114908697059465)) (node (lf 103915996995749) (lf 8264961099116549947444) (lf 103915996995749) (lf 103915996995749)) (node (lf 729159) (lf 90170691354660) (lf 729159) (lf 729159)) (lf 17114833147)) (node (node (lf 972865490711134344) (lf 7526956208386795044880) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 138551150198964) (lf 14227767360) (lf 138551150198964) (lf 138551150198964)) (node (lf 2056347) (lf 1062977066146562152) (lf 2056347) (lf 2056347)) (lf 3522833))) (node (node (node (lf 11208302727) (lf 3539285) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174565) (lf 9298113859841822457880) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560226109437932765320) (lf 720654014831771656) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15638257831)) (node (node (lf 112709673787525) (lf 9663963152) (lf 112709673787525) (lf 112709673787525)) (node (lf 1360147563826954254) (lf 7822230227550390878248) (lf 1360147563826954254) (lf 1360147563826954254)) (node (lf 1712209) (lf 1071960074803331084) (lf 1712209) (lf 1712209)) (lf 16846315699)) (node (node (lf 7674638256168252833928) (lf 954863182198366262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642841239) (lf 8265096207105371308084) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728711) (lf 1062940782262845478) (lf 1728711) (lf 1728711)) (lf 16980598973)) (node (node (lf 10671579275) (lf 819734301314039824) (lf 10671579275) (lf 10671579275)) (node (lf 175926222979120) (lf 9298167931624653324364) (lf 175926222979120) (lf 175926222979120)) (node (lf 14832804045) (lf 103365099323428) (lf 14832804045) (lf 14832804045)) (lf 3490077))) (node (node (node (lf 79791760605864921497911300) (lf 3539297) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728185999369) (lf 100059853537308) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388921869) (lf 1098966279136378888) (lf 44535388921869) (lf 44535388921869)) (lf 1049465172316979368)) (node (node (lf 87420906365063) (lf 107212987154460) (lf 87420906365063) (lf 87420906365063)) (node (lf 32439284441139) (lf 139649252048936) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858284177) (lf 1071961174449176590) (lf 114912858284177) (lf 114912858284177)) (lf 16980549813)) (node (node (lf 83417800140907063963435012) (lf 524323) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737953542169) (lf 1135007169977516086) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272277) (lf 936845490254381104) (lf 15101272277) (lf 15101272277)) (lf 17114816703)) (node (node (lf 105014166282383) (lf 138548129792016) (lf 105014166282383) (lf 105014166282383)) (node (lf 117111747322053) (lf 139654889193596) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457315920) (lf 1062952877293404198) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195187)))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 10200907800) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 12617777235) (lf 13490512007) (lf 13490512007)) (node (lf 1990819) (lf 129754989428792) (lf 1990819) (lf 1990819))) (node (node (lf 7379454317793767399556) (lf 3309941) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7181131819) (lf 10603560990) (lf 7181131819) (lf 7181131819)) (node (lf 121509793800333) (lf 104463000043532) (lf 121509793800333) (lf 121509793800333)) (lf 68726792233005)) (node (node (lf 44533509398541) (lf 954870333990141982) (lf 44533509398541) (lf 44533509398541)) (node (lf 8929061900174174208146) (lf 1144024264971190316) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327672045589) (lf 12616925204) (lf 64327672045589) (lf 64327672045589)) (lf 16577781943)) (node (node (lf 12282159239) (lf 15033983072) (lf 12282159239) (lf 12282159239)) (node (lf 105015911211163) (lf 123157785346106) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810643) (lf 114361827065936) (lf 1810643) (lf 1810643)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3391821) (lf 13221568645) (lf 13221568645)) (node (lf 3691307015) (lf 918817891968090136) (lf 3691307015) (lf 3691307015)) (node (lf 99135754527527676485861384) (lf 14161526972) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15906676933)) (node (node (lf 15944059559947) (lf 3473791) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926403915789) (lf 109961766567966) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858300559) (lf 855774098549407756) (lf 114912858300559) (lf 114912858300559)) (lf 13503584176538450182222)) (node (node (lf 88520417976457) (lf 107214463828020) (lf 88520417976457) (lf 88520417976457)) (node (lf 103366241173668) (lf 7600896326860307644468) (lf 103366241173668) (lf 103366241173668)) (node (lf 974931) (lf 936838893184614436) (lf 974931) (lf 974931)) (lf 17114816755)) (node (node (lf 118757994471560) (lf 927820693310242832) (lf 118757994471560) (lf 118757994471560)) (node (lf 140200551866527) (lf 16912449600) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321741) (lf 747687701855387684) (lf 6510321741) (lf 6510321741)) (lf 3277077))) (node (node (node (lf 11208417415) (lf 3359067) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128487) (lf 139648178307096) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663051) (lf 936823494652624904) (lf 1663051) (lf 1663051)) (lf 1908841)) (node (node (lf 112159850864778) (lf 1144021517400522768) (lf 112159850864778) (lf 112159850864778)) (node (lf 3288702993) (lf 837761893963087912) (lf 3288702993) (lf 3288702993)) (node (lf 53331750412361) (lf 747685508603494414) (lf 53331750412361) (lf 53331750412361)) (lf 68727329415221)) (node (node (lf 82814444134824463330082835) (lf 12215148598) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1107989974220161190) (lf 123157382692916) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826967) (lf 93469226237994) (lf 1826967) (lf 1826967)) (lf 16980549821)) (node (node (lf 837756402512576650) (lf 918813493921579024) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 581699) (lf 116562057658446) (lf 581699) (lf 581699)) (node (lf 794719) (lf 1062952877159186468) (lf 794719) (lf 794719)) (lf 3440927))) (node (node (node (lf 84122371432583) (lf 3342691) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318121824393) (lf 116553870213148) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928820162629) (lf 7674593206973476683784) (lf 59928820162629) (lf 59928820162629)) (lf 7315742763)) (node (node (lf 113810124955783) (lf 116559171977244) (lf 113810124955783) (lf 113810124955783)) (node (lf 63225610002451) (lf 918833285130780716) (lf 63225610002451) (lf 63225610002451)) (node (lf 123709085556881) (lf 93469226123284) (lf 123709085556881) (lf 123709085556881)) (lf 139104664330421)) (node (node (lf 1677910035) (lf 954873085252239432) (lf 1677910035) (lf 1677910035)) (node (lf 1531963) (lf 7822347328837284118582) (lf 1531963) (lf 1531963)) (node (lf 15101272265) (lf 1098975076840013872) (lf 15101272265) (lf 15101272265)) (lf 140204310388927)) (node (node (lf 8191210140627843104910) (lf 83567178907672) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377247941) (lf 950373879711924232) (lf 125908377247941) (lf 125908377247941)) (node (lf 8302034753247350751392) (lf 103365501976618) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3375413))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863954577) (lf 7379454317788934766616) (lf 123705863954577) (lf 123705863954577)) (node (lf 8412670172895966150788) (lf 122606285078542) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 801737494453698608) (lf 1892581) (lf 1892581))) (node (node (lf 92918464454789) (lf 3342697) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447385737) (lf 13690830876) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344237589254090412032012) (lf 104466222219272) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16846266603)) (node (node (lf 927828394321764486) (lf 548892) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 102816619602099) (lf 900819985864507436) (lf 102816619602099) (lf 102816619602099)) (node (lf 1008921229322158224) (lf 107762877497364) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 8523800679)) (node (node (lf 2080563207) (lf 13691805772) (lf 2080563207) (lf 2080563207)) (node (lf 1414197357163397146) (lf 123157516910646) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1777817) (lf 1044932980823097394) (lf 1777817) (lf 1777817)) (lf 17047716064))) (node (node (node (lf 872488965) (lf 3547567) (lf 872488965) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 7379508360984463310872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259987013) (lf 130852622024787) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 1062957271447273528) (lf 7047258181) (lf 7047258181))) (node (node (lf 5033517067) (lf 3219847) (lf 5033517067) (lf 5033517067)) (node (lf 1053944578863022218) (lf 819741997895434270) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8707800064226900869260) (lf 801728703997820940) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1135037413930598604)) (node (node (lf 10035389090457605734408) (lf 13087522846) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64324987412501) (lf 15033172012) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704738771141) (lf 129754989428756) (lf 134704738771141) (lf 134704738771141)) (lf 8523849851)) (node (node (lf 10330573011789929414664) (lf 16913031292) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9224227824150619963546) (lf 927851479636181056) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056415) (lf 114361961283664) (lf 2056415) (lf 2056415)) (lf 3326217))) (node (node (node (lf 1105927) (lf 3457359) (lf 1105927) (lf 1105927)) (node (lf 819747502366670982) (lf 7822320290746845429784) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912455598217) (lf 129757338894444) (lf 114912455598217) (lf 114912455598217)) (lf 1892455)) (node (node (lf 42334217707533) (lf 878285499884830736) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449485351) (lf 116558836432926) (lf 7449485351) (lf 7449485351)) (node (lf 131405532717199) (lf 8707628891700623392780) (lf 131405532717199) (lf 131405532717199)) (lf 131407344877774)) (node (node (lf 114910844559501) (lf 1144013272338382900) (lf 114910844559501) (lf 114910844559501)) (node (lf 1499191) (lf 954862082686713908) (lf 1499191) (lf 1499191)) (node (lf 974871) (lf 792724804620124198) (lf 974871) (lf 974871)) (lf 9372081034555501134010)) (node (node (lf 3959660571) (lf 86871082516496) (lf 3959660571) (lf 3959660571)) (node (lf 139650796044446) (lf 123158724870216) (lf 139650796044446) (lf 139650796044446)) (node (lf 6241820701) (lf 855777398694952996) (lf 6241820701) (lf 6241820701)) (lf 3424537))) (node (node (node (lf 40133852209159) (lf 3318163) (lf 40133852209159) (lf 40133852209159)) (node (lf 57727649128485) (lf 112155286667292) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772262603) (lf 801728703729385480) (lf 15772262603) (lf 15772262603)) (lf 1621353597059530792)) (node (node (lf 43432789811215) (lf 1008913529116033048) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737416572945) (lf 112161460944936) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750395921) (lf 846767998940528654) (lf 53331750395921) (lf 53331750395921)) (lf 13724904574675183108148)) (node (node (lf 46731190509587) (lf 102265520652346) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953558581) (lf 7527109351664846848054) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777753) (lf 1044928582776586282) (lf 1777753) (lf 1777753)) (lf 9335178535360133824700)) (node (node (lf 10478164980977407000588) (lf 7527172381168909221904) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 123159530176596) (lf 1613893) (lf 1613893)) (node (lf 1827023) (lf 846773498109362214) (lf 1827023) (lf 1827023)) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 1335429) (lf 1335429)) (node (lf 123156108132496) (lf 819738698689380376) (lf 123156108132496) (lf 123156108132496)) (node (lf 4899528711) (lf 14161281044) (lf 4899528711) (lf 4899528711)) (node (lf 1925351) (lf 104466222546992) (lf 1925351) (lf 1925351))) (node (node (lf 110511187435657) (lf 3162479) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044928033423917192) (lf 15033171996) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 112713566560397) (lf 7674728314962298044424) (lf 112713566560397) (lf 112713566560397)) (lf 16040943819)) (node (node (lf 26939175854093) (lf 878294296917508126) (lf 26939175854093) (lf 26939175854093)) (node (lf 133603213615283) (lf 900822184887795756) (lf 133603213615283) (lf 133603213615283)) (node (lf 679955) (lf 130852622024724) (lf 679955) (lf 679955)) (lf 2089207)) (node (node (lf 10671562903) (lf 14227767363) (lf 10671562903) (lf 10671562903)) (node (lf 105016045559963) (lf 12482773050) (lf 105016045559963) (lf 105016045559963)) (node (lf 778267) (lf 114359947362360) (lf 778267) (lf 778267)) (lf 3227907))) (node (node (node (lf 1409392645) (lf 3260741) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436549) (lf 6863008534118911098904) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745221) (lf 116011094638640) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693605) (lf 134153170813044) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624254603) (lf 3441021) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416811) (lf 837756396404949022) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695823) (lf 936836692819181580) (lf 1695823) (lf 1695823)) (lf 138554371768524)) (node (node (lf 114908697059469) (lf 11275624488) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987297813) (lf 819754092523339828) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098997070630109380) (lf 747687708834709540) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 8523833451)) (node (node (lf 88520954929289) (lf 17047249022) (lf 88520954929289) (lf 88520954929289)) (node (lf 12685099188) (lf 954876376337989696) (lf 12685099188) (lf 12685099188)) (node (lf 1728667) (lf 1062957274937262148) (lf 1728667) (lf 1728667)) (lf 3375377))) (node (node (node (lf 4764803079) (lf 3424597) (lf 4764803079) (lf 4764803079)) (node (lf 1035927981061849222) (lf 113259898847256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906121) (lf 720652915320127496) (lf 128107668906121) (lf 128107668906121)) (lf 16040927463)) (node (node (lf 81000834017453136398098442) (lf 878301992559493136) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449436175) (lf 810740295393443880) (lf 7449436175) (lf 7449436175)) (node (lf 8781650092566125297806) (lf 1062926485121597452) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7852679219)) (node (node (lf 114910844690577) (lf 900827140072210486) (lf 114910844690577) (lf 114910844690577)) (node (lf 11437512781245968695318) (lf 109963242962996) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1777863) (lf 882796797167697958) (lf 1777863) (lf 1777863)) (lf 1711436586065690716)) (node (node (lf 3959644179) (lf 9664036880) (lf 3959644179) (lf 3959644179)) (node (lf 175926222979120) (lf 113263388508236) (lf 175926222979120) (lf 175926222979120)) (node (lf 15101305045) (lf 855780697229885476) (lf 15101305045) (lf 15101305045)) (lf 3391773))) (node (node (node (lf 40134926082057) (lf 3473761) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061833) (lf 98960341893148) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772246155) (lf 936836692550746120) (lf 15772246155) (lf 15772246155)) (lf 15638241449)) (node (node (lf 5301854223) (lf 13087473688) (lf 5301854223) (lf 5301854223)) (node (lf 11879645328) (lf 123156577386536) (lf 11879645328) (lf 11879645328)) (node (lf 123709085573325) (lf 104466222268430) (lf 123709085573325) (lf 123709085573325)) (lf 16443662549)) (node (node (lf 46732801155093) (lf 13087752250) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558553) (lf 927841584031465526) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288969) (lf 96767761121328) (lf 6510288969) (lf 6510288969)) (lf 1720444884563640414)) (node (node (lf 1288081172555055126) (lf 113259361976336) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 97926681079912863791333380) (lf 139652204838996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 1044926379994841126) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244331)))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 1335431) (lf 1335431)) (node (lf 352291) (lf 927825091356885016) (lf 352291) (lf 352291)) (node (lf 98531217785703672605851654) (lf 122606553661476) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 104466222563378) (lf 1925315) (lf 1925315))) (node (node (lf 7379382255801213173892) (lf 3195253) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3959791659) (lf 92369580261406) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301325) (lf 9002947931467330224136) (lf 121510062301325) (lf 121510062301325)) (lf 9224444023324234301610)) (node (node (lf 44533509398543) (lf 107212987432990) (lf 44533509398543) (lf 44533509398543)) (node (lf 6863008549520194945170) (lf 524332) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728659) (lf 103365904564244) (lf 1728659) (lf 1728659)) (lf 16577880247)) (node (node (lf 12282159251) (lf 15033172003) (lf 12282159251) (lf 12282159251)) (node (lf 103916399583387) (lf 113262180548666) (lf 103916399583387) (lf 103916399583387)) (node (lf 1007643) (lf 134151156957240) (lf 1007643) (lf 1007643)) (lf 3293443))) (node (node (node (lf 4630683653) (lf 3408201) (lf 4630683653) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 9297978751853001097240) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99135164195684672269221896) (lf 950373882396278832) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241477) (lf 1071971073140834384) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624500363) (lf 3383707) (lf 13624500363) (lf 13624500363)) (node (lf 26941055082509) (lf 10603724830) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 6272631652368769122316) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8523735143)) (node (node (lf 97317584773263) (lf 139651063988268) (lf 97317584773263) (lf 97317584773263)) (node (lf 134702859460787) (lf 100067638165556) (lf 134702859460787) (lf 134702859460787)) (node (lf 974937) (lf 103365100175396) (lf 974937) (lf 974937)) (lf 16980599027)) (node (node (lf 118757994471574) (lf 83572547584016) (lf 118757994471574) (lf 118757994471574)) (node (lf 16912982196) (lf 1135023662652096576) (lf 16912982196) (lf 16912982196)) (node (lf 9224371956932425629850) (lf 1099005863165591656) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3358995))) (node (node (node (lf 13355786375) (lf 3359063) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 123155503644696) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262138234951729288) (lf 7674485120582419595272) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040911047)) (node (node (lf 79174300680324) (lf 9664225296) (lf 79174300680324) (lf 79174300680324)) (node (lf 1450033) (lf 98967321215016) (lf 1450033) (lf 1450033)) (node (lf 44535523156041) (lf 1062953975060201484) (lf 44535523156041) (lf 44535523156041)) (lf 9224480056519836713138)) (node (node (lf 1543675923) (lf 954870335600754742) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 116560312827956) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023635) (lf 1098969579281874982) (lf 2023635) (lf 2023635)) (lf 139105067245757)) (node (node (lf 12550660251) (lf 100065222246416) (lf 12550660251) (lf 12550660251)) (node (lf 175926222979120) (lf 138552156323916) (lf 175926222979120) (lf 175926222979120)) (node (lf 16980353237) (lf 1044925280483213348) (lf 16980353237) (lf 16980353237)) (lf 3522845))) (node (node (node (lf 79791760605869319544422404) (lf 3162467) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318121824421) (lf 12214255644) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928551710789) (lf 846766899026231304) (lf 59928551710789) (lf 59928551710789)) (lf 1925227)) (node (node (lf 113809185431687) (lf 100066497314844) (lf 113809185431687) (lf 113809185431687)) (node (lf 30240126951443) (lf 819754091852234796) (lf 30240126951443) (lf 30240126951443)) (node (lf 123709085573265) (lf 8781587005880947834894) (lf 123709085573265) (lf 123709085573265)) (lf 16443547861)) (node (node (lf 83418980840614172431630340) (lf 1335360) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953443865) (lf 1144014369366474806) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564368585) (lf 1044931881311469616) (lf 14564368585) (lf 14564368585)) (lf 17114783983)) (node (node (lf 105014032031887) (lf 139647641436176) (lf 105014032031887) (lf 105014032031887)) (node (lf 125907840344261) (lf 116007603699720) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305041) (lf 846773498377797674) (lf 15101305041) (lf 15101305041)) (lf 3227955)))) (node (node (node (node (lf 1597579) (lf 3440961) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 1143997876691894296) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 14966816928) (lf 15503843527) (lf 15503843527)) (node (lf 8929278100447367282850) (lf 130854501072952) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1006739467) (lf 3342709) (lf 1006739467) (lf 1006739467)) (node (lf 90068884532266470469812234) (lf 810734798640676894) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130305886822541) (lf 738678309214519308) (lf 130305886822541) (lf 130305886822541)) (lf 13429720636300764741676)) (node (node (lf 44533509398537) (lf 1008913529518686238) (lf 44533509398537) (lf 44533509398537)) (node (lf 8929061901273685835922) (lf 1008918473160097836) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 12751142932) (lf 64327135043605) (lf 64327135043605)) (lf 2007273)) (node (node (lf 1253401) (lf 1135030264486920288) (lf 1253401) (lf 1253401)) (node (lf 138001528610987) (lf 9298167921729048674362) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810635) (lf 127555966599272) (lf 1810635) (lf 1810635)) (lf 3547567))) (node (node (node (lf 11074117765) (lf 3457357) (lf 11074117765) (lf 11074117765)) (node (lf 6912663591) (lf 954846689523925016) (lf 6912663591) (lf 6912663591)) (node (lf 128106595147973) (lf 14966833340) (lf 128106595147973) (lf 128106595147973)) (lf 15906676901)) (node (node (lf 24740957888523) (lf 3506559) (lf 24740957888523) (lf 24740957888523)) (node (lf 3288686631) (lf 9298059819944828796958) (lf 3288686631) (lf 3288686631)) (node (lf 131405666967751) (lf 8707601870102859120652) (lf 131405666967751) (lf 131405666967751)) (lf 140203773485263)) (node (node (lf 97316510998665) (lf 954862082686615587) (lf 97316510998665) (lf 97316510998665)) (node (lf 1098981675319574692) (lf 8264979113515059462196) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 679959) (lf 1044925284241702948) (lf 679959) (lf 679959)) (lf 17114816747)) (node (node (lf 1269787) (lf 9663905808) (lf 1269787) (lf 1269787)) (node (lf 140200551833759) (lf 17046683712) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389402717) (lf 846768000416923684) (lf 8389402717) (lf 8389402717)) (lf 3293461))) (node (node (node (lf 13356032135) (lf 3391835) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174537) (lf 10603446300) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302231115) (lf 738678308946083848) (lf 5302231115) (lf 5302231115)) (lf 1621353597059760200)) (node (node (lf 112159649513604) (lf 107212584484888) (lf 112159649513604) (lf 112159649513604)) (node (lf 4362477609) (lf 102265856147496) (lf 4362477609) (lf 4362477609)) (node (lf 44535523123217) (lf 765699907113009166) (lf 44535523123217) (lf 44535523123217)) (lf 68727329300565)) (node (node (lf 12013723795) (lf 12214362166) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161174) (lf 9298167918430513791028) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2023623) (lf 103365502828586) (lf 2023623) (lf 2023623)) (lf 16980484285)) (node (node (lf 1279038238836817932) (lf 927820693310537744) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 614467) (lf 9298113889528636407886) (lf 614467) (lf 614467)) (node (lf 778319) (lf 1098981674178215972) (lf 778319) (lf 778319)) (lf 3473695))) (node (node (node (lf 92918464454791) (lf 3178857) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104984289447) (lf 524316) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535388872717) (lf 7674611221371986198536) (lf 44535388872717) (lf 44535388872717)) (lf 7449960523)) (node (node (lf 711647915559436422) (lf 116561319460892) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 92484965266054652776169490) (lf 954862082686615596) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 123709085524113) (lf 96767761055764) (lf 123709085524113) (lf 123709085524113)) (lf 9298262528114529304756)) (node (node (lf 2080579607) (lf 13423370312) (lf 2080579607) (lf 2080579607)) (node (lf 32439015923739) (lf 113261912113206) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843417) (lf 97867272749106) (lf 1843417) (lf 1843417)) (lf 9408965512754617893054)) (node (node (lf 8191210140627843072142) (lf 10200776728) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111747289221) (lf 1004417075240370184) (lf 117111747289221) (lf 117111747289221)) (node (lf 843877) (lf 104466222497834) (lf 843877) (lf 843877)) (lf 3424565))))))
set_option maxRecDepth 524288 in
private def p28935 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf6c318851f07e50e6662e80471902086c1568c7f0d160e6464b833b1d4a0a921ccc6d9008e32041568c7f04361a2c424822f17fa2ffc22d8239066a320c7548c8f09360e64246449b87c2101c3568ea10bae15dc296448d893612342db43998d16086c1cc82a29d5f1e2c3f983029d53056436783db0c62147c44d83f308e6032c35687491d51116e0238c81055a31fc117821b0016010c22d82a7191e320c1be83db0c62147c10c86cf02b20c143f9878b0f7220a40bc80cb07e52b4611780471902086c5688e95191e0f6c75a82350466002c012803f18a2317415682bb18fe324c644845b0d160a9c19d8c83075a325c35686310a3e3aba75acad11d2a323c1ed822f008e3204310863f0c86324c64b82bb055e314463f8c89007e3acc056833518ba320c06f851f006e3abe239889b07e52b465688c888f9722943f9479f8f3e1f2a755c5b109513aa637481790f331e6444e4c8587c2101a57ec05f0ac92b467578c97008e320410d8bfd18ba321457e803f046a3a5431c8c8f1922147c1388e9d15a12bf657e8335190631747578c97045e086c628802f1d2a323c1ed86310a3e226c1f984731d56120c649863f0d1608d4356800b075a0a9a44dc6cf0f2b20bc3ca889b0dcd2bf61178ea9191e3ac431f8c931d663144253848315f93ace10d803f04613ac610d82329d5f086c3218c89067608ca756c05904953aae63f804719023a1c1608eab00b2315a755cc7f008e320410d8e870586092c32c8c949d23086c748431784360c5a446c79d11191fae45287ea9d53086c0218645046d3a9e10d864304652226444869e90fb18143ce887c9d4b011c640821b001602b411c8c510c7e0aec649422f845e320c642832318b93a661f1805b0992195c211422f845e317263ec77b0d891a2635386878d0e1a242db47ef9d0e0d4c64646eb833a0d8a22dc03f18a2002c0238c8104360aec6448c9307261baa14fc21b0c861b4411c800d063508be642832d1912325c190821b045d011e10d8c8518ba011c1908323065a320c6448c97045f190c11c800d076a0e2c646404798ba086c22d82771d2a323c1178ea5191a011c11a80090496091c32a834706a63244641862702b2322419d8c970a3e1b3c63e8302814b1fbc14f404798ba190c64b845b04ee3a5431c84551d36188430384ad18fe3a94647803707b6086c124824b008e016462b80a5191a0d4c64181590d9e001c3738e990f1112b613b821b1d4608d4303860909593a9613b822f0436085c10c8c7f19063a8c11a86070c12092418382a29d470024005824b0c1e0a92117ce95191e086c119822f04613a66452889498fb1fcc3c588950dcd0bfe0ac82fe88b7323422d8c9718fa3224649864304360cec11c800b007e010c6288c8f094e120c57e82b518fe0e341504e978fe622944064c7d98fa116c64b86430eb63a5a22dcc7d1d32320c22d8347191a3224745c21b066a3a2a750c3e1008619142014e9b8a32147c647878d87c2010c32284048dd71a2c153445b98fa3a646418c5d0436116c28f86ea88b7116c63e46eb991e010c3228e9b0471116e22d82851922192c31282511d32320c33088810f1a225c375874919120cd41db4e9d8af214ba22dcc851d2a323c3188e9d1922192c130845b0fd61e2c74fc87f0cc1116e6428261042a116c0288c5718de04dc17447bf82ee1e663cc87be9d3b3a64641821b0c7208cc74dc33519113a6610a8c5d190a0564367834906061fcc3c588951d323a5464786310a3e1b9a74ccc85069208543678c5d02b20c0c3f9878b10fe09441428c910c4a192c3304e978d521a143458c95059a31fa3fac8a70fe9001610c826106920012416c5d7076d1fb605682a4800b116c00283028f5b154c39144ad8496004c15244a7895a167c25346a190ce1eb21dac6d1063908be62e803f18a2009400583db04361824310863f0c8608bc6498c970906147c1f98829105a1e2c3c887ed11160a9463f82170cfa028415a829f0d420df43a483b519113a5610d80430c8a08d2749c695016e0a9a748c6430da20c74006823890f31e4443c86049d1f02c4746c69105493a2e1c58317862e0c64006860b04713a262e785750bf91aae35586090d5d041e45b87d8820b041400981069d0f31f464082bf18fd3a162f2857d09fe17f2741c5e50a2215d42b24e818bca13bc23284cc9cc3179c7304e7f815a035a224c449087e159273ec6910d8d39ee3a287430c3d39e672782011cef0754011445b8c96090222ac45b0a9e1152346c68f0d1a16da73ac585037139ce2c281ba9ce321ac334c8ad1099199e33485ff0ccd39be2e3852303c239b642788a30fa139ae2e081e10bde39a63e78e67915a21aa732c45f090d15062a385410ed5398e2f3841908ca13b42664e618832134272fc4190bca13cc2664e5d8e761d9a365c7410daa0c72154c69105511b26365860f0d91396e3ec88b70f8539662c381ba9caf1dac72ac7e110e622fa729c1c70709394634a85b6837b212415383990b6d06ce0de8553036521261cb80b5054d0e8e41588a710910e861d185b50741393e0ca81d30401393635f81029c971a8c352861e9c93178c0e08e3e9c8f075c0fd4e4586ce0bd41a74e4385ea0cc2720c5dd0ad216ec2f84e3f831207ba71ec5bd09ce121a057c0ab015e16da113c213044d) (ReplayFast.packedGroup 6 0x3df60478e729ef7021403e80229ef316140db4f77915a204a7bac8b71009215e45b88570a913dce77083d49ee3165c76a452d8af614b2412c82710493dbe45e88479126211a7b6c06d03553da62f18f689ed705ac0d44f2d8bc63cb27b4c5c11ecf17c44348f65916e1f6471f4f638ed63b742f84e8f9d1e0e9a7b0c2f51ca53d7e2f583bd1c8d3d7618383409eb70cb40d34f598a2a16da7abc6550ce93d563938ed49ea705a40f14e6780da069a119c639046522660e0872703c622647334f5183c6226445a4f4f83a6008a796c7271e5a38fa7a6c56f09d217ba7a5c5d70a593b2e2e08eca9e931cc47a14c7f9036208c45b88730fb221c463f4f478afe1a2e288868a9e8717847a14f459d9605fc43a81ef0fc7209c3f14f4390d221c445b8873102222d441183870eda3d0616183d29e7f174427e85fc9e7b0d3c79dc8a3100d3ce62e085711d963cde0d48f3590da3cce45187c69e631c44386861e9e5f1cc478d8f2d9caa3b52795c5490f8622dc42b4f299036208c45b88730fb221c40f7858d0be1314662881ee9d8f3b1c76a4bfd97fa22d2788c5e10b823c42776ceed0fb13c9e39f873d0c3d3b7e28a873d0dad3a762888e9c8fc31f8476f83d29c270b3c7094f258bd21d041de877e9e4703e42664f218a2217542964f1f8a2214b278ec3f50a5135ee6bd8d59059a351a78dc1891d753c664118c8103e13c5e31a86a89e2b14442944f1390e621c2788c5711dc617c2787c1c703c53c360f18f0b98ba1f12784c1c102fe2b3c0f74e5b9cb606a204ec17f1d75026e04d800901393c1e17083d29e0b0dbc1e84f0386de0f52780c2e107993bfe2f180e503e53bf629c85f09df701b421b4ef98de21be430f4ef782d6325e2858c969deb1cac3a64ef3860e0e92778c587036d3bbe1b5834e9dd717847754eed916e21a2733c5e11ccd3bae2f88869116e399e3ec88b51ccd3ba62c38c909d8b17847624ee783aa03c40fc4e898ada142c744480b904e202a772ce411dc70f44770c8711dbf21cc4114edd90d23b6e45b88b49db31c4c0cd8ed7860e0d7a743c5cd1d0d3b562f087090ed53b4e1dc819b1c8d3b461ba83d09d9f16343a64ecd8bc217c429b876a9d9715c42f84ec98ed63b1e45a88b710360f42762c5bf15a23a944558537115a21ac2f84ec3839a1cac2f1818905ea0e1440988ad0fb607ba760c7091d493afe20c84589d7b22b44554ebb8bc607340f74eb9915e213c2924eb790d6390275ac85310e622c43a64eaf8e9a324c720484f9146213a754c50b0ad214947388e409d4b17843938ad10ed63a6e4558e8b915a22e2744c5250352213642688ad0f893a1e2f0872715a222ac45687db1172399e0f785470ed5325e292884f11461f440f14c958e9a17c4649ce67115532460c981b6991f0c1c1db4c8d8a221bdc346861e9913165c3a64c838db21d32640c8730fc131fe2f8853903dd31f673481e298bb22b43e74c579c9231461e88bff8fb22ff645b881a95f7064c57cc71b06bd2b46393874c959f078c44fc7d9113322dc3e64849831e391a418c5e51d111fde0ea81fa8fe717541fa852a8fdf02b474647ed8d221b12052c7110149058630a861902c20c723e4c8730f911ea610f80ad054d1a4e09680d681c3195434940dd81ba002c070479d8b0615923c8cafb15ee0db4567478b8b0e06e21aac18f06aa0f02357c65504fe3ab2345c5cf0a591a0638986778b0619cc39145ff81620a92250c3db09060fca247c86710610e6624884a10b6d08be1ed851f07e106f62bb8564814b196c2b240478d160e6463f81bd045e086c05286770cfa1a046498c950c7e196402382390012093c14e8af9191a0eec3624047814a18041cc80470d5e0d1c3f78c830fda32221a9c79d113d029664485ff15a21a2c13d8c9106a6192464a8603073231fc10b81bd045e011c64082c10d5e323462b83470fde320c42482e1091e31bc4e6837d02560c0462887f701421e4405245ff86a6180c2ff8ad10d1609ec648839918fe085c128822f066a0cec6418c5d192e0564357834706061fcc3c5887f112a1ea43334353991a322434581bd045e0d4c64186af068e2c0c3f6c39918fe085c117833b18ba325c0ac86cf1d5e1fb2424c1bd045e2bea3f6cad10d1609ec648862504a208bc43f88950cca1ea637384251d350d4e1a98e8a8d5f1a2c1cc8c7f008e320410d86ae8f131a14354475983b6076401146af85860b0464a8c570cb21a4e02c824e8d170e640238e86893f229c3d4449b8f12001a247cc6f03ea1dec1e34399808e32046468c89071a06f410d82a1015a02c4628815318ae043c4e743978c9e31f20dec0471902086c0de86090c7e324c15d82af18a21fb463f41bd9912011c6408c5d072e0094017803718a2323c1cc8c93055e06f463f4399893e126a0dec21b17fa2ffc05681bd01bd0e5e62e80471902086c1cc8c9305760abc6288c7f007e02b411c80df066a320c19d8c97015a086c5fe8bff091e147c1cb448f88e6324c31580ad045e086c5fe8bff1136116c1cbcc8f037b127424781bd0d2616dc1cb82a0880f2264450888a87333174117821b0732314401f823906760cd464b8c83080e126c239849f191e18c444d845a893700fc5fe8bff01be1abc3b28759015d123644b88a71101101e28c851f191e0f8424f840688b7)) (q (ReplayFast.packedGroup 6 0x39b61dc819b06bd287e3718a1e992f17942e884f90bf932562ee83711f4d2c860e081e2963b17347874a118dc62842589c1c11e59287e28585cd143d2c4640288b0961f1c9c2e6874c960b177464a48ab915a22ac3a64b03832606e250fc74d02e63ae250dc5dd1d95284e07880f500451f6645b87d910a528462e68c96941f063c7af45f18bba17c2500cf0d034921261028ed28f231794102884880df1e0403747398bc605fc0f746fd8b8e05ac7874449943a05ac5914233843608ca037cb170f222b4c37e84490ace15e42bf8583161e01ba224cb170dfa2b4c3c88449160514a679981aa8893284450d836d06ee0dcc5078a1f0e721c4c7a18fa3160a1c8c2b78a010a22175c2948a130bd6066c2244a118bba28441bb8f728dfb1bf4581c785164d0f3e5fe83ce8dfb161c58b879115a62c441b98b1516061bf45958b059e8615a45914aff90360f4a39cc6f515fe2c142b48f428e6f1ce439b861e96232c5c3c88b1514373eac5954839914620e2291c50b02d63c3c736852280df2c6c5898b21143601bc1bb8fa8961f2c3c1bb8a111e86287a587c5dd163a28445878b1100de05ac7658fb39e6a069258ecfab16391f1e3e388a3103e0f427d5c7311e8614dc7644b2590ea3c3c3ebc8270fad2c7650f8b1d164a01bc7d4c5c702d606947858f0e9f4b15c47a14b1f831e080c04781b4916b135c58f476b916e178445a876a9f330db47cc4f43838e17042ee87311e8617c27cfc7d11e660692745c7311da9204e3848f9f1f363a2c4094fa38b821cc40e38eeb9dd614e429b8e569f3f1cc47b04f238bd6106427a8f229f3b15ec37e4f9b8e623e262f0876a9ecf03540114f658a16148a7a5c0c503c91e463c287909d1305ac7444f4598ba2072403c7dd1146201c7cb4efd8f9e1eba751c5cb1f113a361048e848f231e445934a0d8af23d2a3c8cea30f2215c450e47918f222c5c7518efd15a63a3457b8ef314193bf63c88ea30b8207042f185f115ee21a47b28a0e9d472c9c751856915a61e4458b8e8d15fe161c7d18b2295ff1bd43798afe9d471e4458b8ad31d463a345818ef3875a3e7a64bc173192d3a8e2e081c10bc63d9c5854e8d8b8207042f18c7f142d38fe0b981e2961b0c9c0f14797800e219c3cb4b0187763e9257bc5c1038228662f18f448dfb1bf47d14a1786e60f421d0c3a103b6285610f8e8c939b05fc0d4452d8a22175c296493388d216da429c5e31c7d1e463c287908f6331743d848418b963eaa402c87310a51ed641387b48f9f22dc42041ad8e760eb477941a5835a14e40d24791953a3a8c1d68ad3162e1f3c5808781160a1e4450683771e211e461d685c1142a075c2f5818f0b0e212410082030f221c4c1b1805915a62734173893305d2092c61980a48f23080c3c88804942b177456983bd07722c143c88efd15ed21c62cb858b03c51f3e5938ad3162e0dcc2ee85c10f9e0ee47c68ed3161a084407c82df07ae208c43988711d9617cc72085f1142e136426e8a190ace28547cd8a12961b0ee4389819b1da63e342f5858704060d7c1b1822115a60ba416f8ead185a02923e7cb1715a60dcc3e787811f3a177450f8fa916192c260d48b079e66207a3e7cad306e617ac3e788490406201656982e905be382a3e7c5c10bba2b4c1b981d7077a0e341c583d11036208c45b8873100a21c42f885390a6e1f3c7cb8b0c8f9f17042ee8ad306e60f44411887310e217c42b785370a7217cc26a881d115a1f3c40d88b7116a20142c38ec90ede165c35881e305be2c240fa8b069e9714447a54b098bba2b4c1b983d1103622dc45a882310e621c42f885370ede14e4402818f0bd607e40da8b0905d235b4193875d1af92c2607c81331612356416683509f6313842e085dd08be3eb43d787b3116e224c420886f096a14d42f74faf8a7214dc1a84f1d8a223c727d6c0c509b6048a3f9c5110fe53eae06281e89f5305a47d3c1831e713a8e3c08ea29f4b0c1c57d4e8f8e363a3c7924ea396562c5c7518a9c9f3f0c1c37a83409f37144437985d71e393d2e3798f4a9d473e6c7cf873b03ae0e9c1d282211f1a0c44751819b0e260d8a751c0b100b23a8c756861300453e7e7cd8b2715a63e945698fa71f3b3e742f08f9e9f4f17ac424820315a60ba47d34de9847637a27d3c2df1c1d3e6e7cd8b269ed715b47b54f9b8772075c5698f9b1f4b0db45854fa38a223d2a7d0c18f040606da7cdc5e115a63e6c7ce8f9f941e3dce16f8f731d953e762e085e11df93e6e2e085e115a63e6c7ce81f505be0f5440d8823116e21cc40288b510e217c42f985390a6e15bc26a876f0d622c1e7cb8b091cc22c1a7cec2e915a60b7c6b84f9b831e17042f585e1040607e407c8efd1613178458482df0d760f5440d8823116e21cc45a88710ede14dc2f84efd8e120b7c11d83d51036208c45b8873100a21c477e83509f330b7c1eb4f9784760d427cac16b03c531462f18c5097ff05fc1e88bff1d753c662f182e101ca3c641e94f939d7a20727c8c5cd02d23d4c7c7cf0b03513a3e3a083bb03ae3a3c7c64e578bc2395a764c5e11d913e362f5819b03ae08027c5c1c71ea53e2606281e09ec711942db435d8bba16fc3938f6286b70d6c2b1835c9f0f1f5443988b09caf395c0f74f8583263e0e2bd81b69da717ac7694f8197fa0f4a7bfc3bb1dad) (ReplayFast.packedGroup 6 0xfbc4198006a10b02c401150838e4e287a63ec16b0b8e070463e8a1aa1032c7483fce69143541f61b581a8a0f73fa44344f4380aa3d0a83cc3e50b6d41de07781eca0eb0f9c25250738b7617ba838ceed1c8141be384835ca0db041c78d47d99c8207343ec88689ee31a5405b82a49e7707340f8480990123cec64088bb1ee106b60eb81aca0d707343988eeaa0d300fc11c50678d0a187a338c67107ee1142832c30720c71d041d2506181ce07b282fc6c10d7e187a82ec1c103dd416e2118564a0b31bec78f50578e56206282ac7cd020e1f3c808d01103d9414e07281f0a0a3041c0f8504f870a413640b88b2a0972c8473485f0a0933c4c2f8504783220262822c0a901ad410e3a0877ea083018c0dd503f832606ea81ec419099540ee4358fc598ba3af47e250398b26122281bcf130be5020604081910f1540d622f8818a0671c3436b440180821002818c563036d40be2d984a8a05b102c794502b8b7615a427183e91f9940a607b80229f9f3f3c292502780b2093a812c73b075a1d9a444c6051111408e33d8818a04302340d9501f811a06ea80ec1bf0401406e18986d6a033153c2b081b888c7118c00350178cde187a80ac645190921be423886ea027063c0dd50118a8a12d2807c4d91e51403662e81e09ff305fc0e08ff8a0170efc0fd50098082100a803c4b3200b3dbc25d47dd82fe039c0d38f330fb9400e05480da886f20e421b50018b8a05bc37185249fff066c38d8ffd877e0d7a7fdc71b077e1dfa7fcc0e503d93fde339866f08053fd645d81830f353fce42387de9fe3128c02084049fdf21340d24fed8b2612ea7f5c5971f113fa60838edb1ee33dc442948a183ae0802422c0b114291f763ee884511413f6e7ed8ed49fcf1aec3b74fe58db23c7a263c68d098e11c27f1c419099933de0748cf69fc3102c25a4fdf807a10027eec4670b6d3f6e45f8fd9990207ca738ce710a413f5e2e085f103823f56434810703d93f460488fd09fa73b742f84fd18b0619cc7b94fcf8cd221ac2f8485187d23d94242883d10a13f367b2866910d617ba41dc83b117d3f2e0ca80229f931c9c7c44fc783f2075c1e14fc590e21d327e1c8af0e993f0632084029f7f1ac47dec46509953eee22f84b49f73165425a4fb7832a058a7dac659049d216e3cb885a9f5718dc2014fa78aee3c7a7a9c5cd1de91bae098808710ed090e12186ea9e9b126c3dc4f398086191411c4f2988be12ca784c5c11f553bde183835a9cdf19cc73784588f571eac0664eaf88ca1332754c699095139e62c1867308ae39be2af87229cd7070439c4c8d8b2a078a63fc67308a91eae3c787aa916f1c4c39148ad9e6a286a453c03d0a55229634c874e91471bbc64648a18bbe3e9a44dc5bf1d5d22662e68898912f177479c48938bba3ca2448c5e31e11223e2e38ef6910f177463f487b864a226a43bc5eb1cf121ce2858e6e90cf177473548658e123e5a431c5bb1d5121862e68f52904f0d9c72147718bba3d32250c62d09410bfe10c82fe83e3178c0f845f58bba17d2181c21906050c0610c8300860b086418243ef87b60fba1f8c3db07e10fce1ed83f2896b177c25a45258a161492290c50b0a4117ce2ee85f283db178c0f641f38bc607ca3b6c5e10ed912ee2f087708973177c25d44b78bbe12e2259c5df096508a62ef84b68427084c11442258426089240bc827102d200e4138802907721cc41d47d590e61f523c7c8a10f1d20fe45388969057229c41547bb914e1eea41ec893107d1ece44987b28f37228c3cd47ff91461ffa3dbc8ad0f6d20d6456883c903322dc41a415d916e0572408c8b710211fc645b87f088c72064231485f9032221a419c8191065105e43384168f4b219c3d2480f9122203a3dec8910f79181645286048937229424d485d914a223a302c8770c09216e43d86048b3321942cc485990c2166241dc8630b3120d642e85988f6f217c2cc454990b615223cdc8590a91118e41d8462882f20d420b415d8f6e0572003c79b000d1e4e3c980068f1f1e3c00342418c96085610a824083df178c0f74fab8ae217be2ee85ee9e3b15dc2ea8f1c8edf17843b74f3f8bca3cfa58fc585163d1fde2f587f688b700dc22d40e1843a03822ffc21f0bfd3ab610e8eac8fdf087c3f743b584420ed2748c3391d210a7e19c829e98f3196473e46cb84421b2a154c21f055108e610d8238846f086c11b440587c2101236bc5150dad058e28b8162846b086c11a4231843608c2126c21d0499093e10e824e8543087c15045fd8bca17f2125c21d0495092610e8248848f087412345318a2214c2295c5110a5514be288852e88e30f94238440187c21002201c3e1080513362f384cc88470f8c21142a3843e0a8a153c21f054d0a9610f82a4899f179c26744cb8bce132a268c5e709a1134e2f384d28eff17a43bf4047808e31e218ec22106390c7e110831e8637088418d431984420c627c6c1931cb107fe2f581fe83f317ac0fc4e478bd6391a0fdc5eb03f507f62f581fc992f15f464b4edf87723e3238ac7151dbd1abe10e86ae9d27087c7494e4f8bd6393a7d4c18d036908062f582009f4f07b42ca84b49ee7106427a84589ebf11942544f4380720252786c5e708321592773c7690f0d375636c87229b7f0cb41978dd484c7098c6df4ecb9eee1f6a75cc5eb1dcd))) (q (q (ReplayFast.packedGroup 6 0x412e0b9904aa2c30e1440a8f77190222e47c550db89a2133c21090da837b14440de44b389ba102c259515f820e178c3958ebb039a14fc40c44c78b6e02cc2634f7f8e363dfa8aeca110b2e287a8acc1d70bd61cec2ec85b6a297075c0fc51438406063c0dd8eb91ef5412e2dd85692095450628983e30b0e1c3c2b24eb58dc63ad289ac5750b9e3c52867c3e50c2e0f8c30984f7219d44ce27d8c48a2631d1c2db50cf8d8a132a854c2830469424e1f083e30b0a115a80bd0cf1ce53e2e0e68f439f123bb62a381ee873b0e742db4c298e3630a2625c5bd09b2117c854907298930f841f1808f0b0a114a61fc5bb21ee41ca61cc28514cd30d62bc852a9863161c28983e30e2630a60c9856498473c247348f8a983f424c0f74c0b83360d8a236c0f308da13321c1c5cf0a550e061c185970701223e33590168ea715b4447474b8e96162c3a947678be63bb40f845a98b16165c50c455d9db6449a2a6c5951dd508962d48c1f044a17942ae85eb0a9a44c409e91328b531d9c2d44c09827e3d0a601c0550129300644983d4801f003c06f45a9844a16a42f285eb041a452a056c0ad0541299e31c875b807e08d22d4c5e50aba17ac2a6915d036d0896611875b044a16a48b18c0a8ecf0eb48a1475b844a30242d4d15f2269169e32a82488b4b1b3c1824225984616948b1822487531c7c1a1433f8c720ea2112cc230ece089431f91310bca17ac89a803b14ce08d2112cc231872038c19f8c01013e44c408583210bce17942f58c29186200c415b826515a608943f386a1019a11cc106808d02a60a4c339850087530a1c01d8234874b0a048ac433f8b4a16a42d39143180630d48a083a9074a12b419f875b0ecd30d62f485eb22820c1c1e44c038bd217ac8b045a59806459461f85a52285299e046820c8b4b30d4898875f18960aec89a8c4b0bca17ac10685a50b36052c0468c49095201bc2408a66a2cb44c40a491349847307c61191638bd217ac8a19161875a0f1a8afc13122614576107813d0371456e32a824ca2b3195402a824ca2af0154125515580aa091a8a9c05522a31954125514f809201d28a6c10d009201c28a5c5e90bd60f1c6115149a2261db25d4c56f1751156e36787e50f960c021d2c5a90b4e156c2f4855d0bd60e941b083c8a28f1c9c7755145878e0d7a8a1c5e90bca1e1a320c6410e4545062f485eb078d44fe0268214a27b10cc33147678b4e17a42f2859b0ece1e1a89dc6490cc544e605882a8a26f07042e081e0a26b17942ae85eb0a9a44ce0dc820ca26317942f5820ea20f1bec88350738ad241ca3b3c6f50ecd44be32c8eac844b00c41124ddf81620164084434d8652377a1a5c34d0a8e0d2a896c4471d4144ae41987a6a25316041048f3ea24f1aec3b651258816137425a5123807204a480151218d0a1a9a88fc5790bae1bcc78a511d889618dc01e8404a20f161c79091070a5d446e2b784dd0bdd44662b785f4a22f016438c51158a6a15142f78eed03dd444e45e88bf108e3c4c25985350bdd44462bd80850369443e2e0910d9dc617c2885ccc91b9a0af470851098cde1c8a883c7130326441639181b9080700f431b844b0805440e09e814b094944060b58c94a1f7440487d8cc3056632ea87dc2b521f544066698ddd0562380287fce2b1bfe0ad466850fd8f6a21d2849c569212543ee15e8dc4a1f31f1462e81dea1ef39a40f250f58d220a8a879c2b31a1943c683f8f8aa04f0a0c11841e78b96032c0f341e98cb2409a0efc1df0b1a07a2877c2290b1217ba876c5bd0bdd43ae07e80fb004543a60209002a1cf221433150e5808614aa871c6130c2e1b1a870c6090d8d1c6612787190cb21dfa83dd07b0be142a6854886aa1bf16fc2f741798f7a05e2806d00d0fb5437672790dd040221dc2d98421099943762b08199099a436e23680228fe7134426785610b6608022bbc5770fe54366020852aa00f1aec205845f200d284e8648a131cef43240ff81fd033239da86bc03f214d43560548102a1a715c42f850718312070483881eea1a3075c0fe50cf8aa6158422b50cda0e2214a07bc42101ee1332865c2b91b8d3b2e7658384a193074c0ca81faa18f1b8c4314fcf8b763f3a7dbc1d31f6d431616384ba817b030405e50c38f4a2212860c86b143542fe0e985b69f1f3e3c7c545058986141285ec183112d42ee01c80d8a173136422f82289f9706647e550b7818a326272dc16b0ada070472d4e898b8e060c7444e5b8312396c42947dd88161f7275aceb50a49200639f877e866314944008330a16b1a743a750afa15e42dc85a8df6a16f0aac15b8cc2a16b0ac466450af9b9a42bc6e250b385560ae470050b185663842857c2ad197542b632182388fbb01b43ee4edd8b1617c2329c76f1dba17ba328c6530ca21592855c5bb0a4942a641a8488a14f18fc11c43cb8bd617a41e541a9830606a2852c3e91ec92c465888ad09017002c152480590162302400c80510013cf63848f3d1175428e0c18f6aa143071c2e681e4a13f062444983d09f230dac7c8509d82d2225a446c7fb111a1a7a83ec16920f9426e0c48efea1333ccc7b550978ed621a284ac7d51029424e77690729d6f317475b509189ce0314433508f82d6225a846c86f096d422e32a824ea113002c04b508790321f32428c56b10a102f606280bd000f) (ReplayFast.packedGroup 6 0x17cc7dc88688837106c228526786ea0dac5ba509f86ce427a455cc5107a2165c455881c8ed71dac40d526590d23bb60838edb0eda1dbc2cb8eec9dbb206c41188931db63c4c76e8540a4c71c9c1b38ec69dff3b6c08385411dfd32ee15d8cbaa4c321a42f9525f911e0a4a92ed0ad07fa08e292dc7430e8a223c73d87110e454966393874e9eb73d6c0d543d586da0f5292bc0ef16fd49568ee86e4a4a703bc0f952518e4e449c7ec88bf0a723c4c8df4fd99fb2449a927c57106de427a7ecc8bf01de3f62926c7270ed9491e3e18f33020e21b4923524b90de12d2924c68d0d8921961b88864a42b48545d5524180d64902923d0d30b1a1ce22d4c57102fe1c2483d85a90b1a395a922c7091cad490e2bc8f20a06f40dc45f524186e206aa91fcef922113ee63e7810701ce07cc0f885451f7148f60bf81f2a47715c48df523985c2275a3d1c4d90f4548de77085f481d703ac35a885aa46b11a405c50798a2641e28c6c2db07a52e9e8c6886893b7276c2708ba6a46348c45d5523389d213744ef514583264512918c4e913c1058e18881628107020c73a522f89e248b623284cea4571cac914c5bf237e20be649874e8f7b1ef441751cd88ca4734269522785ca2c2a912c4e116fd3d8e03181b88933179c7b143ff87fe14aa248c4990922132a911c66307de488641588809d5302ec754503d88ca13b481e521f88ca1b047acc61f1cf63d6290ec58d0bdd404622f80e7202143be3ef8107108e21a4877521b89662ec221bc4dd086e446a20fc41f0ac9444e2de9112a43305ac292447988f2170a90bc40b01de12da90ac4dd1761484e1598d5ea42300ac3178212a41f3b248ffd1ff07a148361798360a4170af46bc520985b628721d0c71b0741481e44383d2a40b19142025049a092208a901c18903e501162c28044a403088410e836482a305440aa80e309aa12d28ffc81d18ba21c28fec6d91e8d47ee0838eba9b4f1dec6d351f988ca3aa28fbc71b0776410c1b28c7907553e5e0c48f968c7718f431d8f14900f0624403885287430eec28783070742410a8fac63d0d5147ce2e6869d23b63e1c3a74eaf89e23aba8f8c6d90a5d183e30786a8a3df18643544eb58b8a3ad250cc5bf143147b60298022a3d70f4c7a2cf4503c947a60158212a3cf0b1c3b7430d83b20c328f2c2e113e9478e1618386a3c302240d951df89fa20c28eec6051129476e2e580cb03c947660e691608f7f05643df4ecb85c204921fec3fd0a61055e0ab81591d95475e41283d2926725744b0893322f5475634e8b0a8f7f1efc3fc51d38186079207fc05901fd43660778a88808b0fec45390d921ca01128e8c2df14c91f863f081eea05b135c8164ecb9d963aea8e7c2e1136d47362aa85b6a397171477a51c98e5645b43a651c79dc246fa499c7591265471617089d2a38713bc2fe51c189fe20c221bc43710d946fe2df85f0a0a3414440d51bd897e15928ddc47b0e9d4156073845f20aa07928dcce990ac946de0e08f18a36b0b041c34fbb89b23eea8d9c9d3011a2b5a8d1c45f234510760c8841ca363229c0dc51af8e360eec82151ad832646ae0498e74a353172485a46958b923bd2238c69508e1399626d8e64a347136c25a448ba346122a3d1c5431e5115f62be841909e6114a24fc49f0f45469e40f83d4a34b1a6c42d51a387ce1b6489a51a189ee20c275ac16f1d69467e36c8340a33b117c2e1519b85b62c9a8ccc2df15dd1e4e39585c90f25465e3e784b8a32b13d4730453b88be1f3c40c853b1e51464e0aa84c302a1413e8278ef4a263186c30b83e522614646054918f80a603fa8c6cedb0edd3f0602190148713085c10c83889f5702a407f4247848e092402e80a48d1715d43458fc10705107620e81bc888b11147d544bd897a16da2a8c5510aa60d7a8c5c0e70969461e02980949b27461c6c951898c861d6a8c3cd0d034631ca8c2c4771031065e1ad8363032e0c728bac28d22ea0a4a8c1c72b0e4e2e8a48ac5e31229444e22f84d90d76444c3b750ed89b243b2814c0f32051460626a90daa2ff190c11b50e78bce10640de43dd87ba439a826cc931de91e4e82682970f25413639590b48f2741341c3417982f21e4a8bec4d9176145ee4ae8961004545e613e917780aa0262738c4e307d239c42f75121899e134c20c85089003448440086a6a2eb01541275173852e0e1a8b8c59703e145be0e68f18a2db3e4c1e950578afa13cc75f50399fe612d27d4cfa91b4140c62c59038a03f1c7420f8e829f5317ec71a48ff87c6144c2b248fd8af63ea2186c30d02c706340b148f98aa240c247bc221043a0d822e1c50b0b861eda03dc8fd11fe008a03cc8f911ee008a000c079000201ea48ac1cd20ad0cf60c9901e863f0d1419e86d1063d244e4898915004545ae494892b00453f8e27a8fe2a2d31a7454e516783fe07f42a985a30bf942c627b85fd0a9e154c26685b303f142962e190a4a0fb170483d4f4b8b963d2a832c18320f93f6e0c48fda91371b8c44d434d865a0d32590c2ab2161143e1dd9064882f1704590415d8a1e05721eec3dd082d3a1e0e08e86a28317a48a04c0984fa3022813c03b204d459605882a0a017066c80541ad877206b2800c56d2001128601984a0a2c71b4c30a86110d8e1b543bf4fcd8ad216ec7e643838aea0e0a38ac30f0e29)) (q (ReplayFast.packedGroup 6 0x29dc2e081c1110e0f4c16b8f4d0fb6041c62e886903ca49dc7dc80bb0ade13545bc8577011e2dec80c81b902a613642298191031a2dfc1fd80f322f53d3653b85c10382221c1e88b830af6067c4af895b20ba07c40bd8539030a061c8df81b910d6023462e8adb03c607941b9802f013e3d340bb4c4b811a06e208cc11907ad153672088691dda1ac443588350b7625744b08c4b091246045bf4489891240c42a65313834e149403686d90cee2de2988d2e316fd208641087b302461354987c57f0bf94c3679991a6a61739e456d5309a4720f4a983cef5115222c40838f131d764c1629c91bea607160c78651498b7a13648a445b38b66168c27d83f926052c9653b85c1164a17c2981c0d509492c960eb8b69164a29da980c58308b14bfe26186c8a5c3063c97052838c4e4a0a77ec1d70e820ef41d344b588be3bf425a4e97864a3a5a739c0931ce54bf68578b169f673ecc2f852fb9dc6286a644cc8903c9005e00b801d02054be623481028e331c6414751e98442087c1d550b3807206d2059c0b3020501ce41987a700e530a62f48c288c6718cc6994dc3856a370a307c6070c1d18ce6ac82b11949110e2218057084512f631991e883ef07dc25e4ed983821c9c764854718a137361dc8ed89b8b1604104833c8f3b19d4389879c964337148598b211bed37166e68ddd055e3712710c89f1c7d36fe68e8dbf1c4108ce1428232a5ef0d9c62b51fb8382284471f853923f61f3271fc5c71c7d40ce1018a0e9e473c8c2d58f0c8de3187c73d86f1061e40ca74bc3791d2e4b0a312c0290c4a10c428f83f125eb488433252f3831e08148a552f18e260d7a8e1c5d123854bbe30386550dfe1c8a840c16921014bb60e39172a5d71cac8b94e538e56394a8a4c6bb08be4522974c36707a1412682483d2a3bb1c9c2df85710be20d74434886b10ea1c1c3818edb1d7a20943b6874f0e9a0f44359862b06ea477437351b5820e20441a9d1b51e750c9e39581cd1d0e22642e69161248a055c19392c30d9e22a43fd925906a618ac37352e78e4e3e3a972cfdd0c3d4b8e277922ca5c308142c081b69daf1c4c76b52df8e12483a91bc05f0495413e2df857120923c127f5c72b209d3b7640d8edd110e3b6c29b8fea9f1f0dbc763484386ea15c491b83d0902f05a41ba8f8e859f117c2e581c10bc616643db87e3102e210c79d8387059e40b296eceed15fd152e2ac854b03714b6e75e9258886f15bc20584368d17173c453868aa5b31dec36452d78caa3ab296acd051b4a0cb46c552d38c6e1012968c47d085a0fba3cac51f0f2a08ba967c14701b94b361a986e6a59732643748ca6a593035c05581f8a58f004c0058098812b004c0058094a58b05640bb52c38d9e0c0a960c62904254a961a492a4a57f095410950e9a1d2448c22952bd83363fb42da820083530dbc0d44f6d8ae63db295dc4b91ede449a95cc83b224d4ade02990d4a56b063c0dd9143256704d4958c1d303f13fbe0b78fef200140463e7810703824042855c4f7215540e607781f1222a40e2823c191040603d40fc4799836e411c0d946e982b2147c36781770f321ba23dec1770f7a0fca027c04f00ed4abe2dd85bd0b822a127eac1c11faa17ca956c21b043a0a2a955c5cb0b9a2f523b3c1c10ecd4aa61038e84a54f4a2c87ed0fd0245320e6418f46a54b1fac3e5913f0c060c0a895d12b07dd4a8e7348b1c846f00ec31c8236a5430b646f246d18da20c6294fc049004e043403a513d8c46192c89e42a781620a9a885c4e11f7132ee8858cba887714e42a2843aa53b075c3a08f25108a0e9a88bc719222e0664100529b8af63c7a94cc86910220e14179835e8ed71c9c0e087e107a6151c3b552978f9e3b6c25b52958e4e1db472a8738a527171493952918b9a3af48fe8ef49baf22a48fe8f52992739046498f528f473b6c3e786bb0f4612ea6e5cc350dfd09766e58dd704ba36f2885d29122160adc6695291857a0ae46644cbb9bba32ec885505b814a416a947c70906a14a360b48890a51716f427385f2a50f177c2de90349f5b117c26d80e904523bf677e8fac9f8f08140c78fc7250d4a26339809320ad3fb638d877e896f12dc11485431fd93d063b68f41070d42ae07c90ab040e167c2d184cd0ac207e2802c1f303e215142a385950b2e401425c5287831e08140ff5285804e188c241928388620fba940c10b24622eea93fcf811ea949f60c481c10fc149ee29b8ea4a4f3015413e824aa4ef17042f852758eb212620cec19d06bd49ce0b588909297252c47bc1930e2623da90ed11d0955451e1b383cc8a833b6c0838540a1df07cc0f88539243942c63ef90ef108e14d425b4fb98b7e17ca2c4c4e11f7221a42c443fd8dee0ff2855c207216107662b490aa82c707640b1501b8e2e406a852c56b2149401e2df914689af135c8034f9183063e42451c8a31e3947d68fa84a4a09b16fc82691bea4e31bcc78e445780c619cc22b526586721b4437f482f8b7e20ba922c1cd1db6041c3988f42a43f390435d9264a31717a490f51718cb21fb27f9c18924893bfe08391711dfd162607384e124d217d42c685890a6a07c47f9918a81ff02c407f517181ca45c28ebd1d710e949be7f49260a4db09fc1774641a23a00f43208404a4d713847dc454183e207cc2cb8540a23313a488c526989c2) (ReplayFast.packedGroup 6 0x170425b8b8312661dc49458b7924e22dea499cb73059e1cb643a854d904a4c2225bca77059e275c0738b371c8205cc4358c5d08034c5c0ef42cf94ee1e145c380e7166e0b3c555904b07ef28345c142d3820e4172167cb730f0a0fdc5c341578f9a317476d886b1d99039e0ab83eb01e62e2c1698b8701ce055c27b8b7f09fe2de48948b7b041229dc2008b690e622aac1e28c21059d055e1698b8713ae12dc5c4815725c22aaa25bc2d309131e145c3415796e629dc2008b6901e62e2c39881c7033e1dac76c8e871132458417381571d2d10065b98401247229dc2448aab03820b4c5c380f3171644a45bd878517121c9c8f98b0a89571a6492c448988020b4c5c3858116e63e8491c440185a62e1c2c080e712ba2584200820909124ad4555448996e603cc5c58a770ed64a22200c0e713ae100455580e514ee070426a81f10fbe1ecc98b81228803275c18682d3170e160407384d501e62e2c0c7820525e6038c244840116fd12261698b87040a063c53b89d70b02039c4ae896109de03ec07e8b7b004603148f081b505de448c65244018d764a5c3d7904102490b4e07384d516e603cc5c58a770b8217cc43488750f9e3b6c41282d301c61504555930901c603e45bf86bb096d0b4e16989d7080212245b4440181e62e2c53b85c101ce13542f98869248a1002244c2d313ae29dc2e080e709aa17cc4348107074e2aac0e081ef02f63bc40a5878a874f063c101914a85a72dcc53b85c101ce13542f98875104a4c52075c5ed0f0d039e0798b8b14ee25744b080e7170e170407589d705a62aac10781c11f4649a48038b6916fe2e241868f9d1706390443481070a823bb40f780e30d624c740bd839709a2436c657854f21650e5e25584e916f10b4e24480eb13ae2dcc0738b872472153427484e716f22dec255903d01c62bfc35880f31716161c3f88edb05a61db43b782950e4a1cc4393870116d22e240eb83ad0dea17641d38723204a1a8c1cb454d96e603ac91c8a7701ce2e1c2e091d70be5122607589d714ee039c5c380f3171617045bf92250be621a435d80e9252d03ae075840195560fae2c38fa081d729dc5b980e7170e03cc5c585c1044a25744b081c11dba3e8c775900716d21c945c4830d1f3a0eb45c18e4110d2150477680e30d6203ac2ec83eb21b62dfc2588b0b07a63104171893301022b6a1f5c0e7170e29dc0798b8b0382401c5c48f9d17063904434810720ba05ec2a640eb96f629dc0e080e7170e03cc5c5900717123e745c18e4110d621a4083905d030e06140bd8eed0d62150407188351f462da418685c11dd61cb4397859312ba257c4b0895b0dea10048128699091203242a690db16fe136407583eb090915362c38085037112260798b8b14ee07048038b891f3a2e0c7208869020e41740bd854101c621ac41a8fa316d20c342e084890a9a138c0428e7516f11006071859f099e495a073cb7301e62e2c53b858101ce275c894820916f617f42e585d317123e84555876b23020b5c05d8155011a3d32073c0f3171629dc2008205155607049598b7b2632041c77681f10d62038c0739310a6332dcc40d9315a44e0f4a959c40114ee081455580f31716172c062918125131e145c45181838207943e681071db643a682e85471f9110065b98a77021616042fe88310b3e17445c18b7b018a10045bc918109b62dfc9448e5f08322b6c87482e705de32928c0c0c5021603746574401884a0fa42728caf080236aa7acc08903712c7e37d929a8957139c9128e6316f503ce0798b7287ef063c1018eb912ba258458f8b7907ee02347bd8e4d15b6074c0fc80f905be04cc5bf84dd1ae90fde10181b281e703cc4ae896107ee12ac4eb8203036639360c782031d724acc7bd44ab8f0229dc3c18b870b8239345b483f709aa17cc4358c5d038e07940628b7b01763af443485dd01e6063c5c4872b1ea61c3c2c3874f0db24c6434c8f1f1706142c40c845d095606e488e87229c9b042c91c80f3031e0ef445080e314ee1e0c5c385c107ee13542f988750f6a161c7b143f794ee1e0c5c385c123022da41fb80f3031e0ef445080e32066275c98a923921f90fde079903313ae063c1de88a103ae25744b084e9244a2de407d80fd07ee139c5bd43f7883216142f48465207a39343bb86c11e1a167428b8f5900460fdc0458452a1fb43f42f9531581e646045b4903326293d8e7b18124a62b4c744eb5181a62a460298eca77262f030c585531594ee071c3c18b870b821774079818f0e561c3c2c39319262a21a44358c5d1d7a42843a78f5301761a6436c8f1f1706142c40c845d08f64c5a98ad1bf1f7239042b78b8316f214447868b7f09b24c5298cca770f062e1c079818f033e168c98c89d7040607e407c8b7f263a3ee472084d9170617545bd531d90d221ac43a881118ba3af44128e53163a3d4c1e883d302b24c6e16f8e96a633042c53b81c70b8248e48f583d3018a208c5bd8f130baa39045c14ea99d521d3a82ac1c1018a136c82a40f381e61e0c5c3531789522dea98ac57716f503ce07991818f022e227a6c2df15b503ce55580f316e629dc7208869020e21d441285c1038221ac62e81e503c6059c0b885691422067c4af895b1dca0f4c82e81f1030e027c24d880d05be0de2079cb7314ee2aac0e080f31e32275a079cb830af6)))) (q (q (q (ReplayFast.packedGroup 6 0x210c5b9406781ce28d45c3857114ee2e242e6895f12b60e5c22e846516fe07b459b81690a9a21a4435886d0f9e317475e883910c2077c43881c3038a15e43a6874f0db21b8436e8f1d1e2a2de41f384dd081612cc21b84350cf2019c013864910b515360738a35143629da1cbc1ed1712039c51a8a77166e05a45c385110b9a02f41cb84d509e213ec7848c2316fe2de4434886b16d21f3c62e8861082e06fc2ca8aab096617ac2db874108031aec5c5439781ce28d453b8b3702d22e1c2b885cd237e21ac62e8ebd03be21c475441198b8e486205ec401166e04645c38a77017a173494440bd88022cdc08c8b8716e602f41cb878517121d342a688b2872f100459b8119170e1e143c18b890e4e2e2a08cc119017a29dc0738a3513ae17042b88a1b10d619a490c8b830df60e5a338c84f0b2e3f0a200c11914ee039c51a89d716e604860b483750242077c3e88c5d1e6620740d2811f07ad048608e811b07ae2c1c0d2411996e6048405e8a7701ce28d44eb87850f062e245c58b0f116222cc3ea87c9104a046459b84010bef15fc0738a3514ee05ac5c185cf20b115f67cf81de83db1bec9214121817a039c51a8a77170e17042b88f0910d619a490c8b831d7a31744eb8b7303da2cdc090857d16d2071c98b81e48afb29dc2e080bd13ae0eb45858b89018632220f6c0e7146a29dc7848875104a21b4799886b18ba04660b481df06ea04640d2412181ce084405e86fb1b4904360838ff8817b29dc0738a3513ae02f4555817f038204842fb857d170e1704784886910d6041c62e81ed021a07922bec9d701ce28d42fb806d16f2018c09080bd15561b642be8b7b0416325a2beca770382039c51a80c51e8e2e0c0b5856d10e603cc1f387cd0afa40445bf45f7824202f455586d913ae19c45c18f4713ae29dc2fb8b7b018a172c09080bd155607040738a35170e43dc78445f793ae02f455581210ce217dc5c1467194ee07040738a3502fe171c0b5856d034e1f0c3e28f33020e3174334886d20c203cc7518f651e122dfc05d8b7b07ce2e1c23285d109de1292090ca77017a2aac0e080e7146a05fc36c89d7024219c45c1816b0ada069c3e187c5020e31740f6811101e519c64eb86d9017a13540738397170e15d42e7820b0bf9048653b81c101ce28d40bf811b022a07b43ed8c5d01e62e0c1cb8f47170d03ce2e3816b03c102f636c89d701ce28d405e84d501e6018c036806b16f22b6c2c18e6e800f171c62e866903c23d940e181c50c62001a079cb73017a13540738a350ce22e0c2b68a7702d6171c36c89d701e62e240908b8709d246fc5bc8fb310d60ddc3968adb1716210638786768f631e0c5c5412181ce28d42b68a7702d61e0c5c5872d0f8a04840d3472d94ee039c51a856d02d6171c62e86691d7a077c7b29259017603141f38699094e2dea090c54711723f22079c0e7146a19c45c18a7702d6171c0798b691e1e3174435878514362e1a079c0bd14ee039c51a8671170605ac4eb8785170e0844273922516f611946079158817b275c0798671170602f45b98a7701ce28d40b580e314ee2c2c91380c3024a1ec40ef40bd93ae02f45c3867117061b640738a3500d62b6c0368b7900c615b453b816b0b8e19cc33b872d0abe0f9c9808f6509f221545bd87d7108102f60738a350ce22e0c2b68a7702d6171c07980e313ae257c4ad90731f9a21ac43a863118ba1ed450f812116e63b2c0368065017a070c0f1472d81ce1cb451a41218242219c034806d00ca070c0e28006943f29dc0738a3513ae19c45c1907310d631740b588408ce303cc07186d914ee039c51a89d723fa2e1c1cb8f0910ea2dcc3da92390bee048c0628b7a872f13a427383968bef1b6492140f38db203cc7a380f313ae2e0c33887830ba22dec2cf8a7701ce28d40b580c503be1f4442790a516f2397c5bf84db0bee3102338c0f317062dcc0738a350ada29dc0b585c70db2275c3c1878517162e243388b690dfa1f343e88c5d1db63ccc427881d1f920f443808547143d19c64eb878317161e145c4872714ee039c51a816b0b8e19c45bd80c503be1f5c45991d50e9d19c60eb87830bd619c45bf92e31d02195c2aa92488ce31e0c5c5878517121c9c2bf8c210ce215761e8855d103519c60eb85eb01ce28d44ae896106ee2b6c62084df16f219dc2ab855f0e221c34338861f24b63f72620c4af17161b2435d8cf69843039c51a856d14ee05ac26a85fb09f2452c5bc817b00da069c35d80e9252e1f0a567c5e10b8e142c0e386fd0e62421a50fc37726262b6a396c06300da01ac9858b7881e703cc5b9439796f63c745bc42cf8bae16da079cb8713ae0e5c53b80e7146a17042b8872d0bdd039e07982cf01ce1e1a25bc1c1200d039e25b82cf1712039c59b8b7301e62e2c53b8209040a275c4108aaa896f287c25b8b82943f03cc5c582cf17121c9c53b85cd01ce2cdc50f86e324f512de1678b8901e62e2c53b84b7155647f474344b794ee03cc5c58b7301ce2cdc1678b89159e2da4418858112ba258425b92b513ad2b3e6eb92911022207472983d106460c9458e89339f0e2c3a410c5cd03821dac76c8e872302043c1968acf03e112de08588310b9e03cc5c582cf17121c9c5b98a7725e6038c91c83d31036208476d80c5224e2dec2778b7e859f122453b82cf13ae) (ReplayFast.packedGroup 6 0x161c3cc444d856600ac631862f04461a64212844b089a275c6b2847d07dd025601c809b012a109422580db13ae0e9623983ee842704fc01c8213257e09441358d451ace0e9402a8c090326026422781b6872b088c1ca829e892f191c32592791a890e5634c862f05660ae46ac82bd194600ac6318395027e00e460d8aff14ee037406b8497093a02bc3aa83b6892f0acc15e8ca3057235640158c63027e037401c80d708d21a6453b84a30bb20eda1cacaab027e00e460d8aff14ee088c3ab8b0b01ba035c2398495092e006c05789d70a3e116c43d8d5b072a1b523abc13f0072306c57f8a7701ba035c24b80af0eae0eda015c2b30056287c67e402b84460a7c134869915b6275c01582b3057a328c15c8d590c5e0c8490887e7091e4b446b28b79828e0bb25b9c27f1ead2da623980dc95b71a641598b6915b62aac0d18d5c8b4b05642d24adb856633f415982bd19460ae46ac862f15b60c8450f4adb808200ac56d821296d309a46ae4adb8fce1e9456d80710216010406e9045092a337c08a8d6495b7012466f869381521a4a50fc223143d28d603b80010092042c8228cde943f0a7c0d1832900c606cc51649d795b634ea14fcd3505663572050cea70c8642b48348251004a010c01d8a1f12b628d4119827716d235a46868daf13ae36d46c98d55042e02841ed864b009a01dc3d087eb093644fc0ac8347053e36225b4c2b519fa358c6b38d5d1a8a10c494281a3009a2cde41987a700ed287e1288c99115a32cc6568c4f046609dc3168cb1194232a4218864b009a068c50f4b258f4e217c33147638ec632aa585cd6b056636e257fcc190566309256dcdaf0566358a555d0f319f92a166b382b31b6929de9098da0894333f46ad8d5d0a3e21ec2504a3598e60ad463149e7807642a208dc47f0236279a50fc665218601da4ebcdb5086236ba3b1cda1056a357a39bc0dd0a4e1cdc3b147658eca328c1558c9e8ecb0adc1568d308ec732ac1568d5e8e6f257c37fc75f0d55149e06e895f1ab235c429387650d551ab691086668a4f32941588d330c7e35c437f87630a4e185435646ff8c7e33fc37f90a7066a35b46b78737190a3e9c75047379afa33fc6b9853113ad1bfe6be8737008635cc28f89f10186031c54245278676257437f8dcb0a4e43924ebc51f0c6221ec4f880c708b5257e4ad80dd11591b5636a831c92bb0cec856495b92b60aec15a8d5892b735a41568d78915b329465982af1945219e0468e5887ab0b9c1ea485186ea4272350c1c10b82481a066c6a10199212e74a852e9087081c76948299f0e2c723e4c5c1038e030c87b85f28a7f14fc29e8e568f6322e43ed87311f151df60e392988a9b15348524737808614c2396d00b0b6a3fea35cc211041e063c45045fd86de396a2fbc5c724e513ee7e585648917491457f4489839a1f82229c6bb0e621db221bd1c707a510060e087e107a6151c40d881d1db631744388f8887ef173485a40e782d63d92003c00700ce29dc0738a3502d60fda003c067000e12220bec3751e21001e033800707ed02fe83f8f0e800f039c51a8a77115a039c51a8a77000e21b450d400781ce28d42b88a770b8202f44278f6507ce001c5bf80bf034e018c0be8b79083213d40ecc58308a505f653b85c101ce28d42b88f6507ce019c05e895d12c242942168b7b1e121764278846510d603dc2528c5d0176035406981e1226e008c0e38aab0a2e45645b440bf8bce29dc2e080e7146a15c47b283e700ce02f44ae896102fe2aac07c80bf16f242945bd85d909e2119426784cd01ee129425186570aaa035406986a50e6e3d3c2db40bf817a039c51a817f155603e42a3817b0ae229dc27a8e61164a1ac410080bf17161df42c18f22817f2e9c50d400796e610dc5bc8a770b82039c51a8571109e3d941f381d90db2001c7b581a706ee018c985400781ce28d453b8a1b10d631742e08571109e3d94003803303bd001e0738a35030205f4435884f03b229dc2e085711eca18c44af895b0802001c1f78829093602fc585440190d21f3c2a28401201d10de53b85c101ce28d426e8f0910d6317464680e7146a29dc26e8f0910d21f3c259840180ce1e042004067817a039c51a8a7712be256c5c485cd00ce2e0c0b5856d086e2e1c24586df0db646fc434886b10da1f3c62e86691d7a3ccc43881e303be3d943a785950386071405d803307ce1a642418b7b094e13c427d8b7f16f212cc89286790bee1ae442d45f7809206040d3448b80ce2e0c53b80e7146a05ac2b684371f9e2e1a21bcb8900ce2e0c24585d116f61e0c5c5872701ce28d453b816b0b9a02f44488aab21562dfc89388b918ba3af421b454d90961f3c816448b971202f45b9848b040e1532245ca77171202f40738a3500ce2e0c2bf816b0b9a3a142fe8f3f16f2135427b8b7b16fe117c8ea885080cf019c5c480bd0916081c5b9854d95561ec453b85cd01ce28d476c889106ea17dc59b448b80ce15d45c480bd10621e0c8e08f3f09aa13dc5c58b7916f62dfc393840b0d76449c7b78f2889031f4c3eb883d11661d3c3a585930915019e5c48b8700ce039c51a8571237e21ac75e8c5d14ee17545bd843796160e5e8ed85972351019e5c38b8900ce15e482c80e7146a29dc2b891bf10d63af462e8b7b0b9a2cdc0b481df10e21d3c24080e7146a)) (q (ReplayFast.packedGroup 6 0x31946ba8d6d028221ec4af847307e500961118005056a0abc0158025009e34cc652803f1d6625741908d7d045e33fa027c02505d5012e09f80551812093404c81931ef1009600282b50056012c012802d009e0a6404a8c9f18be04fc82282cb19b502560278299056a0abc14182cb06a9013e15a82af1a66319413c82130596351a025c223000a0ad4157802b0096180c32580951a6632946a3803f04f225746b7804f18c90256025864b0c06088c00282b500560a6406d82771a96328401f895d1aae02541968cfa81b700ac00282af056a088c02580db0c960a6402482510c5a327c14f812307de4b4423992cf1a79048e41987a700ee068c67c40db8c92192c128862d01b60a640918c9f19b634bc6a1812d00b243542618d3d0d5a4b42091c64b04ee328417e8cdc81b7180c6998ca5042600fc1aa895d1ade013e6be8095065a33fa025c2510446001415a82af005609040258d33194a084c01f835512ba35f43128cfe809709040ae82510c5a001415a804b04ee328466e8665007e02a4096888101b620ac1d2404b805609040ae829904a218b400282b50cfa0abc10b8c9f19b634bc0968059053e435491184af19b6304460a862d07b611f469e866319f2130c43f8881110a068c6a1885d0c0a20ac3d28001009e1af41f8807702461c0c28d804b10ae1eba120c2510c5a001415a802b05960904440888510561e941f78473072a0a64024807502160f7413b80dd193d0f7606e8ca0872b094400282af005634cc6a3852704f2042c8a78c648483094412042998532318413b8c5e853309f41418d2e842734cc6528ce10076084a0aec2510c5a001415a867d055e085c015829905960b340ae83550cc6220441583ef08e611f41ca8527194a05046ba43958506327c66d8039027e400a1aacc5f18ca313c62a82fd807e1a4a0aec62d07b60134120887f110222143f58605093620ac3d2913f0a1a4b4494183f100ee01d40c182fd0e0a11dc2b6816502461ebc3d987cf02ba08a42c783dd0a9109063168664844718b400282af00561a6469b87631ae200fc111825105060a1413b8c6b1b3e353401684310c960b2c67180a9025a036c23992f52505088e34c802b1a6e1d8c01f8005055e35c41188a672312367c6828da50642088c117c0370c5a08bc3ca848f0c06221432f4223884a10c401a8c6a812b18b401682750d5a0fbc34e86e5091a199a002cd5d000a358c3168095084a00ac698869904820d546b58d5f044608c4758803b0c7233f463190171ace0cb413a81a314090d560508643044608d401f87628483357c12880051ac618b404a8425005634c434c822304820284119902704ee35ac6b38c631a8a192c3128cfc848300ac69880051ac618b404a84250446094434c895b115a00fc4ae8d6b20d218e46b38667110220ac67e822f806e08ba111c223006e33f2002c095084a00ac698864500863a5411c8251064235741208c63067e09e46b38d450c46192c3318d5f10fe257419a87eb0f9635ac6ad86cf000909066ae802b1a62010c74a8251012a109434c82411a8a09dc13d895b1ace22b4333888519fa1e9401481a3146909060158d310086191411c83211d2a094404a8425009a33f401481a300ee1e840558d5b066a357a055c159254902560158d31012a318c055824104a209dc6a28d5d06aa358c021864504720e5420292431d410e5619080430c8a101428c833919fa356c01481a302b24b1495287b886ab02ac0158d3104820a146b380950c461a646af8c63086200b411180a106a9088e19d8cfd1ad6088c1174241815600ac69886991d2a358c31682411ace08cc533876319460cec2418cfd1ad6088c22d4241812a318c0158d311d2a358c218802d0c5a1a6467e82410ec6328c94282231d4e0d566b58cfd18c635740d981a3065a289a111c33b1ad6147c11142419d2a358c316803f231208c46b5851f045e357c111c3351ab621ec6ae40ab812a318c0158d310d32256c6ac88ad0156299c74a8d671ac610c41398cfd1aba06cc0d18a06815700ac698869912b622b401f8d5f12ba35ac315809518c633f401480ab1ac63a84902849d0a32497419083351ab635740ac86cf034605dc96687c0815700a4128802b1a621a644ad88ad007e357c4ae8d6b0c56147c05588330f4e35740d1887b146a356c21883351ace18e483440ab805200ac698869912b622b401f8d5f12ba35ac315822f08b610c434e8d670c7208e46ae8321066a068c3748d5a812b00ac698869900760cfc6b38623012a256c6ac88ad1abe02ac13c8d45058a337c109c129208902ae01d895d1ad6256c456833f1ace3a541188d6306420cd46ad8cfd1aba1b3c01b851f10f61e5422d842b08e635940a0895e812b00ac698833f1ace188c01d8699204e279c14186430c8a35ac6b180350ec6328c19a84a0806b04fc226402b856600ac01a8cfc80a30d2474b402b872a0c84111829f056600ac63182bd19460ae46ac862f0d3229dc10987e50fd21fac42f8095150a09ac0288425092e198a028c13f0072113c02880970026035a028c27d1a8a04fc01c80d7015602a466f805104820d1c1a48d5b1ac20e2c1aa81f90781113e09f8039089b4b1c06b40958c5e0acc15c8d59057a328c0158c6304460a7c1ca832104261f9c247813f00721a641448095089a) (ReplayFast.packedGroup 6 0x12be0c79140893b1bec24e44a18bd6075c83c449d8af614ba24bc5e50afe23fa11bc287046d1256389848f8bd6066c47f448d943605a481d445b8c864992227c1f5231d11368df85371f9110be0b48d02884f0a2c8458292884b176424c43f3831e219a1f8c8bd108e40b212ac2551c190f7608c80e70c6249521edc73105050a6676f81d7235e1d0414c43a583060bd4777421384264a2a1cac0c5251639a40ef437f8e12444a1bdc0e51fad0d561e9854106070b2477642ff8be214e475d42fd8312202494742e98ba247e214fc6fb1e8d0a667478845191e0eaa14bc7090edd0a0e7c0876c84cf20ec7cd424d8e12135a120c37502de273211cc5731ccd08ce2e38f94845f2bf482d422386de3a2210bc1c1082e227c0f742158a2e42fa109ce691e9506860e08e490fb631747a541779ca20eaa0bac28122a5057619d8ea6828f3c2c0d3413f83062192093cf751c89048e37e80db9e163daa016c02d2505035e9868f6c815f37bc1338de48143379c67582cb1bed026e2e6928c812b007c01081dd20f101de82883cc80e7172c82a4071818a43e47b6404b98ba1bf201bc03709ba22d201bcb1b09b22c62015cf350351009617086bb1f5900161c78391073100060158005056a000464f80251a760abc699804f1a7a00dc085813f025a317c0258cda80a318dc804404b80920144165804b1a5d01460148cf88097012c028807100ea34fc3d3885f0ccd01c613f82ea80a310942198d3f0c6e2dca025c25105d500fe3d08070806f00ac00282b50002327c0128d3b008234dc60b8c1301ba035c24e80af006e1d541d94037872234e2000c025000a0ad41578095000235cc6568d8d007e25746d880371b56051c683804b066a360c0ac805105e209441418e97034631b2028c3491a9e09dc174404b9b1a00fc4ae8db11a0e0cb48138c6d0366068c5164037855e35cc15a8cad187236b401f895d1b6236343158d07065a00dc7598235066a181c6c186cf02b20144636804b1a9e192c130809a80a309d402840379b1a0ad4656803f12ba36c4683832d09aa0abc6b98c391b5a0944141827718da06cc22a8d4f0866068c513833500e5000604a8005056a0abc015864500863a5411c895d04a20c8419a8037194a35bc6be8cff1ada18ac3678159000235d40508d77050e09ec6328d47034600a4055804d0f421ee403b8177084a146490240a182b21b3c315825100a2319413c8d470c96026e1a4866106061fd444040518d9e10cc333887f11021f2c41f85a50dca0df4023c74907650006021864504720c8474a8251092a3a8480a912d0a4e109428c8c6502161b9c0d180010f4a227201bc0430c8a08e419a8e9504a2257415a89e704ee00dc023804f189e32a465a8c99194e014465040479b1e36146d980471a1201446a840379d2a09dc142864513ce010c11c833504a2257401b8d0b1b6e361c6388d911aa601460d1815900a100de74a82770c8a279c0218239066a0c84128895d056a0abc01b829919f6355c6a48d4b0866199c0d1802902b221fc44088830f961eec40785a502ee05d41bd837f0a3a47aa01bc62304a2192c0398c6918b2319c01b8e9e80e7192c219804d227a21fc44287eb0f961e9410a829700e60d2468185a51b2d01ce6bf80731a0102560128005055e1a643b18d9b1ae2362c3228e9513ce0944142827718d6367c6a6804d009e3674219913d110a1e946828073834600a403b404f828e125406e4025809e009400282b5055e00ac04a8d33193e0a7c69f8cf90346026c697827f0d5e336c0398d3d028e0bc2039c049005a18b421692d1022a01ca04dccf903460ad464f82af1a6600b4316804d04be2de469e842d166e4b4204ac04f004a088c00282b5012a32c401f895d1b6e3644016806307ce342c0d981a3065a147c04d8d87066a28a441685308137147c316809a812b013c01682230c5a001415a82af0d3202844568ca9193208cc0d1832106760cd465a8ca70a3e4b2c0ac8094814318e4016862d007e299c834895d050a0c8419a8d6f19fe35f46b681a30a3e026e0ac86e9012b1a743de404f804a088c00282b5055e013c04a8c65189e30e46384095867e00ec6bb8cb11b222574813813f1b6e0cd468580db1b0d013e0158c5f0056009469f8005055e34cc15a8c9f051200d609f82f0804b00942188425000a0ad4157802b006a33e462c8c9919fe0a0c01d813f024500de3e5829906920a5c17f40358056001401a8025085610c415a8c9f055e34cc04a82ec806b0094213842f085610c431683e7000a0ad41578699006a028401b851f009e32946328d751d660504128827912be351c239864b08b6123c4428660809f00dc8138c4f036631a45fd8bf91d660254834832d009e06840ae89f10136049c88487af0e02215a0aec5310baa037204dc57916ad013e74e8a28806f35f48138c74806b009421884250446001415a82af067600dc6be8c75006a32d201bc0250862109400282b5055e00dc6348d6f195200d6141803b006900de28f8223066a0c8401b8025085610c4212862d000a0ad4027815d189e32bc6538283029a21ec04d83f3033e1a74965415d807e025406d8c670506048e04c809b03223bc206dc51f006e18b443d8b6907e5025609f814718dd013e28f8037004a10ac218862d000a0ad41578699194a))) (q (q (ReplayFast.packedGroup 6 0x15c427085ed03ba17bc434810702fe41840e0890887b30f642c7c07b12dd0f661ec858f1862166c0c9858707c20f9477491030371163e4c486bd0d5e24243338869020e163c35d8eec8b1f199447943d992121abc35e870107b207044b290cd0b1d0f6600381c120fa16a4866856f11de44cc1ec47018d5e1af44c49251135d1abe35789268d7b1abc35e89268dd30f8436ac5d518691af62f681dd1312438c8d780ef0d7a242426e8af712fe44cc47746bd8022008400f80190ece17cc03c8869020e480a357c6170c2619f438786c71e491ab61b7908e8d2705ac0d4467d8bda0f9428991590f0d199e50d88ee8ccb05fc0e090768cc70dbc97d46618d7633d232fc1031dbd192e2e08f948c8f3a6c3a7464589c22362316c8291ea518964128f068c4741fc37e46038e561df22d2c20723bd15261df92bc8a8315a4738453f8df63c72293c86921d9122681b8e8a88a7024c339909283bb077448085cd0b8e11821ecc3e112fa447c4c041dd8b7e149a03dc07b12f502561038f3e80f7025403d80bf8f0a269a04ac0bf11de01ec2448927131202542f28c3106fa0044010801f0032077403c85cd0f061cac3a485e5039a0df42ef8513226225942e8845308be254204ac07b0912249c4c4809506fa008400f81dd0e9217941be8513130e17441ec40958e5607342ef845f012a170c3ed8852891f1e0c4d740958e9217941be86170c361e0c3a389910b9e025203dc07b1339122603d80bf11de4b844ce4407831e3bc21ecc783226106de10183f280f706dc4938989036e14fc20383e109120f648a0817b1d76041c4348e4100f6123c88f899080f7170403d4489931206dc29f84070a4e41aa1ecc1cd0bda0df41f0861b004226c488f83d918621c4c112831d2289101e39585bf0a8212240e68eeb110e101c1e88539031246fc4b2886910d630c44088ebd044a0e1477a8325129112262a0872b0b0e0f840088021003e0064244892d10d23b1476d86d91d16244c618859b044a3c54488889b123915068a0817b080e249a244c5bf223617cc885891909aa312446544078b7e1cac0e68c511d7612243ed81071eee3af44348385070e1d3c77a8e410be61b3c192867d055e18ac26c86e7080e1a7a29fc0bf11dd06de05f81b7095e23ba298c4d9250e0c9e4348fb8836f02fc4c483e1064e06dc47988df038e3b1436c853111c641bc2b385690a5e2392298c4950ace3d248df41b78b7e1cac2f58587031e23fc0db886910d621d476d8c5d1d7a20942d2874f1d16243485083d3057624da0dbce410bd630c42c385bf223617ac0c788ff0e020f842f9910b09aa14c475281b70db214bc4ab453191ba31244c141b7831e3b0436c852f036e080c4f843278bd602fc19389b111e230c44b18e8b117e3c4c24785278b8216ec03d448f9312446c4c085f309aa138462489f4864f02fc47785870bd6063c47f870118620f8488f832712ca255c39890971c810c9e1f0911f132239044348edb1d1626ba05fc0bf064e2622229c7b10a7e1eda1ecc9a1132a43344b2432787b224242fb8af7064e118428e8990864f2ffc1b785f70a4e0c9c28e899487b3123c1ec890b00f6243422988bf0f0a15221ecc541091e0f642c787310a623e94230458f87c2265488f89b088c30f842c743d987b215b437e816b0fa23174799886b0352286c301873108c1180e4d089650336125a230c5df0dfa1f342e3850b038e20642308c5d103a1f444278edb102215b43b683891f120f4435a87030a3d150624783e107b20044010801f0032230c47a892d22d6071c398911f123a15b42e387530dfa2b3c3e687d118ba11844088edb109e20741c2876d07a21b3c35a851f86ea0f72247c48f0a3e23d42a0891d10d6147450d891e8a3f1cac1ec85eb0a62147c0cd850d131623148ee89948a3f0f84301895712b2259428f8ec48c074b9c82789a08a6315fc28e8495132a3e3c4ab448f8e560044010801f0032123c47a890d0a6215fc24a8f8f00f114c63958549117e449a247c72b0a3617142b6850b0c360df430b87490e8e177c0e386fd02d61f343e88c5d1db62064799886b08be06a450d8531091e449c4d0448f8e56123c2d2c7010e263e244b2448f8afe123c00345319222246c48f82250ba2025205fc0bf0a6223d43c0892b0a8221ac50d8783123d15061f08c5d1d7a1bf47a9851f123914c61f085310f06150403d8af70b1f267c88f898a80f70f840088021003e006403d911f1215150604e810710d217dc2a045318f06149e0e68a19013a1f6c75e8c5d07c2240437e8f531316147e36c8e9c817f147c3c180bf0a4e1bf462e886b1c821e044cf40bf8a621e0c28f8549102a1714387890902d602fc0cd83bf06be0bcc72945499e261f5437e85419c822402298c51f03060dbc09187830a62147c0c1836f0246149e3c0890a8a3f264438785e907c2447c2bc88ff091e05ec3c1852b0a5e147c2dc86d90df615043958ef50a4e22c40b48f131436250a2a0c94524ce42744cf40bf8022008400f801912b202fc03c4531a09e2402293c52712b224e42b883751e6e46fa293d04f06de250c72182f50ffa1ffc40888af1d9e0e1228fc3e10022008400f80190706242c480904f00f114761f08382892f1c4c24b44a18e76128228dc56d1d6914362bc871311fd130e38790e31e49) (ReplayFast.packedGroup 6 0x28a20acc74100421e0c0ac87a1209e0dbc0c18a7102462d541e885790f6505663a08021092e1e0c39a83b1166a29ac510815914351ece3d5881c8f4329b45118663167d05667708798805f056401787bf25851e663d083d28c870b7c56b44978e6a1d041d887751b321e0c3ba87730e361cf43a084970b0e1ecc0c98203032e06e4321872184fa0bba321c0210e6a1d041d891c51c1d125e39a874107621cfc10682110a9204dc3aa8e0e82bf029424b40218e6a1d041d8873d0fca088418c86cb0042057c387873d0e7e1d042d685e90eea1e640cb8d23065a0ca47178dd90e42190c3ee47e58e6a1d041d887750f32385c1918d228fbb029430f47c186ce001a3decb1d212a394a3ddc38705860f3211bc2370e451ee639181b9046f08dc19547b38e821cf438d81930b5a17a42c38783032e06e410780a5011a455a3d5c5cd0e4a168475e8fe50e991e8639f87410ee61dd43aace2d05860b243aa47998eea386a3cac58701491d9e8fa86aa8ecb066c57c43a5a0ca14dc1d247639022206a3abc2d1059a1d5667782a71bfd1d1e1b98e088e0313bc2328ff11ebd1b5611783628d9b08248104635867e1c8a28ac6430e45144e32785150a2618d483346c58d0a1b1a275c27d22a50fbe01c85130a2e02a48f643a387de0e8c27546c39c22332415a8df68d7b1af415b82bb055a372235ec6bd197e0aac66346bd855e0ae465b46af8c0e182436244c58b0a024c75f411b885a046a1a6c5e70aaa13142db432b9b7e0d34688832b1a511a2e5d584e513c119f609b82ec873b0e7c1ce466785c227ca332c82f0be918ce3b286328cc3075c831465f877a4a72322c5c11fa918be013914c804b15a401246178b9a4962227c0b1089d02fe2b980be81cf15b407346138aea1a2a2a0c5bd0a8117be3428f168ba704a48c841198ada04622cdc5c1255511c68678010816f02dc23843fd8baa0ff22c7c2e105ba2c5a2afc6bf231514ee3a091f689bf177c29d44c38bce473224bc3cb049e017457e449589ce4a9a247c5c918ba3af47a58597190511860e091d287ff07342df920684e300e482242658e86406a0aec15d1095089e317822684c31dec97f425d85720aec64f425587f60fe42ed42538baa0ffa057c0af04a6097412c82611ba102be12a80af04ca09ac6f542559b7a36ec1388dc084a7094c12b825483f717ac2db855903f50fce115834287b302343c540ed840e13f48b3409f813e03b43d541e18abe4c02084c5c7018205c40f040bf89be1f7205ec45f09b240e203cc5c101de1d9a033ccbb15a500960b58fce80331ae48684011804a249c03c8645017e191400889890e4e125c0bd8fd880230044010801f0032019c8bd407b838207c2033c98901de191403387830032184c00f80250212262430b86cd079219844864067931203bc72487e31182019c7aa8079935e1e0c32240678c8a00940338783003e006408489890c2e184c36683c90cc226c2033c7850c89009603c807b13120f9428985eb07e625ec033896911a602f447384af186226844ac89010202267c8ac8025130904067aa8625118102f603c83f300ce01ec4b4897b033e04041088959017a4b9c26189a081b300046bc40bd9202234c00883e50a26007c230899f02d645644c280d9216d019e4bd83f300f6019c247820511de24242bf8495017a14741b7818312de26447b587c31db63d544d385d30941019e4bd83f3091e01ec4b7857f092a0f643c289a70f0a019c97388ee87e725ec4c486170c26163c3b485ef0c8a1b0c2bf84950d7625841f9851d11de24243c28d0f02d64b9c4c943f387e6166c1b689308b370064309857f092a093c1f9859b1261191603c899c8bdf01e4103899c812b15fc04a435da132207a03cc35d00f2163a2cdc23b1be1163e2c784c3135d01e603c89871312149e35d85272225162694b92608a4f13642de85370a8617bc4378f2886bb01e44c3835d131213642de892700f625bc2f98869020e438c8d780ef2406001a1aec98909b2249c1ae89ae88af023c73a44538ade40b43e7852687b3063c00f80190b350d7607786bb21624012080c5eb1da630c4108407980f20f6408088cb13120f841ae88db223e27c4229921f11b9114e1ec835d0f02236a1aec3d90202232c4c485bf01de232432287668203163c1ec88d107ca144c8ac8101118e15c446d83e1237e21ac43686691e660d74467818306de1b544f88f6b11910d762f5819b0a1a27c46e690011199040646d85eb07c212bc61888dd11a2233c384926306ba23342b4849d13e101e61ec85ed00f2115c107801907b2007c22b8101131213842f680110042184c0748c0719ca30c41278cdd0b12244c11d890f08a6141a2c4c5891311115e22b858e8b37040c8a54457895e19f20eed15901d501e61ec85ed00f21ba447281dd04220f94289858f22b223c42b48ed311c6130c83788f283bb262427086e911ca41cc434926b11c101e622b83d90032163c2cd801f0cbe262437483d90022008400c80970bda007c0ee894f00f2255c036816b042231620eec57109c217b40ee85ef10da3ccc48481830ae219940b5897d1eda0dbc4b94665830608e40d4897088af166c2b8898909c217b41f083e30b0612540ee86e90bde21b47998909000e19940c19241034e115c498466582d626422cdc989124e)) (q (ReplayFast.packedGroup 6 0x231445a8b570e1e161c00389f10bd217b41b38f07158e2fb4411818f141e0ef47928f130d7230ec885856509922f72462cb57000e2fb49318bee917b03ac3a088bd03ae40cc1de911713e20bbc0038aed05c237a245ec5c115522a8c54a836725d208ec3e0c81b10463dd47898faf0be10f263c083c9176a0bb44f8873b0bb22d5c5f785c116462b1c17281d70f8230b445e849911871aec5ee43c9976a1e0445a82eb00de0b6c06c8aa915460f241b38e0a81b3063c1018e471ae20e343af80d8917b0f5c40d88231db63c4c2f885370edd22d60db8ac68a2b18e428a47b98b0e3af43dc48ad913a083a44fc897113b02345814897a2ae06e2445cbb5111307042e08807910e0f4c16d8b2286d30da4403488596ae4bdc003483b818643f23dccad10db21ee2169ca8b05a62e6225cca1b10d6317443487cf0b8205a41ba909d0972078a169ca53107617b416988851da63b7c10880f9176a3b7c0718dcd077222245f791af0d622fb45ab8a1b10d6317443487cf02d20dd44308897097316542a284b917b92226441894116b224fc8ee488594a6286c43481071cd62b1a169c2d3035a0ee45da8b57110705a41ba8d1e85a73bcc2f6820d0f02220c5dc82d316b5220e2e0888511060dd457b8aa2910b17047888883968e4a3455a488190d649da43dc7270d760a0c3b68ec505be22fc36c8a091e261a0488d8a46907720ec43d8a5290ff1c3c3bf487b800e2194546904f14f9219e0698f6690cb198c5da485d8ac2228241dca8b14a6001c41d883f8f022fba41dc0df176920ce1b3910f07a214e429b812710351b2e08e83d28a53395429e402f838e394c2e68f53163a4284586802e879f05fc3938ed10dba1b841ba881b103a207c7648c51020e3bb475e8f330a6e1c1c0e481cb247a49647ad89cd0cf20124014885a873b3b541b783ce86b30b9c1bb806b07a63b2440f85470a6e14a2033c6ab00cd02de05b839c815b02b465d435786ae0d6411746479d4214aa1a6c7270c8e3b52059c05b0aaa16dc1a680b284c7098c63b416f8d9605bc4fe482fa55e17c206fc36f1e210026004801301bd20ae70182c919d102e62cf85a30171202e1f183e50996004206dc80b046900760e0817f01b603ca007c01d001d1b5e2ef919c8d871b0c36b882b055a334a415ce010daf0aec1578cc28037006c00680de8c3b0b146f142cf8a220b3a18ac61d0e2e008c18a86d6905320a441546bd800220bc35e8d78905f00046b446bd8556350212ec6bd04ba350415b8cb28d7b34cc9058ca4807300e413892c885631af415842a18542459405ac0b503f10ac6158882f057a370a417ccb905663302415c82b1b9d20b60528651015d20ae70a82b31bf120a64148de105563812414c2af21951e9632a91571f1918be3d2862e901320241ad480f9dee46bc18388098cb206723ffc0a522ad1d563ff87551b1636041918d048fff362c69b83291a09092645887d503bd0676124824b0e3606723aad2d5076a00343aa47f59c3637641948d228fd7071c7f540838322020a3f4c30f0dad1f9631588888a7b3f2438187070a7a1c9c2f085cd03823a1c3b590e923021f6c75e87b70c2e19ec31582bb08f6222234fc88b0d3d1efe54b87490f7d0d4e1a983fe8f7f001c1d987bf14ca2b7c3eec1c10b9a1cac78d87db1eee3af41c282f3233e3bd23dfcad7000e3b0c56f47a18eb21e82394c72920461d3a3d9c579116d1eae3c581b3031e083a3d0c74107550ac635e8dd31bf60ac466642a39e8a0f320edc2a51ee20a8c0ed85b68f331e643d08dc7056a32f23d0c2bd056633123ccccd71bc20ac47024775839a221c1e847718b9a3f12330c3bd0cc11d5619c917e816302c4081473d978e0fa45f346ed8dda1b5a2dac5d5093116c62bc8564885f17547af42d386ea10ba153d30503dd08c6822800921a9065e3e6853905a500862da873d0e6a1d041d887550eea00841a382f50632385a010c7750eaa08c42c3870f0e6a1d041d882a70b6216d40e385cd00421cf42d685e91296001c0c98c311852065c0dc865b046e3c9c36c86f71dea22c43ea8e3f17691d5e2b7904c8eab00845a542318f0600843ab8771165e24ec49e8a250e6a1d041d882a70b6216d40e385cd0e7a1cfc5a485710eaa2d1c0b587530c96341436c87d118ba08c4340884f10d6223c5a18f6520e610ac69247558ee200845a48a25054e1d542d8477180421dc452047958ad228423b8c783054e16c42da802121022eea3b2c24506c51d5e2da875705ea1d0439e834706321cd41d887751c2d1d5e15385b10b6a071c0108a250f062d243928b470eab15e43d590c08e4b3adc32546cb82e605a451f457d80da15f22dac0210e822e3a153c02114fd08c639a87410762008439f85b5041a08441df819b0eca0804365812b054e04dc006823125f905be0b78a7c8b63008439a8bbc892f170487843c1801a02620acc5c10ee10086010873516c2056424b87410e6a0ec439283c11b321d0401087350762125c0ac87830e4a0f0439f87730eaa383c71685b1041e1e640a78137103638a42678cef020e12c459e8b331e362a82392c7410ee61cfc2da85ad0bd2063c3ba8e2d04021d5c6f980590f2a093a0acc74100421e0c39a83b10e4a16840ac89f9145617343cc881d10463af4789874d237e390436c85671e3e) (ReplayFast.packedGroup 6 0x472c0e3910f07a60e140b3931a8fbb40cc5808185800e15a42e385f110d221d408388251c920f4c093c2db15390216025818516ba1e040b987fd173a26644ce85c717e247ec3718ac9036e0214577800706e6049a0c2c04b0ffa161c3c08fa115922e745f8872b0642071c2e387dd000e064c413881b103a041c408915f18ba3af482e81e523961d3c0c2847b1119209e1e98c4b23311ff68198ac903821ff45ae8e3f0f9a041c3c0905d17e214e48ae47fda0662b2458080071c92041c40d919b07a51f765f88b9d06630ecc3ee412785ea209c19887fd0a7214dc09347bf8f4a0d8223ec7bf1531048e0b990c680971e0c091804b14ae15a42e385f110ea20948e783d28247012c091878108fa286c63e88750c4a271a23ec47d1591048e0b582110b8e237c091900b037e078c62e881d10d6286c33383d28207040c02c83628247001c0c1836f0246423c5ce48df84220ef47698e4702f605ac2b6800706de06a48478f330cce469a025c7830095114630a86c6809711442e3804b11be15a4472c5f110ea238e412920907a52386395838691bf11440258a5691b303e491741fd83ae391c0fe8559098d012e0b5856d00961994003448381f23aba025c70f0b8e066c1df87810096236424185690be2296c3018a3a8e7b1d8c729448394ae012e1df87810e1e120c46c873d11c2286c46f886b00962e82470c16b03362fc45ce835f05e61ef246fc5c7143621ac33480e707ce3af462e816b077e066c438864b03be1d3c0df80bb0d32402c10088dd8272129a39ecbd30c462e522edc65906c5131e2ed84c6890705ac2b687810b8e236439e8a1b10d6317433486fd01ce2e84241847f03bd1cf60b5856d0f02171c28c8bf1173a18b437e85230db2317439e881d0d022bbc46dc37707a123661df87810e1e066c900829888a31e04228466da0ca2c1c97444518f0619b42288a030382295c468d0cd000d1146228866d14060d1c2e381c114b6295c3ca856924ee21a4435881118ba3af420b816711a228ec3958c93111a1d3a468c56924ee21a408388d88cdb1e0c2fb866d1592001c356c1830d5919b62fb856d0cda1f1e565915d154919b62fb8ac91436009443586d918ba1bf4558870f07763b5c1838ef7101e154c39184f584f60d0a23ed29317e111463c0845108fa13d2332c36f0f8e06a223ec4510bee11f22c1ce49000d13d63c18ac888fb1e0c52b445188e6171c28c8569105e21a4435810718ba19a446888d91406039c0b5845109b2120c56544518a3211cc2b4882f10da3ccc4358ebd0cd231742e3811901ce05ac36c83e707d206a42288871090611f43a74451958a2afc55689291256160c27a841908a246bc132866d20bd120e43881df0906199246cce6b1c9241740bd8a5b0ad245740038f7f1459234628c84730ad220bc43a882510d63af462e88691022171c46886fd038e0f4c787910f1406296c16f8167219a394c74b8ef491a314642398569105e21a40838ab11cd628ea030c0f500c1233e0e391ea919b071c0f248cb877a006225cca1b10d21f3c85c84b916a523265c092e717d5230e05985648b6716cc3ac47178e2e0d7a45ec4e31789201e26c8be685bb0b74665410d821a1f323bec8c317dd12560628494872b05a41ca43979d7a31741cb46cb838e476a244c22d05250f0e40892ec85432c4c00341598f9a22a47bb802e81b346d4434400181b22f443be880700020a840ac839913e22ed41df8afb05e6071c5f68f070e561d8c1c24399877e063c38d9201040602140ff80f900210a863c08159976a0564112c2031dd105664f881c70b822fbc3988f4905c20a0c0ac85f30d622f1481e822482eb161c39181b902ea0d8a042c3bf0406284c0428f8c80df04742f94001900e1df406c8007176a00041f583988003001c244837d0bda080c0c783c3054236643c3875f036e36a4000806e873327c43c088bd073112264f88bef0e621222172c0c305ca47aa244c1c70b823b5424481571182079441286ca8127024c3d5480781b2071c2e08bb5100e2b1a17fc7cd18ba041c43582fe918b3174432c81d1e0d033606687f88d6b071c8e946798d6a19e43f2477d81b221944628a53143621a4083809d0e362b1c0cd83bf0efa1cac3c08bec918b294c5f78fa5176922d6434886b1022317475e802e911b18ac39581c725d6394c1c392c3053a2232432c00710ca294a44bd2eb0ec6463206cc0d91515222e31288748f6b080c76943c98bda07ac169c20f1dd103665cc82d317a2222c06c422589c22f7206cc0d9176a08946e68ac6844b08943898587032617045638ed31dbe0ee4736820306c60c4c4f892ef05c2225c5f688b513e2038c2c3819310ea1ed48d68f6309d22f12112cbb5158e1cec2ec87130b0e064c2f581d71da63b7c1dc820313e202cc170856505da30ca06cc0d9176a03ac11289f1079227c445ec2e10b820f4c5f688231e2622d688c85f322162f1426a84c597ba19cc26243c9800e0e662e087c115d908968198ac681b30f242f685d90e760eb437a82251cba2ed406c88b513e20bb459182e5018635c46178cc9041e075c1cc40d98dea17641d68e5d044a1cec03782eb05b630bc6b880d913e2083c06181d70732332206cc3ad1c12036435c836d15291f0611d836d0f820f5235cc3eb15510f261e48bb5117a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c4c0c98c5d1d7a1edc391861708ba11ec34c89ed0ba21142034c565014a48da032c911013e00640ad806514b601a45b08187159601ae1dc888280d305ac2e38dcd11222b2a032c57f00ca01a403581bb145901ae6e68a03239e1daa034c7270e26171c0b5856d1122146c27b86d900d201ac3e383b903361c8c1b191c524da3462035c5c702d622446e682e107a6207462e81df01862a72034c9c71b9a274a032c5c714ba27dc4d689a902d615b40c08b630dc640041ba8a1110aa213c7f7859710061f5c03288af00d601a419981df0fce1d4406182268303373436640c18b8e03020adc37d013e0064285818117ea296c4d289a3000e17842b687090d26060c1b782230f861f14799884d1eea3b6c42b8669103e18c41a7928f0c9a056c8f2914682b71b3c2b685e10b8e142c1ee86e50e5e225425d87cb0cfe0c140ad88588387178428581830ada1c2434987c310ae0dbc7ba928f0c9a088c1a786cf0f8a19a476d85c711e6243c76a4181813e0064003811914ba27dc349836f1e66207c7804119a5ce473c93f40c18ea619c408c40658f3e1f5c0f181df038a070c0608797030201940d342b582e60ad2066cacd14ba31f45f9409f8032027c066891104123ba41f583c50a3d14961b680068a3f08241d98d9884331c9c0db800715be05c61b68ec6819b1494488809f019a296c04f89110a4a03340b881c70dfa1cc456787530f9a1f4462e83df10223b6c427881d070e0e141c486830d9e15b42e38f8907a21c1c28f4171813e24442928ba1019b178400c857f0216171c2858727043228ec0e381bb0a9a19045019181113249143d8817102ce22a43db80cd08f6185a320d0ab040e293c79f8a4b0bfb449c36b88b88a9b1c9c2f085c70a162c4c7aa8a03117242ac10387b7149e3cfc22f8a4a8a4747640b38e9684331c9c2f085c70a1605ac2b684f70db615340e386fd159e148c3e68c5d0fae1ef41ef88111db620744598219070e3f241e986170e520abc38384770fc915362e3856d02d613dc36c889125ce15fc0038ab12156081c5cb8f3f0d921aec5ca854d1b2a2e4c1bb868115bd149600c8bf5122215fc04f80190b8e142c5d18a5d2306071c2fb86fd0ada2b343e687d70a4642ac10388b317ca3cfc3a785df230a2f62231c7cd18ba0ba64088edb103a3d0215dcba317e6188c52e41bb8b8e1b8c93d9082813f1464488857f0bfa1c4c04f82bb032644a41048dc503763df43208bd715e62f2c16f83e905d635ca15dc09f057617dc52d42bb922217f4421809f1595061e0e0856d11e9027e48885fd013e028e1048ee8813f17f4488810b0b8e142c48985e10e4e0ba40e0876b23024a4c47688e90a7a22e445f8c5d1d7a1edc64081e30c2e028c33d81f103de05c40b382bb08f6027c0c3846285d3210c501816b05d22a7227bcb110a490ba639382db05060f4c35d881d1586317475e839709ee077c30b8ac101760ba2489c9110bfa210c00c8a5d0d9b17dc56645fd800e24442fe912900321b345fa891303823fa43e68bd723b62ca2489c3eb159523ce0b9890c8bfb00643668bf5000e24443848a5b0bfa1a4c56587c321563b6c7f38be28d2715b434946cd922200642e386cd0542238e393800724c63d5476388e311720db48948ebd24b223cc8b48ac091e70824238857f1f8e06dc80980f115ae24bc1868f7a91c74b9c7aa88e311811b3600c88f31226001c62b836d0d9a2bd2489c019000e17f452e48f391e60fac56648f3800e23cc52e491180321e1a487c72f07b924361b392de856b1b8c3b840cd8e5607042f185c70a163ddc75e87b71ca60e1c77a874f01464b0c15a80cc9217038c03d4901a242167c81248ff89ce031461f48f584823c2c71f48f382d615b433248f183363dfa426c5c71ed621340734133829204cc86848e79c9e0c6a470c71b077e302a46fcceb1c2637da1d5c3bd03ae0eaa05ac2a9227202d23fec7ef197500663c1801888a3171c28c81e5017648743c540858c22114200cc085003215a42e387fd104f222c2f847fd8f0215a44fa91bf10ea20941e9835385b6273a025c18f0bd20d4c1b14019810a006402545af9c42414a00cc66700322d740b9878117e24574371856b0ee22f1c40e83d706ce0dcc00391ad15dd00664f98019236e2b2200cc019077a2e743c08bf1038e091644b8b2680330bb41228007031e199c3c085870e1e17a47058e0f18660db42b28aef07661c3c792801901263a62122c18f0b0e1c3c2f483bf06c6199c122835386a63fec2a485ad014a3ab21a9c3bf031e1964897824b0402017c2d78c28848b1c3c0c783bf06c623dc2578587048a0d4c7fd873f247e3c9a1a9c8f70b0e12bc1df8afb06161c3c0c783630bd2061437c833720be1e2c8d6822f04fa30ba0c2c70f02e902160258085030a1e043fe88270ad21f1c0e085690b8e17c4825886916c22d0408388110e560d4a413c781104d227e2f8886910ea041c4128e4925d22a92413c5870e1e209c0c983bb235e0d8c32c889e904f001c2b490710f8d1ff60db87812066080c1d88399000e1f763aa8d8b06da2b5a0c2c04b0f021f741f58587030a0d1c0c985690b8e17c443a882510d22044083819f0ffa070462583d300f60b7c1608af311c22b7a3fec5690b8e17c443a882510d63af462e886910222b2c558872b163a) (ReplayFast.packedGroup 6 0x841da819b077e48047f68f210dde15dc82f8438876b15e479086d90aee0ed451b8a2f0eae28c21daca3b106628b21a4c56f1491074e239843b0baa15e438781ed069210540e98f1f076a198c2288006882b00842ea85790a221c3c2f584990b6e119c20a8a1b10da3ccc4358ebd0ae2170479086d9089205a43318b391ea62cb2224cc5d1e1e06a43b88b6a869311cc21d81ed0baa15e4387834903a63c7c1da844908a3066c7fe444987621124003836f1a390d26239843b03da00842ea85110e1e17ac24c85b708ce0d2420ac19b077e3fb42ed86c6869317ac239843b0baa14440f680210b6e11a424c85790e1e15dc1299243082a0d24224c16916b90d2636883b11a26346c00383491a3910ee00c8352887308bc4704415802217ac10e8fcb045d0cce199878687bb1a1c354435d80022942199c3bd06ba0cca1e2c47306a50d7607c885d09050cce239801906660d4e0008be686671c3c792874103ae17ac28885d50b6e1a347b886c71dfa0eac32783b7066e0c0e2bc8722838700045f5410f87ce070a03dd1810ed6043c294807a844b3af425541f18bbe40d20e1c45d094506ee4568ee8831703148f5418185920f4a0b8c88b1c81049e7c08fe6819b1c9c0b840658f1e21e40c584150f35006603287850031027e4618ede8033049c0dd81810032171c2b4889f000e064c2c38e4110ea20948248f0705be0b6c04f8173236606e204fce4110d6317420b8a9c803306ec093801900ca1bd421c812700ca06ec2c38181003203347208875104a21ac62e88691db615a42e3907b1f323b541998923124e2a5c2cb809f1582476c54e41bb824e06047208875104a15a42e383eb20923c1c1a94127830200640328e4110d631742b485c70376001c0f881c3078a412420b8126838706040e180650dea06ec00383ad1eb907c60668e4110d619a462e85690b8e07c41e288631e1e3d94318822516820d7451d42259da60ee476f8211025604c409c80f90216327462d8d2b0d9200cc23f842d1a5a1aec1d141f1835a070e720886b18ba15a42e3904905b6171c28c8b1508923c3a0ddc1811c8221b479985690b8e1a4c47241818032019406681c303762d741128ac9038238fc3e6810703e20c0c0c0422583762d740b982bb07ba08944f983d3103a31740ef80c3164d0f7600381bb16ba23cc066430181f20e9a15dc667036e46620ddc0cd05762b2418087131de6064c1e38b9d06be1cc40dd43019592001c1808f2f17390c0656480071c92041c40d87db18ba07042c38999133a3e64577809f17a6476c59342bb8b8e0c0415d81ad173a071c1728b2687133c1c5fe8f9a8577033418082e1000e171c1e9881b103a3b6c62e8ed50b2e474c59341c38b8e295c0b581c311222b220e1ca570ada006403280cd0b8e070c5ae83750576001c0358b9d038e1cc437e88170f9a31742a388111db620743dd84ba86bb0dd40b5920f07a2151c1ae42bb86ea05ac384869303061f0c3e28f331eea3b6c62e881f251e21c486291468387006403280cd14ae265c4cd87490386001c0d68b9d038e1cc41ee40cd819a0e240668b6317e60aec0b98e4110d621d462e882503be4ba4003822513ee030c59542bb819a2d8c52e83751dca2fca066cbf30dea0aec56681c1019a433421cc0070e263bcc0c983c702e90aee5f982bb07d627dc17085690b8e412215dcbf314ba1ab400381ad05751006389819302e9027e04f86f50bb240943528e4b0d463cc4335872287bf01a41b043c582e605ac516438997e62b348258b6286f3204c00343339d1641ec558430187d627ca0ddc2f323b1027e39d870d061e1bb2032c019013e24442bf806503762e845fa89f523ca071c2e383db07a647ac8db86bb103a03145658be318ba2f5c8e186fd040a296a0ddc0651222027c00c85c70a16460c1c481c7078a17840dd82e506f20b840ddc09f003224440328389078a15fc0dd833305be1dac1e9927f138e2074003820506010cce00c809f122201941e283890376067c8c192e1138e2c4c19943c593ee0e240dd916f25c22b321c4c1bb13b246dc9708ab08377460c2e38389038e0f140dd83df05c2472493f83d323d6206c40e80c51022317475e8f0f0c2e059c44643df838e26dc1eec4630df90f1652e89f7118a1bf21c4d183174627644b5896d14760b840b580c105060f4c36d86b70d66207462e8ebd03be185c06180c50fc90de61ed83d323d6472440d881d018a1b6c4088edb10323af41c48fc907be19fc30b87070fc90cce7438ed90a462262180cf8d03261c4c7bb8ebd1ca62c3c17986d906c21c8c14087a4824b13540924227907210ea080c83908710196488809f00ca04044fa85c725c22b2c0e090530fb631748e98b28830305cc200415b8ba21c02080c0651222027c00c815b0302040411383010ed620848e2430183762a92113c849000e06ec8e2927e8203006404f891100ca056c8db8019013e2444032815b0302088c080800703261c4c183836106421c9c0cf837d0afe1794492892105c20a0c1e986b70d66206c40e8edb1d7a3e2458787030db21b7c391860510fa49b432a880d0ff60c047038c2b06f215941289236844737340c3c101000d06060ad92e1236e2b320adc9f70e4e178446a88d70afe171c28592e1138e07045898e87230214f400386d91172)) (q (ReplayFast.packedGroup 6 0x6640eb874123d21c3c79286e903f508663878f25077a075c3a091e9119615e428885eb0432063c25785650cae3a644f6823f8baa228a10cc3bd03ae1d048f4870f1e4a232c1088e470332086433188c703f626d210cc3bd1c8e06640eb874123d21c3c79289eb11a607ee1fe85d503f6157c97c406b907e01aa0fec2e1092905f6445928a80d727c41e28bd1018a01ac0eb85eb17ce2fbc52984e70e1e232c3a08f250a0a131c60291230f5501ae0cf8211078a2fbc2f5870f077a1d040fe8f24806f006401b806b0afe1e14103809502fa0b5414d8219000e1c4c0cd834f1f06296a10cc785043208fc52d4219868e3d5445c9291043228ea14dc019006e01ac0be8095040e42ac3c2829a85ab05f404a82070f0a15fc16a85cf05f2001c3899059069e099e133837516c10d3e2f590ab040e4704288819b045e1c9c1a78b97172a03345c9434f9bae20449068e5285f30a7c17c42d5840e42ac14dc76917a21b243be8c2717da172c2f0872717322f740e3845f257105f63c281eb108605f414d83eb14b50a6e3b485cd11c505f642180950f0a07ac0be80070f0a0dbc973829f04cf037c0b48b6082fb1da45e885cb02fa238c5c2417da5ce2fb2035c01900d600da0abc5a31e3d01ae0358a0d1dcd04d606f836f000d04be0b4837501bf47fc06f406b825e01ac2f083eb14720d7452881c70e6211cc2e58157119a3d2441785f30a6614dc23a8266825f2f9c0358fa51731037e76483d10a8e14dc58440cd8d760fc4893406b878a2f4406f806b019a04bc3da8edf01f2149c526412f94660c042938b7c819b2e043da8a5080d703340358f1106ea2d5a035c0cd01be2e040358b5481bf037c38483c517a204bc529830122262f72097ca51036e0c041d38aeb17b6038c7cc82df04761aec40d87f105a90336066812f035a001a097c3eb14a6037e06f8be6819b0f145e885cb025e033409a817d170a1ed452a417d82fa1ed476f8a5101f221ec526417d8e4e2e04519830122922df209ac13517d205f45ac41358e4e0a6c76f80f9026a286c43487a325f60dd45a941359dbe03e409a8b548537254c5c0895523b9033609783c517a20a6c0668be914aa0c041bf8bde819b03349318ad5036e28a2097c1eb1b9a04bc4a986b9170a2e044aa91dd146504be14d812f07d62952097c3c517a2172c3b4812f1eaa033483788bf0ade3c4c2f984d907d629345048fd1148d0a6e97380df17d1074e0b4890c826b0dd42ae8bda825f0fac6e688c914a100de0e980370f0a42ac103878305362f642e5812f026a0ec460e8bf51746071c6eb872b03e22f9217cc3b106de362a09ac037053e0a6a097c2072382210c14f800705f229742f5857f0f0a173c0eb834f040e20c48e090ab0022063c97990471d724444323812f026a04ec12e88fd126a008a1a7c5110c761a2217ccbcd16c615cc336429b803200dc064c78317dd00de00c8037019228345f7423d87a2443c40e88250a66317475e8599237642820e2c86f0be503263c380378f02074c2cd870f003210542bc8037019200840e283470732066c1df8fed0d6208f417c834f1476296c0e388b5053617c4527856f21ce29221a7c5eb0a22066c2b28409143621a43e7900f069e2d8424b8ba0869f286c4358c5d0336180c5a08b9710c203e480e42f994962d4424b8b94847b295c1d88b5d06ea386a0e2c03703a6105406483b1038a08f400382f7036e080c3ee423d876215e428885eb14ae06dc10182471a9a001c11d8aee838b166c11e83b503890bde5168007106628ea11ecbd30cc62cc424b8b66819315e4288870f0bd61bec064819b077e1434900856511c20d7c391865b00be01a418588410cde3c9c211905f1fd9032611f80c9047a28ec52d81c70f26287214dc72b09b214c42f9853310d2412440891e309bd08fe0c782031f0508f61f58a4a81930ed4190859b00322f4c0038b9d17e2266c4cb836f03060f440e3872b103620747ba881118ba3af47298387119a1a543a782f905f60a6c14e80c90c561b9c44a849b0c0a08f43858350806f10540e9859b206600dc17b823f14ae1124516800706ce4ba440d88231eea3c4c2f885f30ade3ebc26c8a490476293c7e88a0a85ef1d040eb83bd23d20a6211fc3b50b362f4c0e2c00716ba2fc44cd899706de060c0b492e90cca206c40e881f0a6e3dd462e8ebd0ee23ccc1a78faf10c2077c43886e10dba069417b804d047e071406491a50e9d0b8e2668010806f1c3c792874103ae0ef48f490330af223c437d80370872112422882e314b5114638a86b10e1e442433b88ef1492417c2298a4e889340cc525443991e20ed2171ca1d14160e5c171881d0a4a0f5a01bc6fb0af240cc5f88a570e1e0ef479288f10e82075c5e991e9006e0dde8cc88f106ee0f5c40e8397164d00de38a870f10824424400800706de267482f8e250a022f8434e80371c450dde1b7837715b110560e9801908721c3c21d83eb082a066c1df835f05e6294c50d886910222fb47298b98882b0fac20a443b80322f9a21ccbd10e1e40cc79286b108722f9c21d8edf01c603e425c8a5288772f9c8198414887340cc4788be7082b294c1dac663000d074e04a81d286670dbc85e41d387d600640e984730f0228340e141d386661e1c23985eb0e1e10ec28885790dd20ff40e98a5703da) (ReplayFast.packedGroup 6 0x5fc428409f910a2b1a049d24502b21ec2035c019002e01aa038d01908b101ae563888917cd016e927800680970dbc62b401780961e1402592e1002d00de1028ee8802f012c02d8017006e296c14f8266806f1e0c5fa40178096016c00c80370f06005c038806b013e01c40498a3b016204bc5a040b18e26066c74184090afe1bec89a88b707ce197421f8b931e0e01b42b98101103d024e049809fa5222192049c783174501ae0c38ba300d62972038c78313ee1c9c4ec81c725220ba46eb406ba5222074782800680b700645f68019006e012c00b878313e22fbc5cc898f131a040a00bd2e100b6005c035829f0a3a173c288857f0bd601c452d8093167205a409a409383a62d82038c71303360ee4900809280d7005c02d80710b9e15fc0358f1e80e301c4389819b0772480428e85cf0a2215fc2f58093813e3c7c37b8e7b014a0d8a038c071000e4b9c93189b280e3373408c800680b7016c00b8bed109227c4111800724c62d5a02dc9f1002e2fb4529805b25ce001c2fd8ed280b7294c97380071b9a2d5c0b483750242348200bc78300e22fbc4fb801725e61e4410288310b9e09842888849031e15fc2f5805b1ce613cc170824705de02dc6bd405ba5e61e4410288310b9e09840c78511109217ac28181f701fa13041cf83911d06357c6d18711059a093c6a64017a5e61e4410288310b9e09840c7851103ae15fc2f583fd192e470c008801703fa1594117805b016602c41c88d4d1abe0b346d140718f062974064829f01261e0c5fa87830bd601c40d28b6302d20dd410c8bd9000e0314389819b1dbe077c0de90e701c61f342048be50f9e468a10ccbd9179a03142be41a58f0601c42e7851d0afe15dc14d851107fa08642e681d70bd6001c4d58bcd16c6066c76f806d024207ec07181a514022f943e185950f9e3f8210cc1d70bd60dd459d89470e26066c0d4c3b903f61b52038c36f04322d8c0b4807117b203140ef87cd0fa231743e78f33103a06940d483d707aa018c089853515ea468c339905717c901c60c1836f17b201c45e642198aee086414dc16916c508660c18f470db21dc43e282391799070e2bf84f907ea3c74377871f08360d3a049c78313ed012e01b8019009628340c5809313e1062e5068be682fb15c4413416186463faa081c5cd038e0b9417083891e0e47241ed91eb0e0e1c0c40e86b3018a1f9496d409f83ae17ac04f404b9dce012a049c17d000101ae36c8093161d012e01b801900d6012c50689f10f02070c5f58b9b038e084a049c625116502269458213011221ac2cb83e71d7a47c43a64089818a4a2c109886b0b2a20d471e404b80d60b543c380370126062c081829b0096071c387818f06fe00842578007077e2bec7f682f302c2084c783881b1022394c5eb404b8e1e063c1bf80210af214442f58565095e17041708007077e480457d8fed009605845ca80c509ce086487e8b9701c612fc86e808916050a6e387818f06fe0ec44ec8007077e2bec17989f5038e17044e98e1b0f7a0cb47f5418b8e1e040c0c7837f03160dfc2e0829b106647145b091c920921f0436c856f15ae19dc5a7429b8b820b845a08ba125d24124411856f1e262e4c88590e7172d062e4ec883313a5040e081818b000d06662b890488317040c0bac1750cc60bda0bac29b02ea170433181ed05c2292c06288ce82eb198c51d4093806e0e6404982a30e1e063c1bf8021095e0aec5ce81c7000e0efc57d8fed05e605840cc859b03162f520b0c5790a2217ac0c785650cae48041bf83fd0baa058430f86ef02e905860b0868c8547040c00340938e1e15e428880370bd60a8c0c7856506fe0ec415d83a7173e2d7c17a8367228e206c7ba881106960e0411d82cd05962bc40498e1f1d3233b21d3c70f06fe2e743958b5d228e1d8c7b0437f8af21bec1bf849c874b100c39142a3873200dc33382a3173e29640e3836f03060f3440d881d103e3dd462e8f331e960e947b68bd516be14fc5e442a38b9a2e7452b81c70e560dbc15183cd018a206c5e988111ec207b45ae41038af214442f5870f033615941df82110e5a07fc3fb84c902050e6601b89f286ff07b488242d580d6006401b89f105aa10ea1bbcee325150b5600080c50b824a2c4358c5d119a2e620ccc73d1e0d01ae01b801900d628340cc409f8e26027a0ccc019006e066416a435d8ca20d3a16ac06b05aa1e1a1a7c51107fa175417cce7b25c90b562bc85110bd61c3c4658f25000e066c769856504223a64470809300d108660748fb083fb1c447988e7b1fb9066600c803700d615e40cc85cb03fa2fcc4fb80c5251621ac62e88351d7a3d2c2ca85971c7a0f9c29786d90e9a2fd20fec5790a2200dc2f5870f11963c9407186b104320b540c78565099207f42e589ef038b13640e290b885ab11cc465870f1e4a1414108829b09ce369a14dc663136d086638780371196038c79285790a2217ac10c818f0aca102426489f317c2136c33384b4843300dc23988cb0e1e3c94282821113e6295c5f8836f1b1e04842728b5d178e1bec33b8376833301ac0cc878683f712643a28e7b1e62107a0ccc5790a22075c2f5870f11960ef43a08f2501c647a435882190332063c25785650812132432b8e99047e2f4c5eb8bcf221613848464199919608440cc8bd30cc6292a0ccc3bd1c8e))) (q (q (ReplayFast.packedGroup 6 0x1b6474381c11b8a3c644fa40b38bca1e0c0c9910700f6070438985110afe2d8c0598af507be01a41b982df06c601dc1e3839b0716038c07280a11b1606e40a489f6816707046e28f1913ed02c62e785110bca3a34028822e80f315fc2f28078813f00647a380448127005c0228019009601ec7a386d90df61bcc049878316c6027c0b48a5c81270704743809314b5027e52e8bf50b9a2242049c06b16c101ee049807b220e2a947a386d90f062b3458788b3104a3c1c50b89c71b8a2a5a049c785159501ee5018f470df62a941ba81690f06037c5664079869e094c3ac406f8b9a1faa025c0450032173c00b804b163e01bc003807b0f0a01e203dc0071c921f8c46085cf163e3d543c192f716c501be2e78b1f0f061e140a8405184124682025c045009601443c280070f0601bc03cd2f716c101be72487e311823d5452e809b16c5014600c829f0089012e0228785008a005c3c18acb000e04d45014019808a1e1400c8bed00320114025801700a22b1c0cf834700de2e643c1809317dd01be2e681930e2615fc3c1898f131a2fbc74380b300f61b645ab89f1116e0c1c1048dc50f7d0146563878317da07044c7898d14a62fbc29487388097011400b8019158e1e0c0038bed16262fba022c045002e00640258a0d158e07045f385c100a21e04058819316ae2fbc76e807107a20dcc1ec8aec8097005c022801900950146506818b00961e042e08ac71de62fbc8358b98809728340c585c100962b1c0e08887000e3e64576404b83161e0400085c1158e2bdc529800717de49bc26a8807098a22f2022c045002e014400c806f0096027c03c91b713e901e68db83c900f1027e5638acb041e271c77485c1154a280c24683950db2490c560406f808a005c02880190096083c03781c100e2016c04f91b715ee26e204fd1b700f3070450c89b680e301c44f8406f80de441c563406f8b82271c0be8a028097040402891b713e5011600c801700a2012c037809f008a46dc00392f713a501160a880071592271c56585c100422a941b38923124e20cc558870f0bd21444974889f06ee208c2b78ac11e262af42ea910b083a011493a8ac280df01e4064800701c217040e08e490fb631740f2810710d201bc93e40e1a5ee2bdc4d940c9820601e6564800714060ccc0b48aa480e3084c000404b9dce005c028820f0032012c02d89f1000e2b1c0d0835280b7161c37d81ed093a06cc47c83a48097006403887870096016c081404b8096294a038c01700a200645638101159a04840ba800680d705fc1ba8c5080a31e1c00c801700d6014403c80e1023217a43878071017a064c0e085c10af2144406483d900d20d84179888707a20554579837316c105560e085c10d42190c1b9832d1fd62b7a038c119038217042bc800725ee3924443889f020e3e642b7886915ae2d3c2f9808f0ce61354038411982321e1a0a8caa5159a2b2c097d263000d04662e0819f154a2b2c08c8007032602f455888b50be215bc1ec8abd152e15dc1b981591581046655285c106ce227c974856f1036208c55e8f751e2615dc7d785f3158208ec26c8a971fa22b0a070c78700a201e40358579002e2b245ae92f7000e064c05e83b107b22bbc8cc87550e8e05240dc40bd8af214440c9870f0bd20eec1b1889d00d101e63c3801700a2038408c818700a2005c03580e1023201e40e085c115ee28b451d877505fe3c3c196816080f307042e08af7145a23bc47592f7000e46bc09786ef0dee417c52780bd00f2292c26e8577149104be57b8a2d25ee001c8d788eb11de07042e0870f0af209949218a4b017a221c5278a1720be4424505411981c22b2c08c8ab1154a125c50141198b8208345528a0302d20dd4428857114360ccc7d9854510d221ac43a800700c61f3c62e8825235e21840ef83d70b2a02ec16b815123262b0a070cbf10b9a2b2452b928d16b901460358017023204bc3c38051093a1bec387837f031a4a6c88381ed038215e4391840307c217040038e4924fa315c3ed810705ae0db462e886903ca49dc2f980bb0ade13540a980e102aa24bc5738ae5017a09548148ae882ab19dc750828a80a32b2c0f6849d0af21bec387872306fe064488385c100a22ac40038ac102b20db40aa847c82b31cac0e385c10bba08f20aac6771d420ecc1a240518e1e001c0288a9722b60db416f823b05d63792028c4030cee3fdc0288ea107e60d14213839307160b5c37f90490f3215bc54d412f825e1e1a09ad2e7159904be00b811900d604d40c3806b0032005c08c81590af21bec45b8347026a04bc10685c115ee28ec17f86a1116a428416b92770be602ec2b784d502aa14bc2258a4882b304d40978159030f2bdc52d415995ee001c1988a3a825f016c37d8579025d016e37d805b000e392462b810706da21a4505927710820d2209ac12115962ac40e388971539048637d8579024204be45b8307077646bc1ad865909ea0672090c3b5140504660358017020204643c3870f06fe05ec0e0919b0fc10466106878717e204640e082451739046637d83210af20df40818347116e0c1c1dd91af06b62024128828104fe09ec8cd8c651a7235f46b6855b0979040e52b804b8096001a080c0171591032620b821718ba14e444040b786ae0d82059c5cd03823b64743853d065a3d42058cb5714a6) (ReplayFast.packedGroup 6 0x5f64df8a8300da27fa0bac56d048105061e78ad11f263b42087c10f01ca03bc4ef410f938a03a455940c98b92496205bca69150e1a7454840419d26128c2548041080a18243d4409f8c16185435440798a160384087859880df005c00787851775003e007806f014a1e1c0fb801700f207c45de407982d2005c064817d00f2027c0ac85751e7e0ff42e785110bca005c7a386d9177a05a46888727016e05040df8d1707ba050c0c34079813e05a40cf8079041605d4418417d82fa005c0ac818b002e01e40d08bbc82fb05f40b480170192079c0d48bb9034a2f020f3c09503cd032601c80c883cf05a400b81e70186077c3e88f3303e22dd493390a3176d07c600b81a51769079e00b89e3034a27c20c3cd111a4e0af464d417d82b2079c0c3817c83cf05640d4c017156e05a4150821882eb15d41c1849302e9061e0ac8169002e061c0c5c5a5215600e4355819d0d9238ea0c3c1d7013e15d42e785110bca01e41fe83dd02eb34446938253057a0acc64d8e7f1a2905be393851a8283173415c82b704921d3a05bc93310c102960c38785076d01ce05b80b0801f003c0c340199d360fda007c15900de003c3c280188037030c05b81e48033005c1db801b00f21aac01c801900e608240528b4d16263ba459740a5876e01e400b80a3014a2edc0b98d26814b05040e087270e9e0d3445887d5002e2dc45b6817303cd01ce00b8a2502de349a00cc01703d60edc03c80390d56310c039805100322ef40e080170b9a1c9c3a7834d11522dbc0f88b6c80e707041db86ab002e00e404f8ddd144a290c51e80cb00e6079c1948e1c80f3005c118401b802e006c8948a408037070400b8155003601e44e8817513c501e600b8b4b0382005c05285af176d006e0fb81a9002e062c1228079171d003e0ac806f02aa1e1400b8ab7076e15fc00b801b225211c43558039047a032c0078cd2847b005c5d6401b876e005c00d823181ba026c3558cd300732ef434e8bac80370edc102818f0afe005c8e182230462030c7c68039003508c61db8223018605f400b92f30462006a111c01713c103263558d268037067400d409b802e026a00dc6c919a9003e007801b2285026e06180cb13b901ce34e80c880df01bc0398187002e2d2c00b878501362ef210cc01704321e145ba407380e6061a10cc1c11fe63fa43e6887080e71e1403780171696005c11e815902aa2ef40e08073014905d611189f0814b005c5da8175043101ce12780a503d6006400b807313c10066104801880e71c4c0c98e830b9e144447b85e5186215fc0398255203e10847a386f70dde39ec30f846b0b6e46c43ac4255802e2ec2039c01700e62eb2127c079014b005c1228b8e80f3179461888f700f217340c98713002e02943dc86b1033a1f6c48592e2816f3bfc3e640798ba21c4c0c985810bca144403c83fd071e0e2c0e181fb016d09169228dd6847b062c0ac42238dc608664998e3e8317005c1508bbc80df062c0374217971e2eac5d68bb10e62135a0cec6bb176101be0378787002e2adc00b819d169507de00b8b4a833b06740d481590e4e146c0e9c017176906760ce81a9802e2ef20cec159033a074c0d485cf002e07dc95489e083ef1c9c00b89e1175a2eac85580cd1761074e0cd87131d061c9c0b481a1021610242e68017175a123c062883703be1f4c3eb883d11661d3436c913507ce39945d8841917561a2c2b98efa834315dc00b89770a3a05a40d08b8f23fa18b20cec1590e4e06740d48017000e27845d690ab040e47045d8824d175506a600b85a513c106760ac819d002e001c5d6848f11723d520cec1590e4e17840b4801712f225d400381830e1215dc5d5857304723e443e1819d0b223b6c42b8bb1097610242778fbe834b15b48ae41a187fa1c4c0cd85cf0a2215fc2f281d7035106762e687c30f8a3b6c75e8771091e12ec3a786dd0cf101be037818b8f0a061a0b0c017162d01be0b0806f030f005c5dd406f830e05540378017006e2a7a037c1930b02179400b83b1006e2abc55c83c7187a4bc438982f306c61fd4037806904f637520c3c1551092055e00b8ab6814b1c4c39385cd032616042f285110eda22e475e8ad10db209940ab835d0e4501e638981931d0614442c085e506be0d8c18980a500be01e20b0c1610f0d05f600b8b4b002e0de45c7417596961b8c5da4161802e2d2c0038159002e05845de80171eaa22e415a8bb482c3005c5de85cd1eaa22e475e91fd15a1056600b8bbe82ab005c52041538e3a1d92049c46509e203dc04941518c5e1f9a0a6c733053a0e1a0a0c5c70b962f4209ac3e701c1049e40590da82431be488440ab864602aa08cc7410755040e3a187e8820304a413840e78262113a070c5c701cd037e1dc82988193172424040b3a55a497a055c25f015502c62e68460813f3ce41c1407b81d201ea049c86702a501ee35d82e11e0e049c141881b0a86164c8cb4077860e39b2033c5cd1d7a320a025c4e10d761622022c56f237d00668e080512252173c3c188310a221e142bf85e50e26064c7c6833d01623a0c1ef8141029a191c1b18443078e20b41c58066802f01142bf85e5002e0064288804b0e2601ec0e08093220e064c04f86d90de61e0c0598e8716c2032457983df00d20dcc16f836300ee0f1c1cd838b1bfa0b2c6f640c98de6)) (q (ReplayFast.packedGroup 6 0x28c1ae8057012a210c54380071eaa22e475e91a914d1015e00b878515221c9c4ff8909120a3e3c003819b0e263734539816f1516015c06040a3808e005c3c18a930f0a15fc03389ff14be028c198801714d22a443938909059a2a1c1748f3e8147005c54887270665019e023801700ce025e3c28a9080cf019c00e8749076d019e9708047002e2a2c3a4801914be019c5438097137e0234047820914ca2a0c7ef83e90145029677480068147160400b8c91016e1aac0528006812f05040234067808e005c3c18a9314be44a418c404785ee29fc0518a410bda1e0c0378bbf008e0b8c5d680670032018c2b6816b028e37340038b170306032c04b41478a162eb439385e10b9a019c5c78217038e2c744f087cd0fae031440c88b310e611dc92c404785c6019c04a89e10032018c0238dcd000e2c5c0c180c3012d028e970806680e7426c00340678bda1e0c53f806f00e600640318ab7038205fc0ab806680e701cc0a380a31481051e3c1814680e71e0c03989e0828f2adc0038b13177d025e2b6816b028e077a02bc5cf0afe229c28881d70bca0ff40e181fd0566015c04b41fb96da0dc457041578ada08cc0b58146818317941c18613088206f2052c36d1c4d00762e78b1e803307ec53f87850031006e43384a680331e0c00d8019040e17e42fd80a503f6030400e8bbc81832ef455b85ed00de03042fb829f177103062f1872705ca019e0608f47176900663c281fb177a006c05280670afe3cfc2f68783003201ba033c7850bda1e0c03781fb156e055c2fb806682af15fc79f8312814b006c0fd80a5040e0af452040a5803607ec05282091481029600d878503f62ef42bf8f3f003b0c4c0ab401b83f629fc0fd89e10f0a07ec58b80c30036037435580391966314c2fd8cd9023e0bb4666401b814a07ec2f6878300de0d7400d81d71b9a15fc3c2801d0bca17444bd8977177a001c1b88ae3045a030433b82f900da2eaa060c6d90df603045da422d83ae155c38681fd0c1208b417680b285f325dc4bd81210e46040c335834f05f22ed40b58bf6814b07ec052801a86bb1e141d942e3853e2ed2086d07501c102961718a40803707ec53f80a503f629fc00d81fb05ed006e0fd89e103f62adc00d81fb162e043405843578ada05ac0a38b1c80370d5c10581fb06ba006c3c289e286bb07ec4f081fb0f0601ce5df8ab700e62c5a1abc78503f60d5c4f1801b14850d5e3c181fb0afe2efc55b8a4103823cb481f8006869b1cc40664349871a1af200ec1fb14fe0074052c5ed014900760fd801d05ef1e145de4067853e2eda00dc78503f61e0c5e08a8105c62ae40d985f9163e2edc2e38a810382006a00ec1fb14fe0bdc2e88783177e17843938067156e00744f0912909fa290417281ed176900760fd8783177e15fc5898007003a2c0c520401d83da2c5c00e8bb480cf07ec3c18bbf0e4e29fc17b8749012a0b8c4f08a41162e0ecc0618dcd000e060c1a48bb50aee019c5d587c51ed90d260b590f91ed50bde17b81fb14fe0c4e0fd8783175a2efc39381c123e62c5a17bc1fb14fe2adc17b8019a15607ec3c18bad177e1c9c18980070e12067458b80190975085e3938313000e1c248558bb1175a081c5c781c71d1622e436b81d32382085a189d0ab17622eb44218b8f053e071c2fe8bb485ef07ec53f874903f62eb44f080c5162e1aac06e869d199d07ee18980170f060d240fd82f715250cf61fc81d880d701ac52f42f788e21c9c2bf8f3f012a44a43a4801713fe297c19e82e9802e29a489489ff02fe241427e85d10bca0b6c7ec92dd0fc22a2435881bf05ee04ac97141fb8f06005c54983130e920d341d88349002e29cc068832d0e4e04bc0eb8017121224142e8857f0f061794424819b13fe146c545851107fa07ec174434d8f060c4c3a4801715260344393832d002e0b8c4ff8f8f000e37341d943498f060c4c00b8a930e4e2a1c1668a68867b1c9c00b833385aa29ea198c0d1002e0cb615d8a5e864706841e941418f06005c15d8a9280d705042c6806a86330aec06843138f0a0bfe00b8a9085ef11947af84a5013e183c3b3863d05f21a142aa8fbc85d3005c0688a9300f62a22172c16b0b9a07040f180798fa21f5c42788b3114a01e2171c2050579006e00d8b1685ab073424587b1252a3ddc8f142cda3520b6c8b642bf8bc21c247fa8f54803b030c00e42bd8b02404a15dceff10363c1a15cc01715050ade09492b6832b065495842b587c60f9417142b380264222130c27b04c10166095805884c318e402fc05f0b4d06a60d488de80b301640fa8faa81ff07d407f405f8caa454402f8260854704dc6d042a1829e36820f8c1431b41034611189be81430344050405780ae07c2013c04d004d093e7b886c90fda2114127429d8b423aaa14dc01713fd0a6611e8a868507168c817428195c6005c53242719776099e00b8a8e84c301743ce424f8cae1332124c345063109166778df3059637fa0d8c5110b6106be0d881af0ac909068e88a7e8463193c3f642199d4210bc3c641f18bd613ea068c0d119d20afc67340d185821872067c28d0cb245d203ac03b1805000e067800301a1009e013807483cf2eb45da8bab20562eea0d4c82b05860b0467940e781ce36820d0c187137d036e34880da833f07d42e9418b964a4a7a0c3c2e114fd) (ReplayFast.packedGroup 6 0x286c73481568213001408483ad171d04260ae81c7021200147ce85c1162e01c4720886b18ba1ad4068415d87d604220abc6cb141a08ca0a6c50b02d6038442b8429034d042600283ad0212043c3c08b90821f04240028781148a286c4358c5d045a28345dc4109800a2c5c1d68b8f02021cc408440b99fa63a2a032c3ff039a1cac0324025838e23fc2b480b9209a059c36d80248213286c1e18868820b206c76e81071db616342c58f4282030a6c52040b9a54646fa002c00500321e1a057caa71f4629d2002c0af000a006413340af817202bc00283b3016e16fc580801701b2001c534818905b61f8482485970ad20b3454581ed150d036600b8a5e817302dc00280170b7e27fc53482db033102be0578005016e16fc387818f06fe005c1f581a1209215a454540af800a0ecc47882ff014f0a6c040d04f000d019606c8e40804b15a428581c70e5616fc2ee85f1209a21a4435886d029a1b7c408815718ba3af4300870b070e029c084874f00ca1a7a002c01917762ef40128005020202bc0408005004a17a42c381930e36040400c8723066e1e2c7788afb07be083c3bd85550b56023c0a4814b0262134c90a8c0d186e0b246264081815e1c6c580819300321e2c778820f00fa45441b082f3010102be00c85870375028e22b820e800b08ec5de870f004a161c00281010bd20bac55b80b90e461bec051810f14c5028e2c3872306760af405180ae81731c7c00285a7004a040438783b3156e0bac58b8105208617bc05c810f14ea298c16c8de8821f07044688bb481730bac58b858702ba02e41c98828820b0e2c05c8a7f162e161c1a18047037205ec82e87db020e0e5c43480cf9c82000205cc58702ba0d0a051c559048d02362b48ba881032e3c3958ab7039a0e1440a8f1319020a9a002c019177625dc0128101000a0f844a688fb122e12740e090cd12e50016387802507662c5c08080190102083c17680b9000a033c8ba90430c1e0d22002c0250e1e02e42c3812105da2c5c08085e9003219cc918808d01460e3439b86bd0c6617bc00240b98b0e011c0d94005800a155424840a38e1e410c38f871520bd0236283810f020a3392040c025011a1c3c2c38101030a0204391877b0df60cec8108c4b20320a4c0bd8137029e134422c921501722a040518bb70382307a05cc2171f7102061d98185071a0e3c012808d0e820c3408085e90ce6064419d822b0e2a02042a58023111e1dec23786970b6e1aac00285b9017240a490a82170be506461d9818507160ea20c2c025011a1c3c2c383b30e820614391833b01021c620c2c3b30e1e410c012871f0e2a223c3488185066a08ac04087a0830b0ecc38790430e3e1c5444786910d1e00942c3812120be17bc2f49021162e06140a18798830b19cc046858705620a2c2138145001203540c881ed25a608bc2ce84a2820300940808fff066e0efc0c781848203079c144802507d606bc387818f02020bbc15e8ae2820300941f581af05de079c012818f0e1e161c3c58b8f1e4a228458b88450bde011c08082b0835f00940f38587031e3d6438784af035e1c8c19b80811f6e0a241598286835f00940f381af05130ef45c741af85ca06ba143c119171d06be339866b0b0e063c7ac870f02421e2c7788081050e0a240d742e58442087c17241af895e1c3c0c785e91e4e21dc3bf8e99035e145c1f7851305660ac458b42e58232259a15ec5870e460cec3c59155015d0ace10f908510ed07f62df8b04804b07f40f38025171e0eec407425d9b9a2e3a034c5110af201a20fec01903fa2eea11dc019177507f65208bbd03fa29fc387802504ba08ea0a6c1c70e5621a443588111d7a394c0a68ef50e9e0bec3f2425d8df60c0a0fec1fd148108ee50d886b162e0e5c000816b15c63254003420d96ca2b748808b8c83fb00942d38ae3000e0dc411d8b1705d64a8203bca1b10d631741168bb4804b00645dd807703fa08340f38a4104ba1c6c15983070776154458b87230db229fc50d802510d62edc1cb800085672e3453c8c7d155d097637d87b283cf0df41d9407783fa1c6c03b81e7171d092e43b802301e208443fb41e7841a07f47ff8337116e15e42b388411482079c5408623176d079e00c824b08e6079c53f816b1769092e8df886b18ba29fc119c22d0001083611981fd003208341d98307077646bc58b85ef06b609fc13d86bd0fde0972119c1fd0e3601dc1d941fd803207f45dd422d838e192a0fecbbd148215c41d981fd0676089c8df821790d2041c10b42278e821c3c1de81d71e4a1c7c88b80cf051e04cc17641fd87662c5c2b891bf10d2041c0fe821794fe001c7248ab683fb15c48df886b18ba21a43e7870f0cee1c543a085e900320ef40eb8f25222e47a435881fd042e19bc53f8bab176a25ec325905f0b2a486a10bc7230aa6391c4508211026e04c414841fd8af21c8c3358a7f12f60e5c1a78bac81071c6c0c785e90b0a46b40418069049616b432c8ffa83bf13a42738ba483872dbc07489d483033c6c003416f8cba089a0abc72b038e20620a3cedf11cd032e06589f906ce27ea0a0c825030248f2060c5c90181032e1b7837514d503061f4856b0dc62c4429040b785fe2ef2051cab9002e2982033cef5171d015e3988386808f0cec31a401980ce011c00b80190f062a4c3c28a910e4e)))) (q (q (q (ReplayFast.packedGroup 6 0x3cf47aa4069827e20147aa40638af61bec03880632356158c33b4063909605da025c57102fe0dea00ac0150781007e03181d880230fb47b2400180d2075c074810b0022161c0c7801f0bd617b400b804b000245043c0870f11960b9479281b11d32195c11f8bbd01122eb2025c06901d2042c2f6801700021e0446580830e1e001432f400180020562012c5150df205da000c00101fa0554008400183a6022c0748e4110d23b6c2b4804b004a01a4008801700022d2c0b9909101f6165c76a8006800303a404580c509ce3904435883510d23b6c025806901fa000408585ed035a1bd400381230e123e243b790310d621a64480408b847a0006012806903ae004400b8473000239044348edb01fa1cec2ec84a1009640f4358808b052e252a025c5c101d2012c12a402580d2075c00885eb0b82005c0748025011a15ec06181df0be621ac41a80fd0e76175c167845d02ae031424383e70a55055e0468069004a030c11e41558de614b2061c5110ed211940ee408d81d2023400b85ed2502042c284810b002e2c5c17680dd01860b72046c01701d2009403480fd0bb21cec0eb81550b82023409184c31dbe1ac43298709000d048e071812282ab17b494041238b82005c58b858f107500960aa85ed01d2042c2838017004a01a43b48011031e17ac364819d189a161c091871307721b52091c017011a03a408580250b82055c09181c282af005c0ce85c10be621a494b8bb082ab283407ec76901d503ee2c3818f1dbe1c4c1dc836301fa218c36c867722a21c8a045c4190bb213b4731849901fa03ec28b802301160cf2091c709242a06743294069803e01a2074c011002e0fac4f040898b820222025c0e90095020e5da8b4b02462ef2038c6fb093a07b47508176804b48cc4ed401f803e055404181c7002e088c109802500e201de2bb8bac804b009400b80771695020e01280830f02170400b92310be621ac75e8c5d10d220440088587038e0df42f6815d03c6055c1098b4b177a01dc77a80710db2490c2978b450a123a841978dda82af005c4e889d513c60bd4729402581061e0438781c70022063c1bf80711c8221ac62e85c1002e278435a8bbd12ea001c4bc80248107004447080830022170400b92310be621ac75e83bf0f02100436c8f53016d055600f815501d628340e3801702d201c40b98b4a82ab007c075815700223e740e385c1002e01c4720886910d63b6c62e81550d6a2c5a0abc01102ae03aa0b4c5c103c63adc03841578b0e1bd445b8b03067e05da0aac9e51d16275200fc0110b0e3e84008c01f0bda00441088ed303cd02e628885b480ef05cc2e08eb71e1d0046008801f803e05542b88a1b10da3ccc0ab401183ce3b7c07c80111da604c407a813901c617b40eb801f00ee00847fd83bf03361c6c90081690bd61e0429d83110496055405c857903623a641fd84550e3e14ba05cc6b103ee02e400081a5016d07de00b8bb3034a2eba0f3c169002e055424b8b8e83cb136426f4169803e07da03bc1550ae2007c50d886d1e6601dc0abc01716964194003414d8bb2120c2aa849880ef055400f801716962efc24b8b8f1dbe0ee407c86c9033a005c00f8b4b02d234b2034c017171d019e36c817a803f01a400f8781141a1bd46e680670bba005c0aa8571143621a4435886d0cd23ccc5df8007176a060c384816b01c2069c0a683e700c639e45d5401f80d2019c00b80eb1b9a0df400283bd0cc23bf4387865f1e4a0b9445086910aa60a9400f80410df6116c1134069802e2c5c0aa8069002e2c5c0aa8a1b10d220445de8b8f0e564bb2033c07700ce1e040aa81ad002e286c4348f75177e2b8c09f800680ef05540338017162e01a600b8157171d019e00b8bbd02aa01a42f68787077a0efc0028017162e15c48df886b072e019c0f34069802e2ef40aa80170bda001458b82eb0ae246fc4358787072e01a40f380670e1e197c465870f1e4a197c77e869111421fbc15285610016120c73e86070c1e08d465d4067800a15c48df886b1d7a005c2e080670db201dc2bc83fd04a6079411a817b0e461b4c12441e7962e00e40fd86ab1c3907962bc800507fa3c741298675046a05ec308824880ef005c03b820c80d317ac0cd80170e263b5c1b1806900ee2e3a0e2c30b0e2d06ee002831e835f00647d44199856a4372065c0170195064600283a080eb09e403a4185800a143a0bdc005068105de002834482cf00141db415f800a0eba0aec0050761043e03f86ea82130f2c0af4103864208da067c74502ed02e62de81c48137186c18a40418206223c3914005803209c40028041015e005c1e98a0d013502be00b82db14d1026e4118f131c822a2a020ca7f000a0eb40208b8e808f3e745da4041838e17040208005162e011c04d81e518ba21ac7208a1b0eba1d84038929b0201011e23980410b822c5c06886b50f923174918886b0aee033a020c005075a2e3c0208005021e3e7458b8bad176a3adc3654041800a043c7ce847300023adc0878005162e071c2e081e5017601043c08f9d08e600040848e41015e21a455d906d16ed01062c380050bb23e741d681931dd21c4c58184570ebe05240a5804700820ac2057c0051f3a11cc0008e4110d21bd42c385690a1617640e381090b82177439880b9103202bc22e8ee9160622dc88e910282af) (ReplayFast.packedGroup 6 0x7c03b80b714fe037c77f87cd016204fa00fc077016e1c9c53f85c70ba21784080816b00ce007c5c781c700f22c7200fc10b0ba201dc05b810100ce4c3c1058a7f0bc23734003870903063d542b6816b0a1622e445d86691e661e6c0708239034e10241f3801f1755019e2b68a7f02d6142c26a84ef09f22ec45d580bf08162adc033800704ba01b40b5862d163a0d5c36c87d10afe05bc45b406f8f0a09c202bc27100ae1e1405b406b802e061a034c0170216373400381a10739015e3a48271002200640348057175901a600b8a8700321d2402b40678bc21c240c18f2b0471015e08580c7027d00760e98a8a802309c4068801d020201a400b8903120e2a4c3c280b70e4e00440ce851b1516173c03590ab012a4aa45448a87150609340038843069a29ea008c01715260344080801100ae1e1400b8a87016e1c9c166813e80af005c5498785016e025452f80571dda4a54454858d00cd015e00b809514be1e1405b80570b1a019c45488b3020e0502033c7271f1e001c18380670e99015e00b809514be05fc05787e0802304043c280b70e4e005c53d8011150e025402b401182021e1405b801714f61c9c03780112552015e16a8a5e80231e1405b8727002e241c481857f0bca16742d185cf1516015c52f820721562a2422f8011000e1c4c0cd856503f2102407186bb2575004622f856d0a16172439385e11eaa3b0415f88b90dbe1b6c20884130cd23af42e180c9039e074434d885b02da0042037c01715061e1405b872700ae297c85580cd151101a600e810104e22efc53f806f05ee29fc041800716262adc0348095175901a653f8b13156e42ac5d882070e4e01a41268f5505022eac45c91c109fe02443348bb5026a31fa041c2e314fe15fc0518207156e020c5d685d109fa05fc0b585cd0e4e3f6473580c317621f6c05d84650cd20432051c72714fe3cfc5d68083156e42ac7698bb1171e071c2fe408394fe1c9c2f081c1018a1f6c735401d84e21e1410480b7003a29fc0528bbf0e4e44a45d68f5511723af41fb813e803b005c54980450f0a02dc8948017150e082400e8a8b002e0fac52f85c91dd240840d980070502023c7aa836d150622e404183e90ad619a417980670a4101f63938155073901de5df80171525014615782ad055638ac66890d71bb101160ce80df008a17b43c28783016e003c53f8a9300ee04bc53f8a930b0e064c18c82091e7e01447be8a8715160304541407794fe2a4c05b8019033a2a2493180070d920aec35d89bf1c3e37141b98280808b037c13880fd0f0201140e0807d000e3da403e8007008a005c13880b7033a07043ca8bb50ade2eac05180d1042601da051c0170ade2eac29b819d031207043ca8bb50aee2eb40518bb122fa077a051cfd106d20a0203ec045002e09c40ce81eb00fa15bc0518baa80fb064c00b8271016e07043ca8bb50e1e161c0f58f850372083c05e8b8f02ba413436c8102808b09c405b85bf033a07ac53f807d1516052c003810514f607340ac87750e561b641928373070a299440a88411e260114541414b94fe16fc387818906ce427c45583d10a6e15bc36c881b15063dd433b8f970501041605e82d280fb09c453f85bf033a03cc2c381eb113615a472086e30e56427c4358a7b000e19a475e81931dd2028c0b185210e9606e41078a8307ce1a640a5807d0a82006c54340fd84e2037c3c3817114fe2a4c0828a0d151603f4720417181be005c0b88a0d176905c6825819c81bf037c0b88255156e0996000827084ab037c9708ab682e329fc06fc017040a2a4c52f80df07d603440c780170f061c3c1bf8a8f02e22a2a06fc78107d6034405b818f002e06741328a65034209541b38007077e238406f815d1c1e09dc3fa40df920a037a132c781033a0fac06880b7031e0b9c1b98255802e1e0c3878a8f07ae208c789910b223239045448a8321ce2a2a102c205002e101c52f42538e12005c7458fe714f60c0454442058ed2005c52f820504062a3c3c380d11116092e00b8e41251644645458a8724e22a0a06ac0d5046505960b290ea80830594020409382ca024a124c1650b65091e0b28866821f0594087423f82ca393211ec1651f9508ee0b286f081670594059423782ca223a119c165142508be0b28e76845b059482f422782ca3be2111c1651e4d08860b2887680470594011421d8c1a47ba00dc1650035085e3bd86ae841b48545dd41fb8e1e410a0fbc5870e45079e8648ed3063604620f1c27f00bd077e077864483bb15c41ba910c83b3390479a817483871c6c10e8221077e066c1b241b1a15e04fa0d6cb21027d06ae30390e0833b06745a541a59036208c0838f13260a07ca0cec01714e5065e0b2821f210905ce2b8817f06de491c0d540c788e6031c34e86ab01ba334a0b4c6c3027d05964bd80171211058687d813e82b316fc9834157809205940148f7503061e5c3fc82c506a20d2c3828304824715a42dd85f110ea20944348edb1eea048a0aac72706de0bf41628fda80af07343d8848b252a3ddc1618056827f0584534412383061c241b78f0323ce0d4207ec35510d103ee44591188147064c0518ee881e725dc00b8904815b02b459040e98ffa2c82062c66918ba03cc23c80e0818707048068e6a811b1bbc132408b95263bfc52f40899422065c71f40838312)) (q (ReplayFast.packedGroup 6 0x1fc036812b006e08640438e3b25b238aa043c01b00fe01b40958169006e3a84141829d0432384435882c71bea377c0fa8093001d02163c1800e80ff006c151407b8272368203ccea11f8207840de406f85a238ea036c01b1b41019e1648e3a80c305246d040578036096c1398df525ae38e2028c2c71be900e63a480390d3a005c543404d83d6037a021c01b00a237fa01fc271000229fa019c60d0c321a9c042400d80360bac0198285001900ce2b187ac80334c0c2d58fe2802738746938e191bea322c0558029009a00fa006c32b02ee0672004c77723710016002800d04561e0400990f5001200640fa808a8033086c11980570085004e10d80050e1e0ef40eb865f0cc23bf410083390d22154c020400d827e001400c800d0d221a1435f8efd006605840368143032a06ea006c019000a004c77e80f30066003403780f900d9003600681ba80671e0c3c080f3000a3bf40db803300c2050c033406f800a004c00c878100de01e40a4809480f30a3c3bd865904661b1c0a7819880df19ac2f786c702c21dec0a1806e80270064002821f0bfe285487a801300160ef4330813301360c3c03c40198f02001403d80e9013e183c78b821d01661b14146807f010e03e404d40098f0208ac00290f50032025c10d827701360024355816881373ed41df819b0441025e87a80050ef60912045c033227207a407c808b043608ac04ac77b0465022e002806d051604a40d8406d800a04b40d587810f120582019c1c30f020efc7ff819b046605740a990c9016a07fc07c91630d8a0c741158033027d01867ff830903360efc0e2870f04860574108824700c2025400c809721ea053c09b808b0402168c036409780f602ca04ac19b077e01840e281531ff6152439f8223026e08dc24440939fda445a048c2c919e1022e0af8160810b086c10f81ac81071e2c2b181f680fb098c136825718f501ee3488685035901e611b828e80df43240b2822e80db183c34286c508ca1d9a034c2751c39019e3558160805715c4015923a8047117c26c80ef004607cc877854524950186043810f046500de65d813e802b398400a8126806743ec09680ac804b01140804023820e21a43ef884721da14d47dd4021885600cc313847f0745007e2f391bc8037003c3c081668033003c3bd801f0046008403580570036393c0378019036e3bf401b87770ee600040128e91062e0c741218085013613c403340259ffe01a470d40218042059a011c84521ea3dc4450806d0ab219848ac8166803f003c3bd87770436001400f88450d2243d445086610aa60ce439180250c9e08ea00fc005001e1dec10d803700c201bc115823300f21a1402b801f0d8e193c32b86590046393c09b829080f3086c007877b000a01bc1158233027e43fc0a180779c5637fc1578e0e80df003c3bd803700c2086c175806f003605a4727875b012606aa037c00f0f02015a030c21b007608f4119810f029204f411a863f02d1008e11e8061004500de0788036804f127c0134069819627f4537836b14e90066034801904e101b676f88a11c9e158418d8483010901ae3c0800e80431d7c007877b003e02142ec8005004217ac0af8f3903ae01ac7278edf11420c6c2ac8119019e076a035c84503ce04ac46e4069801e1e04007877b00d203c450a80570037006c021c12b026e05a200dc0f50436035411990c9008605a409d801a80d3003c3bd80ed04e1019e10d804300ae006a00fc46509e203dc00785d90e6a05340ea801e80af18fc3c440478582380201bc0d303aa48d200fc5eb042a086c011824700861292008c0e5034a3c1a007c011003e29fc01b800f002229fc01b8bbd00ee000425b8ab6806f004453f8037148201bc0008af7156d00de022801f802229fc03b8037156e007c03781c100ae001c2d490cd008e290202bcfa31de62e3a00fc07700222ef401b8ab714fe007c25b8270803f00442f6801e806f004453f800104e2007e14f801e802301dc00b803701a2004402b806714f601ac4ff857100d217c443a8825231a04fa034c0170b7616fc0348a9080d7005c1f58a5f20d616e42dd8b1f1515019e03b806b000e00dc06880570022005c036806713fe28340918a8a80cf005c7ce8a8b0b76019a036c03701d60042035c037002217b43c38ef300af00dc00885ed0f0e00dc0088057002e3b94034ca0d1515019e00b85691c8241ec4348a5f1db6094a02bc19d002e0dd402289fe806f01dc01b8f07002e206c4118edb1e26092c2268a90806f005c03b82710f0a2a44393803700ae3b1c003405780ae09c403b80190aea1e1401b829f0e26005c54887270a22042c02289ff1b16082c0cd81a100f63b2454485471e1a035c5414037802e01dc13880570f0a2a442e78067000e00dc034819d06ea27fc424832c80d3015c14f827080cf005c931836f14e62c7c4ff4037802e09c402b8067006e27fc1ba829f14e5019e00b807714f6042c52f81a10915015e138801700ae025c00b801d00ee1c9c03381010a3606740368a7b00d6001c03e806914bd01ae03580170ba2042c6e68a5f0416022c0728c97261e1ebc0be812480db0074393851b033a171400b810b1f1e0d640038a650afe1c4c09081a100f63c1c1ed8a89103a1ac481e822502b5019e03b82bb0409007e1388057003a004453f806f001e) (ReplayFast.packedGroup 6 0xe413880670ade003c001801714be17d44348107004e038c077922f151100e613880670ade003c00184d500be48b4071801b002e297c0138037820e21a4018d1bf003d009e00b800f24063cec00391af14f5006e13880670ade003c0018a7f156e49dc7eb88690312041c0038f3b235e2e3a005cf99050100263c18003807e002400180690f06007c00b806700be09c453d8a890ade437c395886910221f3c005804d00260efc2a4801580da1cb2005c6b1096616548b9813e80131e0c00f806700120b5c138856f086d002603480f90e1e000c3c1801f0e92002446c85490036002c0098587031e080c11f81b48027029c138400b81f21fcc26884cf0a9e15842aa8e930212004a004c00900161dec018400b8006007c3a4806921ea13c43bd86ab00aa04fa004c00309aa01a407c8009099e3a4c00a400980d2005c26a8009004e002c12040278ef600d2005c005027e1dec0218034801301a407c870f0006087c74982a9099a002c2a785610aaa0022001c0690e1e1e0c1de804f2086011c45085610006135402f846d1429000e1de804721a21c3c8218051009e01a400f800318f200dc099814f22c639f40d581470c9e0014013828101b6015a01bc749077a1c3c821804f0d2201448b18e7d03560a943f781470c1e002c0028235006d000e1de88a10ac21d24241813f0d5600e400140478e1e011a036c139006101a6068878304e203ec033401f8f0202da004c5e90ef6002400f819880cf0ae45d54061831215c41b78c0080bf083400b8a83151213741384059802e2a22019c5530ac6010200dc01b0065015e00d807c80ab006c03b4053803605a2028c01b0cc1013e00d8efc808f006c32f4037803600da01ec01b1c6d00ee00d8da2806b006c7074031803638a2016c01b190d009e00d8e328043006c70d4015803606a2009c01b0141000e01080150026000c3c189e1002e270c3c289c1249a230441283228043006c0108da0802b006c6d080150043000c108804d041d0056016801b0042384471a811d19a6045c678811f191636840cf8e2a8027006c0108e1100a2006c0138c8b00423844009811319e201b400180351c55004e00a80030062006c0108e11002600ec13d80508077006c0108e111c5601b401380030522024401ac01b00b203fc0b440319392005c4dd402780360084708802705863802013c01b0062009c6fa40318036004c01d80211c22000c6228c4704f2015403a91770b0a0b246788197031a1ffa013c01b05a238ac0738cf0802b009c00d8031002a33c2018c01b04a200c4645802700ae3842018c01300621ac400180a904a2014c01d8099056e40f485d40318026009c00d800304a200ec8c38053013216146228c471c2205a40cb818d0ffe37d412c8e1c804f0944013402d89aa06ba009c01b005a3844009801b0cfa3682016c01b05ae00dc0098051003638ac02c8da08027006c6788013002b0b24708401380360054645801319e200d413e8046802b006c0098cf11bba000c17880dd04a211cc0188015009e38e471886290c9210c497a802c8063006c67886b1000638d491681150962277c00b89bc8043000c1764015803609fc0234013803633c46ee803702c2004c00a801b000649b40234015803600dc001801504a20bba00ac01b002a38c471c86491bba18a46698021191610c40c54021803600dc00187210041009e00182ee8043006c02340158036377471c8cd3006e387400a8c8b1a4e09ac01883290346054496040158036000c01e844722f2011a009c01b043e33c466986b1000638d408884b10026322c0138e39004238c401e8e1d04d60b446fa827d002a272a013c01b0026322c67884eb008d004e00d8cf11c6a12c466986b1002638e4013801b19e2334c71a8111000638c4253811b08fe39844f440278c6e006c6788c45188e0b440f18df4802718a4324826d0866062a001c01b000633c4013806719a6004c6ee805f1c7218a40348061191601b40a78e3508664a7c3d3885f00de44ec71d406f8036004c013806d029e019c0b08079049d01a600d805f1c72004c6ee802704da01a202fc01b002637740378c8b00be09a470e405f8036017c013800300ce004c0378c8b0c6e38c43108cd31bba00c4678807b085a11fc895929e80df006c0018cf1004e13ac6fa806f0036017c10b8e2a80bf006c033801302c2009c6228c4703c637d402f8e3b00f208c202fc01b00060b4467840138036349c02f8027002609dc1404013803637d40308c8b0006017c678810b1c3a068c00982cb05a2380471d8e2b073643d2030c01b00c2009a02fc01b004e017c034c0611915017e00d802700be38042568df504be387202fc01b00d238e40018cf104a2017c1658df480bf006c31c8c45188e017a034c01b00d101ee1508e3480cf006c0f88026808f0b446fa40278036000c6788e1100ce006c0138df51c22011c0b4917100f31dec71540478036000c67887ef008d009e00d800319e20b147084003803601ec00d806d0256334c03c8131094e01fc01b8e11003638d4718847f191610b40858c45188e2f0c5d68455002e0b6c16f82610006009c6fa4079803601b4098812b00fe05a401b8e11188a311c043808b1c760b1c6fa82611c5607d46ef903d08323dcc2a980788117006c03f806d025621140b440878036))) (q (q (ReplayFast.packedGroup 5 0x41c8be8326805729fc007878304e207042b490cd000e0eec0178b8e804b009400dc003053202dc2e4801b002e241c481817f016e003c3c1827121a621a4083809d14f600c419081ef247a06fc0e481cb030a001c015836f02e60184014804902ae05e2018c00f0f0609c40ee819c803729fc0078e6b020e21a43c180310ae209c2009c0d9156d000e00787830005001602c8bb0800711cc0028a7f00660d4c009800514fe00fc55b81c1000609c4079800f1c8215a4434810700d602dc508819d0072160a009c005171e001453f803f156e000c138847300261614047857706a63904434810716060602009ca7f007e2adc0e082710202125c392819d03da0072002c00304e2003c00b801b000a29ec3c080b70e56037c08080130ae248ec0fe88750db2209446d86810501001613880170036297c0079033020215c40eb8741077a000c3c08577006221fc05b8a8b10d621d43348825200206740c280050016001a00dc003003615dc00e401b802e006c53d827100063904434886d020e3ccc01b8007001e03cc01c819d008a05d4080403987763b5c0c28ef700ba092201bc0170312480c0718e630075006e00b803300362a2a019c5770005006e13880170006390443481071e76038c73190d8800700cc00382710036003c001801714be019c2b78037006221a4083803914f600f4545804302022c04022404383b206440ce403d802e03cc00783fd017a0234080822d02fe00ee9298a88806309c4018800e8073003c001801b002e297c13880670ade204400f81cd07fe1cac9148387055e04fa01bc033000e09c400d800f0006005c52f804300ce15bc01c8781235e17d405b8a7b10d20ffc39581cd10220b5c914803b007a0e1c34c8145052a014a019c2710036003c001801714be010c033856f01e60624449803309e211947cc8281006e06fc2c68597039a17c453d88690e82041c05c92031516038c266854f0aaa109405b889b033a48b4020c70f0d7e1b041138040806f09c4007803710a500ce138800f0006005c52f80670ade2a2402f85f510d2041c3e788530b2a12ca00dc27100ce15bc007800314fe2adc93b8869020e160c00d8a7f04e2019c2b7800f00062adc93b88690f9e010c0198bb1041a485a019ca7f04e249dc4358c5d038203cc00786bf0d82011c5c783bb0f0202dc0268ed7060e089c0198808809b067402288610201011e138927710d2041c04e802f868e09c493b886b1d7a317443488110382003c3c080b71ea6394c01780890db20bcc0bd819c8037003c0018ab7008e006a021c00f00061ac40218ab700361ac4023c0e301de48bc5d840438d62) (ReplayFast.packedGroup 4 0x3c3c1800701be040400980b704e248ec43487cf00060a64007800b077e000407180f9000a117c26c82290d620052000c0070026066c00783bf01be040405b8271247621a438780010012000c14c85c91dbe0064100854914f600140df86b10e560792005c00701be0404009803f016e02041384007804a006c08080b700060a64007800b14fe003458080071c921f6c1cb813e801b002c53f800f0f0609c400d8101004600940018299016e17245c7800d003a142c720856910d221ac915891518ba11ec850400d801e1c3c038837f0df619dc047800d050200b401a826f0041002e00d8101004a002c031801c8017005c007878304e202dc00182991c8221d4412806514f600bc007801b0202161c011802501e62c040fd80070082002a011c025003604040018299016e172400787790ef61e0c0158271002e240c4838031003a39042b4886910d621b408388351072009c0718023000a465403384e3205615041f486d90dbe1b6c0fb865d086a10f42079115081a00a42ca81c90396216c34d84848063003c3c1827100060a640388b1f093a0dfc37d83fb011e167c2b08083088a132c017c023000900ae53f81c1001e1dec3bc810100060a643c18271005600740389107163e12741bf86fb07f6023c003859f0ac2020c22288530996)) (q (ReplayFast.packedGroup 2 0x2141388013016e0044000400394fe0214001808504ca021400081010026012c1384003808a001406f800f04e2000408581eb041e016c00e8e4110d2041c0018b8f0fb20292002c0df03d6003c13880170f020114000810b041e02dc02d801d1c8221a4083800300ca29ea001cb0100e50006068800f0f02) (ReplayFast.packedGroup 0 0x214138800503d6037c08085710002003c00182e1086e007a002c00300d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28935 : (runProg 6 (evenMask 217) (s28935,get4 s28935 0) p28935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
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
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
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
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h31 h56 h64 h74 h78 h86 h87 h92 h96 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28935 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3569,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z776,(R Z4922 u86 86),Z776,Z776⟩,⟨Z1779,(R Z6068 u30 30),Z1779,Z1779⟩,⟨(R u49 Z2495 49),(R Z7601 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z175,Z3794,Z175,Z175⟩,⟨Z1025,(R (R Z5155 u78 78) u96 96),Z1025,Z1025⟩,⟨Z1959,Z6823,Z1959,Z1959⟩,(R u49 Z2694 49)⟩,⟨⟨Z348,(R Z4172 u78 78),Z348,Z348⟩,⟨Z1276,(R Z5438 u86 86),Z1276,Z1276⟩,⟨(R Z2096 u120 120),(R (R Z7177 u16 16) u74 74),(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z2999⟩,⟨⟨(R u43 Z521 43),Z4616,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1487 u30 30) u31 31),Z5693,(R (R Z1487 u30 30) u31 31),(R (R Z1487 u30 30) u31 31)⟩,⟨(R u107 Z2275 107),(R (R Z7344 u16 16) u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3617,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4979,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1828 107),(R (R Z6261 u16 16) u31 31),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2522,(R (R Z7739 u30 30) u92 92),Z2522,Z2522⟩⟩,⟨⟨(R u1 Z200 1),Z3854,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1089 u86 86) u87 87),Z5240,(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1989,(R Z6918 u16 16),Z1989,Z1989⟩,Z2759⟩,⟨⟨(R Z375 u16 16),(R (R Z4237 u56 56) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1307,(R Z5494 u86 86),Z1307,Z1307⟩,⟨Z2176,(R (R Z7251 u74 74) u92 92),Z2176,Z2176⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨Z568,Z4708,Z568,Z568⟩,⟨Z1513,(R (R Z5748 u56 56) u120 120),Z1513,Z1513⟩,⟨(R u109 Z2316 109),(R (R Z7366 u16 16) u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3680,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z960,(R (R (R Z5017 u56 56) u96 96) u120 120),Z960,Z960⟩,⟨Z1867,(R Z6578 u30 30),Z1867,Z1867⟩,(R u113 Z2556 113)⟩,⟨⟨Z258,Z3886,Z258,Z258⟩,⟨(R u23 Z1151 23),(R (R Z5288 u56 56) u120 120),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2029,Z6959,Z2029,Z2029⟩,Z2830⟩,⟨⟨Z392,Z4447,Z392,Z392⟩,⟨(R (R Z1356 u74 74) u92 92),(R (R Z5604 u56 56) u120 120),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u43 Z2221 43),(R Z7303 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u45 Z622 45),(R Z4766 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z5788 u96 96),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u45 Z2333 45),Z7406,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3420⟩⟩,⟨⟨⟨Z139,Z3737,Z139,Z139⟩,⟨Z998,(R Z5071 u78 78),Z998,Z998⟩,⟨(R u45 Z1904 45),(R Z6765 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R (R Z2650 u56 56) u60 60)⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4056,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u23 Z1209 23),(R Z5374 u96 96),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2058,(R Z7056 u16 16),Z2058,Z2058⟩,Z2964⟩,⟨⟨(R u65 Z449 65),(R (R Z4500 u56 56) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1410 u92 92),(R (R Z5648 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2239 107),(R (R Z7324 u16 16) u31 31),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 Z3200 128)⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4864 u56 56) u96 96) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5843 u56 56) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7464 u31 31),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z821,Z4946,Z821,Z821⟩,⟨Z1784,(R Z6136 u30 30),Z1784,Z1784⟩,⟨(R u113 Z2507 113),(R (R Z7643 u30 30) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z181,Z3810,Z181,Z181⟩,⟨Z1034,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1034,Z1034⟩,⟨Z1967,(R Z6850 u30 30),Z1967,Z1967⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z352 u87 87),(R (R (R Z4176 u56 56) u78 78) u120 120),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1283,(R Z5447 u86 86),Z1283,Z1283⟩,⟨(R Z2101 u120 120),(R (R Z7182 u16 16) u74 74),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u43 Z531 43),(R (R Z4660 u56 56) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1492 u31 31),(R (R Z5703 u56 56) u120 120),(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨(R u45 Z2299 45),(R Z7349 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z907,Z4985,Z907,Z907⟩,⟨Z1841,(R Z6316 u30 30),Z1841,Z1841⟩,⟨(R u49 Z2526 49),(R (R Z7770 u30 30) u31 31),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3873,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1094 u87 87),Z5252,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1993,(R (R Z6922 u16 16) u92 92),Z1993,Z1993⟩,(R (R Z2782 u86 86) u120 120)⟩,⟨⟨Z380,Z4246,Z380,Z380⟩,⟨Z1321,(R (R (R Z5504 u56 56) u86 86) u120 120),Z1321,Z1321⟩,⟨Z2202,(R (R Z7263 u30 30) u74 74),Z2202,Z2202⟩,(R u45 Z3113 45)⟩,⟨⟨(R Z588 u16 16),(R (R Z4717 u56 56) u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1517,(R Z5755 u96 96),Z1517,Z1517⟩,⟨(R u109 Z2321 109),(R (R Z7373 u16 16) u31 31),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3690,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z984 u87 87),(R (R Z5025 u56 56) u120 120),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1877,(R Z6608 u31 31),Z1877,Z1877⟩,(R u49 Z2576 49)⟩,⟨⟨Z265,(R Z3980 u78 78),Z265,Z265⟩,⟨(R u23 Z1158 23),(R (R Z5303 u56 56) u120 120),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2041,(R Z6973 u30 30),Z2041,Z2041⟩,(R (R Z2837 u87 87) u120 120)⟩,⟨⟨Z396,Z4468,Z396,Z396⟩,⟨Z1362,(R Z5612 u96 96),Z1362,Z1362⟩,⟨(R u43 Z2225 43),(R Z7309 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3158⟩,⟨⟨(R u45 Z631 45),(R Z4789 u96 96),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1623 u87 87) u96 96),Z5809,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u45 Z2337 45),Z7419,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3437⟩⟩,⟨⟨⟨Z152,Z3758,Z152,Z152⟩,⟨Z1003,(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120),Z1003,Z1003⟩,⟨(R u109 Z1925 109),(R (R Z6769 u16 16) u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R Z2654 u56 56) u60 60)⟩,⟨⟨(R u23 Z310 23),(R (R Z4105 u56 56) u120 120),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R (R (R Z1248 u86 86) u87 87) u96 96),(R (R Z5399 u56 56) u120 120),(R (R (R Z1248 u86 86) u87 87) u96 96),(R (R (R Z1248 u86 86) u87 87) u96 96)⟩,⟨Z2067,(R Z7098 u30 30),Z2067,Z2067⟩,Z2971⟩,⟨⟨Z471,Z4536,Z471,Z471⟩,⟨Z1415,(R (R Z5659 u56 56) u120 120),Z1415,Z1415⟩,⟨(R u43 Z2243 43),(R Z7328 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3211⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4876,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1742,Z5855,Z1742,Z1742⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7504 u31 31),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z829 u78 78) u96 96),(R Z4955 u86 86),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u43 Z1801 43),(R Z6233 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2512 113),(R Z7656 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z186,Z3823,Z186,Z186⟩,⟨(R Z1040 u92 92),(R (R (R Z5188 u56 56) u78 78) u120 120),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1979,Z6869,Z1979,Z1979⟩,(R u113 Z2720 113)⟩,⟨⟨Z357,Z4204,Z357,Z357⟩,⟨Z1292,(R Z5458 u86 86),Z1292,Z1292⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7193 u30 30) u74 74),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u107 Z547 107),(R (R Z4680 u56 56) u120 120),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1496,(R Z5716 u96 96),Z1496,Z1496⟩,⟨(R u45 Z2308 45),(R (R Z7357 u16 16) u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z930 u86 86),Z4993,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1853,(R Z6460 u30 30),Z1853,Z1853⟩,⟨(R u49 Z2530 49),(R Z7778 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3878,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1101,(R (R Z5264 u56 56) u120 120),Z1101,Z1101⟩,⟨Z2006,(R Z6927 u16 16),Z2006,Z2006⟩,Z2787⟩,⟨⟨Z384,(R (R Z4300 u56 56) u120 120),Z384,Z384⟩,⟨(R Z1330 u30 30),Z5590,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R Z2206 u74 74),(R Z7294 u16 16),(R Z2206 u74 74),(R Z2206 u74 74)⟩,(R u45 Z3121 45)⟩,⟨⟨Z609,Z4732,Z609,Z609⟩,⟨(R (R Z1568 u78 78) u96 96),(R (R (R Z5770 u56 56) u96 96) u120 120),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u109 Z2325 109),(R Z7381 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3712,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z989,Z5042,Z989,Z989⟩,⟨Z1884,Z6725,Z1884,Z1884⟩,(R u113 Z2603 113)⟩,⟨⟨Z273,(R Z4012 u96 96),Z273,Z273⟩,⟨(R u23 Z1167 23),(R Z5321 u86 86),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2047,(R (R Z7001 u30 30) u31 31),Z2047,Z2047⟩,(R u113 Z2928 113)⟩,⟨⟨Z400,Z4484,Z400,Z400⟩,⟨(R Z1385 u31 31),(R (R Z5628 u56 56) u120 120),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u107 Z2229 107),(R Z7314 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u45 Z638 45),(R Z4828 u96 96),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R Z5824 u56 56) u120 120),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u109 Z2357 109),Z7429,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3454⟩⟩,⟨⟨⟨Z162,Z3762,Z162,Z162⟩,⟨Z1007,(R Z5122 u78 78),Z1007,Z1007⟩,⟨Z1939,(R Z6774 u16 16),Z1939,Z1939⟩,Z2670⟩,⟨⟨Z328,Z4116,Z328,Z328⟩,⟨(R (R (R Z1253 u86 86) u96 96) u120 120),Z5410,(R (R (R Z1253 u86 86) u96 96) u120 120),(R (R (R Z1253 u86 86) u96 96) u120 120)⟩,⟨Z2079,(R Z7141 u30 30),Z2079,Z2079⟩,(R u124 Z2976 124)⟩,⟨⟨Z477,(R Z4556 u96 96),Z477,Z477⟩,⟨Z1421,(R Z5666 u96 96),Z1421,Z1421⟩,⟨(R u43 Z2249 43),(R (R Z7334 u16 16) u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3237 u31 31)⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (R Z4890 u56 56) u120 120),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1755,(R (R Z5864 u56 56) u120 120),Z1755,Z1755⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7528 u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4960 u86 86),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1815 107),(R Z6242 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2517 113),(R Z7701 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z190,Z3845,Z190,Z190⟩,⟨(R u23 Z1045 23),Z5206,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1985,(R (R Z6901 u16 16) u74 74),Z1985,Z1985⟩,Z2734⟩,⟨⟨Z365,Z4220,Z365,Z365⟩,⟨Z1302,(R Z5473 u86 86),Z1302,Z1302⟩,⟨Z2155,(R (R Z7230 u31 31) u74 74),Z2155,Z2155⟩,(R u107 Z3042 107)⟩,⟨⟨(R u107 Z556 107),(R (R Z4694 u56 56) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1501,(R (R Z5739 u56 56) u120 120),Z1501,Z1501⟩,⟨(R u45 Z2312 45),(R (R (R Z7362 u16 16) u30 30) u31 31),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3654,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z934 u86 86),Z5006,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1861,(R (R Z6536 u30 30) u92 92),Z1861,Z1861⟩,⟨(R u113 Z2552 113),(R Z7787 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z244,Z3882,Z244,Z244⟩,⟨Z1108,(R Z5275 u96 96),Z1108,Z1108⟩,⟨Z2021,Z6934,Z2021,Z2021⟩,(R u23 Z2806 23)⟩,⟨⟨Z388,Z4424,Z388,Z388⟩,⟨Z1342,Z5596,Z1342,Z1342⟩,⟨(R u43 Z2214 43),(R (R Z7299 u16 16) u31 31),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u109 Z3139 109)⟩,⟨⟨(R (R Z615 u74 74) u92 92),Z4749,(R (R Z615 u74 74) u92 92),(R (R Z615 u74 74) u92 92)⟩,⟨Z1610,(R Z5778 u96 96),Z1610,Z1610⟩,⟨Z2329,(R Z7393 u16 16),Z2329,Z2329⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z994,Z5049,Z994,Z994⟩,⟨Z1888,(R (R Z6748 u16 16) u74 74),Z1888,Z1888⟩,(R u113 Z2614 113)⟩,⟨⟨(R Z295 u78 78),(R (R Z4036 u56 56) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1202 23),Z5358,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2051,Z7023,Z2051,Z2051⟩,Z2946⟩,⟨⟨(R u1 Z414 1),Z4496,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,Z5641,Z1404,Z1404⟩,⟨(R u107 Z2234 107),(R Z7320 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3193⟩,⟨⟨(R u109 Z663 109),(R (R Z4855 u56 56) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1678,(R (R Z5834 u56 56) u120 120),Z1678,Z1678⟩,⟨(R u109 Z2363 109),(R (R Z7453 u30 30) u31 31),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3460⟩⟩,⟨⟨⟨Z166,Z3769,Z166,Z166⟩,⟨Z1018,(R (R Z5138 u78 78) u96 96),Z1018,Z1018⟩,⟨Z1950,Z6787,Z1950,Z1950⟩,(R u49 Z2682 49)⟩,⟨⟨Z335,(R Z4144 u78 78),Z335,Z335⟩,⟨Z1266,(R Z5432 u86 86),Z1266,Z1266⟩,⟨Z2086,(R (R Z7173 u16 16) u74 74),Z2086,Z2086⟩,(R u124 Z2987 124)⟩,⟨⟨Z484,(R (R (R Z4575 u56 56) u96 96) u120 120),Z484,Z484⟩,⟨(R Z1437 u60 60),(R (R Z5676 u56 56) u120 120),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7339 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u128 Z3244 128)⟩,⟨⟨Z772,(R Z4908 u78 78),Z772,Z772⟩,⟨Z1770,(R Z5965 u16 16),Z1770,Z1770⟩,⟨(R u128 Z2477 128),(R Z7570 u31 31),(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3570,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z808,(R (R Z4933 u56 56) u120 120),Z808,Z808⟩,⟨Z1780,(R Z6072 u31 31),Z1780,Z1780⟩,⟨(R u49 Z2496 49),(R Z7602 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z176,Z3797,Z176,Z176⟩,⟨Z1027,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1027,Z1027⟩,⟨Z1962,Z6833,Z1962,Z1962⟩,(R u49 Z2700 49)⟩,⟨⟨(R Z349 u87 87),(R (R (R Z4173 u56 56) u78 78) u120 120),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1278,(R (R (R Z5439 u56 56) u86 86) u120 120),Z1278,Z1278⟩,⟨(R Z2098 u120 120),(R (R (R Z7178 u16 16) u74 74) u92 92),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u43 Z522 43),Z4620,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1488 u30 30) u31 31),(R (R Z5694 u56 56) u120 120),(R (R Z1488 u30 30) u31 31),(R (R Z1488 u30 30) u31 31)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7346 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z883,Z4980,Z883,Z883⟩,⟨Z1833,(R (R Z6264 u16 16) u31 31),Z1833,Z1833⟩,⟨(R u49 Z2523 49),(R (R Z7742 u31 31) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3861,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1090 u86 86) u87 87),Z5241,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1990,(R Z6919 u16 16),Z1990,Z1990⟩,Z2768⟩,⟨⟨(R Z377 u16 16),(R (R Z4238 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1310,(R (R (R Z5495 u56 56) u86 86) u120 120),Z1310,Z1310⟩,⟨Z2177,(R (R (R Z7257 u30 30) u31 31) u74 74),Z2177,Z2177⟩,(R u124 (R Z3102 u92 92) 124)⟩,⟨⟨Z579,(R (R Z4713 u56 56) u120 120),Z579,Z579⟩,⟨Z1514,(R (R Z5749 u56 56) u120 120),Z1514,Z1514⟩,⟨(R u109 Z2317 109),(R (R Z7367 u16 16) u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3682,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z970,(R Z5019 u96 96),Z970,Z970⟩,⟨Z1870,(R Z6585 u30 30),Z1870,Z1870⟩,(R u113 Z2557 113)⟩,⟨⟨Z261,Z3906,Z261,Z261⟩,⟨(R u23 Z1152 23),(R (R Z5294 u56 56) u120 120),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2032,(R Z6962 u30 30),Z2032,Z2032⟩,(R Z2834 u120 120)⟩,⟨⟨Z393,Z4452,Z393,Z393⟩,⟨(R (R Z1357 u74 74) u92 92),(R Z5608 u96 96),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u43 Z2222 43),(R Z7304 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u45 Z625 45),(R Z4767 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1620 u87 87) u96 96),(R (R Z5792 u56 56) u120 120),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u45 Z2334 45),Z7411,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3432⟩⟩,⟨⟨⟨Z141,Z3739,Z141,Z141⟩,⟨Z999,(R (R Z5078 u78 78) u96 96),Z999,Z999⟩,⟨Z1913,(R Z6766 u16 16),Z1913,Z1913⟩,(R Z2651 u56 56)⟩,⟨⟨Z300,Z4076,Z300,Z300⟩,⟨Z1212,(R (R (R Z5378 u56 56) u96 96) u120 120),Z1212,Z1212⟩,⟨Z2060,(R (R Z7059 u16 16) u30 30),Z2060,Z2060⟩,Z2965⟩,⟨⟨(R Z455 u74 74),Z4508,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1411 u92 92),(R (R Z5649 u56 56) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2240 107),(R Z7325 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3202⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4866 u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5848 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7492 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R Z4948 u56 56) u120 120),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u43 Z1789 43),(R Z6140 u31 31),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2508 113),(R (R Z7644 u31 31) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z182,Z3813,Z182,Z182⟩,⟨(R Z1036 u92 92),(R (R (R Z5179 u56 56) u78 78) u120 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1968,(R Z6852 u30 30),Z1968,Z1968⟩,(R u113 Z2714 113)⟩,⟨⟨Z353,(R Z4184 u78 78),Z353,Z353⟩,⟨Z1284,(R (R (R Z5450 u56 56) u86 86) u120 120),Z1284,Z1284⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7183 u16 16) u74 74),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u43 Z3019 43)⟩,⟨⟨(R u43 Z532 43),Z4676,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1493,(R (R Z5704 u56 56) u120 120),Z1493,Z1493⟩,⟨(R u45 Z2300 45),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z923,Z4986,Z923,Z923⟩,⟨Z1849,Z6450,Z1849,Z1849⟩,⟨(R u49 Z2527 49),(R (R Z7772 u30 30) u31 31),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3874,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1096,(R (R Z5254 u56 56) u120 120),Z1096,Z1096⟩,⟨Z1994,(R (R Z6923 u16 16) u30 30),Z1994,Z1994⟩,(R (R Z2784 u86 86) u120 120)⟩,⟨⟨Z381,Z4248,Z381,Z381⟩,⟨Z1322,(R (R (R Z5505 u56 56) u86 86) u120 120),Z1322,Z1322⟩,⟨(R Z2203 u74 74),(R (R Z7266 u31 31) u74 74),(R Z2203 u74 74),(R Z2203 u74 74)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z590 u16 16),(R (R Z4718 u56 56) u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1518,(R (R (R Z5757 u56 56) u96 96) u120 120),Z1518,Z1518⟩,⟨(R u109 Z2322 109),(R Z7377 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3707,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z985 u87 87),(R (R Z5032 u56 56) u120 120),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1879,(R Z6616 u31 31),Z1879,Z1879⟩,(R u49 Z2579 49)⟩,⟨⟨Z267,Z3984,Z267,Z267⟩,⟨(R u23 Z1160 23),(R (R Z5308 u56 56) u120 120),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2043,Z6976,Z2043,Z2043⟩,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨Z397,(R Z4474 u96 96),Z397,Z397⟩,⟨(R Z1381 u31 31),(R (R (R Z5613 u56 56) u96 96) u120 120),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u107 Z2226 107),(R (R Z7310 u16 16) u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u45 Z633 45),Z4792,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1624 u87 87),(R (R Z5812 u56 56) u120 120),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u45 Z2338 45),(R Z7424 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3439⟩⟩,⟨⟨⟨Z158,Z3759,Z158,Z158⟩,⟨Z1004,(R Z5115 u78 78),Z1004,Z1004⟩,⟨(R u109 Z1930 109),(R (R Z6770 u16 16) u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u124 Z2663 124)⟩,⟨⟨Z315,(R (R Z4106 u56 56) u120 120),Z315,Z315⟩,⟨(R (R (R (R Z1249 u86 86) u87 87) u96 96) u120 120),Z5403,(R (R (R (R Z1249 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1249 u86 86) u87 87) u96 96) u120 120)⟩,⟨(R Z2072 u56 56),(R Z7109 u30 30),(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R Z2972 u60 60)⟩,⟨⟨Z472,(R (R Z4537 u56 56) u120 120),Z472,Z472⟩,⟨Z1416,Z5661,Z1416,Z1416⟩,⟨(R u43 Z2244 43),(R Z7330 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨Z724,Z4878,Z724,Z724⟩,⟨Z1748,Z5856,Z1748,Z1748⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7507,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4957 u86 86),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1802 43),(R Z6234 u16 16),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2513 113),(R Z7657 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z187,Z3830,Z187,Z187⟩,⟨(R Z1041 u92 92),(R (R (R Z5189 u56 56) u78 78) u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1981,Z6870,Z1981,Z1981⟩,(R u113 Z2725 113)⟩,⟨⟨Z359,Z4206,Z359,Z359⟩,⟨Z1293,(R Z5459 u86 86),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7206 u30 30) u74 74),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R u107 Z548 107),Z4688,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1497,(R (R Z5721 u56 56) u120 120),Z1497,Z1497⟩,⟨(R u45 Z2309 45),(R (R Z7358 u16 16) u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z931 u86 86),Z4996,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1856,(R Z6462 u31 31),Z1856,Z1856⟩,⟨(R u49 Z2531 49),(R Z7782 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1102,(R Z5270 u96 96),Z1102,Z1102⟩,⟨Z2017,(R Z6928 u16 16),Z2017,Z2017⟩,(R u23 Z2802 23)⟩,⟨⟨Z385,(R Z4318 u86 86),Z385,Z385⟩,⟨(R Z1333 u30 30),Z5591,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2210 43),(R Z7295 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u45 Z3125 45)⟩,⟨⟨(R (R Z612 u74 74) u92 92),Z4738,(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u96 96),(R Z5772 u96 96),(R (R (R Z1569 u78 78) u86 86) u96 96),(R (R (R Z1569 u78 78) u86 86) u96 96)⟩,⟨(R u109 Z2326 109),(R Z7386 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3713,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z990,(R (R Z5043 u56 56) u120 120),Z990,Z990⟩,⟨Z1885,Z6727,Z1885,Z1885⟩,(R u113 Z2604 113)⟩,⟨⟨Z277,Z4032,Z277,Z277⟩,⟨(R (R u23 Z1172 23) u31 31),(R (R (R Z5323 u56 56) u86 86) u120 120),(R (R u23 Z1172 23) u31 31),(R (R u23 Z1172 23) u31 31)⟩,⟨Z2048,(R Z7005 u30 30),Z2048,Z2048⟩,(R u113 Z2934 113)⟩,⟨⟨Z402,Z4489,Z402,Z402⟩,⟨Z1397,Z5632,Z1397,Z1397⟩,⟨(R u107 Z2230 107),(R Z7315 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u109 Z657 109),(R (R Z4834 u56 56) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R Z5828 u56 56) u120 120),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u109 Z2358 109),Z7430,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3455⟩⟩,⟨⟨⟨Z163,Z3763,Z163,Z163⟩,⟨Z1008,(R (R (R Z5123 u56 56) u78 78) u120 120),Z1008,Z1008⟩,⟨Z1943,(R Z6775 u16 16),Z1943,Z1943⟩,(R u124 Z2674 124)⟩,⟨⟨Z330,Z4120,Z330,Z330⟩,⟨Z1254,(R (R Z5413 u56 56) u120 120),Z1254,Z1254⟩,⟨Z2080,(R Z7142 u30 30),Z2080,Z2080⟩,(R u124 Z2984 124)⟩,⟨⟨Z478,(R Z4568 u96 96),Z478,Z478⟩,⟨Z1424,(R (R (R Z5668 u56 56) u96 96) u120 120),Z1424,Z1424⟩,⟨(R u43 Z2251 43),(R Z7336 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u128 Z3239 128)⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R (R Z4894 u56 56) u120 120),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1756,(R (R Z5865 u56 56) u120 120),Z1756,Z1756⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7531 u30 30) u31 31),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4961 u86 86),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1818 107),(R Z6244 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2518 113),(R (R (R Z7733 u30 30) u31 31) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z192,Z3847,Z192,Z192⟩,⟨(R u23 Z1056 23),(R Z5213 u86 86),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1986,(R (R Z6908 u30 30) u74 74),Z1986,Z1986⟩,Z2742⟩,⟨⟨Z366,Z4224,Z366,Z366⟩,⟨Z1304,(R Z5476 u86 86),Z1304,Z1304⟩,⟨Z2170,(R (R Z7239 u30 30) u74 74),Z2170,Z2170⟩,(R u107 Z3044 107)⟩,⟨⟨(R u107 Z557 107),(R (R Z4695 u56 56) u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1503,Z5742,Z1503,Z1503⟩,⟨(R u109 Z2313 109),(R (R Z7363 u16 16) u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z941 23),(R (R Z5008 u56 56) u120 120),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1862,(R (R Z6538 u31 31) u92 92),Z1862,Z1862⟩,⟨(R u113 Z2553 113),(R Z7791 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z247,Z3883,Z247,Z247⟩,⟨Z1111,(R Z5276 u96 96),Z1111,Z1111⟩,⟨Z2022,(R Z6937 u30 30),Z2022,Z2022⟩,(R u23 Z2807 23)⟩,⟨⟨Z389,(R Z4430 u96 96),Z389,Z389⟩,⟨Z1351,Z5597,Z1351,Z1351⟩,⟨(R u43 Z2216 43),(R Z7300 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u109 Z3141 109)⟩,⟨⟨(R Z616 u92 92),(R Z4752 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1611,(R (R (R Z5779 u56 56) u96 96) u120 120),Z1611,Z1611⟩,⟨(R u45 Z2330 45),Z7399,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3721,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z995,(R (R Z5052 u56 56) u120 120),Z995,Z995⟩,⟨Z1889,(R (R Z6756 u31 31) u74 74),Z1889,Z1889⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z296 u86 86),Z4044,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u23 Z1203 23),(R (R Z5359 u56 56) u120 120),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2053,(R Z7053 u16 16),Z2053,Z2053⟩,Z2952⟩,⟨⟨(R u1 Z423 1),(R (R Z4497 u56 56) u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1407 u92 92),Z5642,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2236 107),(R Z7321 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u109 Z664 109),(R Z4859 u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5838,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2381 u78 78),(R Z7455 u30 30),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3462⟩⟩,⟨⟨⟨Z167,Z3773,Z167,Z167⟩,⟨Z1019,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1019,Z1019⟩,⟨Z1953,(R Z6797 u30 30),Z1953,Z1953⟩,(R u49 Z2687 49)⟩,⟨⟨Z341,(R (R Z4152 u78 78) u96 96),Z341,Z341⟩,⟨Z1267,(R (R Z5433 u86 86) u96 96),Z1267,Z1267⟩,⟨Z2088,(R (R Z7174 u16 16) u74 74),Z2088,Z2088⟩,(R u124 Z2988 124)⟩,⟨⟨Z512,(R (R (R Z4576 u56 56) u96 96) u120 120),Z512,Z512⟩,⟨(R Z1439 u60 60),(R (R Z5683 u56 56) u120 120),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u107 Z2272 107),(R Z7340 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u128 Z3246 128)⟩,⟨⟨Z773,(R Z4909 u78 78),Z773,Z773⟩,⟨Z1772,(R Z5967 u16 16),Z1772,Z1772⟩,⟨(R u128 Z2481 128),Z7574,(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z810,Z4939,Z810,Z810⟩,⟨Z1781,Z6078,Z1781,Z1781⟩,⟨(R u49 Z2505 49),(R Z7608 u31 31),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z178,Z3799,Z178,Z178⟩,⟨Z1028,(R Z5166 u78 78),Z1028,Z1028⟩,⟨Z1964,(R Z6842 u92 92),Z1964,Z1964⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z350 u87 87),(R (R (R Z4174 u56 56) u78 78) u120 120),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1279,(R Z5442 u86 86),Z1279,Z1279⟩,⟨(R Z2099 u120 120),(R (R (R Z7179 u16 16) u30 30) u74 74),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u43 Z3015 43)⟩,⟨⟨(R u43 Z525 43),Z4632,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1489 u30 30) u31 31),Z5696,(R (R Z1489 u30 30) u31 31),(R (R Z1489 u30 30) u31 31)⟩,⟨(R u107 Z2277 107),(R Z7347 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨⟨Z35,Z3619,Z35,Z35⟩,⟨Z904,(R Z4981 u96 96),Z904,Z904⟩,⟨Z1837,(R Z6278 u16 16),Z1837,Z1837⟩,⟨(R u49 Z2524 49),(R (R Z7744 u31 31) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3866,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R Z5243 u56 56) u120 120),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1991,(R Z6920 u16 16),Z1991,Z1991⟩,Z2777⟩,⟨⟨(R Z378 u16 16),(R (R Z4239 u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1311,(R Z5498 u86 86),Z1311,Z1311⟩,⟨Z2178,(R (R Z7260 u30 30) u74 74),Z2178,Z2178⟩,Z3105⟩,⟨⟨(R Z586 u16 16),(R (R Z4715 u56 56) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1515,(R Z5753 u96 96),Z1515,Z1515⟩,⟨(R u109 Z2319 109),(R (R Z7368 u16 16) u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3357⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3683,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z971,(R Z5020 u96 96),Z971,Z971⟩,⟨Z1875,(R Z6586 u30 30),Z1875,Z1875⟩,(R u113 Z2558 113)⟩,⟨⟨Z262,Z3950,Z262,Z262⟩,⟨(R u23 Z1154 23),Z5296,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2035,(R Z6963 u31 31),Z2035,Z2035⟩,(R (R Z2835 u87 87) u120 120)⟩,⟨⟨Z394,Z4464,Z394,Z394⟩,⟨(R (R Z1359 u74 74) u92 92),(R Z5609 u96 96),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u43 Z2223 43),(R Z7307 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u45 Z627 45),(R Z4774 u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1621 u96 96),(R (R Z5803 u56 56) u120 120),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u45 Z2335 45),(R Z7414 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3433⟩⟩,⟨⟨⟨Z146,Z3741,Z146,Z146⟩,⟨Z1000,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1000,Z1000⟩,⟨(R u109 Z1918 109),(R Z6767 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2652 u60 60)⟩,⟨⟨(R u23 Z308 23),Z4100,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1215,(R (R Z5386 u56 56) u120 120),Z1215,Z1215⟩,⟨Z2062,(R Z7062 u16 16),Z2062,Z2062⟩,(R Z2968 u60 60)⟩,⟨⟨Z463,Z4512,Z463,Z463⟩,⟨Z1412,(R Z5653 u96 96),Z1412,Z1412⟩,⟨(R u107 Z2241 107),(R Z7326 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3204⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4867 u96 96),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5849 u56 56) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7502 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3581,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z826 u78 78) u96 96),(R Z4953 u86 86),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u43 Z1792 43),Z6146,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2510 113),(R Z7647 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z184,Z3817,Z184,Z184⟩,⟨(R Z1037 u92 92),(R Z5181 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1975,(R Z6857 u31 31),Z1975,Z1975⟩,(R u113 Z2718 113)⟩,⟨⟨Z354,(R Z4188 u78 78),Z354,Z354⟩,⟨Z1286,(R Z5453 u86 86),Z1286,Z1286⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7184 u16 16) u74 74),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u107 Z542 107),(R (R Z4677 u56 56) u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1494,(R Z5711 u96 96),Z1494,Z1494⟩,⟨(R u45 Z2301 45),(R (R Z7355 u16 16) u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z924,(R (R Z4987 u56 56) u120 120),Z924,Z924⟩,⟨Z1850,(R Z6454 u92 92),Z1850,Z1850⟩,⟨(R u49 Z2528 49),(R (R Z7773 u30 30) u31 31),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3875,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1098,Z5256,Z1098,Z1098⟩,⟨Z1995,(R Z6925 u16 16),Z1995,Z1995⟩,(R Z2785 u86 86)⟩,⟨⟨Z382,Z4252,Z382,Z382⟩,⟨Z1323,Z5587,Z1323,Z1323⟩,⟨(R Z2204 u74 74),(R (R Z7269 u31 31) u74 74),(R Z2204 u74 74),(R Z2204 u74 74)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z591 u16 16),(R (R Z4719 u56 56) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1552,(R (R (R Z5764 u56 56) u96 96) u120 120),Z1552,Z1552⟩,⟨(R u109 Z2323 109),(R Z7378 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z986,Z5036,Z986,Z986⟩,⟨Z1882,Z6662,Z1882,Z1882⟩,(R u49 Z2591 49)⟩,⟨⟨Z270,Z4000,Z270,Z270⟩,⟨(R u23 Z1161 23),(R (R Z5309 u56 56) u120 120),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2044,Z6978,Z2044,Z2044⟩,(R Z2839 u87 87)⟩,⟨⟨Z398,(R Z4476 u96 96),Z398,Z398⟩,⟨(R Z1382 u31 31),(R Z5615 u96 96),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u107 Z2227 107),(R (R Z7311 u16 16) u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u45 Z634 45),(R Z4800 u86 86),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R Z5813 u56 56) u120 120),(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩,⟨(R u45 Z2339 45),(R Z7425 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3451⟩⟩,⟨⟨⟨Z159,Z3760,Z159,Z159⟩,⟨Z1005,(R Z5116 u78 78),Z1005,Z1005⟩,⟨(R u109 Z1931 109),(R Z6772 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u124 Z2668 124)⟩,⟨⟨Z318,(R (R Z4107 u56 56) u120 120),Z318,Z318⟩,⟨(R (R (R (R Z1251 u86 86) u87 87) u96 96) u120 120),(R (R Z5404 u56 56) u120 120),(R (R (R (R Z1251 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1251 u86 86) u87 87) u96 96) u120 120)⟩,⟨Z2076,(R (R Z7128 u30 30) u92 92),Z2076,Z2076⟩,(R u124 Z2973 124)⟩,⟨⟨Z474,(R (R Z4539 u56 56) u120 120),Z474,Z474⟩,⟨Z1418,(R Z5664 u96 96),Z1418,Z1418⟩,⟨(R u43 Z2246 43),(R Z7332 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R Z746 u16 16),(R (R Z4879 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1749,(R (R Z5858 u56 56) u120 120),Z1749,Z1749⟩,⟨Z2435,(R (R Z7522 u30 30) u92 92),Z2435,Z2435⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4958 u86 86),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1804 43),(R Z6235 u16 16),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2515 113),(R Z7663 u31 31),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z188,Z3842,Z188,Z188⟩,⟨Z1042,Z5202,Z1042,Z1042⟩,⟨Z1982,Z6871,Z1982,Z1982⟩,(R u113 Z2726 113)⟩,⟨⟨Z360,Z4208,Z360,Z360⟩,⟨Z1296,(R (R (R Z5460 u56 56) u86 86) u120 120),Z1296,Z1296⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7218 u30 30) u74 74),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u107 Z551 107),Z4692,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1499,(R (R Z5728 u56 56) u120 120),Z1499,Z1499⟩,⟨(R u45 Z2310 45),(R (R Z7359 u16 16) u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z932 u86 86),(R (R Z4998 u56 56) u120 120),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1858,(R Z6464 u31 31),Z1858,Z1858⟩,⟨(R u113 Z2549 113),(R Z7783 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3880,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1105,(R Z5271 u96 96),Z1105,Z1105⟩,⟨Z2018,(R Z6930 u16 16),Z2018,Z2018⟩,Z2804⟩,⟨⟨Z386,(R Z4366 u86 86),Z386,Z386⟩,⟨Z1338,Z5593,Z1338,Z1338⟩,⟨(R u43 Z2212 43),(R (R Z7297 u16 16) u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z613 u74 74),Z4743,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R (R Z1570 u78 78) u86 86),(R (R (R Z5775 u56 56) u96 96) u120 120),(R (R Z1570 u78 78) u86 86),(R (R Z1570 u78 78) u86 86)⟩,⟨(R u109 Z2327 109),(R Z7388 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3715,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z991,Z5045,Z991,Z991⟩,⟨Z1886,(R Z6732 u16 16),Z1886,Z1886⟩,(R u113 Z2605 113)⟩,⟨⟨Z286,(R (R Z4033 u56 56) u120 120),Z286,Z286⟩,⟨(R (R u23 Z1173 23) u31 31),Z5346,(R (R u23 Z1173 23) u31 31),(R (R u23 Z1173 23) u31 31)⟩,⟨Z2049,(R Z7006 u30 30),Z2049,Z2049⟩,(R u113 Z2937 113)⟩,⟨⟨Z405,Z4491,Z405,Z405⟩,⟨Z1398,Z5638,Z1398,Z1398⟩,⟨(R u107 Z2232 107),(R Z7316 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u128 Z3188 128)⟩,⟨⟨(R u109 Z659 109),(R Z4839 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),Z5830,(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u109 Z2360 109),(R (R Z7444 u30 30) u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3456⟩⟩,⟨⟨⟨Z164,Z3764,Z164,Z164⟩,⟨Z1009,(R (R Z5128 u78 78) u96 96),Z1009,Z1009⟩,⟨Z1947,(R Z6777 u16 16),Z1947,Z1947⟩,(R Z2677 u120 120)⟩,⟨⟨Z331,(R Z4124 u78 78),Z331,Z331⟩,⟨Z1255,(R (R Z5414 u56 56) u120 120),Z1255,Z1255⟩,⟨Z2082,(R Z7149 u31 31),Z2082,Z2082⟩,(R u124 Z2985 124)⟩,⟨⟨Z480,(R (R (R Z4573 u56 56) u96 96) u120 120),Z480,Z480⟩,⟨Z1425,(R Z5670 u96 96),Z1425,Z1425⟩,⟨(R u107 Z2269 107),(R Z7337 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u128 Z3241 128)⟩,⟨⟨Z758,(R (R Z4899 u56 56) u120 120),Z758,Z758⟩,⟨Z1768,(R (R Z5871 u56 56) u120 120),Z1768,Z1768⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7535 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4962 u56 56) u86 86) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1819 107),(R (R Z6257 u16 16) u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2519 113),(R (R Z7737 u30 30) u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z193,Z3848,Z193,Z193⟩,⟨(R u23 Z1057 23),(R (R (R Z5218 u56 56) u86 86) u120 120),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1987,(R (R Z6909 u31 31) u74 74),Z1987,Z1987⟩,Z2754⟩,⟨⟨Z369,Z4232,Z369,Z369⟩,⟨Z1305,(R Z5480 u86 86),Z1305,Z1305⟩,⟨Z2174,(R (R (R Z7248 u30 30) u74 74) u92 92),Z2174,Z2174⟩,(R u107 Z3045 107)⟩,⟨⟨(R u107 Z558 107),(R (R Z4696 u56 56) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1506,(R (R Z5743 u56 56) u120 120),Z1506,Z1506⟩,⟨(R u109 Z2314 109),(R (R Z7364 u16 16) u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z953 23),(R Z5013 u96 96),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1863,(R (R Z6570 u30 30) u31 31),Z1863,Z1863⟩,(R u113 Z2554 113)⟩,⟨⟨Z249,Z3884,Z249,Z249⟩,⟨Z1114,(R (R Z5281 u56 56) u120 120),Z1114,Z1114⟩,⟨Z2026,(R Z6938 u31 31),Z2026,Z2026⟩,(R Z2808 u56 56)⟩,⟨⟨Z390,(R Z4432 u96 96),Z390,Z390⟩,⟨(R (R Z1354 u74 74) u92 92),Z5601,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u43 Z2217 43),(R Z7301 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R Z617 u74 74) u92 92),(R Z4761 u78 78),(R (R Z617 u74 74) u92 92),(R (R Z617 u74 74) u92 92)⟩,⟨Z1614,(R (R (R Z5784 u56 56) u96 96) u120 120),Z1614,Z1614⟩,⟨(R u45 Z2331 45),(R Z7401 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z996,(R (R Z5053 u56 56) u120 120),Z996,Z996⟩,⟨Z1890,(R Z6758 u74 74),Z1890,Z1890⟩,Z2628⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4048,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u23 Z1204 23),(R Z5363 u96 96),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2054,(R Z7054 u16 16),Z2054,Z2054⟩,Z2953⟩,⟨⟨Z429,(R (R Z4498 u56 56) u120 120),Z429,Z429⟩,⟨(R Z1408 u92 92),(R (R Z5643 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2237 107),(R (R Z7322 u16 16) u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u128 Z3197 128)⟩,⟨⟨(R Z665 u78 78),(R Z4860 u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5839 u56 56) u120 120),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7457 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3463⟩⟩,⟨⟨⟨Z172,Z3774,Z172,Z172⟩,⟨Z1021,(R (R Z5151 u78 78) u96 96),Z1021,Z1021⟩,⟨Z1955,Z6800,Z1955,Z1955⟩,(R u49 Z2688 49)⟩,⟨⟨Z344,(R Z4166 u78 78),Z344,Z344⟩,⟨Z1270,(R Z5435 u86 86),Z1270,Z1270⟩,⟨Z2090,(R (R Z7175 u16 16) u74 74),Z2090,Z2090⟩,Z2991⟩,⟨⟨(R u43 Z516 43),Z4600,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1466,Z5687,Z1466,Z1466⟩,⟨(R u107 Z2273 107),(R Z7341 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3255⟩,⟨⟨Z774,(R (R Z4911 u78 78) u96 96),Z774,Z774⟩,⟨Z1774,Z6006,Z1774,Z1774⟩,⟨Z2483,(R (R Z7588 u30 30) u92 92),Z2483,Z2483⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z812,Z4943,Z812,Z812⟩,⟨Z1782,(R Z6108 u16 16),Z1782,Z1782⟩,⟨(R u113 Z2506 113),(R Z7633 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z179,Z3800,Z179,Z179⟩,⟨Z1031,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1031,Z1031⟩,⟨Z1965,(R (R Z6848 u30 30) u31 31),Z1965,Z1965⟩,(R u113 Z2712 113)⟩,⟨⟨(R Z351 u87 87),(R (R (R Z4175 u56 56) u78 78) u120 120),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1281,(R Z5445 u86 86),Z1281,Z1281⟩,⟨(R Z2100 u120 120),(R (R Z7181 u16 16) u74 74),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u43 Z530 43),(R (R Z4636 u56 56) u120 120),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1490 u30 30) u31 31),(R (R Z5698 u56 56) u120 120),(R (R Z1490 u30 30) u31 31),(R (R Z1490 u30 30) u31 31)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7348 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z906,Z4982,Z906,Z906⟩,⟨Z1840,(R Z6281 u16 16),Z1840,Z1840⟩,⟨(R u49 Z2525 49),(R Z7750 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3868,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1093 u86 86),(R Z5248 u96 96),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1992,(R Z6921 u16 16),Z1992,Z1992⟩,(R Z2781 u120 120)⟩,⟨⟨(R Z379 u16 16),(R (R Z4240 u56 56) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1317,(R (R (R Z5499 u56 56) u86 86) u120 120),Z1317,Z1317⟩,⟨Z2195,(R (R Z7261 u30 30) u74 74),Z2195,Z2195⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z587 u16 16),(R (R Z4716 u56 56) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1516,(R Z5754 u96 96),Z1516,Z1516⟩,⟨(R u109 Z2320 109),(R (R Z7371 u16 16) u31 31),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3359⟩⟩,⟨⟨⟨Z88,Z3684,Z88,Z88⟩,⟨(R Z983 u87 87),Z5023,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1876,(R Z6588 u30 30),Z1876,Z1876⟩,Z2575⟩,⟨⟨Z263,Z3976,Z263,Z263⟩,⟨(R u23 Z1155 23),(R (R Z5299 u56 56) u120 120),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2038,Z6967,Z2038,Z2038⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z395,Z4466,Z395,Z395⟩,⟨Z1360,(R Z5611 u96 96),Z1360,Z1360⟩,⟨(R u43 Z2224 43),(R Z7308 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3153⟩,⟨⟨(R u45 Z628 45),(R (R Z4780 u56 56) u120 120),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1622 u87 87) u96 96),(R (R Z5807 u56 56) u120 120),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u45 Z2336 45),(R Z7415 u31 31),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3434⟩⟩,⟨⟨⟨Z150,Z3756,Z150,Z150⟩,⟨Z1002,(R (R Z5094 u78 78) u86 86),Z1002,Z1002⟩,⟨(R u109 Z1924 109),(R Z6768 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R (R Z2653 u56 56) u60 60)⟩,⟨⟨Z309,Z4104,Z309,Z309⟩,⟨Z1218,(R (R Z5393 u56 56) u120 120),Z1218,Z1218⟩,⟨Z2064,(R Z7086 u30 30),Z2064,Z2064⟩,(R Z2970 u60 60)⟩,⟨⟨Z466,(R Z4514 u96 96),Z466,Z466⟩,⟨Z1414,Z5655,Z1414,Z1414⟩,⟨Z2242,(R Z7327 u16 16),Z2242,Z2242⟩,Z3209⟩,⟨⟨(R Z696 u30 30),Z4868,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1731,(R (R Z5853 u56 56) u120 120),Z1731,Z1731⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7503 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z827 u78 78) u96 96),(R Z4954 u86 86),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u43 Z1793 43),(R (R Z6170 u16 16) u74 74),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2511 113),(R (R Z7652 u30 30) u31 31),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z185,Z3818,Z185,Z185⟩,⟨(R Z1039 u92 92),(R (R (R Z5183 u56 56) u78 78) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1976,Z6863,Z1976,Z1976⟩,(R u113 Z2719 113)⟩,⟨⟨Z356,Z4192,Z356,Z356⟩,⟨Z1287,(R Z5455 u86 86),Z1287,Z1287⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7185 u16 16) u74 74),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u107 Z545 107),(R (R Z4679 u56 56) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1495,(R (R (R Z5713 u56 56) u96 96) u120 120),Z1495,Z1495⟩,⟨(R u45 Z2305 45),(R (R Z7356 u16 16) u92 92),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z929,Z4991,Z929,Z929⟩,⟨Z1851,(R Z6458 u30 30),Z1851,Z1851⟩,⟨(R u49 Z2529 49),(R (R Z7774 u30 30) u31 31),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3876,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1099,(R Z5258 u96 96),Z1099,Z1099⟩,⟨Z1996,(R Z6926 u16 16),Z1996,Z1996⟩,(R (R Z2786 u86 86) u120 120)⟩,⟨⟨Z383,(R (R Z4298 u56 56) u120 120),Z383,Z383⟩,⟨Z1327,(R Z5588 u96 96),Z1327,Z1327⟩,⟨(R Z2205 u74 74),(R Z7293 u16 16),(R Z2205 u74 74),(R Z2205 u74 74)⟩,(R u45 Z3119 45)⟩,⟨⟨Z596,(R (R Z4720 u56 56) u120 120),Z596,Z596⟩,⟨(R (R (R Z1566 u78 78) u86 86) u96 96),(R Z5768 u96 96),(R (R (R Z1566 u78 78) u86 86) u96 96),(R (R (R Z1566 u78 78) u86 86) u96 96)⟩,⟨(R u109 Z2324 109),(R Z7379 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z988 u87 87),(R (R Z5038 u56 56) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1883,(R Z6715 u16 16),Z1883,Z1883⟩,(R u113 Z2602 113)⟩,⟨⟨Z271,Z4004,Z271,Z271⟩,⟨(R u23 Z1164 23),(R Z5314 u86 86),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2046,(R Z6997 u92 92),Z2046,Z2046⟩,(R u49 Z2902 49)⟩,⟨⟨Z399,Z4480,Z399,Z399⟩,⟨(R Z1383 u31 31),(R (R Z5621 u56 56) u120 120),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u107 Z2228 107),(R Z7313 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u45 Z637 45),(R (R (R Z4809 u56 56) u86 86) u120 120),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R Z5819 u56 56) u120 120),(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64)⟩,⟨(R u109 Z2356 109),(R Z7426 u31 31),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3452⟩⟩,⟨⟨⟨Z161,Z3761,Z161,Z161⟩,⟨Z1006,(R (R Z5117 u78 78) u96 96),Z1006,Z1006⟩,⟨(R u109 Z1936 109),(R Z6773 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u124 Z2669 124)⟩,⟨⟨(R u23 Z320 23),(R (R Z4108 u56 56) u120 120),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R Z5408 u56 56) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,⟨Z2077,(R (R Z7137 u30 30) u31 31),Z2077,Z2077⟩,(R u124 Z2975 124)⟩,⟨⟨Z475,(R (R Z4540 u56 56) u120 120),Z475,Z475⟩,⟨Z1419,(R Z5665 u96 96),Z1419,Z1419⟩,⟨(R u43 Z2247 43),(R (R Z7333 u16 16) u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R Z3236 u31 31) u64 64)⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R Z4885 u56 56) u120 120),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1754,(R (R Z5859 u56 56) u120 120),Z1754,Z1754⟩,⟨(R Z2457 u16 16),(R Z7526 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4959 u86 86),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1807,(R Z6236 u16 16),Z1807,Z1807⟩,⟨(R u113 Z2516 113),(R (R Z7697 u30 30) u31 31),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z189,Z3843,Z189,Z189⟩,⟨(R u23 Z1044 23),(R (R Z5204 u56 56) u120 120),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1984,Z6872,Z1984,Z1984⟩,Z2731⟩,⟨⟨Z363,(R Z4216 u96 96),Z363,Z363⟩,⟨Z1301,(R (R (R (R Z5469 u56 56) u86 86) u96 96) u120 120),Z1301,Z1301⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7229 u30 30) u74 74),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u107 Z554 107),(R (R Z4693 u56 56) u120 120),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1500,(R (R Z5734 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u45 Z2311 45),(R (R Z7360 u16 16) u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3653,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z933,Z5000,Z933,Z933⟩,⟨Z1859,Z6470,Z1859,Z1859⟩,⟨(R u113 Z2551 113),(R Z7784 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1107,(R (R (R Z5273 u56 56) u96 96) u120 120),Z1107,Z1107⟩,⟨Z2020,Z6933,Z2020,Z2020⟩,(R u23 Z2805 23)⟩,⟨⟨Z387,(R Z4368 u86 86),Z387,Z387⟩,⟨Z1340,(R (R Z5594 u56 56) u120 120),Z1340,Z1340⟩,⟨(R u43 Z2213 43),(R (R Z7298 u16 16) u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R (R Z614 u74 74) u92 92),(R (R Z4747 u56 56) u120 120),(R (R Z614 u74 74) u92 92),(R (R Z614 u74 74) u92 92)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u96 96),(R Z5777 u96 96),(R (R (R Z1571 u78 78) u86 86) u96 96),(R (R (R Z1571 u78 78) u86 86) u96 96)⟩,⟨(R u109 Z2328 109),(R Z7390 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3401⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,(R (R Z5047 u56 56) u120 120),Z993,Z993⟩,⟨Z1887,Z6742,Z1887,Z1887⟩,(R u113 Z2613 113)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4035 u56 56) u120 120),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1201,(R (R Z5348 u56 56) u120 120),Z1201,Z1201⟩,⟨Z2050,(R Z7012 u31 31),Z2050,Z2050⟩,Z2942⟩,⟨⟨(R u1 Z408 1),Z4492,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1403,(R (R Z5639 u56 56) u120 120),Z1403,Z1403⟩,⟨(R u107 Z2233 107),(R Z7318 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3191⟩,⟨⟨(R u109 Z660 109),(R (R Z4845 u56 56) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5833 u56 56) u120 120),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2361 109),(R Z7448 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3458⟩⟩,⟨⟨⟨Z165,Z3765,Z165,Z165⟩,⟨Z1016,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1016,Z1016⟩,⟨Z1949,(R Z6784 u30 30),Z1949,Z1949⟩,Z2681⟩,⟨⟨Z333,(R Z4142 u78 78),Z333,Z333⟩,⟨Z1257,(R Z5431 u86 86),Z1257,Z1257⟩,⟨Z2084,Z7160,Z2084,Z2084⟩,(R u124 Z2986 124)⟩,⟨⟨Z483,(R (R (R Z4574 u56 56) u96 96) u120 120),Z483,Z483⟩,⟨Z1430,(R Z5671 u96 96),Z1430,Z1430⟩,⟨(R u107 Z2270 107),(R Z7338 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u128 Z3242 128)⟩,⟨⟨Z764,(R (R Z4900 u56 56) u120 120),Z764,Z764⟩,⟨Z1769,(R Z5962 u74 74),Z1769,Z1769⟩,⟨(R u128 Z2475 128),(R Z7569 u30 30),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3616,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4965 u86 86),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1827 107),(R (R Z6260 u16 16) u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2521 113),(R (R Z7738 u30 30) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3849,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1067,(R Z5237 u96 96),Z1067,Z1067⟩,⟨Z1988,(R Z6917 u16 16),Z1988,Z1988⟩,(R Z2757 u56 56)⟩,⟨⟨Z372,Z4236,Z372,Z372⟩,⟨Z1306,(R Z5483 u86 86),Z1306,Z1306⟩,⟨Z2175,(R (R (R Z7249 u31 31) u74 74) u92 92),Z2175,Z2175⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z565,Z4704,Z565,Z565⟩,⟨Z1507,Z5745,Z1507,Z1507⟩,⟨(R u109 Z2315 109),(R (R Z7365 u16 16) u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z954 23),(R Z5015 u96 96),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1866,(R (R Z6572 u30 30) u31 31),Z1866,Z1866⟩,(R u113 Z2555 113)⟩,⟨⟨Z255,Z3885,Z255,Z255⟩,⟨(R u23 Z1149 23),Z5283,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2028,Z6942,Z2028,Z2028⟩,Z2827⟩,⟨⟨Z391,Z4445,Z391,Z391⟩,⟨(R Z1355 u92 92),Z5603,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2218 43),(R Z7302 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u109 Z3145 109)⟩,⟨⟨Z618,(R (R (R Z4764 u56 56) u78 78) u120 120),Z618,Z618⟩,⟨Z1617,(R (R (R Z5785 u56 56) u96 96) u120 120),Z1617,Z1617⟩,⟨(R u45 Z2332 45),(R Z7402 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z997,(R (R (R Z5069 u56 56) u78 78) u120 120),Z997,Z997⟩,⟨(R u45 Z1892 45),(R Z6764 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z2649 u56 56) u60 60)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4052 u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u23 Z1206 23),(R (R Z5369 u56 56) u120 120),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2056,(R Z7055 u16 16),Z2056,Z2056⟩,Z2963⟩,⟨⟨(R u65 Z446 65),(R (R Z4499 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1409 u92 92),Z5645,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2238 107),(R (R Z7323 u16 16) u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 Z3199 128)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4861 u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5841,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7459 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3464⟩⟩,⟨⟨⟨Z173,Z3793,Z173,Z173⟩,⟨Z1022,(R (R (R (R Z5153 u56 56) u78 78) u96 96) u120 120),Z1022,Z1022⟩,⟨Z1956,Z6812,Z1956,Z1956⟩,(R u49 Z2693 49)⟩,⟨⟨(R Z347 u87 87),(R Z4168 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1275,(R Z5437 u86 86),Z1275,Z1275⟩,⟨Z2093,(R (R Z7176 u16 16) u74 74),Z2093,Z2093⟩,Z2997⟩,⟨⟨(R u43 Z519 43),(R (R Z4608 u56 56) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1483,(R (R Z5689 u56 56) u120 120),Z1483,Z1483⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z7343 u16 16) u92 92),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3263⟩,⟨⟨Z775,(R (R (R Z4917 u56 56) u78 78) u120 120),Z775,Z775⟩,⟨Z1775,Z6008,Z1775,Z1775⟩,⟨(R u49 Z2490 49),(R (R Z7597 u30 30) u31 31),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28935 ok28935)
