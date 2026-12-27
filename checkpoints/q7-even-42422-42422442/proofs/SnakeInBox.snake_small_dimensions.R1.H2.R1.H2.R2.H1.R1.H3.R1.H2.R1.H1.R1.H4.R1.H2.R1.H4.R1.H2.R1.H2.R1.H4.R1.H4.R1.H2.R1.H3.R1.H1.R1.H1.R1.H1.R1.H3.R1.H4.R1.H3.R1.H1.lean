import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s27766 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 11879637157) (lf 83567984214040) (lf 11879637157) (lf 11879637157)) (node (lf 100344827939107644646129676) (lf 8265069192104676802624) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722712141) (lf 1098968479770247204) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 900803497552822404) (lf 954870333587488792) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12953460909) (lf 1008900880973791260) (lf 12953460909) (lf 12953460909)) (node (lf 134705007206597) (lf 1044957718626762766) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 936845484885475376) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 15033720928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813337) (lf 9372026940224896368670) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810587) (lf 14966980688) (lf 1810587) (lf 1810587)) (lf 140204310388927)) (node (node (lf 10671579275) (lf 109955994845200) (lf 10671579275) (lf 10671579275)) (node (lf 125907571875973) (lf 14227767372) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693637) (lf 8707628891700623392780) (lf 7315693637) (lf 7315693637)) (lf 3227955))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 1342096881098178570) (lf 7822194189957278826520) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 131405532684431) (lf 1008919572671742028) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826438291535) (lf 1098982773421408318) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 15944059559941) (lf 13086851100) (lf 15944059559941) (lf 15944059559941)) (node (lf 16308953267) (lf 100060658843676) (lf 16308953267) (lf 16308953267)) (node (lf 1777875) (lf 116012436684880) (lf 1777875) (lf 1777875)) (node (lf 16443547829) (lf 12751192120) (lf 16443547829) (lf 16443547829))) (node (node (lf 810731505810817156) (lf 819754092724666420) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 104465551409306) (lf 819749695282135084) (lf 104465551409306) (lf 104465551409306)) (node (lf 1810645) (lf 7674485120582419595272) (lf 1810645) (lf 1810645)) (lf 3211529)) (node (node (lf 105014166282395) (lf 819749693805658128) (lf 105014166282395) (lf 105014166282395)) (node (lf 13893165191) (lf 139654083887216) (lf 13893165191) (lf 13893165191)) (node (lf 1892455) (lf 8560226075896518934540) (lf 1892455) (lf 1892455)) (lf 3547567))) (node (node (node (lf 11074117765) (lf 107212584452112) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964941) (lf 7084360455804573614104) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843434513) (lf 1004396184519131144) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856946281) (lf 8707655926492527198244) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 43432789794827) (lf 900827138461597726) (lf 43432789794827) (lf 43432789794827)) (node (lf 7852171285) (lf 6715389548831227346974) (lf 7852171285) (lf 7852171285)) (node (lf 6510288981) (lf 1004410480183771174) (lf 6510288981) (lf 6510288981)) (node (lf 17114783975) (lf 8707800059272789360708) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671562903) (lf 954870336271843392) (lf 10671562903) (lf 10671562903)) (node (lf 140200686117047) (lf 105565196386356) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709890896033) (lf 7674701293364533772296) (lf 123709890896033) (lf 123709890896033)) (lf 3522841)) (node (node (lf 1008911880453079192) (lf 17046683664) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 114912455614661) (lf 8265042163909842763828) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 1098956382189060110) (lf 1908841) (lf 1908841)) (lf 3359055))) (node (node (node (lf 13355835527) (lf 123158389325840) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577765) (lf 927825091357147160) (lf 130304007577765) (lf 130304007577765)) (node (lf 123159329751240) (lf 76971384438796) (lf 123159329751240) (lf 123159329751240)) (node (lf 132507191877809) (lf 93469628776486) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 26939175837705) (lf 12214255651) (lf 26939175837705) (lf 26939175837705)) (node (lf 93694038668630720082395158) (lf 131951999451166) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101272217) (lf 14161412144) (lf 15101272217) (lf 15101272217)) (lf 136905574121688)) (node (node (lf 88520954929301) (lf 1080987068958376032) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115624206496) (lf 136351656640566) (lf 106115624206496) (lf 106115624206496)) (node (lf 1925351) (lf 765699906978791436) (lf 1925351) (lf 1925351)) (lf 3309861)) (node (node (lf 12148121765) (lf 927851479636181008) (lf 12148121765) (lf 12148121765)) (node (lf 8560262142083443753096) (lf 9150449851752004452406) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16712081641) (lf 90169885884436) (lf 16712081641) (lf 16712081641)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 15637733513) (lf 6641539518842936737816) (lf 15637733513) (lf 15637733513)) (node (lf 100949364644900102929465414) (lf 9150666030031676768320) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873069) (lf 96767761121328) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2885804043) (lf 1144021517937393688) (lf 2885804043) (lf 2885804043)) (node (lf 131954281685164) (lf 13422362652) (lf 131954281685164) (lf 131954281685164)) (node (lf 8117540287063797563540) (lf 14966439950) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13724918087124272316468) (lf 8707718983484380266544) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 15944596496389) (lf 16107462768) (lf 15944596496389) (lf 15944596496389)) (node (lf 66524279136281) (lf 109962706092076) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728667) (lf 1071986468652433516) (lf 1728667) (lf 1728667)) (lf 1148553160883421374)) (node (node (lf 1946378261) (lf 136347495137296) (lf 1946378261) (lf 1946378261)) (node (lf 1026930679425286276) (lf 17046683724) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778560549) (lf 7674638245168773726220) (lf 6778560549) (lf 6778560549)) (lf 3424567))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 11611234443) (lf 98966247473176) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092566125265038) (lf 1117024657037197388) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735783) (lf 15570567272) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 42334217805837) (lf 131954482479132) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638579221) (lf 105558217064476) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777815) (lf 1310803) (lf 1777815) (lf 1777815)) (node (lf 2023543) (lf 1044949469739221048) (lf 2023543) (lf 2023543))) (node (node (lf 954862087049461892) (lf 1080971125033140276) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3557138461) (lf 8265042159511796252716) (lf 3557138461) (lf 3557138461)) (node (lf 778271) (lf 87970057486344) (lf 778271) (lf 778271)) (lf 3244301)) (node (node (lf 8191210140627843104918) (lf 1080958476085461008) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259987013) (lf 819754093328646196) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 129751768203276) (lf 7449927719) (lf 7449927719)) (lf 3293509))) (node (node (node (lf 13221798021) (lf 94568939094032) (lf 13221798021) (lf 13221798021)) (node (lf 7315267629) (lf 9150395792063801491480) (lf 7315267629) (lf 7315267629)) (node (lf 62128917192781) (lf 1062972116733624328) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 936838887815708708) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 86871016292486) (lf 1008913529518686238) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702322458773) (lf 7822194193255813709854) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288969) (lf 14966636582) (lf 6510288969) (lf 6510288969)) (node (lf 2039929) (lf 8707908152260916215888) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 1144024269602144328) (lf 12282159251) (lf 12282159251)) (node (lf 17114325151) (lf 116560312827956) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976714698912) (lf 8707800026287440527368) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3473693)) (node (node (lf 352291) (lf 98961147199504) (lf 352291) (lf 352291)) (node (lf 119311039013061) (lf 1080962874132234292) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282160193960349040712) (lf 107761669537806) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391829))) (node (node (node (lf 13745036271623) (lf 89620398440472) (lf 13745036271623) (lf 13745036271623)) (node (lf 1062946280693907620) (lf 8265096191712208519192) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 131956429430984) (lf 1004417075508805644) (lf 131956429430984) (lf 131956429430984)) (node (lf 132506789224625) (lf 792726996664057898) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10035244958226898321416) (lf 12885426211) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 93696104730989123407757334) (lf 7084360459103108497438) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761939) (lf 122608297689144) (lf 761939) (lf 761939)) (lf 16376496348)) (node (node (lf 720660063086346376) (lf 711652306021711888) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 581699) (lf 113262583201856) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 10738565132) (lf 1990891) (lf 1990891)) (lf 3227943)) (node (node (lf 15369412773) (lf 123151745384464) (lf 15369412773) (lf 15369412773)) (node (lf 5167996939) (lf 7822347328837284118582) (lf 5167996939) (lf 5167996939)) (node (lf 7449976939) (lf 1098959680723943444) (lf 7449976939) (lf 7449976939)) (lf 3195235)))) (node (node (node (node (lf 1597573) (lf 3178869) (lf 1597573) (lf 1597573)) (node (lf 15637815433) (lf 8855148807692109463576) (lf 15637815433) (lf 15637815433)) (node (lf 100949364644899552838074382) (lf 1080973869248512072) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177901) (lf 104464342564920) (lf 16175177901) (lf 16175177901))) (node (node (lf 11476770955) (lf 1335324) (lf 11476770955) (lf 11476770955)) (node (lf 92487031301390908245950482) (lf 15033171996) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 729159) (lf 950357387842568212) (lf 729159) (lf 729159)) (node (lf 16443662517) (lf 129754184122416) (lf 16443662517) (lf 16443662517))) (node (node (lf 46731190509573) (lf 16644333688) (lf 46731190509573) (lf 46731190509573)) (node (lf 66524816023577) (lf 123156845821996) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510321749) (lf 720652915320127496) (lf 6510321749) (lf 6510321749)) (lf 3252619)) (node (node (lf 1302559) (lf 810734797835190288) (lf 1302559) (lf 1302559)) (node (lf 5302198343) (lf 123159530176596) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 97865930522636) (lf 15638241445) (lf 15638241445)) (lf 3277117))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 10201169944) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412365) (lf 8855446078252865290324) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773452495) (lf 765702100364902436) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 94567463469188) (lf 878296495940796446) (lf 94567463469188) (lf 94567463469188)) (node (lf 64324987412501) (lf 113254932774940) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827015) (lf 950356289404665892) (lf 1827015) (lf 1827015)) (node (lf 8523800631) (lf 15570108472) (lf 8523800631) (lf 8523800631))) (node (node (lf 1677910023) (lf 107214598144054) (lf 1677910023) (lf 1677910023)) (node (lf 35738356211743) (lf 1116987273641558060) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826975) (lf 6493992579054663139336) (lf 1826975) (lf 1826975)) (lf 3457297)) (node (node (lf 106113677910169) (lf 12214255632) (lf 106113677910169) (lf 106113677910169)) (node (lf 57729796874309) (lf 9150404814656219037748) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 792721504877281294) (lf 15638257863) (lf 15638257863)) (lf 3375433))) (node (node (node (lf 2617319431) (lf 548880) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 8264961083723387158552) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750363153) (lf 1004380791624548364) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129454063665) (lf 7674701308757696561188) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 113260302033030) (lf 11543085091) (lf 113260302033030) (lf 113260302033030)) (node (lf 1098977826827436180) (lf 98966650126366) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973286937) (lf 1044957720505810986) (lf 5973286937) (lf 5973286937)) (node (lf 13872496543863466033208) (lf 130855843250256) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1253401) (lf 136350381572172) (lf 1253401) (lf 1253401)) (node (lf 4362592313) (lf 139650057355316) (lf 4362592313) (lf 4362592313)) (node (lf 942181) (lf 720654015100207116) (lf 942181) (lf 942181)) (lf 3440927)) (node (node (lf 1400995) (lf 100060658843664) (lf 1400995) (lf 1400995)) (node (lf 128106595131529) (lf 9371900851529957670964) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 130851414065166) (lf 136904835915977) (lf 136904835915977)) (lf 3359063))) (node (node (node (lf 9740205143286557491204) (lf 10200834072) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1450033) (lf 8855446045267516456984) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 14161117196) (lf 1728707) (lf 1728707)) (node (lf 1085498367650955440) (lf 96768432144426) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10035389090457605734408) (lf 13423370312) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 135802505322663) (lf 9371756724247253647390) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007699) (lf 936853181668393022) (lf 1007699) (lf 1007699)) (lf 16376496348)) (node (node (lf 972865490711134344) (lf 83567984181264) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1613893) (lf 136352327729216) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 7674584201973245181964) (lf 1990819) (lf 1990819)) (lf 3195179)) (node (node (lf 1368103) (lf 1008919572671741968) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 7600959383852160712768) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 129752305074196) (lf 16040960235) (lf 16040960235)) (lf 3342691)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 127554490237064) (lf 6715389545532692463640) (lf 127554490237064) (lf 127554490237064)) (node (lf 131405666967695) (lf 8855392028460266979400) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574827) (lf 134151156957240) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 13624270987) (lf 100066497314844) (lf 13624270987) (lf 13624270987)) (node (lf 133602945179827) (lf 864790088797028380) (lf 133602945179827) (lf 133602945179827)) (node (lf 974919) (lf 14161182740) (lf 974919) (lf 974919)) (node (lf 16712114357) (lf 114361155321906) (lf 16712114357) (lf 16712114357))) (node (node (lf 99516071190661) (lf 17046986878) (lf 99516071190661) (lf 99516071190661)) (node (lf 12752142506) (lf 6715425585324827770924) (lf 12752142506) (lf 12752142506)) (node (lf 6241820701) (lf 7674476113383164837896) (lf 6241820701) (lf 6241820701)) (lf 3326211)) (node (node (lf 10551960982613777367054) (lf 1080950779503951888) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893181639) (lf 131956428636256) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 9395699724) (lf 16443547845) (lf 16443547845)) (lf 3440961))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 131951596797976) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434569) (lf 9372062998708729348180) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144046262788374734) (lf 93469494558756) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1171471) (lf 13087522846) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 136347495530524) (lf 31339638464533) (lf 31339638464533)) (node (lf 1630359) (lf 1004417077119418404) (lf 1630359) (lf 1630359)) (node (lf 16712130791) (lf 8560172060188781084734) (lf 16712130791) (lf 16712130791))) (node (node (lf 2080563207) (lf 900825489529700416) (lf 2080563207) (lf 2080563207)) (node (lf 12953575607) (lf 9371873825534146887724) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348696) (lf 96766150443016) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408153)) (node (node (lf 105563922088088) (lf 14227767312) (lf 105563922088088) (lf 105563922088088)) (node (lf 99135754527527676485877828) (lf 8855301945472603127860) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 90169483231246) (lf 16040911015) (lf 16040911015)) (lf 3375437))) (node (node (node (lf 9597689991) (lf 107215269134352) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577771) (lf 7600923333064909127704) (lf 130304007577771) (lf 130304007577771)) (node (lf 132505178595529) (lf 950349690724188172) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312604388730732592) (lf 114360215797796) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 44531361898509) (lf 12080021539) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339772796967) (lf 10603823134) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885013) (lf 116010288349232) (lf 16711885013) (lf 16711885013)) (node (lf 136905708437736) (lf 134156257230956) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10330573011789929414664) (lf 1080980466318344227) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691323553) (lf 113261912113206) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892581) (lf 720657313635139596) (lf 1892581) (lf 1892581)) (lf 3178789)) (node (node (lf 10773348927599370608674) (lf 927847081589604368) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7969930299079227113608) (lf 9372062981116543303732) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175145189) (lf 1071944682177413140) (lf 16175145189) (lf 16175145189)) (lf 3375457))) (node (node (node (lf 10268778629) (lf 819744752580083736) (lf 10268778629) (lf 10268778629)) (node (lf 62126769446929) (lf 9372026936926361485336) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327135043605) (lf 1004407180038225934) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255332403) (lf 114360618450986) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422773267) (lf 13826023502) (lf 3422773267) (lf 3422773267)) (node (lf 1107986125593821334) (lf 9371765731446508404766) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 104576584825608356753915930) (lf 1062972120760156228) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14093884496544902398014)) (node (node (lf 1946378259) (lf 229392) (lf 1946378259) (lf 1946378259)) (node (lf 97926681079912863791333380) (lf 123158724870216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 6494019602851450667020) (lf 7852597349) (lf 7852597349)) (lf 3244337)) (node (node (lf 12282290311) (lf 1117024657037197328) (lf 12282290311) (lf 12282290311)) (node (lf 100344827939109294114947140) (lf 927847081589702720) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 90170691354660) (lf 16040943787) (lf 16040943787)) (lf 3342697))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 155653) (lf 155653)) (node (lf 11208532105) (lf 927825091356753944) (lf 11208532105) (lf 11208532105)) (node (lf 100344827939109294114897932) (lf 9150512907644345892928) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722466349) (lf 11007164452) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1138699) (lf 1080947480969109528) (lf 1138699) (lf 1138699)) (node (lf 16174686381) (lf 12080021532) (lf 16174686381) (lf 16174686381)) (node (lf 121510330671253) (lf 1071972719321268238) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528306159701) (lf 11811618864) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1220629) (lf 15033172035) (lf 1220629) (lf 1220629)) (node (lf 66524279136309) (lf 98967589650476) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827019) (lf 1062977070374420584) (lf 1827019) (lf 1827019)) (lf 140204243271902)) (node (node (lf 1302683) (lf 5100503056) (lf 1302683) (lf 1302683)) (node (lf 125908377182341) (lf 15033172044) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693605) (lf 8781415867995595816972) (lf 7315693605) (lf 7315693605)) (lf 3277107))) (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (node (lf 1342130966025822242) (lf 8264916047727113371672) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 8781650092566125297862) (lf 1080977167783411788) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503521126143666995278) (lf 12751994942) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 24740957921293) (lf 116559171977244) (lf 24740957921293) (lf 24740957921293)) (node (lf 8929043885775664726162) (lf 954863182198259740) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827033) (lf 122609506451536) (lf 1827033) (lf 1827033)) (node (lf 16443416757) (lf 936856480001851448) (lf 16443416757) (lf 16443416757))) (node (node (lf 954846693886673028) (lf 864790088998453300) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362510381) (lf 7600878308063751618604) (lf 4362510381) (lf 4362510381)) (node (lf 794719) (lf 78074452492296) (lf 794719) (lf 794719)) (lf 3293449)) (node (node (lf 105014166282391) (lf 900814488306286608) (lf 105014166282391) (lf 105014166282391)) (node (lf 15503777927) (lf 139654620758136) (lf 15503777927) (lf 15503777927)) (node (lf 7449944167) (lf 8781587004781436207116) (lf 7449944167) (lf 7449944167)) (lf 3195205))) (node (node (node (lf 13221601413) (lf 13086457872) (lf 13221601413) (lf 13221601413)) (node (lf 3288703013) (lf 7822230218754297856024) (lf 3288703013) (lf 3288703013)) (node (lf 53331750395977) (lf 950356287525617672) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946225) (lf 96768029491236) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9961593097067773902854) (lf 107212987531294) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 99517816152213) (lf 7379472335485979164702) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385289) (lf 1004417077253636134) (lf 5973385289) (lf 5973385289)) (node (lf 17114783927) (lf 114362363281476) (lf 17114783927) (lf 17114783927))) (node (node (lf 10268893319) (lf 1008913531800387648) (lf 10268893319) (lf 10268893319)) (node (lf 140200686117023) (lf 109963242962996) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013431976714764496) (lf 8560145008904202862600) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3375389)) (node (node (lf 123158188531864) (lf 819754091852234768) (lf 123158188531864) (lf 123158188531864)) (node (lf 128106595147973) (lf 8855337974269622157364) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642343) (lf 9529917454) (lf 66528037642343) (lf 66528037642343)) (lf 3457359))) (node (node (node (lf 13356032135) (lf 131948911812624) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577741) (lf 1008889885857775640) (lf 130304007577741) (lf 130304007577741)) (node (lf 131955422773448) (lf 1004407179904008204) (lf 131955422773448) (lf 131955422773448)) (node (lf 132507057856721) (lf 936839987327336486) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 44531361882121) (lf 12215148598) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407855654) (lf 136350046027806) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711885001) (lf 14966718512) (lf 16711885001) (lf 16711885001)) (lf 8523833459)) (node (node (lf 88520954912905) (lf 1144037463741677664) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953452704) (lf 139650191573046) (lf 12953452704) (lf 12953452704)) (node (lf 1990887) (lf 792721504743063564) (lf 1990887) (lf 1990887)) (lf 3326245)) (node (node (lf 11611185285) (lf 1008916274136809488) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 9371810780636921724982) (lf 1663051) (lf 1663051)) (node (lf 16175145161) (lf 7674638249566820237332) (lf 16175145161) (lf 16175145161)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 11879620745) (lf 6715326495137909162008) (lf 11879620745) (lf 11879620745)) (node (lf 100948774286038799349235726) (lf 9372062987713613070400) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726061) (lf 855780696961564720) (lf 15906726061) (lf 15906726061))) (node (node (lf 80396297311661228071944203) (lf 107212987154460) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1466419) (lf 622620) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 950349691261059092) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13724904574675183108148) (lf 8560226095687728234544) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 29139004497941) (lf 16107044931) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953542169) (lf 11543347244) (lf 35737953542169) (lf 35737953542169)) (node (lf 1663131) (lf 1099008066416705644) (lf 1663131) (lf 1663131)) (lf 1148553160883421374)) (node (node (lf 1946378253) (lf 139646432673808) (lf 1946378253) (lf 1946378253)) (node (lf 8412670170696942895236) (lf 116562057658446) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 8707655913298387664908) (lf 15906709733) (lf 15906709733)) (lf 3506487))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 15772000427) (lf 100065759117336) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092016033906830) (lf 8855392031758801862734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192058063) (lf 15839002732) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 81000833945388945089052676) (lf 136350381572124) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3557187621) (lf 954868679756480540) (lf 3557187621) (lf 3557187621)) (node (lf 1728711) (lf 1728672) (lf 1728711) (lf 1728711)) (node (lf 8523817079) (lf 1062963868517138488) (lf 8523817079) (lf 8523817079))) (node (node (lf 954862087250813060) (lf 1116991671687872547) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 173727132581932) (lf 9150485875051465343020) (lf 173727132581932) (lf 173727132581932)) (node (lf 1843423) (lf 855771899257929736) (lf 1843423) (lf 1843423)) (lf 3211535)) (node (node (lf 8191210140627843104910) (lf 1116987273641295888) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 40136939708425) (lf 7600878312461798129716) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 130851279847436) (lf 6912794663) (lf 6912794663)) (lf 3342661))) (node (node (node (lf 7231862348606289805445) (lf 107213926793232) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416781) (lf 9371756720948718764056) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750395921) (lf 1071979315988381704) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722695761) (lf 1062939679261130788) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 927828394254614662) (lf 1080971123556745246) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 99517749035156) (lf 8855211861385427648542) (lf 99517749035156) (lf 99517749035156)) (node (lf 8120967257) (lf 122606955462698) (lf 8120967257) (lf 8120967257)) (node (lf 66528306077753) (lf 8781695128555888640080) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10671546503) (lf 116561319460940) (lf 10671546503) (lf 10671546503)) (node (lf 140200551833759) (lf 123157382692916) (lf 140200551833759) (lf 140200551833759)) (node (lf 1013431976446263456) (lf 114358336749576) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3522845)) (node (node (lf 417827) (lf 1080962874132037648) (lf 417827) (lf 417827)) (node (lf 128107132035269) (lf 1144013269854945332) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282196222757368004680) (lf 8560226076996030562318) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3424597))) (node (node (node (lf 13745036271621) (lf 107212584484888) (lf 13745036271621) (lf 13745036271621)) (node (lf 1062946280693907596) (lf 8855392002071987912728) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 696403) (lf 1044957718492545036) (lf 696403) (lf 696403)) (node (lf 1085498367919587504) (lf 7674638261661448142890) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10035389073414974177288) (lf 12886237248) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105015642841255) (lf 7822230222052832739358) (lf 105015642841255) (lf 105015642841255)) (node (lf 761931) (lf 122609505796152) (lf 761931) (lf 761931)) (lf 1999084)) (node (node (lf 7969714099905612644488) (lf 774702701744422928) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1614019) (lf 116561118134336) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 6272631652368769122316) (lf 1925315) (lf 1925315)) (lf 3309863)) (node (node (lf 99517413499013) (lf 131948912148496) (lf 99517413499013) (lf 99517413499013)) (node (lf 15772278987) (lf 9371900852629469298742) (lf 15772278987) (lf 15772278987)) (node (lf 8255299691) (lf 9932570644) (lf 8255299691) (lf 8255299691)) (lf 3228003)))) (node (node (node (node (lf 1138823) (lf 3195253) (lf 1138823) (lf 1138823)) (node (lf 96768164659336) (lf 9371657641756916432920) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912858300615) (lf 8265069196502723313736) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906676909) (lf 114359947362360) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624254603) (lf 548892) (lf 13624254603) (lf 13624254603)) (node (lf 11289920812058490978322) (lf 16107044892) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 974937) (lf 1004410478975811604) (lf 974937) (lf 974937)) (node (lf 134706483601589) (lf 130853695766576) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 46732801187861) (lf 16643981379) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819259563) (lf 131952938975276) (lf 12819259563) (lf 12819259563)) (node (lf 6510321741) (lf 6051162634893771505672) (lf 6510321741) (lf 6510321741)) (lf 3260675)) (node (node (lf 10551960965571011592206) (lf 819741997224149008) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 6912811079) (lf 131955623329876) (lf 6912811079) (lf 6912811079)) (node (lf 16443613413) (lf 882782497342423052) (lf 16443613413) (lf 16443613413)) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 3288703019) (lf 113259898847256) (lf 3288703019) (lf 3288703019)) (node (lf 62127843434573) (lf 9150593983432754987092) (lf 62127843434573) (lf 62127843434573)) (node (lf 9372026984762366017742) (lf 7674611236765148987428) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 11543879818) (lf 10603487262) (lf 11543879818) (lf 11543879818)) (node (lf 3825639461) (lf 116553870311452) (lf 3825639461) (lf 3825639461)) (node (lf 2023647) (lf 950357388916310052) (lf 2023647) (lf 2023647)) (node (lf 7986798647) (lf 15838576696) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691192343) (lf 954870335600754742) (lf 3691192343) (lf 3691192343)) (node (lf 69823350956087) (lf 1144008871808434220) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843297) (lf 90169080578056) (lf 1843297) (lf 1843297)) (lf 3522833)) (node (node (lf 123705863954585) (lf 12885426192) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535120437257) (lf 7379562419573154644020) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 87970460139534) (lf 15638257831) (lf 15638257831)) (lf 3408201))) (node (node (node (lf 2617368583) (lf 1597456) (lf 2617368583) (lf 2617368583)) (node (lf 7315234829) (lf 9150404799263056248856) (lf 7315234829) (lf 7315234829)) (node (lf 62127843385361) (lf 1004384090159480844) (lf 62127843385361) (lf 62127843385361)) (node (lf 111225344864161882050265136) (lf 104464611000356) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 927828394254614662) (lf 11543273516) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134152566636692) (lf 100066161770526) (lf 134152566636692) (lf 134152566636692)) (node (lf 8120901657) (lf 1071979318270083114) (lf 8120901657) (lf 8120901657)) (node (lf 13872496543862660726840) (lf 129757942218856) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 31337759301641) (lf 136352529055820) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592305) (lf 105565330604086) (lf 4362592305) (lf 4362592305)) (node (lf 876647) (lf 6493893502061884063756) (lf 876647) (lf 876647)) (lf 3473695)) (node (node (lf 1466531) (lf 1008906378532012048) (lf 1466531) (lf 1466531)) (node (lf 128107668971721) (lf 9371954894725486215220) (lf 128107668971721) (lf 128107668971721)) (node (lf 16712016103) (lf 738678309751390228) (lf 16712016103) (lf 16712016103)) (lf 3424599))) (node (node (node (lf 10268778631) (lf 10201096216) (lf 10268778631) (lf 10268778631)) (node (lf 35737416605713) (lf 9150593950447406153752) (lf 35737416605713) (lf 35737416605713)) (node (lf 1990867) (lf 14966423564) (lf 1990867) (lf 1990867)) (node (lf 1085497268139327664) (lf 1062942977796014122) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1204243) (lf 622627) (lf 1204243) (lf 1204243)) (node (lf 855784546461073558) (lf 819741998700740638) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1007691) (lf 1004417078864248894) (lf 1007691) (lf 1007691)) (lf 16376496348)) (node (node (lf 972865490711117960) (lf 1008889885857349648) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 46734412161093) (lf 139650862661696) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 8707601870102859120652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244331)) (node (node (lf 1324114369164140578) (lf 1080977167783411728) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 44535388872717) (lf 7822320312737077985344) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 130851816718356) (lf 15906726091) (lf 15906726091)) (lf 3178857)))) (node (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 127555161342088) (lf 7379472332187444281368) (lf 127555161342088) (lf 127555161342088)) (node (lf 131405532717255) (lf 9371900862525073948744) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826572574823) (lf 1310776) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11476885643) (lf 107214597963804) (lf 11476885643) (lf 11476885643)) (node (lf 12148170899) (lf 1008905279020367900) (lf 12148170899) (lf 12148170899)) (node (lf 581655) (lf 122606956314666) (lf 581655) (lf 581655)) (node (lf 136905641205941) (lf 129754318340146) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 117108257235077) (lf 17046683715) (lf 117108257235077) (lf 117108257235077)) (node (lf 12752142490) (lf 8264952087519248678956) (lf 12752142490) (lf 12752142490)) (node (lf 6241755165) (lf 76974940848136) (lf 6241755165) (lf 6241755165)) (lf 3350935)) (node (node (lf 86441664369572064459407374) (lf 1144001175226662928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15503794375) (lf 136354475212896) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 104463000387596) (lf 16443547813) (lf 16443547813)) (lf 3473729))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964965) (lf 136349643374616) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523123217) (lf 9372063014101892137072) (lf 44535523123217) (lf 44535523123217)) (node (lf 1144046262788341966) (lf 792723698129174564) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 17043571204107) (lf 810737553727979550) (lf 17043571204107) (lf 17043571204107)) (node (lf 64325255864357) (lf 1008919572671741980) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023575) (lf 14161313828) (lf 2023575) (lf 2023575)) (node (lf 16712130743) (lf 107764890763326) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691241495) (lf 900827140743299136) (lf 3691241495) (lf 3691241495)) (node (lf 12953575583) (lf 8265096202707324796972) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348688) (lf 936823494652919816) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424537)) (node (node (lf 123156108132504) (lf 15033171984) (lf 123156108132504) (lf 123156108132504)) (node (lf 99135164195684672269221896) (lf 9150449850652492824628) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 7674638246268285353998) (lf 16577781927) (lf 16577781927)) (lf 3391821))) (node (node (node (lf 11208302727) (lf 109964249595920) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125925) (lf 7822284261949826400280) (lf 130303739125925) (lf 130303739125925)) (node (lf 132506252353743) (lf 1004393985764278284) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107241) (lf 127554355527716) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 26939175854089) (lf 12080930868) (lf 26939175854089) (lf 26939175854089)) (node (lf 34638441930791) (lf 113260301500446) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564368537) (lf 122607358115888) (lf 14564368537) (lf 14564368537)) (lf 136905708437720)) (node (node (lf 10330573028832560988180) (lf 1080980466318344259) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115624206496) (lf 116560447045686) (lf 106115624206496) (lf 106115624206496)) (node (lf 1925349) (lf 7674512144379207122956) (lf 1925349) (lf 1925349)) (lf 3195173)) (node (node (lf 10773348923200854310916) (lf 1008911876090232848) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8560226109437932765320) (lf 7379562420672666271798) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16712016101) (lf 10738630676) (lf 16712016101) (lf 16712016101)) (lf 3408225))) (node (node (node (lf 110511187370117) (lf 878307490654584856) (lf 110511187370117) (lf 110511187370117)) (node (lf 1369129474381414416) (lf 9372062965723380514840) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 102762974726248130400632900) (lf 1004410478573158414) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662515) (lf 127554758180906) (lf 16443662515) (lf 16443662515))) (node (node (lf 82814444134824463330082835) (lf 14228414548) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1107989974220062870) (lf 7822284265248361283614) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827037) (lf 1099000917779185732) (lf 1827037) (lf 1827037)) (lf 14093884496544365527102)) (node (node (lf 1946378251) (lf 98959536390160) (lf 1946378251) (lf 1946378251)) (node (lf 97926681115941660810297348) (lf 131954818023496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 765688906225369100) (lf 7047258181) (lf 7047258181)) (lf 3326257)) (node (node (lf 15503646887) (lf 1144046255204073488) (lf 15503646887) (lf 15503646887)) (node (lf 100344237589254090412032012) (lf 1008911876090331200) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15772246187) (lf 855774099891798052) (lf 15772246187) (lf 15772246187)) (lf 3178861))))) (node (node (node (node (node (lf 90119) (lf 3408241) (lf 90119) (lf 90119)) (node (lf 11879637129) (lf 1008889885857382424) (lf 11879637129) (lf 11879637129)) (node (lf 1695823) (lf 9371900858127027437632) (lf 1695823) (lf 1695823)) (node (lf 13429734148749317144620) (lf 11141382182) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1006739467) (lf 1080947480969371672) (lf 1006739467) (lf 1006739467)) (node (lf 132504104607917) (lf 12214255644) (lf 132504104607917) (lf 132504104607917)) (node (lf 134704470204565) (lf 1071979316391034894) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306045013) (lf 7674701315354766327856) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 15944596496403) (lf 15033983072) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953558553) (lf 100067101294636) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826971) (lf 1071984269629177960) (lf 1826971) (lf 1826971)) (lf 140204243140798)) (node (node (lf 1269907) (lf 123151744991248) (lf 1269907) (lf 1269907)) (node (lf 1026937276696404162) (lf 16107044940) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852564549) (lf 93467883945996) (lf 7852564549) (lf 7852564549)) (lf 3309875))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736873683535806474) (lf 9150359763266782461976) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8191291231262545068174) (lf 1080987063388209228) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735787) (lf 13154648132) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 42333143965709) (lf 116561319460892) (lf 42333143965709) (lf 42333143965709)) (node (lf 1482805) (lf 1008906378532012060) (lf 1482805) (lf 1482805)) (node (lf 1777863) (lf 129757338665068) (lf 1777863) (lf 1777863)) (node (lf 134705544077493) (lf 1062957271447273528) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 954862087250813074) (lf 878307492533633076) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362510365) (lf 8264961094718503436332) (lf 4362510365) (lf 4362510365)) (node (lf 778319) (lf 720657313366704136) (lf 778319) (lf 778319)) (lf 3326217)) (node (node (lf 105014166282383) (lf 927836086473162768) (lf 105014166282383) (lf 105014166282383)) (node (lf 8486430125394151096454) (lf 7084369478396991160372) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274567) (lf 114358605185036) (lf 7047274567) (lf 7047274567)) (lf 3227973))) (node (node (node (lf 11074183301) (lf 89620801110032) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 8264952076524132401176) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418185) (lf 122604673761288) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 97867541135396) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 113810124955787) (lf 954852741804097566) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702322573477) (lf 774706002426953758) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120901717) (lf 1044957720237375526) (lf 8120901717) (lf 8120901717)) (node (lf 16577781943) (lf 127556503011396) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282175639) (lf 1080971125838446656) (lf 12282175639) (lf 12282175639)) (node (lf 12819292319) (lf 12080218164) (lf 12819292319) (lf 12819292319)) (node (lf 8302034753247350751392) (lf 8560172030501967134728) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3391773)) (node (node (lf 303139) (lf 864790088797028368) (lf 303139) (lf 303139)) (node (lf 110514274869385) (lf 9371846808334429126708) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 8781505941087655018510) (lf 66528037642313) (lf 66528037642313)) (lf 3539279))) (node (node (node (lf 7305658333200028598407) (lf 131954482479120) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 1080947480969445400) (lf 130303739076749) (lf 130303739076749)) (node (lf 131956429430990) (lf 1004410478438940684) (lf 131956429430990) (lf 131956429430990)) (node (lf 132507057856689) (lf 114360350015526) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 44533509398541) (lf 12214362166) (lf 44533509398541) (lf 44533509398541)) (node (lf 93696104730989123407855638) (lf 139648580960286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564270233) (lf 1004410480989077554) (lf 14564270233) (lf 14564270233)) (lf 8523833451)) (node (node (lf 119307817394325) (lf 1144046259834699888) (lf 119307817394325) (lf 119307817394325)) (node (lf 1597507) (lf 109964048269376) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 87970325921804) (lf 1892547) (lf 1892547)) (lf 3162407)) (node (node (lf 15369347237) (lf 1080973869248479248) (lf 15369347237) (lf 15369347237)) (node (lf 5302231115) (lf 7822320307239519846454) (lf 5302231115) (lf 5302231115)) (node (lf 16712016073) (lf 97866467393556) (lf 16712016073) (lf 16712016073)) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 1204357) (lf 1204357)) (node (lf 15637815461) (lf 7084261376612771282968) (lf 15637815461) (lf 15637815461)) (node (lf 100949364644900102929465358) (lf 927851479636213832) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177957) (lf 11812470832) (lf 16175177957) (lf 16175177957))) (node (node (lf 9597722763) (lf 107213926793244) (lf 9597722763) (lf 9597722763)) (node (lf 11289650596080848748562) (lf 13825064988) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 9002984002601856041108) (lf 1004396185324437524) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712114419) (lf 114361021104176) (lf 16712114419) (lf 16712114419))) (node (node (lf 46731190542357) (lf 16107724912) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023605) (lf 113261241024556) (lf 66524816023605) (lf 66524816023605)) (node (lf 999920077649821850) (lf 15973736558) (lf 999920077649821850) (lf 999920077649821850)) (lf 3162371)) (node (node (lf 1946329101) (lf 774706000279355408) (lf 1946329101) (lf 1946329101)) (node (lf 1026937276495052932) (lf 123159127523406) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443580645) (lf 8781442889593360089100) (lf 16443580645) (lf 16443580645)) (lf 3195197))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 1053936882281627786) (lf 105563317338136) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1712209) (lf 9371900865823608832078) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 15973220462) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 94567463469188) (lf 139651063988252) (lf 94567463469188) (lf 94567463469188)) (node (lf 3557187605) (lf 1008911876090232860) (lf 3557187605) (lf 3557187605)) (node (lf 2023635) (lf 1310815) (lf 2023635) (lf 2023635)) (node (lf 8121147447) (lf 1071971067906097208) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 1144021519816441908) (lf 1237015) (lf 1237015)) (node (lf 173726327210012) (lf 9371846803936382615596) (lf 173726327210012) (lf 173726327210012)) (node (lf 1827023) (lf 10738532360) (lf 1827023) (lf 1827023)) (lf 3375377)) (node (node (lf 8191210140627843072142) (lf 1144008871808172048) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729796874311) (lf 7822239241346715402292) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 134149814779916) (lf 16040927463) (lf 16040927463)) (lf 3211591))) (node (node (node (lf 1105927) (lf 286736) (lf 1105927) (lf 1105927)) (node (lf 3020201997) (lf 7084369463003828371480) (lf 3020201997) (lf 3020201997)) (node (lf 62127843418129) (lf 1099000913752653832) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722695729) (lf 1098968476816965668) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 113259295359110) (lf 1144003926154002462) (lf 113259295359110) (lf 113259295359110)) (node (lf 134152566751396) (lf 9150359766565317345310) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510288921) (lf 1004410480452206634) (lf 6510288921) (lf 6510288921)) (node (lf 13872496543863466164312) (lf 127557308317776) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12282224791) (lf 123158389325900) (lf 12282224791) (lf 12282224791)) (node (lf 1144019871287656606) (lf 131953475846196) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 843877) (lf 129751499767816) (lf 843877) (lf 843877)) (lf 3359007)) (node (node (lf 1351843) (lf 1144013269854748688) (lf 1351843) (lf 1351843)) (node (lf 114912455598217) (lf 7822347327737772490804) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803303) (lf 114358739402766) (lf 136905372803303) (lf 136905372803303)) (lf 3473749))) (node (node (node (lf 40133852274697) (lf 774708756306296856) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062944631225090188) (lf 9150539907251877609496) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 679955) (lf 1071979316256817164) (lf 679955) (lf 679955)) (node (lf 8892402629997261095088) (lf 8560081977201117233194) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10035389090457605750796) (lf 12885450816) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105015642841239) (lf 8264952079822667284510) (lf 105015642841239) (lf 105015642841239)) (node (lf 1007709) (lf 130856849883192) (lf 1007709) (lf 1007709)) (lf 1999068)) (node (node (lf 972865490711134356) (lf 10200743952) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1630403) (lf 123158187999296) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 6493992581253686394892) (lf 1925283) (lf 1925283)) (lf 3326247)) (node (node (lf 125906229502117) (lf 136347495530512) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893197963) (lf 9371954895824997842998) (lf 13893197963) (lf 13893197963)) (node (lf 7449960523) (lf 107762072190996) (lf 7449960523) (lf 7449960523)) (lf 3260771)))) (node (node (node (node (lf 1204359) (lf 3228021) (lf 1204359) (lf 1204359)) (node (lf 127555161342116) (lf 94568200896536) (lf 127555161342116) (lf 127555161342116)) (node (lf 114912858300559) (lf 8855365006862502707272) (lf 114912858300559) (lf 114912858300559)) (node (lf 1080994218402152620) (lf 127554087092280) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10403045515) (lf 1597468) (lf 10403045515) (lf 10403045515)) (node (lf 12282405043) (lf 16643981340) (lf 12282405043) (lf 12282405043)) (node (lf 729111) (lf 1044957719029415956) (lf 729111) (lf 729111)) (node (lf 16712114405) (lf 134152230699056) (lf 16712114405) (lf 16712114405))) (node (node (lf 99516071190675) (lf 16644595832) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819194011) (lf 136350985551916) (lf 12819194011) (lf 12819194011)) (node (lf 6510321693) (lf 6272523563778688778248) (lf 6510321693) (lf 6510321693)) (lf 3285391)) (node (node (lf 10551960982613777399830) (lf 86866519113744) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4899528711) (lf 136353669906516) (lf 4899528711) (lf 4899528711)) (node (lf 15906676933) (lf 936825693676175372) (lf 15906676933) (lf 15906676933)) (lf 3375425))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 116558433779736) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535523155985) (lf 9150666041026793046100) (lf 44535523155985) (lf 44535523155985)) (node (lf 1144046262788374758) (lf 8560054952304818077732) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 94567463469188) (lf 10940039198) (lf 94567463469188) (lf 94567463469188)) (node (lf 3825639445) (lf 123151745384476) (lf 3825639445) (lf 3825639445)) (node (lf 1826967) (lf 1004407181514620964) (lf 1826967) (lf 1826967)) (node (lf 16712130803) (lf 15972810808) (lf 16712130803) (lf 16712130803))) (node (node (lf 2080563219) (lf 1080971125167358006) (lf 2080563219) (lf 2080563219)) (node (lf 69823350956063) (lf 8265069181109560524844) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944728738600517712) (lf 6494019600652427411464) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391763)) (node (node (lf 123708011454623) (lf 13422362640) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729259970569) (lf 864790089602433076) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 1071944681774759950) (lf 16577847527) (lf 16577847527)) (lf 3424585))) (node (node (node (lf 2617434119) (lf 107214463729680) (lf 2617434119) (lf 2617434119)) (node (lf 97318390292645) (lf 9371765728147973521432) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192721) (lf 116009215295500) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510795824) (lf 7674728330355460833316) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9346855575561) (lf 13087637548) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 105563719991326) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 1099000916034355242) (lf 15101272277) (lf 15101272277)) (node (lf 13872496542763149099064) (lf 130857453863016) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 31337759285257) (lf 139651063988300) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543153) (lf 109963377180726) (lf 4362543153) (lf 4362543153)) (node (lf 942183) (lf 7674485122781442850828) (lf 942183) (lf 942183)) (lf 3490079)) (node (node (lf 1351717) (lf 900825483422728208) (lf 1351717) (lf 1351717)) (node (lf 128107132035209) (lf 9150666023434607001652) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257865) (lf 801728704534691860) (lf 15638257865) (lf 15638257865)) (lf 3440987))) (node (node (node (lf 110511187370119) (lf 13087473688) (lf 110511187370119) (lf 110511187370119)) (node (lf 62126769446957) (lf 9371954879332323426328) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728659) (lf 1004399483456716814) (lf 1728659) (lf 1728659)) (node (lf 8255348851) (lf 11408965674) (lf 8255348851) (lf 8255348851))) (node (node (lf 3422724115) (lf 1335372) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161190) (lf 7822239229252087496734) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 614427) (lf 1071979319612260414) (lf 614427) (lf 614427)) (lf 2089087)) (node (node (lf 1269787) (lf 1080947480969019408) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 13422395464) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 90169349013516) (lf 1876069) (lf 1876069)) (lf 3178801)) (node (node (lf 1324114368157466630) (lf 1080987063388209168) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 59928820162573) (lf 8265042170506912530496) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 765702107344224292) (lf 15906726059) (lf 15906726059)) (lf 3211625)))) (node (node (node (node (lf 1335435) (lf 3408249) (lf 1335435) (lf 1335435)) (node (lf 127555161325704) (lf 774702703892070424) (lf 127555161325704) (lf 127555161325704)) (node (lf 113813078204559) (lf 8855446071655795523656) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826572574799) (lf 936853186835775550) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13624500363) (lf 107215269134364) (lf 13624500363) (lf 13624500363)) (node (lf 16308936883) (lf 1144013269854748700) (lf 16308936883) (lf 16308936883)) (node (lf 974871) (lf 122607358967856) (lf 974871) (lf 974871)) (node (lf 136905641074869) (lf 134152364916786) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117110136316053) (lf 17047249022) (lf 117110136316053) (lf 117110136316053)) (node (lf 12752076954) (lf 9150395803058917769260) (lf 12752076954) (lf 12752076954)) (node (lf 15101305045) (lf 720654014831771656) (lf 15101305045) (lf 15101305045)) (lf 3547567)) (node (node (lf 88521357615255) (lf 11543085072) (lf 88521357615255) (lf 88521357615255)) (node (lf 13490512007) (lf 139653010145376) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 7674728317161321299980) (lf 15369543845) (lf 15369543845)) (lf 3506497))) (node (node (node (lf 13221568645) (lf 1597475) (lf 13221568645) (lf 13221568645)) (node (lf 3020251149) (lf 139648178307096) (lf 3020251149) (lf 3020251149)) (node (lf 62128917192783) (lf 1004379691844468744) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144045712696983758) (lf 7674638258362913259556) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 17043571204103) (lf 878300893987373086) (lf 17043571204103) (lf 17043571204103)) (node (lf 3557072917) (lf 94568603549726) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002143725928598) (lf 14966620196) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114783987) (lf 8560226103384309628990) (lf 17114783987) (lf 17114783987))) (node (node (lf 3691175943) (lf 107215269232704) (lf 3691175943) (lf 3691175943)) (node (lf 17114341567) (lf 9371900847131911159852) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457315920) (lf 9127264264) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473689)) (node (node (lf 1008911880453079192) (lf 16107044880) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99135754527527676485877768) (lf 9371810779537410097204) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 8781442890692871716878) (lf 15503777959) (lf 15503777959)) (lf 3457357))) (node (node (node (lf 10134610055) (lf 5100560400) (lf 10134610055) (lf 10134610055)) (node (lf 130303739125901) (lf 8265006119719660945432) (lf 130303739125901) (lf 130303739125901)) (node (lf 132506252353737) (lf 950356287794053132) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107217) (lf 129753378816036) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 44531361898505) (lf 12080144436) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339772698647) (lf 116558836432926) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272265) (lf 950363986791481392) (lf 15101272265) (lf 15101272265)) (lf 1121531563521933528)) (node (node (lf 10330573028832560988168) (lf 1080980471888609364) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953567408) (lf 123157516910646) (lf 12953567408) (lf 12953567408)) (node (lf 1990885) (lf 81373255860236) (lf 1990885) (lf 1990885)) (lf 3227941)) (node (node (lf 10773348927598900822020) (lf 1080969471201902608) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8560262138234951729288) (lf 864791189114060854) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241481) (lf 738671706507608084) (lf 15638241481) (lf 15638241481)) (lf 3440993))) (node (node (node (lf 13490004101) (lf 900827138058944536) (lf 13490004101) (lf 13490004101)) (node (lf 1369155863667154988) (lf 10603446300) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 102762089264516544363790356) (lf 936826793389326350) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 129753781469226) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 14228676692) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 1116979577060163614) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 1062972121565462608) (lf 1810643) (lf 1810643)) (lf 14093884494345342271550)) (node (node (lf 2080595987) (lf 100059182235664) (lf 2080595987) (lf 2080595987)) (node (lf 125908377215173) (lf 136352864600136) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 7674611223571009454092) (lf 7047258149) (lf 7047258149)) (lf 3162419)) (node (node (lf 127005875298439) (lf 10200776728) (lf 127005875298439) (lf 127005875298439)) (node (lf 100344827885064449117683724) (lf 1080969471202000960) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1071986469458493610) (lf 936838893184614436) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3260781))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637815463) (lf 86871619387416) (lf 15637815463) (lf 15637815463)) (node (lf 61028331806735) (lf 9150593972437638709312) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175177963) (lf 11409817642) (lf 16175177963) (lf 16175177963))) (node (node (lf 2885787659) (lf 1080971123154092056) (lf 2885787659) (lf 2885787659)) (node (lf 16174817457) (lf 12885426204) (lf 16174817457) (lf 16174817457)) (node (lf 9003002018649834406084) (lf 14161133582) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528305913909) (lf 8560145030894435418160) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46731190509587) (lf 16107044899) (lf 46731190509587) (lf 46731190509587)) (node (lf 66524816023607) (lf 105564659515436) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728715) (lf 1099005867393450088) (lf 1728715) (lf 1728715)) (lf 140203706269886)) (node (node (lf 1269899) (lf 131948911755280) (lf 1269899) (lf 1269899)) (node (lf 954873085387358340) (lf 16643981388) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7852564517) (lf 792710503989641228) (lf 7852564517) (lf 7852564517)) (lf 3359031))) (node (node (node (lf 1089541) (lf 3539321) (lf 1089541) (lf 1089541)) (node (lf 10994736873683535806474) (lf 9371720692151699734552) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8781650092566125297806) (lf 1144037459110920268) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192090831) (lf 13959954512) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 42334217707533) (lf 123158389325852) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825639475) (lf 1116992771199516700) (lf 3825639475) (lf 3825639475)) (node (lf 2023641) (lf 130856850292846) (lf 2023641) (lf 2023641)) (node (lf 9150688575524852891828) (lf 13153894456) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 7822230218758660702340) (lf 1008913530995081268) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362444829) (lf 7600959372857044434988) (lf 4362444829) (lf 4362444829)) (node (lf 1040479) (lf 792721504474628104) (lf 1040479) (lf 1040479)) (lf 3358987)) (node (node (lf 8191075032088930599054) (lf 1008900880973791248) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1646665) (lf 7379517383576880857140) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 127552744914956) (lf 7047274535) (lf 7047274535)) (lf 3260741))) (node (node (node (lf 13221666949) (lf 107212987154448) (lf 13221666949) (lf 13221666949)) (node (lf 3288702989) (lf 8855247886883911794712) (lf 3288702989) (lf 3288702989)) (node (lf 44535388905489) (lf 1004417075240370184) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856913457) (lf 855774093315080228) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 113810124955783) (lf 954870333990141982) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702322573461) (lf 7600833264370896437278) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973385241) (lf 1071979318001647654) (lf 5973385241) (lf 5973385241)) (node (lf 9372063017957968363702) (lf 129755526299716) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10671546515) (lf 1144021520621748288) (lf 10671546515) (lf 10671546515)) (node (lf 17114325175) (lf 113261777895476) (lf 17114325175) (lf 17114325175)) (node (lf 1013431976714764448) (lf 107761266884616) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3440925)) (node (node (lf 319523) (lf 900818886352863248) (lf 319523) (lf 319523)) (node (lf 128107132035271) (lf 1008905279020564532) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282196226605860044900) (lf 7674728318260832927758) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3375445))) (node (node (node (lf 1122313) (lf 139651063988240) (lf 1122313) (lf 1122313)) (node (lf 792728653582860428) (lf 1143997876692156440) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898670280) (lf 950373879980359692) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507057660081) (lf 129753513033766) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 44533509398537) (lf 13087719478) (lf 44533509398537) (lf 44533509398537)) (node (lf 93696104703966975552176150) (lf 6715425577628246376478) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16711884953) (lf 116011227922488) (lf 16711884953) (lf 16711884953)) (lf 16443613405)) (node (node (lf 119307817394313) (lf 83564762955792) (lf 119307817394313) (lf 119307817394313)) (node (lf 565315) (lf 12885524544) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 936836692819181580) (lf 1892515) (lf 1892515)) (lf 3211559)) (node (node (lf 12148056197) (lf 113254932774928) (lf 12148056197) (lf 12148056197)) (node (lf 7181279307) (lf 1008906378532192310) (lf 7181279307) (lf 7181279307)) (node (lf 9150666052579048063176) (lf 855765297222058004) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 1335429) (lf 1335429)) (node (lf 15637717129) (lf 7822131139562495524888) (lf 15637717129) (lf 15637717129)) (node (lf 100949364644900102929432590) (lf 1008916274136842312) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823917) (lf 11946688562) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10403029131) (lf 286748) (lf 10403029131) (lf 10403029131)) (node (lf 11289920813158069854242) (lf 14227767324) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 9003002017000365523092) (lf 950356288330924052) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662549) (lf 127555160834096) (lf 16443662549) (lf 16443662549))) (node (node (lf 46732801155093) (lf 16643981347) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279119897) (lf 116559775957036) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810525) (lf 5239505895649074839560) (lf 1810525) (lf 1810525)) (lf 3195139)) (node (node (lf 10478164980977407000588) (lf 10603446288) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630279) (lf 139651802185806) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 96766418878476) (lf 15638241477) (lf 15638241477)) (lf 3244349))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 109961363914776) (lf 1417261) (lf 1417261)) (node (lf 44535523156041) (lf 8855446074954330406990) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773485263) (lf 6494019616045590200356) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9463480452) (lf 774708756708950046) (lf 9463480452) (lf 9463480452)) (node (lf 7852171315) (lf 1116998268757737500) (lf 7852171315) (lf 7852171315)) (node (lf 1728663) (lf 1826976) (lf 1728663) (lf 1728663)) (node (lf 8523800691) (lf 13959299128) (lf 8523800691) (lf 8523800691))) (node (node (lf 2080579607) (lf 878307492667850806) (lf 2080579607) (lf 2080579607)) (node (lf 1564735) (lf 1080958476085723180) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 6272631650169745866760) (lf 2089183) (lf 2089183)) (lf 3408145)) (node (node (lf 8191210140077751713934) (lf 12080021520) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259986953) (lf 8264961099116549947444) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 81373390077966) (lf 16577798375) (lf 16577798375)) (lf 3342663))) (node (node (node (lf 1006706695) (lf 1335312) (lf 1006706695) (lf 1006706695)) (node (lf 7315234853) (lf 7822239225953552613400) (lf 7315234853) (lf 7315234853)) (node (lf 62128917192777) (lf 14161084424) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722499121) (lf 11006312484) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 113260302033034) (lf 1144021518340046878) (lf 113260302033034) (lf 113260302033034)) (node (lf 134152566751380) (lf 9371720695450234617886) (lf 134152566751380) (lf 134152566751380)) (node (lf 8120901705) (lf 1004417077522071594) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543863466164280) (lf 129756331606096) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12282159239) (lf 131954482479180) (lf 12282159239) (lf 12282159239)) (node (lf 1581121) (lf 136351522422836) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 130851011411976) (lf 876645) (lf 876645)) (lf 3408159)) (node (node (lf 1368227) (lf 864791188308672528) (lf 1368227) (lf 1368227)) (node (lf 119310502109321) (lf 8855392017465150701620) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175145191) (lf 8781695092272004923406) (lf 16175145191) (lf 16175145191)) (lf 3539285))) (node (node (node (lf 9740205138888510980100) (lf 878296495538143256) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062946280693858444) (lf 9371900836136794882072) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1745107) (lf 1099000914021089292) (lf 1745107) (lf 1745107)) (node (lf 1085498367919390896) (lf 8707655929791062081578) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10035389090457605750792) (lf 13087801408) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105015642742935) (lf 9150395795362336374814) (lf 105015642742935) (lf 105015642742935)) (node (lf 761883) (lf 1728568) (lf 761883) (lf 761883)) (lf 1933532)) (node (node (lf 972861642219094152) (lf 819738698689216528) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1663171) (lf 131954281152576) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 738667308461096972) (lf 1990851) (lf 1990851)) (lf 3162411)) (node (node (lf 8412526040113556504708) (lf 139646433067024) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1053955576127045770) (lf 900825483691229248) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449960491) (lf 114359142055956) (lf 7449960491) (lf 7449960491)) (lf 3309923)))) (node (node (node (node (lf 1335431) (lf 3277173) (lf 1335431) (lf 1335431)) (node (lf 1044931881714614408) (lf 6641602569237720039448) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912858267791) (lf 8265096218100487585864) (lf 114912858267791) (lf 114912858267791)) (node (lf 1957999) (lf 129753110380600) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 107214463729692) (lf 11476787339) (lf 11476787339)) (node (lf 100617462112403) (lf 17046683676) (lf 100617462112403) (lf 100617462112403)) (node (lf 778263) (lf 1062972117538930708) (lf 778263) (lf 778263)) (node (lf 16712114389) (lf 11945836594) (lf 16712114389) (lf 16712114389))) (node (node (lf 117108257235091) (lf 17046683683) (lf 117108257235091) (lf 117108257235091)) (node (lf 12013887643) (lf 139649520484396) (lf 12013887643) (lf 12013887643)) (node (lf 6241820749) (lf 6493884492663606050824) (lf 6241820749) (lf 6241820749)) (lf 3293443)) (node (node (lf 10551960982613777399822) (lf 1008893184392282128) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 98531217785703672605851654) (lf 139652204838996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 1062926485121597452) (lf 15906676901) (lf 15906676901)) (lf 3408193))) (node (node (node (lf 9463472261) (lf 3473791) (lf 9463472261) (lf 9463472261)) (node (lf 3020251173) (lf 123155503644696) (lf 3020251173) (lf 3020251173)) (node (lf 53331750412361) (lf 9372026969911710318676) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080995317913796814) (lf 8707628904894762926116) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 11543879812) (lf 10603749406) (lf 11543879812) (lf 11543879812)) (node (lf 7852204085) (lf 131948912148508) (lf 7852204085) (lf 7852204085)) (node (lf 2023623) (lf 950373881590972452) (lf 2023623) (lf 2023623)) (node (lf 17114800375) (lf 7674728344649111994430) (lf 17114800375) (lf 17114800375))) (node (node (lf 3691175955) (lf 1144021519950659638) (lf 3691175955) (lf 3691175955)) (node (lf 69823216672799) (lf 9150512896649229615148) (lf 69823216672799) (lf 69823216672799)) (node (lf 12986944728738600517712) (lf 93467615510536) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375385)) (node (node (lf 123708011454617) (lf 622608) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729796874249) (lf 8265006135112823734324) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 10738581518) (lf 16040911047) (lf 16040911047)) (lf 3457353))) (node (node (node (lf 4765048839) (lf 107214597963792) (lf 4765048839) (lf 4765048839)) (node (lf 97318390292621) (lf 864774696439644184) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573321) (lf 122606285062156) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488242360368) (lf 8707800041680603316260) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 26939175854093) (lf 107213927055404) (lf 26939175854093) (lf 26939175854093)) (node (lf 34638441930803) (lf 109961766567966) (lf 34638441930803) (lf 34638441930803)) (node (lf 14564368585) (lf 14966669354) (lf 14564368585) (lf 14564368585)) (node (lf 1121531563521933528) (lf 130857722298476) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10330428896601853558792) (lf 1008922877850550356) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1441187619047669808) (lf 12214435894) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 106994141370981130044981282) (lf 78074720927756) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522847)) (node (node (lf 10773132750418740527108) (lf 105558217064464) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8560262142083443769540) (lf 9372026952319524274228) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803301) (lf 87970862792724) (lf 136905372803301) (lf 136905372803301)) (lf 3318163))) (node (node (node (lf 13490004103) (lf 810737553325326360) (lf 13490004103) (lf 13490004103)) (node (lf 62125695672337) (lf 9150666008041444212760) (lf 62125695672337) (lf 62125695672337)) (node (lf 1744981) (lf 122605076414478) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 107763548586026) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422740499) (lf 1597516) (lf 3422740499) (lf 3422740499)) (node (lf 1107989974220161174) (lf 8264961087021922041886) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1007643) (lf 14966833214) (lf 1007643) (lf 1007643)) (lf 14093884496544902529118)) (node (node (lf 2080612379) (lf 86863432089616) (lf 2080612379) (lf 2080612379)) (node (lf 46734412128261) (lf 116561655005256) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315726437) (lf 91268860657676) (lf 7315726437) (lf 7315726437)) (lf 3211569)) (node (node (lf 10847144912192639614982) (lf 1144037459110920208) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928551661581) (lf 9150485886046581620800) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 801730904363253796) (lf 16040943819) (lf 16040943819)) (lf 3309929)))) (node (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 7600833261072361553944) (lf 1400875) (lf 1400875)) (node (lf 131405532717199) (lf 9372026963314640552008) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826438324303) (lf 1044939577892864062) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1155085) (lf 109964249595932) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 864791188308672540) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038938879508502) (lf 14966587448) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443547861) (lf 1062953972912341048) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136283269) (lf 819754091852234787) (lf 117110136283269) (lf 117110136283269)) (node (lf 11946770586) (lf 7379517379178834346028) (lf 11946770586) (lf 11946770586)) (node (lf 1843421) (lf 6493893499862860808200) (lf 1843421) (lf 1843421)) (lf 3178761)) (node (node (lf 88521357615247) (lf 810742494416699408) (lf 88521357615247) (lf 88521357615247)) (node (lf 15503843527) (lf 136355548954736) (lf 15503843527) (lf 15503843527)) (node (lf 9003074085041038983332) (lf 107761535320076) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522881))) (node (node (node (lf 10000375941) (lf 139651063988259) (lf 10000375941) (lf 10000375941)) (node (lf 7315234859) (lf 6715425574329711493144) (lf 7315234859) (lf 7315234859)) (node (lf 53331750412305) (lf 1004384089891045384) (lf 53331750412305) (lf 53331750412305)) (node (lf 1974385) (lf 8560081973902582349860) (lf 1974385) (lf 1974385))) (node (node (lf 43432789811215) (lf 878307491057238046) (lf 43432789811215) (lf 43432789811215)) (node (lf 7852171301) (lf 6641602572536254922782) (lf 7852171301) (lf 7852171301)) (node (lf 1777753) (lf 1004399485067329574) (lf 1777753) (lf 1777753)) (node (lf 16577880247) (lf 114361960628286) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893331) (lf 927847087293972544) (lf 10268893331) (lf 10268893331)) (node (lf 106115691372703) (lf 100067638165556) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709890961617) (lf 7231979435594699227144) (lf 123709890961617) (lf 123709890961617)) (lf 3490073)) (node (node (lf 123158188531870) (lf 16643981328) (lf 123158188531870) (lf 123158188531870)) (node (lf 99135754527527676485861384) (lf 7822320306140008218676) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9076870068535266164902) (lf 96766553096206) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490125))) (node (node (node (lf 11208351879) (lf 13086851088) (lf 11208351879) (lf 11208351879)) (node (lf 97318390243469) (lf 9150449835259330035736) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898670280) (lf 1004399483322499084) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192107185) (lf 134151425392676) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 44533509398543) (lf 13087703092) (lf 44533509398543) (lf 44533509398543)) (node (lf 65424767508519) (lf 123155906297886) (lf 65424767508519) (lf 65424767508519)) (node (lf 16711950553) (lf 1062972119417978928) (lf 16711950553) (lf 16711950553)) (lf 136905708339416)) (node (node (lf 10330573028832560971784) (lf 1144030866671910996) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953567392) (lf 131953610063926) (lf 12953567392) (lf 12953567392)) (node (lf 1876163) (lf 738678309214519308) (lf 1876163) (lf 1876163)) (lf 3260709)) (node (node (lf 88255274414894044026257412) (lf 109956263641104) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8560262142083443769480) (lf 8265006136212335362102) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803273) (lf 9002749779680795328532) (lf 136905372803273) (lf 136905372803273)) (lf 3473761))) (node (node (node (lf 13490135177) (lf 107212584878104) (lf 13490135177) (lf 13490135177)) (node (lf 1369155862660481040) (lf 11543085084) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 102762974726248130400632852) (lf 1004417075643023374) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1108019665060905138) (lf 134151828045866) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 12013723795) (lf 15033172003) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 9150666011339979096094) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 1071979320820219984) (lf 1810635) (lf 1810635)) (lf 115457101795695841518534718)) (node (node (lf 10671579283) (lf 105557411463184) (lf 10671579283) (lf 10671579283)) (node (lf 117111478853765) (lf 139651399532616) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 8560054939110678544396) (lf 7852630117) (lf 7852630117)) (lf 3195187)) (node (node (lf 1035927981061849222) (lf 864774695634042904) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114947084) (lf 7822347334334842257472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 1062939682751217700) (lf 1941613) (lf 1941613)) (lf 3244399))))))
set_option maxRecDepth 524288 in
private def p27766 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1464086812f1f313fc67f886cc9deb3bd40ca50278d86408a812c14509b605b2811c52f0e094086280831a9f4714c47d1501f868e3dba7bfc1951efe0d5a80ec419019d406e1a38faea0333c4c40e50178d0e1b4280ac46b06e611ea3c3c8310f0d1f4641887d1093d404e35e86c10ae540467de83569f4b13dc7d2448b89b6122a807c52b08ba13742a1479f8f421e7a806c8370f87202c3e1500b80da0572804c6a31ec1401e086815aa00b02946b450038996145429c40f785c60ba407b8292a00314c41a48ee69fff04742454ffd899e3fee2e286d29ff30a5416745358992113c29a4ff7852a0be27fac4730a193fce31c8ca69fe312641de4fef8d761b6a7f5c5d71fd615ca7f6c06d02b13fae30386e89fcf14c47f34fe98992114429b4fe786763b9a7f2c52109153e8628a8fa09ed311bc7b44fe39f4204bc3f281950eaf1e843ab4fe1857e39127efc75105ca1e2641087889fbb14542668fa102b63f6e3ee8fd990421cea7ebc6b90d6a15ca7cac8311f291f863ca879d10621f8c3a687e1032a13bc29c4815903220527e0cfc10e993f5620c86368cff11cc33f470b8a5e0d243854fd388de122a705ce1106aa382a7e8c46f090d3f3e3f187e09f9b1d1439c4ef79dee056a7e5c51f0dd93f2630b86569f871adc297868d0d2a3f0a7e3c29506313f1614a831a9f871c0c314c6250c5215ca7dfc5271f7d3f0641887d89f2b149c7ca4fbf8a721f644188f958e9a20bc7ca4f99898e11ac7cc4fbd8fc21f8c3ce4fbb82060b2a7dcc4e30bbe1b7a7dbc7d91f6b20c44174fb381aa063a7d8c6bb029a3ebe14a82f69f5b149c35883330df13eae0c185311dce0c6c0a3814d05453ea60898f9c9f4f1f6452f4fa58a4e1ac419b86f89f470d140a68ee69f43133429c4f8f8a563e3a7cfc39907bd1f263e487b3905a1eca7c6c4e71f191f2e41087ca9f3b14647cdc46b098211fc78a8a5e9f3311fc0ad8f978f9220b439c4f95832a127437c4f938d6e14bc19e87049f231f24416874e9f1f137c7c34f8d836205040b64f8b8b5a1c0a7c4c68d0d2a15ca3aac7e30ea91d1641687449f0f147c2a34f8588aa019c0774f838da23e063f087e310493dfe3a688310f293df60a286c305ed3dee3a688310e853de60a08ee69e7314ac79c4f778d3a136436d41db806a076a7bac31109a605723b2c06f0eca20a438f4f738b7a16ec25e4f718bf218d27b7c6c30e093db6412873f8fc61cfa7b5c58b0c293d462d98f50816f16b410c40b38166002c05b4f3f8b7217e479f81fe9e4f12ec0b747718be209b22a9c5ef0111153602981c50ee207d42a6855303b23d7c0444771838a1d943b3882910561d643b881d90a9e0222400c4a71e4d1e464008790844b16b431a4089811208927b4c51d09153d9e35d8f6589c6179436e4f63812e08b27b0c5210dd93d7e3b787588f531f5c3d44f5d8ed21d627adc5a70b951fee32087fa9eab02247aa4f598bde088a7abc1c50b0e0afc0ec4f55838a08c41104f1b89ae12f2370c0471e351b6636c84a70dc13d4e0c3818500493d4602f81fe9e6f1dcc3888f368e1b1c34003427b81ae09ea387c70f000d204e409882b0fe91df626b848a8e8320a43be471d8e3a1d023fdc5e90b4618142ab87fb10521f9a1c6c36b0719205e40088168fe3155c3b3882b0fd11da641487648e231c443b4471b8aae1c6c3f8442186da018421085b707493d3e2f9850c9e9b15cc01281fd0ae600943628f4b829e0bea7a4c1cd0b3619ec0f7800d05453d1e3b3882b0ee11e0e2fa822c8e2b1c543c14f4586d601242ce83888edf20a43b74f438bea18527a0c7670eff20ac3bf4f3f802608b279ec4a905f51e9640c87a48ebb20643ae47eb8e221fac2ab4f3b8bf208b279cc51d09aa151279bc1c900a607d279ac72d182b20c43a64c0d8b2a1ba2068c49f0ea220843e940cf819e004c06849e58cf60b1435349e193c23cdc79a8445085e27ca4f0cc0d1e6a279421989e0981b3034608843518293036226844118193afe1a88ebe9e6f114c223843b18453cd64f389eb0872277a799c0510b4e07d2798c5e7041a162c1364f2f813a1432796c5b90be218f2795c6ab0da63ca61ab881f10421e62793c52b0e053c9640587b69e4709e451c4f218a5611bc26a84bc9df714b477d4f1f8bf218da78ecef3035e0f860c0802487b70f8425283da9e370dac2428599071917de2fb850c9e3313940b74f1789ca05c278ac7db1e2720b43e44f118a3211f40c78f0f8f963c3641087469e1714540c785371e131d1441687da9e0f0f941fd4f0587da10aa781c1cd039e0862780c52f0a1918ee26e852b08ae18ec27f85429dfb137422b83990c763bf41ef83eb0b5a178c31a4eff823a05ba24bc49d092e1be277ec52b08ae3bee1cc84288c770e642958457084918e631d85610c713be60ae8ef78e9a20c439b4ef58df205ce3aa87e3107105a60b984a902d13bce0a3817f035d3bc62c685e69ddf09e42268eed814a03b2775c52902ee2ec2774c60b0c2615ca773c18303513b9625b84a71dc701fc1ee4be189a60c243684bb186623b8252fc5230982144429c4a4994922ec45f083011775292652f8a5305fe29225d8c30b060a2ec2770c13b0329024e289844b07f5023e04780930a19088e0e482229dbf03f41514edd838a076a76dc03f015d) (q (ReplayFast.packedGroup 6 0x42563409094a1bf17dc20f83eea0ff0c2483f50dd82660c240ae50db8722102a2e3c5c721b31c9c3fa4ff18b8a3fc20a4c14f0291435e26f8542a1ab04bc0bb8192a1a73c5423d50d18a2a14e40bb87d9182a064a867c18f1ef73dec0c950cd88fa432e78987db0a7143261b9847d07f2431e3de87cca18b11f478990c38fb614da3e4c51706e61f2423e50c1828e009285fc183034d42f62668292905b138c2f2882d07b942ee2e086dca17316641c450b789ea102a85ac57d1db942ce0a38100a16316e40ff50a98bfe1baa39ac7170e690ebe1d787d0a007163c1c44fe99f2e05627a5c1f91e953cfe79f86cc9e231eec7888f1d06e21a04247477b8e361dea7eec0490b3a07ba7cdcf8105253cfe24c83b89e3b171436a4f118f6a1eec2e283b909321b4a785d0a90e053bfe1f2840890630a54179482d896e1b72415c047071120a635d86dc90431c3c390481f807200f4244480b8a3a150a0a4c14900491fe62918fdc8fc3148c3f047ef8a623c723f6c46b1e211fa62918f0a8fcf14447cd47d78a463fa20edc58903b51f5629190028113071c04447d383a23cfa29ec4db1dfd065e29481968527148c29e429183960a42147c1cb051d0a360e582928443072c14641f5838e07d20f9c1c703e507260e48220844f0724113437986ce0de21bdc36706f507660e281d883bf07140ef440b8a4a102a23fc46b08fd11ee235847a8a77148c29d46f98a4e1be20cdc5290335064e2948192833314a40cc46fb8a4e1bea37bc5270ded1bfe29386fe88231494208440f8a4a103a204c52508111036292840c83bb07140ee41d7838a075a393c82b0e4d1c3e415870e8f4720ac3d1478d90561e323adc82b0eb51ef640587bc8e63202c398449f9042127a3ddc821103d03ee41680fa8f2720b43dd408b9062022a38cc7930e311ebe3c987f88f571e4c3d547238fae1c8a3d6c8290f591c36414870c8aaf1fb42ab47ad8fce155a39ac7ef0aad1c9e3f4855689f31f5427c449f8fa6127a1cbc7ad072d1c663d7839681f71cd407d408b8e4e022a003c719000d1c4e3898006a10f169c0fbc1c703ed14d62918534a06f04ec0cac529032914de29185368dfb149c37e4be18d5a2f825d8c52917610df6290837c9f1714bc7c54f8789ce421a7bcc5311ef13d8e2978f869ea3073c7a845538392154a7a4c1d11ec527962cd89e4858b0b147a44f058a5a3c120f7c1cd03dd0e161b5838487170dac1c5410188ea04020ffc1cf03fd152629585488a8f14ac2a345458a5615122a1c52b0a85123e237848e891311bc244448d88de12321f7c36f07dd0e1e1b5838687130dac1c444258a5a10922a5c52b0a950e961b683a4845b074411644278a5a109a211c52d084510a62968428885714b421547038a5e1c0a383c52f0e0d0a8e0e982a29dbf074c76f41ad8a6206b20d3c531034d3b9e2988ee6835314c40d441ab8a6206aa384c52f0e11409e1a2903686830d04813503f8d7a19fa779c5311de53fae36d86d9207e1ad47f550af813e03c20d7c531035d42b61cd84bca157177c36b437d88de1a7c1be4f8b8d823e2a854c69f0d1e18a283cc10f20f1429e30390128de71a8437947e3868a053417b47bf8fc61efa3d9c3911e0e0eec3d987baa14b05140b747c98f920ee27d0c5231f411ede40584990f6e0ef2851c141200114e62918538a14305747b686d2a13f06cc7d1509d8a5606cc7bc509b823a409284cc529025e065284bc44f0cad42560818fd28f6b20843da505da0ba1b62849c6990dd51e8630690928e971e843a550938c0e15ca848c51f201d423e369881b105f20c4293882f0df120662958f868f0320643c0508d814a346a845c6bb21131a6436d4fbf9f7e12542498ef4a10f1aec36f50858d321b62841c0a51acd420623a84bca0ff1ab43694fff89b63ffa7b7c53106963dba83ec09f07fd1ec63e087b088fb11ac23e507b814a112c6d250798d0e3e6283bc51920eb04347cc4f7f8a523dfa839c5f1202541c61c883bca0df1f04396502f8a3640ba836c659103e2084403474d8e9a20c440d86d29ec31a5c7b04fe589b23f92835c4e70db541a60e682cca0cf1b7c2d884bca0cb1adc36d506386e60ee23c2c7850e2f001c3eb87169efb0d1c7be50618a2a05dc7f1c5291fc53ffe3518ffe9e77074479d448b88de1484245505f9dd62c1282ec65b0dd5416e4d680a516652c864d080a51641416614a82cc9dc314a419b8ee0a03f14bc80f505788d6040c23f5055816602946c747338f421cca829c6670ddd1f0641887c0a0a31a64376504f8a3e1e0e29581b309c2151a0afc1d10f05055e0af849502ad3f962378fe4a09b11ac26281130d0e146423f504b814a10d4076480990162022824c4a909761b6a81fc6b90b9a1b5a7bec2951ef9121e291903e86fb0df424347058a5e1adc382477d88de1484351877ca08b1bac82286da9fcb1a5c7f250478f2a0d5a803c4c7200d3ffe23785211ffd411630686071fad410e1928b02a083116477d503fa022400a77ac5271de940ae269902aa07b0564786c51b014a1cee39d8f0d031d40ee80c86d0a0731a0437650378a6205340c181aea06b17141de503382060b3a818c5210de140be052818ea05b045c0124f838996297c3438f82a057056c7b686d085eb0ce42958f6e85e70bcc25d82f4a053) (ReplayFast.packedGroup 6 0x2c1c43781ba943b0cec1ae4a1b889602943f449ad821a1fe24d0c6531625267e27185df07ad25ae2d981fe90df0cec8c947f38f5a0ea43f985c88ca7194c587486d867a45ec376484980160202329cb07144629fc50a89ad036a2124329851f157a1aac09790f3144e267c19c82950dde3f1418c809b02bd194e3298a2509be422c50b89a10d021aec36f85c10a3e435c216896b10de21b456384c31436174422b8a1d01663e2450f86ef014a17c430e8daa958f044c28c847f0f9a202419c86ef227a0d72329c51f0a3204342638ac1131a2b3426f90d70d761b7c4d0842d0b821a0423f87cd10120ce4377835d0bfe09c4329861d158e115c5628ac3014a4322560c51f133a289e81c88ae935b21241a081b5144e26b45678abf915e26ae28f90389343137c7f748af825e05dc263810d0a323fa423f87c70f9e30543a58fb30325212e34090a890932854263810d0a3e14640da863f109222bc56086b113422b34184884a9343043428f8519026641443768abf0d02468a457c4c7021a147c28c8177025e26844d584c7021a1464457916a9343268477088af8e9e3c4c88886ec9093147c0da8849115e22c45608acf163e2c6c5664b1f8a3e45da424c10d0a3e14644248b2b025e131c086851f0a322c6c4d5c9ab165a2c7a4d5c12f02ee13742a18b2108ae063c4d58b229637131c086851906122c6a595c6c9098e26848d98b1b8d5a212e81c903a909304bc263810d0a3e1464424884b16362cac596c06d20723fa258dc17709ba150c5988457014a433c59b49ab817e3dea425c12f02ee131c086851f0a32435c425905b1666063c3f683730e862cb460a84571672064a425c70516360cbc34081951f2211fa424c51f1092212c4d589ad22ef137c8bb4a2394462c3a59dc10b061e1fe2511ca1516222c1c53f91b50376297c3ed8f13144641348d58b02944729fc0868b3b0a32297c3ed8f1308fe2c1c51191b5037646e48dd82b7163946ee8d58b06a3730cfc086818323560c6c14f81251bd546d65118b3b14fe06ec8da8a14a36f025c01251b5960e2c448da8b0506122c528daca5f0fba3f6408685190fb63c4c23f868102b604b40c1833b063a06bc7a485f50dd546ce4d0830913553d0e19c835c964b162c3754b1b8db21bac2c586eb0d6e44743814a23960e29fc59d8a2303762c6c52f8b10963714643ed8f13164a2c6c34086991e8611fa58dc14d0d760cfc58d82fa9e87044c50b4b258fb63c4c0a686bb067e0bec28c810d08fe1a0458dc6d9040e0d72511c51903763d0c5118b25021a04cc8d986810d322c6c7cc51b38c7e46ca7a1c5190c7e297c3ed8f13236a11fc081810d0226285c34c82d30dd6165c7a151b58c7e1a048d9cf430dd646c62c586d8a35f170413886589e87060c19d831d1e861baa8d6c71b00d2001a8d5c33f21dd46a61d587d08f1b1e3419551a78a3e0ce47d786ef06ba199c2a151a5a20a103a8d1c3011f31468627f8542a3334664375519f8602056a8ceca5f233743d43ec51998cca1b628cbc03d071946561b7850ca3270a1c1ae51918a2214da8c7cfc114bd05ce0b986fca2ef1adc38190650dbe1bbc34a868d0b5a45da58dc301163546362e08656a31712ec0d750ed80da171487651898bf602741164faf8952129c19c8faea30f04bc087830102b63e6439b84ef182a3b828c2c78b0f121d548c1c8351f49460602081eea2ff1aac368517d8baa17742b9517b8dde164c81190730e0d45e62c986a6a2ef17c42b95121817e448420651758bca1b7a8b9c4f507fd45c60c881baa2df02fc0754b39817e2ce259dd16f1442133459d516f898e1304511462f8c6218bc2b9516d8b2a0e220c0c025030203140d3516b82ee3b828b4c1770329433e05f90cea1b702fc86d516788f6431c2015019a0321b32893d12703254596825864307fd458e3f5878ea2c316641c24f099e1214e28afc8251f9e14e28aec3030da1456e3dd86d0a2b305140b851578732108a8aad1190fb5454e27983fea2a31eec3da8f3ea29f1834853514d897605b28a5c5e121093bfe1c88efea293139c8a3c5e10dbd451628884c108860dcc86251438bc21b62865d0cb08fd450602f81fe87d30fa41f38734a27f0ed46a5513d84e217fc32c513b9f8214da89cc6b70e0544de150867ea26b02946ce46018c020ffa899c5db0ae53f2605c80db1f9210aa898c4e702dd44be2ce838ca25b12ec0b8512b8f861f7a894c14102e1449e24d840aa24b10c477f51238c3a103c206849b224313d40c9511f8732119288ec5f10c29446e3a2818ea233029487e511782660c24803511586e20fea81dd03b08fd444e30b86f6a2231a0423f50e580860e227f4cfe908fd0efe2688681091e0dc41df90e50775443e0fd86c50b7d44362f285db071143262688373021a432427a87eca2170d2481151098102441e00a8120a20b1f0c3a950578d02415a881c30f02b61274368510187ba43fe25b86dea1fb146c3a28793031e13d41fd50fba09a1a1c81d42998d7e0a6433f50f989e61bda87bc4f70df101f603e837f07b143d660a8fb51f4b3e9477050f3861e1a1c087902a9017135440550f18d023f4a877c1831f8943b686e8f6d20fd43ae0c181aea1d3006c0904f3b812e3cea873c70d0eb1439624d86cb02b9438e01b80b100260202870c6ab0df1))) (q (q (ReplayFast.packedGroup 6 0x25c92dc05f01a54966270854685c7139c36f42e185c61274170525780563b7292ac5f504b23d227eac5f10b7219747ea5253805e3b72928cf45071200f410e524f879a3d12926c391086e102a925c67b0545480e01b920285db03fc17682a28573376c70182b91c3537be6f78e5905723aba924c4d90a421a5c7e852478c560e7c21152458c2e10aa921c3d10b1e00f41c5516f886a45ba787c47f1e1e40ba8b3c4c322cd49062c585930dad48fe26482928ff715dc3fd523d80be47d2895c4cf0b8a4542204c43d0c3a48f437b8493093214dc8958408a47b20dc41c87c31f9e10242488536a47700f42c783d1071148de2fa859704b6185218bd23723760c5c377856b003e487c11691e2a47309648f15237a3760c5c2b5855f0e0e0d7432f9236a46b24d44438309246948de90f8614a46b257449a888720ea22a23a5c4d30a32043423f87cf0e3a1d2c88b818f0146215a919c8090fbd48c6290838ca4570e9c2f351bb83a2074c18c50c38b2a166437550738886430a736ce6d1c8609346c74e6d8486091c6ba4317862e0d7271fc00d015d38d671f8233048638d271fce3f046e39b218bc281062d21b64de80a517091f4e1d38378862f0c5c8dd922b23c641ca18bc7d32376408c592855b0d7a12ec1a091ef1e9208b418b886d035e006c28f82a306be1a840f481bb05a6058c10c522fa45a38e41268d84a45b08f411b8d74a38708f411b8d709afb35f41268e32a377408c38391bb202535ce6b9823d049a38da6b9cd81046e35ca3e9c7070fa646ee2f885f91d3b478c37747d3a0461b0435e834120261f4c77486ef0dd6140435091c28fa7408c2538c0d0e0e0d0474e835d0fa647d41028009002a46ec915c6a123c61bb28ddc35f204612ec253870520e646ec094850102de06bc0dd52298016006c09152278996112478a5225833e02540645021a0421bba911c1e90d420b32910c25906b9487e140835ca43b1ccc3f2521b814a03c28bcc1b71031358608991ca9abf358411b8d5e93a302a405189d0a0e7408c25387070e0a45e43779073181b148434f8c0d1fa1092e7218d750496397290ccd691c5609047034ee19dc21b4a90bc01b0251485690a8309060628a290aca2b061e2cfa909c03f02514506007801120253a762dc914094a71bd474e8a52a4234844225845514c948464ba844912e1483e2658538835b14840d6520d8a421834905c69f0dd12c7e2f18b1ea413144c29b5207818e031401252058086480e04680aea403024405751ff899a114403682931fb6437286cd0d90b9147f60e781cd042d47ee0228049091147e62b2856b0c6d47de2ad8636a3eb07fc36085b90e112cce09d86ad09960cdc599919ba33614e20d6c6ef035a1bb284ac7bb1fb242527cdc4cb089e3e6c7fd51f3838e072c17351f1901219528f7c3190636061c116511b8e9e029428d911aa3db134c0ad51eb89aa14742a350ed89a643b284ac4d3212a2f828f4c4f30811425684a815aa3cf3ba437751e59fa63f4407e80470241478e280831c82e70cdc0b9916aa3c33dcc0ff43ed87da00928efc50b035d453e2f983ee9e1700fc021848887c3171476a41ada29e3c2a0a3c147035a06ac0a583e0a193010486451dd811a03328edc4cd0a7147662e491d78f5e1d8a861c3730a223c1c3c990c2a3ab178c33851d383060c6a8e8c1830355463e25484b907b937de8c790369bab2f847c08fa09ba715a435341a983520ab46e941a99baa0af46fb414782fe051c0d450cb8a22432a859c17f2165473e0a38fe6a39b04bc56251cb8982146422580a50a6e1fa43ed84f50f263c4c1ff884b08fd47260998ac4a38f04cc3fc51c588620f9420651c383fe0054151831aa1f7131487d51c18c221bba8dfc3290ca5456e8ad8750a37b187437e51bb8a3e45e28dcc185054545e681186bd0dda45e437750c18296430277bc10d098e05dc77b51b5855a0b928d9c10b1bb546960868ddaa0eb14640999074a34705dc84c519f8c221baa8bdc5690c29066e8d2819aa2cf145c1b991669ba70aac6e94ef782763bdc81b51778c2209ba6b6cd6d048608dc1268d789adb44f46b6823d1c5d44f611982471ad5444602290f38b3607ba1e9c4cb07a53ede3088268986704bc77b909894d3011c1c64a538d62294a2d8c6fd1f6e14da1e9c4c509a629a21e3c3d3078e12f22d7c5b10b5e12f2536ca6d099a30ca863c51707fe431c23f4b258b1a2c927f0c237048639c2598cb31055e3f82598cb311cbd433e3588a25944a14da864c59704ca07ba82dc13302b53ece343851720753e461b9847c9ef70cdc5ad4f158da23b867c085369d3b1aac3568a549b63134c3dd8fd90da612740ad4d1d8cfa3b7a59cc45b0a912cde12e815e966713bc2768ef496630aac74e4b2d850209ba595c22b0ae52c8e26e85469643354468e80e11b612c7e1cc845907bd2c6e22a853a959b01fc0a28f168ca7194c5874acba32e0f5a562c10b0ff12b0e0528d989583408c38386bd229e18a4513c6a10dd52686085919e8ca7194c50a498d86720a548104653960e26840da8a7f0ca6289c28f90911582263456186ef0a3217fc56280a5088e4322563c32f23252afe19b8b04944f06d44d48abf1595289641787d8943f3c5482649a1943e2682095c10d1bd50496095800d0249288e19c9192943f) (ReplayFast.packedGroup 6 0x14b429589a3134a2cd421d8b28934b10fc2288b26934714b429589a7134a10dc4d14b37817e2672596c4ed09ee3f8a55fc4f51f7d1e06021864f8b2a0e32041c9db17f6111c5fa4001810600020fec56b045900060008575160e07f464e864f0466092464d87751949193e64e824718ad101e03380f083fb14142039269080e33dc0fe8b8e880f00043c08b3724aa17d493e91ef045a0a7400f8091165a193c65a8c7918c6093493e8cf50a5a14bc5868b17080e187467986671625193e59b8781157e000493e85f523de0a74116801f165a02443278c72965b08345964b3789f61bba55fc0010a5e14c455e8b1704f62afa596c5f503a212c425982010b2e16fc2b94781995e0d6404147798d2215ca3bbc1d303a20c7a3bac091166d1dce0e38f328a9b08dc2a6476f997a335c1188ce28eb719dc146464f849a32f22baccaf069e020a2a9c4cf20e5154614a834c8a9f1c8c3b044b58ac2185222fc97712fa26244c58b3313090f5609790a087a3187454642c795aa2da405f89b284fb0cd419b8b5284f714147e241fd86b232ba017c4fb238100060fe8001045e0a940f08281000632f4017875b0eee0d3c13d8ce284473d7461e41fd810632ba0fbc4c917e5020e2958531037d00ce0fe82f8800b014493a4001845e2cb40008033054a49c401581d70eb61ddc002404d80a207da002c00504fe4984686403380022cb4138927103c20a940198269045e01346698c4b045e020c642854d198e0824682857d03b21d643b78f54809b14b42989273009a334411180cf1901088e939852d0a5e15347968cc4810714b429880ce809b14b4298804d058e033c2be81d90eb61ddc041822304f90b1e296852b0cba1192041c57d03b21d6c3bb808304fe088e3288ccf18fe1534661404d8a5a14bc7964033800249c411782a500660974636927318d615f40ec87590ed201349328c5a809b14b429885a703ea01340298c51012e034a019c001165a49c411782a500661d6c3bb822f0a5a14ac111827d0c7e49846258d090c9a193c6828cff07aa119a113c52d0a5e18e2111c3530a620d3c259852f096a0d54674834d062633b493282f8806707140ed81d703b23d5c019857d0b06314a041c35519d6037c63b4001845e2cb4152927118e61dd4000825d0106088c624864304fa0d546224223845e49c45968c73054a1dd4000825d0446089c13e42238a5a14ac31f86430c8e088c23383d51a05089e596852b0a620d3c1aa81bf193d020e12e82a50eea08bc29685310106088c13f80db01ce49aa111c6490c8633f2041c2a5045e1dd4296852b08ca18fc13f800581b6000e296853124f100061529271165a31cc3ba827103c208bc13480010eb21d843b4876f0f521c8c0018223006a0b1c1e8845f076615d42968531199e17bc2a9822718fe020c002927524b6330a22fc52d0a6215d422f80db01ce31fc04680cb009a017c93a8cc288bf09fc0378649000a333c2f7822687a3019c29684b10a56128c1ec83dd0cc61192163c22f044600d42c4877507a20e9c2a882c687a308bc2a7837908be08bc2a7852d0a5609fc2ba83d10876114461045758a5a14ac23043d18a5a14c41e8454f8a5a14ac298845f04fe11841e8852d0a56112c21a84471825117e296852b0a6218fc324845f07a3333c62385ef0aa6089c63f808324c50b1e7ac8c4119a20f54667864904fa0d546654223858e17bc666400380020a94021859507120e9c1e885510005000615281d700020762001c59500860e2400185ef0eb21dbc11143d1854a0e9c2a880030bde00ac1e88f5f03ad000e668854f000515462be86470b4647640ec43d1874e0a9401581d70ec61ebc1e8857d0c8e168c2e443d187a233442a7c3cb199e1924073827e87a3010c1138083015d0b1e2968531199a154c1138c7b0106001493a925b1981088e02183890446000e62083d119a100062c3857d0b1215442a78575054a009c0008003005600cc62f82270ee61e043bc8c9319f60b1c1468ce48ef30e243bc86e11a0e48ec6264779987e0f4464a4775838a08bc3bc87750eba1dbc0ed81d703b2000401580330aea153c2be85870b06314c12e822718bf33346468cd5090a29a2629cc971a052cb66718b2d04ae31ca61ec05324e92cb66718b2d19ee0a949388c3d0eb21dbc296852f0a622e3c1428359019e3fcc1178cd70aa632225c7c52f0a62499c1a64b2da4e2078411782a50a0a14bc298832f063a0c6c14a8b2d18be097466f858303b21d7c3c88b8f16c62b4c19a832a971f314c19b8cdb05b632fc92e8b8f18e9314e152852f0a622b94199832a965b096412b852f0a622cb46298ae506663192629c3370662314a596c52f0a622d8c5698b2d066a2d4a632cb2d15a9314e5968b72987b071411781db03ae076401580330afa161c2c1927b192e098c6328c3d18a6490c6374c979892325c6858cf924871214921527f80a607d293ec52d0a5e197c31c527b9a06098c6355279819e322293bc71103e949d62d481f4a4e714b4297865b0c712e3e296852f0a622b945c780bf138149c60f08cbca4cb14b429785f924c949be0bb8515031d49b63ec9190a4d7033c63f52678a0a499a8c8c4c1232149a6197831ca4cf0a5418f52658b7218f2931c05901954986296852f24bf18fc31c402f805e075a92ec52d0a62)) (q (ReplayFast.packedGroup 6 0x25b279fc4451e7d4aae541810d145149a619a8b50a2b73bac356830722b5273e183830d062228fa3e7c7330f9d27164e28303139d3cfe28b83730b8a3cfa797cf2f0a191be63e387cd1f6a1ef493486f89a73363c69c80d51b7d2c7e03f8b1ea15b1b1485652a984f22e62953c81f02dd4a962ca83849e7f133c79f52a380ce05a2950c145253f01fc78c47798d421de294ec4cf0a2e0dcc23d86cb07714a3622d880a8e530e6422b84dd15960f5c2cc928d0de11c463888728a0c71114831529b82060b4a94cc4dd08ae150a83ec26904ce17fc83e4f3f88f61f347898f25103a3cfa94bd29114413ca679486d0a52b0cd451e4f2f9e5e0c741f7c5fb07dd4a4e21a8f06a5230a5459b50db888e0f9486d4f6989aa3da27c8c273162d2e96187830917491f2628b85c51f221f247898499103a3ff2947c4d51e1645ea565c457073213745658ee2a51b16542c583d6a51717145d952898f320d5a87bc31109a61aac19a90f69e6b1134053860307fd1ede79a80ec87ab0f543db873c900318b422d88010a854a1e36187029edb134c03685c502ba3db424952858c221bc2941c6ad060e1b42940c58b0bcd49ee3cc8f7586221eec7ec8789199a2f845f98f7505ca0ba433b80f524f549f60f09176a4f70a347a087728eff1d9c3bf828c8aa30c7c2a8831ca4f30cc45ae52738d5a134c3ca87990f0e1eec7ec82e517c20ac40ad52718dde1bb43478ee89c9b0af472646c78aca15bc3638d06a4d7157c2b285e69ea3084c7a8821c98ef15941b6856b06de31da81dc4c5207549a627983faa4cf051417d526585020d8a931cfb50df949861e683cb043a44be024912ea4bb0e1c1c28f45007a163c10e525ba1860e12921c5931881489e3018658a413461419b82e4a1ef1b4440d8c151f6a43dc84c51ef808a41fa8f4c10323b3078416951c3811a03228d7c2af1d2d460e36286bf1dd145ee26a8f6921722cd28bcc55d22f545761218e5ca26707340e88266880708748be913287fb0ff42758402a2a70ab474b514d8b8a3b3289ec4a709520be2899c21d042616cc77850038796400a88fc4a709520bda815c12f2055444605f840aa1df0c3c355902aa1bf13142698a6a80b7085402d821ca1bb1664021838ca1af1b0c38450d39d063ad43238eb08947128c28650c58b2616542474c17898a133c60b50a18862482283fc59703dd41e6114831c8d9f0b94174828d0b561b3a839c751230541b618486ad0f761e245f082e50d020a2c167503f9ce2090c71c501b8996144c3438f54938f110c22589c6a02f0a141ae46098c1215ca79ec4a71e793fee19e835c9fe7132c29c87dd0f763f648814fe387ba447c1ed4a698b2a29a27d9c6ad22b93d56221837321a614da799c42708560e642344f2f8a5e3cbc18e4ce9861e33a2796c339052a0d7417982010595016e02d81fe9ba7156c6e94f1d839a0b2a0b5c81f02d5382e404879a900b201432c4ce999d212747054f1b8012002c0644ee389ba115c7cf482f866a20bc24a8f2a9d970f9405f8193220a102a704d06d0da535f609786ab1c1230547da8d7c900b200c4028fb50f261be4745c4ed22a5382e28b90789c130c44269881b0e6e1b441608bf2905f1aac19a83571efe1e5427b882e9afb0cd487084f72131203626983110da50f5626983d48f7f1efc4064d15842646bc10c4d0b9c8208dc7374be38d5a1aac5f14d0983c2084a683c36d08e212f2682c6030ca90a6e14d81009a071284257816a820304fc0804cff894e453267ec14300c933ee0e981cf05f133e623c8ea699ef0f7c1ec8cf58b1e0e324f8c4c5202d228e2268449086627c244cc8a3114a009236ac89b11320092367c7150aad124e36784930da933ce03f816899db1b0c35e82a299d7137422b854499d3134c0878fb299cb149c7da87d109e2438266fc5171f21336e28a919a934304cc4d04cd589923fea64bc4ff192d1f2626187c899a7132478e4c418bea3102536c3d314d93346121913c80fb135c03e4ccf868e3f12666c4d320fd11b626990dc81f711b407d471986d21c621cbc369072d32362978c8c9997137c8324cc7868a43ba0edc1c503b533162608511218932960a08ca4966b135459a4cc389c245e2164c2c92221330628f90d686fb135c1be4cbf853a40fa65ec61d23d21bea1f6c429084e0e841f64cb58a6a113c3ef8caf901219625c7c29503ce2e3a652c1b11fcd327e35e86290e0d32762378f1a9937143464bc09921bd3256361901a989b112c2018c4d2321324e1f2924c991b11c41b684e70d6e12f2644ce0b06a20d4c7044c8589aa14747e84c818152217a63fc843114a228444f80a722cd31ee03f8c6a98f33b2474586431d9531de31a842a98eb2434637c61d123931b6289922698d70dac1b684e507b931968e18d7c98c712740ca4c5f850e178410d40b58022007c05a4c5b846e345262bc28706c507560ea824f1ae50c5618a850c98a713941b5836d0bc63b8a628c52f08e20db43618c46989b1ef43ef499f86d60db44cf4c4b89ce422a624c4e708e20db435d8c47828a12f2622c14d05f5310612c8614987f1a642739064982724f41b9894097eb25544a4837312bd2fce18891ec971f0bcc0fc8f5306352cde0f082cc966b14742444b298ba644ca593c4e11ec5269e59b8b0c934b14ac29881ba9347) (ReplayFast.packedGroup 6 0x52c0d7415389a2126c0a983bc9fcf06d47f350ef89ae4ae27f3c81909523f9a2a3c547162a2c1c0db8a7f142a194c376812f0d021a8c581810b21dd151e58384df26724cdc2a35339960e147498f81b70ca54cde0db8fef0ca52e3e19c8b8ea6432c44651cb05162a4c8455e4ca19942328c286533589960a4a999c7c11f6a1032970c10325c142de35c86b50ae63e2485b53318c5a44e2997c5f506390e8621184270742032298dc243049e09346c55277869e273c52451658d620ba287cc513089614ea837d06f209542fe0d98141217d103e03f8ee2881b103c206849921f140363ee86ab02660ccc7ba4411887e4c2c3ec931b24ed06660cc81970936127427a84f70822403437f419387ca10d405f851b014a05dc0c992d30e9e1d4c3c9873122c94cb61da83789bd3096c83f4ddd9bd20afc6ee532b933a2c2c53f80b320094ca635b9148a64717d47a45321a64629fc5998b1702ee132c5818317065e4c848048a15161e0c24993c10d18654c9622483f8a6474c8c4ce82b5099629fc28a85390fb61d140bb902f16154c8e9918a1514fe4c8418b8b170996145429c87dd0f761aac50f8b0f0a4240e4368532394fe2cee0978b3aa643329455e8339067a2c145998b1699e7040c679531f86720d7a98ec5150a71125e19a8496a62f051435d8cfa892f3ed460a8496a6171f0460a930aa4ef14ec14984eb263949b619a8ba5887e13be5d287d909dd325e2858c968203061408051378d7e44da60bc4cb182d337e2618cdea12b0c2484a4fc981ba3f225c7c1cd171d3c3e28c8f0ea207134c8815151899e45428c3c4c7230d3fa62638fe88f6710bc3d94faba3763eaa36bc5d10dad3fbe26c8feea2270e3c24c911308553fbe34b8feea1ff129487f5111866a187437d5105827649da631c43f262e49b25f5c331066a2faa277c0bf087e318c14984ef09d612440cb910522214c7624a92d2a63713bc29d52d3817e4b4c2065121817e10fc631853b065e1f643848c150f82185c8905311a1ea4c4298cc1030fcd3e5619a8f94a62f10fc5d24497832e066427b8496a62b114491f4c63887e14ec5d287d88df730547da86fb0dfa13dc63153138d721b7a988c7d90a754c3e594821ca61b3f6c0ac4dbb9aaa03846dd530988ea11cc151481390261a2265ec6fd093232f296ec6810fcd4ace033882c965b133409783370d62466c59684ef1de949de3588ef4a4c7160439a51c58032007c1b680c9084942de2eb86d8974b1f0460a80bf0332065c24d90b6949b2e94520830314993ac6186831114953a9e75383b51d61463e03f85e3231d4656096816ea31f13948c7816e80a74b740294f1d83c20b2a0bec0b92389014e029817c93b311c48ca49d582c6086a3f0c45505251e2e93187d88e9b275421f8bf08b6f16dc31b468b88a210dc4ec4101853e0402328c1d31e3913a603a8f18875b1a1c7d94053860e132c09d83310fc20d5c356827500a614e414984ef0ca21d345d840538d5a04ec3ec87dd182a1e1c3dd819905d21b4c19680530b4e49dc3c7417d89964acc18383310f1619dc09d86ad0a5205f429c8a5f052613bc2748bb10ea21eec24f86d3075a15e42d2868a82fb0c1c19886ad02761f643ee8c150f0e1eec5d8819905d205f436952c5825e2fca203c40702dd448e05f91229e23132c2e292f7089e1f749628f10a2434c2421f9120a61702fc985522784ee489a682c2771a093fc60368ff0a6174484984c49b081d4c1e29692471fe949d621f85130a6e1f6460a87c1224d3fd67fa8572a24f0f9405f9126a0331bbc376860d0d4d32d62e28cb49e131454784926e88ff406423f439f873e12f250fca1f14bd1fc693a85a90fe144b6253912ca60b043423f53038206063a980c1030ef9327e9068c9ea5ff3f4c24784d71e89327e64f90229fe7144408786871fe54bf63ec8c1525033bac51546e99f164a0477886e8a5f70c4451552c9a592383297cc1f900c91e763ce8fcf247d4bde2278292a5eb0c444fe52f386aa38323fec7910ff9425e2e29096a5e3122485c8fd2a5df110c94e5125872248fc3ec87c12249457e1928b50a11f1aac84786d309da457a847c6ab211d4bb69758a908537045414d52eb864a2d2a974cc151dd6106e1928b3e874b1aa425e42fd828a1b0c1a382fd0e1214bc237852109b6314425e8f530b6e0e9420d850c85fb074c0e782fca5cf09241ff4fc19f823baa972d2330cad4b8e3518f68a5c31a047b44a9b8d1e44da540ca9b06462a0296fc32714294b7618684cb06624acc157878aa5b7430c1c652d98d4640c21ddc391085e0eea96bc703197e18a296ac5950b263f42969c7c50eae064a968c3eb08454b3e1f291149df304bc77c81928f9311143e452cd869a38423f6c0a506e61fb2965c02b03b90a6e0c2829aa5930d5470d52c780f204640b44f41866204ec7bf48138f5a2042345c68b102617223dbc7b7032d05f60be80530b4e0a347a081f4a58b040c6d852c384520c7a960c58903bd4afe1988a84a57b3dd43a852bb9e1602ba95cc37f103e3c2c8fd804a90032004316845b09fe108c25b87029dff10bc77f52b7862230ca95ac31114514ac627085448f171ab409d82e50f163f3c3aa92b0a5674a0c40d8825182a3f3c958cbb109de14e278ac4cb1e294abe27983f8a55b09e44d84f239e46)))) (q (q (q (ReplayFast.packedGroup 6 0x161440943af82661ab466683af08d94e0e35f82a105ed123608e848c9f4f1f0c7d34b11860e2c429c0c13b230a45928a3c4df228d4df6220937ca6ff1a747b44cbd9f6a1f0430e844119794cae21a932aa08702fc13c81930936410a9bec33503314dee3dc83fe881b0c342a341998c3a103405f8198a1b31a1434190d8a6f304bc0c94fcd821640bc7e684d0a0e305dc838902e9fdb02e43db44d189a23fb286bc34b21ad4dde0528d94a6eb129c3814d51814a35428fdd1fb21e54dce34088aea6e314cc17a536f839e073410a532786224c9a9b6c30520e91f3e086806d19be1f3c90d51978bbe139c17184b70db20f5c1ef86970d2a465a9b5c0a50d6245ac09d83370e9e1d443a2878924de0ab415a82e4a3331ae42e686de9dcb12ec772807f0dc23c62884c699233100e601c9108a6d3023476d53678a42136434b8feaa33346641b153659f9a401a82ac02d20a9189631285fca64f05dc2639326a6c713344d05361836a3e8a0cdc17703354d7e0bb8c32a6bb06e48f546158be2197c30a43a18742033a0f9c4db1fa103d607a81f2a6b70144843475b81ea1d6a7b5c7ab0e4a01c2390c0710e421c943d187af06f2180c2e446658cca3daa6fac03d22d92ae611e824d1be925c64b880a70152259a4b8c971014628024f6c23d1c0d26264c480a3014e2ae24c4c9ed0152262293dc22f01650f5609784d306221714229806d07aa402a939d27324f50ef61de900aa4e704cc939418182824b1c78b817102da118c039811503012b161858ac4a6b301fc10c5095823a3da241dc13321291f0e19a86fa881b1d5c41d87530f8602fc30e840ca203138c880535780be03328d6c06b23593bde0e181bf028243aa276c331060a3bda275c2dd05be127a21bc4cb086e13ac92687c10f861f6441b853709da4382275c4cb0d5613cc2758a248f3b1e741ab5355821a11f29a9c33520c11e2e3c58fa08263013c0988158a65b04bc0bb83351de94c1628c9304a18f13d4863532b814a449c396916ea1df047c87752cb802602ba949c519021a063a7b2c6b71ec94a2628d80a525250efe1df810302ae05643658152a4b3148428652538d721ad4774517580f205ba8b9c4bb2111061618c831d030a492a85dc5550a7541c6893874281d302e40744abf87fe3a2c55f506f9fb24a22179c1d3039e0bca82ac57b2659410e1f2906f081534866908dcaa07b1aac37e4d219a420ed46e3500f86921c127f4c0a522e61fa27d8d3090a193c5e03f8f169eef1a1c187903a9e830a5419c8831059a08041ad4d6381aa0562693c1031ed12c460bb8f40961b074c0e8832087730fe432083b89587026406649f19ac6035469345f78b0e4b2a2dbc4bd0bee16da2a3c6ab13e10bd658882f50a8e2852025c1190095151e2708547134f147c2a14547a65606dc0d98a7f157a26742a380cf134e2c2c05985248a8f116c82a4525814a355a17acb1114fe151c58382f5162a054499581b90a4a04cc58290430f670d147d8452585ea2c546608547133a0bd458a84df085a2b0c58484d100da3ddc22d8b0b161a146c05285250f662c3c1b892489eef151c82a4ef98d763dda292c3910a4a1344235810d0a323fa40ac86810e6e1cf43e88f250d5242ec8384ac3a656150480790548a8f0544995834f036a194c4ce8abd14fe202c28e812f0a8e0bd458a8ac3265629fc0da8abd02ee04bc4ce84d100da40f45854ac394fe0544995834f0ca6040c0858f690d3a2c0a17ac15126562b0c1a781b50ca6267455e8a7f1016147409782f50a8f2c24807845716262c340c98b0a85eb05449958ac3069e194c40581b5157a147477c8b050a8e0bd458b4ef9a65626740368a7f036a2af40bb84d306123be44d3845b21da2c4a148c29120f30d240c1831c9587267453f8b0706222c2c0598ac2a0ab29fc5858b13160e2674144827920a9393635d91489bbb37741608e4c867b0ce476f407b867a0c5a03ac07500f6289e0128f5320f118363068a268843189c8ab419b872210ec05f819a834f139c35b81410a6206cc92c84fd0a0212f489c8421034d35ce0d98d729ebb139c8ba4edd834a033a72bc02b009a3d7476e4e558b06094492945898b12395c2c08e548b1316242c18ec0a6a3112429d534f83760d7a9a6c6b51dbd4d2e28f905080a72ec40bb8052a2f7184484950e5828601d478b415b82660c240ad50c58a3e1bba40fc81f25e13cde28e881f22f51a6e34d91b081133cdc0444fd3a18a123c7e984d721c935ce270854a844708bc30a41dd844607726b5cd7304a608fc6b541f385b207ca82dc30520b54d2626e8542a0171344805534786860c5a9a2c1b724b1449e3e08c1502ee449a904c6b124114d0e7f18468a6834d046f082ad1c894d0615e82ab1bc94cfe1f5842aa67b005400d80cc9daf191c3268ed6a67718749994ab38a22144c28a8ab2a67307340e782129dc3132c770521d8a2a49bc3a287db0a753e0622580a71e8f43e42aad21d01d90a461a4818320461c1c25d8f3b035d07ce3b48741009a155414841c983923d1c0f945358996171429a8f810d994cde23a846f02513a5674786cb1d2905ae26d811b02d54c6e027802901aa01ba95cc57b0ee60de43d18766a317002c066424ba636092a797c349030614bc7974c9b9936462a1dec49509360ef291ed1f5247a) (ReplayFast.packedGroup 6 0x132c8508307086214cc008801f064a403443a84e511e20fe405789b908c24dda1fcd145031a154a1b2c4cb06ca20fc4af8955115a0f9421890a10fb21f6c3ee87c10f263c4c3dd8fd9209a24b466389370d5a0c1c94191170da61a0c44484e517ea25241fd83f91dfe02a43fd43bb8772066c26585310d9223e41dd895f12aa42843ed87dd1e263f64456904d125a331c36389370282445c44443bb8772066c47c86ab099614c436480110046007c00c88bf0776228444c90a10fba1eec44b86c7113605041d6900d10d5225e6638897061a3e0a1ddc8fd0faa1f6c789904d0fba3f641dd8cc711bd0eee29886c90d8e04b40a083bb10e922fe26585310d9224f444e894121421f6c3ee8f131fb241344928cc70d8e04b40a083bb10f5223677b91d0907b1f6429b43bb821a445c5f9892e87730d240c1910b097606bc00f80190199066e1dc88b9122a20f447c888d0776304c4a386b70e0a1c0c45f8d7b065e185c9ce812d113a24ec0cd885898270eec41e89151f2622b4661851f0dda4e6c4448681115e219a1ddc83d0a3e0eea4cfc1ff18bd252e05f885290b710d4217885a87770eec4cf88f9111a216405f80190772007c065883d122a0dac4a5939d1276304c6e4499fa71e24524a5c6f511f215ac2b289450c6618746e843bb922a20f41dc88f9003e00649a280cb27260eec4dc80bf114a004400f80af0a4a252a1ddc915107a137c2a1842d268a23e44cf886b1086131c05f88a118de1874454939d0776227a637c8f907ca04bc41e92d302ea11c24cfc853002220f448a934500464e4c09180190772007c06588f9017e02bc29280bf1b5e21fa238c52b06de11c446bc51f0a1922fe9d08914911b20f448a88950a3e414419288de87730ee4482888b8a3e462a41ec3b91209171e2648eff0f8235aa1dcc9150b8e0ee230fc65d1b4a035c74643b98772006400f80cb10a614cc47c836b06da187c23084e30bbe0f7403393bf087e20f4461939f0a2613044458537014a1f9439980ea907b0dac924843f111a464441e87d90fca228498587330c2e03ac07780a304e24ec446b488da7324cac4a5483da65610fc8c887d90fca4c2c399861722de03bc05382712762223230fc36b087e267c30f80bf1b8e0dac92488fd11ee0dcc478461f86d6004400f88c3273e23041b980af226a222a1dcc8f910a610fc299836b06da119441e861f017e230c46588bf273e4e8413c83b92322233c46087df0c3a138c1eb88092319187e29984650032007c06588f90c3e214a41ec53308ca006400f80cb11f2214c21f8f930c3e02fc46593a3119d187e21f8dcc8b8f24542b78023003e00640c185c706760c6c0669027035e0a8c25491728b8f23bc48a900f11f2214c21f853306d600442b5801f0aca492455980af2782171c23286330c3e14ec3ec883d129e24c41998cbc907b10fc44a80a518ea368a30fc011003e02bc21f895512ca22b40528c6f1b45171e48a900f123a245429993c106d64924559885311f210fc29d87d91f6a171c47386b106661bf22e3c91506d6492455988f910a610fc29d87db0f261f647da863f0a664f04310861f278e239c7d684f30dc623dc1b2883d0b8d4f1e47b89150022007c05788530bc2369c05288948b8f171c2bd857707f14f1627183dca787028c6ae53c18a623e8c62481c2a77f02fc45c4d2580da043469253bd865e45a29ddc35113594ee6086905aa76f007c00c80cd204d4ed619d921e919313941b5836d00fe0f62453c011003e02bc43088a711f200640dd80cb1aa223229d9c931222e252a892c4d7091314841b580110046449424453b18c2219aa9d7cc751b6939ae73582431c654eb613c8356a75310fc21e8864a00b02bc8025125a7523f426e5c0bf1b950ee621e91910fba1ed43ed87930a2213241c883e506e60ee489253ab86d600440118b35190a4ea63518120a3f347e440c53a786e64a228fcc4a723f21c0a6d7c10d1b5d4e9659a82c919093d562608f54a74723e42b585650c7e187431984651da14e868fc91389ad71f6485041d583aa35aa635c07f0bca31aa89dd13b22d14e7e1b59249118d255e9cf88a70a32255a6a8c0bf1aa14e7e28a8511273132360a08c8ca72b1adc9ca8d7aa73b11744cf539b86d649244af495786d649244ab539986d60044011801f0032492444c43bb80da0eea9cbc68119954e5638281a31f1d4e4e1b5801100462cd4642869d0241462e298818313b1446e1b580110ade008c2af86ed02422cd4353448d89b612326bdc52b09be341a6b7c177223645a227dc4fb09fa16ba11dcd6f1af608ec6cb45558aaa14da6f6c5010ddd361e05f872d209527be2908fd08c1302a405189ee8bef183c30442bb857617da688cded031a367a3d8c0d71a21102e004918a8463361c6b782311af50eee1c8837307ca0eec3d8840aa41f1ef41fd51ed8206286a7edc133061247b47ed920ea7234d9c9c7c36b2491465e22c9196a71b1784335471b8c3a38b20e3c1c70b521c6a9c5c31b045a15a4151496b842625ac10e5389860a386a805c3330266402c6728736a4e702948b3504784f20ccc65e9046a1170c2409986ad066649cc1ab4f2589be422a39fc61d1d690ef603685c508a63ff441188251e4a1cfc1de4f77821614647bb538781723bba14cc69105314e1698293551027)) (q (ReplayFast.packedGroup 6 0x237c7e48ccf0b82239c63d911710e92206482890d11ee1124289889500f623bc29d87d9182a462c45c8eeb203e239a43ec8ef121a09e4429408d811a10649ab487b805a4ae2435c4cb211d0eee26083ba82b7134c0ad4867898e4d52432c4d51e6d1d6e2898f5485630ac43ad4861898e4c12210c3eb0841217e28f8b388c670dbc319485b98ee014a42cc507192d0fbe04e83ee8d9f126c3674403a61e100a42bc4cf1fe12156099906c90870bcc7a647298a3e1ca2420c4d3256d11fe262847e8f9313143e448398d5633923fec51318991f162268d048eaf1134913474b8276482238dd26124b90eb626283ac8c674714029460589924bda2bfc6bf153515be28e928e8a1f145489d447188963d1a21cca4b021a2a721b2c43113e5066e908897314e21134531414783a2002c00f8097028d034e2bf86050ffa0caa065c57d046e3d647af9256816b400425d870a816314640508111031d014e238890503360d9402980d3016223bc46a807b0d9215bc2af861123821bac29086a7131a0fe2058c47101a6014c1b28191033623e400f8019045e032c0588177016a10e43a5807b0a1e253443088a718a618ca287c43902ee132c28787e902060ca438d886710aa2ccc79688568e97250c49e8859099649d2058c8a1045e004400f80b1108602fc0538d5688e30d940c88053085e4dc4848851f01a6066c47c801f0032032c238889d1142330c376885b0dde4eac34085ff18fd11c621780b526e210e4238871b817e355a319c0bf07ca146c42d91270e5a1ee4973904a88e310bc9b8847102ea147c364885919861bb49d5911b10821a044dc91a70e9513be21783908873028c640442f8a3e47021f0c51f032f15244d384e10371034e06980530a3e23e41b2819723820e461939370832f4244450889f108610bc1c8847102ea0044011801f003202fc86d8ecb0f8a04ec3ab86d5032e407c19a88ac81a7007c1b281910032034c47c834f032206fc21c405386ca23e402983e100f618cc4b089451152145443293a9224213bc361833116bd18ce1f0807b00a60d940cd88f90c66250c44e88590996104405f90d10c2e04ec943892e8c670f8402983650ad623e42b28853088218dc943890509de0cc44734439929636da1f0c90d11f20d94029891d120a1874208885280a7014c0cd88f90ad615941f08633087220e442f871b1159217e1b28191033623e400f801910be330c4a3861d0196216405f8db490bf147c364801100464eac091886b10be446a435c94710f6250430e810d1bb1217e00893ab0046048c28f86ed1e5a1a0438d89371112257c18490289073147c36489451032330c37691eb22361a047d7923488730d9447c8439115222b49be8842887315ac2b2863306ca064447c801f003210e40658865017e4eba21cc365032223e4008801f0032032c057843910ce35445c44439a6fa214a1f0d1f900a70d9447c886b07c2407c02989351136215c22090431261014e0cd836510d6014c48284390eab0cc4183847102ea2ec460a8795275a214a1f0c3e10871149623189a6887322a41b2819111f2004400f801910ca253c05780cb017e14921f0c56b0aca18cc435805310be0d940cd88f907c21874456883911f2066c1b2885f00a621ac2b585650c660f8430e81910d92221c9358949087217141b2819111f2007c00c80cb1b96219a1f0c755115a06441f0888710732554433842d20850f86364926b07c225223aac6ab066a44448de881b100620e43aa89050322147c2388175032a426437686ef092a1a042ff86d10d9a0d542e28655085a269c44384e110f921ae42f836511f215ac2b2894510d6251c319861d1101221e46481b891032274008801f127a02bc42c80a51b5521ae44e8945203e24bc09d8859032624f2029c86b06ca066c42f8053128a2594454901f0faa3f045af405390d6217c1b2819b099623e421e82930fb2305448e901f11de014c473486b90be0d940cd84cb11f221ac21e82930fb24444477486b8dea251445487d50fb231d43e1485f86ca066c47c886b099622049d482930fb230543e0885e910301ec48e487f814603b2435c56b0aca01ec319836510fe21ac4b1851f198622b437693ab1112219c34088af12bd21fe4b0851f19861bb49d588871152219434088af12b921ae1b2819111f20044011801f003218744828cc32756032c0918dd11be602fc4208843021a26e242fd3a9121a448c42943f991ce2ccc48e436587f20d9241fc30920ed154e25d910a87f3222c45c4365920a22e41b28ca5077223e41fc850f887e10c442f43f98a1e0fe40088023003e00642a988990336132c14987dd1fb24edc1b5889b061233e40ad4553a76e143c1fc819b1f421f747ec85531372445c42b45539f421f747ec87db0f26145434093b703364ecc47c83e5014a42a41ff450f87f223e40088023003e210421f83b9110246443ed879310fe02bc091886b2512029423c8d5c87f30ee40cd88750a1e4edc1fc450f8336132c1dd8a5f0fba4edc3dd8be111350fe64998dd511490eee08690ca86cb22e41b283b98a42462a1b2d18b11de0eec28783b9033623e41b288f703361aac26588f90022008c00f801921421f643e083f911ce409c05c8c930aa6225c44c4553998e154c43a88fd1eee237a2a9c4e511e10fe644a88f90336) (ReplayFast.packedGroup 6 0x5a40a081be923b040c8ca48559fb22154081815a921b08b4128d189030e1432120c23b0482094471844ad895a326a482c4e30d6e42aa47ec4e7211123e61a491d2896b156425a467f8d1a19fa47bc4d9097923c64788b85089e2dd2478c443089626d2477c44d1c4d0f4e53683d30982131c53948e793c2389a46fc009220d235e0fd82fa91ab044c0858a5a917f002c87448b986da014c00c862d085522b60878aaa8b1f163c2c68fd0915326bc13c8b4c914f017c8f048a5856e0ad43f342f7895a12bc17b48a1807a193a44fc57d113b169c2e4487b876a21ea44dc65f113317c431b4897808e048a44acc8f02aa310a251c4a109451d563aa8253047e35e23aacd8b047a39ba31ac1ed0599105e2ac855b0c69026622884551821006600c801f0191017620b81a506b21d5402e81b91dba06fc22d8099069a0bc425682890a821054296850d244a01cc10c82610ddd02660d283591dba14b40df8541095a06e42708415062a116c144901d00ba026491280170032017c039821904c207942fe9012882f06943aa901d06b2105c381834c882f06941ac805d03723b743aa81bf08b613841448541082e40742968145221e33ec68384bd08e6479a445c4c320292206272807f1f3d21d643a844d0892278a43ac9df08aa303a429c56b0dbd1dc627f84228eab06941ac8700883b14b4255841d0a1901761ac81a500ba19a438043f19b2a0fc46cb470187c206fa1f8c3f11b251ba631a8f710ee119866ee82b505660adc6ef40999e0210542a1405d86b2084476e81a5037206fc27086e902de12bc02e92250192026433046e986b2069478d8edd0e02025c04a80990cc21ba42a893368e030d640d281b902c206fc27082071dba214c08e8701095a1ba47fb834c8e030694064806106b206e40df84e104220a2478d8edd0a5a12f42d7856b0eaa13fc2a080af084633dc3808f711e611d562b582891e361d522a7c02b03ae153c03848538192018400a82891e3614b409493371e4214742d7856b0eab150c296841508ae0c540578f308dd312b427e8359034a06e40df84e10e0640742a14661837e14b446b465d8b52395a2f3c3a722d915ae35d86b70699091607e8122846b4aa44dd42318462091471d82351c61091612282391cd10fe6317913881030fe42af805310a623dc008836f06da007c44a80af014a020448e862d0e0e10ac0d28d688103014c2af85e711ee214c44a80a508b223c42b589050102245432e88ef262a1f6c3c987d91f6a0fe41dc88fd20360dcc46f8093198e13cc7d688e68cbb157c02985e710a622041fcc081122a15ac48280530abe179c47b851310a61164478836f06da007c00c88b9019210ac3eb86170c5a19843ec891d07f21f0c7a188ee810315ac48280530abe179c47b845911e210b41b5836f06da007c00c924911fa0dcc6628081019210ac32e909311be044c44a40818ad624142f3842d06d6492447e855f00a6116447888f706e602044778cc502063e34374408180a6157c998891d0bce116447888f706d6492447e837310a615ac482852d0022006498a8e250fb23ed43aa88b91116239c6248875010201b46a3488b80a60dac1b7836d0d620ccc75d86fd034a4912440c45911e223dc008801f0032329443a808100da225a3aac05306de0db400f801903221f0c06492448dd321d408688948bcf22542b5890510a6004400f88f7015e41ea2b5c0530abe4a3447e845b11ee4244478837306d63b0c22388528abf23dc2b5888100a614b41b5851f13b205d42af86b719824e5492487051af6115c45c88fd065e04b44788517098606541b9874f1e264e5c23d455f91021ba448685650abe24543aa88fd1116269c26e85e691171ba448a875511fa220448680530aca157c22b85e791e2179c2e2837311151d56440856b121a0dac008802309aa321459a86a3024201ec0d98c5111de22e43aa88e691170dac76246e98ad62204486805306d6004400c8f8f0a3e3d8c593891519d61354374887511e223f42e2837310a602040368d448ad7014c440836d06de15ac2b286350846115c4788853003200444458875010201b447b88530022007c44bc895015e4232445c88111ee214c00c801f10b6032400881b3200a2252444c3b51a9121fe13b887e9103220400f801911120324445488991020cec4868853111209dc90f88d491132414429890d08aa222448a8897017222544ab90bb014a23da44bc881111701ec42d488991022414486885308aa4cd43f28733112a01ec42d80b91dda23da440c8ef111224540088023112a2204478888b10ea070c188912511fa048c0868dd691032434482885308aa222448a93350fbe202443e805306de0db42e286570c2e2204211488b91122204464488991124e3c47e488988ee222447888530022008c00c8895111621d4040812303863492445c5650ad6243448288ef111223c430287d9182a014c296836f06da31244738eeb1172323431a84690845222663588ef120a4e3c47e8a5f112a1f747ec87db1e26130443a810d10c2416c3408f6711cd221e2ff86ee91032454486842d120a214c47793350fca1ccc44a888110b602e477788f6910322040298895121a10b4482885311de4cd43ef88090fca1ccc3ee8fd90fb63c4c43e836f06da140429088fd11ee11a48268eef2436))) (q (q (ReplayFast.packedGroup 6 0x2e48138adc97cb0b0420e8007032205dc4dc81bf04f22e445c0844909961f5450d87e502061ccc951921a979b0d24446441d883a2e4a3dfc1b91645107651a8b950f7e0b0420e87d717622e5c845827913712ec628f84ac8faf2b743e2c1770d5a04cc1928bb106624af23dfca35172a0b043df8b5b198e314a3dfcb5b0582107480f8b9715ba05dc19a90f71afa0c9c4208681169247a49b8441d972628d45ca82c1000e2e041888b911f421f9439989b904f202943f08eef065e02e444681c3083a35a4059826304ae3a722b6c0810c5e2e2a248c7c50f7e3cd21b0c06109790b060038b6a84070fac2fe4007951e080c62f80068407080c1b080071702146c0bb807b1372112c1608bcd186a1d3c60a87450fb240bc3eb8537020612542488ecb1872306c5f2936b0ad92f965f4919717c9306e60d9197185930e6273869921264214328905d208a198c5ba4c35972e45ac5ad4bcd85820d8403d8c7e85832e041b082031372112c0528339202e02cc90e8d9902060ad47968b488407001c62f800706c2080c5c089b9058201ec5a48b9726d62d6a160c361000e051419c8c6b170226e422580a5040601ec87c921d0fba1eec61a82c116922f345ca4c35986e30d45e68bce8583040c61c8bd1056a0b0466992a118352f362658c768407329456e8b81040605dc03d89b921f21f6460a8bcd206e2d6a60cc44908863062101c14506723ebc418829513720294225921d020605bc10182ca989331247c3436186c2001a618ce2b04c635a25e6cf7b172d2efe03f896a92b748041344171828605c22b6cbbf232e2f321b0ccc31721090621884331861001e5478a35000e15b4120833b036a0a1c1b04241800e15b45c0842f01660a1c28f86ef0c0e26e48488f4318a2256c8a385e109be330435c805b08b60734029824092b7147c37786070dda10bc9b8852b12b6116c4d38633094212944868d6d039a279418f850b248e10943bc8f1b20fd256e4ad89b898a301b45bb495b95ba4cac5c549599b1e355c06f8da490870024965456d8ada3f9c003456d8ada28d23d5c0a50a360f94893937a8adb2e4c56e8b81000e26e428f86ef0dda164c3408177025e064c5c5929916ee15b49a58fcd169115b64dc8b77025e2e542b68f6d06720c3c1ae8b4918823f1a34dc339243d15b64dc8b9521da2d6a1bdc5670ada18da003c007151d03ae0528470800f28d43d5886f0f560cec0c1831b05160c7403d8b811722001c5c98fa10fba3f641bd80eb08db424c1ae869b188103ae5c089b9014a3e843ee8fd90f761f643c38b9716b604cc5ca86b106123754666815b08da0b9c34085c10206019c8ec81f1043202cc58792370c06365a003cfa10fca1ccc3ed8793099a0cec0c1831d06361ddc28d9027198e0a7c15080b9012e26e4052844b08e203ac033806b00da01a4421895912b6001c5e7484384e221fc587808116ee08ac8be821d03c607944214c4d9e6611923d5c07b172206ec62689b9099a2e043d5812523662d223d5c339052a20c47e2835b040205d48f682ca86f731445ad40078216286c88c84f502f205ec1ff80070b021eac1bd4c4d989a2e5a67bc50b063533ae27f86ec99cb0cfc1ae47e189961f82104c4e70dba05bc10482fa999f145458d4c9b823207ac1694c9784ee42ea615c32515d5220661585e51101324e1998b5a991b01148524c81864a2f3a63fcb5b172a2ccc5cb4c7b9cda1dd45f94c77856a0b048bf4c758856014a637c145067231ae35d82fb1f0e081c7a14c5f994a2b72629c32516911e2e21e93328eff078410c44af895e43aa0aecfad0f1605748b2810505ca1b8c3bf800498a34d8c5a44c4d98a2313457a4c51965a2b72626cf7b20c1312610382fa8fc31f847de93ac8aa7154c80044ad830614c41a4910b095a1c1a621c07f04392b0e28f8548883b0704706406180c212ac286841d158523563088a16915b235445689fe87eb3e2437542419f123faa11dc3f507e108e61208e73047608e47254bf59cd608dc5fa4c13854e0ad46f24c11a0fe43cc3754c0f846e34d24f9ce951d05278e4f189f31ce12fd673582331c792fce81f8fe10466390a5bac36d06de108c0294b3996722dd411982491c6d2dd6720823f1c5d2ce6121824f1a152a762118a9b9e7646242124a738b9e15ca536c5210ddd218609788610f8e0d7460a93bc8a2f145c44545ad8cde16b43394a638a421a3c3764a5b82ee04bc9b2929293e708f46c749e38466091c6c247558eaa08cc12482471b012786237925893bf003c010812893b3139c8cc8f89216e41aa4b2c015001204a24b1c4db129d25867eb86da888b11141b983fc92bb4aac5a44957824a46924aac03b041e43cc36c494f8a423f744a7448f8a42123a4a7d1fb1fa108962f8865b044902b600d800d0159253600592168b9b17347c4494b8b3646024a4c27101ce036c6dd4947a6ea20624a1c1031add143e09784cd0a1d250631c841715951dce00d8e3e8ed704ec0898d6e8e2f031478242b78e2e0afc15b8df88e2f38641598e008e27132c7d944e9828613a2158c6ad1baa0c24666810508da013c38987170e2a1dac158877305cd24de3828b62926b0c945a74933821a3c34803472b82f605e4061c0c30e1e1caa482cfc3120924c635d906a925f11e427a818e925b0ccc867492582de) (ReplayFast.packedGroup 6 0xa5481988129a0b28dc1e9c5ab034e34141e986990a32341c52f8c350fb62b4c789886715b20dcc7b38ad69a0f1a645ae8295064e2cdc17a4d05973a30d457245ab8b5621040d385ab22be0f4c1a78be9083528fe8568ee88b57331c2d58a2b255a04345ae89b114be11543f28cc516ae1ccc1b8837324362d5403384e30bca3f8a2d5c1a70a3216ac1e98327146e28fc67dc449146128fe19986b10d320a944388873146e2854260892d0b621b94371861b23d2204a1e9c10d060a04cc3fc890311fe0f4a2d5ca3d021a0c1409987f91739102699f846281f316ac07c4407864a297c3f2873308aa130413c85190d620ccc49685b10dca1b8c30d88130206063420340c389ea13dc0bd81790812030a408ccdb147d1bfe1b98d108cff1ad414e867e8bdb0564071929283af075c72944f983c22cdc146d057059503e633b84c70a4e146423593850d121b9440886ff0e8217b414680f909f10f4e293846b0266131c35886330e6e1f4419983050f0e45942d5936d05ca19dc39c8f131f6a146419283d31f5933e67eb86dc997f0ccc319830520dd204e52f87db1e2613043f3881308f92b0668e84bc9173044c21c47ed866628aa3a9c14f02923d4c96140d18d62149c8b5813b01a118ce26393b887a71b949c241a7864a0f4c0d38b4e87a70f4c7be8ac1034e0e443a9863316c11d4e2178b9e8c672b040d383d3164e13844d381b30722147c37785ff1f961a8421689bf04f218cc5718eeb02760cc43a98d6f0e622024081921b0caa019c30b816f09761c0a319c5ff15fa25444a98eeb117a1d4c30b91f08c53130c3f6440188f21002312c1b32145183664a86332382184430684ff117218a43128702857709bc134809f06263eec0c740ed8982146429c87e50e661f6c789817902f6062c0c480ed01e21f9c23e804f005a439c15d4c958d2232fa560c1a715823252669c3271629325628c8b9b098214e43ec8c1518ff2d847758ae2958331fc1e98141034e0d2487591bb01720b4426085190a721f9439989bf173e3bbc5c342d195820b443834c7f834e2e6a61cc5590bb2016a276c11922e90f4e80f83d28257049409543d3834e28ec1e981a716c2069c2768ae287a72ec41e94957a216255c45d43d398723dbc0d383d3147531ae30686eb214e4b5a622c14d19290f4e08681a708ee0f4c28c8b9b0a721f747ec905b16c130e60d38b2994762b8c61a8b9a95cf1a041dd4a458a32401c7cb886692af1b0478f48d59de60a8a1a5c2070d860d2c62245538386154a45ec7030c16404a45dc3490e0d0f1e8858349097643aa190c34903060c820d3c1a726520f1a3d5c4350f5522e66f68776878f069c3c183c690ef11dc61c47838d6e451a1e3c1a7069e11dc1e381250f0606440de91a5227218b40298327064a235443b8fc30dd51e0e1e387050f060d2c1a781bd11720c9450448b988ee255a3c1c3c7201e1e0a429ca4505fe29423c1c477024a0d3c0de87831416282408982ff1bad1e0e0868dd706160c1457343c7878e069a319c36f11710b4631680528247074c0078021039a048c16843c7a27218b402986b70d32414430685010eee4b5a0d3c633034e30fc63b41a78c66214c0d383c704f2407c35b8c3f0e06185c27386df0b823304216865725d2200a0d3c6b7187e069c2738ccb0dbe3e2c28f868d064e4dc419286ef117622f477443c7878e407c35b8c3f0e06185c27386df0b8233042168c7f0cae200c60a8eeb19f50f1e61f8cd3034f139c35b852f0282069c6b9878309fa0f1a429c85318ee18cc5948853201e31aa429cb29098218cc273834f0a3214e43ef8809201e30fc67c827908aa1c1489c86170cae17044294cf98982146429c87d9182a33e480f8cfb864a270a67cceeb19a70c944c84c938c5e2d6263fc325115131de1928b4c98d73df45af84c10a3214e43ec8c151dd62b82628d05f15792ca69768c3f0c6718cc26f834f201e06e47b143c7878e1b7a319c633201e407c62846338d6e1c0c807810d069e070c23b8ddb024a414434c8cbf1eca424c280877708d21b642f88633165131466288a0698bf0c945224c5198a2130497e931c98a305dc52883310fad30e6089895c986b04bc9dd9060985b1a646654841864a28a23ebca2b1bee28da0becb9502fa28d2312d013045618920bec2c102fa1f5c4204be5885e4dc23ebc7d7203e2d6a420cb9715ba43dc6be833502ee21043e286811692040c7fc8b5a82fb2e5451a8be506922e4c16084ef17222e043ea87d90f821c1c88586170c5a12ec5c5817d21d52f965c982c109de001c5cb8b910faa2f9460dcb5b17d3070c7d14be58fba3f6426989a120192e4e5c9841d883a2e52417d027270e26e220ec41d05822f944178be91372306c56e90bf01722e5c5ad8c93060e4eb43cd87311dde2e0260dc2c1083a2f944178be909c22b740d98f6297d326e413c8b1116b520be20e8be5058220bc84f8adc905f407c0bb89b9105e0d441939371064a2e5c5a486ab052a078459b82cb0d02040c5c0844d014a40bc6b787430e8e1d2424a8fb50f861eec3de90e10d9a1904745482f84f22e5c9be8b8b172e20bc2e085c5081e2dda5f2c2c117ca2e4400387d50fca1ccc3cf87d9182a2e045ad83071dd62b744dc93ad1dde0cbc05c888c97cb0b045f289b904f22e445c080a508e2)) (q (ReplayFast.packedGroup 6 0x3d4c2fe80330ae5016606081a7069e022c14a813901da297c3ed8f130f261f6426082a50a32334c488890f122624545cf8299198e07145948ae3170e051414d81771f4e3e5422481db051a186430d86e303d6204c218818d0aa22afc2ff8dec806f18440a0829b03061ddc0f08283057609a48bb8f79035e08a47a88167006e0164363802481171ef439580ed0272297c3ed8f130e8a1f647da8787182a13042ba80c10a320d3c5b08c7f1222243c48989150d620ccc7d681410dfa13dc27986e50dc61f4c30889bf0162078427c828305760a2c2d58fb722ee22341aa821f013e02e417082e51d3e391c04585a9026e04f42c187348fa703b409c8a5f0fb23ed47d686e30dca13cc19986b10dfa0304489890f0fb61e4c1528519173e186c5c388130892040c0c683fb253e0dcc5be47bd81da0a940608b6101f303e451d472b864e030458a42bb83c20a0c15d463588b2108492387788c4307841418b3705961de408c85cf004a01cc10e45ab853a05040c181e1050630e47db822b062615cc7738cdd035e173c7a88215092f059c7b9428d851a0b32218c22b045215cc01280338d8a00ca0edc6a10c69071619a8ae2827303045cd413589ca2c7a076c0c1034e2e8a060c0ed09de1ef40d380ed0b56076c0e2843125da393419287bd066a297c3ec8c1522d204d409c8497017214640bb8fbf0dc61b947d386171bee03b40e28921123e0c9c58c8ba9233e03043408bab0eb641045d344319c9a0d3c8a491430d0206fc67f81031f3a2bb43958af705fe4b321bac11903d60b2a060ca5f0fb61e4c28c84310c4203044098111031a1cd41ba8f068f7b076c07681a722be175e34c88fd210a41442eb905d0dd6140430386630eee2dd47eb47a9837e32223b0c6b90d6a17da395c333066a2bda2d5c1a701da16ac0ed46f98bc23b922d5d14b0b561be439547498666106a397c33316b91be6726904f0bc245248a186a90d021cbc37c8a5f0fce1f640898fb50dfa0c9c30b8b030c220a0c33546f99c9a413c37c8325175d1be68278e4d22861a0439791490d52178428c874905fe3b945e38bc1014a111c1b986f911151d268279143229217840c184e723321d2430882831dca1ddc335867308c20c94313892707e91d2682791432292178423b80b31dca45841928bc7178202941b98d928e5f0ccc5ae8fa9167d1cae8a5915e8b57452c2034587866626c22afc0a913d1101e19289ae87a702a44db4377810200921b0c269062613e2104cf911381076e07684ef03b503e629384c708d64db40998633060a1ac41998a450e6e1ce47ec87d106ce16143c38fb51e2645948f980f905c9076e07681db146e452c43b8f9d0d02467c1928327142d076e23b834f021a071409281c31bb507168a580ec83330c2c8e440ed81da06649a58c76833303b40d381c503b64d2c6608325085a147c56889af066a06645a386ef08ae2d142ff86ed16860294340916683b74d2c8af41c581da069c0e2904f22be076c8278477024a21dc64c851f09be14ac0c1841b0d7605341b0902683b70c9451488a9197d07169a580ed81da2e6463b81a71742297c3ed87450fb23ed42608519038a2b8461a919b1472312c5af41c5834e14640b6869917423eb419384f716264764436930282db331c5af40ed87a603b40e292ed09ce0c940d3915f03b6051428c834f11ba2364568817724d23efc7d386e50dc6186c4098103037e05b20edc4c10a320c94568919b167d07161e9814101da139c9758a5f0fca1ccc0e290270172076c34087e70206044c0b789af11523e120edc6bb0fc60a7c1509027017205041a282fb262e157c27384770dba082410385b3242604a402281db1dd209ba0edca5f0fca1ccc0ed8eef064e2c2a0edc9af064626720e2c3d301da069c8af92eb08360504273832511ba236420389ae81db0d3c1bb81a707a6312c1a685ab14be1f6c78987450fb230542608699054a1464395827d064e06fc6288c891c42384413891d903c2040c6fd847d105a07140ed8587006a0d9c22a876101da38743d4902f0fa611a213ec34f066609f4569472b869e0d345728eeb126d0dde66383d30b561a6427381a70e5e0ddc08191d90e920c9c4694377998e05040c88a5f0fca1ccc3ed8f130e8a1f6426082a50a3211f41b387bd105a09e422a8cbd106623845ab8eef205e0ddc90d804f0e5520ce260851914be1f6c789847d06ce1f647da8fad080e13dc50d88f2905b130452f87db1e2611f41b387d91f6a26c442689b70d623eb422485b10dca1b8c30d88128f7b0d3c1978333111a26c49c38b568e930504193899d160a2344203472f8282297c3f287330d32270413c84551712486c0339131020633148a28371105a2dfa2d5c3d3034e16ac39741738d6205ca397cb9d0d322b7c625833516ba04ec19382f523b226ec4a18b828b570f4c0d38b9d1202157c4dd82350d32146414d8cc716ba1ac4199832705ea326c5c180a5089a20dc08185ab0e5e20cc77780f11f5a1bf48de80b900ce13dc2798617171a40bc1f6874908d21ef488a882c906f1a648ec45ab9e261d1405285192232063c66f837109ee2de47d688370e624acc07843d387a621041e985ab25d630d43ebc32515a10f4e68285ab07a6069c51e8699054a1464503887110e605dc94a8fbf1f4e1f5c37286e30c36) (ReplayFast.packedGroup 6 0x163c3df83250b1e4eac420823100660df426a846f0a56060c3d889af04f2422c1c88777167e05341a2857f215a171e595831c8b1f1ef4019832510820c442c785c715a1163e3de8231064a00cc420831109aa0d3c0dc8f6315e2163c1ea8bc48f7b08c4192884100661ec43558b4300660c441de89ae8f6314742568b50846308c463b458f9322171c4e642318f6200cc2c782308f631a8c8cf839084630d3c1184039807221922b7c4d50a3a3c2c05788bf0add08c626a851d0a864a349ae846f0a56060c804842f0a1a02cc9b8894f07de08c23d3c43520e1123619b938087db12344e242a996ea0fb207ac2a901e91d4e21a9126890f121c0194735805642d2395c51910cd1c2e0038aaa8843116421046d78a062162367c7d50065030636480c08933126436746c782663dd21d7c4d3075d0efe26783be80eb46ec03a4403a672100a357c45310ad187e32f861e886710cc82146a5a2f21baa33acb110065186e18392fa8c332c844f880db0f6117f61838a2a8bb709e457045d9811e4aea2e3c03309a605dc87b83350d02349c61945aba4d22b422c7c30d256915b6269900a81af035c6914495860e0c3459f448d860e0c344e144898c5e1c2a1cfcfdd274900ce1cf8032847304ec7ef8eea846308c43338238873f03048048934870705bc950881e8203045c080436f8ea628fa101c6270456080a1b6c52d0d8a0e7a120c18306922c341dc8c9e806703040198b94838b1764539419b86da0dbc63a41998d4a0e0c24641238d46476208fcee925b103e613c89c08183030408f80f919821a5c7f292490db2046c80140f9823e030407c834f26b9047e01981c501833d8408f803301f203047268123172203048a5901f0335048e8a58c2a8183452c12080c118564ca41928b810a2a2eb45e89311089626e2060c19901822fac09140c1970244e4998861700a623ec48280c08483452c976411f81f200cc08f8240880b0c9c581411f9fde047a15dc4d90a421a5c35d86dd0b1e4c5c924836b1fca15fc378882b0ba23ba208fc11f18a5066e0cd82ba848303e40198f6104810c2e1858bae8483047c1208c2b1702145430c8c808483047c9764123a0c20c94521411f823e3be4091419ba6a628d2091c5ab023e312c091869903360c9c1209353252d09069488b3c83371a6419392911591048e14c8699227230fc83286171df21b6427181230482176c0cd424181822e020cdd139080a15b208fc5ab0b8e09047ff84950a2a17f4830861b023e2d7c0cd9310823f41847f2811f1ffe136424492490a421a64193867510f22864378860b25aa443467c46759ffe145467d93108c37145453c8a551dd630543ec853b0892299a2fec32f06620cd449b4495892a3f940818fff0bfa186c5af808b1421186e7f2924906e2047c7ff84d90a42145434c861b141613347d086f1221a2bcc3ed85ff0dba11243c986a9255e289230dcfe502063ffc0458a068bfb2be40458a12848316ac2e38b810a2a2b745f590610bfa186c5af8c37262210b412088811831186e28a8b810c33112429d87d9182a3bac5ad45fd94de29ac52784492621171e804834f187e06f42d58b810e0a0cbc61f85150d323d948328c19097e14dc3ec8c150b8e2bd49c48a0e8b8f143c7758a4e8b5740245c8458381c2055a24acad306662b92172c31923720c7215dca6f05762f420cccaf515d6066450742bb825e2b1207cc03301f207140f5c1eb1981087e0e9906883d73f9492480470d2e400c36c41c5a696314a0d3d33d1de505760d991ea81f303e40198f61038a069c4dc8b91170243e43f28733064a05742eb8e4d17590576192815d175a20bc5e741c59ec226e45c88b81014a112c87c87d90fb63ed43c98fad064a3a2c2ff90931691069e7b081a7069e306a0d3cf6113722e445c090f90fb21f6c7da87451f5a0c9419384f70272290c510902f0d3247a20c5c6170bf905763d98b5a81f300cc0c180f9201e3f9492480ed02060dc4192877717a627349c8851517ae2f2c22a9155163504e67d087dd1fb21f647da8787099a1ac419983050266057404540ed877203b207cd00f172d03b60c187770a6214840c1846f1fca4924023869709b219fc378916d1e9e4b547eb86d70ae503065c585c716ed022e18291c68067022c07c81c5052a062c019813901da0e440ed829901820cd427081a7069e0a540bb81912522078434082cb020607ac6b784951e1d07ae4a98951026d07160608b61031600cc09c80ed072210bc060833502ee1ac40b990f502761cb43a187b91dea02c45cf86e30dca13cc19a80c10a32186c4878913170e02942268eef1ade0fec74580bd0176041c931418b81822b8c019904f01f104de0a282950536078427684310aa23f1c7a9807303f2456410982f900ba12dc67e40f9854a03e409b80c1147504de076833502ee04e428c810d115e04bc8d18d6f0e9e1d443a28f131fb202c443384d10b0a0de43d388170d1219d4357932c81d305d40c580e9035d03e607c80c1026d03e615280f8826f04dc6638ae2827b111c3e74139818226fa09bc0c116c103e607680c101f100ce019808b818224d202cc5010dd900ce02c808b052a04e40768a5f0fb63c4c26080c1034e14641a78cd31222245414c8cc70c222ca4571814505363e9c0ed828d0c2e07ac21885510a16))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5b40ae81371372034419a87bd0dea06441a789b105320a544278081066225b20b6c407026f05e40ab803302da18fc060815d083a0e4419a87bd098a05dc37a8191069e076c0c58299052a020494892231e3a1a040818f0f11ea04dc518418b83b605e40ab803302da18fc060815d083a0e4406883350f7a09e49be86f516b205dc5ab8a2b014a11343db80b907c22d5479f818b0c510f8603f8efc83b705e40ab803302da18fc060815d083a09e419a87bd26fa0c9435586f50a3e28a45a287cf014a11345a185c51e7e1a0437885ff100905b60b6839102ae05e419a86f503220574060834f09de2e4c3de80d116be0a6414a808103b6242409b8a3881a311ac19a803302ee0c1c0b9874b220a17ac33c80d08413116c1f0418b8d0247a20bcc1790316407c4e04179831600cc0bc863f0182057420e84c502ae3f2c34089b122b600ca0c5c17903160e4480f8157032200cc1a78239052a0a641048311083504de2708136841308e414c8295203e18fc060815d083a055c0c8834f0412106e48c8a3d01020cc6270849c8473407c8af418b82f2062c11c83911f961a8428f86ef192a055c13c86750102238c5ab88bd0866324a11cc15702f209e433a8b628413055c52d80a51711062e20d815682f3062c0198179060e13bc5af417982f2062e80f84ef174105e60ab815d006603040b684ef17262d7c26285190d5a3bac19882390e9e0e441458f1309f105b619284ef1699055e1c8816d02f200cc183820909c2062c0ab86f5069e020445a848c82db0e44117820902f2062c0b684e10c7e03040ae841d02ae1bd41a7898f0bb6020445b88b3116a2b64200848d95a60a5414c849c84eb0a5427c423180661aac31981330e6e29143c3836723e61b1a104c39102da05e40c581570c7e03040ae841d064a281c45b88b3038e1b1c340929115a505e60c581570fad05b6277818b15c2055e82781830a3e462c0ae80c102fa08240e3868102da04340ab84ef064a14ac0bc8cc7068a053481381251152236c5a1806109ba0e44378831d2306096464784bc82f30c940bc8851109a1b1c4d841798066071c34286830d020c440868519098a1aac37a851f02ba09e465f8b5511c2239437885ff0722184c5ab80a5089a05e470493ad0b820cbc5658941063a2d6412c825d0c3a3632104c3250412331c5144209806617f42778f2302da055c019815d018205f42628325145e28a44b68cc714561fb48238f2b14661704394416d84120574060817d09de0c940b68cc7169908262778975064a291c0ae80c102fa331c1c8822f1e4608c20b6cb5f120e242c363415782ae09d40ae80c102fa13bc0198311021a26f43e489b682af0574060817d006609d4188810d041213bc35583bd00da055c39c871d1e26209c395880d075215b40b64275841213bc019815d018205f42628cc704ea25d44b785c5060e0ccc7918f2a84eb082466384ef02ba03040be8391006613141178f230fda08c42e28a2b060e3caa118c033110a220c5af8a65060e1002104c15d018205f4277884100660c443558325115226bc1de813d179105ee3408f3e82f3113405287970f321d143c98fd91b6240bc0ab85c309ea05e40bd86012359071e28c858f0065062e192818b041210bc4548231038e03e431285db131d08c680f8cc70bb6266a104d371041209cc13a898f109e26bc4de81f586920b420e3c18b038e1464019842f1e4607d424640f981f22e820c5c3250316407c118909f15e20e4414c8295203e427c46688cf09c20d3c24ec1db026d08c61c8818b203e071c28c80330462407c0e385190a3e0c940198a4b08723ac481c849c8463331c509810d06221274340929083170e4411881c70a3e0c94019834f085e062c197909d23762b445728b271f96408c38387010dde1a04360901d0be21de431b863b1196230c79f88c0831708c401981c7098a062c4e086251f96264c34087be831708c401981c7098a062c3128fcb0d022b4c3dfc6ad060e3ca20c5c231038e2d8c21785190066131428f86ad060e3ca41ab86810f2e1bc43a287930bfe2e24052818b07fe24bc1fe418b89c210b4226818b0a8908c60e3803303ea1efc019810d0a3208c23dfca3d1762281a0fac307062207d2246c10d046326ac24e41f594aa2ec450541c782ba0304118817c81a305cc24685a920e61eec35584c50da20344342836900ae071c3b681f4880302941998519006613143558f291e560d5c34187950f2e3ed43a287931f5a40f427b84f30ff6100481746c7806604341888519093a13143558333197e445c09986c70e6e1c7441c8a45106a209c7d6903d0da61b9432385a3075243623ded3270065163e0868311093b3e6424e903a846305748278adc831706cc580415d864a08c47ff89af0f7e08c43de901f0b1e3ffc13c832502ba0cd49be818b0f9f05dc5a28b47014a113403f8fed1df9062e2c787bf00661aac0ae937d064a08c43de81450afe3ffc26a851d08de236c5a18081168e133c2e2836d07223ba437886810d3e1b342b9881b07d608ac0c587c28f7f08c47ff83250f7a407c5a847bd846205742c7863f1ffe1ef419289c3115219d220dc2790cea106a3dec15d0b1e09e433a82311ffe106a0aec15d04623ffc3eb47b1a59e2cd22c7c4ef04623ffc63b415d82ba08c6804834f0a3a) (ReplayFast.packedGroup 6 0xdc09b834f037e3c5c46d8081135e2d0c9368327052e11445a38b030c222d14101929d046a2d220e2c23901ef0c9406886cf0fb230540748eeb167d03a6192803715a103460e28037026e0d3c0df8157072203a407b80d104fe0c9c17a427fa1362b34963829524460e2c0198137182e1aac06092911e3a1a04081827f1726389428c84f908d211fc3e38e270f860ec43228c1c84ff0a0c9794235828a11bc26d857f241a0db42b940d181d203dc0ab83911ffe04dc5ae813701a22e420e2c34f006e04dc0df8e1a834f190436940f9826e2b7a07bc137006e2b7a074c157026e0e440748f7d173903a61c88327006e04dc0198adf173a2d7417a817724f21834183813b046a3dfa01bc15701d200dc07c405783c22cdc10a828b03e20b8201bc0f700ae00cc01b8307034d03de01b8351006600dc18380570d9e1f6c3c987d91f6a132c0a090e109ee13cc6638fff16b62d5c052809314360dcc081929f16a900de02b80f7006e0ccc0d3ccc7136100de07b81a704e2015c01986cf0fba1eec265917f0d021aac36985790b821f6c3a287d91f6a1e1c28a86f5018240f487083270c8e168c27b86e50dc600dc13f88d111a61dea07bc1a706a6069c13c827304e200cc36787dd0f76132c8bf86810d561b4c2bc85c100ae0a943ed87450fb23ed43c385150dea030481e90e10b4613dc37286e3198e3ffc01b88d111a62c1458787eb0aae1c9c86c87ff0e2a1d9c31180f724fe10da01bccc703c200dc0f88214806f14c459b803705160b845af41a780ae0504243832f066643ac05c8cc70b0e03ac5ab405780660fb418689af07da0d5419883ed068a0bcc81380b9030600cc186835111b2237404086cf0fca1ccc3ec8fb5006640f487083270dc62c0c18d831d04560a840d3828300ae1fec0e28e8680af0a0c3088e8880ab015c02a883887db0cc481380b9064a26bc1f6827306a60a5a1f6c0eb16890cc60198495064e101c3a4829780661b3c3ee87bb09961aac36985c10fca1e7c3ed87930fb23ed41928357207a438413888a90c2e1b8c46e88d9160618443fd866d168a10b40edc0a51d1503e619380e902ae03e409b89ba8313045414b90b281f303e4663839081f300cc09b81db05ea0e447ff81370e5e02045ae80f9046a062207cc1830eee0a6c0f081410a620a0c61c8fb7045208ac310829d062615cc7bc90eb19ce173c7a8849701f1062609b890311fe2e442008b8281d30c9c07441798146157a074c0e9203e331c8af40e9830605e40ab80e9069248f40c4833107da26c44ce80330d9e1f743dd86ad09960c1c36985c1137a3ff44da81e126b10fb61a78137179a0cc405c8183069248f485186cf0fca1ccc0a083ed16be3bbc5ab43ed8d9e1f743dd803309960d3c35683070da617041f68289162627547fe929f16110fb601986cf0fba1eec18384cb0d5a1b4c2e083ed04e203e21f6c0330d9e1f743dd830709961ab436985c10fca1ccc1f6845501de019c3bf43ed970a21b42384331869e04dc5e686cf0fba1eec3ed8f130066132c060833107da10445c9904d135d10460c181410a6211bc26d852100c212f447c86a90d7a1b4476f90f086630d3c09b8bcd01721b3c3f28733064a069e5a68eef168906260c18349161a1c1c168862d221623e40d38cec81f3078410a40e99382055c0bc80e90182457c7ff8b93054a04dc36787e50e6614540a08b1701f22e240f0844b014a486c8e590bb009e040c94f91d908d21a0472c875b0a9d03a64e0915f1ffe1b3c3ee87bb0fb63c4c3a280330a2a132c29880c1162e1844074827106a60d540f08b63172e00dc13486ad09f2062436983131bce17047bc8163043903a60c187771ffe0a6c36787e50e661f6c78987450a2a00cc26581410a62030430881e1050600dc1348229045603a41898621051a257a074d0eb01d2019c7a8417982f2407c19843e18c5a069c9254179826e00cc0ed813716ba04dc0bc818302ae00cc060834f0d5a0cc41a48bcd247a02e41c88b9905ea26ec0f08fff172613141f088230e623bbc5c143e19ffa1b4c5bc85c126b10e46192813716950cc609b8b9c83b70c1c5ae4179826e0c945ce890103ea2d2a0aeca2f09ae47920abd2df02ae00cc0ae86cf0fb63c4c28a84cb01822104804817882db18743c541578066055c0b6815d0d9e1f647da87ed145640f418384870c8e21aa0c5c3070fc105b60ae86cf0fba1eec3ed8f130a2a00cc265816d03b6030451c818b0c2228a496c8179852a05e20edc15702ba1b3c3ec8a0721ea28aa0c5c03302ae1aac060830d0a8e1b440be86810c2240c20b6c15d0d9e1f743dd87d91f6a00cc26581570d5608bc09b834f03863e8c3f6832521c240f437286e3145228e4515887110e6184418392830da6168c2bc87fb03c21eb46ff87591ead055e0ab8a3d026e05b40c58347250e46ec30b88411f8e08ac51b808112da104451986310ef24a420c5c16d03164bf4367418b826e29444b982790ce905b60b68a0682f313e40be416d8c7e057483c8229069204dc1a781c3179a02d4800814b019a10649088e1d06a2384a0abc15702da1b3c3ec8c15147a407c940416d82ae04dc0c88a7514e2183462f4157826e00cc1a7816d037a284c508901f0c1a055a0b6c137069e154c51e415d826e28da0abc9cf1c3504de1c8817902ae)) (q (ReplayFast.packedGroup 6 0xcc54145ab899e40d22c7ca4d1491161e27091288aff04e45b945759a52359406a8db28adb00cc97a455f80662a2a2abc8070cb1154e06f80e51a1d038e0718d528a8f0ea43e844ef80662a5219ac33514f912760be870a893700cc5444497825e13348684495864e27d2246c43508963002244c95d10ee043e08789fc890f3e244b0447f8bea2432238c013109110de20a83ee88671a34352441d8b2646c220dc6131179104e02f81a523851046117822c880f0cec4c74405874e11a2200c9b3006625e207cc0f915250fb64c3803313b901be028806e835f05040d741ab838606aa1eacb6d00662a421e8c45310e90e4623788f6847308e453e40ab810a02aa037c02900dd0e2e1d384628713112c5cc436f874e0e221b2c5f104b22432055c02901aa30f438880aa86ab44bc8048fdc86a7029c545433184c602ca04cc44b01310c9e1b289ea864b227c8eb8e54861726041b989b885a30b6c8434299882612f214bc3a708c10a2e4298305061509fe20c8f1e84fb0f4454b423992f202fc546423599862a42118c22f0511088601980a30152275a0e3c3372209071623785d8837b00cc5b4413996de18745b44137969a18745a3411f8d7e0a843f140f980662dba074c0331681030618190fa811700cc5b94037945a00ce1a780c1006604dc01b81510622022c07c8191025e06f41928327023e30d43fc817d020606342908b0301d24b647e98d6481f303e404581c481f303e409c811e82af1b1446b4139864e060c36787dd1fb215d4045803702a2030409c8c45160a18cc0be90792312278209cc2a5011600dc58b8139198e2c1208fc32701160bd207cc08b064a1012045c11f01f203a4948808a81f300dc07c812f02ee047c2ba813702a2022c01983110182055c1978fc52376071c04089bb0a0214245cc83d516f208840be89331705088614a829925b243bc26b836e82af03e4019803702a2047c269831101824d7c3de8103024605f207cc15701f1047e08f832500660e440ab822f006e0c442d5906113220a5c5784157811600dc0a88137069e2fa208fd01f011503a601b815101821a0435183bb02f9022e01b80330622054409b80c1069e022c07481c704621b3c3ee8fd902ae2d7c08f817d135a30d4096822115a5047e47183110a42047c7888ad316aa4c049624231811603a40e380370066054409b80c116ba24045cc87c515be047c0be91170e7a1cc45c18137069e26ec9c38bcc8443070c800411f87723254237852125b2047c30986c109123cba0e3c03702a203048cf90090d02071c0be40e9811600dc0a880c101d2055c5ab900902fa04348e589b082af1b3c3ee8fd9006e0544060863301a103a6152803700660c440a8813701822e745ae823101a340240be408b806e054409b8033064a0344297808116962cfc46d85150d9e022c6ea87c50fb6040c4ae868115a21e4c247846f0a4206b40c183710a1a1bc45a68b4507c617fc99240d1864a00dc1c88b5102722cfa02bc6ad060e1b4a01bc23902ae00cc06884cb0d9e03a411a87d9182a015c77582211efa2d7c0bb8037026e0d3c0df89b108aa0d447098b5708d233cc50d423981a2015c0bb86cf0fb230540ca849b025a055c01987db1e2603a411a8eeb04423df45af8fff16b61f743da8037026e0d3c0df92ad1e2e121c5aa92ef16ad08d60ab80e904423df406886cf0fb2305401b860d04f90886074815701a21b3c3ed8f13006614542658037026e030413f8295044208d411c4221864e015c13f817701a21b3c3ec8c1504422c5c19a81950936015c06880e902ae1b3c1108fff161e1f743da87db1e2600dc09b8033069e06fc4ce8acd16122c2c05980a525de359213fc0d10d9e1f6460a80571dd600dc09b834f069a2d8c19a81bf1c4509f61938c5084730d3c0df8289259108d627c8f1d023a2e4a110c0e901a21b3c3ed8745006e04dc1a781e1050649f47db809f24de040c16583130f5103de3c2822080af015c074803702ae03dc11c832f04fa020445a8145052a08d44184239869e03dc37a80e902ae034436787db1e2600cc28a84cb006e0c9c7ff8abd15ba13e414a834d15a60c1c75040f781d2055c06886cf0fba1eec01984cb006e04dc1a780f7065e08e45728ae115a61ab418383270da6335455e85c115ae078403f821923ea06fc872423981d2055c01b81451efa0a541798831119e08d688f823481ef03a40ab80d10d9e1f943cf87dd0f761f6460a8033099600dc5728ae11efa0c9c6288ad303c21ab418386d319aa0d5c2e08ad704e2310a02bc0f700ad08d60fc84ed1ea63f1207bc0e901a21b3c3ed8f1300661454265803702ae03dc0e2c327157903de14a922305323ffc0a2829b03c20a0c27c83751f6e231c462843080af03dc07480d10d9e1f943cf87dd0f761f643c38033099600dc13e8ad3060e4a0c4358357064e1a042e0827100ae2af207bc0e902ae00dc07b80e9006e07141978ae523760b420e2c0e901a21b3c3f2879f0fba1eec3ec87870066132c01b81c50d5a0c1c94186d306ae1a042e0832704e24dbc02b8acf116231aa0e2c03715a503de7be8ae481d303dc0ab80e9064a05140688037026e0d3c0df8f1708d2389c4e38b4481d3034401980e90d9e1f640e280f702ae0514192901f182a49a40bb819509361f743da87db1e26) (ReplayFast.packedGroup 6 0x14ec3ee87bb0fb61e4c0298bf1127e2fe42649367014a0d9c1fd8c031ace1a04355858f227e1b320dec0690066145405681290a761f6c3c98b6b037a00cc5b293a716cd04e6299846700d200cc09486f50c7204e476843678a4200cc1b092850c410d8626d848b13de040c1b890fc845b3d7437c9142837b01a40de408b80d2022a0b6c1e105060d82062c0c7018a13b4012415d8d024112094c68b0e99030e01980c281db03b426140d1806601a45b240c3a09a2d02056c069092101ae4ad826e8047008c1b59249025101a66528037806601a403580371f4202b42668394815b14cc0348be8806f01a401b407d9a5a38340708d6880d7110c034d3470676464c03e8fa10fba3f6426680691342042c3dd833b03060c740b680d100d602b42908b612072440a056cfa10fba3f6426689a1000e3fcc5b0406b82163d840358007024a48dc1dd82bf1bc101a619d919300fa3e843ee8fd90f760cec0c1831d01a201a405680c3169e445c6668be102b6001c2e086810206148441d848f0de2135c2ca825924a1030e910806a815b05b40688b3e80d73d84116406982ba01f47d087e50e660cec0c1831d02da03442988191083e02b436381331f421f9439987dd1fb21f6c78984cd021a1cac88b815906ce2f545ec892b163a01ac0348455014621fc06187e8815b0cec0c1831b00663d842198007024a3eac151810d0ca602b49e1441f81a205b419d818306362d7c58c845510fe02e477982a324961a9219fc8a51bd508b636786ea82db0cfc0c1831b05420c748dd807d02da0534068822d0456055c1dc8007024a0eec340866103ca0fa604085c6845b0cfc0c1831d1f4614c4019918913c246fa0b6c33f00fa05b40c19027063a025c116919f23821a04290867882db0cfc0c1831b05420c748138097237601f40b68fa10fb63c4c0a680d102ae08b411583b9000e04341dd872b0d020dc420f83e916a1107e4948bc91dd215cc8a281e50b3e17745e143e99f421f6c789872b06e20eec3408081169e3ba42b986ab029607942cf85dd16850ee61dc85211dd2482c2b9422d80fa05b406885312312057c11689e11ba61baa0b6c14d067e1aec7f782fb000e0eec6728681040e1b6202dd1430bc20a1c02d859b03de2554004899e82bb03444d7407da68e060c06885310cea01f40ae8a4b14aa29ec06084cb0faa001c3ee89e10f763ecc3408cea82bb25b403e86750676060c18d831d01a214c40ae8a3b0faa1f6c7898a29209a001c29089e12312470451c415d94a6333c3ed87dd1e261eec51d8a29209a001c29084cb145648547d98f9b0d02057203eca3d07d20cec0c1831d0cea14c451d87d50fb63c4c82680070a4227848c491c1147225b422a853103060cec33a9027017228ec1f487d50fb63c4c82680070a420c744f0918923820f8c03083b90f26025c18d829f029a46ec28a816d018e105420f80251462029407583ff04e217fc326815700fa1bc47788c788ceb0cec0c180d100663d840038125063a0fa408983290fce376c34082bf0ca61bac6f0919f246d0fd6315862707e90e563ee8fd90729110e06880e887d30344514439593422d4a0b6ca33147610f40b684cb10790e4e9c5831c8247208403840ed8a2a45141b984430eb60e4c1ca810707f61a0c34283e881a303b40918cc70d7e03447d087dd1fb200cc5a9911716e103b680780ed0f66048c01b803316e63e843ee8fd90fb63c4c3ec84cd0d32148c0198b5316d604cc358810d0e5619d40ac837125662d9235fc037024721bc09146af9b4e36643658dac8cff079c16943438676405a091c67f02460d0c90f467f8522048a2fec6812535030e28a80c28b1f136c2fe457f8c7e15fa244c4770911130e26190628b0f00cc540455580664afa24cd2770b1d053e0a792f888db06cc2c3444f9ffe258a158c2b102b510c60e8843086d30da424c41538d72419a030c4b100c1052e7d087dd1fb21ed43dd87db1e261f642668523089e17147fe81530ce9048e091814b198e2d7c19d8081121211b48429093083a060c33f85d3265e15ca236cfa10fba3f645cf89bd23fe056c88b86bf16f5052e51c81238296048c7d087dd1fb2331c8048007222e04344d891cb16ad048e19d8fa10fbe20242368123210a424c1ae85c10bfe09c4357865888db0cec019900903060c74003831b021a0eec34086eb0eea057c005814708da091432993c3137d052e0a584cb0a2a148c19d8a3d12da1aac22a8ccf0fb21f6c3ee8fb50f2640240c1831d243e001c8c4835d142a11ac13880a30aaa02e4875812d093e28c430183e51d16444c519414b867628ec4b6908521261154667835d0b8217fc3ef8271195d048e7d087dd1fb213346638b610266052c03381590206043409180068d9f2b9c00346c7a312278400346bf82061df400346af889211544db414b86760784140896b1ea2052c87546798776001a2aac515014611542aa467588d6043439587d107560562336cbdf00662a9231dc43f17f107de26081f68643074c0e883208c6f07448db87ee8c6711442258bee877f114c03687bb0f6a3f641df86ae81831ab4060462597724a2c5dd46238f9a13d4907462184422c1a30ed02711a918360818fe51159035e06b8d1a8c0300cc5b345fd82c6207a2f5d2031ad1124601989b287cb0f9430e84908bb7))) (q (q (ReplayFast.packedGroup 6 0x14e400887db1e26052c0868a0702062b8c03081290d5a0284061805b83c20a0402d40c3806e004465140a18a2a00dc5718455020614cc56b84690a6a1a0423c82d3225e06346ce91d90165018628a803700a6004403d8007098214e43ed8f1302962b8c22a810d140e044408187df10121f9439987dd08d6148c0518277018a03c4027806715a61ab403083a71e3201c40968725093e2b9456c83e5053501860688ad680b713a45df40598b8a03b2011c0610023001c01b853300b2008c05084e700b6044c008405b80b2028472680590a6600dc011800700b6405c1978ad102ee37dc59f405b80b2028427391990a6600dc011805a814314cc01b80590046001c07d80590a6600dc0dd931f004601ec00380370a66031c08681fd1411008e2eb80c280230cfc3f389df02ba0044011405983be001c02c82a500f600dc63781f5129a25944ef80c910b60282112d06b24a61baa050c113054a1f9c1b386811dbe15a405041f5800e07d402c41df800e090402c40a1a0d61b645928fd680b301641b0807b000e08940818321044a001c029810323960d8436484c10a2a14cc01985390fce3c243ed80a301423c4c195847d0f1e16143ae87a5102a077c1bc8689074e114433b84691d320b0c72c422580b20d8403d800709820e0463781f680b314cc01b805306c2001c1b591cb018e14cc01b8053037601ec0038699210a424c1b182f719d60164592822506be3104197831f18c609d41228a611e363cca1b5c533006e06ec003810305ee12221b0c03700a60d840038ad106d60e062738699210a0b4c824820f02dd0d860298007006e14cc0dd836105ee0dae08191cb15b10d9e08987e7114a46ba120c113054a09021b0c0370a66282408680c684eb05dc260812f04ea4262190c4c10fce1a0449881f684eb09d428742f78d324214169820d06c50a76972853885371c642e18756851f170c1cb428d865e487a13ac10d0e9e1d443a28fd90bd901d63ee8fd90fb61d143ec8c1502ee043409790d51ac64a4a029c00700a60a3450f89be80a709d403a8007006e1454299828f02261f9c4528681055e031c029906b1bd64d3474b428f9f26130429989cd2336270c19c86bb1e864c7c0dd814518910a3603a89ae84eb001c03a80371322044c42288470482139c20387e70d021bac02c86db265e10747eb4241806e14cc06341fd8982043440888b883ef2d4466d8b3e83eb044c19f41bd852a0ce413d898d1f8e0bdc81090170c0e24320cccba319b62d8203ac07500f6270203ac0070982145403a8a5f19b61f6c78989b102970a5414683391f8e09d45c7801f03f900c62608cdb16c223844728a2b00621aac0a54159800e130428a8139852a0ce44188a5f0fb63c4c146820106b904c65af919b174104a601b8ad281f7044c063c1250376376a061c1bb221102b601b8ad08063297c3ee8fd90fb63c4c3a287d9182a05dc260810d077604bc86a92930e56056c34181590262021498d80310e3e1d04386828f01f5024e8268ad080eb00dc4c74061806e2b8a029d2dd126100de01b80530482022a029c03700c2014c7b7818305220d2445d919f07c20c6a029c0610126014c03480331816301450f8bbc80c300dc045832103e900de061803700ea136c0568069011614cc5e680b9028200cc190851500c22c1c05180c506522ee2062c455192d01860c1853113c21484237806120f212f42fd86c10d7a0ee2061c075015a01a40458533006e2f3405c8321053623e483c829d1176255c063862f0332481a03ac09300d200cc5c980751812030c50f8bb88187022c01b80330a6601a41908bcd00ea41e414d89450282442c45d84a70d82031478f407580ea00cc03480ad08aa024c5c984c10a2a14dc3ed8f1301862dc203ac03300d2022c2998037179a02e4056845501262e4c26085150a6e1f94399887f160e0c8414d9079025201d409c40c7806621f4075893c80eb0e6406384e504560d240a0910b1176106446480750c6e404c1c083d88253022c0348533179a04a4045813992ae41e208cc1190cfd034629a884b1969024e807808b8116014e02981830a6202b44f083e301a2148428a90f9089602943ed8793110e0ffa029c06900662dac06880ad006e014c0a080932395034603486008127040c94f4053815a014c049803300d218cc06884c90a2a14ec3ee87bb0fb600dc26d846f030605040348531006623ac0408b67014a0d847ff86810d3e1a5c34789e116822dc41f58fb30ae60db45a940d18a2a00cc03486330a761f743dd87db006e136c2378183028214c449d893917de02941b08fff0d021a7c34b868f13c22ecc5fb83eb099615cc7d9836d17b5024e01b80ad028201a401981f70c6604e481390eb065e024c068416d8c2205b2049c5150a721f6c3c9803316d62d9c5a98373014a1ac404984f3144904e6029812982720342069c0a5006604a43ad837301261ff41f380d2827300dc034803311d602045b58b6702721d6c8a2829b0d02040c33f9206827300cc5b58b67168204a6089914480a7060c0348033025214c40de89e107c600dc7ff81390a2a14ec3ee87bb0fb21f043ed805306d623ac5b28b4116ce4d9c264924d06ce2dc405c8681204e3ecc5a9436b8a6206f40568069006604a4290803709b607142998461030627841f181390a2a) (ReplayFast.packedGroup 6 0x24e0298f9324ca02c434c821f018e06ec083833b0125031e02992650362018411240b18262014c7b08f9300d249940d8806101620cbc063819915bd031e00380c715222d745a5876b1705034e089902e818f00440618ab301f62a5a058c4e706ba46ec04981850d2a08ac12c8fd7090e1bbc81086df09f604fc92540ad81a62702034c05324ca01a4056851f269606d437786ed0d021a3434d80531ec226e47c9926503be0d6406389771322264c18080b0818f21844be898b230e25ea056c06902a204c2034d265015a06440da81b100d102b606380530d3602b44cb817100d102b60298f611f2626e40ae80ad12fa46744c240c7998625b2060c12b000d014e1408f430182014c0639265036a2b4a029c07b0182014c93280c7036a2b8c93281b50a3e4704078898f15c206d4572830921da2b5c94c86390e7e2b6a078d265036a281a063d26500a64ed40dd406992d225cc0348966818303040298b6101e2147c21786ed16be1a0451589b116ae2a140529379115e2d640039299201215bc90a8d9881830304029926500f603c4295851f085e1bbc37685ff0d0226fc0638ba320e63f6454a88af000e13545319009038a2d3c0ef830102160d6474185831b31031e53d8a5302b10306029807b0d5a04ec06080f10a3e10bc37786ed0bfe1a040ac830917c240ac40d881d21ea1d1454b8b8902ee042c0638b5082b304ec4fe8177147a0cdc87a8ef50f7228e451880a5089a3a2a078c19103764992060d26522e2147c376868112da2f8440d90f51381014e02980c124ca06c40b640ed898a1a1c0898f0e8183014c6618b5d00a6330c5cd926501da05dc03d81b100a6330c078813b032a1d443c4815901823ffc356813b16962e0c18191b51add030693280ed02ee01ec0d88053198603c409d81950ea21ab4003846b0a52131424f80c10a3205643dd874f1e2608bc1a781db0c7e467c340847b0d9a0ea42d2857b0b921e343fa41dba4ca001c06081b1198603c45a58b99098a14640bb813b032a1d3c7898793170611345ce81c70502487c27c81e109e60c4c83e415980a6330c4dd40ed846a014e93281b100a603b40088fff131e004429091c115c62b4437681f50d021f743dd871315a503b69328053036229f2029ccc300f603b400885211ffe47040ac801114c6148428a81770dde17fc0ef832f03ea1f643ed8c150f2640dc0298b5f1f7e11540ed8b5683eb333c3ea90f91851077e1ae825905c903b603d8a8501da2a520dec6ab0d5a2d8a0ccc01114f905c6423884512ee089434b801082db330c56f415d931600444fb4159936226ec4df8b331381026604c83d1183a111c612414b857a393a070c5170bfa451206dcd3901af035c06d80e11aad04c61408107943a041a096c5d3262504a660991531bd5048e039817082230c0457c405382ee014a069c0d3131d041e0dd836281f74c4454240f1973a0cdc56f40ed96662a5a069c337136103462898f14818f40bc499810325c6001a062c01d001e02bc89940c38896115455b40b190c241d44c940ad802226ea050c8f11375024e37692390dd500c68099022803f007c009800b003600c2030c01910b501660dd931e80a740dc5b14031a376289a011c4cd025e4c348ed40118046001c260851500a614e43ed8f13002201ec030904d16a2001c260851500a614e43ed8f13002200c4011805900c241343ec90f514462cfa030cb871ac22d3a02cc023000e130428a80530a721f6c7898011006e024c01b8aef1ac22bf2011c02300b205dc0ac800700f600c45b18ac71bed01660ac80070982145402985390fb61e4c3ec80310c7e008c0bb90f511c62d5c040844b014a49d48e58b5902060164059822f233e470406984ff0c6a2d5202ccb571b4a116492d86ff16a9008e01881590046001c260851500a614e43ee8fd90fb63c4c01b8ad915a6112c8e591170206281c02c816d202d016656c80a5000e02cc6d282870e3634448c7837315ad008e008807b174600c40de80070982145429c87d90022008c87a8b60806301ec00384c10a2a14e43ed8f130062004402c8b9f209a2d3202cc053000e130428a85390fb61d140188061014205dc0588f13209a07dc03a87dd0f6a1e4c46c8a2911ba2d140528a1b00b2040c9508b428143130428a85390fb63c4c82680ac80c3001c0298011006213040118177169e044c50d8b8680b70ce47e2898d1f8e09ec1ae85091bda096423f403180f6001c26085150a721f6c789814b00c204c405080070982145429c806102ee004403d87db1e26052c0cc8031233637dc1468b1680632c145b18053000e130428a85390fb61d140bb80b10fba1ed43c982a5002200c447288e116ae029450d80590206016c5aa40a180a6001c26085150a721f6c030801100f63c4c0a584c101463c240838515018a02ec05e80bf0a721f94399845504ee03c40bb87db0e8a02c403a87df10121e4c3ee846b0a460664050919b02761ab448b891b1712127c38787570c06111414740a196ae23944708603088a048a030c03715c2014c22a80070a2a130429c87db1e2601843f38681006e00440a587dd1fb21e4c57180a1018604a488b8a0719360784140806b0bfe2b6428a8fe88143145426085390fb61e4c3a280370146063c27a8f3515b1018601b8ae1006e001c260851500a6)) (q (ReplayFast.packedGroup 6 0x1eec3e5849f08f61b342d2857b0fe50a26457907506122bfa142cb4d10c627ec661934b1fce25d402d89f9133202045af428186723f1a13dc2410db909de048813884eb34dc11e8d1a820b346c6cf8d7710f6369a040c177025e134c355852706120cdc0e390f520e646149af84f10dca1b8c40d8105093e1b44369857906d101a6040806884db02048f3402f810200ba135c081240d00c6040803084d302041fa425d81021d82128c0810835093e04085cc848b02044ec424181023f5a11ac08107f108ae04085f6844b02043d04181810206020d6c0810359085604087788407020486041fd81023fd20fbc081260d07d6040840283bf02048c14149810205220edc0811ea50756040862e839302047c441b18102404a0cdc0810fdd06660408ee8832b02042b9419180320ca407d418f803231ec07d418784a636820bac2331a5d05ce00c8e6d01f504861528661166203f4090866102c20ada0b8c5b9113505b60b68d7504a639720b6c24f049a36a20b5ccb7197214320aec16b02ba05b421a843f184905b624a816b914605ac21e844113d105ae45189e708aa30820aecc2f064e112c61140218c2203ea00bc021001e007400b88690daa4c5c455412b825605660198890825704ac47541538cce041a0a5c1d1039a44cc6b680fa827309a459c80fa8257236c0e881cd03a604ac15982a71c8904c62ac91f681d303a4541412b803203ec72782371ce9048e8bd80fa82370ec46a14111849e390a087c4e71e4e0b8a085c75504d603ea075c0eb1ce208fc748410784da075407dc2f514fe00cc58380fb1ec20042080c301239903ee53f80fb14fe04049b8803326422c1a080ca7f00662c1c01282f481f700dc17a40f18d5a3352075c233049239f2058cbfb00662ad2043c033156100be0e88b2a8007000c017844f03f601fc2ea8218805f02c4001846f09b60514856810101d614141cd86c50aca158c2ac808705d600bc11385d50b7d03ae0a2815681870f54047c0371505021e218831e8007000c3628563028a3ffc0fd815705f2021c1ac833d2049021e001808709b611bc0a2836d01e2033c7ff8157011e03ac039821104160a0c05881bf05760bf431c8e0301860acc70d40f1828a0d140ab40eb89b6456402e9027037d023e00180870506051426d846f06da023a061ca8316a200cc09b82c70c4a373a047c4db0a49021e0a281570006136c237836d010e01747d180ce810f136c058852125e2000c14481fb089e173c10c86c5028a0be40ab831302c6386c7018e051c0e36dc159854c8007051426d846f0006113c0fd80870b5e0852043c6c5028a11bc26d81fb05f20bec1b6852b010e08542e785d51346119c680408786261dba001ca6d09b611bc0a2836d0b4202c42908611000648dc13281fb010e42b42d792f113aa118c4734087845e0b546398cd71992021c0e4400381861844058814509b614842378003011e42b476d92f08007097411785a119ae089c68685ef01d616cc6648089000503ae258910e81871844058852104ce030c11385210162099c061852b0c22006426d846f028a0db423280b10a42030c6718d0d1a0231cc32480e507d9030e26d846f028a0db41f786c50ace159485684bd0a1a4bc41d1809b205902c60a28521016102ce00c80b280cb08f473a4061849a08f471c4059848e014e1298e90804b0d0419c8533004a46ac14a883100a606ec7a0835b0d021a8c100800726320b2a029cfff000e13042888138804b0ce48c98053004a2a0a029cf4300a6018402c8339003214c40c19027023e0c747a492552312156c37589e10d4d018602980251ec2001c092810f067d014e19c801900a63d0c105820118223cf46464053804a2a0c652802500c231bc54a897900ca001c343805280cb0ce40a2938302ae46ec26d85210162303437785730bfe4cbc0618f53266a01cc0fc87df1526202468a40258672464c19c80370a664d3c0088515006e0ce400c814509b60bcc9c1844f0a4200940588f4304e2055c0308c0d0dde15cc2ff932f0be217cc0c38f5300e63d2c0fc84b700ca086405c83a10b8210b429d87df101219644d480eb165d02c626d80b0804b00442908019089e0ce40a2938305e6136c01b802502ae0d741388c0d0dde01842ff8573223a4cbc2f98383030e05d417981450a2a00dc081811b02c63d4c7a581f9065212dc032821907421704216853b0fb61f7c3a28809031e196405189ca804b0044290801906720bcc08084db028a11bc01b835b22b205ac091820500c23d4c17d8025063a12cc12840d3a3121432063c0a307a503161298ece80b314cc02c40c19572357a058c11b254d02860c392c28133026405040938a3e2b0c591846280d3148493840538fce22940a540198d36014c7c98f6100d2499400380190a56330c28f84df269606d421781250dde1bb403085ff0d021a340ef8359012602c40608a07021a3264568812903a60bb40a98ee88183218451586b102b102c60038a3d16a222bc08880c0812706d454b8a8514fa27f48c38a828033014c7b080071f2601a4049828522f60d0c80b80c5020e0cbc0588a910032185c56f8177018e1bec0b9874317ce034c5d740198c2219bc33585df08c2080c4ec80190335031e5f68c270ed62f4a058c0070022297c3ec8a7d1f6a305454b8fa51509) (ReplayFast.packedGroup 6 0x117a008c019002205e2009c313031a027404b8013067201ec0dd8d8f18e631c46cc8d91062a1b9c167816302c2059406b91e108be35dc00882d913a5063e0b98287031d090e62e824318b105ce059923702e617d400c807b0446164c2c59237066e02cc92a836b083a0e4c4c4815d9ee231340ae8da487271abc12683659c9e397c3658e5a86c72cc401c409387ca315c1b2809306c50d961f2801918ae48dc0598e6d18ae00641b583e500f648dc059925507c20e4a049d25500320dac2958ac3103214fc04984a1094a0d94215439382ba31341c943e5803202cc1d0c9ed1ad105d61d0824302ea34c2169c2d307c7198401c42cd859a00e21f0c41705e90e461da9055005a3daa101c3b707223a8a0a3cee7028e080a0aec42d02ba3bec04c43bb84160f6a1c0c15d19410d8600c831706b20d82030c01924f601840b9436186c2251a030c019041249ec05f806124863f2a030c06100310dae2f98ceb0b26088a1b0c2f50b263f2a104c33d003102fe05f8c5682a7054c13340bf850e02fc0da801906c20dac10483ef02be026c28f84a3134d0dae00c927b050e278a1b0c287017e0d7400c927b036e150422e845b13c649ec29583ef02be11c418a846f245231c41238971112a336205fc0bf0ce607f62a086ee817f006493d824b036a042c10483ef029614ac1b08541017e16441dd809b0b9e07f21b0c66f0b5a17e47fd863c847f08fc6d4406180c20cd69168d8480c3018400c426f8bb62a620c6c5f5077503a60748bf2830b057c0058de880a7014c6c741499f620c6a09ec6690cc6092a075c14921020dda074c18d01d502fe2b080be81830d4474240bf8ad209ba047c62b0c4e072201cc9af070249ec54180e9011e2d2c19a836b030a2b4419c91e300720d841f08b4880732d141b58ad1017e2d1c19a80e9030a0ce48f1808f1696029c66880c1036e4a645148b43027a01b45a4803918b6344a1f0ccc30dda4dcc514433586d60cd4074808f1696147c7e586ef0b2617d4111433581d2023c5a58ad115060cd45a280bf168d06161b58ad1167e04ec074808f16960f840c28fca87c303a40478b4b1506028c1b58ad102ee0cbc8b4874f0e8a330c5149293169247ac1b0927b06b2099a1b5c183150603a401b833b16964d840da91cf06d506b601082832719023e0d6808f15a10dae1b58147063906b61f183e103590f8e4d78b4d07c62d3c7c98b5108aa00945418b3f0a2a4c421f1c07b07c62d420d6c12b07ca2d4454181ad00210f965a783e39666009459f43e182562a0c9c8801087a70d248e8427b8a264d4210fc21f04f50f460718a8687530c341d44035806a4b021ddc4110031087e10f812a8773194409541d383a619ec0ca435fa3760d7a13ec27d00b5099e4f1826684df0894377424b849609ba1d0cc0f1a61034e069820886eb108c21481a519ed0cd622d8334867b49ec0b6420988b6082419ac01905ca0cf425289a681bb03746a583a106ea347a071c033066a2a5a069c45b134e217c25084a501a610941728be481a7147c295819f01a62f9206ec0dd01c50ec63499094875f10a421384a523410e861d089491a950ea601982ff154d0e8e5578037180d0e864a48552873f0a5407d43978d320b4a1cacbdf006e2a7a1c9cd67049a37f2142c53105090e461da83b11a75049e273812686eb037c06c8d1681bb03741ba40e39b76039c07143838706276c2268b988707112c22489dc85d31acc2d382e887030064074432d83a21c1c59280318bf200c2195c32d00660caa1bcc57711390dd64a48dbb01aa36221b6c183063e0c741a2924a865331c41238ce0845f19649198292833309041c8418da192278a045c6b50d720664378405b952603e402d808b15c203e400c8329169a016c0088fff01f2016c008802516be06345968b331ec229da0c6c0f900b600641948b4d0a2a00440128b5f0a4629e48ed85211ec21a8c37887d90fba30ec3dd8fd9061220ec0ad84d70206063460f8fd318c20eba07dcf1d01f5028605080fa81a708bc069406980d203ea017c02f01f501ae03580fa803f007c07d4019803203ea1b5c22f07250da6117847e86ab08bc1aa4367845e113a1b0c22f073d0d7e1f480fa86b74a1407d434f86ea03ea12ec25d01f50d0e61880fa84a3094407d415f845e057a1a0c22f18210cfe1178a9a867b08bc54e4337845e12d2193c22f27490c86117894a860308bc48642fda3b203ea17dc6e901f508ae11580fa85f308bc9914291845e0a4217bc22f0cc90bd6117911c85e708bc30a42ed845e3f72172c22f23110b8e1178586859708bc83f42c9845e47ba0efc1df01f50b1e68480fa858b2cdc07d42c3845e3cea15dc22f05910ade11790e2853708bc1624199833203ea147c60b01f5099613280fa84c3098407d41e383c603ea0f7c22f03dd097e12f80fa84c7098c07d425b84b603ea12ac25501f5096612c80fa84af095c07d41e183c203ea141c28301f509be13780fa851b184c07d41e583ca03ea144c60f01f507b60f680fa84cf099c07d4229845203ea142c14d215909b613680fa838f430c34f8c84817f1d4c3d580bf0e5a0924825405b9526006407d8b990652330c1428b4d269640247f38fcb00b605f43408b5f08d614641448885110629e45088a7714a6149c0bb81c7027641cc86f86e50dc6)))) (q (q (q (ReplayFast.packedGroup 6 0x19c42a184a523fa034c2a480a9042e03d43ba809681eb200422d82670826109428580f3810a409c13f40d38c5617c406940a988b619c431585f100763b8c40592a50152147c2a184a52376034e1158195067e165c0ba40a988e602a404791e28153116c33885f10a92150c25284a90152034c8ef842481a715c42ae845b0dae067c0fb40c3888e0432054c00708b6065a042c007063e0c74150834c8077021401d409781a6099a01dc02108b600ec04b865f04ce02a4047409788b60ebc3389255245d00ee105803b0ce217c431581cd00420d0428f8214811f14ac010851f06d1021693d80208023004435740658d5e08f403280f5050d013e0038b68808b0084141812302561bac0d6808f0bc219cc34a8097036a3ee42304029800e18340e181251ab1008e0a98c648027386c0098e03056600e2009c013056a00e2009c0070256376c09288df117e01148f5837701e603f470781cb054e030c2ed826f00262edc4918ae9099a14547849061092e008c01482d7009e021407b417582ea0b6e1ed823085b301fc11842d1800601a214dc4ef05350b3e31c8ed0859b1d4c6c342cb8d463212164d1570461085610a86ec855b078410e4221855a001c30d8220855b001c27783a284430e5418482208357001c0d781aa8537001c5b8425d88a64532046cfd50119092600384008463126c0038b648447001c11841b7800e070a086c10d036d07be00381ee82eb2fd471a83b702e908260039369124901f600381c300f905ce0038173089618ea04bc25d012e09020f4c00716a504fe0a2813f0545079e0038aa9006e02c208ac13f022a05ba0c7c00707a9014602883908223001c543403191760d24018907881f33a8c75583f707e102ce00380f8805b3c7c083401998f600b2003c00700320822016c02d02224572016c1111d2100660598007031e00640f381e90416001c3779231005906361298ec68033063400c820b05da00b20c6c019031e0b2c005818d01d1063e02980188223092408841559cf208f46d240f58d9639fa038c5590ac6063a037c57d1eb500b600c820d0402001c0948155055a094c6a68ec71da6399c037802d076a014415d839100e237c4053871f01ea088c74d82d505350ab66cf8da91b4e346c6bb8581076a00b402885a70e41055600c815504a6367c6d38d1b1aee01440828d6905a20d646cd41559a9a01bc0aa82bb1be10a1e73d823d1b4d02fe05f840084ff210c858408d8b72023413f8106850316340e9427586d2278a11bce59046e39e211fcb31059906ee0dd8e7d04a636120ddc23d047d035e226838880df35347638ed31b52399c06b806e815719ac02d80ab1daa3b4c3218e8e81573b5c74886410c9a3a4a012c0250155025e04b810a825b04b40e440538376014a121c20d0db1046e08d8d411d6e0ed475e411b823634fc1db8eb882370ecc08d423b8d1e1a7c0ca42358c961904756423387e20fcc11d8ea480df15ec0374223805a0ed4028876526b508864ff803714b907be5b68037150d07761d48aaf06062a7a0ddc247049236a20c8c435032101be1da85a700de172a0dbc0a50a3618a466f83730c4506d628f84df025a3f2c346826c836317c40d841918a3602943d3875302061ee43d8415d844205720c7c0030d4d05e66db80d91ad105ce24680b082bb25fc0538aa8826f39641268da4805700ac0ee406580ca1aba094ceb304a63662041c633010504163b687af0ece1e8c1da90550c060de2037c3b50fea1fdc3d1872320aa029c03740d79db21b2c76940ad815a324415e8cb2815b0ab41558c8a8133431405684df0d6e490466580990d1a08d2056c4df0d6e1b7c3c191391f162262054c243048e093465840a38bf217c409c4099985a04aa04bc5f90cd5024e3319236810314242398475063a0c7c1a282a280f704a401c40138bb62902008c24713e5001e0568007003202cc009823d002248bc1058275040208341aa8e611cf625e473b80a710f50186224845513050046003819100c2006405480a31392402400840618322001c00c80a901462724030934b1311018600c8093000e01844e881b712e202a405181b5132a21740c880ad017e0d84040860880c3001c00c80a9014606444e4801305010096053830a800f02b4143807b00c2024c059801904460bd42f980251ec244e41aa8007015a082c1069101210a43fc0f782c90012002c087809708d202646ad84231b2a368c15a81370871025e0da8cc101921022012c0190026024c059802506b2278a012c07b0032004c0128fcb06aa0c9c4f28318804b006418b805b00c2088c2f9807b05ea004c059809701ae02b4105820106aa36ac6d3805b003219146cd8d991aee369416d8c4d2686041401280b91e7a3e045ae40d78466360c3238d7e815b0064059801313c5025e03d820d06b900964bc89bb004a00dc056407b802602cc19a801880c300642cb801301660cd2009c01306760d74049809719d601ec0308013036a02cc00c828724aa0cdc0ae409780260cec29880190dce025c92a84af06d1025e50e801280c3004c2fa80b3003201844c48097246e088c2c585930725025e437801280c30cec8c985f50032107411140138026018405f92368027063c0b985f50032024c0dd8367232606340058de906720a1c0e8824500f602cc009801106a6) (ReplayFast.packedGroup 6 0x9bc2ed81b921060852049c053007a42e43784087807a4b6c96c80539142402402940658372151402640539bea0f3401e8001051a48c4450828f002204ac02986e10d2e08ec03282d7010d019626b846f050a0192043ce4f1bd60af401c405389ae014a030cb3102422b02029d1e506c5004691d803d000207342ce912f1e8a493c91884d7078a0044147802103c2014c02c806105ae077c64e814d00cb01940dc8f3880cb070400940618d2e087a02cc52b0a06141429689a50701014e0008021101601347574051889a0c52008c20b249e44bc91d880b0ce601340db8e2680030144000801918f5000600c8001030a03a2000d27b00020042012c19d00c1004600c8011065209d2011cecd076a3b0a00cd27b0032008c0aa80230446199c0dd40238446004482980230032004401286f10b36014c17680490d460e32029c20d00a6082c082810f0462094c1a940258032008c1058d4b041a49541aa80588047088c00c8011004649ec37786670049008e93d802280c3067c0d0819a80b30924082810f046203546904053830e3b22012c15f01360b94008816b069a09346348368803300641188249004a006411882490876111c22982a10076021c115405180221bba00cc01900a249ec0268315049200440538435089604342968135084206dc62a83012431014693d82490022006402680510066031c0b98c7118e604d41b481b70741014600c824900a203cc22580f480a3006493d8249085a004418a80a7089631c463982e306d24024917912f02090136124817501ae00cc0588061046500668488222802301342908019225e0044216851f049249ec0128231020a014a026c521003244bc008842d0a3e092493d802504620414124842d13c648dc8ea89e305860362012c451088e02c200cc51f0a02006419e86e724f606fc9178e6d24aa06ac189823e80330064008833d049249ec917925502f10046026809f002205b4008804d0a3e148489780250416094c02c8249036e029c106820102a23b4c733818d00a2353202cc04d04a600447154025809a0164008c025009a027c37380650126082c10789e3246e450c008829a81270a9c7364065809a093404f80651cda48bc69992551b7203541244065809a009404f8065012608344f14065809a091c373809f0a3e01944f19237000e27cc14d40658b2e01343738025013e199c6208064804b013404f8521018a091c09b81551d1a44bc10585970bea080492a8ec31a960bcc17b8e651b9a3b441ed80c700490316062804da4f60132082c20d0775013628f804d037e35a2026c04d0a3e07ba026c24924f609cc6c7927b009a0a9c6d240658486019414d404da4f605b493d8521225e082c100820d1a3600cc191826f24f6367c6d38da9212604a46bb829b020a169c183804c821f367468c8da107b60c9a07ec2950109011622b8230805303f401486dd10524d32014c4d9024d001e0228029000e450c34c812b0bc206b4339826908c208b40db8012808b00a402291430d3200e434b825704be1dcc9098337057100a600391430d3200e434b815d0bc249ec0b6820b0576043c014415d80320c840294007800e450c30380210d3200e40958697048a00a6191815d0051001e8a186990256181c127869504821a3411280210d2e0d7486e877518f60bcc3338249048a08dc7dc90ff04620adc003910f08a20a2c19d435da29643220f6c1ed04950d66272823086a72224760411b82360b6a1a6cc67049a05aa1a0d3c504610cfe28890cc86773a9c69e404f951a00cc02742a78cce088a13ec27d00660a9a19cc3dd04610436086803315750cde0df877306d90cd630c8248864f0ed4118431fa02242f218cc39904610c2e2e085c5081e08c20e1c4dd0461065e86285ff1f961a0479483570d521e643cd87030f76202430b84930caa17142169349046105d6185819702ea11540e1420384063aa218bc32f0e0a0a6a0d8d0c51f96164c81181b10e0d0a86150844704672adc01981c281ef280401980f681b3256411980d901ca36fa119c61f1b9903e611980f8862b157c06e403b8a3e00ea041c1b32561001e003808283bb001c0ee415d800e0572137c00704dd0c2e00383828163001c05842f9800e0f4217ac0070cd90b5e0038498854f001c2bf42a1800e0fb2143c0070ad509fe0038be28003001c00041bf800e06fa133c00711d9099600388e8847b001c47541b9800e06e20e0c007038108ae0038bf8842b001c5da41f7800e2f720e1c00717f9065e0038bfa82eb001c4eb4153800e2ffa091c00714b104360038c0081ef001c52b40f5800e2ab2079c007155103760038b6681a7001c5b640bf800e28b2054c00715f5025e0038ad4811f001c5064085800e0d3202ec00716e500ee377800708b600ec32d8097075e01740d2880b1002023c010851f134e0be425284230a1615440429018811f178401d405d8a3e00ec32d845b0a861294211850b0942023c18e403b800e116c01d865f075e495404b805d23c6065c0cf831c812f152c2a484a50ee100ee28f8007007647f4054845b0ce23b8c40592a51002150c25084a501a6023c04b834d01e60a8489e4097812e116c2a480a90076069405f80dd24f60992079c00708b619c42a481971002116c0d281a1017e03cc06e409788b600ec771880b254a)) (q (ReplayFast.packedGroup 6 0x58459a40a180b604ac01b90c503aa057a03ac069006e092403a806d836601b200dc01b2496028204bc03700d2147426a846f0a561762047cfcb006d01d603491eb006d01b601b8033009e064404b406980b600e403480330492029406e4069806e3f2c01980690581010602080ae80d3092401980dd00d202cc2268681006e147c02d812b0dde17fc09f813702e6070c036829b0392090406c86de80db044c26290c701d901a60aa803680b7000402d806d00d201d407a808b85b20ab202dc0b300ea01a400e803700da070c16c81e1058e08742d980e90116023c0ca83b10146017402d40a3823219ec1a7408f80ea01a401b806d0386028c02d831925a1022e036807505b202cc01b81c3008a016e124805b0066025c06e804f0f4e24740c9406980d2016c0198315011e025a034c037007602cc03680450152022c034824900b60a94019912f012e02fc06e80a5089a0b6402e80090016010c6a580c91aaa35c405e854e81530c5402d8033012e00dc03681c3011e011418c81210422048a047c27104920b34027408b80da01a4124805b006e00cc7ff81b9011e03dc79c8191008a02aa036c06d00d200cc045806d25c600da045c11d017d01b602d8033012e00cc06e824900da0a6c0bb803700660b040aa86290166040c0bd82fc80eb01a40a5406da69600da034c24902a201d40be803300b6025c03a824900d2029428d803702ee04bc036937f02061cec268406d8492016c0a881b9006e14740348075018601b404580a901660a6c1df8747205e040c97140a9806e00cc01d91eb02a5022e124805b006e00cc99591eb015101d601b824900b605440dc806900ee00cc03a807b0166025c9bc804e80eb00dc02d81510372070c03a40778076011447780b280eb152c01b40698066037202ec1c30632061a02dc2490066037402d803700660174081807480bb331c04580d3089a016c01b805d06e20b2c02d817080bb00cc16080a5006e43f440e873903d600dc01980bf00ee07a202dc3150a3211dc0458cc7006e00cc22680a502b2131c0f4813300b60174034893306124d2c14d40698d6200dc27a84f726960a6c03483090e6e1ce438e8fb50f26209c37b81a707fd016e23b805b006d05f601980bf0582030c06e417180660b020acc0d3029700cc05f40d3813e00dc0d984e1011618fc28f81810105022e045904f006d022e059808b01a61a8c0ac40d38536331c019817d017e07a418490750d02056200ec01d001e02bc0a5408ba29602ca03ad2e3058100de01980dd0066034c01b844b049100de01980d3011600cc0f7809702ee034c28a853b0fb61d140008f13006e02fc0b8803903c2038416c807482e3044c0b8407580ea040c0b8d02f049101d60df8168806f063c01b8033012e01d4045c08b058101d67d08075049102de141889902e202da0d0c0c5024d008e229802281cf02cc19c8453080a008a072c00104b5037e2258314809b389c0268e0d0492039c06f80e51a5a17ac6db404d809a067e0598001050501367138ac30c7e01320cec0f5016500460918011024d03ae361852f01d5063614180b2830f049c67a8120830b19f4151417984060b6a0bac001036905ce223927282db130419f414783a2051a03ac4c700e905ae00082c482bf0004128408b806e022a03fc00100fd0576000835a82b700040ef415980421baa0aac00117c9028600080a0827f000414740218002008209bc001051904d61d3838482530e9c1c3412787be08c2091c3d7046104861ec8230821f0dfc118410d88b208c2084c3cb046104161e6823082030f0c11840ff878208c207ac5e3046103ce2ea823081d3177411840d98ba208c206bc3c90461031e1ce8230818b0e6c11840bb89c608c2058c1f700662a82055c1230066280a053c2650066223a04fc1590479027613380331125026e000826c8127000412886ee8047008c6a5408b811600cc0f480970276024c01c8101017e3d8414d84cb0faa1ab418187d90fba1e1c3dd85211f661b4c34082af0b8207cc1738011009207c410c40938066025c1338265011607a47ff80bf165a4184049831700b9024e7d087dd1fb21eec3ec8787092e04ec28a8fdb0212092405d82b08117022c7f78033047a000414d900900722cec16880be811700cc04b40878bca08c203fc1b51e4a04aa03dc45d046101de14d806917c24b840ad406b93563cfa034c15100660a6c88b849c80b704cc0a880331f960264340829b107e1272016c8990059014e0008068809301247a2912f039a00042ea8068809301242ce92310dda3d142ce912f039a000403480492462135c03b806b00a60044351821b03f616ec2dc82d70e0601ec01090d300b501ee38180aa80ef000434b808b0db901ae024859d2462000413086ee80cb09f402d4053802201248978f450b3a48c402992ff0d1e3ffc26b816f027e01ea02cc52f0d8212f2029c6e10092167491886ec8023004401e805300fe42e2029c0110dd601fc6fa4011807a00440438053071a166409283e280a7148423780870256014c008923b007a0004124806b0506081404983a7079a0f3c1e2837d00ee016437881db038a1b8434786970a1a041c04e802f06ee026c032804d1762014402d409b81360a7c07f82d7097a3aac7548d951c92398c2da82350649026e12493412166) (ReplayFast.packedGroup 6 0x1560188249002a013418a844b0a26007c0de8ee10af2092418a90f90fb23ed43c385130896132c05e809d014e0ccc49682e100aa1bf437286e30fe10136340801f0076416401c403b8d02103403d80a08063132c00a917f0145007e0518015833e027c02683c711f241e41a488bb00620a448118229007603342058015015e007c676405b831a0674045404d812e407c05e901f00c2014c03a8249037e013400080031c4a32b4654813b031e2e9402780d900b6132414d80dd01cf43e418a40dd8d5a1f643ee87bb0a8e015a03dc52100f5036e030818e803f007c0f640bf8c3602fc18481e8805b18fc01640d78c7e1012068c63f0715032e31f846480cb18fc03240b38c7e48aa052c63f01cd001e00380b2812b18fc167408f8c7e16da046c63f026101f631f837a80f705740594021804202ca030c1550165016e99880b280b318fc0c0403d8c7e07d201dc62d0165007e14480b2801b083c108824a800700f406b8003001a07f440c400d803e003401e8003008a01ec07f80d70076226431c80590b6a3d8c81181a3037100ee06e8263007a000c03d8249008a0414216805b0a8217fc059803b013e013c0498065014619546a78dab1006035499d405b8bfe037401e800300f6092402281051c5a025403280b5019d007e27e86ef08de00f4001824901ba011408282630c9e002400580cd01e50036001803d008a01ec08480ff020a035c024800d053611b410c80cf018a007c25d8145028642c438180651ba1007e0b780470dc20d9400f8039212a4b6a00fc2b3057e3702006c52b0132019431c846d019e03140618dc5190602141438c46800700f40248249000603b4141800d003d00a6023811d090a00e40148b30801b063c029805b037e050408280d702de027c0df853101fe035c1b88103008e05b4050846f023a121408b8465007209ac813800c80b7063c08280d722b2016c05980ff00be0a6c0b4912d011d017e0c580bc80b70cbc7bc8074803f014c00f803d020a042402481b700b638446958e1f1bf60acc39a875f0f220caa02dc1b7000603b4141805f068e016c296822700ca329a02fc01f007a04140848049043207c40db800301da09c4216807d1bf20d5c02f80610f2a0bd401c878705560b8203ec0a9060a02f2030c1b71a7a38546fc8e1706ae017c2bb87350f2a1e6405282f50ec61e1c09988550f5e0ba42e5405b807a04140848049043203fc06b82ef05d60bc425e847508de016c44b80fa803f00f4082810900920864124800301da0a0c02981b7065e018403a81f901c63c0c07f80d7250e023400f80eb00860d442ba40758aaa025a030c32f1f4647449028107028e011c16982b900721a641108e1a80bf0c7c054400d854a01843304003807a17fc124810500061e0432780090016003406480f501b500360018a690c9e1e0401e8075021a041429685950bfe092408480ff01ae01240068141036e01f47148d2d1c06025412c84191c0e032c716400d80be12f400685f10b6a450417d405f993232ec15e8cab007213b40db400d801a017c27690a5007206149a0405f836e01f47148d2d1c0638b412c80cb1c0d000e01e8075021a03fc02f80d101ee043c237852d0492035c2168101036e05047ff84bd025600e4354815b21d60cbc00140d18be24cfa001c0b30b2a0664918829b00061bb4340818f0fc203440f3410180be00f412480dd020a17fc04a40f780be03742ff8249007a041407ac1bf012b0d0c69680d51b6d017e01e8105021201d4024810f082a08642968049039e017c07b80f5012a0ddc0bf80c881ef120424182d281eb11bc28640dd807a04240828049043901d6024803d020a04242328667043900f601e8129008600f406e8405026a0a2403a403d807a037407b81b7037e050426d80f5008e05ba01ec03d0092037407b81b702c60b4c2cc836e81ef092402481010086044c09e803d0012044407b80dd052e14b408c828304960cd403e82170b2a340c0a081351f46136c453411981920a0c19a41018202044e089829b0166171407b80dd085a01241b882d30d0245443ee923f031d044e07b80490226166409a869d057200e2089c04901ee0b4a088c11101ba1012088c00b0203179c14180ec81ef011c07ac5e701ba03b4141840481db012407640f398e2313c06a8c8681bb012407980ed17ca02cc21683710bfe16541b78135008e3f947b4829b0d02037401d824881e72f94059842d06e209c486285ff0b2a0dbc09a80471fca3da414d868101b903b612581390086480206ec5c52256155a06cc10d0165034e36e81010979000e00181dc802f000c00b40c5800608e2061c00305f102f60018a848157000c55140a9800627f2052c0031409028e0018a968143000c5474097800629f2047c4050176021c19c86e10db9008e01182da80eb0a0c0f2824a8077000c01d406d836e0132034c2d90341016e001826f024a06dc0d440538006044201dc279022100de06280f3067100ce0798280800700cc06e805b0072092404b80a5000600dc03481eb0536052c1878d98800700dc03484d5000602cc01d881900da0922001c249089a029403a803700d2016c09581eb05360c2c28e84d508de14ac0198819134e071c531808f008a014c34084cf0006028413f86cd103a1bbc3c980970bfe0ff46d383710b5e))) (q (q (ReplayFast.packedGroup 6 0x1bbc7e58f610306164c09f868d024a090403f801b0026005c0d180150a19005e984808101ca02b200ac5070532453a009c183063a0c6c30e8437029100360208005003e02a4006829b00261aac05140138536134c1888315000a147c0208091101a016c41188270bfe20243cf86f100420d5c30b81c300ca030c022807706320b241ba801107d600ca006c51f0132407c14d84ad017e134c03a80f0800f147c078832f237606c2002c013036e063c06f80010082005400284bf09ce0d6426d816702ca0a4c14d803115661f7406d80cd0f76015c003830d0072078417e868122a20dc42c080430045001e00981b709ce0a6c1ac8031031e037c020802e800b005400981b7037e050429880070536013c006816f0052008c0068013036e06fc0a08019007214f4003829b022a13b400081e10a62013c0b78029031e01ec3ef8809099200540a880df0082170406d80210bfe17a42c48005004a005c02382770495005e03d87db1e261f743ec80df040e399430b803903c2132406f8523006a06940158017006e0aa41a58064805716a426480df0a460b7c16e8d4b0092035401580891ae2095c71940499b8e31f48d440359a8233c475b8e51075613ac32e4025865e3afa002c0411d0234f4724820703b2398c3ac876900090066003829b002606dc0df81410a62013c000800d02de00a40c7807b0fbe20243f2879f0992005406f80410032170406d80210bfe00941ab832f21d60c5410480f8804b0bfc746820d0091006600981b7000e0a6c00a800d031e037c6a581bf028214c4027816f005205e417f88a500324924055400d831e004c0db81bf028214c4003829b009e01ec3f28733002a037c020806700e6058c03c80ef077202e401281af065e1e740068039056a37bc1058de2801b00040f08396800f005400981b7037e063c06f80010082132c99a87e50fbe1ccc4048007060e0c3401c80350b82036c01085ff00a2019c857800c80a3050427681e10a7a33d4024c58900873a3472c8d4b040e19747324037816203840554035802606dc0df8141000e0c3401c800103c2063c06f93350fbe20243ee87b5002a010401a8ed1006e010c0758126808703ac16c4037871e00dc03380d905b100de10c80630b7a07fc86b806501d60c6201ac4ed0c2e029c16c812705b614f418c808d0719001e0c780df002a004c0db81bf0282010404e832f005e1704018806905b2049c16d84b70632031c0248035000e01f48ee8043033500d63848065012900be99a87dd0f76132c06d884b0925005600981b7037e0504298818f01be000406580d700060c641ac82d9009e0ce414d85c109964cd43ee87bb00ae02f40008003002606dc06b835901960c6416c8339002a06fc0a08531009e08342e08041031e037c14d93350fbe202401086170e2e1f743dd84cb01b617fc017830d0072062427680af020e0744135814f06ed00be3698cef0749005606b80cb0632004c0df8001000606dc1ac82d906721704020818f01be0504298804f05364cd43ef88090042185c38b87dd0f76132c06d85ff01d200dc00a804700720c340178493006a1a0489b404783c213b4057824a806b063c06f85c10536132c99a87dd0f76015c0588513013a3b84197832d0379004e0c780df1c4e035c0098359006a0b648944035831e037c71380d700260d6406583190002000c16c9159067201d4043805f0535004e0c780df0002389c06b800301960c640238013053615b470d40139c4a1b2405d8087014a38a4102820b0026381470182a500de475c01a40478082383200cc4e70d7605340208183068a047c9338157008e0064102820706be352c414859902f20d4408d404781823a02014c047009244340148128809f139c04382d922620004027812705b612dc25586e101a5013e065800306320d02016c02d05361ab41838041031e147c5d880a30666422c04580970152013c3cc80830f760144022402d85aa000418a853301ba1f743dd80ed005a0cbc1998183063a0a6c05184cb060e1ab402a80e700ae48f434085c100da3de416c80f313aa095410c406d80da06dc06583d3083202d2079c00105fa122c01c83ad014103b616a8075005b03b414d4007805a001a02fc05f000d035e06b800681a30344003406b80d6001a065c0cb000d019603280068047008c00340b38166001a052c0a5000d03c60cb800681db062c00340eb84ba001a04ac095000d039e0788006811f023c003408d811a001a03ec07d000d037613d800681b708bc00340d98b56001a066c29d000d029e84b800680b30164003409d8fc2001a04bd3ad000d02461de80068117411c003407b8c0a001a030cf3f000d00f601e800680b73824003405598da001a028cffd000d013692f8006808309e4003403f889a001a01dc655000d00c62e280068043195c003401f80a2001e029800701b5005609c80410215001e2998015000e0a6a00ac01f002a0c3401c8001004206340f0824b02720244057803f073d007e00a830d00720c1c12480bf016243e43ed8f130002078402d80e11ffe02aa00ac249002a20947e780e6802b132c00a8031037a1b44369857900aa19dc0e58249062a112c2898001003e00ec05e809d066624b42d886e50656168c8b14031800200c4030804c80ab00c402a800100c3007c01d81e10071) (ReplayFast.packedGroup 4 0x24c34886a1027e075401e80d105b1000e004800103c2001c7ff80052696000c28f8041001611b410e82130b66003400880b3026e1bca005c00705b2002400e8001000a147c270800b0d020bf40b581632562322402c80fc801300147e58001000e00149a581e11ffe000c18a86810d22002400582d9002211b4032804d018a033c6e8400b800e00149a5829b1ffe0c5403080a080130a6c00482d900d60282004d0c50a3e027c04d80930c6202da001c0050a3e0c5401f800709c20004020800f00f2078c00480991f9643140d88093134e0a6c2ff813f065e185c001803b101e1e7c04b830d00721a440258331007900260038079000a11b4000800701c6004c01c8009001603240038079001e001428f800100821bbc0ba829b061a34f47418dc304c603546cc401383c6009c152834f01fa0cac3c7875d03ad0046022805c801b019402680c5019e36f2003c0a9000e00149a580051f96001c002812b001a170426f851f0d1a4c4c04d4007800e001414d800d00620044663802d017900460e181b91031001e18a829b007233a4050846f0082001414d831109a6001c28f800d0062070c2e0801f0a5600440228065009a3ad2008ce27002206e425c84b70632060c04780651d590036002852b0a3e003426f934b19823e3c09580390372)) (q (ReplayFast.packedGroup 2 0x9840ba829b061a3a847278085055601c40e98e968017001428f86ef000600e40958005000e010409f84e1001604b47e5400b85360c347414009800600e409580050a3e0c5401f8041013243140d88093053617fc1978617061a00ec70580968007001428f800709c200040f08009003a000c7e590c5134e) (ReplayFast.packedGroup 1 0x492014c000800b0012000c01c812b000a147c003904f01c63f2c3778137027e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27766 : (runProg 6 (evenMask 217) (s27766,get4 s27766 0) p27766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h64 h72 h78 h84 h87 h92 h93 h102 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s27766 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1016 84),(R (R Z4913 u78 78) u102 102),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1968,Z5769,Z1968,Z1968⟩,⟨Z2737,(R Z7305 u16 16),Z2737,Z2737⟩⟩,⟨⟨(R Z189 u72 72),Z4100,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u84 Z1238 84),(R Z5097 u78 78),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2198,Z6152,Z2198,Z2198⟩,⟨Z2946,(R Z7646 u92 92),Z2946,Z2946⟩⟩,⟨⟨Z455,(R (R Z4402 u23 23) u87 87),Z455,Z455⟩,⟨Z1416,Z5309,Z1416,Z1416⟩,⟨(R u109 Z2317 109),(R (R Z6672 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3255⟩,⟨⟨(R u109 Z659 109),(R (R Z4759 u72 72) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1773,(R (R (R Z5560 u23 23) u87 87) u102 102),Z1773,Z1773⟩,⟨(R u49 Z2528 49),Z6967,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1063 u23 23) u29 29),Z4960,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z2041,(R Z5818 u102 102),Z2041,Z2041⟩,⟨Z2804,(R Z7375 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z258,(R (R Z4160 u78 78) u102 102),Z258,Z258⟩,⟨(R u93 Z1293 93),(R (R Z5130 u78 78) u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2226 107),(R Z6270 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z2990 126),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R Z506 u78 78),Z4423,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R u93 Z1518 93) u125 125),(R Z5446 u102 102),(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6742,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3352⟩,⟨⟨Z753,(R Z4801 u72 72),Z753,Z753⟩,⟨(R u107 Z1828 107),(R (R Z5583 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2575,Z7022,Z2575,Z2575⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3976 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,Z4981,Z1105,Z1105⟩,⟨Z2059,Z5980,Z2059,Z2059⟩,⟨Z2841,Z7430,Z2841,Z2841⟩⟩,⟨⟨Z315,Z4220,Z315,Z315⟩,⟨(R u30 Z1326 30),Z5210,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u43 Z2243 43),Z6376,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3042 107),Z7819,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z545 107),Z4568,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1605,(R (R Z5511 u23 23) u87 87),Z1605,Z1605⟩,⟨Z2476,Z6857,Z2476,Z2476⟩,Z3439⟩,⟨⟨(R Z828 u72 72),(R (R (R Z4825 u23 23) u72 72) u87 87),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1864,Z5620,Z1864,Z1864⟩,⟨Z2628,(R Z7135 u92 92),Z2628,Z2628⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4032 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1134,(R Z5029 u102 102),Z1134,Z1134⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z6061 u92 92),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2876,(R (R Z7500 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨Z365,(R (R Z4373 u23 23) u87 87),Z365,Z365⟩,⟨Z1381,(R (R Z5231 u23 23) u87 87),Z1381,Z1381⟩,⟨(R u107 Z2275 107),(R (R Z6490 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z592,Z4696,Z592,Z592⟩,⟨(R (R Z1675 u94 94) u128 128),(R (R Z5529 u23 23) u87 87),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2511 113),(R Z6919 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3495⟩,⟨⟨(R u84 Z920 84),(R Z4869 u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1889,Z5669,Z1889,Z1889⟩,⟨(R u84 Z2672 84),(R (R Z7201 u64 64) u128 128),(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1025 84),Z4924,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z2017,Z5783,Z2017,Z2017⟩,⟨Z2764,(R (R Z7333 u16 16) u92 92),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z206 1),Z4120,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R (R Z5106 u23 23) u78 78) u87 87),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2203,(R (R Z6168 u64 64) u128 128),Z2203,Z2203⟩,⟨(R Z2968 u62 62),Z7663,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z470,(R (R Z4406 u23 23) u87 87),Z470,Z470⟩,⟨Z1423,(R (R Z5422 u23 23) u87 87),Z1423,Z1423⟩,⟨(R u109 Z2324 109),Z6692,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u30 Z677 30),(R (R Z4765 u72 72) u78 78),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R Z1780 u102 102),(R (R (R Z5565 u23 23) u87 87) u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2532 49),Z6976,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),(R (R Z4966 u23 23) u87 87),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2047,(R Z5832 u102 102),Z2047,Z2047⟩,⟨Z2818,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z267,(R Z4176 u78 78),Z267,Z267⟩,⟨Z1310,(R (R Z5149 u78 78) u102 102),Z1310,Z1310⟩,⟨(R u107 Z2230 107),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2999,(R Z7754 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R Z510 u78 78),Z4456,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 Z1536 30),Z5476,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6769 u16 16) u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3375⟩,⟨⟨Z773,(R Z4809 u72 72),Z773,Z773⟩,⟨Z1840,(R Z5590 u102 102),Z1840,Z1840⟩,⟨(R u49 Z2588 49),(R (R Z7033 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3990 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1110 30),Z4988,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2063,Z6016,Z2063,Z2063⟩,⟨Z2850,(R Z7447 u92 92),Z2850,Z2850⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4236,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1353,Z5216,Z1353,Z1353⟩,⟨(R u43 Z2247 43),(R (R Z6400 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3052,Z7833,Z3052,Z3052⟩⟩,⟨⟨(R u107 Z554 107),Z4620,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1614 93),(R (R Z5515 u23 23) u87 87),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R Z2485 u128 128),Z6870,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3455⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4830 u72 72) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1874,(R Z5628 u102 102),Z1874,Z1874⟩,⟨(R Z2651 u20 20),(R (R Z7157 u64 64) u128 128),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3708⟩⟩,⟨⟨⟨Z146,(R Z4050 u78 78),Z146,Z146⟩,⟨(R Z1143 u94 94),Z5042,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R (R Z2101 u72 72) u102 102),Z6080,(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2885,(R Z7568 u92 92),Z2885,Z2885⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4381 u23 23) u87 87),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1385,Z5237,Z1385,Z1385⟩,⟨(R u45 Z2298 45),(R Z6540 u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩,⟨⟨(R Z612 u92 92),(R Z4734 u72 72),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5544 u23 23) u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2515 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3501⟩,⟨⟨(R u84 Z924 84),(R (R Z4878 u72 72) u102 102),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u45 Z1899 45),Z5687,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2682 49),(R Z7255 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3842,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1034 84),Z4933,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z2022,(R Z5792 u102 102),Z2022,Z2022⟩,⟨(R u126 Z2775 126),(R (R Z7354 u16 16) u92 92),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4134 u23 23) u78 78) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1278,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1278,Z1278⟩,⟨(R u43 Z2212 43),Z6190,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z2979 126),(R (R Z7684 u64 64) u128 128),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z477,(R (R Z4410 u23 23) u87 87),Z477,Z477⟩,⟨Z1432,(R (R Z5426 u23 23) u87 87),Z1432,Z1432⟩,⟨(R u45 Z2330 45),(R Z6715 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3322⟩,⟨⟨Z724,(R Z4771 u72 72),Z724,Z724⟩,⟨(R u43 Z1789 43),(R (R Z5572 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1096,(R (R (R Z4971 u23 23) u87 87) u102 102),Z1096,Z1096⟩,⟨Z2051,Z5853,Z2051,Z2051⟩,⟨Z2830,(R Z7413 u92 92),Z2830,Z2830⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4196,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1317,(R (R Z5165 u78 78) u102 102),Z1317,Z1317⟩,⟨(R u107 Z2235 107),Z6302,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3018 43),(R (R (R Z7762 u64 64) u92 92) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4484 u102 102),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1578,(R Z5485 u102 102),Z1578,Z1578⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6781,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3395⟩,⟨⟨Z809,(R (R (R Z4814 u23 23) u72 72) u87 87),Z809,Z809⟩,⟨Z1849,Z5595,Z1849,Z1849⟩,⟨(R u113 Z2604 113),(R Z7056 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z3995 u23 23) u72 72) u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,Z4997,Z1114,Z1114⟩,⟨Z2067,Z6032,Z2067,Z2067⟩,⟨Z2859,Z7462,Z2859,Z2859⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4313 u23 23) u87 87),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R Z1357 u92 92),(R (R Z5222 u23 23) u87 87),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2251 43),Z6432,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3075 u64 64),(R (R Z7841 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z565,(R Z4638 u102 102),Z565,Z565⟩,⟨(R u30 Z1626 30),(R (R Z5520 u23 23) u87 87),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u49 Z2492 49),(R Z6885 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3463⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4841 u72 72) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1879,Z5642,Z1879,Z1879⟩,⟨Z2662,(R (R Z7171 u64 64) u128 128),Z2662,Z2662⟩,Z3716⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4065 u23 23) u87 87),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1201,Z5047,Z1201,Z1201⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6098 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2891 u128 128),(R (R Z7577 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4388 u23 23) u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1404,Z5246,Z1404,Z1404⟩,⟨(R u45 Z2307 45),Z6605,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩,⟨⟨(R Z616 u92 92),(R (R Z4743 u72 72) u102 102),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1731,(R (R Z5548 u23 23) u87 87),Z1731,Z1731⟩,⟨(R u113 Z2519 113),Z6940,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3519⟩,⟨⟨Z936,(R Z4884 u72 72),Z936,Z936⟩,⟨Z1955,Z5754,Z1955,Z1955⟩,⟨(R u113 Z2708 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1039 84) u92 92),Z4954,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z2032,Z5803,Z2032,Z2032⟩,⟨Z2789,(R (R Z7360 u16 16) u92 92),Z2789,Z2789⟩⟩,⟨⟨(R u65 Z233 65),(R Z4142 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1284,(R Z5117 u78 78),Z1284,Z1284⟩,⟨(R u43 Z2222 43),(R (R Z6230 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 Z2985 126),(R (R Z7722 u64 64) u128 128),(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨Z499,(R (R Z4418 u23 23) u87 87),Z499,Z499⟩,⟨(R (R (R u93 Z1514 93) u94 94) u125 125),Z5431,(R (R (R u93 Z1514 93) u94 94) u125 125),(R (R (R u93 Z1514 93) u94 94) u125 125)⟩,⟨(R u45 Z2336 45),Z6725,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3327⟩,⟨⟨(R Z749 u16 16),(R Z4780 u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1815 107),(R (R Z5577 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1101,(R (R Z4975 u23 23) u87 87),Z1101,Z1101⟩,⟨Z2055,Z5861,Z2055,Z2055⟩,⟨(R Z2837 u87 87),(R (R Z7422 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z300,(R (R Z4200 u23 23) u87 87),Z300,Z300⟩,⟨Z1321,(R (R Z5169 u78 78) u102 102),Z1321,Z1321⟩,⟨(R u107 Z2239 107),Z6328,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3033 107),Z7798,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u43 Z530 43),Z4554,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u93 Z1599 93),Z5493,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6828 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3433⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R (R Z4820 u23 23) u72 72) u87 87),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1858,Z5613,Z1858,Z1858⟩,⟨(R u113 Z2614 113),(R (R Z7081 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4012 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1125,Z5014,Z1125,Z1125⟩,⟨Z2081,Z6042,Z2081,Z2081⟩,⟨(R Z2866 u64 64),(R (R Z7478 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z357,(R (R Z4369 u23 23) u87 87),Z357,Z357⟩,⟨Z1362,(R (R (R Z5227 u23 23) u87 87) u102 102),Z1362,Z1362⟩,⟨(R u107 Z2271 107),(R Z6454 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7851 u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4677,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1659,(R (R Z5525 u23 23) u87 87),Z1659,Z1659⟩,⟨(R u113 Z2506 113),(R Z6901 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3488⟩,⟨⟨(R Z905 u20 20),(R Z4861 u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1885,Z5651,Z1885,Z1885⟩,⟨(R u84 Z2667 84),(R Z7185 u16 16),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3758⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4074,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1221,Z5053,Z1221,Z1221⟩,⟨Z2175,Z6140,Z2175,Z2175⟩,⟨(R u49 Z2911 49),(R (R Z7622 u64 64) u128 128),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4396 u23 23) u87 87),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1410 u92 92),Z5257,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2312 45),Z6640,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u45 Z625 45),(R (R (R (R Z4754 u23 23) u72 72) u78 78) u87 87),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1754,(R (R Z5554 u23 23) u87 87),Z1754,Z1754⟩,⟨(R u49 Z2524 49),Z6959,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3547⟩,⟨⟨(R u84 Z970 84),(R Z4898 u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1964,(R Z5761 u102 102),Z1964,Z1964⟩,⟨(R u113 Z2720 113),(R (R Z7297 u16 16) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1018 84),(R Z4914 u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1969,Z5771,Z1969,Z1969⟩,⟨Z2750,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨Z194,Z4105,Z194,Z194⟩,⟨(R u84 Z1240 84),(R (R (R Z5102 u23 23) u78 78) u87 87),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2199,Z6158,Z2199,Z2199⟩,⟨Z2949,(R (R (R Z7651 u64 64) u92 92) u128 128),Z2949,Z2949⟩⟩,⟨⟨Z459,(R (R Z4403 u23 23) u87 87),Z459,Z459⟩,⟨Z1417,(R (R Z5418 u23 23) u87 87),Z1417,Z1417⟩,⟨(R u109 Z2319 109),Z6676,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4760 u72 72) u78 78) u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1777,(R (R (R Z5561 u23 23) u87 87) u102 102),Z1777,Z1777⟩,⟨(R u49 Z2529 49),Z6968,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1064 u23 23) u29 29),Z4961,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z2043,(R Z5819 u102 102),Z2043,Z2043⟩,⟨(R Z2810 u23 23),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z261,(R Z4166 u78 78),Z261,Z261⟩,⟨Z1304,(R Z5132 u78 78),Z1304,Z1304⟩,⟨(R u107 Z2227 107),(R Z6272 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 Z2991 126),(R Z7748 u92 92),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R Z507 u78 78),Z4431,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 Z1530 30),Z5447,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6747 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3357⟩,⟨⟨Z756,(R Z4804 u72 72),Z756,Z756⟩,⟨(R u107 Z1830 107),(R (R Z5585 u23 23) u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2576 49),Z7024,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3980 u72 72) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1106 30),Z4985,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2060,Z5982,Z2060,Z2060⟩,⟨Z2844,(R (R Z7433 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R Z326 u23 23),(R Z4224 u102 102),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1341,Z5213,Z1341,Z1341⟩,⟨(R u43 Z2244 43),Z6380,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3044 107),(R (R Z7822 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z547 107),Z4572,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1608,(R (R Z5512 u23 23) u87 87),Z1608,Z1608⟩,⟨(R Z2482 u128 128),Z6858,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3451⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z4826 u72 72),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1866,Z5621,Z1866,Z1866⟩,⟨Z2633,(R (R (R Z7136 u64 64) u92 92) u128 128),Z2633,Z2633⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4033 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1137,(R Z5031 u102 102),Z1137,Z1137⟩,⟨(R (R Z2098 u72 72) u102 102),Z6072,(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2878,(R Z7525 u92 92),Z2878,Z2878⟩⟩,⟨⟨Z366,(R (R Z4374 u23 23) u87 87),Z366,Z366⟩,⟨Z1382,(R (R Z5232 u23 23) u87 87),Z1382,Z1382⟩,⟨(R u107 Z2276 107),(R (R Z6492 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u45 Z3117 45)⟩,⟨⟨Z602,Z4708,Z602,Z602⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R Z5531 u23 23) u87 87),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2512 113),(R Z6920 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3496⟩,⟨⟨(R u84 Z921 84),(R Z4871 u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1890,Z5671,Z1890,Z1890⟩,⟨(R u84 Z2673 84),Z7232,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1027 84),Z4925,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z2018,Z5787,Z2018,Z2018⟩,⟨(R u126 Z2769 126),(R Z7335 u16 16),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z218,(R Z4124 u78 78),Z218,Z218⟩,⟨Z1254,(R (R (R (R Z5107 u23 23) u78 78) u87 87) u102 102),Z1254,Z1254⟩,⟨Z2204,Z6174,Z2204,Z2204⟩,⟨(R Z2971 u62 62),Z7673,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z471,(R (R Z4407 u23 23) u87 87),Z471,Z471⟩,⟨Z1425,(R (R (R Z5423 u23 23) u87 87) u102 102),Z1425,Z1425⟩,⟨(R u109 Z2326 109),Z6696,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u30 Z679 30),(R (R Z4767 u72 72) u78 78),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1781,(R (R Z5566 u23 23) u87 87),Z1781,Z1781⟩,⟨(R u113 Z2549 113),Z6978,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),(R (R Z4967 u23 23) u87 87),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2048,Z5839,Z2048,Z2048⟩,⟨Z2819,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z269,(R Z4178 u78 78),Z269,Z269⟩,⟨(R u30 Z1312 30),(R Z5151 u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u107 Z2232 107),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3005 43),(R Z7755 u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z511 u78 78),Z4457,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R u30 (R Z1541 u29 29) 30) u62 62),Z5478,(R (R u30 (R Z1541 u29 29) 30) u62 62),(R (R u30 (R Z1541 u29 29) 30) u62 62)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6771 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3384⟩,⟨⟨Z774,(R Z4810 u72 72),Z774,Z774⟩,⟨Z1841,Z5591,Z1841,Z1841⟩,⟨(R u49 Z2591 49),(R (R Z7035 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3641⟩⟩,⟨⟨⟨Z87,(R Z3992 u72 72),Z87,Z87⟩,⟨Z1111,Z4990,Z1111,Z1111⟩,⟨Z2064,Z6020,Z2064,Z2064⟩,⟨Z2852,(R Z7449 u92 92),Z2852,Z2852⟩⟩,⟨⟨(R Z348 u72 72),Z4240,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5218,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2248 43),(R Z6412 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3067,Z7834,Z3067,Z3067⟩⟩,⟨⟨(R u107 Z556 107),(R Z4628 u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1617,(R (R Z5516 u23 23) u87 87),Z1617,Z1617⟩,⟨(R Z2486 u128 128),(R (R Z6873 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3458⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4834 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1875,(R Z5631 u102 102),Z1875,Z1875⟩,⟨(R Z2652 u20 20),Z7158,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3710⟩⟩,⟨⟨⟨Z152,(R Z4052 u78 78),Z152,Z152⟩,⟨(R Z1145 u94 94),Z5043,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6084,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2888 u128 128),Z7572,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4382 u23 23) u87 87),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1397,Z5241,Z1397,Z1397⟩,⟨(R u45 Z2299 45),(R Z6548 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z613,(R Z4736 u72 72),Z613,Z613⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5545 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),Z6933,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3505⟩,⟨⟨Z926,(R (R Z4879 u72 72) u102 102),Z926,Z926⟩,⟨(R u109 Z1930 109),Z5697,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2692 49),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3843,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u84 Z1036 84) u92 92),Z4936,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z2023,Z5797,Z2023,Z2023⟩,⟨(R u126 Z2778 126),(R (R Z7356 u16 16) u92 92),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4135 u23 23) u78 78) u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1279 u29 29),(R (R (R Z5111 u23 23) u78 78) u87 87),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 Z2213 43),Z6208,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2982,(R (R Z7686 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨Z478,(R (R Z4411 u23 23) u87 87),Z478,Z478⟩,⟨(R u93 Z1503 93),(R (R Z5427 u23 23) u87 87),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2331 45),Z6716,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3323⟩,⟨⟨(R Z746 u16 16),(R Z4772 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u43 Z1792 43),(R (R Z5573 u23 23) u87 87),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2553 113),(R Z6994 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u30 Z1097 30),(R (R Z4972 u23 23) u87 87),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2052,Z5854,Z2052,Z2052⟩,⟨Z2834,Z7417,Z2834,Z2834⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (R Z4197 u23 23) u87 87),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u30 Z1318 30),(R (R Z5166 u78 78) u102 102),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u107 Z2236 107),Z6306,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3019 43),(R (R (R Z7765 u64 64) u92 92) u128 128),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u43 Z522 43),Z4492,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1579,(R Z5487 u102 102),Z1579,Z1579⟩,⟨Z2435,(R (R Z6792 u64 64) u128 128),Z2435,Z2435⟩,Z3399⟩,⟨⟨Z810,(R (R (R Z4816 u23 23) u72 72) u87 87),Z810,Z810⟩,⟨Z1850,Z5608,Z1850,Z1850⟩,⟨(R u113 Z2605 113),(R (R Z7058 u16 16) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z3996 u23 23) u72 72) u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u30 Z1115 30),Z4999,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2068,Z6036,Z2068,Z2068⟩,⟨Z2863,(R (R Z7467 u64 64) u128 128),Z2863,Z2863⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4315 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5223 u23 23) u87 87),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2252 43),Z6440,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3077 u64 64),(R (R Z7845 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z573,(R Z4640 u102 102),Z573,Z573⟩,⟨(R u30 Z1627 30),(R (R Z5522 u23 23) u87 87),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u49 Z2495 49),Z6889,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3464⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4844 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1880,Z5646,Z1880,Z1880⟩,⟨(R u84 Z2663 84),(R Z7173 u16 16),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3719⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4067 u23 23) u87 87),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1215,Z5048,Z1215,Z1215⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6100 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2892 u128 128),(R Z7593 u92 92),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z406,(R (R (R Z4389 u23 23) u87 87) u102 102),Z406,Z406⟩,⟨(R Z1407 u92 92),(R Z5250 u102 102),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2309 45),Z6608,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨⟨(R Z617 u92 92),(R Z4746 u72 72),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1742,(R (R Z5550 u23 23) u87 87),Z1742,Z1742⟩,⟨(R u113 Z2521 113),Z6942,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3521⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R Z4885 u72 72),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1956,Z5755,Z1956,Z1956⟩,⟨(R u113 Z2713 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1040 84) u92 92),Z4957,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z2034,Z5806,Z2034,Z2034⟩,⟨Z2792,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z237 65),(R Z4144 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u93 Z1286 93),(R Z5122 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u43 Z2223 43),(R Z6244 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2987,(R (R Z7729 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨Z500,(R (R Z4419 u23 23) u87 87),Z500,Z500⟩,⟨(R (R (R u93 Z1515 93) u94 94) u125 125),Z5438,(R (R (R u93 Z1515 93) u94 94) u125 125),(R (R (R u93 Z1515 93) u94 94) u125 125)⟩,⟨(R u45 Z2338 45),(R (R Z6730 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3328⟩,⟨⟨Z750,(R Z4783 u72 72),Z750,Z750⟩,⟨(R u107 Z1818 107),(R (R Z5578 u23 23) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1102,(R (R Z4976 u23 23) u87 87),Z1102,Z1102⟩,⟨Z2056,Z5870,Z2056,Z2056⟩,⟨(R Z2838 u87 87),(R Z7424 u92 92),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z302,Z4202,Z302,Z302⟩,⟨Z1322,(R Z5173 u78 78),Z1322,Z1322⟩,⟨(R u107 Z2240 107),(R (R Z6346 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3035 107),(R (R Z7802 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u43 Z531 43),Z4556,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1601 93),Z5494,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6842 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3434⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R (R Z4821 u23 23) u72 72) u87 87),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1859,Z5614,Z1859,Z1859⟩,⟨(R u113 Z2616 113),Z7112,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4016 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1128,Z5015,Z1128,Z1128⟩,⟨Z2083,Z6048,Z2083,Z2083⟩,⟨Z2867,(R (R Z7482 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z359,(R (R Z4370 u23 23) u87 87),Z359,Z359⟩,⟨Z1365,(R (R Z5228 u23 23) u87 87),Z1365,Z1365⟩,⟨(R u107 Z2272 107),(R Z6456 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R Z588 u16 16),Z4679,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1672 u92 92) u94 94),(R (R Z5526 u23 23) u87 87),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u113 Z2507 113),Z6911,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3489⟩,⟨⟨(R Z906 u20 20),(R Z4863 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1886,Z5663,Z1886,Z1886⟩,⟨(R u84 Z2669 84),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3759⟩⟩,⟨⟨⟨Z182,Z4084,Z182,Z182⟩,⟨(R (R Z1222 u20 20) u23 23),Z5055,(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨Z2176,Z6144,Z2176,Z2176⟩,⟨(R u113 Z2928 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z429,(R (R Z4398 u23 23) u87 87),Z429,Z429⟩,⟨(R Z1411 u92 92),Z5271,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2313 109),Z6648,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u45 Z627 45),(R (R Z4755 u72 72) u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1755,(R (R Z5555 u23 23) u87 87),Z1755,Z1755⟩,⟨(R u49 Z2525 49),(R Z6961 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3551⟩,⟨⟨(R u84 Z971 84),(R Z4900 u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1965,(R Z5763 u102 102),Z1965,Z1965⟩,⟨(R u113 Z2726 113),(R Z7299 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3827,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1021 84),(R Z4916 u78 78),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1996,Z5778,Z1996,Z1996⟩,⟨(R Z2756 u62 62),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u1 Z195 1),Z4107,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1242,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1242,Z1242⟩,⟨Z2201,Z6160,Z2201,Z2201⟩,⟨Z2960,Z7661,Z2960,Z2960⟩⟩,⟨⟨Z460,(R (R Z4404 u23 23) u87 87),Z460,Z460⟩,⟨Z1419,(R (R Z5419 u23 23) u87 87),Z1419,Z1419⟩,⟨(R u109 Z2321 109),Z6680,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4763 u72 72) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1778 u102 102),(R (R (R Z5562 u23 23) u87 87) u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2530 49),(R (R Z6970 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1065 u23 23),Z4963,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2044,(R Z5828 u102 102),Z2044,Z2044⟩,⟨Z2815,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z262,(R Z4168 u78 78),Z262,Z262⟩,⟨Z1307,(R Z5133 u78 78),Z1307,Z1307⟩,⟨(R u107 Z2228 107),(R Z6280 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2992,(R Z7750 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R Z508 u78 78),Z4432,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 Z1531 30),Z5449,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6748 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3359⟩,⟨⟨Z758,(R Z4806 u72 72),Z758,Z758⟩,⟨Z1833,Z5588,Z1833,Z1833⟩,⟨(R u49 Z2578 49),(R (R Z7026 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3982 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1107,Z4986,Z1107,Z1107⟩,⟨Z2061,(R Z5992 u92 92),Z2061,Z2061⟩,⟨Z2846,(R (R Z7443 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z341,Z4230,Z341,Z341⟩,⟨Z1342,(R Z5214 u102 102),Z1342,Z1342⟩,⟨(R u43 Z2245 43),Z6384,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3045 107),(R (R Z7826 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z548 107),Z4576,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1610 93),(R (R (R Z5513 u23 23) u87 87) u102 102),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨Z2483,Z6864,Z2483,Z2483⟩,Z3452⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4828 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1867,Z5624,Z1867,Z1867⟩,⟨Z2645,Z7149,Z2645,Z2645⟩,Z3688⟩⟩,⟨⟨⟨Z139,(R Z4036 u72 72),Z139,Z139⟩,⟨Z1140,(R Z5032 u102 102),Z1140,Z1140⟩,⟨(R (R Z2099 u72 72) u102 102),Z6076,(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2879,(R (R Z7556 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z369,(R (R Z4375 u23 23) u87 87),Z369,Z369⟩,⟨Z1383,(R (R Z5234 u23 23) u87 87),Z1383,Z1383⟩,⟨(R u107 Z2277 107),Z6508,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u45 Z3119 45)⟩,⟨⟨Z604,Z4720,Z604,Z604⟩,⟨Z1678,(R (R Z5542 u23 23) u87 87),Z1678,Z1678⟩,⟨(R u113 Z2513 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3498⟩,⟨⟨(R u84 Z922 84),(R Z4872 u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u45 Z1892 45),Z5674,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u84 Z2674 84),(R (R Z7247 u64 64) u128 128),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1028 84),Z4927,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z2020,(R Z5789 u102 102),Z2020,Z2020⟩,⟨(R u126 Z2771 126),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4132 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1275 u29 29),(R (R (R Z5108 u23 23) u78 78) u87 87),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2205,Z6184,Z2205,Z2205⟩,⟨(R u126 Z2973 126),(R (R Z7677 u64 64) u128 128),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z472,(R (R Z4408 u23 23) u87 87),Z472,Z472⟩,⟨Z1426,(R (R Z5424 u23 23) u87 87),Z1426,Z1426⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6708 u64 64) u128 128),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3317⟩,⟨⟨(R u30 Z688 30),(R Z4769 u72 72),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R Z1782 u102 102),(R (R Z5567 u23 23) u87 87),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2550 113),Z6979,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1091 u87 87),(R (R Z4969 u23 23) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2049,Z5842,Z2049,Z2049⟩,⟨Z2821,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4188 u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u30 Z1313 30),(R Z5152 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u107 Z2233 107),(R (R (R Z6291 u16 16) u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3009 43),(R Z7756 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z512,Z4468,Z512,Z512⟩,⟨(R (R u30 (R Z1544 u29 29) 30) u62 62),Z5480,(R (R u30 (R Z1544 u29 29) 30) u62 62),(R (R u30 (R Z1544 u29 29) 30) u62 62)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3392⟩,⟨⟨Z775,(R Z4812 u72 72),Z775,Z775⟩,⟨Z1843,Z5592,Z1843,Z1843⟩,⟨(R u113 Z2602 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3644⟩⟩,⟨⟨⟨Z88,(R (R (R Z3993 u23 23) u72 72) u87 87),Z88,Z88⟩,⟨(R u30 Z1112 30),Z4992,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2065,Z6024,Z2065,Z2065⟩,⟨Z2853,(R Z7451 u92 92),Z2853,Z2853⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4250,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5219,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u43 Z2249 43),Z6424,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3073 u64 64),(R (R Z7836 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4632 u102 102),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1623 u87 87),(R (R Z5517 u23 23) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2490 49),(R (R Z6880 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4837 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1876,Z5632,Z1876,Z1876⟩,⟨Z2659,(R (R Z7162 u64 64) u128 128),Z2659,Z2659⟩,Z3712⟩⟩,⟨⟨⟨Z159,Z4062,Z159,Z159⟩,⟨(R Z1146 u94 94),Z5044,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6092,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2889,Z7573,Z2889,Z2889⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4383 u23 23) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1398,Z5242,Z1398,Z1398⟩,⟨(R u45 Z2300 45),(R Z6560 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R Z614 u92 92),(R (R (R Z4737 u23 23) u72 72) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5546 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),Z6934,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3506⟩,⟨⟨Z927,(R (R Z4880 u72 72) u102 102),Z927,Z927⟩,⟨(R u109 Z1931 109),Z5701,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2693 49),(R (R Z7277 u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3845,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1037 84) u92 92),(R (R Z4952 u23 23) u87 87),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z2026,Z5798,Z2026,Z2026⟩,⟨(R Z2783 u102 102),(R (R Z7357 u16 16) u92 92),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z5112 u23 23) u78 78) u87 87),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u43 Z2214 43),Z6216,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z2983 126),(R (R Z7687 u64 64) u128 128),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z488,(R (R Z4412 u23 23) u87 87),Z488,Z488⟩,⟨(R u93 Z1506 93),(R (R Z5428 u23 23) u87 87),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2333 45),Z6718,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3324⟩,⟨⟨(R Z747 u16 16),(R (R Z4776 u72 72) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u43 Z1793 43),(R (R Z5574 u23 23) u87 87),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2554 113),(R Z6995 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1098,(R (R Z4973 u23 23) u87 87),Z1098,Z1098⟩,⟨Z2053,Z5857,Z2053,Z2053⟩,⟨(R Z2835 u87 87),Z7418,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4198 u23 23) u87 87),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u30 Z1319 30),(R (R Z5167 u78 78) u102 102),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u107 Z2237 107),Z6320,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3028 107),(R (R (R Z7767 u64 64) u92 92) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u43 Z525 43),Z4500,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1582,Z5489,Z1582,Z1582⟩,⟨(R Z2456 u64 64),Z6806,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3403⟩,⟨⟨Z813,(R (R (R Z4817 u23 23) u72 72) u87 87),Z813,Z813⟩,⟨Z1853,(R Z5609 u102 102),Z1853,Z1853⟩,⟨(R u113 Z2612 113),(R Z7065 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4000 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1122,Z5001,Z1122,Z1122⟩,⟨Z2069,(R Z6038 u16 16),Z2069,Z2069⟩,⟨(R Z2864 u64 64),Z7468,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z354,(R (R Z4316 u23 23) u87 87),Z354,Z354⟩,⟨Z1360,(R (R Z5225 u23 23) u87 87),Z1360,Z1360⟩,⟨(R u107 Z2269 107),Z6444,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3078 u64 64),(R (R Z7847 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z579,(R Z4648 u102 102),Z579,Z579⟩,⟨(R u30 Z1636 30),(R (R Z5523 u23 23) u87 87),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u49 Z2496 49),Z6895,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3465⟩,⟨⟨Z883,(R Z4859 u72 72),Z883,Z883⟩,⟨Z1882,Z5647,Z1882,Z1882⟩,⟨(R u84 Z2664 84),(R Z7177 u16 16),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3737⟩⟩,⟨⟨⟨Z176,(R (R Z4068 u23 23) u87 87),Z176,Z176⟩,⟨Z1216,Z5050,Z1216,Z1216⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6124,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u49 Z2898 49),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4390 u23 23) u87 87) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1408 u92 92),Z5252,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2310 45),Z6620,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3211⟩,⟨⟨Z618,(R Z4747 u72 72),Z618,Z618⟩,⟨Z1748,(R (R (R Z5551 u23 23) u87 87) u102 102),Z1748,Z1748⟩,⟨Z2522,(R (R Z6945 u64 64) u128 128),Z2522,Z2522⟩,Z3545⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z4894 u72 72),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1959,Z5756,Z1959,Z1959⟩,⟨(R u113 Z2714 113),(R Z7294 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3859,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1041 84) u92 92),(R Z4958 u102 102),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z2035,Z5807,Z2035,Z2035⟩,⟨Z2795,(R Z7371 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z239 65),(R Z4152 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1287 93),(R Z5126 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u43 Z2224 43),(R Z6248 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2988,(R (R Z7732 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨Z501,(R (R Z4420 u23 23) u87 87),Z501,Z501⟩,⟨(R (R (R u93 Z1516 93) u94 94) u125 125),Z5440,(R (R (R u93 Z1516 93) u94 94) u125 125),(R (R (R u93 Z1516 93) u94 94) u125 125)⟩,⟨(R u109 Z2356 109),(R Z6732 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3339⟩,⟨⟨Z751,(R (R (R Z4799 u23 23) u72 72) u87 87),Z751,Z751⟩,⟨(R u107 Z1819 107),(R (R Z5580 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),Z7016,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3918 u23 23) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u30 Z1103 30),(R (R Z4978 u23 23) u87 87),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2057,Z5956,Z2057,Z2057⟩,⟨(R Z2839 u87 87),Z7428,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z305,Z4204,Z305,Z305⟩,⟨(R u30 Z1324 30),(R (R Z5208 u23 23) u87 87),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u107 Z2241 107),(R (R Z6348 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3037 107),Z7803,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4560 u102 102),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u93 Z1602 93),Z5498,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z6847 u64 64) u92 92) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3436⟩,⟨⟨(R Z826 u78 78),(R (R (R Z4822 u23 23) u72 72) u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1862,Z5616,Z1862,Z1862⟩,⟨(R u113 Z2617 113),Z7115,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4017 u72 72) u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1131,Z5016,Z1131,Z1131⟩,⟨Z2092,Z6054,Z2092,Z2092⟩,⟨Z2869,(R (R Z7485 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z360,(R (R Z4371 u23 23) u87 87),Z360,Z360⟩,⟨Z1368,(R (R Z5229 u23 23) u87 87),Z1368,Z1368⟩,⟨(R u107 Z2273 107),Z6462,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3102 u92 92)⟩,⟨⟨(R Z590 u16 16),Z4680,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R Z5527 u23 23) u87 87),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2508 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3491⟩,⟨⟨(R Z907 u20 20),(R Z4864 u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1887,(R Z5664 u102 102),Z1887,Z1887⟩,⟨(R u84 Z2670 84),(R Z7192 u92 92),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3760⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4088,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1223 u20 20) u23 23),(R (R (R Z5059 u23 23) u78 78) u87 87),(R (R Z1223 u20 20) u23 23),(R (R Z1223 u20 20) u23 23)⟩,⟨Z2177,Z6145,Z2177,Z2177⟩,⟨(R u113 Z2934 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4400 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,(R Z5289 u102 102),Z1412,Z1412⟩,⟨(R u109 Z2314 109),Z6660,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u45 Z631 45),(R (R Z4756 u72 72) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1771,(R (R Z5556 u23 23) u87 87),Z1771,Z1771⟩,⟨(R u49 Z2526 49),Z6965,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3553⟩,⟨⟨Z982,(R (R (R Z4907 u23 23) u78 78) u87 87),Z982,Z982⟩,⟨Z1966,(R Z5764 u102 102),Z1966,Z1966⟩,⟨(R Z2731 u125 125),(R Z7301 u16 16),(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3828,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1022 84),(R (R Z4923 u23 23) u87 87),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2006,Z5780,Z2006,Z2006⟩,⟨(R u126 Z2762 126),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u1 Z200 1),Z4108,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z1245 84),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2202,(R (R Z6166 u64 64) u128 128),Z2202,Z2202⟩,⟨Z2962,Z7662,Z2962,Z2962⟩⟩,⟨⟨Z466,(R (R Z4405 u23 23) u87 87),Z466,Z466⟩,⟨Z1420,(R (R Z5421 u23 23) u87 87),Z1420,Z1420⟩,⟨(R u109 Z2322 109),Z6684,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4764 u72 72) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1779 u102 102),(R (R (R Z5563 u23 23) u87 87) u102 102),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2531 49),(R Z6972 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3572⟩⟩,⟨⟨⟨Z35,Z3864,Z35,Z35⟩,⟨(R Z1067 u29 29),Z4965,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2046,(R Z5831 u102 102),Z2046,Z2046⟩,⟨Z2816,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨Z263,(R Z4172 u78 78),Z263,Z263⟩,⟨(R u30 Z1308 30),(R Z5135 u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u107 Z2229 107),(R Z6284 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2996,(R (R (R Z7753 u64 64) u92 92) u128 128),Z2996,Z2996⟩⟩,⟨⟨Z509,Z4452,Z509,Z509⟩,⟨(R u30 Z1533 30),Z5474,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6767 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3361⟩,⟨⟨Z772,(R Z4808 u72 72),Z772,Z772⟩,⟨Z1837,Z5589,Z1837,Z1837⟩,⟨(R u49 Z2579 49),(R (R Z7030 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3984 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 Z1109 30),Z4987,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2062,Z6008,Z2062,Z2062⟩,⟨Z2847,(R Z7445 u92 92),Z2847,Z2847⟩⟩,⟨⟨Z344,Z4232,Z344,Z344⟩,⟨Z1343,Z5215,Z1343,Z1343⟩,⟨(R u43 Z2246 43),Z6392,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3047,(R (R Z7829 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u107 Z551 107),Z4588,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1611 93),(R (R Z5514 u23 23) u87 87),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R Z2484 u128 128),(R (R Z6868 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3454⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4829 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1869,(R Z5627 u102 102),Z1869,Z1869⟩,⟨(R Z2650 u20 20),Z7152,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3707⟩⟩,⟨⟨⟨Z141,(R Z4048 u72 72),Z141,Z141⟩,⟨(R Z1142 u94 94),(R Z5035 u102 102),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z2100 u72 72),Z6078,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2882,(R (R Z7563 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨Z372,(R (R Z4376 u23 23) u87 87),Z372,Z372⟩,⟨Z1384,Z5235,Z1384,Z1384⟩,⟨(R u107 Z2278 107),(R Z6538 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u126 Z3201 126)⟩,⟨⟨Z609,(R (R Z4733 u72 72) u78 78),Z609,Z609⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5543 u23 23) u87 87) u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6926 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3500⟩,⟨⟨(R u84 Z923 84),(R (R Z4876 u72 72) u102 102),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u45 Z1898 45),(R Z5682 u102 102),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2675,(R Z7249 u92 92),Z2675,Z2675⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1031 84),Z4931,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2021,(R Z5791 u102 102),Z2021,Z2021⟩,⟨Z2773,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4133 u23 23) u78 78) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1276 u29 29),(R (R (R Z5109 u23 23) u78 78) u87 87),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2206,Z6186,Z2206,Z2206⟩,⟨(R u126 Z2978 126),(R (R Z7681 u64 64) u128 128),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z475,(R (R Z4409 u23 23) u87 87),Z475,Z475⟩,⟨Z1429,(R (R Z5425 u23 23) u87 87),Z1429,Z1429⟩,⟨Z2329,Z6713,Z2329,Z2329⟩,Z3319⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4770 u23 23) u72 72) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1784,(R (R Z5571 u23 23) u87 87),Z1784,Z1784⟩,⟨(R u113 Z2551 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,(R (R Z4970 u23 23) u87 87),Z1095,Z1095⟩,⟨Z2050,Z5843,Z2050,Z2050⟩,⟨Z2827,Z7411,Z2827,Z2827⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4194,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u30 Z1314 30),(R Z5154 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u107 Z2234 107),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3011 43),(R (R (R Z7758 u64 64) u92 92) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u43 Z519 43),Z4476,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1572,(R Z5484 u102 102),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6780,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3393⟩,⟨⟨Z776,(R (R (R Z4813 u23 23) u72 72) u87 87),Z776,Z776⟩,⟨Z1847,Z5593,Z1847,Z1847⟩,⟨(R u113 Z2603 113),(R (R Z7052 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z3994 u23 23) u72 72) u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u30 Z1113 30),Z4996,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2066,(R (R Z6026 u64 64) u128 128),Z2066,Z2066⟩,⟨Z2856,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4252,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5221,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u43 Z2250 43),Z6428,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3074 u64 64),(R (R Z7839 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4636 u102 102),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1625,(R (R Z5518 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u49 Z2491 49),(R (R Z6882 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3462⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4839 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1878,Z5639,Z1878,Z1878⟩,⟨(R u84 Z2661 84),Z7164,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3715⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4064,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1147 u94 94),Z5046,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6096,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2890 u128 128),Z7574,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4384 u23 23) u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1403,Z5244,Z1403,Z1403⟩,⟨(R u45 Z2301 45),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R Z615 u92 92),(R Z4739 u72 72),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5547 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6936 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3517⟩,⟨⟨Z934,(R (R Z4882 u72 72) u102 102),Z934,Z934⟩,⟨(R Z1939 u102 102),(R Z5753 u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u49 Z2694 49),(R (R Z7282 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3847,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1038 84),Z4953,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z2029,Z5802,Z2029,Z2029⟩,⟨Z2787,(R (R Z7358 u16 16) u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z232 65),(R Z4140 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1283,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1283,Z1283⟩,⟨(R u43 Z2221 43),Z6220,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u126 Z2984 126),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z489,(R (R Z4417 u23 23) u87 87),Z489,Z489⟩,⟨(R u93 Z1509 93),(R (R Z5430 u23 23) u87 87),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2334 45),Z6719,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3325⟩,⟨⟨(R Z748 u16 16),(R Z4779 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1807,(R (R Z5576 u23 23) u87 87),Z1807,Z1807⟩,⟨(R u113 Z2555 113),(R Z6997 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u30 Z1100 30),(R (R Z4974 u23 23) u87 87),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2054,Z5859,Z2054,Z2054⟩,⟨(R Z2836 u87 87),Z7419,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (R Z4199 u23 23) u87 87),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u30 Z1320 30),(R (R Z5168 u78 78) u102 102),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u107 Z2238 107),Z6326,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3031 107),Z7797,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u43 Z528 43),Z4512,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1591,Z5491,Z1591,Z1591⟩,⟨(R Z2457 u16 16),(R (R Z6817 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3432⟩,⟨⟨Z822,(R (R (R (R Z4818 u23 23) u72 72) u87 87) u102 102),Z822,Z822⟩,⟨Z1856,Z5612,Z1856,Z1856⟩,⟨(R u113 Z2613 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4004 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1124,(R Z5013 u102 102),Z1124,Z1124⟩,⟨Z2080,(R Z6040 u16 16),Z2080,Z2080⟩,⟨(R Z2865 u64 64),Z7475,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z356,(R Z4340 u102 102),Z356,Z356⟩,⟨Z1361,(R (R Z5226 u23 23) u87 87),Z1361,Z1361⟩,⟨(R u107 Z2270 107),(R (R Z6448 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3099 u128 128),(R (R Z7850 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z586 u16 16),Z4676,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z5524 u23 23) u87 87) u102 102),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z6900 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3467⟩,⟨⟨(R Z904 u20 20),(R (R Z4860 u72 72) u102 102),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1884,Z5649,Z1884,Z1884⟩,⟨Z2665,(R (R Z7178 u16 16) u92 92),Z2665,Z2665⟩,Z3756⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4070,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1217,Z5051,Z1217,Z1217⟩,⟨Z2155,(R Z6132 u92 92),Z2155,Z2155⟩,⟨(R u49 Z2902 49),(R (R Z7617 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4392 u23 23) u87 87) u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1409 u92 92),Z5253,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2311 45),(R (R Z6628 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u45 Z622 45),(R (R Z4751 u72 72) u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1749,(R (R Z5553 u23 23) u87 87),Z1749,Z1749⟩,⟨(R u49 Z2523 49),(R (R Z6958 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3546⟩,⟨⟨(R Z960 u20 20),(R Z4897 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1962,Z5758,Z1962,Z1962⟩,⟨(R u113 Z2719 113),(R Z7296 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,Z4959,Z1042,Z1042⟩,⟨Z2038,Z5813,Z2038,Z2038⟩,⟨Z2801,(R Z7372 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z247,(R Z4156 u78 78),Z247,Z247⟩,⟨(R u93 Z1292 93),(R Z5128 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2225 43),(R (R Z6256 u16 16) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 Z2989 126),(R Z7744 u92 92),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z505,Z4421,Z505,Z505⟩,⟨(R (R (R u93 Z1517 93) u94 94) u125 125),Z5445,(R (R (R u93 Z1517 93) u94 94) u125 125),(R (R (R u93 Z1517 93) u94 94) u125 125)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6736,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3351⟩,⟨⟨Z752,(R Z4800 u72 72),Z752,Z752⟩,⟨(R u107 Z1827 107),(R (R Z5581 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2574,(R (R Z7021 u64 64) u128 128),Z2574,Z2574⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3970,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 Z1104 30),Z4979,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2058,Z5964,Z2058,Z2058⟩,⟨Z2840,Z7429,Z2840,Z2840⟩⟩,⟨⟨Z309,Z4216,Z309,Z309⟩,⟨(R u30 Z1325 30),Z5209,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2242,Z6356,Z2242,Z2242⟩,⟨(R u107 Z3041 107),(R (R Z7807 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z542 107),Z4562,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1604,(R (R Z5509 u23 23) u87 87),Z1604,Z1604⟩,⟨Z2472,Z6856,Z2472,Z2472⟩,Z3437⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R (R Z4823 u23 23) u72 72) u87 87),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1863,Z5619,Z1863,Z1863⟩,⟨Z2626,(R (R Z7117 u64 64) u128 128),Z2626,Z2626⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4020 u72 72) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1133,Z5018,Z1133,Z1133⟩,⟨(R Z2096 u102 102),Z6056,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2870,(R (R Z7488 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z363,(R (R Z4372 u23 23) u87 87),Z363,Z363⟩,⟨Z1369,(R (R Z5230 u23 23) u87 87),Z1369,Z1369⟩,⟨(R u107 Z2274 107),Z6480,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R Z591 u16 16),Z4692,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R Z5528 u23 23) u87 87),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2509 113),(R Z6917 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3493⟩,⟨⟨Z908,(R (R Z4868 u72 72) u102 102),Z908,Z908⟩,⟨Z1888,Z5667,Z1888,Z1888⟩,⟨Z2671,Z7200,Z2671,Z2671⟩,Z3761⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4092 u102 102),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1224 u20 20) u23 23),(R (R (R Z5088 u23 23) u78 78) u87 87),(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,⟨Z2178,Z6148,Z2178,Z2178⟩,⟨(R Z2942 u125 125),(R (R Z7632 u64 64) u128 128),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4401 u23 23) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,Z5307,Z1414,Z1414⟩,⟨(R u109 Z2315 109),Z6664,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3237⟩,⟨⟨(R u109 Z657 109),(R (R Z4758 u72 72) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1772,(R (R Z5558 u23 23) u87 87),Z1772,Z1772⟩,⟨(R u49 Z2527 49),Z6966,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3555⟩,⟨⟨(R Z988 u87 87),(R Z4911 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1967,Z5768,Z1967,Z1967⟩,⟨Z2734,(R Z7303 u16 16),Z2734,Z2734⟩,Z3821⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27766 ok27766)
