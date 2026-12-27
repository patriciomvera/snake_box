import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s25914 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 57349) (lf 57349)) (node (lf 128105521160357) (lf 1008898683561574440) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249124504285601103884) (lf 1153014972222357512) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13503584177088541573222) (lf 140751448506424) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 13490004101) (lf 12483584058) (lf 13490004101) (lf 13490004101)) (node (lf 16174817453) (lf 139650862661696) (lf 16174817453) (lf 16174817453)) (node (lf 972894631594852500) (lf 107756703416332) (lf 972894631594852500) (lf 972894631594852500)) (lf 17114783975)) (node (node (lf 151734014066692) (lf 123156242038880) (lf 151734014066692) (lf 151734014066692)) (node (lf 1126002723126591642) (lf 9371954898024021098554) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827023) (lf 828753601639153702) (lf 1827023) (lf 1827023)) (lf 3211529)) (node (node (lf 8191210140077751713934) (lf 100066161770526) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377215173) (lf 950352990869733412) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577798375) (lf 936853187104063524) (lf 16577798375) (lf 16577798375)) (lf 3227973))) (node (node (node (lf 1204363) (lf 878294295977984016) (lf 1204363) (lf 1204363)) (node (lf 15772115115) (lf 7084387488397454164012) (lf 15772115115) (lf 15772115115)) (node (lf 114912858300615) (lf 8560145008904202862600) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718415) (lf 1062977062656868412) (lf 17114718415) (lf 17114718415))) (node (node (lf 42332338626565) (lf 1597560) (lf 42332338626565) (lf 42332338626565)) (node (lf 8929061901273685835922) (lf 13825409102) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777815) (lf 1062977062656868364) (lf 1777815) (lf 1777815)) (lf 8255266875)) (node (node (lf 1237127) (lf 8855193839290336739344) (lf 1237127) (lf 1237127)) (node (lf 106115691405495) (lf 9371873836529263165504) (lf 106115691405495) (lf 106115691405495)) (node (lf 942181) (lf 140749837697080) (lf 942181) (lf 942181)) (lf 3195157)) (node (node (lf 1351843) (lf 8264979101420431556638) (lf 1351843) (lf 1351843)) (node (lf 13490512007) (lf 116012436766762) (lf 13490512007) (lf 13490512007)) (node (lf 128108608430249) (lf 8560118003799113007142) (lf 128108608430249) (lf 128108608430249)) (lf 3490127))) (node (node (node (lf 10000343173) (lf 13087522846) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125925) (lf 954857687056285740) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085573265) (lf 90170691190796) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303419347177) (lf 1062963874422947908) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731956875) (lf 918841538850160698) (lf 9731956875) (lf 9731956875)) (node (lf 135802505339063) (lf 7600923349557583544374) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564368585) (lf 936842190511226894) (lf 14564368585) (lf 14564368585)) (lf 17181868268)) (node (node (lf 828750302433935496) (lf 116557896908816) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 17114325151) (lf 9371900865823608832078) (lf 17114325151) (lf 17114325151)) (node (lf 1925283) (lf 1071984265401319528) (lf 1925283) (lf 1925283)) (lf 3211559)) (node (node (lf 1368103) (lf 1080950780041494558) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 74770817318920) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846266603) (lf 1153019372550635562) (lf 16846266603) (lf 16846266603)) (lf 3514795))) (node (node (node (lf 11208351879) (lf 107213658980392) (lf 11208351879) (lf 11208351879)) (node (lf 16040419471) (lf 105565599039546) (lf 16040419471) (lf 16040419471)) (node (lf 8855446076609906933904) (lf 140748494503948) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 9224480056519836713138)) (node (node (lf 149534722342920) (lf 109962102505544) (lf 149534722342920) (lf 149534722342920)) (node (lf 12416639145) (lf 8265006138411358617658) (lf 12416639145) (lf 12416639145)) (node (lf 1826971) (lf 8781695092272004923406) (lf 1826971) (lf 1826971)) (lf 17249067233)) (node (node (lf 12550627467) (lf 92369580261406) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231119008) (lf 1044957718224109576) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443580645) (lf 8781415881189735350308) (lf 16443580645) (lf 16443580645)) (lf 3359031)) (node (node (lf 22542605918217) (lf 8264961092519480180776) (lf 22542605918217) (lf 22542605918217)) (node (lf 7181279307) (lf 738665109706276872) (lf 7181279307) (lf 7181279307)) (node (lf 15906726093) (lf 1044949474168602666) (lf 15906726093) (lf 15906726093)) (lf 3162479)))) (node (node (node (node (lf 155655) (lf 3539321) (lf 155655) (lf 155655)) (node (lf 15637749897) (lf 105564659515436) (lf 15637749897) (lf 15637749897)) (node (lf 130306155323589) (lf 828737102253850632) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192090831) (lf 1062953972912341052) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 13490266249) (lf 13423108168) (lf 13490266249) (lf 13490266249)) (node (lf 1080969475229286544) (lf 123158724870216) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 974937) (lf 130849266171916) (lf 974937) (lf 974937)) (lf 66528440393785)) (node (node (lf 14295408787) (lf 1144046259834699888) (lf 14295408787) (lf 14295408787)) (node (lf 173726931304492) (lf 8265042170506912530496) (lf 173726931304492) (lf 173726931304492)) (node (lf 1585320401457348696) (lf 801734202898137130) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3178765)) (node (node (lf 15100813471) (lf 112160789856286) (lf 15100813471) (lf 15100813471)) (node (lf 125907840311429) (lf 122609506484260) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911047) (lf 1044949473765949476) (lf 16040911047) (lf 16040911047)) (lf 3211591))) (node (node (node (lf 7158066364012550996100) (lf 10939924496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 7600959372857044434988) (lf 24741897609229) (lf 24741897609229)) (node (lf 8191291231262545068174) (lf 1044949471886901256) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1657386792662171752) (lf 1071986461069115452) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9887797121270329483274) (lf 17047249022) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 34638441930791) (lf 14228062292) (lf 34638441930791) (lf 34638441930791)) (node (lf 1826967) (lf 828750301896310798) (lf 1826967) (lf 1826967)) (lf 2056379)) (node (node (lf 12282224791) (lf 7379472327789397770256) (lf 12282224791) (lf 12282224791)) (node (lf 106115691372703) (lf 9371954901322555981888) (lf 106115691372703) (lf 106115691372703)) (node (lf 106994141370981130044981282) (lf 127554087092284) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408159)) (node (node (lf 1351717) (lf 7527136360068471586846) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 1098994318964588586) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080992019110461608) (lf 1044926379994873894) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3473749))) (node (node (node (lf 13221666949) (lf 878307491057238046) (lf 13221666949) (lf 13221666949)) (node (lf 1564843) (lf 9372026947921477763116) (lf 1564843) (lf 1564843)) (node (lf 114912724066449) (lf 127554087092236) (lf 114912724066449) (lf 114912724066449)) (node (lf 17248952557) (lf 140753059315816) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892722831) (lf 900825489529700416) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925158) (lf 8265060179407863906358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777865) (lf 855761998687207438) (lf 1777865) (lf 1777865)) (lf 14093884496544365527102)) (node (node (lf 972878685320429704) (lf 139647641436176) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1441187619047702584) (lf 9372026969911710318676) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 6789149506826970382372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326247)) (node (node (lf 88859811120682653817520134) (lf 100066832859176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107668906181) (lf 639585917903945736) (lf 128107668906181) (lf 128107668906181)) (node (lf 15772246187) (lf 114360618287146) (lf 15772246187) (lf 15772246187)) (lf 3228003))) (node (node (node (lf 40134926016521) (lf 878301994438541356) (lf 40134926016521) (lf 40134926016521)) (node (lf 1581229) (lf 116560715481146) (lf 1581229) (lf 1581229)) (node (lf 1728707) (lf 93462515236876) (lf 1728707) (lf 1728707)) (lf 1675405039932162148)) (node (node (lf 14026940559) (lf 954875284275494988) (lf 14026940559) (lf 14026940559)) (node (lf 34638710399027) (lf 8265042167208377647162) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056395) (lf 765693304540315668) (lf 2056395) (lf 2056395)) (lf 17248821441)) (node (node (lf 1310874) (lf 7527028273677414498334) (lf 1310874) (lf 1310874)) (node (lf 1630403) (lf 14160461836) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 8560090981101837107236) (lf 15906676933) (lf 15906676933)) (lf 3178813)) (node (node (lf 57727112241161) (lf 7379562412976084877352) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772278987) (lf 8560027915313891016712) (lf 15772278987) (lf 15772278987)) (node (lf 16175177933) (lf 1153049059365027882) (lf 16175177933) (lf 16175177933)) (lf 3375473)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 10994736873683535806474) (lf 131952938975276) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 129756131049668) (lf 882780298319200264) (lf 129756131049668) (lf 129756131049668)) (node (lf 16175194343) (lf 1062957271447273532) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885787659) (lf 13825761358) (lf 2885787659) (lf 2885787659)) (node (lf 11289920813158002606098) (lf 116561923440716) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 974919) (lf 140750239547404) (lf 974919) (lf 974919)) (lf 13872496543863466164280)) (node (node (lf 14295408773) (lf 6862900443329807499280) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956091) (lf 7600977398250670227520) (lf 69823350956091) (lf 69823350956091)) (node (lf 141302345441441) (lf 1044928582776586282) (lf 141302345441441) (lf 141302345441441)) (lf 3326221)) (node (node (lf 1843361) (lf 10604183582) (lf 1843361) (lf 1843361)) (node (lf 8412634141899923931268) (lf 116009617293350) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 1153049058962374692) (lf 1908841) (lf 1908841)) (lf 3391821))) (node (node (node (lf 2483101701) (lf 918841536031588368) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964941) (lf 7600977387255553949740) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858317001) (lf 140751448113160) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192107241) (lf 140753863868476) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 17043571204107) (lf 918841538581725238) (lf 17043571204107) (lf 17043571204107)) (node (lf 93696104730989123407855638) (lf 139653010145376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002143725928598) (lf 1098966279539032078) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16846315707)) (node (node (lf 12416458903) (lf 774698308798349328) (lf 12416458903) (lf 12416458903)) (node (lf 12819325111) (lf 8265096218100487585864) (lf 12819325111) (lf 12819325111)) (node (lf 1876163) (lf 1044939577892864062) (lf 1876163) (lf 1876163)) (lf 3522847)) (node (node (lf 10773348921001831055364) (lf 8855301933377975222302) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57730333745221) (lf 129757338239036) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080992018976014504) (lf 140748628918310) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3391835))) (node (node (node (lf 1006706695) (lf 1080971123556745246) (lf 1006706695) (lf 1006706695)) (node (lf 1368207) (lf 109963377180726) (lf 1368207) (lf 1368207)) (node (lf 132506252353737) (lf 801730896981164044) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175145169) (lf 1153052362060709992) (lf 16175145169) (lf 16175145169))) (node (node (lf 10671480967) (lf 1080971125838446656) (lf 10671480967) (lf 10671480967)) (node (lf 9076653868811560468630) (lf 8265096208204882935862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007699) (lf 1062927584633257998) (lf 1007699) (lf 1007699)) (lf 141304358985967)) (node (node (lf 3959644179) (lf 9371783738148436525072) (lf 3959644179) (lf 3959644179)) (node (lf 12953575609) (lf 1004393985495842824) (lf 12953575609) (lf 12953575609)) (node (lf 7047258181) (lf 8560036937906308562980) (lf 7047258181) (lf 7047258181)) (lf 3260715)) (node (node (lf 100616656707719) (lf 112161460944936) (lf 100616656707719) (lf 100616656707719)) (node (lf 8560262142083443769540) (lf 738678308946083848) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129722466349) (lf 1098971775351881770) (lf 62129722466349) (lf 62129722466349)) (lf 3309929))) (node (node (node (lf 9731907719) (lf 918828892922937388) (lf 9731907719) (lf 9731907719)) (node (lf 1384593) (lf 139650460008506) (lf 1384593) (lf 1384593)) (node (lf 64327135043605) (lf 1062942977795899404) (lf 64327135043605) (lf 64327135043605)) (lf 16443547861)) (node (node (lf 936836693155233928) (lf 112163273244748) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 34638576115755) (lf 9371864826031473524794) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321749) (lf 140747420958740) (lf 6510321749) (lf 6510321749)) (lf 3219847)) (node (node (lf 10551960965571011592206) (lf 756691606870229022) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 55531042086981) (lf 129757338238988) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 855774093315112996) (lf 15369543845) (lf 15369543845)) (lf 3375425)) (node (node (lf 57728185999369) (lf 864783495485456424) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679437) (lf 747672308961034248) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 1062947375842558002) (lf 15906676909) (lf 15906676909)) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 7600878308063751618604) (lf 11611234443) (lf 11611234443)) (node (lf 12322848423038629232654) (lf 1071931485487333384) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 17114718443) (lf 127557308317756) (lf 17114718443) (lf 17114718443))) (node (node (lf 13624500363) (lf 15033983072) (lf 13624500363) (lf 13624500363)) (node (lf 837769598262853778) (lf 139651667968076) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1777875) (lf 129756331606028) (lf 1777875) (lf 1777875)) (lf 2056315)) (node (node (lf 2080563207) (lf 7084306408210998558736) (lf 2080563207) (lf 2080563207)) (node (lf 34638576148511) (lf 918839885153534016) (lf 34638576148511) (lf 34638576148511)) (node (lf 1153045214564909216) (lf 114361155977266) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3293455)) (node (node (lf 303139) (lf 9371765731446508404766) (lf 303139) (lf 303139)) (node (lf 5302198343) (lf 116009885728810) (lf 5302198343) (lf 5302198343)) (node (lf 66527500509225) (lf 8560054953404329705510) (lf 66527500509225) (lf 66527500509225)) (lf 3359055))) (node (node (node (lf 4630618117) (lf 1144021517400522768) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723149) (lf 9371864818334892130348) (lf 59927477723149) (lf 59927477723149)) (node (lf 123709085573321) (lf 78069352218636) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192074449) (lf 1062963874020294718) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 43432789794823) (lf 1008913531129298998) (lf 43432789794823) (lf 43432789794823)) (node (lf 101717107957927) (lf 7084387493895012302902) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288969) (lf 8707601871202370748430) (lf 6510288969) (lf 6510288969)) (lf 140754267570412)) (node (node (lf 12416360585) (lf 105562780467216) (lf 12416360585) (lf 12416360585)) (node (lf 17114325179) (lf 9371954907919625748556) (lf 17114325179) (lf 17114325179)) (node (lf 1892547) (lf 129756332032108) (lf 1892547) (lf 1892547)) (lf 3260709)) (node (node (lf 1026915284316102818) (lf 900806794946347038) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12101532535098123534344) (lf 1044951125180874820) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7315742763) (lf 140751448358950) (lf 7315742763) (lf 7315742763)) (lf 3408225))) (node (node (node (lf 9597689991) (lf 918841537642201128) (lf 9597689991) (lf 9597689991)) (node (lf 1958031) (lf 123157516910646) (lf 1958031) (lf 1958031)) (node (lf 8855446076609906966728) (lf 114360215437324) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 7852679219)) (node (node (lf 7600770206283894702214) (lf 1008916274136809507) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 66524816023593) (lf 9372026953419035902006) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007643) (lf 1153025967741452302) (lf 1007643) (lf 1007643)) (lf 9445881521099197104318)) (node (node (lf 1532059) (lf 900799098364952592) (lf 1532059) (lf 1532059)) (node (lf 12953526433) (lf 114358336774152) (lf 12953526433) (lf 12953526433)) (node (lf 7852564549) (lf 7010528450110397169700) (lf 7852564549) (lf 7852564549)) (lf 3162419)) (node (node (lf 15503515783) (lf 131952670539816) (lf 15503515783) (lf 15503515783)) (node (lf 8560262142083443769480) (lf 1044923083607834632) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429720636300764741676) (lf 8707718980185845383210) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3195245))) (node (node (node (lf 110512261111943) (lf 94568939716652) (lf 110512261111943) (lf 110512261111943)) (node (lf 1974417) (lf 116561118134336) (lf 1974417) (lf 1974417)) (node (lf 134704738771141) (lf 140749434142732) (lf 134704738771141) (lf 134704738771141)) (lf 8121147447)) (node (node (lf 12013723795) (lf 1080980471888609364) (lf 12013723795) (lf 12013723795)) (node (lf 855786745484361882) (lf 8265096210403906191418) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 778319) (lf 90170691387428) (lf 778319) (lf 778319)) (lf 3293443)) (node (node (lf 86441664369572064459407374) (lf 7600833264370896437278) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681115943859833552900) (lf 140752454795278) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 1062939679261163556) (lf 7047274535) (lf 7047274535)) (lf 3522881)) (node (node (lf 12416524453) (lf 8265060171711282511912) (lf 12416524453) (lf 12416524453)) (node (lf 12249124504285601153092) (lf 1153012773199069192) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 69826572574827) (lf 882806686598266936) (lf 69826572574827) (lf 69826572574827)) (lf 3277173))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 128104447385737) (lf 9371954888128416448552) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724082885) (lf 801715504489578504) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503521126143666995278) (lf 882809985133166652) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 11342585993) (lf 13087752250) (lf 11342585993) (lf 11342585993)) (node (lf 16174653585) (lf 112163608428616) (lf 16174653585) (lf 16174653585)) (node (lf 1098997070630109332) (lf 13959135244) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 17114783927)) (node (node (lf 1243039678052057092) (lf 123158389522528) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35738222026797) (lf 9372026955618059157562) (lf 35738222026797) (lf 35738222026797)) (node (lf 2089183) (lf 91270203015206) (lf 2089183) (lf 2089183)) (lf 3227913)) (node (node (lf 1319071) (lf 102265185058846) (lf 1319071) (lf 1319071)) (node (lf 117111478853765) (lf 116009483075620) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257863) (lf 8560145024297365651492) (lf 15638257863) (lf 15638257863)) (lf 3260741))) (node (node (node (lf 1335435) (lf 774708755769425936) (lf 1335435) (lf 1335435)) (node (lf 8633913990596238000266) (lf 7527109346167288709164) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912858300559) (lf 1153025967338799112) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372026984762366017742) (lf 1071984262045827132) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 42334217707533) (lf 17046683683) (lf 42334217707533) (lf 42334217707533)) (node (lf 1499191) (lf 139651802185806) (lf 1499191) (lf 1499191)) (node (lf 1728711) (lf 140753058463756) (lf 1728711) (lf 1728711)) (lf 2089211)) (node (node (lf 1499287) (lf 9371702673355143708688) (lf 1499287) (lf 1499287)) (node (lf 12953575611) (lf 8265096213702441074752) (lf 12953575611) (lf 12953575611)) (node (lf 876647) (lf 104464342564924) (lf 876647) (lf 876647)) (lf 3227925)) (node (node (lf 1368227) (lf 837756400163045406) (lf 1368227) (lf 1368227)) (node (lf 15503843527) (lf 1044951123436044330) (lf 15503843527) (lf 15503843527)) (node (lf 128108474212521) (lf 855775192826740774) (lf 128108474212521) (lf 128108474212521)) (lf 3539279))) (node (node (node (lf 11074084997) (lf 819744752982736926) (lf 11074084997) (lf 11074084997)) (node (lf 15906218149) (lf 9371900847131911159852) (lf 15906218149) (lf 15906218149)) (node (lf 132505178595473) (lf 93469226123276) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057856721) (lf 140751448604740) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 87420906365063) (lf 954870335869190202) (lf 87420906365063) (lf 87420906365063)) (node (lf 101717107859607) (lf 864791192066850870) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777877) (lf 1153019370671587342) (lf 1777877) (lf 1777877)) (lf 2089087)) (node (node (lf 972865490509791368) (lf 123154966773776) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9371810785588751548574) (lf 9371954909019137376334) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1990851) (lf 140753058922600) (lf 1990851) (lf 1990851)) (lf 3227943)) (node (node (lf 10846928731713944436742) (lf 94569274638376) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 119311039013061) (lf 882780298318807048) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906726091) (lf 828755793951522858) (lf 15906726091) (lf 15906726091)) (lf 3539297))) (node (node (node (lf 13355835527) (lf 1144021519011135528) (lf 13355835527) (lf 13355835527)) (node (lf 16040386703) (lf 109963645616186) (lf 16040386703) (lf 16040386703)) (node (lf 8855446076609772716176) (lf 91263491948556) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 2007157)) (node (node (lf 149534722326536) (lf 109964249989192) (lf 149534722326536) (lf 149534722326536)) (node (lf 12953526441) (lf 8855301948771138011194) (lf 12953526441) (lf 12953526441)) (node (lf 1728715) (lf 114359947919380) (lf 1728715) (lf 1728715)) (lf 17249067201)) (node (node (lf 10805797013) (lf 6862945487022662680606) (lf 10805797013) (lf 10805797013)) (node (lf 565315) (lf 116009482878988) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1153014974101405732) (lf 15638241477) (lf 15638241477)) (lf 3424567)) (node (node (lf 57727112241189) (lf 7084387486198430908456) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893214411) (lf 7010501413119470108680) (lf 13893214411) (lf 13893214411)) (node (lf 15906726061) (lf 1062963872678117418) (lf 15906726061) (lf 15906726061)) (lf 3211631)))) (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (node (lf 8560118005452542083208) (lf 112161729380396) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1062963875027697860) (lf 936849886690082824) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175194347) (lf 140750239547452) (lf 16175194347) (lf 16175194347))) (node (node (lf 7379454313395251101828) (lf 13423370312) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1466419) (lf 131954818023496) (lf 1466419) (lf 1466419)) (node (lf 729111) (lf 134148203708428) (lf 729111) (lf 729111)) (lf 66528440295481)) (node (node (lf 14295408787) (lf 139651063988344) (lf 14295408787) (lf 14295408787)) (node (lf 1564735) (lf 8855337980866691924032) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 93469226270762) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195149)) (node (node (lf 10805829777) (lf 116558836432926) (lf 10805829777) (lf 10805829777)) (node (lf 125908377182341) (lf 1044957720103157796) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781927) (lf 1062963872275464228) (lf 16577781927) (lf 16577781927)) (lf 3408201))) (node (node (node (lf 1089541) (lf 9664225296) (lf 1089541) (lf 1089541)) (node (lf 59926403964965) (lf 8855337969871575646252) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125297806) (lf 1062963870396416008) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 202317723713644) (lf 1099008059235991612) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 9887797121270128132100) (lf 878304194132918326) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339772698647) (lf 139652204838996) (lf 31339772698647) (lf 31339772698647)) (node (lf 2023623) (lf 87970460172302) (lf 2023623) (lf 2023623)) (lf 17114816755)) (node (node (lf 12282159239) (lf 7527046280379342618640) (lf 12282159239) (lf 12282159239)) (node (lf 140200686117047) (lf 1080969471739166784) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892581) (lf 129753110380604) (lf 1892581) (lf 1892581)) (lf 3440927)) (node (node (lf 10773096719422698307588) (lf 7600923336363444011038) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1646665) (lf 140751649718314) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 1062940778772791334) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359063))) (node (node (node (lf 13221798021) (lf 900827138461597726) (lf 13221798021) (lf 13221798021)) (node (lf 1400975) (lf 1144008871808794668) (lf 1400975) (lf 1400975)) (node (lf 132506252353741) (lf 129753110380556) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177937) (lf 140753327751276) (lf 16175177937) (lf 16175177937))) (node (node (lf 10671480971) (lf 918841539252813888) (lf 10671480971) (lf 10671480971)) (node (lf 9076653869361651925142) (lf 7822347328837284118582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 882783596854083598) (lf 761931) (lf 761931)) (lf 14093884494345342271550)) (node (node (lf 972878685320413320) (lf 6863008529720864587792) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 175926223028284) (lf 1144030862041350228) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876069) (lf 747687702123823140) (lf 1876069) (lf 1876069)) (lf 3162411)) (node (node (lf 10847144912192639614982) (lf 102265856147496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595131529) (lf 936826796945555464) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 1044928579018129450) (lf 1941613) (lf 1941613)) (lf 3309923))) (node (node (node (lf 9740061023700435124228) (lf 837764099630121004) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1417361) (lf 123157785346106) (lf 1417361) (lf 1417361)) (node (lf 1990867) (lf 855777391849848844) (lf 1990867) (lf 1990867)) (lf 1675403390463279188)) (node (node (lf 10805715081) (lf 1008918477656555596) (lf 10805715081) (lf 10805715081)) (node (lf 34638710399019) (lf 900822188109135930) (lf 34638710399019) (lf 34638710399019)) (node (lf 1663131) (lf 882786895388966932) (lf 1663131) (lf 1663131)) (lf 1157564758318907584)) (node (node (lf 1261716) (lf 7600815249972386922526) (lf 1261716) (lf 1261716)) (node (lf 1663171) (lf 14965768204) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 828752495416639524) (lf 15906676901) (lf 15906676901)) (lf 3244349)) (node (node (lf 31338833158153) (lf 7527136365566029725736) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893197963) (lf 1153011673687425032) (lf 13893197963) (lf 13893197963)) (node (lf 16175177901) (lf 1153051258388316202) (lf 16175177901) (lf 16175177901)) (lf 3408241)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 90068884532266470469812234) (lf 11543707692) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129756332400836) (lf 114358336585736) (lf 129756332400836) (lf 129756332400836)) (node (lf 17114734831) (lf 1071964470836232252) (lf 17114734831) (lf 17114734831))) (node (node (lf 2885804043) (lf 13826023502) (lf 2885804043) (lf 2885804043)) (node (lf 11289920815357025861650) (lf 123158993305676) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 581655) (lf 114362363183116) (lf 581655) (lf 581655)) (lf 13872496543863466033208)) (node (node (lf 14295408773) (lf 7084261372214724771856) (lf 14295408773) (lf 14295408773)) (node (lf 35738356211743) (lf 7822338327135587500096) (lf 35738356211743) (lf 35738356211743)) (node (lf 141302345375905) (lf 1062942981286101034) (lf 141302345375905) (lf 141302345375905)) (lf 3162383)) (node (node (lf 15100813457) (lf 139648580960286) (lf 15100813457) (lf 15100813457)) (node (lf 8412670170696942895236) (lf 1044957720237375526) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642313) (lf 1153051257985663012) (lf 66528037642313) (lf 66528037642313)) (lf 3457357))) (node (node (node (lf 4630585349) (lf 1008913528579162128) (lf 4630585349) (lf 4630585349)) (node (lf 33538124849165) (lf 7822338316140471222316) (lf 33538124849165) (lf 33538124849165)) (node (lf 123709085573325) (lf 1153049057083326472) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192107217) (lf 936856487383826494) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 17043571204103) (lf 927841584031383587) (lf 17043571204103) (lf 17043571204103)) (node (lf 93696104703966975552176150) (lf 16107110512) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288981) (lf 6272631653468280750094) (lf 6510288981) (lf 6510288981)) (lf 16846250171)) (node (node (lf 10805747849) (lf 9371720687753653223440) (lf 10805747849) (lf 10805747849)) (node (lf 105015911309471) (lf 954873080219074632) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876131) (lf 140750240350270) (lf 1876131) (lf 1876131)) (lf 3178789)) (node (node (lf 10773348923200854310916) (lf 864777997927317534) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 17181597756) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 936853187238281254) (lf 1925227) (lf 1925227)) (lf 3490139))) (node (node (node (lf 2617319431) (lf 107212987891742) (lf 2617319431) (lf 2617319431)) (node (lf 1958055) (lf 112162400469046) (lf 1958055) (lf 1958055)) (node (lf 123709085524113) (lf 90163980304396) (lf 123709085524113) (lf 123709085524113)) (lf 17248952529)) (node (node (lf 113810124955783) (lf 107215269593152) (lf 113810124955783) (lf 113810124955783)) (node (lf 1515577) (lf 8855446061760190873654) (lf 1515577) (lf 1515577)) (node (lf 679963) (lf 1071934784022216718) (lf 679963) (lf 679963)) (lf 141304358887615)) (node (node (lf 1302683) (lf 7822284257551779889168) (lf 1302683) (lf 1302683)) (node (lf 106115691389089) (lf 950352988990685192) (lf 106115691389089) (lf 106115691389089)) (node (lf 7047258149) (lf 1153012775078117412) (lf 7047258149) (lf 7047258149)) (lf 3309867)) (node (node (lf 127005875314855) (lf 113260972589096) (lf 127005875314855) (lf 127005875314855)) (node (lf 7969930299079227113608) (lf 747685508200841224) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429734148749317144652) (lf 140748897353770) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3342697))) (node (node (node (lf 110510650499207) (lf 918841537910636588) (lf 110510650499207) (lf 110510650499207)) (node (lf 1974441) (lf 109964048269376) (lf 1974441) (lf 1974441)) (node (lf 102762974726248130400632900) (lf 1071950177184858124) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 134706416615636)) (node (node (lf 1204243) (lf 1144026468625399884) (lf 1204243) (lf 1204243)) (node (lf 32439015923739) (lf 7822347331036307374138) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321741) (lf 747687708834709540) (lf 6510321741) (lf 6510321741)) (lf 3252619)) (node (node (lf 10551960982613777399830) (lf 94568603549726) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 46734412128261) (lf 17181696012) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892455) (lf 882795691481989156) (lf 1892455) (lf 1892455)) (lf 3408193)) (node (node (lf 11342766245) (lf 9371810772940340330536) (lf 11342766245) (lf 11342766245)) (node (lf 42336231399437) (lf 7010510420318724866056) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906480301) (lf 140749434224690) (lf 15906480301) (lf 15906480301)) (lf 3506545)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 15772000427) (lf 8264961094718503436332) (lf 15772000427) (lf 15772000427)) (node (lf 12322920488879339945998) (lf 1098953083654209544) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 140203773452495) (lf 129756331606076) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 909820593553129611) (lf 16107462768) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1089973376620322978) (lf 116562057658446) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1827033) (lf 130855843250188) (lf 1827033) (lf 1827033)) (lf 8523833459)) (node (node (lf 3691241495) (lf 7379454313390888255504) (lf 3691241495) (lf 3691241495)) (node (lf 69823216705591) (lf 9371864829330008408128) (lf 69823216705591) (lf 69823216705591)) (node (lf 1153045214564843680) (lf 882806692772347960) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3375377)) (node (node (lf 319523) (lf 7084387480700872769566) (lf 319523) (lf 319523)) (node (lf 98531217785703672605851654) (lf 122606955495466) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487820840) (lf 801731997163995174) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3408207))) (node (node (node (lf 2483200005) (lf 878294296917508126) (lf 2483200005) (lf 2483200005)) (node (lf 11068532865973856010252) (lf 8855364991469339918380) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 132505178595529) (lf 114358738862092) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194345) (lf 1071971073275052094) (lf 16175194345) (lf 16175194345))) (node (node (lf 9961376916589078724614) (lf 107214598504502) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 101717107957911) (lf 7822257256844736544822) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120967257) (lf 747675607495917582) (lf 8120967257) (lf 8120967257)) (lf 17181917428)) (node (node (lf 14564139157) (lf 109960827043856) (lf 14564139157) (lf 14564139157)) (node (lf 12819292319) (lf 9372026965513663807564) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 130855843659886) (lf 1892515) (lf 1892515)) (lf 3309861)) (node (node (lf 8412490009117514285188) (lf 918821193455861790) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12101532535098123517960) (lf 17181597904) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7449960491) (lf 1153049059096592422) (lf 7449960491) (lf 7449960491)) (lf 3440993))) (node (node (node (lf 10134560903) (lf 1008898686447255592) (lf 10134560903) (lf 10134560903)) (node (lf 11476983951) (lf 131953610063926) (lf 11476983951) (lf 11476983951)) (node (lf 8265082710607389065360) (lf 1044925280483049484) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16577896691)) (node (node (lf 1187857) (lf 1008916274136809539) (lf 1187857) (lf 1187857)) (node (lf 11511308769138242404392) (lf 1144014369366933558) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 104576584825608356753915930) (lf 1044949472289554446) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9445881518900173848766)) (node (node (lf 10671579283) (lf 7822347307946563190800) (lf 10671579283) (lf 10671579283)) (node (lf 17248559289) (lf 116012436488200) (lf 17248559289) (lf 17248559289)) (node (lf 7852564517) (lf 936842191987621924) (lf 7852564517) (lf 7852564517)) (lf 3195187)) (node (node (lf 8486322021408760414342) (lf 11275272232) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8560262142083443753096) (lf 6125057697579801018376) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175177963) (lf 1153025969620500522) (lf 16175177963) (lf 16175177963)) (lf 3244397))) (node (node (node (lf 9731907717) (lf 107213927415852) (lf 9731907717) (lf 9731907717)) (node (lf 12953428137) (lf 123158187999296) (lf 12953428137) (lf 12953428137)) (node (lf 134704738771093) (lf 101159096745996) (lf 134704738771093) (lf 134704738771093)) (lf 8523800631)) (node (node (lf 12013756563) (lf 116561319755860) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998078634) (lf 954865383637680186) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1040479) (lf 114360216453156) (lf 1040479) (lf 1040479)) (lf 3449251)) (node (node (lf 8191075032088930599054) (lf 8855211861385427648542) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117111747322053) (lf 950352989795991572) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 1071946878650122276) (lf 7449927719) (lf 7449927719)) (lf 3547567)) (node (node (lf 11342749833) (lf 918826691014000680) (lf 11342749833) (lf 11342749833)) (node (lf 12249052438445024641036) (lf 765686707470549000) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 69826572574799) (lf 1062950674377441336) (lf 69826572574799) (lf 69826572574799)) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 155653) (lf 155653)) (node (lf 12416524425) (lf 100067101294636) (lf 12416524425) (lf 12416524425)) (node (lf 130306155323595) (lf 936846588155150344) (lf 130306155323595) (lf 130306155323595)) (node (lf 13503584176538450182222) (lf 114361960480828) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 13490069641) (lf 12886237248) (lf 13490069641) (lf 13490069641)) (node (lf 16174620817) (lf 113263120072776) (lf 16174620817) (lf 16174620817)) (node (lf 1098995421161226388) (lf 127550328635404) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16577781943)) (node (node (lf 151738241949700) (lf 1144037463741677664) (lf 151738241949700) (lf 151738241949700)) (node (lf 1423172670715281452) (lf 1144016568390189114) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1826975) (lf 114360350670886) (lf 1826975) (lf 1826975)) (lf 3293449)) (node (node (lf 10805829777) (lf 105563719991326) (lf 10805829777) (lf 10805829777)) (node (lf 125907571875973) (lf 122606552842276) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257831) (lf 8707718976887310499876) (lf 15638257831) (lf 15638257831)) (lf 3293509))) (node (node (node (lf 1597579) (lf 878296495001272336) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 837764096744439852) (lf 1417261) (lf 1417261)) (node (lf 131405666967695) (lf 936856483759947784) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974385) (lf 1099005860212703292) (lf 1974385) (lf 1974385))) (node (node (lf 9887652990688889487364) (lf 17046986878) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34638441930803) (lf 123159530176596) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023635) (lf 140753326931980) (lf 2023635) (lf 2023635)) (lf 2056435)) (node (node (lf 10671546515) (lf 6715389541134645952528) (lf 10671546515) (lf 10671546515)) (node (lf 140200686117051) (lf 954868682172563520) (lf 140200686117051) (lf 140200686117051)) (node (lf 942183) (lf 107762877497404) (lf 942183) (lf 942183)) (lf 3277077)) (node (node (lf 1400995) (lf 9371783745845017919518) (lf 1400995) (lf 1400995)) (node (lf 13893165191) (lf 1062965521945559082) (lf 13893165191) (lf 13893165191)) (node (lf 132506789159081) (lf 882796790993616934) (lf 132506789159081) (lf 132506789159081)) (lf 3375445))) (node (node (node (lf 13221568645) (lf 878301993499017246) (lf 13221568645) (lf 13221568645)) (node (lf 129753983303844) (lf 1008900882584829996) (lf 129753983303844) (lf 129753983303844)) (node (lf 123709085556937) (lf 10737909772) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175177961) (lf 1062977069367787624) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956871) (lf 1008913531397734458) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669479) (lf 9371810780636921724982) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272265) (lf 828740400788733966) (lf 15101272265) (lf 15101272265)) (lf 14093884496544902529118)) (node (node (lf 972878685320429716) (lf 131951059927056) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1581121) (lf 1144027563506466894) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 140753461575790) (lf 1990819) (lf 1990819)) (lf 3260711)) (node (node (lf 10847144912192706764834) (lf 7084324435803647606824) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 128107132035269) (lf 114358336192520) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 855777391849996330) (lf 15906726059) (lf 15906726059)) (lf 3162467))) (node (node (node (lf 7305658333200028598407) (lf 11544059948) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176328683662) (lf 112162668904506) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 696403) (lf 114360349671436) (lf 696403) (lf 696403)) (lf 66528306159701)) (node (node (lf 9731956873) (lf 1144024269602144328) (lf 9731956873) (lf 9731956873)) (node (lf 105565532897448) (lf 864793391090106426) (lf 105565532897448) (lf 105565532897448)) (node (lf 2056403) (lf 6272631656766815633428) (lf 2056403) (lf 2056403)) (lf 17248952545)) (node (node (lf 10738679956) (lf 7084306415907579953182) (lf 10738679956) (lf 10738679956)) (node (lf 581699) (lf 122606552645644) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 801730897652367396) (lf 15638241445) (lf 15638241445)) (lf 3178809)) (node (node (lf 31338833174537) (lf 8264979106917989695528) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772262603) (lf 7231862342004387381256) (lf 15772262603) (lf 15772262603)) (node (lf 16175177957) (lf 1071971071932874794) (lf 16175177957) (lf 16175177957)) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994520700901422022666) (lf 116559775957036) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 114362968260804) (lf 8560117987306438590472) (lf 114362968260804) (lf 114362968260804)) (node (lf 140203907735783) (lf 114362363183164) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1138699) (lf 13691543628) (lf 1138699) (lf 1138699)) (node (lf 63225878437907) (lf 13422755912) (lf 63225878437907) (lf 63225878437907)) (node (lf 679959) (lf 17180360716) (lf 679959) (lf 679959)) (lf 66528306077753)) (node (node (lf 1220741) (lf 6346391609265000529936) (lf 1220741) (lf 1220741)) (node (lf 35738356244535) (lf 900825486644019264) (lf 35738356244535) (lf 35738356244535)) (node (lf 193520556818524) (lf 855777398426681386) (lf 193520556818524) (lf 193520556818524)) (lf 3244301)) (node (node (lf 1319057) (lf 123155906297886) (lf 1319057) (lf 1319057)) (node (lf 8412670172896167502018) (lf 1062972118612672548) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15503777959) (lf 140751448342564) (lf 15503777959) (lf 15503777959)) (lf 3424585))) (node (node (node (lf 872488965) (lf 878301992559493136) (lf 872488965) (lf 872488965)) (node (lf 33538124898317) (lf 900814491527741484) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092566125265038) (lf 1071971069651173384) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 202317723713640) (lf 140753326932028) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 9887797121270329483268) (lf 864791194952532022) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 65424767508519) (lf 131956428636256) (lf 65424767508519) (lf 65424767508519)) (node (lf 1630359) (lf 114359947870222) (lf 1630359) (lf 1630359)) (lf 17114816747)) (node (node (lf 10805764245) (lf 7600833256674315042832) (lf 10805764245) (lf 10805764245)) (node (lf 12953575583) (lf 1144019866925072448) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 17181179964) (lf 1925349) (lf 1925349)) (lf 3473695)) (node (node (lf 10773348923201055662114) (lf 7822284265248361283614) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 57729259987013) (lf 14161674300) (lf 57729259987013) (lf 57729259987013)) (node (lf 1049465172316979368) (lf 1071947978161750054) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3424599))) (node (node (node (lf 882795696851320965) (lf 954870333990141982) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1958059) (lf 102266795671606) (lf 1958059) (lf 1958059)) (node (lf 123709085556881) (lf 17181179916) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419314385) (lf 140753461969006) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 113810124955787) (lf 954870336271843392) (lf 113810124955787) (lf 113810124955787)) (node (lf 9076626847213796245654) (lf 8265069186607118663734) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007709) (lf 114358739238926) (lf 1007709) (lf 1007709)) (lf 115457101795695841518534718)) (node (node (lf 1269787) (lf 9371765723749927010320) (lf 1269787) (lf 1269787)) (node (lf 175926223028280) (lf 1144037459111116896) (lf 175926223028280) (lf 175926223028280)) (node (lf 7315726437) (lf 7010510435711887654948) (lf 7315726437) (lf 7315726437)) (lf 3195179)) (node (node (lf 12282306727) (lf 105564391079976) (lf 12282306727) (lf 12282306727)) (node (lf 128107668971721) (lf 666607515668217864) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129722712141) (lf 1062942977796046890) (lf 62129722712141) (lf 62129722712141)) (lf 3178857))) (node (node (node (lf 79791760605864921497911300) (lf 878304193461829676) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1974445) (lf 131953878499386) (lf 1974445) (lf 1974445)) (node (lf 1728659) (lf 114360618139660) (lf 1728659) (lf 1728659)) (lf 1675405039932047444)) (node (node (lf 14026940553) (lf 1008918479804039244) (lf 14026940553) (lf 14026940553)) (node (lf 33539064487979) (lf 7822338323837052616762) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056347) (lf 1044916484390223892) (lf 2056347) (lf 2056347)) (lf 3187075)) (node (node (lf 1310868) (lf 8264898036627138740254) (lf 1310868) (lf 1310868)) (node (lf 1613893) (lf 14161674252) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 936849888569131044) (lf 16443547845) (lf 16443547845)) (lf 3277117)) (node (node (lf 57728185999397) (lf 7600923341861002149928) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772246155) (lf 6272640657369000624136) (lf 15772246155) (lf 15772246155)) (node (lf 132507057627309) (lf 882803388063383602) (lf 132507057627309) (lf 132507057627309)) (lf 3441009)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 10994736881380117200906) (lf 139649520484396) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1695823) (lf 1044909887320457224) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 1098986069003108412) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403045515) (lf 14228414548) (lf 10403045515) (lf 10403045515)) (node (lf 102816619585683) (lf 131955086458956) (lf 102816619585683) (lf 102816619585683)) (node (lf 974871) (lf 140750642249740) (lf 974871) (lf 974871)) (lf 13872496543862660726840)) (node (node (lf 1237015) (lf 9371657637358869921808) (lf 1237015) (lf 1237015)) (node (lf 69823350956087) (lf 8265060184905422045248) (lf 69823350956087) (lf 69823350956087)) (node (lf 1153045214564909264) (lf 97867272781874) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3211535)) (node (node (lf 15100813457) (lf 6863008537417445982238) (lf 15100813457) (lf 15100813457)) (node (lf 8412670172895966150788) (lf 950357389318963242) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642281) (lf 6567806593440074252326) (lf 66528037642281) (lf 66528037642281)) (lf 3490125))) (node (node (node (lf 1409392645) (lf 1080971122617221136) (lf 1409392645) (lf 1409392645)) (node (lf 59927477723173) (lf 8855355984270085161004) (lf 59927477723173) (lf 59927477723173)) (node (lf 132505178595533) (lf 738668406630367244) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194349) (lf 8560172060188781084734) (lf 16175194349) (lf 16175194349))) (node (node (lf 43432789811215) (lf 927841584031490102) (lf 43432789811215) (lf 43432789811215)) (node (lf 93696104730989123407757334) (lf 139654083887216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385289) (lf 738668408241160206) (lf 5973385289) (lf 5973385289)) (lf 17249034477)) (node (node (lf 12416458901) (lf 100065222246416) (lf 12416458901) (lf 12416458901)) (node (lf 140200551866551) (lf 1144024264971583560) (lf 140200551866551) (lf 140200551866551)) (node (lf 1925351) (lf 114362363936836) (lf 1925351) (lf 1925351)) (lf 3195173)) (node (node (lf 125905692598437) (lf 9371810767442782191646) (lf 125905692598437) (lf 125905692598437)) (node (lf 12101532535098123534404) (lf 17181696060) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7449976939) (lf 8560145025396877279270) (lf 7449976939) (lf 7449976939)) (lf 3318163))) (node (node (node (lf 2617368583) (lf 1144021518340046878) (lf 2617368583) (lf 2617368583)) (node (lf 1564815) (lf 113261912113206) (lf 1564815) (lf 1564815)) (node (lf 132505178546321) (lf 855774093314916364) (lf 132505178546321) (lf 132505178546321)) (lf 1990771)) (node (node (lf 13892706439) (lf 918844288233209928) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023607) (lf 1008906380142968886) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007691) (lf 140747018305550) (lf 1007691) (lf 1007691)) (lf 9445881521099734106334)) (node (node (lf 1269907) (lf 8265006115321614434320) (lf 1269907) (lf 1269907)) (node (lf 12953575585) (lf 116007604027400) (lf 12953575585) (lf 12953575585)) (node (lf 7315693637) (lf 6567806592340562624548) (lf 7315693637) (lf 7315693637)) (lf 3326251)) (node (node (lf 12282290311) (lf 116559507521576) (lf 12282290311) (lf 12282290311)) (node (lf 8560226109437932765320) (lf 87970057519112) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429734148749317144620) (lf 936853187506716714) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3391851))) (node (node (node (lf 11342520455) (lf 927836092177694764) (lf 11342520455) (lf 11342520455)) (node (lf 1581201) (lf 112163071557696) (lf 1581201) (lf 1581201)) (node (lf 102762089264516544363790356) (lf 140748897206284) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2023543)) (node (node (lf 3422724115) (lf 1008922875703066708) (lf 3422724115) (lf 3422724115)) (node (lf 102816351084699) (lf 927843785873408058) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820749) (lf 765702107344224292) (lf 6241820749) (lf 6241820749)) (lf 3260675)) (node (node (lf 10551960982613777399822) (lf 6715389548831227346974) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681079912863791333380) (lf 950352989393338382) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 114360215633956) (lf 7449944167) (lf 7449944167)) (lf 3440961)) (node (node (lf 12416524455) (lf 7527172394363048755240) (lf 12416524455) (lf 12416524455)) (node (lf 51132458639373) (lf 936839991085285384) (lf 51132458639373) (lf 51132458639373)) (node (lf 8855504637150434525356) (lf 8560145031993947045938) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3178869)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 102815948431499) (lf 819749698234925100) (lf 102815948431499) (lf 102815948431499)) (node (lf 12322920488879339913230) (lf 140746615652360) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 17114718439) (lf 130855843250236) (lf 17114718439) (lf 17114718439))) (node (node (lf 24740152582155) (lf 16107724912) (lf 24740152582155) (lf 24740152582155)) (node (lf 1089971177395601554) (lf 123159127523406) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777863) (lf 134154378182668) (lf 1777863) (lf 1777863)) (lf 8523833451)) (node (node (lf 1237139) (lf 7822176171160722800656) (lf 1237139) (lf 1237139)) (node (lf 69823216705567) (lf 7822347334334842257472) (lf 69823216705567) (lf 69823216705567)) (node (lf 843877) (lf 114361558630456) (lf 843877) (lf 843877)) (lf 3522833)) (node (node (lf 352291) (lf 7527109338470707314718) (lf 352291) (lf 352291)) (node (lf 13893181639) (lf 950363986388828202) (lf 13893181639) (lf 13893181639)) (node (lf 108807456308923179341512744) (lf 7010564480006927826982) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440975))) (node (node (node (lf 4630683653) (lf 878296495940796446) (lf 4630683653) (lf 4630683653)) (node (lf 11611234469) (lf 927836089292013612) (lf 11611234469) (lf 11611234469)) (node (lf 114912858284177) (lf 1062927584632881164) (lf 114912858284177) (lf 114912858284177)) (node (lf 17248952559) (lf 140751448555582) (lf 17248952559) (lf 17248952559))) (node (node (lf 9961593089371192508422) (lf 1144021519950659638) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 135802102669491) (lf 8264979114614571089974) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901705) (lf 936839991487938574) (lf 8120901705) (lf 8120901705)) (lf 17181917420)) (node (node (lf 12416458889) (lf 112159850332176) (lf 12416458889) (lf 12416458889)) (node (lf 17114325175) (lf 8265096221399022469198) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 134154378543220) (lf 1990891) (lf 1990891)) (lf 3326245)) (node (node (lf 1026913085091496068) (lf 1008893186003435550) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 114912455614661) (lf 17181696208) (lf 114912455614661) (lf 114912455614661)) (node (lf 109412288176133265261412394) (lf 801734196187250730) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3473761))) (node (node (node (lf 11208302727) (lf 1008913530189774888) (lf 11208302727) (lf 11208302727)) (node (lf 16040419495) (lf 12214796342) (lf 16040419495) (lf 16040419495)) (node (lf 8855378520966094717072) (lf 1062939679260966924) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16443662515)) (node (node (lf 9346855575561) (lf 1008916280780783688) (lf 9346855575561) (lf 9346855575561)) (node (lf 1405189058262908968) (lf 7379562422871689527354) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1827019) (lf 1062963870799069198) (lf 1827019) (lf 1827019)) (lf 9408965512754617893054)) (node (node (lf 12550660251) (lf 8855391997673941401616) (lf 12550660251) (lf 12550660251)) (node (lf 141300197695649) (lf 114358336872456) (lf 141300197695649) (lf 141300197695649)) (node (lf 6778560549) (lf 8560054952304818077732) (lf 6778560549) (lf 6778560549)) (lf 3227955)) (node (node (lf 1384489) (lf 139649252048936) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 6272631650169745866760) (lf 1663051) (lf 1663051)) (node (lf 132507057873101) (lf 936856486041649194) (lf 132507057873101) (lf 132507057873101)) (lf 3309933))) (node (node (node (lf 110510650499205) (lf 12215148598) (lf 110510650499205) (lf 110510650499205)) (node (lf 11611218065) (lf 131954281152576) (lf 11611218065) (lf 11611218065)) (node (lf 134704470204565) (lf 114361557778444) (lf 134704470204565) (lf 134704470204565)) (lf 17114783987)) (node (node (lf 7748434236364146507923) (lf 1144030866671910996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998078618) (lf 9371900854828492554298) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778271) (lf 1044925284241702948) (lf 778271) (lf 778271)) (lf 3514795)) (node (node (lf 8191210140627843104918) (lf 774706005379743774) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840344261) (lf 116009886548010) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912794663) (lf 1098968476816998436) (lf 6912794663) (lf 6912794663)) (lf 3178821)) (node (node (lf 15637749925) (lf 8265096200508301541416) (lf 15637749925) (lf 15637749925)) (node (lf 12249124496039062568972) (lf 936842190108573704) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 69826438324303) (lf 140749836877880) (lf 69826438324303) (lf 69826438324303)) (lf 3375481))))) (node (node (node (node (node (lf 90119) (lf 3506553) (lf 90119) (lf 90119)) (node (lf 15637881001) (lf 102266124582956) (lf 15637881001) (lf 15637881001)) (node (lf 130305886871749) (lf 1153019370268934152) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203907735787) (lf 1044939574134423612) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 110512261177481) (lf 13087801408) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174817425) (lf 116561655005256) (lf 16174817425) (lf 16174817425)) (node (lf 729159) (lf 129749620326412) (lf 729159) (lf 729159)) (lf 1144050111280365750)) (node (node (lf 1220755) (lf 131954482544752) (lf 1220755) (lf 1220755)) (node (lf 173727132655674) (lf 7527172407557188288576) (lf 173727132655674) (lf 173727132655674)) (node (lf 1843297) (lf 1044926383753330726) (lf 1843297) (lf 1843297)) (lf 3326217)) (node (node (lf 12953329823) (lf 109961766567966) (lf 12953329823) (lf 12953329823)) (node (lf 117111747289221) (lf 116012436717604) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 936856485638996004) (lf 16577847527) (lf 16577847527)) (lf 3342661))) (node (node (node (lf 1597587) (lf 9663963152) (lf 1597587) (lf 1597587)) (node (lf 33538124898341) (lf 7527172396562072010796) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092566125297862) (lf 1153029265873731592) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946281) (lf 140753058463804) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887797105876965343236) (lf 17046683715) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339772796967) (lf 131955623329876) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728663) (lf 801728704132038670) (lf 1728663) (lf 1728663)) (lf 2056427)) (node (node (lf 10671546503) (lf 6862963493724590800912) (lf 10671546503) (lf 10671546503)) (node (lf 12953575607) (lf 1008911877701107776) (lf 12953575607) (lf 12953575607)) (node (lf 942187) (lf 13959954492) (lf 942187) (lf 942187)) (lf 3359007)) (node (node (lf 1466531) (lf 7379562407478526738462) (lf 1466531) (lf 1466531)) (node (lf 15503777927) (lf 1071972721200316458) (lf 15503777927) (lf 15503777927)) (node (lf 1080992019110461640) (lf 114360349851686) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391829))) (node (node (node (lf 11074183301) (lf 878304192522305566) (lf 11074183301) (lf 11074183301)) (node (lf 1400999) (lf 1080958476622889004) (lf 1400999) (lf 1400999)) (node (lf 132505178579145) (lf 13959954444) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347153) (lf 1071984268622545000) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10671497359) (lf 107214866939962) (lf 10671497359) (lf 10671497359)) (node (lf 7010591510958326464662) (lf 8265042165009354391606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843417) (lf 936849887092736014) (lf 1843417) (lf 1843417)) (lf 14093884496544902398014)) (node (node (lf 972878684649324680) (lf 9664659472) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 35738356260921) (lf 8855446078252865290324) (lf 35738356260921) (lf 35738356260921)) (node (lf 1597603) (lf 6272640672762163413028) (lf 1597603) (lf 1597603)) (lf 3309863)) (node (node (lf 10847144904496058220550) (lf 774711502937882664) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912455598217) (lf 140746615259144) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943787) (lf 882798990016872490) (lf 16040943787) (lf 16040943787)) (lf 3195235))) (node (node (node (lf 1122313) (lf 13087637548) (lf 1122313) (lf 1122313)) (node (lf 1417385) (lf 113262180548666) (lf 1417385) (lf 1417385)) (node (lf 1745107) (lf 801734195516096524) (lf 1745107) (lf 1745107)) (lf 66528306045013)) (node (node (lf 114908697059465) (lf 954875282128011340) (lf 114908697059465) (lf 114908697059465)) (node (lf 1531963) (lf 9371810782835944980538) (lf 1531963) (lf 1531963)) (node (lf 1728667) (lf 738671706776043540) (lf 1728667) (lf 1728667)) (lf 17248952513)) (node (node (lf 10738679956) (lf 7379454321087469649950) (lf 10738679956) (lf 10738679956)) (node (lf 1614019) (lf 116009885581324) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 7010564478907416199204) (lf 16443613413) (lf 16443613413)) (lf 3277113)) (node (node (lf 57728185999399) (lf 9371783751342576058408) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758980235) (lf 936838891573641224) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823949) (lf 140751448391722) (lf 132507057823949) (lf 132507057823949)) (lf 3342703)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 10994736881380184383522) (lf 123156845821996) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 129756332400842) (lf 855758700152324104) (lf 129756332400842) (lf 129756332400842)) (node (lf 132507192058063) (lf 1044942872669356092) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1006739467) (lf 13691805772) (lf 1006739467) (lf 1006739467)) (node (lf 11289920815357227327522) (lf 139651399532616) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 778263) (lf 114361960480780) (lf 778263) (lf 778263)) (lf 13872496543863466164312)) (node (node (lf 1745045) (lf 86871082516496) (lf 1745045) (lf 1745045)) (node (lf 35738356244511) (lf 9371846814931498893376) (lf 35738356244511) (lf 35738356244511)) (node (lf 193520556818520) (lf 114360619106346) (lf 193520556818520) (lf 193520556818520)) (lf 3293453)) (node (node (lf 1581217) (lf 131951999451166) (lf 1581217) (lf 1581217)) (node (lf 7822338331541218279556) (lf 950352991003951142) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266164902) (lf 8707908128071660404772) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457353))) (node (node (node (lf 1409359877) (lf 900827137522073616) (lf 1409359877) (lf 1409359877)) (node (lf 59927477723179) (lf 9371846803936382615596) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092016033906830) (lf 1098992667415445512) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 202317723697256) (lf 140753461166140) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 1171471) (lf 878307492667850806) (lf 1171471) (lf 1171471)) (node (lf 34638307680295) (lf 15033368672) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023575) (lf 1044923084010487822) (lf 2023575) (lf 2023575)) (lf 17114816699)) (node (node (lf 12416376981) (lf 8855211853688846254096) (lf 12416376981) (lf 12416376981)) (node (lf 17114341567) (lf 927851482454802504) (lf 17114341567) (lf 17114341567)) (node (lf 1990885) (lf 114361961283646) (lf 1990885) (lf 1990885)) (lf 3490079)) (node (node (lf 88255274378863047984037892) (lf 8265006123018195828766) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259986953) (lf 14966980668) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110232232) (lf 1098969576328626214) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3490135))) (node (node (node (lf 1105927) (lf 1008913529518686238) (lf 1105927) (lf 1105927)) (node (lf 1564839) (lf 105565330604086) (lf 1564839) (lf 1564839)) (node (lf 132505178579089) (lf 765702099425329164) (lf 132505178579089) (lf 132505178579089)) (node (lf 17248952553) (lf 140753864622196) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892706443) (lf 1008913531800387648) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651826838) (lf 927841586850152502) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761883) (lf 1044913185855340558) (lf 761883) (lf 761883)) (lf 141304358985975)) (node (node (lf 3959676955) (lf 7084387473004291375120) (lf 3959676955) (lf 3959676955)) (node (lf 175926223011896) (lf 1004392885984198664) (lf 175926223011896) (lf 175926223011896)) (node (lf 7852597349) (lf 936839992964333604) (lf 7852597349) (lf 7852597349)) (lf 3244331)) (node (node (lf 11342766215) (lf 109962437656616) (lf 11342766215) (lf 11342766215)) (node (lf 128107132035209) (lf 936830095480487944) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129722662957) (lf 1071950177185005610) (lf 62129722662957) (lf 62129722662957)) (lf 3211625))) (node (node (node (lf 9740205152082650513412) (lf 900827139401121836) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1581225) (lf 12483231802) (lf 1581225) (lf 1581225)) (node (lf 1744981) (lf 1044928579017981964) (lf 1744981) (lf 1744981)) (lf 16443662549)) (node (node (lf 14027071633) (lf 1080976073842098252) (lf 14027071633) (lf 14027071633)) (node (lf 67624059232299) (lf 8265060181606887161914) (lf 67624059232299) (lf 67624059232299)) (node (lf 1126021966727823514) (lf 1062930883168141332) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3195139)) (node (node (lf 1302559) (lf 8855193846986918133790) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 14966980620) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 8560118002699601379364) (lf 16443547813) (lf 16443547813)) (lf 3350935)) (node (node (lf 57727112224777) (lf 8855301938875533361192) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634004080183119200394) (lf 6789149491433807593480) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676941) (lf 1044932977064640562) (lf 15906676941) (lf 15906676941)) (lf 3457393)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 12550774955) (lf 7527091331768779194412) (lf 12550774955) (lf 12550774955)) (node (lf 12322920488879339946054) (lf 1062924286098374664) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 140203773485263) (lf 140750642249788) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11476885643) (lf 15033720928) (lf 11476885643) (lf 11476885643)) (node (lf 133603213631667) (lf 13691191372) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038938879508502) (lf 127557308317708) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 13872496542763149099064)) (node (node (lf 2080563219) (lf 92368640737296) (lf 2080563219) (lf 2080563219)) (node (lf 69823350956063) (lf 8855355995265201438784) (lf 69823350956063) (lf 69823350956063)) (node (lf 1013431976446263456) (lf 855781796473192498) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3244303)) (node (node (lf 15101075617) (lf 7084369466302363254814) (lf 15101075617) (lf 15101075617)) (node (lf 1630279) (lf 950360687853895722) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 765703200144965670) (lf 62129453998121) (lf 62129453998121)) (lf 3539277))) (node (node (node (lf 2483134469) (lf 107212048367632) (lf 2483134469) (lf 2483134469)) (node (lf 59926403915789) (lf 918828890037256236) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858316945) (lf 765690004797243404) (lf 114912858316945) (lf 114912858316945)) (node (lf 141303419363561) (lf 1044949475510779966) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 43432789794827) (lf 954870335600754742) (lf 43432789794827) (lf 43432789794827)) (node (lf 105015777091763) (lf 17046683768) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901717) (lf 936838891976294414) (lf 8120901717) (lf 8120901717)) (lf 17248985325)) (node (node (lf 14563942549) (lf 102264245534736) (lf 14563942549) (lf 14563942549)) (node (lf 12819325087) (lf 1008918474770874444) (lf 12819325087) (lf 12819325087)) (node (lf 1990887) (lf 127557308776552) (lf 1990887) (lf 1990887)) (lf 3227941)) (node (node (lf 774711505958748292) (lf 8855337962174994251806) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12101460469257547055112) (lf 114361960652862) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7315742795) (lf 1044949473900167206) (lf 7315742795) (lf 7315742795)) (lf 3375457))) (node (node (node (lf 4765048839) (lf 900827139132686376) (lf 4765048839) (lf 4765048839)) (node (lf 1958079) (lf 116560447045686) (lf 1958079) (lf 1958079)) (node (lf 132506252353681) (lf 882795691481792524) (lf 132506252353681) (lf 132506252353681)) (lf 8255348851)) (node (node (lf 13892837519) (lf 954873085252239432) (lf 13892837519) (lf 13892837519)) (node (lf 66524279136297) (lf 9371954895824997842998) (lf 66524279136297) (lf 66524279136297)) (node (lf 614427) (lf 936853185627668494) (lf 614427) (lf 614427)) (lf 9445881521099733975230)) (node (node (lf 1269899) (lf 9371810759746200797200) (lf 1269899) (lf 1269899)) (node (lf 17248559295) (lf 122604673794056) (lf 17248559295) (lf 17248559295)) (node (lf 7315693605) (lf 765702100633337892) (lf 7315693605) (lf 7315693605)) (lf 3391789)) (node (node (lf 15503646887) (lf 123156577386536) (lf 15503646887) (lf 15503646887)) (node (lf 8560262138234951729288) (lf 114359947821064) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 110016382146554406048989228) (lf 8560145027595900534826) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3178861))) (node (node (node (lf 13490004103) (lf 1080958479508570156) (lf 13490004103) (lf 13490004103)) (node (lf 1974465) (lf 113262583201856) (lf 1974465) (lf 1974465)) (node (lf 102762974726248130400632852) (lf 97860561813516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523817079)) (node (node (lf 12013707411) (lf 1008922877850550356) (lf 12013707411) (lf 12013707411)) (node (lf 138001260109995) (lf 9371873833230728282170) (lf 138001260109995) (lf 138001260109995)) (node (lf 794719) (lf 828752502127525924) (lf 794719) (lf 794719)) (lf 3285391)) (node (node (lf 10551960982613777367054) (lf 7379472335485979164702) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115941660810297348) (lf 116008006680590) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 1044925280483246116) (lf 7047274567) (lf 7047274567)) (lf 3506497)) (node (node (lf 15637749927) (lf 7600959370658021179432) (lf 15637749927) (lf 15637749927)) (node (lf 59928551661581) (lf 8560036922513145774088) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 1153025970157371442) (lf 1957999) (lf 1957999)) (lf 3195253)))) (node (node (node (node (lf 1597575) (lf 878288798419763216) (lf 1597575) (lf 1597575)) (node (lf 12550758539) (lf 9371765739143089799212) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644899552838074382) (lf 936853185225015304) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911055) (lf 17181573180) (lf 16040911055) (lf 16040911055))) (node (node (lf 42332338626571) (lf 1335416) (lf 42332338626571) (lf 42332338626571)) (node (lf 1089973376418857106) (lf 131955220676686) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2023641) (lf 17181573132) (lf 2023641) (lf 2023641)) (lf 8523833403)) (node (node (lf 1302679) (lf 8264898028930557345808) (lf 1302679) (lf 1302679)) (node (lf 69823216672799) (lf 927847084408291392) (lf 69823216672799) (lf 69823216672799)) (node (lf 876645) (lf 1044936279357980728) (lf 876645) (lf 876645)) (lf 3178773)) (node (node (lf 417827) (lf 7822257243650597011486) (lf 417827) (lf 417827)) (node (lf 15503794375) (lf 950367284923760682) (lf 15503794375) (lf 15503794375)) (node (lf 108807751456828358694338600) (lf 828753594928267302) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3457359))) (node (node (node (lf 4630814725) (lf 10940039198) (lf 4630814725) (lf 4630814725)) (node (lf 15906218155) (lf 8265096202707324796972) (lf 15906218155) (lf 15906218155)) (node (lf 132506252353743) (lf 81367887151116) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194321) (lf 1044949475913433156) (lf 16175194321) (lf 16175194321))) (node (node (lf 87420906365067) (lf 878307492936286266) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015777091751) (lf 9371783759039157452854) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272277) (lf 765690006005432334) (lf 15101272277) (lf 15101272277)) (lf 16779215084)) (node (node (lf 14564139169) (lf 113259361976336) (lf 14564139169) (lf 14564139169)) (node (lf 140200551833759) (lf 954876378753957966) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925315) (lf 17181573280) (lf 1925315) (lf 1925315)) (lf 3162407)) (node (node (lf 1026915284114751620) (lf 9371954882630858309662) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147973) (lf 140753462091886) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 8560090984400371990570) (lf 16040960235) (lf 16040960235)) (lf 3490145))) (node (node (node (lf 13355786375) (lf 1080971124227833896) (lf 13355786375) (lf 13355786375)) (node (lf 12819193999) (lf 139650191573046) (lf 12819193999) (lf 12819193999)) (node (lf 8855446076609906966672) (lf 1071946878649925644) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16846315699)) (node (node (lf 149534722342924) (lf 1080973874818842696) (lf 149534722342924) (lf 149534722342924)) (node (lf 12953526455) (lf 7600923351756606799930) (lf 12953526455) (lf 12953526455)) (node (lf 2056415) (lf 1071971070053826574) (lf 2056415) (lf 2056415)) (lf 17249067249)) (node (node (lf 12550627475) (lf 1008885489422041104) (lf 12550627475) (lf 12550627475)) (node (lf 17248559265) (lf 122609506254856) (lf 17248559265) (lf 17248559265)) (node (lf 15906709733) (lf 8707628904894762926116) (lf 15906709733) (lf 15906709733)) (lf 3277107)) (node (node (lf 31338833174565) (lf 6863008542915004121128) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302231115) (lf 6789140484234552836104) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873069) (lf 1153029268155433002) (lf 132507057873069) (lf 132507057873069)) (lf 3342701))) (node (node (node (lf 11342520453) (lf 13087719478) (lf 11342520453) (lf 11342520453)) (node (lf 16174653609) (lf 12885884992) (lf 16174653609) (lf 16174653609)) (node (lf 1098997070630109380) (lf 104457765879820) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 16577880247)) (node (node (lf 1220629) (lf 1080987068958376032) (lf 1220629) (lf 1220629)) (node (lf 1126004372998013082) (lf 1008908579166224442) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843423) (lf 1062939682751217700) (lf 1843423) (lf 1843423)) (lf 3178761)) (node (node (lf 8191210140627843104910) (lf 9371720695450234617886) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 112713432342661) (lf 1004393987374891044) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 140748494700580) (lf 16040927463) (lf 16040927463)) (lf 3195205)) (node (node (lf 101716168319113) (lf 9371900844932887904296) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249124504285601153036) (lf 8560054936911655288840) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 69826438291535) (lf 1044949475108126776) (lf 69826438291535) (lf 69826438291535)) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p25914 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b9c614858503461ccc0db8be7006e066417881b3035614842a585570ab615740ee828f052630ac6178c25054603d40ed8bcf001e3a242f685a89dcf1ccc0db8be7006e3b960cc855303653b8e0248e8882c305840af802886470c8c17c4ee185d6304a385c80d0e153b6e3a786ed1d413b662dd8c2c9d9f066c153828e8ddf1bbc0064ebb83360aa40e281c30af60154616826117953ae63fd87da9d570d8c2ac847106f139560d08e549d53101c277475990161d62752c4e9081d06f60d0856503793a160d081bc96bb0d9c1ca47f98fca1fe25acc56f037306840dc4a3383423aaa505c1a11d491fd607b8ebe8f8b202c39f46fb8342012c2b881bc8def15fc2d446f187e202aa376c6f30e8516ce2dc820e876317042e184ee860f0e9c01441bf834215bc32e81bf00260a72155c741042720343a641b7855607cc1098eb5184a06840dc8ebb036d0c161238bfc8557304c1d88c1f055630bc2b7821303420c1417382e91d523012182c21317ea0ec460f830517fa3ae460583470552066c126824b185a2f2c2bd805503961cfc3768769060d0c161098eb918160ec460f834717ea066c1758bc5012208b4182820d1daa1da21d8c2ab185e0ec42d9466d834206fa2d9cc2b0ade084c0d081bf00962f14612841307ee282c1188eda8b37192461843b1855630bc1d6c6b718610aae5fa819b1d9e2f3c1098eb9181606843318ed90552307c60982ab185207f42b28eb5037630940158471178a28cc3228c3106ae0a2406d824904ae2ff461685bb045a02440528211055b3b5438442ab84263ae460581e70af21a342a78ecf179e1bc42cf83ab1d0a19b43fa86ed0e7e084c75c8c0b0d1a153c7678bcf03ce15e4378859f07563a1433687f90dee1e0c2cd82ad05560aa43318b5d16b22d6c7708657184a0d8c01e83b1075a0de424b87ad0df61e7440b84850b6628342e88c2a8caf0d9c0258571072116ce3f087c50c4a15e42a7819b16ba15ac2fa85b30b7e17142948c2d17fa195c75086c70c0a0f7c20c4ee19d9e2f3c1f88ee1184a0d8c01e83789dc33b3c5ad8367009615c41c98edd8986120a742c46f08e230943fbc367009615c41c946f184263ae4605868d0a9e3b3c5e781a10f9e1bc43fb866d08e230940258e849db709245fe4ed997ea066c7678bcf04263ae46058ed903ba07f4614854f0d1a15e476e846f08e230941b3804b0ae20e4c1d5859f1db61f3276ecbf51db207f41098eb903ba2fd4614857918161a340cd8edb0a9e1fd43364ed99d9e2f3c1098eb918163ad4612855908e23b64614868d1dba19b276fc19b03893b760f3857903361fd476dc6ed0e7e071276cc2131daf06842b281b894672f146128b5b1856104c1fb8239090a28ca76ac80b0e953b3e10981a1008e3b3c615856b037d3b4e3a08ed1901a1d6a767cbc50b96011c1098eb9034206fc2b285710ade309420983f7185e302c614868d152d3b0661283f70826282a109c1a1048608f46158c13178a2ff47608213184a15c413381bc9d9b0f9c2074ecb89920f62764ce8102d53b1e2ec80ab0fba1c3e3da870e9d8b13042414ec38e1a3a9e3fd878084272f1401c824318560fdc2aa8363182608f45fe8ec1012216e40ce82250342099c0de852f0ade30bc2ec87d70fb61bb4379874b0f02084c1bc82e705da11c46028ea7179d3b0604885b9033a08940d080130056012c0238c25179e0d8c2aa83f701561c2438686ed0de61d2c3c0821306f20b9c1768471180a30bc75fc65d053d3ae60fc81a11d6a309475c81b91d77011c5e78bc50056004c1b181a10a5e152c2b2856b0ade30a46158c2f07ee11c41bc877d0f021bb4379873f0f8a1c3475d8bfd1d7b024411880aa9d7709341258247185a2f2c5fa85b50aea01540cd852903961964151829d18093ae60fc8eb7834206da75ac1a1009615c40dd4eb38fb63ac63fd87369d5f155c01d81b29d5b172404c82229d5715bc754c65d053e004c0df4ea781ee0a7a752c2990536004c29781be9d4712fc28b4ea1833a01540e3471b8e363a7e40987269d3b125c39588030f593a6e32e86729d33069c0aa8159053d3a5e0298579038d271e4e3859714593a5604c84ee9d2719dc34a8e91869a26de40088030ee925be4b78967137216544db4e8f900a1e3e3f8878e938313fc26284530a2d25c600f800f0ada0e4a061c0c31d1925be4e089710b2625ba4e0c5970b3227022d8c64d0b5f16c429585ae9d1b054c0bd4e738a0239ca745c19b033206746a346b187920efc25843db8d661ac42a443d587b612741ea4e8986ce11f42b683949d0f0684742c571037d3a0e26481469d0305540ab80289cff13240a44e7d8f7239ee40787a68f430fac21746fd8dfa1e82247c495091e1b1a73cc501073a0f8c21884289cef1aa473ac21705fd39ce1ce842c9ce31abc36c451589fe111428a4e6f8d521afa736c3e3081539ae27e814f0d3e05d417dc6c702971cbc3e0881a8283052c250814085f30bec27682f882b704940ad81809cd317842f785489ccf178c2f885489ccb05740be4e6381120f5a730c8a1113e152272fc3131cad3976087818d0286051404182e49cb713dc25984f10a1539660a9817c9caf046c0b94e55808e06fa729c19d05d6083a62bc0f705392f960cc81ae97872f9401b803117852f9662b802d17c9) (q (ReplayFast.packedGroup 6 0xd4415182e482070bdc609824917fa06dc5f3822704922ff40db851f17cd03ee154857b0205013e07d804f17f903ee12480fa809f03ec0278c131dfe06b2182c09709dd06b60db8be7049e09540d68bf483b7095c76c81b717ce066412a81da809f03ec0278c0b036e2f9c0ef82f7849e2fd207dcf0101f507161238ec117f903ee37980fb038a013c6058a0913860b6450940fb860a0b9c0db8be70332077407d8bfd0eda2fd417b83c88edb077407d8bfd060a0b9c0db8be7033207dc614855304a630b42dd8eed041d0c1618286f397ae0d7c618430598263bfc0278c0b183e0d1c0e28a2105d62ff418281dd01f71bcc399880b0e7e03ea182c04f1816071477f8347036e2f9c4e28a2103be0bac1828bf48e4719142af858503ee16a20edc2b9179503ee02780fb18150716112804f181606dc5f3819903b607145fe435b834e1fd20edc225009e302c0db8be703b60d6c5fa41db836e2f9c6098225033209441278bcb183e024c175820d0e96202c0ed8bc48a9716ec15c435b83be0d6c28fc255035b2f2c02a81990a3e071c28e8523035a1f7c15c451f83321cfc3a0880b101a1ccc3a681ad0a3e0ae21adc1b717ce077c1128199183e0aa46098ef705ef202c39986f285eb1f943b642b98126084214dc7250fca1ce20e2c23f18562f142ab803703661ccc405873f01f5040e0cc81df038903ee0db8be7048e09245fa8c1f03be3aea027c35b01f60ae45fa82b7183e0a6c14b82bd05760a8c0278f0105ea2ff40db8be70332040c399880b0e7e093477d4103836e2f9c5e7803b03322d6c5af810285eb06dc5f38bcf0076304c0cc8b5b16be089c77b880b0e66040e0d987230ab630a40818c2e809f304c07d82b917ea0adc60f82a3036e2f9c0cc804f05ea089411f8bfd178a3bdc40581da85eb013c609829b036e2f9c5ad8b5f0a96309417a8bfd044e2d7c5ad829b009e152c61282f517fa03ec15c8bf5056e307c60982a3036e2f9c0cc8ef710161ccc2ea87231852081c77542f5809215a417a82f70b8a3aa474485f50c921aea2a5cc1301f60ae45fa82b7183e0a8c0db8be70332157401f854b17fa089c777873310163bde39f874b1ded3bbe0db859b17cd3b060db8be7044e0664777454b81f60ae45fa82a31e0206dc5f3803f0aba0664126824b185a2f2c2bd805503961cfc40587330365013e60980fb05722fd415b8c1f05360a5415e82bb0546069c0db8be7033230ac11a854b0e66202c39f874b1dee2f145fe82f71e123b0415183671e16087c0274f0b88fa1afa784c1b717ce066407d82a3182630ac11a854b0e66202c3a582b917ea0adc60f873f1dee2ff410b829a9dcf148c0e5404f836e2f9c0cc80490052013c78581cb0ac615e4614454b836e2f9c2a58c13036e2f9c11a85570b350e562c183d28207158477340fb836e2f9c0818c2b01f608d460940fb982606dc5f38bc5006e03ec7728c2f0ab60a6c173819907291f7e76a873282070a6c3ef815902053bbe7298f0904193b960d3865d05391f7e07d8521834e197c14e4103836e2f9c5ad8b5f02060fc47548c25178a157401f85211dca1f7a3c2c7b50f093b960db8be70466304a3efc1b717ce06640558eef0e191486048808f17fa092c5e5410385360b9c0818225047e0bfc5fe8bc51dca06dc5f380370e9e1d543fd876f0e6e1f7c3918c29040e03ec0d3829d0cba14846174f078f8a1cca772c1b717ce066412b8ed9041d1c8e0db8ee517cd166e0cc81b2872b06cc39b87fb0ed60c22081c0fb034e0a74297853d0b3617d207dcf01036e2f9c07b8bcf00760a6c07d80f3004e004c173819916b62d7c6098f0d18563c1c61785670d520c243b587fb0e6e1c8c0d981030aba11bc1ca4f07836e2f9c01d81990ab63c1a786c0f7179e03cc0db8be703323abc39c87e50e4a00ec0804f09812630b412c8bca9dcf081c773435b86b630c2773c67309863b9c240429b85360ae45fa82a31e02069c0db8be703323c3414f8ebf185e156c784854b03653c260db8be703321ccc405873f1e1214dc29782070b52193c6184f0d81f603dc0b54f0b836e2f9c0cc8b5b16be0e4c3588f09985215e40f181c485373c040d381b717ce066414d82990cba03cc07b8c2f179e156c01d8f0783661ce4782c7e50e4a0402781c22917893c066098eff836e2f9c77ec23317893bee1258c2d179615ec77cc05503953bde175820f041a148c00381ca9deb099c2fa4ef3874200a2778c0910155148629b852f0b5206dc5f3855b0c4a18ec3228c2d0a4230aa1bbc36308e20dda777c7fb0e6e06ca776c74f0ff61cdc0d64ee1861e0c344c04e538b76394a379c1b717ce06640d585d5836e2f9c2a5c037178914862da85d487931d2c39f820f041a148c00381c6872b3094754839483b702440db8be7183e06640ed8ee10419076e39981b717ce00dc60f819916b62d7c3a786f30eba076c5fa81b3035614842a585570aa615740ee81df185630a46128c0b0c8a16bc2d48c13077e0f2429b853b0b020bac2588eed180a0abc1474eed857603e414e4eeb8ac60b9415d82bd02763b9e35884b10b0616b22efc4c10961076e39981b717ce00dc60f8ee71852076c2ef8c049dd318c42d545df8b0a068c0db8be7033206cc0d5854b0aae156c2ae81dd185630bc612865d06ce15242ef85a883b7) (ReplayFast.packedGroup 6 0x3d661cf84b09eaf05c426b841887f30f7c1fc4f55818e057419b8505030a05fa5e7c503067e2f3a7a9c5370b51147e340851e8c0f19c433786068bb7176c77b4f518a020e742584eb989fe111428b47819d721e023cac7c10f293d3e2b285aa8bab17541da450b89ee142a149c29306993d3624587269e971dc41a54f498d4e1a942a44f4789da1afa3c6c8030f193d162f285db0a91183636f86a30c19146627f86e50a31204e34a87fd1023204c27d88110d8d3d0e27f85188c1b140c3064f41875a1a5279fc69f09f60c6c33d86c68feb1fd479ec48b09120bea79dc6830a0617dc19e86dc9e7312ec34f831d0fe93cde16b86790d293cd62cc806906de0eea23ac46508e93c2e03480e28eeb13f4785472789fa0d343b887751026200c393880102e63cce24a86949e6316fc77b4f2f85b20d32796c5950b3228aa37cc00d0f6a1be278fc6a91e3d3b762338edc9e3f0ce478f4e5789fa0c7c72b41ad8a0606b2795c1411e53050c09182e49e3b12b40a1477b8d2a17ec78e88048e3b1dec38e479990261e62793c76d0fd13c7e2818f1e88ff119c23f41c588ce0712792c599097a01a4791c39907713c863bc834e9e3f1b7c30986d89e3b18b43f7c7f10fdd3c6e2f486b88ec31d844098f198ee20d32739c43b1ce5399627e8e649e2f0c7417dc4fb05f53c5677f86929e271414094815d03013c461f184ee8593172c35f42c7858e12bc16442fb85f605ca787c6831dd13c36087812309860512774c5030dc63ba23a5c5050e9506b619a81ac9e1705cc17bc2f706993c2627d867706221a7c363829306953c0e0428e7e9e033a040b24eff9cf61ffa061c07b00e200a205fc50502a605ec06180bf01ce1cfc0a14ec588ce3b1277ec8130ec13bee0a981689df3186477b47ab90261eac24b4ef78cfa1a042a447c98f920d323a6c4d90e993bbe33186928ef31dec3bc4d2185ca3482776c8190f3f1fc43cf4eeb8bd2113c2074ee98d461b5a773c4570a353b6637485189da71b8428c4ec1897a3aee2c9869486c313fc0c4836084430f6c110432982a60ca2284c4b90a113a8e23584ee84430cc417e82ff052e088272cc5850b552886740816886c304a419d8e58864f0c9c1b047bf8ee21ddc40987c10e4e1efc51081728e631dec3984e89889a145a3b1c8030ec5149e40985269ccb0d440b94c318d521aea145c28b05f930be3b8877710261f0439387bf02e6133c2854293852620424e2c9c50e4d30b635686ab0a911e9e23586ab0cc11cbe39787a70695120e233848288ff0dec23f4c25886e0f8c2064c0b82361cda5e7c129179d3016233847e97eb1f043df4be78b7e18c40054bcf830a39625afc57f0abe3ba25adc5f70c592886245850a8c3b186430e85488c1b184c36a46078c0e18342a447f589f61fd24e2c8130f6d149e27d852686531414194812902f91fd628587b71026149e39388110a4d030e09380c28f931efc3d3c7c10eed15ce2b987a68f171edc3b6c81310211d7e354875d8bd21af23adc7b71cb51d4608781668e9b13ec33d831f0d8d088611085488e970ccc0948e648e87075c16843499022204c3b883488e7f043408380288e6f13f4187814f02e51bce1dd85d58f4e203c3c5458d88ca12cc23b858b9cfa396a2b9c80f1029149e0b984950d8d147e2bf86d487931f0439743ad8f7e1f04403435186920bde393829390261dc2147c4ff1d4506be01f81ae841f130424041c586f612020dbc06d0e7e202c37f41b38b1a162c25841ad8d5e1a0c36b41038abe16a2027cc1f009e083c602400b8abe17d2002c103183e013c60281b717ce06640e28c2f0ab6196400582f117fa092c123824d17962fd46168055055e15ec0e5873f0e82202c40687330eb60a440028f010365002e0278c05038a30bc32c81b717ce156c0cc835117fa06b45fa825304a20bdc6168bcb012608543a787fb0e6e1d743e48293000a002c0d98529045615d46158723185106b61a88bfd009e30140e28c2f0cb206dc5f38103183e0664157828f0ebe1f943a28751075a2f2c12c8c2d0b7615ec0d643ad81260154773821486a3013c60281c5185e19640db8be70206307c0cc824b048e09345e58bf5185a0abc02a857b051e3b4c0e541c5836e2f9c1a881c50aae0eb461543518206307c0278c05036e2f9c0cc852305ee2fd41578351185a093412c8bfd17960bc402a81cb0e8220343a68ec118250d460278c050206307c10781b717ce066417b8bf50a46013c6028103183e0abc2dd8bfd04962f2c02a81cb0e8220343ad8527051d0bde12382531db22ff20e2c103183e013c60281c50ae60bdc15182af054a2fd4605825303ea30b42ba8c290ac216a413b82e485ef15cc0818c1f009e30140db8be703320bdc616824d04a609645fe8bf517960bc42bc8055012630a410a85610c761d3c3fd8743038607742d442f78a4a040c60f804f180a06dc5f381990af62fd4123825117fa2f2c1788093042a1d3c3fd875d051d083e1748c1283b711f433941b1833206c20e2c5d5036e2f9c6098efd009e30140db8be70206307c174819903661ccc405873f0e96083c0e28bfd17ea092c1578ef9179506b60e580070429040e0db8be704922ff478181030ff61d3c0ed4103820607740db8be703321d0c127825504ae2fd45e58c2d03be01542bd8c0b0396))) (q (q (ReplayFast.packedGroup 6 0x142a819c6770cf22b5a818c65d18ad40be049820ca05b133c26682faa057085c1805029873a10ec1ec502781120b840918e7e9feb05647fa420f8706044c1074ea5889617a4752875ca04b17a4736502390221eda810c5e90815407e2c9862ea03b157c360501b9cb6406672b87b69ce310d421543259ffa1b8c35186bd0ace140c0ac83251ce20bfc77485bf034a129477b901786d613ba80ac6130db5404e804850aa023184c738500f938a396a806c4af0301402e72d90098632401e0a787b71d3e3d723a6c8170e9940160a7831d0d3e1fd2801c6770d2540060ac816a9fff16842d185489e633ff435186e30d7a159c7748f310db13ff637186a30d753fee2b386729ff309741674ff780223b227fac6af05f93e7e05a8f9f0835186e3c3873c8c2f186c30b85489fe715a41c84ff18b2612f433b84fb07be0e642fd84170f3a1e7c1dc881909a21b127f7c3a909613d5e08d8f569fbb02d47ba4eff88e63bfc3474f878f3a205c7c343b98f661e3424b8695077204541698fdc9fdb1bd44034feb86da10427d4cfa902e13fa61f384109fcf2fd42854fe58242022a7f1c5e90bca0e427f0c7b30d253f7e35786dc9fbb019c0a44fdb824605227ecc39d084d3f5e09081429d2f120c240866306da3a5a7eac7b30f1a3a5a7e9c18d010a05022edc5e50bb53f4624f84af02853f3e275840e9f9b15b41c94fcb816a05d2405c39910153f2627884b306de3db27e3c04907253f1661283e3072615a42074fc38b323cda7e0c43507c63dca7dfcf910d7d39b621a8e6c9f7b0cd436e4fbb8822172c3174fb9810605027dbc49d095a051a7dac0af16b610ba7d9c3e3085d3ec62b88b5c9f5f17a42238ecc9f5b12bc0a44fab8f3e1ef27d4c49308313e9e1b683d69f4b0c647d1c14f1eb93d6e0908f5a9f4317ec20e841b09263e7e26b8170817f047c05f4f9d8b7e17d27cdc4ab085d3df635186df1ef93e6627486be9f2f1e7c40c86ca8de70dbc27a86f308e93e5630a842681a7034c746445188a2131428b4f9382a605f6094833b02f93e4627484109f1705643548f8a9eaf053c7ab418b816a062a7c7c79f0e593e367a484ee9f171af435d84ef0ace170c2fa4f89892a1a4a7c3c4171f0b13543624f8389b21b1a7c0c21f05fd395e74f876d0e9b1d3472b4f7f8dc21a8c7bec683067a1b5a7bdc6770d893de634f8f778cee1b1a7bac39908313dce30a842a9ee339f42394f6f8f16142a7b6c4751cf61ee428545d589ea0dbc2ea847489b7136c40d4f6b882e18a437ec6fd0fe5049609280289ed3026c0144f678ada0e427b2ceff08e53d8e1f184269eaf1a7c18c82fa9e73135c20c4f358aa62f9277dc15902cd1be635186d88a531be42944eaf839a0b3a74bce970d1d39ae2c983ba901f1ecc4078e6b06da198c2424e8780963a1a74bc491076939ae2c986969cbb3a7c617c7b70a1d203e3c687b30b260ed42488694901b1a8c36a46078c0e1b52405c3df082d200e3cc84169003101427747fb8bf6105a3f8c041008a12023f3c12b09f3017c258418b89f23d5a05fc18b017d1f962618e5c8fc313dc61747bf89ee1efa3ecc14f1e711f5625a8f348b1b13c42c647d3831e3bea3e5c31d1cd506be2ae81ae8573066c15c47c783d23a5a2d9c19d0b651f060cc8eae82eb13f40ba41c38336070a287c4f70a1d0a460cf8290838f066c0e341cb8336072a108c19d042108360ce820c842b067410a437586c60dd21bcc36306f1106627c841888ef119423b447388ca11ca286c4f70a191b1e27d86c682f313f40bc417189fa05c20bbc4fd02ed1b2627d86c88d8b13ec36246cd89f61b3220fc4f9083d107627c841c882f13e420b441b89f2106a0d5c1990355136e3e084da8deb1f0437a47038ff61c0a3d6c80d0f591bbe40686ee8eff20343bf4721901a1c8239ac80d0e691ed640687d88f271fc43c944979006125a3d9c803100116f640785bc8f13203c3c44791901e1e423abc80f0ead1dbe3b787e68f631dbc3e947878ede1e1a38cc7b50e311c163da87048ecf1f943b347258fca1c923d7c80b0fc11c4e40587128b7b1f542de45298f9614a23d6c7c70a51136e3d984da8f131ec426d44978f5a125a37ac7af092d0e6e3c4839a801b1bd40064f618cee3c5e34f814f1e2d3d7e2bc81c983360722284c4f70a113d7608d817389fa05ca07cc65d01f20aec14e447f898211fa789c1530306047c0be46cb89f61b2a72fc4fd1cbd147e281851e9d1313fc744420f88ce083a769c5031da53b6627f8ed89d5700f4755454b833a152a746c5051d193a6e2b78e9a9d7f069c75f4e718a0639c23d0c5010f410e361b3838c87270d9c1c9466188d6198207ec46d01f906ee0d081ba8a3713fc28d451789fe145a242c46709091206233848087df0dac1f7438f86ce0e3a1c8c367072110a6280842887530da41d44223834a088a215c5010855109e2808426885b1404216442f8a0210ba36ec5030db91b5628186d48db3140c36c429f834e0a7a150c1a705410a760d3829c8533069c14c4c57834e315a0bdc50502f505f6282817c82ff14140bf46d78a061b5a36dc5030db53ae62628eb89e1f0ccc7894329830e0ca2195c32b1e1d1e9e33e87a69d5b06947564515898a14520adc50502b53d6e014873f023a050a773c4ff03263b9a0c0c5050301) (ReplayFast.packedGroup 6 0xd9c1b484c907ad357e84c8d5ea19f0c74866c6c7219712540b950c9835231c411a8c5c9cc713241b383690b4a398a863c50308d20da4769c6831da543161b584692187056435484ee9f970c747e550c1886a40861b3836b204142fe265841aa12f130c84b50bd8d46140c85dc36b08d2054c27750b986ce0da404284c907a542de1b3836b0bd21042769c1230961329e05a8ca6972708fc2fa4b8d91e623941b788fc9717073419882ce96ff11f41c94611898e3b4a305c6110c1615225b8c1cd05992d965c68b6b16ca08d45b847c7834e0694180419b83361f1a5b0cf0703612d4628184ff0dd52d3e5a88b7f171607a45a74b5197262d440f18b60972707840f78b92a16b0694111853f005142ce27990049dd342cc0d8425f84be0c025d8c233006e3ba25c6cb8d046e08cc5d8429b82020a6c74450b38e0a1cea858c5350be92e365c28239171942be1048651051142b63228288a10b138426f8e749dd342142cd49518d763ba435f4915922a0c3c4a8501da03a26d2855c31d157142a62dc82108fb313c43ec45d78b6a175a020c0410115429e06e805100d53d5e33d8f56a14b3c1c7984995862e0c541888994a10b413c052508189e240124f9c31d13e50c6e18f831b133541d60298f0ea03b0c645734fd580a607227cbc5bb04213cc602a8f0e9e5b01540e149e7862e279a787c57b038d3ba62f586ea9d9f01542bc81c69d6716743d887489d1300dc0d547df8fbe084272ec4c71e8537d601c83751d86029a6dfc03117c936f62ab8d9d1d66175a6d0c5750aa641d46cec03717c936560c7816c9ad3131c0ca8e8891d302d472e817491cf23a447380289aa3035c787460f8c1e0e8c2134c518796158c0228392981b06442284bf78972143a4e2c4870926142c4e281728d8b12f42c98fd4882f17ec5fb86c5091212442858fab082d2fde40c881b0f3e2fd420b84870a152fa62fd817f0cf63e5a436c4c300f604440a146598cb23b3a432c0450ac60f2c1c845c784824242140c6e32142171c1408f310d4614fc29886e30db218d413485f48d031a046b78d5103ca2fa2340c68103be07ac5fb4681981a07846d045c78d461b8c1408f311dd214c436c85f30d020c942e346818be60a0479880170a6219b42f982811e623ba401388650cfa0cac340886d18a121ae25d886b0a1d359e3f787bc8d030a047988ee9004e19f4195868110db0c94150486ba10a1ef2340c2811e62219437182f910da37046f982eb1bed0a0643286e30d461b640d381a1034a0a0462886131acd0a061128ee90d021b8c13d8281203a21aa6b3c26f10ee21e44328ee90d021b8c80e89c30b2a35a2435c865034a069c17c81a11b3a36546b28d6710d5367613489c29b2b35a40d281a3034e078c6ca8d9d1b360bac8404d69834a069c17c81a11ad237bc6fa8dbf044e0bac435c26910d535562b4856d0d8131de4ec8593139d319e2f786bc97b32f6468381e119f9271e4e18f2d138e291a628cc5118ee36f41198c6698ef089c1148c7698a335546b2822d18a1428e8518d6318ea08cc6e950a3a14608b41138c60a147427c6bf5099a13235d41148c82a13308b41138c589abf372463682331ab531c66388d5f18d208ac6294d5f84624262638cc871af208a46e64c5d98ba08b41198d5e98bb31c41138c5c9acf359c1758d549c0f08c470d43ad89760eb2318cde9044e3642081c6310205171e0d285c71c0e088a850c6a30d79426e481859311b942560b184ee9bb70bb46ed4e07804a3bda6ebcdd705e20ba46e54dd79c0e0bb46eb4ffb8e3a1f0a76cc2d7212921963718ffb1db23ba424f909b1e6209a4432509b86ce425e08784809db33ba437186a30db23b6411283250d7a425c850909b1ba61b8c35186d90d7a16fc0d28223004a3cc2850c2e905da4284119824d18d542861268d589db30c9476c509f991a08a46e94ed9a102220c7984197832e3b6280ed01d0b51427662182271881426e11282f118fe08c41148e09212e35c284cc2371aad425e2df856b211e19b284ac4bb0b2a3d04285509383f63ada848c56b0371423e00a80171ded423625d850aa117132c28550898b4a40a2843c4f30a1540b6023804b0901406608d867909760c7c8168607a032142a159c6bd0c0e1aea0cfc19b033e0aca842c7ef0c55420e07f8efaa103069c0d282f9110141fe26a8416a0fb0db41dd507b9cce1af283cc3eb0051071626081c48227044c0b646078d46176c30350779dee1b6a77cc0c1018a00a236bc6d71df21b6283ac59d0f621cf2839c69f204541c625084ad07ad403e8078f5ca0df154c5f28f07038d41b6009829ca0d714f4339461b8c360dd2834c15302cd419e2f986bca0cb17cc20850638b3a01b4830c7050fa1417e212845ea0bb0f7c20d505b8bd61af282cc21705f11fee35482fc824f13a436c4125824e04920bfc3df07321fea063c0c702fd3fb67f68694a0af1ecc34a4f1586de3c5423950558a7a17d2829c15507de13ba828c4ed02c9413e758870ca09b011c825c56f0cd93fee7fe86a31dd21af432d8ffaa0931a9435e504780922d72822c4cd0a15410e27a84768b07160c2c084b0a0831aec81fc4ed02d140f62788476a07715bc33950398f220ffa80ec5612039408e811850a929b19dc33c894ca06f05640b4503586de11d21d6c693075a)) (q (ReplayFast.packedGroup 6 0x1c6e38d80de9e0b1a0c36a400d9e0a00328abc67905aa1a4a891c5951e99399616a811b1cc9440e18b831315ad43ce0cd8053036d06ae82781aa90db1a8c36f886d0c19416e275816aa0af44245044f6b849a0bfa0d6c6df0359176e351860d0dbe176c35c4d958d461b7c82d44db8d3e136c8734ae19dc61afa3f6c15709dd021e04383d88fcf18a47b587ed0922415a373c6e715c20c5c58046e7861e0c74594419f832e067a330c5310a7216a22d3c5390a861a1c88143ed8a6614ec2d343eb8a6214e42d3435786d60fac39f4353804a13bc33083ed1ffd0c9e060873e85c7055c273812321e6440c3f3873e833f063c81b8d95021e0b8c1a28277064a0cbc558826f033d0b8e171818f05be0c9a171c18f06ae0b7c1718efb020e0d4a171c6e306ae0b8c16983450dce0c944eb85951b2a043c5588a6b102612dc5524b038a6614ec2d44357831e40dc371912306ae2ac413783450dce0c940cfc9d7033e2a921abc3571b2a0434083818f02462c0c8aa81a304de455c73f805d220a226401451579606041c0919155031e455c165849f0292017413a8040a2af2c0c083812322aa063c14f854303aa069c16bd1050e7d067e52c8a6b05ae067a26ac4d507f5455616782c70cfe0a7a401c36f0b2612dc27e814f0d3e3ddc40a88171032206c401878d0fde0f241ee83b5072e124c7da8178a2a716543bd4fb180963ec28a8c595102719dc34f831d1025453e296914d8a6a16a23b1c5d10c5d067e18e869f1eee205c3b187b31036205408d819ea2970f3c2d75149808e19b28a3c0f7053d45163319143a07e1afa8a0c6850cfe399a89fc5330a8217d2772c6a704450d760ab822286a71aa40ac903706ba0d4c6188ee505f9415629790548803171411143fd87fa132c200513d86b205b289ac625226939562b88e54a277056435782fea2731e1439d81b0a26f02d420c51358b2a31da899c62108bd44c624d84eea25f12dc25e8b30a25b048c52c512b87420f6233ec67d18ad19b62b5866c843b087417f4f619ec229323a6c56f1d091cae395874ca2530e94217472195d216644f2457d8b3213d41b786f487370354014405788ca410c23987ab01ea0dcc02b857d02021c841cd5127863a3de2777c2d31ddd21b62ed86bc887710ec4364325864a1f4c53e4325864a29f2892c569208d448e0878d949ee30dbc7b8850aa243188436e84e9223f10ac217839d08c53a5628186af1d2a0bfa192c325131e0cac5818aad09e629b48028ab49607063c81b4325864a263a56cc4c305e50c9655684f30976142c3db8e9f16060c941978ad8864b0c9455a511d8d7e446e276816a9607406452d4ad996063e9456c453d98ae3b94297853d0bea1afa839c31d20e5446633186bea22f043c87e8abf8fe2050a1dcc59307712666189830f157d26564ca8999134944560c99036a2270bdc0bb5111862e20442458e929e9b053c1878f4d221d40ae0ac86a92055443e0a7830f0ee9442e8858d2aa21b0a7c168503982b20cc473b48118cee0c5c1a687750ee213644084773869a1dd43b984cf09ae40e2149c3110526439a885ce2d0a26386a3f9ce9f0eda05d426c8f768e5f053c18783030e5d1e5605185d1080218bc3ca87f2a2130ce43578e74a20f19e433b8ac49ceb056473a510582ae05a2881c36908d212c2829c02108da414a880c5d10c551bd625b86f4a1ff094c12786dca1fb425c2618f6705e53d6e2508f5a818b031487dc1d5213143e61248247059d047608e80fca1ef04840324f29899202147948fd2a1eb055c1f5809aa1e7069c0d182cca1c31294235829f05993c7624e8f1ca1330e84032505d862e0c444c14f65810a438484c4999861e2662780c3d907a6158c5ae4eaf8992425c08783c70285200e23284f50f111fa62fd877b0c5a121c40187e88dfb417437e862c8ef719dc3bd46918d22122434b494b8b261bca436c6151fb1210e33b87a18bf61b2c776905c8deb3d9434b4665a12e0bcc4368f668bf3048c04182e10291173619e868302460b8475745bd819e1e822bbc843108a00a22a7c30f0626252a27dc12100ee050a1f0c10f02d90d9603d80711e010bce0878482833f19dc25b86930cca067c15a82b10cee13ec23284b709ea1bd434a869306ca15dc02b854f0d3e13ec2ca81c70e821eb42e685f907c216f41798788a0d714b48354439898a10e428b50f189f61db43d584d11eed43be27a903493330c3418889989b7b08dc6de50ed831a1d4276cc6791db13a963728ea49d7712e475d46f3896a1bca2eac4b50ba92e4e2e28b92a15f03b4857431b862a0c6a849c5610ded0e6e1b2839a96ff15b45bf41038afe040a0d7c043212506660cc81ae9edb12cc2788f6ca1d712fc24050e9832239720cbc4c7032d439e34f83111eed43962fd907f0d911cbe3978174a0f310b421583a520f1142628487bd0fde18ba2efc4670bbd438e0c989c09eeb0f7c7ba44178d3e105a063c18502a6031a197c32f0501438629c85310b5a43442d450df897e3012064c36b06d211040648428a1bb0d9c1b485390a62131422983d107a6021c2d450b9889242e2670c59319c1436e1b3836b0821436628090c49cc314c42a1853f0a72398286bc1fb037533862fd80b519c1435627686bca1a712a427743ad89e60eb284dd09b11fd434622a90b8a133) (ReplayFast.packedGroup 6 0xebc8b281dd0dce2ba439084bd0afa01a434b880515f10bce00691650c82003434183350ae600347ef82b1075e0bcc8c2861285e7077437a42b1a2ca0bcc8ca82f322ca1d841588a58856b226444b85db15590ac608d910f14d5015e08d867909fa12dc27a86930ffa1ffc74f8efd1cf605dc15a82b1016a015a3b0c2f3001a459419c8a5905170c4c3b086af05151e4e78f8ad28517056452c867902360a2c15842f3801a4594320800d0ae64594179800d0d0629ac7a685950dfb183455646e78dce122c88746e7861e3a421f7c5cd13c90bce006868302461324281916507e2056435783350c820fbc2338f5105e5190616c857287ff17dc00683af09ea2ab431587eb221218843c88a0f153a0f7c1ff43ef801a0cd43418fdf075e0fbc30985cd13f9184e2fb86130c422d1c59e8595016a1bf21f7c00d066a1a0c7ef84b707de15ce2e689d687df17dc0068613221218845568a0f153a16542e887e685e70fbc277400d9562190417991650ae600343318ad9225e1b9c5a182d50d1a2af4568836f10291b9e5748f57158d00362b98677033e190437382f3075e45941f8800d16860b4c16a8793157a045478b400da25e1ea47ab800d09aa2b423d4d12f15d2135457c457385e60fc40918b4305a61e4c55287a916860fc4179812305a61e4c2b9868d225e4594320836f14d6205633b90e71e2e205c24991668f530bcc5444793821e460a2b9d1650c820bcc2b944d58cee13d41b784730f4a1ea426a8e9f0eda1fcc3c780dd0d8e0edc26c849302e50036897867711b22ba446d8b3121ce1f2c78b84f5102a02cc05881171cf611cc8218373001915ce8978a6b154a2a2487384f506de15ca320cab122ca19048ca8efe89ab1e943d4876d0f2613543634eff8c8245948148a588c83459418b82f3033e2d0c16c8eff0cc61a3461886a90dd61afc3208647066238da77fc67707e2275c544917f154a0dbc27a8eff0b2609cc5564b43a2ca0bcc544879d09b62ab4395c27313ad136e2cc911085e72ac45a1903322ca1a3433b84c90cc60bcc39583af09fa29ac55290e7029e1f2c23284f51032136c05a87ef07ba2a741ce843b1f6a2ab2819c72b22ca0a4c5354b43833e1cac3739165168646548198ab0a11302248444b4396862ac2748d10f092a3a425a1d1650e56067c373903305b229ac4eb8b4321ce45dc40a80ff021e39ec8218aa4a06719dc408848b1d211cae0cf86a90e56198c61886bf0c921baa814c11b10213d663428f588e574594395848b168646544088ab0968712dc2458aa51562043c8bb89d705b22042566c10f02d51cae8b2872b232a463a395c19f0e561bac61886a90d7a159c2649165075e048c558918b155a19dc18b91770f42043c54e86730a020e74235867f0961088629b854304411cae26483af22ca46348199103232602242d290290e564654349472b8ffa3a7c3958ad71686046c05a81768e571ecc3fe872b0fe602d4566519585aa29628c9d18f23230b6416a89e0a31f440c8198e90a31b46340878aa5231a03fc26483af22ca410c3d28ab123160c5c04485a50fe640a405a8a9ca31b45948bb918b9562275c33b831705b23a428c4c7ef230f3cec3165185821e40028c1c4c321fa41f63f88146900b201484b878f20f9460634183351fbd45fe261810f21fa1fc48b943af875e250a8bec59505b23d328bcc569071945ce09182e1028d0ebe8bc819f031a0ebc1388f6522fa043444b917305ca3c0c0908a20a2e7067c1d7827122fa13240868897020e063428181230d0645ca8bec18d1e5145ee0c6810f1e51309e264818d021e083c27d8c26a2e705a488284e71de612c2613d09706ce45ca1d7d16522fe03fc087912f15122a941b784f508ea39ec3ff83af13ae0b642cc8695092217521d7d17f021e2a9427a912f01fe2a241b784751cf61ffc3d2846507e204341c7916509fa020c2e68a590cf20b5408d86951d821eac55683af0dbe309a896c2d305aa44b478146f589ea2a244eb836f0de945e68b2917912850d2616c8303069145e61f8818d22f245ec264808522fe04345588aa508ca13d421e8a9d07be45bc8be443d873a10f4780517f831a05b28bdd179031a44bc558917b01fe2a9454484f5206a1e943b690e722fb40dc535517b831a45ec16982d91f72275a8bdc18d1df645e4558912f151229ac409859304f22ab28bcc18d07c145de091808905c23a0a8bac2e11f7145ce74090eca2cb067c53d46f58b321bd23cec59322211e6e25e84f506de11cc34683b487f7164c7a6411989ea12dc23283df09fa0e641b791650f361e743c88e7b092e0fec81a81170232028404f800c9dff12dc77f4803863a200a348c6630d2145c6376870ca2df13f40a784daa2db198c347516b81fe40d217bc14f061e0bdc0ba47a1816a1e820a5c4cf099a05d40a58f769fc319dc8738f17102e122c7f051698fe61dc274ac5950d213a46748869287df1abc74a82ff0b920fba8b3c78d076915ce2b98472a2cb0f7c7ee51638cee1f2a8b0c6af1ed50aee15d84b0a0230ce48084ef386d23bca3cbc71d0f2d457e27a8593206a175473d84910ffe3b028aec7fd1d81456e33b90e303263b9c56e851715c611047608adf0ffa1e640bf47e787be1f9a773c6e51dcd4566341833d0db94056341833d20290ffe05185d107fd)))) (q (q (ReplayFast.packedGroup 6 0x2d44a0457382b213ba27dc5cd139d13d62e689d089b7455c3fe88071d3e2fd472f84d5899e142a246c5ed081d114610385ae87f73c8440443af89163e2217bc62122b10bce1cb8fa6833f0b5452b411985ca3c0a02bc30b06990036006819107c2046402b819f14f104661f8800d098e064428b805702320fec22883e10c220bcc17b8a87075e2a9a228c00d03220fc4263851700ae04641fd861105e6270421c8451212e043c107836702ce13ec740889b114a136c4144451801a064421c89c107e2131c28b805702320fec30882f3154e2aac26d894087f70b4c16a8a57212e043c1fd83fe887f0c3c1898a4c87ff425c87e810f008a05021fdc3c7028104661798057001a131c0c883f109fa048c08c91170c222aac5538a870cee12f481b8a6921ce3c5c40b848d09260ee21d7c5931e9a444457e411982460bcc02b800d098e064428b89c10872409c75782b5075e0fec48e895b023225721fdc2f3001a064421c9027098e145c0918eaf00ae0ad41d783170cee40dc55387a105262bca1d7c00d0322184402b89ff169216547a6903715f90ad616c89d485170c7c855405780ae0ad40068191033e0ebc179828b14fa2a045278a73063e40dc5f48a61100629da145c00d032210e44e0819f056a0bcc02b83af220e0a2c49c8a7d149e29dc18f87a0875f015c00684c70322145c0cf8123075e0b4c0a2814901fe019c1fd845308ae0ffa1fdc00d0322048c26383af05a60524033814501fe015c0cf82f307f60a2c21f894b14e510fe0068191033e03fc02b84f5096e2c2c81a87a50eda40dc8938ae287ff29cc4a58a7c87f70bcc006819100ae0ad40cf8439150229f481b8a7707f624e21d7c057096e003426381910a2e067c14583af08a617e422b83ff01fe3bec8ad843f14f90ebe145812300ae12dc00684c7032243a40cf86e5075e0ffc07f8efb028a0b8453e8a61087f204c2ca859313d10ffe25b8a7d22be29ca1d7c19f001a0644874805705161b9425b8439204e0bdc53e83af07f624648a8894e87f719dc3d0831d14c10ebe56f915113d90bde0068191206d0a2e02b82b5033e2a0208cc3df0b2a1fa202bc2b5001a131c0c8851700ae0b6416a828b02320bdc52883af0882115c52a8ff114b50ebe02b82d5056a0b6414582f714a200340c884c70a2e046487483f10dca117452d8803206e293217bc00d0322131c28b82b500ae0b6416a828b02320bdc22085f908ae274c4ec8ff1139d0bde006819100ae0b4c26381230292019c0a2810d01fe145c15a82d905aa0a2c08c90e90dca0bdc4a588891116273c03a8a2085ef0c5c25b8a8b128a1bcc34684d482330b4c26389dd14be2a3c45188a70bf2048c4a48145029203fc033894b0de62ad4345843f02322a8a145c00d032227042288439051619dc18b82f7204e24d452d87a114a90bde4e989170f422762145c9dd204e297a02bc4b7001a131c0c8851705ee0ebc229844108ae015c14583fb1fe2164c8af881301fe3bec53343fb801a06442638517075e114c220805709ea119454283df22de4454531428b862e19dc27a84b708ca2a2c52d8a9f02360f7c1cc916f21e229b43d2916b1df5015e00682b5098e064428b83af08ae110422982f7096e119427e8ab5151e164c02b8a5f1546045433c828a875f0bdc00690e9075e0fec37283ff0f3a40a452843fb875e0ad400684c7032214641fd8ab4875f0bdc15a84f508ca00340c8845108720ebc1ff84db127e0f7c8b79037126d136e18b86770f42204408d8a5487ff40a452d43af9546252452f80b50626046c88942f7856a12dc00684c70322145c09182f708a611042fc8457075e44d402b8677062e204c34a87fd0eda1b2c2fd903714cd015e26381910a2e114c25b8a8f114a22a402b43af896e2a2c55a8a9f13b20dbc33b83990b320ed4747869485ef0ad425b800d03220ebc17b894907fe24ec2c9915f102603fc77d893687ff409c21c891722a624fa17bc3af001a0ad40c882f707f61e74149903714c50fee15a84b7001a064454783fb22be420c53842f7801a0644813843905ee19dc18b87a1222216544e942f7801a064455180b505ee40dc53843af85e6251400682b505e6048c23784c703220fc41d78a8b156a0dbc26d89d905c2051468d83ef821a0e3a1d7c191204e10e44ec8ab5153e0c5c05a91691e5d0bce00682c98dca43a215ac00d05631b84874428b87323fb202bd15f01fe0d940a1400da2ca003402b866315b20a2c15882d905aa27f42e68ad08563015c3318ad905620a2c598800d22ca0ad457c83fb168e23dc47a85da856b0ebc02b866315b20a2c00691650d5e0ad456883130236442451f80a305921dca15ac159001a1a0c19a91611fbd0a2e8b2828b05aa29648b2800d0c820a2e1458057056200348b282f314b2046c1f7866314d60fec15a43efa21e2ba2179c28b056200348b28a890d0629ac1fd86fc851700348b2828b05b20b542b98a58851700348b282f307de0ce414543ef85e6003427a82b1075e2a241b791090f26286c2c9879485e7003435780570cc61a0c19a8fdf035a1afc2e583fe80af0ac41d7916505e619e416a831300ae2a2425e86930ffa2a9474f8f5d029a2b3202bc31305aa19e425b84f51e2a015a179ca5905e60034320916485e70bcc2be800d22ca1b9c1f7457d8562) (q (ReplayFast.packedGroup 6 0x13ec06082790fce0eac2d78d36877330a46c481e11b6d0d4e4038bf51cb50c9e2c98508851f1a8c8ac40c583aa43da060c0c5010e0d4c22490b9010a13ec078828f021a09c404282e5110a3c0c0608f5a851f13240428fd31e563c7445340c586a6021c27d8885010a13240918143089242e407880c5064d021e27d84fd07fe0a3c04384bd0d2a2c5458984c70c22115c28b846516362c5c220867716220e642fd83b91f0d021e1ff84fb010e27040068b06851f0ffc27d828e8d2b0ffc006460d874612c2147c4c314f629d4308845713820a3c5408a7d14e611047f88a7687ff18341ff8507010e0eac25d84fb14ea29e452784f31f9219e428580ff0f761ecc3d08fb905a63b04543460d87fe141c04384fb097629d453c84f31f920dbc28580ff0f7645d43d9878d139a16641da880307750ffe27d8a750d2a141c04383ab097613ec279850b0f761ecc1ff91070fd10ffe25d84f30a0e021c28584fb0d2a1eec1d584bb0a0e1f941ff810f095e0b4c306880f06491fa61ff8eef15b11a562618507010e0eac3f4408789f6286c04386948f5740dc530469589f629d427984bb09f62a0433b903720e629821a9c4fb14e5021e27d8a1b09f6021c0428a72810f13ec53a84fb010e2bc44568a73099213cc25d86a30a0613ec27e850b0f6e1ee43dd8e7b0f6605b407f8a4f023619e453c904305e6221444386630b2240dc08681070d2a0a641698ad30292129c0908f5b1d020d4a179c46508ea0bcc3d548ad89f6021c5788a73021e130c27d8fb909060b4c33183ad0cf222b46134af1a04e29ca3b1c2e5021e0502043c08709f60c9425d84f30a161ef43f784fb139a16543b1826b14112ba6261810f1e55021e27d8f7d010e29ca569c49f1f59200e033849110060502568c1611f0200a2563c5951e6d2a968b686ba95371a8c36f875c950f0a1453e4a838ad22d72192c325162d28fe0ac87c6944308ac6854a1b801a2c52501c36f11d927fe3418fbc93fb29b455a9081154d27e650289ef949a10fc4ec49e79cb62a9a4f2c30f0699278620889df80922dfa4ecc303069514f607b853c89f709c427d4999a3121ef23cac7fd0f2a201a4adcfc914a5247654c8fc91555216e1818a708e4f1dbc3a446d5861e279a309c5cb0a11146e2408f67090513ee81b851b0e4e146c36a84fb0c26216c1d585af17ee1edc3b689cb061e439c4ee89d90b26266236ac6130a3613ec36a872793ae35a400689d08dab2fdc4ec86d5061e272a36ac4bd0b2624743934613a06e146c36a885b09f60eac4ad861290b70b544e4461388ae216c42e89e513c200347ab89f91406030c309495b8daa13ec28d8bf70f6e1db44ef895b13b9277e80c90e713bd1b5681b84570a3613ec36a89dd13ae2fdc3db876d21ce272a4f4c8f506991b5635186df0d061b5469f86330d79246600689f88e4f1edc3dd8e9f0f663ccc0b9451ba06e13ec1d587270b5e146c27d85991a861bac2838d69001a0b6488882d915e2448c59d4727a06e115c28d82d909f616644f487271e9a4444580472785b2166425e872712320d324f6cfe70eed27a628d86b9861e0c5c538451f808e3ada28dd03705b213ec2cc83ab0a3e16bc68f82e513d20b6427d85990756147c2d78d1f05ca0cf427d859907560b6428f85af14da347c17286830c221a8c36e85f714d6146c5fb451f8d461b7c6a1851f0b5a17942b086b893d30c3c4ccc33d1a61257621b8fc489f713ec4e08d690a0e0034541495b8dbe348247ac4bb0ee21ddc3cac76d17ea1e5244dc1a703460b4227dd03709f511560068a9282330b54528408788aa1834257808702311dd612c915889f713ec44d912d11ea053c44d84fb04f2256c3ba8a5892b7409c556912313ad23d6535889b913613ea451c3171331226e45182d305aa3c0c7e981150246043c0cf8a4d1136396a451c8f504f227a44ad827105ca257478188a31cb5226e44d87b693d3256c187814f204e257427887bf069925764ea9123154d256e25d917b184e2b64813866309b621f248cc777099e3f9a47ac27911e9146e28d87bc91eb23d45348a6d09e2396c3db8e9f1232409c5268e5f123b05340b44919910622040428f291396043476c8a4d018a288247ac881184d184e35186df1dd617a42278f1b09d6104c2b68fc702c913ee06d84fb05aa0b645448a6314a2273c30985cd11e913ee27d8a63151223d456c86631fc22a3a47aca8f21022a1a27dc27914c62a2425d8a8b224613ec52884db1f4a198c74f8ad90f6e396c54348db9ace18b228dc7ef0255115e37284570a3523662d286ea914f081c1ec48a38f6e045444dce9f0e6d07460e890988257165431640c582560312444c1a7034a0be240ac0470e99204e5328e7914cd204633786f49013095436e478f8f1e1ef2402c06701fe0502401c2d30d291ffe347867715011fa609191168f4329cc4e687a1149d021e255849f0b4a021a3f3c5930b3227ba3d4c4eb02d11e9637d84108f4312f47e1479d806206c23cad0451eed1dd6189811b0ee91c6e38d81748f2714c401447738b9a270a3b0c14f1f951c862ae859a8dfb0e1c3f8902d00991bd630e91588d2f18747ef468b86f6425a061d0ed0986043c84b815702aa0e1c01480c31fad190625184ee8c27273c49d84c30bf117b621985168bb7131c28b457d9536) (ReplayFast.packedGroup 6 0xede57e814f061e143c47487c316821de421b89d9148502c60c5818d0442015c1f8818f0a0e0edc375847d062e12ec28389fd0afa13c472d90050f6e1eec49b876d0fe61ecc05a8f77015e204c34c8a630b2602c22bec4bb14d2229c89343b7844206341db84bb185e0c5c33b84bb0eda1fcc7bb90e70d9602bc26c89370bee23a44078a66876f08840c6818b0976143c2f486a90d7e198c18b867709761edc3dc876d0fe639ec36580af0bee203c80080ff207a15f21d7c917016a274a1a9c2d91d29062e02b82210976062c287868b15b2198c0918353151e425c1b687bb0d8a2ad21a9d09706da2b64331810f098612ec1a9850f062e19dc25d87b70f763a7c3b687b30f1a3ddc34984d905a605cc0a3849300ce0eda1a9c4bb0a1e1a2c08787b70eda439c8008a62831712ec2878057044206343bd85e9212e0db456c86630d16043c3db87bb1d3e1e64547818b0bca2a8a0c5c78d0f66130c09184bb07320d4c1db859900ce45cc0a3892305a60ebc0c5477b95b2425c1b686630d16043c26181230976143c18b867709761edc3dd8e9f0eda1fcc3d9878d1eee1b2c057869309b217dc1698173101e051c2498067076e2a1405a893a8d23400461880ff0cc640f2110c4bb0a1e015c0c787bd0fde1dec11044db8822104c1f1846087bb048c1708b708443063c2d0822100ae1eec3d9818f07ba0cd47fa829702b21aa417f8503218a27fc0d686830246097426d85cd059e17bc3f382d30d221afa1eec6a904421ef43f7818f0a0e0f7437586bd0b96407c53e43dd8d5208841d5818d0f7239ec3db8799031e12ec2f486bf0cc6400407f810f021a2dfc81e84111cda254c58e83dd1fb922b629885430ce51ffe03a91728fc70b845c542218f7a1fbc02b818f04421dee7be86a30b9a29f44e68595230d1abe8ac862114ed0886110818f0b431edc3b685a08b4711ac33945a19502449c530422180ae048c0ac86a904421a0c19a89ff05fe164680081351ff108860ac86a90f8e063c02b87b70eda16843dd87b30976141c8008133021a041c09b822102b21aa43e385e90d7e198c5398faf088e3bcc1ec85910ffd08863758c3118ce088208ec2950239168656c90970cde15b41b3837b1192461456e9127161e1a8c37a447d82b21aa46188c670f8e0886110867286a71e343d984c31d2d02c636186770dd62a9202bc4bb00ae046c05882d508f90bce2f986be816312ec287818f0162015c80c8679023612ec27e87b70f721eec74f8e7b0f663e94563877b01fe04cc0878163026e29e423284f1092e11dc5408a61110a221c4e683970cc6140c35786bf0b961784179832714e50bce23a836d05e60f4c2d185a1080a0d4a3bdc7b71d3e3e948008a60816302c40c78a7c88fb0c4c23e46e789760b54189811b08fb1f841a641c58826103c23e8f98833f12ec287405780ae067c07f810f02c6295c2f9877b0b1a13a488c419f80ae17cc45680b1097605ac3d090010f1e198c1b6850f0f721eec73d8a5b038a11cc0cf86e71575015e45684bb00ae05ac0ac850f0f861de44fc4057816222b40c784bb01fe043c52d850f0f861de443e8a0513de1aa425d850f0f7a1fbc3e187790a0e21fc52b858d0cc61afc35d85cb0bde1784375862b0c5e3bdc2fb868d00ae3f7a0e2d09715b207141b686630d8a294234ec7250f0511ce27884728d2f0f8c320842e89b71f1c34b41cf839e43da058c4bb0bd22574058901909b6198c54d86bf0d522b64555900b14e102c60c680b11536297a058c93512ba02c42f4869d159a295c278900514991a7618b84bb029a13ac474840f086a2952058ca9b14be24d44ae83170bd21aa435f866309764004087850f0f6e02c405987f2816319dc31287b70f721eec74f876d0fe639ec3d98f770d9602bc05a80b10d1e1364266869d0bee15d430181730fc6045c4078acb116622d42398477007a1bba4aec18f115a406454d8a80915b063c52748a790362fd4287480f87c639c22f3c5011e2110ee1f1843a8bbb14041f184350c1e39b42f385dd06a5201e05a8fa08a7b14f40b548038b1a1fa607f90008737033c1cd47e58f1e05aa3d0c5f322391e3e27584108ef717cc0b580ff1fd63db23b1c4ab00c91a567cf8493083910c61f184311fb110de1f185f30d7a1b042078431086d17961f18435081d14263968e9f0f3e1edc8458418889f14043078352886f13b427489e102d50316279850b0f6e3a7c3cc80c486a715241ed8ea2818b0f7c05a8fa8810f1af435d85e50ce5020e82d840c80f713ec043807b1ad229ea03dc353018a01c403d80c1010e13ec21b844f01061f9c1d5807b00ce12f44ae8a7914ee396c3c78f22889f0eac22785e91dd6408420983e7072614cc39f4437818a01c403d84fb02ca22144438e80818b021c6b484fb018a29ea1ffc5f7051d031613880c486a7021c27d909706ce221406140c584f2030425e84fb0fce03143b18a4f139a3cdc1a98a78818b2ba427d80c104f20ffc04384370fce12f4062810d028241441698a7d14ee29e43bd8e5b13322a02062c4fb010e030413c87e70a121a541ff8437097a221406280ff14fa29dc53c84f11cb61ee43de8e7b0fde11d4316836d0bee17ec7dd8a8109d24562062cf1d02ca03147404695919a234486d84f10c25142627d816d020e22144438ef887ff))) (q (q (ReplayFast.packedGroup 6 0x177402b818f016219ec284814f163e2d1434f87f50a4e13c43db8b3f17ee1aba2eec057031e14242ee85e68cf72c145728af50c3f0c5c304c0c50bcf1edc3044509863a14222eece9f0ec20314284c30f1659057e4518994823b057c08e4473896611ca27ac4bb225d12d625a90ee88fb18dc849444f9f361b6a218c4b9016a142214ac14f0eda3a7c34f90ce84bf015c53780b180ae06344a380b1052a02c40ac86a906723dac0ac86a90672097c17e42b59c7638e43138e3684bf1b7433e90008163063c058825f0d52056428384f50a02179c8628467035a11f2058c25f0162063c02b81590d521f1c2838691086214042f390c508d606b437586bd0c3e39a20d6c3e30d521f1c0d6425f831e015c12f81590d521f1c2838b2d11a619ec1f185e708ce11f40d6c5e9086a06b42ee86bf0ada113a12fc18f00ae097a0e8c11b03a1097e3548159165a2b0c33d8e570bce1edc2338e5b164902c615a86a9031e056402b850704be13d42f380b108ce11f6375847c89eb015c27a8e5b17ee1a6418b86948d5f1a2c597469996961a2c59a44f580ae2a843db84f50189097e35481590d2210c428085e704be1a5a218c4310f6e396c5fb86958c122cbc3458b3e8c1302d4304850f099e132c24381751f1e44da218c0c508611a46189831715b510c65a28e57159d0ad60c780570569097e294825f05f90ad635481590a0e2cb433d85e7016210c423386eb161a2c9425c82b48cf72c7c05a86870f6e19ec74f87991f422caa343ce5b17ee2c943458b0c8cf71aa42f486bf0cc646144018b248c8f02d485f8641816a1824286830b0f6e1b7474f87990bee1a522bece570af914261cc85088a4f0c5c293448f82ea05dc26c848e8c13143406287b68bff187c21745a59d3e1db436486cb09b2432a2d0c3170ee21ddc3f0876d17ea41142474591874616f22bec7b70a1914f682691490d7d14a6236846b053913d618b8ab6886f1b2c24890e4875f198c2c643259cf2096421842fb87c644a215ace5b1cfa1a420e8c67b05f506b63598609016103163cc8e9f016a05dc0ba84931e7102c628083e3086a19047b14057831a031405886a300ae07440d68f7d097617348ac85f70c420ad4279850b0f7a15f43f78436856b299454a917d09e906b625d843f035a13cc28587c30dce1de44fc8f2f04ce27220e8c0b100ae074414ac6a313fe056419a82ff02461a0c2c841ad8dce294a062c0b10d46015c0c784bb031a06b414a8a6114ea24e40a780c50d5d0a560c78057016206b425d8a6114ea293c2799012835b4614351850714ea29e472d87bd0fde07440d689ff064a17dc880905683a30564351910906723c7c29e8ff48163015c25d85a1052a02c40e88a9909e6142c3e1877913ca29c20e8c0b1052a168402b82d9153229c44ee84f3029e0c3c3df89d904ce2852058c2950b42015c18b88f5016206341a69019062e19dc25d82d9056a0ebc279850b200a1edc49b8a4d110622044e5876d0fe602248bb86cb015e02d42fb81d114ce1cfc1ce85bc875f40643cd8a65021e4014131c4f1152102c62d083170f2a19dc14a8057097602c4349866315b217fc1d740b18b420c5c3ca8677052a015c25d82b504c60ebc279850b200a408c3dc87bb14c629a426c8e7b0f1a02c21d7ca65210214a2131c10f04c50ad680c811502463d8214ac057031e141c35486990b421b9c02b82b50d0e461414a8a5e856b168418b88f5069a12ec02b85a1031a1a1c8c287d509e6142c3db8e9f062e1db47bb84d902e6045433b86cb0bee1fcc0578e730f7239ec35482d305b20ebc04485a51d0603fc15a8691207a11d4331836d0d7e191c1ea47d5901e204a3cac4bb0f291e6e16c8a5322ee2742343c1590d52168402b818f0a0e2b343cd86eb18621af42b386868f370564566889b0fd212ec279850b0f761e343dc8e7b0f6e1db416c87d5062e3ddc26c89c5056a1e6c13989ce856b09cc15a489b901e2a64409c31713d1203e16c827313a11fa62ff87d5951e1fa448e45ff897613cc28587c30ef20c5c1a645a180ae063c2ff84bb0b4229d22ffc057031e141c35485ff0d331bac61886bd0ace4614343c6730cba40ac82a45ff831e17fc02b91850d320a5626481590d521f1c19882fd05fe0a5414b821f010e4004099810d1de63c04326864715c20f5a2ffc18f00ae46140c68a75097613cc28587bb0f1a09cc5398a7912721f544e645a189e61684285452989762bb445390e6816f02dc2ff85288b0f161c34347e786de39aa3bdc4c920e2051a362c0dd18451a6652790191501098e56c8eef2305088616a8313069902c64e2879a80af063425d822104c6015c05885cd0d464564310850f0afb0c3c0a787b70f863a7c3bc81751e5e0eba131c263033d11de09a82ce84c702c4351805702461a0c19e9159113611dc0868107026a058c09b82cf218e075412e826300520f9c04d44778162015c35191590bee17347be87bd0fde400421bca6d0256272a1dbc5f30489062e23490168163088402b818f0a0e06340c580b108ee1bac23e894909760edc72d87c30ef229c40a7830f11d22a8c4ec8437142911de058818d129208840c580b109762aac72d87b71d3e11dc0a7830f02ea23a40578fc1154511de0c580b114e217a435486bf0cc612ec55584f11cb61ee473d87e908ed) (ReplayFast.packedGroup 6 0x28fc56842e3898e064409182e1029201d40a2810d13da146420d85db09fe141c171868512560fb421988711d0221ec006887287db02544338e8110f20eac361854107da21dc43a88230c463382495c19102d121c643c800d10e10ea6523800d14690b8e09182e1028a041c0a482e3075124a672b915c924f0b7c7ed475b8b4a1d6a421c2951e9510e65a39074886f1db43cc85fb086d106e4948eb90a0e0ac420d8a39145a249a20dc9290836282481b843921c6303475c8927108628d449581771461210e1588507001a291c283884302ee28f220dd0370872438c75c8507145228ac3e98973144e24b420d876114460034512492d925a28c2513c2b1144e28e2515c50714561f4c4864177862e05da516c00d149528ae495800d126128a62838c0d148e28d400687d312f5289e158850714961f4c006897e925b141c51e87d3001a25e2493caed12e5210e4958927126624c4496800d0622210c48680af12ef047c56949299252065c5044929898e24a428c8a2a925324a4576897692530d142ed82b1145e28b428384fb001a0c5c4948a27086628a40bbc5fb083602d40bb4b499e0e066a5a3cf071b7d2d16816904a968725ec4be859312ed135668381ed19e510c605a8431018a135234ac0330d2913464e98bf0827704ec09784b0858b42445ac86c085870b0c16284d085671a8c1594b4180aa3a8405d87190e8d18d62df86350be92b6e1e28ada967f00bc03747cd8aea167458787cc967b1ebc3014b3b8986301259ac1e90af20ecc01985550d9a066c2e88eb29663172c5834377807a0dda597c2251d0d1e6e07a879a965708940d7469d9d5600f4238869c964b2d840e3489b84aa226a58fc1f71cb11b5636a8960960f2c1c6228c43045e312a58dccf519fe08bc67c479d84ae2032334c55b076607bc3ce87390e7a1fe43d886690a4a167a510cb1b046a288258dcd13044e34aa005c64500152c5e02190d696272c4c67a82331a152c4e116822919f12c460fc9090961f1f140cd4b0b9a2208b46944b07960e344c1168d2a960f08e41188d0a8d3b1a740824afd832a01ea268c1d509a11f8e09187e28b4b0c5c2d2472da1fa0e3a2edc1910bb5106e398881d0e5a1e7c05a85fb08352be60c684fa86a3043c261814681c30c3c16a83511f49034e38e8779069a038416980671cfd03362788998817f060c2ed84c7017e146408f8e8d08ba034c066873f089d2bde0c1811f01ae3a32227c18320d1049e093844e95eb10cc2064af38ce2120a578c05700f52bb608f8ad304aa3c4a574cf5b0291030e0618c2721f92b9e2f98fbe95c71ea42084ae1834e068c16346958aa21a52003c57b0b76001a56ec7c51daa3a8429182b895b7081c2d543b995b6353c0f483b895b706a40f783b895a7060c7464acf9bba0ecc5fe4acb80662f0a563c05700191a5e280869695870d0406b86dd09d213b421784ad03012afe0448e7e81a7048406943059d5a17141828222957700dc555c5b9012202ac552c2ad04212a1e08d910e94f3047c4074a7180ba0102533ca7f14ea290e0068984943704340b649ff9d8602aa4fec3b31be927e62818ed293df165c5464095812a054c06c479d8ab61e724f6c4c7032a17e2358c5810d6216ba4f2ce1d1c32189c70d49e19bfa35fc0ef8db093a707ac0f28d4a939b07f476b432181ee315c190829e843b00a40b0821c827f04fc09884b0938b155c11b8d9c884310846c585551b0d10862ae85571c810f764f6834a8753048c1ee902700ea0a7c29b846b0cbe12c42778421075127061a08f12933312ec3dfcf6f21cd16863b885a10f7e1db42448f8286670ccc7894995862223d44ec495d824201dc73f49539c5a35fc1158dd28bcf179c14a87b69247403436e491d9db60ae207cc5af0ac203e432e85a90b06130433948c9844a17d245ac8b31a460ba41788d0a91670ba41768d0c914f42940d848a398e2317411c822f189d226e02c8f1301b10f361e685ae8077156c01d81b0902f154c0d8479b854e1e6a409c1df0361001e0e380070421203e0c28e8c9007054c0c04141828a3f940a046658986309c0c680c30cc91fd607a81008fd330741d98e168fc300fc39a877f033217441ba43e987d210ba3eac3f71b791f1e051841f1ff6037a3cdc7c50eb23f5429282908f2706843c98e848f1744d463b859915151bd62618111157d12361f184350919030e0c680c28db7014401680dd00d91b362a8819b06ea1dfc3a046b38a0a42ea357c19f0f16439a26bc18f05be3c32269c043037913460d98fee892f1a8c37086ba892b1aa435e449382a606140b44491a2361af220fc4f30a19106e20e841b09223e120bcc41f0d8e205c40d84970792134c0bc441f89b2134474e817882ef05dc0ba8493092a135c26c841f1dda1b3226ac7b709a91a66016854d07ee1a561d98374848309043364687829e0c3c0ba448f862e123a33ec0570cfa063c343467d831e1edc74f825f0162015c5728fa5158619f4348c621051d19f6058805715ca0a54596467b985a1bd2323c30f0c11179e0a7869f1e7a143a247c76d1d3e123a2eec5dd063a0c3c59045dd95be0c5c57b450995ce17ec57144d582ee05d424584d484bf097c02b8aa084bf1424351825f0c12063c02b8319061e2b0c34191590bee191c7d586868a13063c05880570cf6)) (q (ReplayFast.packedGroup 6 0x3c4c2bb40d39cc2025444388930992431c069818d0731034e25d850f0d5e1f0c41c80d30c8e21521ccc4c90bf23d92149ce61012a221c234836907320a4c86884c913f20d9c84b83c91282033441c43c99cc612ec28786af0f86218c3bc8f2f01a60c3c42a42938732398404a888708d20da42648c0d1cc627e442e890505b20a4a1ccce61012a221c1cc84c9181a398c45c9191076a2a1c42743b58a0a047c78983410b4d0e66730888710fe0c9c3bb8bf5033d0c9e16a830d0699062e1b3836b20c905ee1b3836b1162419443440d382a6047c789818302f60c2c05780d282ff0c342d8409588ae0252094c84f001a23b204ac129113a05fc094809508b2221c1cc84f507d6224c0c586a3064e17dc1e488dd076a42f442543c986ce164c71f840b083a421c1b787bb0f6645641e488b6883b005c0138025003e239c72d91590f7622c43d983c98cf20b5475d4327864e116427a83eb11260d9c00b8027004a007c1e485931c7e391c3698e37061a102c20e88e71162396c3de87ef0b9a04ac42c441da10e3eac405440b940623da1e4c8dd11ae235472d87bd0fde04ac88083c910ad0c9e22c83eb1c92426c2c9859511ae235442b8e5b0f7a1fbc19391010793099c43743279c9214fc29886271dea392a0c5c45911260d9c29f85390c461bac7268e430bf62e3204ac887025205fc1cc83eb112614fc29c809511ae23e42c9818b0c461bac1e488fc8317224c443817f02520e6427a8095217a23dc426830f029e23a40c58940812b221c094817f0732224c04a88dd064e0ed442543279cb61edc3b690e7217a239204ac17f110e04a41cc84f5012a13c428587b70eda439c193841d217a2422193c887025205fc1cc8893012a13d428587c30ef20d9c1b5843108c2102c2e585f3064e0c3c0a788e913b22092193c32710a110c60c58851083b164c30990da8317015c27d409582fe04a41f588872136107485e85030d46213c0c58af91126007c419809508c202d466d441d8a7e14e447f8893120a188c37583c98bf639421ccc8931206241c47d8e5b0f6e1f0c3b687790c22242c85e843110a620dc18789d904d621ea0bfc17f0d66062481f417f8562141c0948887112605fc42889071212439c006881b11de0f246b48761106905fe1588887112618b4471890b10a60e6430885fb10321e7c20e817f016a23c46b488368c5b0ac444388930f32212c42a90e70bf620643f7862c8f33221c29f81290a720ac431183eb11261e6457e8893004a007c06c85930322350465785fb016a20e23ccc507001a239446a90e71032206c3cf83c91ad2201c4174129859204a444543b589760c3c0a7805711d213ec4174129913221c444984b9210e1edc3cc8f75015e1db474f84f3110e0ed4410812911760c3479f890b217a3e8c42941299076214c094880e907740147be890a904312e484387b70f323dd40578a790972421c3db876d21ce1e6440585f70f861de40c684fb10aa1a8c36f8d950db220f418589d8876b226443888930972421c3db87990f761e343b683df07e20e644438367002e007c22d827301162184873883b104216641da836f212e250241dc399226e3c9443189c11075218641b886100d20012401c129100521c685b888e8a83194c32485408903130c24044319206214c471830f0861219e875904d21bd030602b80c08c5b164c316482389663dc23fecd231166345a379d0c9114517560a782a31eae1752364c017004e009400f882d0c1215da156c2ad21511846188869f0bf61b222eac90511fa403c45e45b1829e403a2a0c36706d6102a28bc4ff02b2062a0aec6a902b9137e0ac834282bb14140ae818a89a7080c26944bd94422c6a22bc367212d110627284df096110de0e6828883d7331c65b81eb1795106e34186ea87df08f458b41ff83fe1d321d4c5bb0c090e5e5858c4886cb17ec6a242e3941e0106576819100810b06370851482f30c5421b8f188083010420d817908ae0b8c4be897512f619e472e86e914120b5476082c10ff90b8e1b28457148e2874171841a86cb065c03d42e3832e18442638d691412292c28b8a3705c611045f48a3c85831db43cc845712f625f420d8611098e25fc28b82c1088225e20bcc041098e14640cb8a090c22106c0bc8931121a2494499894d125e0b544944179898e145c28c819714121844283817912ea296c50f8a1d02ee003450c8433142d05e62638519032e2824308841b075605e44be897f168612f416a83151d2505e626385170a32065c504861108360b8c0bc8a4b1eae40dc5124179823613f428384bd0cf20d941d48a49086628ec1cc80b502f10d9633c82d51d8226dc11042e386260c5c50f404180823dfc50a42c1873217ec83f8f7a808306447c989730322106c1d584c70a32065c5048123062e0b8c02082c106ca050c00e801510f22bf404540418322048c2638149008201c414443658322106c1d584c70a32271c0cb8a09062e048c16982c102860d9425e8e9286cb064443d836505110b060c8841b0756271c2ed90e90b62048c26384ff01fe043c1448afd1ad20fbc5208a3706de17545dc8e35072e0b0425840418322106c1d589c70246131c7868145029203fc033804115fa35a452086f3146d0b8e0c88123098e13fc170814502920434083807505c61aa4862833107db) (ReplayFast.packedGroup 6 0x2e0403e904d16f600bc0ee81f303f207f45c78b971746014c2bc81c1173e0ecc03786ff0f8a072415182a7037e2e520e0c0091d0e2e0203ec04100122e045d482a100fa07e40fe8b9717461a3472a8ba316a6128c24c8b9f07ae0ecc546407d8012147c5c0404180122e040d78009170207ec150881509ca090c35f400980122e5c0e6804080e70114541404197422d4c018804104a22e3c0f0807c808300245cb82cb16a62dd402880410ca200245cb820700e600c427184a3038609e40e0873b0e0a0d1c25283ab08c61184217857f054a136a252c03100dd0d1e32884e309460f142b18adb08c215fc217427996a607845c7807309ca129487f86eb175501065a9804103522e8c1a38ba104f209121a3cba316a600c40f781c10e761c141a38b7500a201ba1a3cba316a600c40f7807d83821ccc3e2807c854b157c32185aa84f3119c1d583b3173e10248bc4073975601cc5d041c1808208945f2855b0aa62ea41528ba280fb09641288ba720ea2e3a039c51316f90106039807d008101ce0048b97038207d45c7820717460d1c5a982790ab600c40398b490361070603981c0868f01cc0048b97040a07064e1807d83822d9a039cbab068e09e42ad866309ca07740398ba303c62e6435f8b8f0c920a2412880db16ea2d9c0478bb080e707745d5834709ce1394271846908da129432785af16061bac14490ff171e07845a9807301ca01f47b4443183c2229a1f5c3b308610d1e00482cb172d09e65d482790d6e2eaa165c35916f909e613c8ba5046e2d9a152c46b08ce166213cc27917510a86273816a84f32e942ab846b08ce19cc2b0856d174609e45cf803f174600245cb89c317ca08140fa873316a62c3c5c7427980122e5c0f78b53039b04f45be41c381de2df2004c0090bfa2df2004cb9900122e3c1278b9d068e139c27282ff094e09440c08b750946138c129842f174e129487f846b08da01ac15081cd038609e44b289ab136a07b42fd8ba31756193c4d842798bba0c745be80b5174203bc4ab41c395be266c28480b504f2253a035cb9d068e0b4c25284a7172a0b2c17482a51571002600481df08ce070c39d870507d615742a98b9f174631445b38b53006e014c148806a87d7002412a81df03860fac5cf803f16ea229c5d3825700110fae39d87050e1e00240ef846716ce00dc1f58b99046614745a98053052201b41d5838f07e202b228ecba109ca119c1e3838f1f9a102435f429181ba0a421f5c00903be01145a983eb052309545ba41c383be070a004c1df00121d0439a81c396ce3a240e0c233173100265ce82a903be119c00487590e6607047af81c917461474409803f00622e7c6288b528383077c233800100a6204c40b8b530aba2e8c6288b9e80132e7415481df1dbe2e7415481df0a4a07045ca82910012070a0e0c4a505a6129c0e082cf0a5117f61af8baa8bf3126489845e78e16029a2eacf310e8e1c6405e45b38ca6118a2d8c46709dd169e5848b0d00ae269a2d0c98d158e2aba2ccc5610ce5150626d84628a5f0eac7f942ab83860aac2d945178b7641d415582108a0b0ecc61544fb8c7e417a25bc3170b4110c601986cc883b15743f0440b861e179a160c03f05810fae01690a6839f01d40e743b589e6208a1b0c46d06c1008e01280228733019c56543778ab20dda064c0c9012907fe02181fe816f17f405b4365896e1f9a0d6d0c103590d8625390e08047008c7fb428b862e0a2a1a0c1d7059d0b062ae861b03310a4e6b781e91a9108867a18460837306e475b852d0022088a0bcc5571b7d0576207846106fe1042093c52f1ea503161a0862101ae049c56186cf1245025604a86a90a2e031404a815d1cc205e404a815d1cc205ee02b903682f3003447685410ebd031606290370129031604a817902f6025435480c50a2e23fa062c53f0a72188c0bd818f012a224c06285fb120a13fc86240c5818a2d44862417b82ba015c730415d9082057404a41798a064312069c0a3193103165df90c4812b220c04a8e60818303042c9859910bd030646f859510ad025604a827506ce425c060816f012a224c012801f01b205e40698197018a02d416f818f06ce425c65488ad19621a243e588a8818b031441c40d3832e05e41b3909701a60c642ea40d382de20b406986c9117105e61b39097115a3ff2069c0b5031e0b9c2a18027053e329c1748caa818b20cc3ec8940818321043e980958182398404a8887112603140698899016a1a1c398881d21ce064475c800d05622a62069c0d302f23e4c42041798322030444c40c581a603041498e61012a224c29f8539018a05e40bd884f10662f3c0c28623120a1bac1b2417ba1ba0d8440f4179801a088486e883103223ae2069c0c10526398404a88871126034c0bc800d044243744168f5702f5088641990b911d905ee86e8831058220e20bcc0b50d0e3a7c3b8830f001a2764110817a81a7030404a8017004e009400f80d30aee0ed445c40d38526227444380951cc2030416a889302f20e6406983b5898a0ed21ccc84f05622152069d0bd1209031641a90dd11fd03067308095110e224c00b8027004a007c25d80d3018213241da850f0f6e1f0c3bc80c5073215dc16a834c818b3a7c1878fa5018a20b2060ce61012a0eac06083c995da21021ccc017004e009400f830b061a))))) (q (q (q (ReplayFast.packedGroup 6 0xa7660e8c8d0072017c1d58d7f0aba0b047168e1f0c9602941148dd304962e4c1238cd50abe36c406e8e270c360a72052c80701c2141c0528e2706c21ccc39d8ed50e1e0cec66a84fb049638bc7cb8dd2814b192c40380e10a0e157c5c98dd3084a02943868eb11b7e07843918db0884b036c06e845f19aa109429042c19afe307401c83f7094a08dc160878703c21c446d8833b0667094466a4203844a19b2073c0e7011505e62bf82031e9d017e4058333101618940bc80e10a0e38b470f80ed0ca218fc22d8e271c5e16d402f8d7f0faa385c022872c80bf07ec021808b00be016421784eb02d22046099816a8fab32343ea81ed101f37f434cc13d027205b230ec0ed08c505e6646880b02f20ccc71641798c4a307407085071c3e194431f8e271c5e05e420a845b01b60a0c14280e919aa023c34c8e170cae187234cc54d07ee27f20bcc5b51c4e15d460e86991c2e195c6bf861b046e05e459e87328d3316d42a683f70d321e143ee85d2901b05b4121904d2081201e048808f100d202e070880d1016387a406c50708c6387a405c0ef1a59201e3808cd48c3b35fc11b861c8e970fdc70f8719878e385a2d0c2511b6114861288e2f054a36c219dc08f01ba029219bc2a91e59038687480e08667192c70f41859afe056e11b8c8c81c31684070833302b61684070827714f60cdc705901114b20c54558415b8b4203840ad874b030a3544405415b81c216847aa833b1016056419b80d7042e056c2904647900e26ba19dcbb3176a3e2a070c0e11022038438c80e1101a2064323833b1c1609dc4078ab1062229aa407c26d101d191e40c80e1101a09dc136897704aa382c323880f962a25544078a08903327040704813844a0a22406c0e1101a20460c48d2c901b2034405871901c1203657b80e08e33061469646478e322c041868ad6818b054c06240e181c2191c8748811131a203440387591025205e48c8a0090272ce40068b4c90232634406814f202a201c18788111cca2aba408cac9001a2b523ccc2291919038687480e10c8e34b44088799158e2c5459c875915dd1e663cc8b26902326bc4d089bf1e1226f2070d0e90c8e1a8c35e86bb0ace20447ce8f05131a34b40c68c8d01c22cdc4af80a3148903865638b1515de038456448118d461af435d8567131a34b40c68811158e23ac476880b0c421aca408c6a30d7a1aec2b3890112061acc12b8200901f028c646480d95de003457f480b88be387a403cb15001a2c9a402c31112211ff66e982311919168669685a115251f9e5988d2a8e17089473786bf1dca1bca25acd2b0e1633e21a0c68506810d966bd8c890452373a18fc3650969074618f81d08fc3086c12244d389a63072393c671102118062bd81c70e4e1802349c2d50c850fee1fd86928dcb1b943708ab48c23184483c45098a9a142227dc0e909f50d860188360894b0fdc25246fd84862c42011c019004502e626186fc816f02e405b40e581ca226a3e6c1e90f991e6e0f2879a8fb3024c5a043b980ce0ee23e5c34515f11f2677983d88f3f0ee4002411d82120472306c5010d0a1832159c6df05651e665a68aff0eb226f236bc36906d619e2100c2010dad1bf608886fc8f030cf48ac8ae10879156e3d3843c8863156c218476189da25423afc4c921111d6618b88428e330c541888abc8e1708dc6224071824201c40a447018496374a366c55f163d0eee2cb83ba87bb0c341ee46c98d461b72359c80d0bc63bda30ec61b138510f631080950c390ebe07f83ae810b1324042843c8d5b04840a446aba23e117a17ec4e909d60bf22fdc4e90d7510d621a90251aaa17ea321c4bb0c851a26804850e89170a543db850f0916122478b4679885e0252323c18f1a59190e3e4850e8c5b18b43218d770472316a321c235046e3212316cca11b1e08cc710462383c62fba191c1a5034e0c8a30dcc1d1afe07bc713461580a615e4831461387660a9a308c36906d6109c04a444386d20dac04a84431f29183e2ae88a68c171e5480145fd8c2a025430545fb89d2183c7a445e78a6e1a1488645ad898616b22eecb311a2516b67438b451809160e2c185ac8baf056417f44d58bae135468045d78bae347c0ef8cfc8baf078c0f38cf68b572f440f18bd28ac313b4833452185f2148417f452989d61e920e6c7fd116a07341758d088a4b3c9c3144365900a0d9228ec555094a1e042ec45098c4e175a252c55500720dd221fc56b04862c5c204843e8933179c380443f84861fdc75a81fd07b10d862a981ef17c90d1e114822d17050b2e29590b0854f07a414e42a5812207841148516853b00b487942918aca07f42d5427b8aca07f42d44279981e2fec1788c0284031aac356861d20ed073645a8d14837f06fc5f841c98026022a0e1cee1087e260a0dfc1bf1b5107066eb8dee837f07bc6a5407da1b20252035c55b0b35010602a80ba805f08040de400980122e04235846d00822d4c0178b67173201f40f981f904f609f45c78b97037e0a7c1b08b9500d60a9c1488934837f01045a98009170201f40f98b8f00a607f45d1802f03ba2d9c0168243174a139c272846b08ce11b417f830105220a741518f5f0e821d1c3bf87050d3201b45cf83ab0fed01f60048b81005e090c27286bf00122e04273881502d500be0048b8100fa2d640208b530012) (q (ReplayFast.packedGroup 6 0xeac23143cd81de34aa1bbcc4501ba32aa02dc05b09f106be02981ae86d3095437c436188c20bec231435997f6305c1188bc0814f150c1b5843d014d0cce19984d11b3d0cce19981e113a635aa199cbe103be3022115cdc51ae208ac70442218a3e44f20dfc221037d0ab66688c39046e32d2110c22103c607a45f042219aee30540f08da88303386c6ba823719050496092818084133a9c1bb40ad811e0882054c04b0821000e0548003015906be016806c81cb120481d40079daa001a055c5750af636a2053c3690cf102361d5839080bf029c02f81af00be0fc404680a70156090c2128c1d139a389c12982ad1b6102ae04680a71afe02ac0ee82531b62078c0818e26817b08a425240ab9afe029c046805f07e202ac60e80e51ba6323401b8229094a1c347588be50332154c70b8e2704120f2c5af40ab9c3e35fc053805f07e2102470b8c8d0aba03946e98229094a413c6df40a79c3e02340538c1d0666010c05581dd00be38b405e8e27191a0fc40768259049a33546e9808f046242a43a9870f1d7a00e438c83608157023471680bd1c4e32341298db10af2094c6d8825919aa09346e985b904622472053c0bd1c4e02ac6d8805f191a00b41f8835919aa023c06e80a70e1a1bb40cd435984b20232156c3eb1c2d02f6716808d00be18ec2bf8c8d06660a4405e808d049a374c118809100be0fc401682ac8667017c6468e2d07e235fc11b80e51576374a072c24d011902f660e81790796104a055c253011b017c1f8808d0156109460e80bd1c4e03946d883eb07dd088601680dd0839039605e8e27011a02ac2128c1d0486017c1f881f31d6a323470b87e9100e15446fa80dd066502f604680ab04862732055cd7f015602f466a824b213d02f66bf80bd1c4e03946d881e30aa638bc6468037114d03966bf80ab048e427a05ec0ab1afe427c02f808d1afe03943918db10c8a38bc1f8824b19aa01546468807006e10e4053870d0e121bb43898f31017a07744f081e1082a307470f80ed079e42bc1e68359044110e632280dd183a387c104914a830b12948278d9c815702346bf805f07e23234403803701561c340c283ef9c2e06be2048e1e830b3ac439040e5811a38bc02f83f1044a08fc6468dd3100e16ec55284a4811b02340728225035e061471640e5811a08947178e2d01ca1ff460e805f07e2091c6d889cd1c4e07a4646802d0496335406e808f0839039660e8d7f01ca36c471781e11c5a02341158dd30062155c12588a719a90396716808d1afe08ac1238dd2811b38bc71685b500be0fc421c8e270aea189c28487d70fb63b543d78ea70932134c60e83ef1ba6152c7cb860319aa023420a80e487df07ec1f7823d0ade15c47188e171d56147c67844d39c5e017c1f885090fba1c3c3eb87c509a6066c6d844d380be0fc41238dd3191a024401680aa893338bc02f83f10a121f5c76a87c51afe12646e9854b19aa09446d881e3000d129601b8ef08933017c1f885090fb63ac46bf82471b62078c4e28c8c887338b421c84d3191a017c1f8802d093207f411e8ed6887338b402f83f11afe323401b843909332aac6e942ad855a02aa21ccd7f00be38b421c8c1d191a00dc1f882470496335404780ab0e1a3ac44e289e102721f04678445b841219448a544399afe155c717845b1ba610e4018855704a2170222dc557048e10e66d881e10871071e00081c6883b3cc48b880a681cf01640734179879e05e21e0c02d011e126436d4361811601746d881e7101d05e631c817885830144774806c853b18cc7ce40e18ca20f3c30e40a5883a1d0202fc29d1c2e0294160805e814b0a7470b80a501c2090c74340a5853a385c070805f1afe323460e802d0ad20eac1b08e1f014a0f142a98e2686c335fc60e8225045218d46e98e2f0b8a092c5c9800b19aa1894713861b0aa615d436d90610b39038614e8e1700be0384160c3c71c3d0386716805f053a385c64682c1165e0a7470b8c8d00be0b0460e83ab01c2141c70f83c51c4e15341b08cd509f638bc31387cd1b6207cc37d4361853a385c2b8804b191a00b402f83ab06761c3438186db03ba3a12160cd7f046e307401683ab01c2141c70f83c51c4e186c1b0873b0e1e0cec66a84fb1c5e189c6d0429d85820a741e08e2d084b15ac1218b1687830b0414e805f075632343a58e1f079e389c59584a50f0a1f742aa80e10a0e1094284808f1c5e13ec66a42c1991a017c14e82c11c5a35fc070850717662ed429082291ba6387c076864b0782116c22f4521991a017c14e82c11c5a201c6bf80e10a0e2ecc5da8e1f01da192c1e083cf08be389c22d8dd30a4238bc31f866d03c61682336c5bb0fbe066231fce2f0aba323401c85c199aa152c3a78eb10b35148627d825319aa36c40f18add0e66066222dc23f1f1609342de8400884b00e44ff8374858335fc01c83ab0e96129411b87870e22201c055429d983a323401c805f01c2141c5d98bb5053a0b04121856b0c6a109432585f5101a3e2c2e085c301de0ec435d845f02c61bf4519911f19e209446fe8df31b621e6c38f87f4884b090c21242c1853a3074646803900be0eac716855507ee12943c287870fa21c4438382c1044a08c46e982471b62273471381e90af21b6c2ce8cd50c4e0984717442586da27341ea42c1867602ac66a80910e01) (ReplayFast.packedGroup 6 0x9140538775015e0a244298849109a211c42284bb09e20c0c1ee4289828a0a2439788c70dce22aa122c547119e231442782450e5d0a260a2801f004e009400b90b511a6234445f84bb00ae1a2459888af1e7621aa135c0950a8e18841b480a6825304a44814265915a125a122c0af014d083e135814483af02bc36b41d3a21205120e4c6b3028d071604a836706d62bd20d9c1910bd90656131850c828f091437981448187063408980c2828b2bb45098973028a05ec171414592e605145038a1305c612ec3448a04828b281c0a28195065628240a38a12832b05147be8a10816305640588168828b28540e481b3032a28341718a13203228140e28a0907fa0c5c79789c30986043c0a241c585c607245099019140a065426b8a0c836707140d941c992e607160a98195141a060c3a84195838a40dc0ca41c5830606ca0cac2e3096613c428587b70eda06545048a0721ce284a0d9c2e312e6015c5094195831e065417184f1200a40dc5034195832a0ca44b94195940a0b8c25984f10c0e1f4c4b94147a2fa1dca0a0c20f1de6177a088c19107c1026e4a9809b1b2608bc6b1409b844e08d46f540218042119c26181230e063d62010c5370172026c010829f0036044208ecc3303c236ea010c0210172048c2618467023a0cc435486850a7207241d390850961008604d85370282451c2278020828314ec29b852b0282074c15982890bfa075c342853901721aa408e833107da0e9c2c7864f215a1af2010c53b0a6e14ac0a081d305660a242fe81d70136130c23381230c1a14d48a3829f1dba006c010814701b2088c15b82648137048c34287430282074c15980b9032a0a2404d8fe3212d026e0e982b30282065412a82490a7614dc29582890bfa06cc15f84cd0d0a02e437989c30136194c327858f074e022c3cf40fd838a3f3c0b5409b8d0a14ec29c80b90246130c35e90d509d2110407e809b060d06560d982bf03a61a1405c826d04ae16bc0ca858e83671a1409181b28283074c15986850a6e02e409184c305be0b341aa82c3124e1ab40a042cd85be048c1a042c386aa0c840a041d3898614dc17086850246074c16687e3228e1ffc29d853901723b22159c1230a7614e433241b383ae0b320cac3a7022314ec29c810f1d9102e60ca812308ce130c38186850962162405c8015002e40b4088838b1dba19bc15981b30fe2004c00282c3048a1adc6f38d8d1b7239341528c9e8587085c1dc41958986005400b902d02220e2c76e866f05860aca05cc2b302223b74337838b02461bd410780b9002e00540ca834f0ccd065623384c30246005400b902d02220e2c76e866f0e060acc0d986f5041e02e4009860d032a17ac32983fa832b11640ca845c87f7091424a83b98492179a1a7c0ef0a2616ca0d9c1b30587152473387e0856704441c5820f08ce048c261867905c21c0c2c1902d0fe2005c00a8acd0cca13ac15989c305c20b7c14482c30ca6192c24842c3800a0ee416182511ee50ace0888edd0cde083c05c8acd1d32130c8008123002a005c332867905c2113c37a81910716119c38185830cc60b7c169902d0fe20a2415984890b4e1154323861b069e1adc379824704920b4433a83fb0e0f2adc1fe89908c8f216c181905d14de23d479745a78b4e191c25b84b90e3213cc38347199352015c58c47078a161eec3d9900315ca40144d944898be212244f589f1158e2592244c711069e1c1c3bb848917ea142c2798bf713e91c4618189ca8e0f0d3c3bb8bf507f6107c4fd43fb89760fea381c4e115991c063808c35047232e2380c235046630f237ec6fd046a08cc62546fd988208e467f46f99626313233cc4c30cf11296589909d09491ace126824b0dad1ab653882cc8cf3044483e466d907e2104014456186ce309404a41db8be6419c2b0816b1f221b043528d5503b5199e7a4907a8c7f015c48744cd89861bec816874d1675074626681d080f301e4895410980ea1ab207ec10901f9098e279826288ab263422a8aae8c77376c6fb4615897616547a0850e8b33049c2cc45f1902e25b210ec78b13b627bc55941c9911208720a3c35b1d7e051c00d81c88ba3236c28540a78a62029a0e7c0d5039d0dc61b8866708e5073e1d281ce877701a41dd431b8be20c6a290c30f13b10f0606e83c0886b10d43ae433b88da1482016c02d06750e2e338838a886b42dc21a452983d2185221fc43f1f6114761218528890b0fdc28e438b871612121a5c31706950ff618b83fc896f26d402b8b2c86970d2c1fec771096e3a7c3b684cf099a4332026c07f00990cfe19f880281bf028c2e880df0f2e0ff231cc317121d0a2e0f18bf882bf057c14546339532264c0068ab68c3b086487a414582460b840a2444d889a104a301cead044610442968fc68c0325944f989e285170a2c80e8ac48b43255c18dc5a112250a2e145831b132d17c618b88048b83095c16340d38ba2034a2d0c31d129d15ce66f80dd1935155e63680dd1981150e65f82291969137e26f8bc08a43055427745098ae60c1227cce1918260ecc70644df97f608a45f044d382a6137a1aec169206e0d721a3c009068e2da2268cd77190a08a46e544af9ae237141148c7e894b2c4c62244998be21aca1bbc37717a903963a6804b102a0392240c5b50c0110e62578762883b37247038c8287df))) (q (q (ReplayFast.packedGroup 6 0x3b9c249898d0f962aba141c5490926151c4c9896120ba0a0c4c883491ef115261a2849313060b245358af114dd151e05382de87cb14b41f2418584520612110c1f904410ca601983288a8b06440134145807e1c82067c0cf028914fe0d3865d042d14f613384ee8a3b100428e4221844209a226bc26909ad0c8635183208a770424013453983c62fca209c0470406104a29ac065005114ce1a08412895316ec0498214893701542ea42d19a4e311c1198cfa84eb09d436e4165874a099a0a1c49b0952050a068c68305a1032e0a9897703060344065829502c914c655b8aa9210229ba295c9490c7224e2294c6a90bad149e13881ba88e718bc6b3850e87cb14d41f282c2865315441d985288317162c239407180e2062a112c2250651051630e814483b7076c0a2451fa0b20512134c2690289147611286028a1308942844221844a08821aec22506b9142e1128be689eb08942d6429d844a0a7226bc76102890c1e1838144899b419c0a242cb844a0b2a25ac22510cd126628e8144860b08941824401844a100221bc225086d1256112851e80170894005448d844a3e72244c2250c6911a6573814488b308944e64457844a2d62225c2251dc9110e24681448867089429e43fb844a412a1f6c7a102890a0e141814487bb08948a443db844a41521e4c225227d0b5e16b8144877340ac0a243b7844a42421d3c22520990e6e1128eb487170894756436b844a28ca1b4c22514150d9e73b814486b7178c0a242438486051211ec23d028908fe11f81448437086c0a24219843205120ddc225037509fe13f814484db09b40a24223844a088a0dac1b5028909f613e814485e70bcc0a243418be60512197d03902890cb636486ea86570edc0a243298a3e05b2193c9d713b6015c4b040c384d22d6406142c5983a30041168bc6837337ec3468e20818709a40a282c52122030c0dc835f160d030e13490911cdd001e3e28006802f005c0614325802e0e6a191c0170cf5049600b81248643005c3934307802e1262100c01704010c0e00b8f4485c7005c57440bf802e02fa16fc01710d90b5e00b9140859b005c7ad42c3802e3e320b0c01702c10afe00b8ffe8567005c30b4295802e1cfa144c0171ded09d600b8c2c84d7005c7644267802e3a02132c01707b5091600b8e68842f005c2a44029802e00a20c5c01705ad06060c5818083af386411c8c968317062c11a823918b1073610b8144839309340a341c59ac208cc63941b38366089c3cc41b39afe08b4630415b82b635fc63082391b25056e0d9815b1c5906ce11a82331949062e6c582331931061e37e84b481932e1c5c484ee814f029c064888482ff12ec18b860a8253048c16840c981922bb40bf8129114a102c41f417f819205fc44f8187025212ec02b830f0c861a241698f0d10f905fe0bf80c9819222020bfc89f0d4622540bf818795da20fa0bfc1290a8a14cc187817f10fa190c16987808253225c15880a7025222120bbc64b028d04a644b88a515da029c41f889f001a2bf44468829098e176c0d9844b112205dc04d40cd84ce0512064c6a9147d029e053883f0646220419788a50916065c44b40a7865a0c8c44081a5034e061c0e6409b813603244c7409b814e2ab4874819101350326053811b1559026e0538aad0dd2029c55680c915662bf400684c7128a2a542f68a9f016a458c04d40c9814e1b9455640c19cea0512053c0cd14fa2bb44c780c1156a0324536830f0d462acc5788945014e182452d82f7153d0336576898f01822ad4053832b14b5029e576898f019229b40a783191f4a403c74f8aa70f6e107c5fb80a681830324536869f029e030453e8527200a1edc27984f1152a2a9c3458bf7151503060608a5b019229b418e8ab31ef2206c5fa84d713cd03260bd8ab28183406455940a795161a2c54a409ba06e29b204ac35b228e197c35f407d84663572013c01702d205b40868e80804b058c252401788ae0f240128507014e025400b890b001a026c4794017879200942838017012a009c469800d0136232a013c3c9004a141c03e8095004e231c00688c1013710cc2ed40278792009428382950ee214840a2818b114200344474025802e01f457680a7004a214c424884d108e2154066884e804b029c454801700fa009446688bf2102233a012c07d004a062c0a28027118a02161818758804f01f42058882804b2bb40948263002e01f480288bf118606543ad87b70bee075c247401f81360d7c25e4017810a2bb400f802700fa009400b8269216a03241b38095204a0514298826f064a06ec060835f094903060e280170a6209a40dd8661028a0d1402f86f90c62030484d88370cfa25ba064c2690a7e14c406482770be9032613480170a620322042c2750109032613781bb039102160c6856100fa2bb40538095002e02140648e5d0252098c1228af1118e4014485424584c62bb405388531092211c42a84f50f7d032622180c90dd505c634686688237054c0c48168814f1a8c04a850108d20dac277814d217a01f4132832f048a029c0c58128814f09ac04a85470c42029c8ac80af05121edc74f81710566046c45742b38d0e397c4554289833e396c47d426b812a005c0138025003e214c424884d108e396c3e18779064e0bdc2bb4245865e099485e86a304d61b7c03e8547028a) (ReplayFast.packedGroup 6 0x12ba038c1912286016c03880a705ca02540ea8544812b131c0c8851900e2176c02d82e502460254882816d014e043409c829500ca426427289df15c502560c8807100b60954128824b206e02dc21a8095025219fc0b4814701ca3d1a05bc07105ca016a038c05b05620b840fc807115da033412a824b088602da038c05b014e07e40fa820500e203340c88f1d021a12b408884c70a32176c0b490370a8a051c0ab84e521321472038c05b014e07d410290f70a89016e0538545098e064428c80a7086a01c415684d5021a0ac404d85db09fe141c00c81210212257427282e3102602fc22e8a7101ce11042e58169206e1ea4273842f00b617dc33a82d70c6608740af84d088831afc29084e90d4a110421785c10b0d135605380270212204c1a09142855b06440538435022243a435b9105052a0ab426a897115c513562928111098e064428c859909a914960538191098e14ea26ac0a7086a131c0c88071021a03fc088851901361d3488282e3055a019c53884d513b6273c4ea894b13a114867378094886b06440b643af886a0eba272c01b074a3bcc22e44bd897a0332181c6bf0d760c0c37544d9864a44a401444d18a4a1b2a25bc6e121410ce619c913a86370c6c48a85a0856f3afc15b852888971aa422544a78ca619240c044a18e322c52247cd8d0466327a23ac65302b511b60f48d46888714a40af443b887636640f08bfe887707bc0f18bec886b10d46da81e1184110d60f78538875f0ebc6c1440b83d233ca1d7cd4d03d22f8a1b9ce6f074e40021b8cd911aa607a45f5412982520b920f3c1e703e22f6a1b2c4b7165106be1d987cf0fa21dfc3828695014606ba1afc031114d0d2e48d8967016a27da143c2a1050e0f7412142878542139414386bf068b033440a42878542139414342df819a1bea113c22716c50b561a28d5904660b520c7c26905be17140c7835c860b446c800816b09ce0c121a4c17b046632ca1a2c4af045a0b5216fc22504d209bc16f431d863a08a41168ce6863b33a41198ce485bf030c85142d5895e31ac1138c54838b0d940e2822d044e317a164c697223d0ab64ae8294852f05b481f8287874e1afa141c3a501aa10a2112c26f06be09a41128173044a0d7c1348283050b17141ae428386be1294134427784da06ea120cd0f1a4e089c67d4225844a0902139cdfb03ce36aa112c26f06be0894134426d808e05b2120c35f030e09a211ac4a7094611b429a422b893a128403240b7816e08aa10fcc99045a378a0bfc54302f505ce0b6856b008e06ea03ec4d100fa08b40b9417b986e30d41138c3882e7089c62d414b8b8617ec2b388c8823708bc6524119894a0c140c3407d80fa31ba08bc7010559038e1ee816c816f02dc11782271b0902de6ac82351bb1005e13b8016810f09041ee801100f740042004017802e02dc53a808700f61b7c5408a7f15da26140718a6122c602bc05a8fc114ed038e00b80b714ea3a9453d8a7f15da05ec4c240b7802e02dc53f8a43002e046c53d40b7802e02dc5768984816f021c27980170dbe2a0453f900500ae1eaa043c017010e43a453d4087802e2bb44c2807b014e0b7c5408a7f2032015c52780870c1234cc53b8331086a29848598a74810f005c05382df15020c743d5407b816e021c00b80e314fe01ec249898481c7063404340b7850e021e00b82771271005e14180170a8e021c4a4882710560d14576890f0a56251c25d867700ae038c49e84f3211a40143db87b9126e3a7c3b6848f0b4a39ec0ac8efb0d8e02bc2fb875101fe136434d894108ea3f240b9837106e624ec08b8e73016e24fa071c283002e021c576890f0232251c02b8547129217a407182d31e1a25042789005126e3bec1d78e6e81c7015c8a2817e810f151c0438ab7010e038c1418547014e015c0a58a99083e1f0c3bc903702d205b435c81570c123cbc55189dd035b073c14a414b8506038c02b85e9010e038c14185470bca40dc55186b90c11021e07183170506021c057848f0f6e06b40a5908c835b0a0c0718087015e123c3db8bf7083e187c54b8aa108762a32043c28301c60ff430f8317035a087c290834d14de0b4c08c8aa106621aa42eb824d02b21fec14b8123159a43e404384ab0ca610b210fc11905060cbc2058a6e835b0a0c07183fd062e015c797828304e609b41a590370e21038e57682830a8e264c13682851312107c3e1877901c641744ec898281c709b41418aed050a2624051841f0f861c7407180670f8e02bc08c80a70d520cc481b90010bae04340968107043e06b401490fb130d0a16576854713260a0c2f489910d5e260c73790010cc603fc087858d131506b6576828317ee1f0c38e8f0b04e625820b3c99300ae2ada08cc5470592297c08c831715da260208cc2c914ba151c52f826d050a0a0c47a834d1e5e27644e48a4d15da05644c0861f00ae29540b387510ebe06b407f8a5712b60462164c26d0a8e0a0c57682c9062a0b5447a870685ab0c541a689d905aa29bc4c8901b230a2aa2164cab70dce264a142c5470506005c4a48935128e0c5416a89e885072bb42a382c915622abc00b8943131a0a0c18b8a9d016a1fcc3b88f2f0e550a0e2a382c91562263422a8443010a29ac0ac81ac802f005c0ac818d02d1005e14283490a8e0d140538017031a0a0c03d85308693)) (q (ReplayFast.packedGroup 6 0xcac19c805b028e02b46af40bb84aa1b22056c5ef014e17841448a9b025e04443518503080a102419d82990ab61e9c364821704aa02ac23083a31f6502ae2648089073e0afc1eb408f814e12dc24b85e1025d016e195805b031a129202dc32b0b9a044202cc2890d91010e17582a9055501062bc8eb10dda071c79a4035992a08b46ef402f9bd208b4651402d80aa1202001cc630462365a000c0011c52095c00184b71c12000c01680011c520f342578d2b03120c6c1268528800712bc0018e2d005a000471483cd0222095c704824d006a05bc49c802f0b9a44ec2a74035800238a41e6825919a209346e6809304a636ac02a811103ba00b43ec80bb0af21c5c71086ed05ae00d2001c02d000238a41e6800302de095c12c8253049a38246688dab1b9a015404980bb0e2e1c543768213057240bc29181cb061a24e2001ce2d000238a431e83cd005a0004714800304ae0934704802f8a520c6a001ce1b000238a400183cd2265000e1f8802d190e000c38487131daa1c34376802f000238a412b824d008209641298e091b9a33446d58091041a01542bc83190395010601680011c52093412c82531b9a33446d58091008100be02180011c5238b4710802f07e200b41e68c8700061c34376805911b21b4c3688e090d7e016c0b581d5025209741308dfb1b560cdc668405b9f9e0f143c740598c6e248448f847d08fe250472d87bd0fde18a2021c0011c5238b471081dd08fa18dc37b856308d100be71680011c520f3401781dd0c7a136c37d81c8805f010c1f8802d000238a464380030e1a1c2475880591af2094c11e8dab1b9a2b740174059806e3cd2021c0011c5238b431e83f1005a38842bf82911af2321c01b81ab000500d619b8dfa805b12bc0008e29005e00d4643802d1b56000471480dd1c3634ac60b8059047a07ec0bc8e2104ae010c09e8272808738240008e2902f238846e6804315ba1d943a68e2b00b604f46fd405b85521a3416e4059800207247144035800238a41e68111006a305c0fd81c8806b321c0008e2901ba00be12c8cd0805b00041298e288003386c04783cd000208f40168c1703f612f2016cd2b011e00041238dab047a0f34257811103fa388401a8e11009615c4643802d059a0162016c001190e091c6d5802f07e2092c016405984960a9c06e8cd0806b023c000823d079a12bc08881fd1c42091c6d58345011e000411e83cd095e04440fe8e21076615440fc82471b5615ec01781a10bee321c0f681af03721674716910b1c5618941a7845f0dd615bc1258249073a0fa41449120800300bc0478dcd000207e40fd81fd03e6305c7108dab0156014c02c90750e8e1d2438287b1006a38442a883b30b3e2cfc0dc8cef074e38aa01acb2f011d00b60568cd0800312bc2dd83cd0222321c04882110e9e1d4c376870f005a305c00086f11a5612bc1e68e2d005a305c2dd8111190e024410887550ede144c32980e108be388420a85750c0a1b0c3754001805e0f34000803500723c3c6778e111b560f1c538402d8b760f340888c87012208443a9870f00b236ac128802d19a1016601785170122321a017cd2b1c36005c1e68059095e00bc0478043034217dc045813d00b601dc1b0408b84ce204202cc08f00b2022c11e8dcc811700bc6688059182e321c2a587530e1e00b202cc1dd079a12f2017c08f00b2305c0ee808b04a236ac0f28dfb005e159400b85a8805f0f3404782210222305c1288dab00a6116c6438537049609546e68e090b760244108874f0dda072c15182af1be241b4017408b80b2305c71081e90885016670d8c8703ba023c1e684af022208f46e6809104a2023c0ee83cd095e044411e8dcd00b2010c04583c71c220f3c71083ab04e63e5c0ff81390e9e38ac1048cee88b715ec221c2511b55023e047824b028d11061738ebe811f33446bc8c87028e386c2208443182e194402880dd006e023c1e682471b56078424d8f31082a1d1c382806d075611741f880ac8887116c220c1471af2388422181e30881110e0a382471af238842a98c87006e110a25ec111095f089471644518756277a221c8a71b5511061238daa879b0f3470d439193be05b2166c3ab07660e44708411b80be046c6f5823918e9046e116811a8287119c7e88f1d0286130c16684b085270a2425841e783ce1a04149862317bd0a4e0f78292883b011c0174109865e04220cbc19700e1087e20e821f047208bc63644358cde19c410b42018c9a11820f6c5510401079e34081ed03cd0ee664c8c970c4e326a1a2c3f107d507462be84cf03a10b8e23385a285af193c103881285ab0a2436e42b7807215541fb8ec6855b193c2284205802e026a100c3b30af206bc2cf41d5828e06461d38344825304a40fc80cd014e04d4087906b025e0d7425e412f8ace1adc10082890f3904a635182e5025e1a0c8ac833d21fe093406880f7056d0466338866f0042085a088c017102504261dc90312001039e26683411f2103966e882291915038e835867311924122038c071041e02fe0c884ff02d240dc0b6903f09ce10cc08c40b789a602da038c05b098e064428c85db09fe01c405380bf220a0d040b4816d0a8a139c086812f09ca12c416b80cd05c902fe0c884c70a32016c03882b11026038c57682e102d240dc0ab84d3080202de0af809585aa) (ReplayFast.packedGroup 6 0x16c03d80190ad20e1c293801e80b7005c088807b0032119c2b48b2f003e01e424483db1192170c1d890c302a63a6402d808f04ba039412a82e1058d039626f811f06ee05fc00e80dd0d5631a428981b280b700640728017023e01ec2b48b2f00b6137c0bf8489119200742e186ab0dc2428a072c6a304b2095436c86b715b101ee00c8569002e2e4c203840908ce017c35a8baf0a1100662b480190fee0e4c1c68011009201ec00f407d80fa304a070c2ad00bd01f600e8ccc8077365c1148c628033005c2b483ab003210241e28b93150644947d8807d09be00ac01d8c5301c2047c08880dd03ba04a41288d4b0336014c037c7470e0a01ba070c0ef19f100ee5c984df00fa0a741d5855303de038461f803b01b603a4160817e80772e4c03e84df03de23242e1829d02be0944631819b0e82428c39a86b7007603920afc11f0d560ddc28990a281c3071403e857509be0eac18e822901c2374435b90a281c308a40f7855300761ccc39d873d0f8a1c143d886db0b3e32fc34680e91b8604440fa819b1b2d01e65b58b9b04522e1200ec0dd19050066194801d02ae0564200815506fe0064129801f0342099c779843f04b208aa00ec01700be1ad459784070bf2017c1f883ab003e0694125825b1d52128c2358b5517062da45bb83d9048a0f042c282ae8033005c194805f06fe01e435a8019003a2cbc00f401d834a099c5d78bad1d51006635a85e106fe101c00c801d01c2007c125822302b2091c11a90d3213103861d086b506fe15a40dd81f3087e127c1158809037901e602f837f080e35a408884c509fe178435a815f065614f486180e100f210040fe801e8657128c23582bf07b10ca600b856917263ec46af4325880a0c7e35a85088637112c35f4317888e0182189c513059d0c0e3138c191b5a2cd470942ff97aa34a41d98d2485e715342e942e599020ca464242dd999e0ecc66542b3856610ba16cc05305af15e40f1906e859f06f4166c6a30d7d0ae66768e0f08e23892157c1e117210a6660c8e130766388a149cbf11b4a0ecc6d4429187aa13e4030411f823e0a4c81b4203876601820e5c2811861047e157844f0406047c0cb8947126e072c148890f1286081449e83e122fa107c4a08299122e1ee43dd82e1157e39ec3c6831f00c10abe1018197128e24dc07f810f12820a4c0e58aed121e250c102893d1f9245f40308299204e245a149c1970526251a101c197128e080c149c1830521080e157811f02be009c351850307c2080c0b4834105e6139c2758ae302da103c83589df06fa0ef41e182928407006400782b1003e080c1fd86be85631004111906b0d7d047e08f80a7143604f208fc11f032e0a444a3413d8242099c09e8168855f251c49b82af1292072c4ca82af1292065c0e582b10502076a158c99909e624f2157c19712850aae1ce806085331b9c49a42918c7e250a140c0170379030e6ff81df1b6d023e061808e816f030c05b427381860c0a137c0c314cd09b606184a084d3030c1b240ad818602b212fc0c308350976061843684b7030c5a8422781860b92088c0c3022108960618a748443030c58a421d81862c72104c0c3164107fe0618ac083db030c59141d5818629820e5c0c3127107260618a7e837b030c3754177818626ca0bac0c3135d059606189ac829b030c4c2413b81862a0208cc0c3164d02d60618b2881132f640f7840a810b05dc6af407181120182031cfd900c30814576898700c601841588a8880c306f403083130d262a32030ca5100c2018e0388a8e80c3018c7bf808500c1018e54680c31efe2a245788062810b02143518119137202d44ac41198d46021454484bb0232143c3de87ef0c4a17348ac896f16b5046635180851512189402b85cd05ee16bc1a584610b2a34da05ac0b502e901860308085027605344c38a8900ae140c351895911c2072459984670986043c56c81190172146c4fc83e502ca097a0e4c683151213c4320817585ee2a120a6c13b0d46189465682f708c104ee06180851512261c5788a8c80c32a2403087a30f86143c2868487099610643488a8480c31cc409181bd010a1a0c2818a890d46018403180570d0e2bac0ac833505fe400412d847680c702144c34061824605a40b6814d09ce055c053829500c6018409d82cf061605d44c341c78b96051a042c33f0d461dd2038ca8d018606f40388084837b030c5394085810a1f2c2498986810b030c0de86c3040a18943758a89130e015c81b9041062e1e5431286770976198c347821d14c6021406641bd840a030c0c189770d86189437580d70c4a118469f41b98a2630720d7c3f7076632120d5cc1107ee2f020cfc26d037904960a98124831f030c53d412b8186296c4e48a5d05b216540cf84bb0c86185423987bb0f7a0c2c33a85cb0f661fbc74a812b0cc617dc19686c082f70c5c0bd41898186293a0bdc3fd069905e607784a482bf06840d2801e827b04b40b5410d821a041c067832522520a5209cc39b02e62b8a061c18f044a09a413780c302b504be35f83a702d504a60bd817f045a0d22070c3e70fd9016621e8058815b1b54300408f82be0d0c04a401f803e016c00b808f015a1baa004c009068e08b411340ad803e01c2047d0a30655007e195818f003d016e02d828106561b8c1aa86f880b70cac252808f031a)))) (q (q (ReplayFast.packedGroup 6 0xe406d8111190a01446458567003a02bc399873b0f8a1e140cd869518c60fc412382531192170c0af405183ba15740d887330f8a066c63181f502e231ea01cc11f00de047c05780f1031a047a016c0030302000c012802d00f2051c08f80dd0496045a016c0390032000c0008055006600941cc806d00be023c1d5802d01b603a408b805118a6051c0008247049a318c02d81e1036e41d2016cc53028e000408881dd03ee09341258c6300b6045c01680a520e9023e019806d003201bc2a0406d807200cc036845304e216ba036c0030236051a01cc0190006000402a8147004a18b41d98061007201b4229811a80db0064001862d004a000402a83b3028e00cc036406f81de311201cc0030c5a009400c800100aa0ecc0308147006600e4229806d80be091c0d74039848e03d2019c003006611d401c4055990208dc6b94039800600cc00c82910c9e056a019c0190071000e00c8003006600e63258645052100ce00c803300da0152019c08f004a00e4631805300323204019811103ba07f4642819b076601ba036c1a90006172c047823b0eae1fac012803918c6014c00c8c810066036c0748c39012e321417283b303d201b437f87c51e6218aa04bc0ef03fa05ca047c0250072000c04b845900320a440938293011e03a416e408f8032047c034809d014604a4707808f199e372c12c8255053216ec83a87410426085417381c107ba0dac676869d1c4904a600c811f05fe04440fc809d00d20eac14883b30af2066c0ce8ccb1bf21d043a287491b8e096412a82130ece1dbc14c8e030b760aa410a87e905ce0bc42898ded08c20dac20a8e1507521a3418882da824f049c08881f90222077408f80a3013a04a46d28cbb1b52367c2a882590496095434a8dad1b2e368c3be87850aea16ec76a87d1042a167c17382f10d1a366c1b58dae825304440ee80530252333c12c8e2320ea1d1c3828b3f07ba33b2094c0530222077408f80a303360fac3a38705167e0f74675412781b603a46658ccf0c2632ea04bc0250072006406e811f012e116414880ef024e340c06e82a7072d049e094811e812f000c03dc2710b8d000e01c802500320004001807b0522005c04b805f035e06cc09381aa8367009401c801900f600040018291002e025c02f81af1902049c0ce41af835e32046d28e0f033a036c15341af8356036c07781af1a52184c68141af990a2cd463141ab8222093412580f5191230e46428c630c4e00b207ac24b023e023c06e8b351975025e00c807b0522000c01c802501ea0184229811f0496025c04780dd0146332c1f58cba81eb01ec0018025003203d46408129033b047c06e824b199504a600c8291024f03bc17f40f5803201ec25a8003000200941d981af190a023c2268a9104e2125422b82b8811f047c06e824b199d01ee03d86510c9e387a03dc1fd0222006403d81fd0b5e09ec22984c5072901ee00181fd049215940d0805f00b3049c0de914f00b1000e00181fd0222159410f80ef04ed000e00c800100f600e40018025166a023a03dcc810462371a01cc1f3048e044401c807b01de1f9a047cdcb0462321203dc01900ab1164148403983e60eda012c039004a137c00c845900f500e65e0802517f6024426f83590032304408f8111014607740fe81f303f230545f88c090af200e45e4825904aa306460785bb05523b7c3a082130efe0854173808f04f100e601284df022207f460a81f317e215e400c8c110aa207e460481dd1782047c0518bfb012206741ac836300723a8402a87411da21dfc37783790252306412b81ab180609e432c80f518360e9c5e641ab88de006460883dd179a3aac74d8c1a82531dfc109819d003230441b185bb09521eb4173828d1806023e1ee836b179a3aac60d4025803230445e0803904962f24012824d048e30645f8808f022207740fe860f17c1009600c8291036609c40ee8019182230542a881291782092c01c811f01460ddc1238bf1004a1d043bf83750756307400c829116ae2d54192834e82532f0400c80010356091c5f88129182a06e40ee824d004a0c0c60c87410b6a1ed4179407b80f60a420dcc019178200040948291036701ec0884129846e2f840fe8111011f304c03dc0ef17a900961258ecf1791006600c8025023e01ec047835904960ddc0dc807c811f01ec0478c83191a144c622411b823e025e125837700fa144c646408f804a047c06e8097011d0396289815a812f01ec012811f04960ddc03e851319a9023e00c8001046201ec2ee821f0a26046a03dc01900f62cbc0a3407b802e009408881dd023e0064000805f048e0934125807b011e03746448c63005a173c3138c8503fa0d7c629402d83ba00b436181bc811f0064597811680f700640008bc1046e2cbc5f04025802e009203cc0ef030d016e64482371af5009600c80250092012c0b680ef0301009600c802500b601e45ae856d21c60b3c02f40798892103c0c687a880b71fdc1c9838f1f9a007c296831b06ba03bc76640258032009402d80ef01fa195c0c0405ba20a0e44597870a804b006402f8b2f014e438c1bd84c10702051c0c380ef059e3b8c0b59001012e055411187c904e2453200cc569002e0064233807b00b6023c46480e500f20ec40948ff300be1adc0128ec48253044c0778d5e81cb016c138839a811f) (q (ReplayFast.packedGroup 6 0xb6022872d00ee00b40998107014e4414014402d808a1cb403b8025814e09aa00ec0030199006615e82ba8017030c6c44009802e0b3a001c00b0006357c0bc800b0006051c05f90a30d6a007c04283db079200246af811f0222118c22f839d003a006406581cf004a40040b5826b22ee13ac0268385016e11541598057015e1f1c54b40258a020d5c84a401d817e002c001801f1abe021422f8111028e0f240b4816d02ae06b200cc00b0006357c05f801f010a118c088845f039e051c1e480cb003a0e7408f90a30d6e1ad41ed82cb04e600642de829502d609ac275804d223e0db44c480af01bd00760058003010a026a001c00b002e00cc0b68055084a15ac0018111073603bc00e8025229e2322001c055006605b413881fd006a000c35b85130a22120c0164003806a07f402a856b084a00cc0b5815502ae138488d8017001600bc00184ab095a1aec0d085150282038a017c03503fa0154212802f098a2cbc1eb402f83fa0154212800b00070184597802f000500d60fc81fd00aa10940018033001613d47db805b0ef60184036802f806a00bc1d982c480db0684019816b04e2005c0058055084a07f427a81f91f6e016c012877b08c2118c2f0856b09d6400488d86b700da005c0de855b0f4e0acc14480ba80db0da417b81bc80b73ec43fb84091d950156019816d2236005c005821f0d7a01bc0778513022207f40fc8b2f0ef61502019c01700160e9c219903f07ba01e410f403188122a0a016c4250016009404b87f6804b0f540518060801700b427484eb02d610cc01684eb02d609241c582fd049a005c3d484e900161af435f81812062144c8c081bc801700b4275816b04920e2c1258247049a1ea42e4809909d2137427181a500661adc0cb8133004a016c4008111001604d41054025826600940028c5918ca30ec64d8c9d006210c2012c2fd01ee005c02a811f04e203ac00180050466353c01280491b0e184c04e855f00b100962748025005101560998003000a08cc06e8cb6806700b400b814b080a0152016c02d006601b435a8055005a01b422586a7049a092c35281a500b6065c08880170d560914204859101561182036c033005a005c81f86a300da06f40ad406d81ca0602019c02d002e446c81f83a700da01e4597803304e2125203cc3130d8101b601683dd223500b60588087005901562478e1e805b02c42e2835d00f60694016813300ea01fc135402d814a01e405885c506ba092c123824d002e01ec0d280550d76023c016830500da04d40b185ef04160b2404a82bf0401023e00b825a80ab02c412580a5023e1adc047805516f203745b9405580aa02c6052807b00f21af435f80b116ca129c0c0833b00da0934123824904961044063816902d604d44ef8133078a082a063c411034a055c0ac8223018e01141e384d908c1031e0de86dd095610e41f4815d005102c61b9812f02ae13d415840a584e201ee08880a50b8a016c1ae80eb000601ec0168b6f04662e22052c1110d7e02c40778457030101e603c811103260292058c297030d01e613884ff00f202c40168287063e2cbc01940b18a2602960b4816d050a3d1c1d3818680f313fc35e86bb00ab1714182856706ba058c17184ee805b06042e2830506ba058c277802d1759009621c8024806704440fe80a503f6000c03c805500c208e401940a583ae3912051c003014601541168ace8147028c70c409d813a3862051cc97045a378204ecd890466325a04bcb2f00f1025629b846b0585023e0018bc704662faa041c6c9037901e608881fb03fa0f52036c65300d901be07681fb022101b622f824b049a447a02acc93178a325c028c3d5040500ee2f8896900ae27ea01cc4c900c100ce2828e40805b2db411980c8803b09c400e80ef02d204e424c401d803a14cc00e84130105009636e81bc803b012c2b8852704fa1bea00cc621092e117a001c003005a357c00c8003005a00740128033196a037401c811e805b007401280330006006465a80dd023e01540164019806600b400c803b0b8a0144036806f0492031c02d829101e2002c0c9840d0716275c058896080df09c4036c06d00a200ec019801d004a00640018399023e067406e8247049209342ae8cbb198a33246698b6101f501b601d8033003a009400c806d023e04440ce80dd0146081c0fa8cbb07d6333a036c02d0076015602a805b81de0a1202ac033031a03c2028c02d00761714012800303ba07840888247066606fc0058da70892038201dc01d004a00cc001817f01ba047c6af803981de2c4a019c01d004a006400183990496094412c8255038a025401980e9023e04440ee8039045200ec6e390750aba2d8201cc1dd013a3a2c1cc8d731aae352c1b185bb00a615ec83a874104261bbc10a80f305ce0bc46b280390f5a195414f40398ab23afc6be40338006092c6af401d803a30e412880250006314c63181e100a6007461c8019190215741cc8259191215ec592401d803232040018c530aba00b40198025073200e406d811103ba007403083b3190a157c3668c63114e3224126801f0919007601c80db0222077401280191902000c629855d005a0e641d5801d03ee318c89c837507e2142c4538c88803b00e406d811103ba009400c8c810006314c2ae8399036200b4012801900060e640198c8118a6) (ReplayFast.packedGroup 6 0x2c487b8095023e02ec04c816b034a099a05ec24b01ae025c08f40a9885e047a04ec05f0162050c123825304a2005c0458099023e025682d842e8117005c04a808b0286017c058825104a6091c04c811f0f5210ba04cc033012f10240a340958116017c06380330186019a045c05f018e030c019808b026a079a045c0330092091c0a3810f0061019e5ec80670b55017e02f8142811313ac0aa84d880bf005c0cb803301d6036c1f18409028e06940e682490496093410d809505f63ecc04184ed04ce01241c4804509561b7401081170a7e06f402f4083821a05aa040c04b0119006e00d810b04d5017e02f805b05d2330c63c80dd180d01be0378088809f013c03e805500f30bac2ab4075823e001200ec017003a047a037c63b05d60ba46e0404b802e007600e80ed1f9e05ac2078f99024e114401c80ed003a103c7cc80fd024e15b4339865b0f523f3c0b5812d08a20f9c271813904b6029c2588099052900d666f8cdb0c4e3372011c0390986039200ec01d01da029c01184110fca3fa40738ae309c613741f186530a2603bc075824b048e04dc0998295087200d2011c403003a03b4053804b02da05ac01184910a2603bc0aa865304960934124824700de02ec075842f0956020a037c26b09b203ac05880c321ed012e001804b003a029c22880b101860864125824721ee0a52025c0ed0d823d1c025851302d1012e07686c100f20a0200ec0ed0006007c025806f003a3e640548075036a0394208407581da007c00e8f990f49007600f80ed003a205437d87e480df03b4037808b00de12fc07680790d82194c0de406f803e000c03782df180901be0768081003e1d34053807503f204f41a8404b8096007c0378317032203b403c81bd0d81012e08b801f01da025c02587e4812f007c00180cd0e99022e23c847b0fc902160888085066240c2040d02d028d00a6040802880a3074c010404384123cfc0ff402980ee00a201ac12102e5001e0038d1d0d320142003c0430e663b5400380df006a090467d8d0f03be34141298d3b04a2152c6564043806a33ec0218d3501be09040a2400781be343c6938007061601ce17580538a520082003cd2f000e095c69d4007806a33ec0218d3501be09040cc87331a1e001c1278d048087014c3a9870f00860fc401a8cfb01be343c05e8c4680a7037c01a82411a1e349c6238091042208342dd82eb023a34ea021c04310ca01465eb80df006a33ec6878c4701e232b41288d05054a096469d4043806a33ec69b855301be09046878d27002e026c0218147188e15a401b81790b361ce417a830905d634bc028807317ae03c412a8cac80a3037c69380350482051c6238cfb1a6e154c01b859b0e720bd4184808b034e1fe469f809d08de00d467d8d370aa603d435b807f1a7a025c3358655042d010e01a8cfb0aa6165c06f8035048233ec6878147188e15a46ce87390e4a010c1f88184808700d467d8037011a03a4024846f020a338a01ac0df1a1e349c01a822d188d00d601a81fb01be343c1218d390b72311c04882b70df634d201ac2431a72037c6878d2717ae00d468e81131a6e01440f886fb04fe07cc04d8d050c4e014c69d8043023b095c697411383fa067a01ac03500a210740b640519a6e2f5c0288d3481bf037c62382d1049608fc066824d002e050c6568d391a76026c06e85b50c4e2f5c69b80e1014a121469a40f1815e037407840df800608f205cc0370535022e68782ed1a31022617c802080ff037c0168060804300840cb8a6a80430224010407580fe01d4045802681130604053817f01fe04cc08e910514ca0a547e480768043141c0ea8163149a057c010808902da03fc08e8a64811300840ea83f1014e44140b6812f052900860109105014e29a408980888043048c0ea8183030e2b6408784c315e602e41a880210cc619bc8b980a71d0a0b4c21a818d02e2015c0bd8323160905c64d1896302e226720c6c0030436007a0b8c41f075a1eec33b87b3134a0d4c0b8418795f6015c4cf418182be0f84534417f82da057e0c1815e82f31ea408d412f82d2065c535816d01fe1634331816309ce29345328fc9007202644fc812e82e7026425841718a8e026a0b1ca6b05462bb40e1869314dd04762c68f6d0cc60db408e415f94de015c4c1415d855610b20adc0030285052e155842881b7036c1f740eb81b603aa08fc0db08bd036606d80d881e303c408f4143841e047a077c0ef023d02260878142808708bc021406780ce022207ec0ed01f901060f18040828313cc1fc41398006076a097c00309ad04a6001830681cf000c0734127800614ca08ec00308d1046e076840e822f000c1f6411180060d9a07ac00306b503b6001834081d70eac23040e987560e32072c3ab0725038e1d5838e81c30eac2d7406187b2018206fc3d100c1032e1e9806081930e0c03040c7878a0182061c3c700c102fe1bd806081770dfc03040b7877e0182058c3bd00c102ae1c28060814b0f2c03040a38786018203bc07700c102060408060813b130403040998742018204bc39f00c102561d185fe811f000c197408780060c1c8504085839a0c0203dc371023a07bc145407980060d04166406f888a0182036ce7f00c1016e64886c519b1015666b8c8f01ba307a01ac1f90df500ce0258571003a3a12017c4e102d5))) (q (q (ReplayFast.packedGroup 6 0x534361803702a625dc0be80d7008501be0cb803703da122c035816515ee0872035c03d09e60f7c0444037832e1b0c00780110006008601b80210031015602a805900cf015c0a640658076001a01ec03d00f9018e5768096806301240514023a142021c2e585f700e9005e576803d083e1edc74f85070006019414080230d26018c01880168047000c185830d0022008a032c00300ca0c340284065807a107c3db8e9f00061a4c02880639816264201ec03d00c6000c576806701060144186869300c9019e0e883150d2601e201ec03d00c7065c033403d807a01da025c01d000d00f6012803d15da018c2458082807b1a8c01e8ad90d7e02642e587bd0fde0ffc03a403d814e198c190807b012a026423284b30b1a062c3dc87bd0fde0ffc01e800300ea02442aa804b06ea01bc03985cd00d5012e27b87830f0a1c943ee85d90d4216dc3c48151020100ee025803b0409028e02580e2813b012c074407f809601fa016c04b005900d601a82048137012c13740998096065204bc04b08a90256025826281270eec10240918ba20812047c0d30409023602591248117012c8294089882e0812042c04b208d020e0258a9880fb012c112407b80962a4203cc04b137501de0258a5280eb18ac10240738b2e0812037c593040901ae02589fa80cf012c549406580962a5a031c04b1311018682d806304b2052a02fc04b0a5d01660ba800d80960884006811880ab05dc08c804b02de09b48598268801709640054041849a002a01dc62501b500860428020806f072c01040358c4a04aa018c109004100ae2eb8020804f147c0104025811e0082011c0c10041007e81b8020802f30c4010401382220082008c6a90041003e0ac80208017065c0058255002e03340088027001e2c0c02c400f8026002c1258255004a074c01080270022003c00b809b006600ac011801f0d9e1b2200fc6dd0956007c033808d00c1009e012800b0496095400b809b002615a42b1802b00a1009600b81bd0023002c12582550022005c066801300662eec5de8d8d1c3e36e47268e3d00de379c729874f1d621bb402080fb1c92380407c8e4f00d600dc64f400b8026065c57680cd00160c9c003400b802600c40088017013600cc01285970d3200ec0054025806201dc01280a7004d00960188077001e04cc0124031806600c40a38013000a00d42b181970022003c00b80cd028600cc0d2821b04320734124823500aa0114092806500e6140c02f82d50d6204b488d4073815a07840de8d8c80cb40fc69f82d5037900c6008823f006a005c0668143002600cc00285730aae011402e81e1171200c201ac0110286004c0198035047e00143cf85730aae011402ec5170126024461d40358026005c04d8143000a00d406e83b8808b32f406e8c648077012c4324031970e158c2d480e10d62029400281e5000e04c46b6402b93ca0ad41758de31bc2189c6f240118066091c0a38569049e09440d1800f0286004c015801100620084017804e8023091c12782510346050c02e81d900aa00440328020805f04cc003402b84a2004c123824f028600ac00781a300ba09aa007c14300260114024800f04a2093c123802b80aa004400cd00100410046002807900f9003e024905b032e00642b180450022003c00b80cd0286004c01980e10b5202dc05d8581084e01d482d8427005e05b4150844f01b20c9c09f81eb01ba319462c81df18f90066024801320b6046c02480cd0066004c039802f20b6446c0b680190b62054c0cb83268033065c024911b00560064074402b8092033401980130286005c039816d008a0db404184ab055601d4015844f200200840de86c9051e00ec2f882491392107c0a387b70f72172c74f87911f4a05044b5402b8056004c019807a8107004c022803900c101ee6c68db905b23922039c0450f3d019e076802c80cb0994060405f851209d202dc249028d00c60b081108027065c00940198ad215b435f40138032004c0a1805f0162005c125824d006202ac05d8073015100c6009824b048e08640d2805f0162030c01890f704cd00c60b4816b025a019414a4019802608640d2814300be032405f824d002e047c0448acc802700cc0a18097002600c400b8257023e18840198097028613ec02f80c3037a016a009c0330116020c0198143002e01ec05e8255012e047c2808067019a00c402f80b10146411c5ae82a12236004c060825504a2005c04a8775024645540de801900de382a04ac021139225844ea900b13ad020e01980970286005c08f807b01aa108c02f80c9014e099c041408b8ad2051a03dc05f016200cc04b8143002e047c217807b0ad215b47cc407b80be02c401980970286005c08f842f09d62b34039c4eb208e05aa018c031061600cc04b80670286033400b811f0c4214a478980ac8063029c0198097028e00c40879124806315a4066830b00ce017c051911b018203d4039848302d600c40a980ad211e1b22039c6b70252113c056406780be031c0618033013a06fc033824d04ae025403983ae80cf017c06380c300660274033805f018602740638033011609541d781bf04960254175802100f6044204ac43b17ba11b46ae407b80be030c04e80c70066077403d8653169e079c05884e7027e097c113408b80be031c0618033013a050c03d86530116) (ReplayFast.packedGroup 5 0x2642001caed001a2602000c197002e000c0008011001e01440104001803e1f0c3bc87b71d3e001c0218013022a056c3048019000a006c1698a5d000201c402b806c8033029c00f87b71d3e004c08a800709161f0c3bc8609000a0b4c0008039003244140a4816902aa00a200cc16f0032059c3488aa0800300ec00e800100322a8200bc19702de025a006c0170019006e01a800c80332b1c01e40158d5e0032009c7370019002e279803c800f0c3c0064005869a0032000c001055600e400280cb005e00040304005800a000401c82ab00fe00042b1808500c10016000810f00c1000601e8aed0006065c000898d000a00cc84b898b1f920ed407f866304864472002c03d02b62bb40cb8001131a13cc28687bd0fde1eec3c684b90006001c84b898b06de3f246c38c93012603fc05c896120b605ac079804d000a055c1d2866c800f001c0878030800f00f4006800102b62bb40cb898d09e614343dd878d09720db40498961005a1ef43f7905b000a12748b980171301001621384290bee09840e380748003056c01e800d00020014005808f0066011c11e8013000e0c3c0158027019e033427480f705061e4a009c255008e068412b81070c21002e0068005000200cc82d8019061e001c12a82570855001e01e80551c6500160008003048500060008003000e004c024808d00be130c155807f014e002c00280cd0205004e00080070ad2416c005842b029610a42df8081013a12741d18015086a120a005c00300160002003c147000601040004005809218440ae801b006100060018013000208fc00380050aae00dc12b824f02ba15cc022806900b900de0278052800f00340038003019a000411f803704ae094c01f830f005604cc88d403f99ae36047198db3016600fc16b81031c6d00de215813320b5000602580370001012e00684210096361c02c830f00b638ca02cc03d00060c243b58eb10b360284649404b80060164184876b0ed23ac476a814500950166006830f00b600f402ace3907ee323a009c00d007a095405784fd00260c3c0a786871c662edc702871b0e520fd41f983f70f1238e4177823f1ba9004e12a80128097361c62c803d013e0fdc1068d8b047e356a009c00f002500de01e8c8307ee383200fc41f007900360e480550096015c006801e803b141c032400d8392012c0cb800d09761a240c4801d006e1a4409d4055809605bc04d404b829a00740628054803b065c0ad8037003a01644e080b4803b007400381830096019c0e44055806e04ea021c03d0632401c20f40378086065c0c180370d860152021c3e100de065c0c78037091601ac72d87b70eda)) (q (ReplayFast.packedGroup 1 0x18a001c00302460094053800b0a1a2bb43de87ef032e001428186a305ee456419e80230d0617dc30c80750116172c004844121fe0342002c993002a) (ReplayFast.packedGroup 0 0x8003032e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25914 : (runProg 6 (evenMask 217) (s25914,get4 s25914 0) p25914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h40 h64 h70 h76 h78 h87 h88 h90 h94 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s25914 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1030,(R Z5409 u124 124),Z1030,Z1030⟩,⟨(R Z1969 u40 40),(R Z6817 u64 64),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R Z2809 u23 23),(R (R Z7758 u40 40) u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4426 u26 26) u90 90),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u88 Z1242 88),(R (R Z5616 u26 26) u90 90),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R Z2203 u110 110),(R (R Z7002 u70 70) u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),(R Z4698 u124 124),(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨(R Z1517 u94 94),Z5746,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7310 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3352⟩,⟨⟨Z776,(R (R Z5235 u26 26) u90 90),Z776,Z776⟩,⟨Z1771,Z6298,Z1771,Z1771⟩,⟨(R u113 Z2603 113),(R Z7462 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3988,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1083 87),Z5454,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2023,Z6858,Z2023,Z2023⟩,⟨(R u87 Z2833 87),(R Z7787 u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z260,(R (R (R Z4460 u26 26) u90 90) u124 124),Z260,Z260⟩,⟨Z1306,(R (R (R Z5635 u26 26) u90 90) u124 124),Z1306,Z1306⟩,⟨(R u107 Z2230 107),(R Z7027 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u45 Z3125 45)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4795,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1599,Z5773,Z1599,Z1599⟩,⟨(R u49 Z2492 49),(R (R Z7361 u16 16) u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3413⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5263,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1819 107),(R Z6426 u40 40),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2664,Z7526,Z2664,Z2664⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4204 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1128,(R Z5496 u124 124),Z1128,Z1128⟩,⟨Z2084,(R (R Z6917 u16 16) u70 70),Z2084,Z2084⟩,⟨Z2877,(R Z7819 u40 40),Z2877,Z2877⟩⟩,⟨⟨(R u87 Z329 87),Z4524,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1393,Z5665,Z1393,Z1393⟩,⟨(R u107 Z2270 107),(R Z7101 u40 40),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R u76 Z612 76),(R (R Z4832 u26 26) u90 90),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u87 Z1618 87),Z5842,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2517 113),(R Z7389 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3500⟩,⟨⟨Z936,(R Z5307 u124 124),Z936,Z936⟩,⟨Z1870,(R (R Z6722 u70 70) u94 94),Z1870,Z1870⟩,⟨(R u113 Z2712 113),(R Z7587 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4304 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1190 87),(R (R Z5598 u26 26) u90 90),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2100,(R (R Z6945 u64 64) u70 70),Z2100,Z2100⟩,Z2942⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z4610 u124 124),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u76 Z1447 76),Z5712,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2321 109),Z7164,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u109 Z664 109),(R (R Z5195 u26 26) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1674 u94 94),Z6012,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2550 113),Z7420,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3572⟩,⟨⟨Z992,Z5358,Z992,Z992⟩,⟨(R u45 Z1898 45),(R Z6784 u94 94),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u126 Z2768 126),(R Z7618 u40 40),(R u126 Z2768 126),(R u126 Z2768 126)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3864,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1034 88),(R (R Z5433 u26 26) u90 90),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1981,(R Z6839 u94 94),Z1981,Z1981⟩,⟨Z2816,(R Z7772 u94 94),Z2816,Z2816⟩⟩,⟨⟨(R u76 Z187 76),(R (R Z4434 u26 26) u90 90),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u88 Z1253 88),(R (R Z5620 u26 26) u90 90),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R u43 Z2213 43),(R (R Z7006 u70 70) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3056⟩,⟨⟨(R u76 Z489 76),Z4720,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),Z5756,(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7321 u16 16),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3372⟩,⟨⟨(R u78 Z807 78),(R (R Z5239 u26 26) u90 90),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1776,(R Z6328 u40 40),Z1776,Z1776⟩,⟨(R u113 Z2613 113),(R Z7474 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3998 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1101,Z5474,Z1101,Z1101⟩,⟨Z2044,(R Z6869 u40 40),Z2044,Z2044⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7791 u94 94),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4468 u26 26) u90 90),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1365,(R (R (R Z5640 u26 26) u90 90) u124 124),Z1365,Z1365⟩,⟨(R u107 Z2237 107),(R Z7058 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u107 Z557 107),Z4804,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1604,Z5782,Z1604,Z1604⟩,⟨(R u49 Z2505 49),(R (R Z7365 u16 16) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3462⟩,⟨⟨Z883,Z5269,Z883,Z883⟩,⟨Z1833,Z6442,Z1833,Z1833⟩,⟨(R Z2676 u124 124),(R Z7534 u94 94),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4216,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),Z5505,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2088,(R (R Z6927 u16 16) u70 70),Z2088,Z2088⟩,⟨(R u88 Z2881 88),(R (R Z7836 u40 40) u64 64),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u87 Z336 87),Z4554,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1408,Z5682,Z1408,Z1408⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z7137 u94 94),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u76 Z616 76),(R (R Z4837 u26 26) u90 90),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5859,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),Z7401,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3506⟩,⟨⟨Z960,(R (R Z5340 u26 26) u90 90),Z960,Z960⟩,⟨Z1877,(R Z6739 u94 94),Z1877,Z1877⟩,⟨(R u113 Z2726 113),(R (R Z7599 u40 40) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3769⟩⟩,⟨⟨⟨Z160,Z4324,Z160,Z160⟩,⟨(R u88 (R u87 Z1229 87) 88),(R (R Z5602 u26 26) u90 90),(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6962 u70 70) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R Z2968 u26 26) u62 62)⟩,⟨⟨(R u88 Z389 88),Z4628,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1467,Z5720,Z1467,Z1467⟩,⟨(R u109 Z2325 109),(R Z7218 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u126 Z3306 126)⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),Z5200,(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6066 u70 70) u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2554 113),Z7439,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3598⟩,⟨⟨Z999,Z5373,Z999,Z999⟩,⟨(R u109 Z1930 109),Z6788,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u126 Z2774 126),(R Z7626 u64 64),(R u126 Z2774 126),(R u126 Z2774 126)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1065 u23 23),(R (R Z5439 u26 26) u90 90),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z6849 u94 94),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨(R u87 Z2820 87),(R Z7778 u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4442 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1278 u26 26),(R (R Z5626 u26 26) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2222 43),(R (R Z7015 u64 64) u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u76 Z500 76),Z4773,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1576,Z5761,Z1576,Z1576⟩,⟨Z2480,(R Z7327 u16 16),Z2480,Z2480⟩,Z3380⟩,⟨⟨(R u78 (R u76 Z816 76) 78),(R (R (R Z5244 u26 26) u90 90) u124 124),(R u78 (R u76 Z816 76) 78),(R u78 (R u76 Z816 76) 78)⟩,⟨Z1780,(R Z6366 u94 94),Z1780,Z1780⟩,⟨Z2628,(R Z7482 u64 64),Z2628,Z2628⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4020,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,Z5481,Z1105,Z1105⟩,⟨Z2076,(R (R Z6873 u40 40) u64 64),Z2076,Z2076⟩,⟨Z2867,(R (R Z7796 u64 64) u94 94),Z2867,Z2867⟩⟩,⟨⟨Z302,Z4484,Z302,Z302⟩,⟨Z1383,(R (R Z5646 u26 26) u90 90),Z1383,Z1383⟩,⟨(R u107 Z2241 107),(R Z7066 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u76 Z597 76),(R Z4810 u124 124),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u87 Z1609 87),Z5802,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2509 113),(R Z7372 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3467⟩,⟨⟨(R Z907 u26 26),Z5273,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1851,(R Z6588 u94 94),Z1851,Z1851⟩,⟨(R Z2680 u124 124),(R (R Z7538 u64 64) u94 94),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4240,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R Z5589 u26 26) u90 90),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2092,(R Z6935 u70 70),Z2092,Z2092⟩,⟨(R u88 Z2885 88),(R Z7847 u64 64),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u87 Z343 87),Z4576,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1412,Z5693,Z1412,Z1412⟩,⟨(R u45 Z2307 45),(R Z7141 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3239⟩,⟨⟨(R u45 Z637 45),Z4858,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u88 Z1656 88),Z5976,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u49 Z2525 49),Z7406,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3522⟩,⟨⟨Z970,(R (R Z5344 u26 26) u90 90),Z970,Z970⟩,⟨Z1884,(R Z6764 u16 16),Z1884,Z1884⟩,⟨Z2750,(R Z7603 u94 94),Z2750,Z2750⟩,Z3799⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4338,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u88 (R u87 Z1233 87) 88),(R (R Z5607 u26 26) u90 90),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2175,(R Z6967 u70 70),Z2175,Z2175⟩,(R u126 Z2989 126)⟩,⟨⟨(R Z401 u70 70),(R Z4640 u124 124),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1477,Z5731,Z1477,Z1477⟩,⟨(R u45 Z2330 45),(R (R Z7264 u64 64) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3320⟩,⟨⟨(R Z746 u16 16),(R Z5205 u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1748,(R Z6088 u70 70),Z1748,Z1748⟩,⟨(R u113 Z2558 113),(R Z7453 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3614⟩,⟨⟨Z1009,(R Z5379 u124 124),Z1009,Z1009⟩,⟨Z1943,(R Z6797 u94 94),Z1943,Z1943⟩,⟨(R u126 Z2778 126),(R Z7701 u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1071 87),Z5447,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R Z2018 u40 40),(R Z6853 u94 94),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u87 Z2828 87),(R (R Z7782 u40 40) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4452 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1301 u90 90),(R (R Z5631 u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2226 107),(R (R Z7023 u40 40) u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3105⟩,⟨⟨(R u43 Z530 43),Z4789,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1584,(R Z5765 u124 124),Z1584,Z1584⟩,⟨(R Z2484 u110 110),(R (R Z7347 u16 16) u40 40),(R Z2484 u110 110),(R Z2484 u110 110)⟩,Z3388⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5257,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1789 43),(R Z6414 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2648,Z7496,Z2648,Z2648⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4048,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1115,Z5487,Z1115,Z1115⟩,⟨Z2080,(R (R Z6892 u70 70) u94 94),Z2080,Z2080⟩,⟨Z2872,(R Z7804 u40 40),Z2872,Z2872⟩⟩,⟨⟨Z318,Z4496,Z318,Z318⟩,⟨Z1388,Z5653,Z1388,Z1388⟩,⟨(R u43 Z2247 43),Z7078,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u126 (R Z3205 u110 110) 126)⟩,⟨⟨(R u76 Z605 76),(R (R Z4828 u26 26) u90 90),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u87 Z1613 87),Z5831,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2513 113),(R (R Z7384 u16 16) u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3493⟩,⟨⟨(R Z931 u90 90),(R Z5282 u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1862 u40 40),Z6634,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u49 Z2688 49),(R (R Z7556 u40 40) u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4284,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R Z5593 u26 26) u90 90),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2096,(R (R Z6940 u40 40) u70 70),Z2096,Z2096⟩,(R u49 Z2902 49)⟩,⟨⟨Z348,Z4601,Z348,Z348⟩,⟨Z1431,Z5704,Z1431,Z1431⟩,⟨(R u45 Z2311 45),(R Z7151 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3261⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4873 u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u88 Z1668 88),(R Z6005 u40 40),(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u49 Z2530 49),Z7415,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3553⟩,⟨⟨(R u87 Z981 87),(R (R Z5348 u26 26) u90 90),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1888,(R Z6774 u16 16),Z1888,Z1888⟩,⟨(R Z2759 u62 62),Z7608,(R Z2759 u62 62),(R Z2759 u62 62)⟩,Z3811⟩⟩,⟨⟨⟨Z177,(R Z4358 u124 124),Z177,Z177⟩,⟨(R u88 (R u87 Z1237 87) 88),(R (R Z5611 u26 26) u90 90),(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨Z2195,(R (R Z6991 u64 64) u70 70),Z2195,Z2195⟩,(R u43 Z3009 43)⟩,⟨⟨(R u65 Z446 65),Z4680,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1513 u94 94),Z5738,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7298 u16 16) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3325⟩,⟨⟨Z750,Z5215,Z750,Z750⟩,⟨Z1756,(R Z6168 u64 64),Z1756,Z1756⟩,⟨(R u49 Z2579 49),(R Z7457 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3619⟩,⟨⟨(R u88 Z1026 88),Z5392,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z1964 u40 40),(R Z6805 u64 64),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2789,(R Z7734 u94 94),Z2789,Z2789⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1031,Z5411,Z1031,Z1031⟩,⟨Z1970,(R Z6830 u94 94),Z1970,Z1970⟩,⟨(R Z2810 u23 23),(R Z7769 u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z4428 u26 26) u90 90),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u88 Z1243 88),(R (R Z5617 u26 26) u90 90),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R Z2204 u110 110),(R (R (R Z7003 u40 40) u70 70) u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4700 u124 124),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1521,Z5749,Z1521,Z1521⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7311 u16 16) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3353⟩,⟨⟨(R u78 (R u76 Z804 76) 78),(R (R Z5236 u26 26) u90 90),(R u78 (R u76 Z804 76) 78),(R u78 (R u76 Z804 76) 78)⟩,⟨Z1772,(R Z6314 u94 94),Z1772,Z1772⟩,⟨(R u113 Z2604 113),Z7463,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3990,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1093,Z5456,Z1093,Z1093⟩,⟨Z2026,(R Z6862 u64 64),Z2026,Z2026⟩,⟨Z2834,(R Z7788 u94 94),Z2834,Z2834⟩⟩,⟨⟨Z263,(R (R Z4465 u26 26) u90 90),Z263,Z263⟩,⟨Z1360,(R (R Z5637 u26 26) u90 90),Z1360,Z1360⟩,⟨(R u107 Z2232 107),(R (R Z7030 u64 64) u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4798,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u87 Z1600 87),Z5774,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2495 49),(R (R Z7362 u16 16) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3415⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5265 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1827 107),Z6430,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2670,(R Z7531 u94 94),Z2670,Z2670⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4206,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1134 88),Z5498,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2085,(R (R Z6919 u16 16) u70 70),Z2085,Z2085⟩,⟨Z2878,(R (R Z7822 u40 40) u64 64),Z2878,Z2878⟩⟩,⟨⟨Z331,Z4532,Z331,Z331⟩,⟨Z1394,(R Z5669 u124 124),Z1394,Z1394⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z7127 u64 64),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3211⟩,⟨⟨(R u76 Z613 76),(R (R Z4833 u26 26) u90 90),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1621,Z5846,Z1621,Z1621⟩,⟨(R u113 Z2518 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3501⟩,⟨⟨(R Z957 u23 23),(R (R Z5314 u26 26) u90 90),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1874,(R Z6724 u70 70),Z1874,Z1874⟩,⟨(R u113 Z2713 113),(R Z7588 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4312,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1193 87),(R (R Z5599 u26 26) u90 90),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2101,(R (R Z6950 u70 70) u94 94),Z2101,Z2101⟩,Z2946⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z4612 u124 124),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u76 Z1456 76),Z5713,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2322 109),(R (R Z7182 u16 16) u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u78 Z698 78),Z5197,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6042 u70 70),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2551 113),(R Z7422 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3575⟩,⟨⟨Z993,Z5363,Z993,Z993⟩,⟨(R u109 Z1918 109),Z6785,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u126 Z2769 126),(R Z7619 u40 40),(R u126 Z2769 126),(R u126 Z2769 126)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1039,(R (R Z5435 u26 26) u90 90),Z1039,Z1039⟩,⟨(R Z1990 u110 110),(R Z6842 u40 40),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u87 Z2817 87),(R (R Z7775 u64 64) u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z190,(R (R Z4436 u26 26) u90 90),Z190,Z190⟩,⟨Z1254,(R (R Z5621 u26 26) u90 90),Z1254,Z1254⟩,⟨(R u43 Z2214 43),(R (R Z7007 u70 70) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3061⟩,⟨⟨(R u78 Z492 78),(R Z4728 u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1572,Z5757,Z1572,Z1572⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7323 u16 16) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3373⟩,⟨⟨(R u76 Z808 76),(R (R Z5241 u26 26) u90 90),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1777,Z6332,Z1777,Z1777⟩,⟨(R u113 Z2616 113),(R Z7475 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3653⟩⟩,⟨⟨⟨Z35,(R (R Z3999 u26 26) u90 90),Z35,Z35⟩,⟨Z1102,Z5477,Z1102,Z1102⟩,⟨Z2046,(R Z6870 u40 40),Z2046,Z2046⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z7792 u94 94),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R Z272 u14 14),Z4472,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1368,(R (R Z5642 u26 26) u90 90),Z1368,Z1368⟩,⟨(R u107 Z2238 107),(R (R Z7059 u16 16) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u107 Z558 107),Z4805,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1605,(R Z5783 u124 124),Z1605,Z1605⟩,⟨(R u113 Z2506 113),(R (R Z7366 u16 16) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3463⟩,⟨⟨(R Z904 u26 26),Z5270,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1837,(R Z6446 u64 64),Z1837,Z1837⟩,⟨Z2677,(R Z7535 u94 94),Z2677,Z2677⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4220,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R Z5507 u124 124),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2089,(R (R Z6928 u16 16) u70 70),Z2089,Z2089⟩,⟨(R u88 Z2882 88),(R (R Z7839 u40 40) u64 64),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u87 Z340 87),Z4560,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1409,Z5687,Z1409,Z1409⟩,⟨(R u45 Z2299 45),(R Z7138 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u76 Z617 76),Z4838,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z5861 u124 124),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨Z2522,(R Z7402 u94 94),Z2522,Z2522⟩,Z3517⟩,⟨⟨(R Z962 u23 23),(R (R Z5341 u26 26) u90 90),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1879,(R Z6742 u40 40),Z1879,Z1879⟩,⟨Z2734,(R Z7600 u94 94),Z2734,Z2734⟩,Z3773⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4326,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 (R u87 Z1230 87) 88),(R (R Z5603 u26 26) u90 90),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6963 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R Z2971 u26 26) u62 62)⟩,⟨⟨(R u88 Z396 88),Z4630,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1468,(R Z5722 u124 124),Z1468,Z1468⟩,⟨(R u109 Z2326 109),(R Z7258 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3315 u124 124)⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),Z5201,(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6068 u70 70) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2555 113),(R Z7444 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3601⟩,⟨⟨Z1003,Z5374,Z1003,Z1003⟩,⟨(R u109 Z1931 109),(R Z6792 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u126 Z2775 126),(R Z7629 u64 64),(R u126 Z2775 126),(R u126 Z2775 126)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1067,(R (R (R Z5440 u26 26) u90 90) u124 124),Z1067,Z1067⟩,⟨(R (R Z1995 u70 70) u110 110),(R (R Z6850 u40 40) u94 94),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨(R u87 Z2822 87),(R Z7779 u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4444 u26 26) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1279 u26 26),(R (R Z5627 u26 26) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2223 43),(R (R Z7016 u40 40) u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u78 Z503 78),Z4774,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1578,Z5762,Z1578,Z1578⟩,⟨Z2481,(R Z7328 u16 16),Z2481,Z2481⟩,Z3382⟩,⟨⟨(R u78 Z818 78),(R (R Z5246 u26 26) u90 90),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1781,Z6384,Z1781,Z1781⟩,⟨Z2645,(R Z7485 u64 64),Z2645,Z2645⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4032,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1112,Z5482,Z1112,Z1112⟩,⟨Z2077,(R Z6877 u64 64),Z2077,Z2077⟩,⟨Z2869,(R Z7797 u40 40),Z2869,Z2869⟩⟩,⟨⟨Z305,Z4485,Z305,Z305⟩,⟨Z1384,(R (R (R Z5647 u26 26) u90 90) u124 124),Z1384,Z1384⟩,⟨(R u43 Z2243 43),Z7069,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u76 Z602 76),Z4812,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1610,(R Z5804 u124 124),Z1610,Z1610⟩,⟨(R u113 Z2510 113),(R (R Z7376 u16 16) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3488⟩,⟨⟨(R Z908 u26 26),(R Z5274 u124 124),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1853,(R (R Z6598 u64 64) u94 94),Z1853,Z1853⟩,⟨Z2681,(R Z7540 u40 40),Z2681,Z2681⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4244 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R (R Z5590 u26 26) u90 90),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2093,(R (R Z6937 u70 70) u94 94),Z2093,Z2093⟩,(R u88 Z2886 88)⟩,⟨⟨Z344,(R Z4580 u124 124),Z344,Z344⟩,⟨Z1413,Z5698,Z1413,Z1413⟩,⟨(R u45 Z2308 45),(R Z7142 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3246⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4862,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1657,Z5978,Z1657,Z1657⟩,⟨(R u49 Z2526 49),(R Z7410 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3524⟩,⟨⟨Z971,(R (R Z5345 u26 26) u90 90),Z971,Z971⟩,⟨Z1885,(R Z6765 u16 16),Z1885,Z1885⟩,⟨(R Z2755 u62 62),(R (R Z7604 u64 64) u94 94),(R Z2755 u62 62),(R Z2755 u62 62)⟩,Z3800⟩⟩,⟨⟨⟨Z174,Z4340,Z174,Z174⟩,⟨(R u88 (R u87 Z1234 87) 88),(R (R Z5608 u26 26) u90 90),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2176,(R Z6968 u70 70),Z2176,Z2176⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨Z406,Z4648,Z406,Z406⟩,⟨Z1483,Z5732,Z1483,Z1483⟩,⟨(R u45 Z2331 45),(R Z7293 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3322⟩,⟨⟨(R Z747 u16 16),(R (R Z5209 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1749,(R (R Z6100 u64 64) u70 70),Z1749,Z1749⟩,⟨Z2575,(R Z7454 u94 94),Z2575,Z2575⟩,Z3615⟩,⟨⟨(R u88 Z1016 88),Z5381,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1950,Z6798,Z1950,Z1950⟩,⟨(R u126 Z2780 126),(R (R Z7704 u64 64) u94 94),(R u126 Z2780 126),(R u126 Z2780 126)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1072 87),Z5449,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z2020 u40 40),(R Z6854 u94 94),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2830,(R (R Z7783 u40 40) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4454 u26 26) u90 90),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1302 u90 90),(R (R Z5632 u26 26) u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2227 107),(R (R Z7024 u40 40) u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u43 Z531 43),Z4790,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1585,Z5767,Z1585,Z1585⟩,⟨(R Z2485 u110 110),(R Z7355 u16 16),(R Z2485 u110 110),(R Z2485 u110 110)⟩,Z3392⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5258,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1807,(R Z6416 u94 94),Z1807,Z1807⟩,⟨Z2650,(R Z7513 u94 94),Z2650,Z2650⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4192,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1121 u24 24),Z5490,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2081,(R (R Z6895 u40 40) u70 70),Z2081,Z2081⟩,⟨(R u88 Z2873 88),(R Z7805 u40 40),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z321 u23 23),(R Z4504 u124 124),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1389,Z5657,Z1389,Z1389⟩,⟨(R u43 Z2248 43),(R Z7086 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩,⟨⟨(R u76 Z607 76),(R (R Z4829 u26 26) u90 90),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u87 Z1615 87),Z5834,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2514 113),(R (R Z7385 u16 16) u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3495⟩,⟨⟨Z932,(R Z5289 u124 124),Z932,Z932⟩,⟨(R Z1863 u40 40),(R (R Z6670 u40 40) u64 64),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u49 Z2694 49),(R Z7560 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4294,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1186 87),(R (R Z5594 u26 26) u90 90),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2097,(R Z6941 u70 70),Z2097,Z2097⟩,(R u113 Z2921 113)⟩,⟨⟨Z353,Z4603,Z353,Z353⟩,⟨(R Z1435 u26 26),(R Z5706 u124 124),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u45 Z2312 45),(R Z7158 u40 40),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3262⟩,⟨⟨(R u109 Z657 109),Z4883,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u88 Z1669 88),(R Z6006 u40 40),(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u49 Z2531 49),(R Z7417 u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3555⟩,⟨⟨Z986,(R (R (R Z5349 u26 26) u90 90) u124 124),Z986,Z986⟩,⟨Z1889,Z6779,Z1889,Z1889⟩,⟨(R u126 Z2762 126),(R Z7611 u64 64),(R u126 Z2762 126),(R u126 Z2762 126)⟩,Z3813⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4360 u124 124),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u88 Z1238 88),(R (R Z5612 u26 26) u90 90),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2197,(R (R Z6992 u70 70) u94 94),Z2197,Z2197⟩,(R u43 Z3018 43)⟩,⟨⟨(R u65 Z449 65),(R Z4684 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1514 u94 94),(R Z5740 u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7301 u16 16) u40 40),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3333⟩,⟨⟨Z772,Z5218,Z772,Z772⟩,⟨Z1768,Z6182,Z1768,Z1768⟩,⟨(R u49 Z2588 49),(R Z7458 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3620⟩,⟨⟨(R u88 Z1027 88),(R Z5394 u124 124),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z1965 u40 40),(R Z6809 u94 94),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2795,(R Z7737 u94 94),Z2795,Z2795⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1032 88),(R (R Z5431 u26 26) u90 90),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1972,(R Z6833 u40 40),Z1972,Z1972⟩,⟨(R Z2813 u23 23),(R (R Z7770 u40 40) u94 94),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4430 u26 26) u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u88 Z1246 88),(R (R Z5618 u26 26) u90 90),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R Z2206 u110 110),(R (R Z7004 u70 70) u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),Z4708,(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5751 u124 124),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7314 u16 16) u40 40),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3357⟩,⟨⟨(R u78 Z805 78),(R (R Z5237 u26 26) u90 90),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1773,(R Z6316 u94 94),Z1773,Z1773⟩,⟨(R u113 Z2605 113),Z7464,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3992,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1095,(R Z5461 u124 124),Z1095,Z1095⟩,⟨Z2032,(R Z6863 u40 40),Z2032,Z2032⟩,⟨Z2840,(R Z7789 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4466 u26 26) u90 90),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1361,(R (R Z5638 u26 26) u90 90),Z1361,Z1361⟩,⟨(R u107 Z2233 107),(R (R Z7033 u64 64) u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u107 Z551 107),Z4801,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1602,(R Z5776 u124 124),Z1602,Z1602⟩,⟨(R u49 Z2496 49),(R (R Z7363 u16 16) u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3417⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5267,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1828 107),Z6434,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2673,(R Z7532 u94 94),Z2673,Z2673⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4208,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z5500 u124 124),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2086,(R (R (R Z6923 u16 16) u70 70) u94 94),Z2086,Z2086⟩,⟨(R u88 Z2879 88),(R Z7833 u40 40),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u87 Z332 87),Z4536,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1395,Z5671,Z1395,Z1395⟩,⟨(R u107 Z2273 107),(R Z7128 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u76 Z614 76),(R (R Z4834 u26 26) u90 90),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1625,(R Z5851 u124 124),Z1625,Z1625⟩,⟨(R u113 Z2519 113),(R (R Z7396 u16 16) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3503⟩,⟨⟨(R Z958 u23 23),Z5317,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1875,(R (R Z6725 u40 40) u70 70),Z1875,Z1875⟩,⟨(R u113 Z2714 113),(R Z7597 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3765⟩⟩,⟨⟨⟨Z139,(R (R Z4318 u26 26) u90 90),Z139,Z139⟩,⟨(R u87 Z1200 87),(R (R Z5600 u26 26) u90 90),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6953 u40 40) u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2949⟩,⟨⟨(R u88 Z385 88),Z4620,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5714 u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u109 Z2323 109),Z7189,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u126 Z3304 126)⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),Z5198,(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6044 u70 70),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2552 113),(R Z7435 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3581⟩,⟨⟨Z997,Z5368,Z997,Z997⟩,⟨(R u109 Z1924 109),Z6786,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u126 Z2771 126),(R Z7620 u40 40),(R u126 Z2771 126),(R u126 Z2771 126)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1063 u23 23),(R (R Z5437 u26 26) u90 90),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R (R Z1991 u70 70) u110 110),Z6843,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2818,(R (R Z7776 u40 40) u94 94),Z2818,Z2818⟩⟩,⟨⟨Z194,(R (R Z4438 u26 26) u90 90),Z194,Z194⟩,⟨Z1273,(R (R (R Z5622 u26 26) u90 90) u124 124),Z1273,Z1273⟩,⟨(R u43 Z2218 43),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3067⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z4769,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1573,(R Z5758 u124 124),Z1573,Z1573⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7324 u16 16),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3375⟩,⟨⟨(R u78 (R u76 Z814 76) 78),(R (R Z5242 u26 26) u90 90),(R u78 (R u76 Z814 76) 78),(R u78 (R u76 Z814 76) 78)⟩,⟨Z1778,Z6336,Z1778,Z1778⟩,⟨(R u113 Z2617 113),(R (R Z7478 u40 40) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4004,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1103,(R Z5478 u124 124),Z1103,Z1103⟩,⟨Z2047,(R Z6871 u40 40),Z2047,Z2047⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z7793 u64 64) u94 94),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R Z273 u14 14),Z4474,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1369,(R (R Z5643 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u107 Z2239 107),(R (R Z7062 u16 16) u40 40),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u76 Z592 76),Z4806,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u87 Z1606 87),(R Z5787 u124 124),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2507 113),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3464⟩,⟨⟨(R Z905 u26 26),Z5271,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1840,(R (R Z6578 u40 40) u94 94),Z1840,Z1840⟩,⟨(R Z2678 u124 124),(R Z7536 u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3719⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4232,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R (R Z5587 u26 26) u90 90),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2090,(R (R (R Z6931 u16 16) u64 64) u70 70),Z2090,Z2090⟩,⟨Z2883,(R (R Z7841 u40 40) u64 64),Z2883,Z2883⟩⟩,⟨⟨Z341,Z4568,Z341,Z341⟩,⟨Z1410,Z5688,Z1410,Z1410⟩,⟨(R u45 Z2300 45),(R (R Z7139 u40 40) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3237⟩,⟨⟨Z618,Z4848,Z618,Z618⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5867 u124 124),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),Z7403,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3519⟩,⟨⟨(R u87 Z967 87),(R (R Z5342 u26 26) u90 90),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1880,(R Z6755 u94 94),Z1880,Z1880⟩,⟨Z2737,(R Z7601 u94 94),Z2737,Z2737⟩,Z3793⟩⟩,⟨⟨⟨Z164,Z4328,Z164,Z164⟩,⟨(R u88 (R u87 Z1231 87) 88),(R (R Z5604 u26 26) u90 90),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6965 u40 40) u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R Z2972 u26 26) u62 62)⟩,⟨⟨(R u88 Z398 88),Z4632,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1471,Z5726,Z1471,Z1471⟩,⟨(R u109 Z2327 109),(R Z7260 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3318⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),Z5203,(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨Z1731,(R (R Z6078 u40 40) u70 70),Z1731,Z1731⟩,⟨(R u113 Z2556 113),(R Z7447 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3602⟩,⟨⟨Z1004,Z5375,Z1004,Z1004⟩,⟨(R u109 Z1936 109),Z6793,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2776,(R Z7698 u94 94),Z2776,Z2776⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1068 u23 23),(R (R Z5442 u26 26) u90 90),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1996,(R Z6851 u94 94),Z1996,Z1996⟩,⟨(R u87 Z2823 87),(R Z7780 u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4446 u26 26) u90 90),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1292,(R (R Z5628 u26 26) u90 90),Z1292,Z1292⟩,⟨(R u43 Z2224 43),(R (R Z7021 u64 64) u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3077 u64 64)⟩,⟨⟨Z512,Z4783,Z512,Z512⟩,⟨Z1579,Z5763,Z1579,Z1579⟩,⟨(R Z2482 u110 110),(R (R Z7344 u16 16) u94 94),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3384⟩,⟨⟨(R u76 Z821 76),Z5247,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1782,Z6406,Z1782,Z1782⟩,⟨Z2646,Z7490,Z2646,Z2646⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4036,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1113,Z5484,Z1113,Z1113⟩,⟨Z2078,(R Z6886 u70 70),Z2078,Z2078⟩,⟨(R u88 Z2870 88),Z7798,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z309,Z4487,Z309,Z309⟩,⟨Z1385,(R (R Z5649 u26 26) u90 90),Z1385,Z1385⟩,⟨(R u43 Z2244 43),(R Z7073 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u126 Z3186 126)⟩,⟨⟨(R u76 Z603 76),(R (R Z4826 u26 26) u90 90),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1611,(R Z5815 u124 124),Z1611,Z1611⟩,⟨(R u113 Z2511 113),(R (R Z7377 u16 16) u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3489⟩,⟨⟨Z922,Z5276,Z922,Z922⟩,⟨(R Z1858 u40 40),(R (R Z6600 u64 64) u94 94),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u49 Z2682 49),Z7541,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4252,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R (R Z5591 u26 26) u90 90),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2094,(R Z6938 u70 70),Z2094,Z2094⟩,Z2893⟩,⟨⟨(R u87 Z345 87),Z4592,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1420,(R Z5699 u124 124),Z1420,Z1420⟩,⟨(R u45 Z2309 45),(R (R Z7144 u64 64) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3258⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4863,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u88 Z1659 88),(R Z5994 u94 94),(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u49 Z2528 49),Z7412,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3525⟩,⟨⟨(R u87 Z979 87),(R (R Z5346 u26 26) u90 90),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1886,(R (R Z6770 u16 16) u94 94),Z1886,Z1886⟩,⟨(R Z2756 u62 62),(R Z7606 u40 40),(R Z2756 u62 62),(R Z2756 u62 62)⟩,Z3803⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4342,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u88 (R u87 Z1235 87) 88),(R (R Z5609 u26 26) u90 90),(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,⟨Z2177,(R (R Z6970 u64 64) u70 70),Z2177,Z2177⟩,Z2999⟩,⟨⟨(R u1 Z414 1),Z4674,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1509,(R Z5735 u124 124),Z1509,Z1509⟩,⟨(R u45 Z2334 45),(R Z7294 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3323⟩,⟨⟨(R Z748 u16 16),Z5210,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1754,Z6118,Z1754,Z1754⟩,⟨(R u49 Z2576 49),(R (R Z7455 u40 40) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3616⟩,⟨⟨(R u88 Z1020 88),Z5382,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1961,(R Z6800 u40 40),Z1961,Z1961⟩,⟨Z2783,Z7707,Z2783,Z2783⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,(R Z5451 u124 124),Z1076,Z1076⟩,⟨(R Z2021 u40 40),(R (R Z6855 u64 64) u94 94),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u87 Z2831 87),(R (R Z7784 u40 40) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z250,(R (R Z4456 u26 26) u90 90),Z250,Z250⟩,⟨(R Z1304 u90 90),(R (R Z5633 u26 26) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2228 107),(R (R Z7025 u40 40) u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4793,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1588,Z5768,Z1588,Z1588⟩,⟨(R u49 Z2490 49),(R (R Z7356 u16 16) u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3399⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5260,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1815 107),Z6418,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2651,Z7514,Z2651,Z2651⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4196,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1122 88),(R Z5491 u124 124),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2082,(R Z6897 u70 70),Z2082,Z2082⟩,⟨(R u88 Z2875 88),(R (R Z7807 u40 40) u64 64),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R Z323 u23 23),Z4512,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1390,Z5658,Z1390,Z1390⟩,⟨(R u43 Z2250 43),(R Z7089 u40 40),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩,⟨⟨(R u76 Z608 76),(R (R Z4830 u26 26) u90 90),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u87 Z1616 87),Z5838,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2515 113),(R (R Z7386 u16 16) u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3496⟩,⟨⟨(R Z933 u90 90),(R Z5304 u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1864,(R (R Z6672 u40 40) u64 64),Z1864,Z1864⟩,⟨Z2705,(R Z7579 u94 94),Z2705,Z2705⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4296,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1187 87),(R (R (R Z5595 u26 26) u90 90) u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2098,(R Z6942 u70 70),Z2098,Z2098⟩,(R u113 Z2928 113)⟩,⟨⟨Z354,Z4604,Z354,Z354⟩,⟨(R (R Z1437 u12 12) u26 26),Z5708,(R (R Z1437 u12 12) u26 26),(R (R Z1437 u12 12) u26 26)⟩,⟨(R u109 Z2319 109),(R Z7159 u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3263⟩,⟨⟨(R u109 Z660 109),Z4890,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1670,(R Z6007 u40 40),Z1670,Z1670⟩,⟨(R u49 Z2532 49),Z7418,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3557⟩,⟨⟨Z989,(R (R Z5351 u26 26) u90 90),Z989,Z989⟩,⟨Z1890,Z6780,Z1890,Z1890⟩,⟨Z2763,(R Z7612 u40 40),Z2763,Z2763⟩,Z3816⟩⟩,⟨⟨⟨Z180,(R (R Z4422 u26 26) u90 90),Z180,Z180⟩,⟨(R u88 Z1239 88),(R (R Z5613 u26 26) u90 90),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2201,(R (R Z6995 u40 40) u70 70),Z2201,Z2201⟩,(R u107 Z3037 107)⟩,⟨⟨Z455,Z4692,Z455,Z455⟩,⟨(R Z1515 u94 94),Z5742,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7302 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3337⟩,⟨⟨Z773,(R Z5219 u124 124),Z773,Z773⟩,⟨Z1769,(R Z6242 u16 16),Z1769,Z1769⟩,⟨(R u49 Z2591 49),(R Z7459 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3632⟩,⟨⟨(R u88 Z1028 88),Z5403,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z1966 u40 40),(R Z6812 u40 40),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2801,(R (R Z7740 u64 64) u94 94),Z2801,Z2801⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3863,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1033 88),(R (R Z5432 u26 26) u90 90),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1975,(R Z6838 u64 64),Z1975,Z1975⟩,⟨Z2815,(R Z7771 u94 94),Z2815,Z2815⟩⟩,⟨⟨Z186,(R (R Z4432 u26 26) u90 90),Z186,Z186⟩,⟨(R u88 Z1247 88),(R (R Z5619 u26 26) u90 90),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u43 Z2212 43),(R (R Z7005 u70 70) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R Z4712 u124 124),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),Z5753,(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨Z2435,(R Z7315 u16 16),Z2435,Z2435⟩,Z3359⟩,⟨⟨(R u78 Z806 78),(R (R Z5238 u26 26) u90 90),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1775,(R Z6326 u40 40),Z1775,Z1775⟩,⟨(R u113 Z2612 113),(R Z7468 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3997 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1100,Z5473,Z1100,Z1100⟩,⟨Z2043,(R Z6868 u64 64),Z2043,Z2043⟩,⟨Z2841,(R (R Z7790 u64 64) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4467 u26 26) u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1362,(R (R Z5639 u26 26) u90 90),Z1362,Z1362⟩,⟨(R u107 Z2234 107),(R Z7057 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u107 Z556 107),Z4802,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1603 87),(R Z5780 u124 124),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2499 49),(R (R (R Z7364 u16 16) u40 40) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5268,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1830 107),Z6438,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2675 u124 124),(R (R Z7533 u40 40) u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4212,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R Z5503 u124 124),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2087,(R (R (R Z6926 u16 16) u40 40) u70 70),Z2087,Z2087⟩,⟨Z2880,(R Z7834 u40 40),Z2880,Z2880⟩⟩,⟨⟨(R u87 Z334 87),(R Z4544 u124 124),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1407,Z5675,Z1407,Z1407⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z7131 u40 40),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u76 Z615 76),(R (R (R Z4835 u26 26) u90 90) u124 124),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1626,Z5853,Z1626,Z1626⟩,⟨(R u113 Z2520 113),Z7398,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3505⟩,⟨⟨(R Z959 u23 23),(R Z5324 u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1876,(R (R Z6730 u64 64) u70 70),Z1876,Z1876⟩,⟨(R u113 Z2720 113),(R Z7598 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3767⟩⟩,⟨⟨⟨Z141,(R (R Z4320 u26 26) u90 90),Z141,Z141⟩,⟨(R u88 (R u87 Z1228 87) 88),(R (R Z5601 u26 26) u90 90),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6960 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2960⟩,⟨⟨Z386,Z4626,Z386,Z386⟩,⟨Z1466,Z5716,Z1466,Z1466⟩,⟨(R u109 Z2324 109),(R Z7193 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u126 Z3305 126)⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z5199,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6050 u70 70),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2553 113),Z7436,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3585⟩,⟨⟨Z998,Z5372,Z998,Z998⟩,⟨(R u109 Z1925 109),(R Z6787 u40 40),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2772,(R (R Z7622 u40 40) u64 64),Z2772,Z2772⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1064 u23 23),(R (R Z5438 u26 26) u90 90),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z6848 u94 94),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2819,(R Z7777 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4440 u26 26) u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1276 u26 26),(R (R Z5624 u26 26) u90 90),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2221 43),(R (R Z7010 u40 40) u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R (R Z4771 u26 26) u90 90),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨Z1575,Z5760,Z1575,Z1575⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7326 u16 16) u40 40),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3378⟩,⟨⟨(R u78 (R u76 Z815 76) 78),(R (R Z5243 u26 26) u90 90),(R u78 (R u76 Z815 76) 78),(R u78 (R u76 Z815 76) 78)⟩,⟨Z1779,Z6350,Z1779,Z1779⟩,⟨Z2626,Z7479,Z2626,Z2626⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4016,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1104,Z5480,Z1104,Z1104⟩,⟨Z2048,(R Z6872 u40 40),Z2048,Z2048⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z7795 u64 64) u94 94),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z300,Z4476,Z300,Z300⟩,⟨Z1371,(R (R (R Z5644 u26 26) u90 90) u124 124),Z1371,Z1371⟩,⟨(R u107 Z2240 107),(R Z7063 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u76 Z594 76),Z4809,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u87 Z1607 87),(R Z5799 u124 124),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2508 113),(R (R Z7371 u16 16) u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3465⟩,⟨⟨Z906,Z5272,Z906,Z906⟩,⟨Z1847,(R (R Z6580 u40 40) u94 94),Z1847,Z1847⟩,⟨(R Z2679 u124 124),(R Z7537 u94 94),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3722⟩⟩,⟨⟨⟨Z88,Z4236,Z88,Z88⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R Z5588 u26 26) u90 90),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2091,(R Z6933 u70 70),Z2091,Z2091⟩,⟨(R u88 Z2884 88),(R (R Z7842 u40 40) u64 64),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u87 Z342 87),Z4572,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1411,(R Z5690 u124 124),Z1411,Z1411⟩,⟨(R u45 Z2301 45),(R Z7140 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3238⟩,⟨⟨(R u45 Z634 45),Z4849,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5972,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2524 49),(R Z7405 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3521⟩,⟨⟨(R u87 Z968 87),(R (R Z5343 u26 26) u90 90),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1882,(R Z6758 u40 40),Z1882,Z1882⟩,⟨Z2747,(R Z7602 u94 94),Z2747,Z2747⟩,Z3794⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4336,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u88 (R u87 Z1232 87) 88),(R (R (R Z5605 u26 26) u90 90) u124 124),(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z2155,(R Z6966 u70 70),Z2155,Z2155⟩,(R u126 Z2978 126)⟩,⟨⟨(R u88 Z399 88),Z4636,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1475,Z5727,Z1475,Z1475⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7261 u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3319⟩,⟨⟨Z724,Z5204,Z724,Z724⟩,⟨Z1742,(R (R Z6080 u40 40) u70 70),Z1742,Z1742⟩,⟨(R u113 Z2557 113),Z7448,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3613⟩,⟨⟨Z1005,Z5378,Z1005,Z1005⟩,⟨Z1939,Z6796,Z1939,Z1939⟩,⟨(R u126 Z2777 126),(R Z7700 u94 94),(R u126 Z2777 126),(R u126 Z2777 126)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1070 87),Z5446,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R Z2017 u40 40),(R Z6852 u94 94),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2827,(R (R Z7781 u64 64) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4450 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1293,(R (R (R Z5629 u26 26) u90 90) u124 124),Z1293,Z1293⟩,⟨(R u43 Z2225 43),(R (R Z7022 u40 40) u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u43 Z525 43),(R (R Z4786 u26 26) u90 90),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1582,Z5764,Z1582,Z1582⟩,⟨(R Z2483 u110 110),(R Z7345 u16 16),(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3385⟩,⟨⟨(R u76 Z822 76),Z5248,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1784,Z6410,Z1784,Z1784⟩,⟨Z2647,(R Z7492 u94 94),Z2647,Z2647⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4040 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,(R Z5485 u124 124),Z1114,Z1114⟩,⟨Z2079,(R Z6888 u70 70),Z2079,Z2079⟩,⟨Z2871,(R Z7803 u40 40),Z2871,Z2871⟩⟩,⟨⟨Z315,Z4492,Z315,Z315⟩,⟨Z1387,(R (R (R Z5651 u26 26) u90 90) u124 124),Z1387,Z1387⟩,⟨(R u43 Z2245 43),(R Z7076 u40 40),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u76 Z604 76),(R (R Z4827 u26 26) u90 90),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u87 Z1612 87),(R Z5829 u124 124),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2512 113),(R (R Z7383 u16 16) u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3491⟩,⟨⟨(R Z930 u90 90),Z5281,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1859 u40 40),(R Z6605 u40 40),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u49 Z2687 49),(R Z7552 u40 40),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4280,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R (R Z5592 u26 26) u90 90),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2095,(R Z6939 u70 70),Z2095,Z2095⟩,(R u49 Z2898 49)⟩,⟨⟨(R u87 Z346 87),Z4600,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1422,Z5701,Z1422,Z1422⟩,⟨(R u45 Z2310 45),(R Z7146 u40 40),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3260⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4867,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u88 Z1660 88),(R Z5996 u94 94),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u49 Z2529 49),(R Z7414 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3528⟩,⟨⟨(R u87 Z980 87),(R (R Z5347 u26 26) u90 90),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1887,(R (R Z6773 u16 16) u40 40),Z1887,Z1887⟩,⟨Z2757,Z7607,Z2757,Z2757⟩,Z3810⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4354,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u88 (R u87 Z1236 87) 88),(R (R Z5610 u26 26) u90 90),(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨Z2178,(R (R Z6983 u70 70) u94 94),Z2178,Z2178⟩,(R u43 Z3005 43)⟩,⟨⟨(R u65 Z440 65),Z4676,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1510,Z5737,Z1510,Z1510⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7297 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3324⟩,⟨⟨(R Z749 u16 16),Z5213,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1755,(R Z6134 u94 94),Z1755,Z1755⟩,⟨(R u49 Z2578 49),(R Z7456 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3618⟩,⟨⟨(R u88 Z1022 88),Z5383,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1962,Z6801,Z1962,Z1962⟩,⟨Z2787,(R Z7711 u64 64),Z2787,Z2787⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3984,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1082 87),Z5453,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2022,(R Z6857 u40 40),Z2022,Z2022⟩,⟨(R u87 Z2832 87),(R (R (R Z7786 u40 40) u64 64) u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z251,(R (R (R Z4458 u26 26) u90 90) u124 124),Z251,Z251⟩,⟨(R Z1305 u90 90),(R (R Z5634 u26 26) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2229 107),(R (R (R Z7026 u40 40) u64 64) u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4794,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1591,(R Z5771 u124 124),Z1591,Z1591⟩,⟨(R u49 Z2491 49),(R Z7357 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3412⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5262,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1818 107),Z6422,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2652,(R Z7522 u94 94),Z2652,Z2652⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4202 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1125 88),Z5494,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2083,(R (R Z6908 u70 70) u94 94),Z2083,Z2083⟩,⟨(R u88 Z2876 88),(R Z7818 u40 40),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z328,Z4516,Z328,Z328⟩,⟨Z1391,Z5662,Z1391,Z1391⟩,⟨(R u107 Z2269 107),(R Z7098 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩,⟨⟨(R u76 Z610 76),(R (R Z4831 u26 26) u90 90),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1617,(R Z5840 u124 124),Z1617,Z1617⟩,⟨(R u113 Z2516 113),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3498⟩,⟨⟨(R Z934 u90 90),Z5306,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1866,(R Z6708 u64 64),Z1866,Z1866⟩,⟨(R u113 Z2708 113),Z7583,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4300,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1188 87),(R (R Z5597 u26 26) u90 90),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2099,(R Z6943 u70 70),Z2099,Z2099⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z4608,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u76 Z1445 76),Z5710,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2320 109),(R Z7160 u40 40),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u126 Z3292 126)⟩,⟨⟨(R u109 Z663 109),(R Z4895 u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u88 Z1671 88),(R Z6008 u40 40),(R u88 Z1671 88),(R u88 Z1671 88)⟩,⟨(R u113 Z2549 113),Z7419,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3559⟩,⟨⟨Z991,Z5352,Z991,Z991⟩,⟨(R u45 Z1892 45),Z6783,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2764,(R Z7617 u64 64),Z2764,Z2764⟩,Z3817⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z4424 u26 26) u90 90),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u88 Z1240 88),(R (R (R Z5614 u26 26) u90 90) u124 124),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R Z2202 u110 110),(R (R Z7001 u70 70) u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u107 Z3041 107)⟩,⟨⟨Z459,Z4696,Z459,Z459⟩,⟨(R Z1516 u94 94),(R Z5744 u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7303 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3351⟩,⟨⟨Z774,Z5221,Z774,Z774⟩,⟨Z1770,Z6296,Z1770,Z1770⟩,⟨(R u113 Z2602 113),(R (R Z7460 u64 64) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3633⟩,⟨⟨Z1029,Z5407,Z1029,Z1029⟩,⟨(R Z1967 u40 40),Z6813,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2804,(R Z7754 u40 40),Z2804,Z2804⟩,Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25914 ok25914)
