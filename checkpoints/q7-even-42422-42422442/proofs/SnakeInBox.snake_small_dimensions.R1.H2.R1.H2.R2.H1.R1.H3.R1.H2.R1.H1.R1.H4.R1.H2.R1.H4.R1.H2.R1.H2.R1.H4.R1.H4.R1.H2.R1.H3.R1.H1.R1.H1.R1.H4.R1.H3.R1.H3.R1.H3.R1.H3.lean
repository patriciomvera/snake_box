import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s20371 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6442975256) (lf 90117) (lf 90117)) (node (lf 127005875298439) (lf 747685508200841224) (lf 127005875298439) (lf 127005875298439)) (node (lf 100948774286038799349235726) (lf 129754989428792) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3350935)) (node (node (lf 1138699) (lf 4832362524) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 846770197829599244) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 794719) (lf 3375485)) (node (node (lf 88520417992845) (lf 774711500521963560) (lf 88520417992845) (lf 88520417992845)) (node (lf 65425170178103) (lf 1071946882005975076) (lf 65425170178103) (lf 65425170178103)) (lf 8389501005) (lf 107213926957100)) (node (node (lf 1946378259) (lf 100062001102902) (lf 1946378259) (lf 1946378259)) (node (lf 175926223028280) (lf 747687705076613156) (lf 175926223028280) (lf 175926223028280)) (lf 3514795) (lf 837748701165731856))) (node (node (node (lf 7158066364012550996100) (lf 837756396002066460) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920940896786378440712) (lf 738665112659066888) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 44535523123217) (lf 129754989428840) (lf 44535523123217) (lf 44535523123217)) (lf 3244363)) (node (node (lf 15944059559941) (lf 8322285596) (lf 15944059559941) (lf 15944059559941)) (node (lf 97318323159184) (lf 846770197963816974) (lf 97318323159184) (lf 97318323159184)) (lf 1990887) (lf 107214866432024)) (node (node (lf 114910844559497) (lf 7527082324569524437036) (lf 114910844559497) (lf 114910844559497)) (node (lf 31339638497305) (lf 855777398426681386) (lf 31339638497305) (lf 31339638497305)) (lf 16040911055) (lf 107214866743354)) (node (node (lf 1279072873654419468) (lf 102261024358458) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1026932878448541828) (lf 846770199574429734) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 3522835) (lf 112155286536216))) (node (node (node (lf 11074117765) (lf 92367298560028) (lf 11074117765) (lf 11074117765)) (node (lf 129204227498123) (lf 103363220275208) (lf 129204227498123) (lf 129204227498123)) (lf 679955) (lf 3359063)) (node (node (lf 774698310208405636) (lf 7527082316872943042590) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102816619585683) (lf 103364831641620) (lf 102816619585683) (lf 102816619585683)) (lf 7852564549) (lf 100066497314844)) (node (node (lf 15944596496389) (lf 94566322176044) (lf 15944596496389) (lf 15944596496389)) (node (lf 105015911211163) (lf 103366039699506) (lf 105015911211163) (lf 105015911211163)) (lf 68727329169461) (lf 6443139139)) (node (node (lf 1319056) (lf 113254932742208) (lf 1319056) (lf 1319056)) (node (lf 7181295691) (lf 882808892466692138) (lf 7181295691) (lf 7181295691)) (lf 3473695) (lf 837761893560287256))) (node (node (node (lf 22541666164743) (lf 98964368424988) (lf 22541666164743) (lf 22541666164743)) (node (lf 103915460059301) (lf 846754804666581004) (lf 103915460059301) (lf 103915460059301)) (lf 1810587) (lf 3211625)) (node (node (lf 113809185431687) (lf 86866250956830) (lf 113809185431687) (lf 113809185431687)) (node (lf 64325255864357) (lf 103364025581588) (lf 64325255864357) (lf 64325255864357)) (lf 7315742763) (lf 10939531292)) (node (node (lf 1677910023) (lf 98964368523316) (lf 1677910023) (lf 1677910023)) (node (lf 4362592311) (lf 129754989854828) (lf 4362592311) (lf 4362592311)) (lf 1711436586065690716) (lf 79171279880208)) (node (node (lf 99517145063557) (lf 112158508318796) (lf 99517145063557) (lf 99517145063557)) (node (lf 130306155323589) (lf 129754989985900) (lf 130306155323589) (lf 130306155323589)) (lf 3391789) (lf 100059853537304)))) (node (node (node (node (lf 1204357) (lf 112155823800344) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 87970057486344) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405532717199) (lf 936853188714823742) (lf 131405532717199) (lf 131405532717199)) (lf 3473729)) (node (node (lf 2885804043) (lf 6442975260) (lf 2885804043) (lf 2885804043)) (node (lf 2886000655) (lf 103363489103884) (lf 2886000655) (lf 2886000655)) (lf 1585320401457348688) (lf 3473789)) (node (node (lf 97316511015049) (lf 819747495453573160) (lf 97316511015049) (lf 97316511015049)) (node (lf 12752183474) (lf 801732003874881574) (lf 12752183474) (lf 12752183474)) (lf 130307900154029) (lf 98960543318068)) (node (node (lf 2080595979) (lf 100063880216630) (lf 2080595979) (lf 2080595979)) (node (lf 1614019) (lf 96768029949988) (lf 1614019) (lf 1614019)) (lf 3293449) (lf 79173159223312))) (node (node (node (lf 2483101701) (lf 86867055984668) (lf 2483101701) (lf 2483101701)) (node (lf 97318121808009) (lf 7674593206973476683784) (lf 97318121808009) (lf 97318121808009)) (node (lf 6510223437) (lf 7674728344649111994430) (lf 6510223437) (lf 6510223437)) (lf 3457357)) (node (node (lf 42334217805837) (lf 6862945487022662680606) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318323159184) (lf 936826793187803150) (lf 97318323159184) (lf 97318323159184)) (lf 1925283) (lf 13086752792)) (node (node (lf 7674638247921714299016) (lf 819749698503360556) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11511056563710483300376) (lf 1062942981286101034) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 7449944145) (lf 5637668899)) (node (node (lf 10551960982613777399822) (lf 102261024423994) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302181895) (lf 846774597621006374) (lf 5302181895) (lf 5302181895)) (lf 3375385) (lf 8321728536))) (node (node (node (lf 13221798021) (lf 94562295316508) (lf 13221798021) (lf 13221798021)) (node (lf 8633913990596238000266) (lf 882808890184990728) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 680007) (lf 3391835)) (node (node (lf 918828891648401540) (lf 819741997895434270) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8929061901273753084066) (lf 87970863185940) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 15369543845) (lf 4295254044)) (node (node (lf 46732801155093) (lf 7527091336166825705524) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227824150620029082) (lf 12617777208) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 13724936101521842143284) (lf 79166716444688)) (node (node (lf 417827) (lf 112155823800384) (lf 417827) (lf 417827)) (node (lf 15772262603) (lf 1071960076816597034) (lf 15772262603) (lf 15772262603)) (lf 3195173) (lf 837764092583575576))) (node (node (node (lf 40133852274697) (lf 918834384642424860) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915728511141) (lf 765699906978791436) (lf 103915728511141) (lf 103915728511141)) (lf 137453719077018) (lf 3408241)) (node (node (lf 711647915559436422) (lf 86869740617758) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103915996995733) (lf 103364025974804) (lf 103915996995733) (lf 103915996995733)) (lf 16040960235) (lf 13087244316)) (node (node (lf 2080563207) (lf 98964368785460) (lf 2080563207) (lf 2080563207)) (node (lf 34638576148511) (lf 936856485370658884) (lf 34638576148511) (lf 34638576148511)) (lf 1958079) (lf 6715326490739862650896)) (node (node (lf 6641602578041397330052) (lf 11812470879) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 130306155323533) (lf 1062957276011003972) (lf 130306155323533) (lf 130306155323533)) (lf 3162419) (lf 100063880069144)))) (node (node (node (node (lf 1204359) (lf 113256140750872) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 87970057879560) (lf 57727112241189) (lf 57727112241189)) (node (lf 130855844044942) (lf 104466222055486) (lf 130855844044942) (lf 130855844044942)) (lf 3178821)) (node (node (lf 13624254603) (lf 8322088988) (lf 13624254603) (lf 13624254603)) (node (lf 7449436175) (lf 747685508603494414) (lf 7449436175) (lf 7449436175)) (lf 942183) (lf 107214866432035)) (node (node (lf 88520417976457) (lf 837761896110571560) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737953558581) (lf 936839992696242214) (lf 35737953558581) (lf 35737953558581)) (lf 130307833036972) (lf 100060054945846)) (node (node (lf 10671579275) (lf 927841587118587958) (lf 10671579275) (lf 10671579275)) (node (lf 46734143692805) (lf 103365099323428) (lf 46734143692805) (lf 46734143692805)) (lf 3244301) (lf 86863432089624))) (node (node (node (lf 4630618117) (lf 810740295393411100) (lf 4630618117) (lf 4630618117)) (node (lf 92919873962120) (lf 7674611221371986198536) (lf 92919873962120) (lf 92919873962120)) (lf 53331750363153) (lf 3440975)) (node (node (lf 81000834017453136196747268) (lf 6862963501421172195358) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 92484965266054652776169490) (lf 103363623321614) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1876069) (lf 6442737688)) (node (node (lf 82814444134824463330082835) (lf 837764097012875308) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11585104751532957909034) (lf 12617908384) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 202317522370640) (lf 10939531328)) (node (node (lf 87971601793166) (lf 918836585008037946) (lf 87971601793166) (lf 87971601793166)) (node (lf 44535120437257) (lf 882808892198256678) (lf 44535120437257) (lf 44535120437257)) (lf 3375389) (lf 819741997224149016))) (node (node (node (lf 2617319431) (lf 819754091852234780) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964965) (lf 7231979435594699227144) (lf 59926403964965) (lf 59926403964965)) (lf 1007709) (lf 3440993)) (node (node (lf 2080514063) (lf 819741999237611550) (lf 2080514063) (lf 2080514063)) (node (lf 1482805) (lf 738671706507608084) (lf 1482805) (lf 1482805)) (lf 7047274535) (lf 13086818332)) (node (node (lf 83418980840616371454885892) (lf 837768492375031860) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12685099188) (lf 10738270264) (lf 12685099188) (lf 12685099188)) (lf 8389615675) (lf 79169132363792)) (node (node (lf 1466531) (lf 113256140750912) (lf 1466531) (lf 1466531)) (node (lf 59928820162629) (lf 114361021104184) (lf 59928820162629) (lf 59928820162629)) (lf 3162407) (lf 819754091852234776))) (node (node (node (lf 79791760605869319544422404) (lf 100063880069148) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304812916909) (lf 103364831576076) (lf 130304812916909) (lf 130304812916909)) (lf 6510321693) (lf 3506545)) (node (node (lf 1187857) (lf 86867861733406) (lf 1187857) (lf 1187857)) (node (lf 103366241173668) (lf 747687708834709540) (lf 103366241173668) (lf 103366241173668)) (lf 16846282987) (lf 86865713848350)) (node (node (lf 31337759285257) (lf 7600896327959819272246) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819325111) (lf 1062963872007028816) (lf 12819325111) (lf 12819325111)) (lf 3195139) (lf 6346436645261274316816)) (node (node (lf 8412526040113556504708) (lf 846753704886501384) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8117504253868195217548) (lf 103366038847538) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3178809) (lf 927843783054671896)))) (node (node (node (node (lf 1335435) (lf 756691601501437980) (lf 1335435) (lf 1335435)) (node (lf 31338833158153) (lf 738665109437841416) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750412365) (lf 1071964476071067716) (lf 53331750412365) (lf 53331750412365)) (lf 3293509)) (node (node (lf 13624500363) (lf 113256140750876) (lf 13624500363) (lf 13624500363)) (node (lf 7449600015) (lf 103364831592462) (lf 7449600015) (lf 7449600015)) (lf 1990885) (lf 107212987154456)) (node (node (lf 114909770817677) (lf 92364614402088) (lf 114909770817677) (lf 114909770817677)) (node (lf 35737953558553) (lf 96768433061930) (lf 35737953558553) (lf 35737953558553)) (lf 7449927759) (lf 107214866546746)) (node (node (lf 1279038238836817932) (lf 102259413745722) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907840311429) (lf 103365099716644) (lf 125907840311429) (lf 125907840311429)) (lf 3457297) (lf 100059182235672))) (node (node (node (lf 10000343173) (lf 92363808899100) (lf 10000343173) (lf 10000343173)) (node (lf 3959791659) (lf 936845488643768328) (lf 3959791659) (lf 3959791659)) (lf 14027440332) (lf 3391829)) (node (node (lf 95117487743109) (lf 6715425577628246376478) (lf 95117487743109) (lf 95117487743109)) (node (lf 102816619602099) (lf 765699907515662356) (lf 102816619602099) (lf 102816619602099)) (lf 7047258149) (lf 13087244312)) (node (node (lf 1220629) (lf 94563637657644) (lf 1220629) (lf 1220629)) (node (lf 105016045559987) (lf 11812470888) (lf 105016045559987) (lf 105016045559987)) (lf 16846315699) (lf 113262784577614)) (node (node (lf 104464276209806) (lf 927843786141843514) (lf 104464276209806) (lf 104464276209806)) (node (lf 12101532530700077023240) (lf 103365905563690) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 3490077) (lf 86867861291032))) (node (node (node (lf 11208351879) (lf 918833285130780700) (lf 11208351879) (lf 11208351879)) (node (lf 97318390292645) (lf 936823496263729160) (lf 97318390292645) (lf 97318390292645)) (lf 1007643) (lf 3539297)) (node (node (lf 81605370651179753903570950) (lf 837756396941819934) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 29140480991253) (lf 936845489449074708) (lf 29140480991253) (lf 29140480991253)) (lf 7047258185) (lf 10939432988)) (node (node (lf 98966046916740) (lf 918833285130879028) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564735) (lf 104466222415934) (lf 1564735) (lf 1564735)) (lf 16846315707) (lf 810727101253779472)) (node (node (lf 88255274414891845003001860) (lf 8322285632) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100344827939109294114947084) (lf 104466222547006) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3506473) (lf 98961684070424))) (node (node (node (lf 79174032212100) (lf 927843783054671900) (lf 79174032212100) (lf 79174032212100)) (node (lf 130303739076749) (lf 87970326413324) (lf 130303739076749) (lf 130303739076749)) (lf 8389369933) (lf 3252619)) (node (node (lf 1225023080250851340) (lf 774711499179786280) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 34638441930803) (lf 103365100175396) (lf 34638441930803) (lf 34638441930803)) (lf 15772246187) (lf 927848736225869854)) (node (node (lf 1261038683667218440) (lf 100060390490166) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 175926223028280) (lf 129753110446188) (lf 175926223028280) (lf 175926223028280)) (lf 3285391) (lf 6863008529720864587792)) (node (node (lf 6912663591) (lf 7674485120582419595272) (lf 6912663591) (lf 6912663591)) (node (lf 8707854109071898083468) (lf 1071960077353467954) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3359035) (lf 4832362520))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8322023448) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 819747502366670982) (lf 765699906710355976) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 100949364644900102929465358) (lf 130854501072952) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3375425)) (node (node (lf 1006739467) (lf 112155286831132) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 103365905317900) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 778319) (lf 3391869)) (node (node (lf 97316511015053) (lf 774711501327269928) (lf 97316511015053) (lf 97316511015053)) (node (lf 93696104730989123407757334) (lf 90170691846180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 8389500973) (lf 94568939749420)) (node (node (lf 1946378251) (lf 100063880151094) (lf 1946378251) (lf 1946378251)) (node (lf 21475369016) (lf 846770199440212004) (lf 21475369016) (lf 21475369016)) (lf 3178761) (lf 79169669562384))) (node (node (node (lf 1089541) (lf 86865713807388) (lf 1089541) (lf 1089541)) (node (lf 97318121824421) (lf 792724803009429512) (lf 97318121824421) (lf 97318121824421)) (node (lf 6510223439) (lf 130854501073000) (lf 6510223439) (lf 6510223439)) (lf 3293515)) (node (node (lf 24740957921293) (lf 6346436652957855711262) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879678120) (lf 103365905334286) (lf 11879678120) (lf 11879678120)) (lf 1892547) (lf 4295254040)) (node (node (lf 114910844690577) (lf 819749694476828716) (lf 114910844690577) (lf 114910844690577)) (node (lf 35737953443865) (lf 882798996190953514) (lf 35737953443865) (lf 35737953443865)) (lf 131407344877774) (lf 107214866972730)) (node (node (lf 1302559) (lf 102262903406650) (lf 1302559) (lf 1302559)) (node (lf 5302198343) (lf 96768163774502) (lf 5302198343) (lf 5302198343)) (lf 3178773) (lf 113254932381720))) (node (node (node (lf 13221601413) (lf 810742494416699420) (lf 13221601413) (lf 13221601413)) (node (lf 837764100167843978) (lf 936823494652919816) (lf 837764100167843978) (lf 837764100167843978)) (lf 64327135043605) (lf 3424599)) (node (node (lf 7527046280383705464964) (lf 810734799982854174) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 133603213631667) (lf 855771900063236116) (lf 133603213631667) (lf 133603213631667)) (lf 6778560549) (lf 107214597963804)) (node (node (lf 29139004497941) (lf 94566322274348) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001528610987) (lf 882803394237464626) (lf 138001528610987) (lf 138001528610987)) (lf 13724936101522781798452) (lf 13087014996)) (node (node (lf 303139) (lf 5637734464) (lf 303139) (lf 303139)) (node (lf 5302214667) (lf 936852087995236394) (lf 5302214667) (lf 5302214667)) (lf 3490079) (lf 92363272028184))) (node (node (node (lf 40133852209159) (lf 837769590141796380) (lf 40133852209159) (lf 40133852209159)) (node (lf 95119232770189) (lf 720657313635139596) (lf 95119232770189) (lf 95119232770189)) (lf 2056395) (lf 3309929)) (node (node (lf 113810124972175) (lf 918821190502973470) (lf 113810124972175) (lf 113810124972175)) (node (lf 64325255864341) (lf 855765297222058004) (lf 64325255864341) (lf 64325255864341)) (lf 7449960523) (lf 6442999836)) (node (node (lf 3691192343) (lf 918833285667848244) (lf 3691192343) (lf 3691192343)) (node (lf 35738356211743) (lf 130854501482606) (lf 35738356211743) (lf 35738356211743)) (lf 1711436585663037532) (lf 79173158928400)) (node (node (lf 125906229469349) (lf 113256140800078) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912724033677) (lf 130854501613678) (lf 114912724033677) (lf 114912724033677)) (lf 3359023) (lf 100060390408216)))) (node (node (node (node (lf 1335429) (lf 112156629106712) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 103364831543304) (lf 1384489) (lf 1384489)) (node (lf 130855844045002) (lf 104466221957182) (lf 130855844045002) (lf 130855844045002)) (lf 3506497)) (node (node (lf 9597722763) (lf 8322023452) (lf 9597722763) (lf 9597722763)) (node (lf 7449436199) (lf 1062952875548573708) (lf 7449436199) (lf 7449436199)) (lf 193520556818524) (lf 3506557)) (node (node (lf 97317584773263) (lf 819747496795750440) (lf 97317584773263) (lf 97317584773263)) (node (lf 12282380454) (lf 91270202982438) (lf 12282380454) (lf 12282380454)) (lf 130307497500845) (lf 837769590141796387)) (node (node (lf 3959676955) (lf 918834385179476022) (lf 3959676955) (lf 3959676955)) (node (lf 1663171) (lf 801730897383931940) (lf 1663171) (lf 1663171)) (lf 3326217) (lf 918813493921644560))) (node (node (node (lf 4630585349) (lf 86867861291036) (lf 4630585349) (lf 4630585349)) (node (lf 792726454291169416) (lf 747672311913824264) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 53331750395921) (lf 882809987549134910) (lf 53331750395921) (lf 53331750395921)) (lf 3490125)) (node (node (lf 80999653353768227677749252) (lf 756691603112132638) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 855787292823371790) (lf 1466419) (lf 1466419)) (lf 1990851) (lf 113262784528408)) (node (node (lf 7674638256168252850316) (lf 837764092986343468) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1531963) (lf 93469226729514) (lf 1531963) (lf 1531963)) (lf 7315726417) (lf 10939433024)) (node (node (lf 10551960982613777367054) (lf 102262903472186) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 6912794631) (lf 103365233541158) (lf 6912794631) (lf 6912794631)) (lf 3408153) (lf 756691601501437976))) (node (node (node (lf 7231862348606289805445) (lf 94562832187420) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1053944578863022218) (lf 936852085713534984) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 581655) (lf 3318163)) (node (node (lf 1171471) (lf 819741998432305182) (lf 1171471) (lf 1171471)) (node (lf 8929043885775664726162) (lf 1062937482922655764) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 129757741613220) (lf 10939269148)) (node (node (lf 46731190509573) (lf 819754093865517108) (lf 46731190509573) (lf 46731190509573)) (node (lf 9224227824150619963546) (lf 104464342564920) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7986798647) (lf 711647907975200784)) (node (node (lf 1351843) (lf 112156629106752) (lf 1351843) (lf 1351843)) (node (lf 13758980235) (lf 103366039830578) (lf 13758980235) (lf 13758980235)) (lf 3227941) (lf 94562295316504))) (node (node (node (lf 40134926082057) (lf 927841584031383580) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390243469) (lf 96767761809420) (lf 97318390243469) (lf 97318390243469)) (lf 6510321749) (lf 3441009)) (node (node (lf 927820697673220230) (lf 86867861635102) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 99517816152213) (lf 1062952876085444628) (lf 99517816152213) (lf 99517816152213)) (lf 16846266603) (lf 819744752982736926)) (node (node (lf 3691241495) (lf 837769590544482358) (lf 3691241495) (lf 3691241495)) (node (lf 4228341791) (lf 107762877792324) (lf 4228341791) (lf 4228341791)) (lf 16779165886) (lf 6862900443329807499280)) (node (node (lf 8412526040113757855906) (lf 855775195041349670) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 130306960629957) (lf 114361021399120) (lf 130306960629957) (lf 130306960629957)) (lf 3195187) (lf 102258876825624)))) (node (node (node (node (lf 1335431) (lf 6443139096) (lf 1335431) (lf 1335431)) (node (lf 31338833174537) (lf 87970057977864) (lf 31338833174537) (lf 31338833174537)) (node (lf 130855776895118) (lf 936856487249707076) (lf 130855776895118) (lf 130855776895118)) (lf 3195205)) (node (node (lf 11476787339) (lf 112155823800348) (lf 11476787339) (lf 11476787339)) (node (lf 4228177935) (lf 765699907113009166) (lf 4228177935) (lf 4228177935)) (lf 106994141370981130044981282) (lf 107212047613968)) (node (node (lf 97316510998665) (lf 837761897989619752) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339772813353) (lf 91270203375654) (lf 31339772813353) (lf 31339772813353)) (lf 130307430383788) (lf 102258876825635)) (node (node (lf 12550660251) (lf 100062001266742) (lf 12550660251) (lf 12550660251)) (node (lf 97926681079912863791333380) (lf 90166933258276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 3293453) (lf 92361661317144))) (node (node (node (lf 4630683653) (lf 819747494782369820) (lf 4630683653) (lf 4630683653)) (node (lf 96768366002312) (lf 96766150508552) (lf 96768366002312) (lf 96768366002312)) (lf 5436416017) (lf 3457359)) (node (node (lf 81000834017453136398098436) (lf 774706001621647390) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 92487031319406406334308386) (lf 1062952875682791438) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 7315726437) (lf 10939531288)) (node (node (lf 10403094675) (lf 94562832351276) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 104465417109566) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 202317522337872) (lf 13087014976)) (node (node (lf 104464343359642) (lf 918836586887086138) (lf 104464343359642) (lf 104464343359642)) (node (lf 57729259970569) (lf 936852087726800934) (lf 57729259970569) (lf 57729259970569)) (lf 3391773) (lf 837756396002066456))) (node (node (node (lf 2617368583) (lf 837768490630152220) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964941) (lf 7674701293364533772296) (lf 59926403964941) (lf 59926403964941)) (lf 761883) (lf 3473761)) (node (node (lf 5301739535) (lf 819742000042917918) (lf 5301739535) (lf 5301739535)) (node (lf 31339638579237) (lf 846766899831537684) (lf 31339638579237) (lf 31339638579237)) (lf 16040911015) (lf 112163272884252)) (node (node (lf 98966046916740) (lf 837768493180338228) (lf 98966046916740) (lf 98966046916740)) (node (lf 12685099180) (lf 129753110380600) (lf 12685099180) (lf 12685099180)) (lf 2056435) (lf 79170474541072)) (node (node (lf 1351717) (lf 113258019799104) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 11812012088) (lf 44535388872717) (lf 44535388872717)) (lf 3211559) (lf 837768490630152216))) (node (node (node (lf 92918464454791) (lf 102258876825628) (lf 92918464454791) (lf 92918464454791)) (node (lf 130304007577741) (lf 882793497290637324) (lf 130304007577741) (lf 130304007577741)) (lf 6241820749) (lf 3178869)) (node (node (lf 9346855575561) (lf 86869740781598) (lf 9346855575561) (lf 9346855575561)) (node (lf 99517749035156) (lf 765702107344224292) (lf 99517749035156) (lf 99517749035156)) (lf 16040943819) (lf 89620801388574)) (node (node (lf 1261021641035644936) (lf 837769591886659638) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12819325087) (lf 114359947657296) (lf 12819325087) (lf 12819325087)) (lf 3219847) (lf 774698305040252944)) (node (node (lf 1368103) (lf 7231754255613330292744) (lf 1368103) (lf 1368103)) (node (lf 8707800064226900869260) (lf 97864319959090) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3211577) (lf 102260219002904)))) (node (node (node (node (lf 1597579) (lf 774706000279355420) (lf 1597579) (lf 1597579)) (node (lf 57728185999397) (lf 846766899026231304) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436465229) (lf 114361826607184) (lf 5436465229) (lf 5436465229)) (lf 3342661)) (node (node (lf 7453250302387237781643) (lf 113258019799068) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1360147563424301070) (lf 846766899428884494) (lf 1360147563424301070) (lf 1360147563424301070)) (lf 1876163) (lf 107214597963800)) (node (node (lf 114910844559501) (lf 92365419708456) (lf 114910844559501) (lf 114910844559501)) (node (lf 31339772715033) (lf 801734202898137130) (lf 31339772715033) (lf 31339772715033)) (lf 909415) (lf 927848738104918074)) (node (node (lf 10478164980977407000588) (lf 918836583665762362) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125358017388738) (lf 1062952877159186468) (lf 125358017388738) (lf 125358017388738)) (lf 3490065) (lf 102258473926680))) (node (node (node (lf 11074084997) (lf 918826688060915740) (lf 11074084997) (lf 11074084997)) (node (lf 3959775243) (lf 96766150901768) (lf 3959775243) (lf 3959775243)) (lf 14027440272) (lf 3424597)) (node (node (lf 112709673787525) (lf 6862999530218191224862) (lf 112709673787525) (lf 112709673787525)) (node (lf 100617462112403) (lf 96767761874964) (lf 100617462112403) (lf 100617462112403)) (lf 7852630117) (lf 89620801110044)) (node (node (lf 15944596496403) (lf 94564442964012) (lf 15944596496403) (lf 15944596496403)) (node (lf 103916399648939) (lf 129754184548460) (lf 103916399648939) (lf 103916399648939)) (lf 16779206834) (lf 113262784675918)) (node (node (lf 10805821584) (lf 102261024522298) (lf 10805821584) (lf 10805821584)) (node (lf 12101532530700077006856) (lf 846774597889441834) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 3522845) (lf 86869740339224))) (node (node (node (lf 91268995678343) (lf 927840484519739420) (lf 91268995678343) (lf 91268995678343)) (node (lf 103915728511147) (lf 8707800026287440527368) (lf 103915728511147) (lf 103915728511147)) (lf 104576584825608356753915930) (lf 3162467)) (node (node (lf 87420906365067) (lf 837756397747126302) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987412517) (lf 96766956306452) (lf 64324987412517) (lf 64324987412517)) (lf 7047028777) (lf 5637693468)) (node (node (lf 12080816260) (lf 927840484519837748) (lf 12080816260) (lf 12080816260)) (node (lf 35738356244535) (lf 107764757299268) (lf 35738356244535) (lf 35738356244535)) (lf 16846250171) (lf 819734300642738192)) (node (node (lf 99517413531813) (lf 6443139144) (lf 99517413531813) (lf 99517413531813)) (node (lf 130306155323595) (lf 107764757430340) (lf 130306155323595) (lf 130306155323595)) (lf 3522857) (lf 98962489376792))) (node (node (node (lf 756683911430455428) (lf 102260219002908) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 6936768500368374268044) (lf 846766899294666764) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 6241755165) (lf 3449251)) (node (node (lf 1225023080250851336) (lf 774711499716657192) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 31339772796967) (lf 882795697656070180) (lf 31339772796967) (lf 31339772796967)) (lf 1941613) (lf 107212987596830)) (node (node (lf 1261038683667202056) (lf 918834384642506806) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 175926223028280) (lf 792724804888477732) (lf 175926223028280) (lf 175926223028280)) (lf 3293443) (lf 819734301314039824)) (node (node (lf 88859811120682653817520134) (lf 720657313366704136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695823) (lf 103366039339058) (lf 1695823) (lf 1695823)) (lf 3391803) (lf 112155286831128))))) (node (node (node (node (node (lf 1106053) (lf 5637734424) (lf 1106053) (lf 1106053)) (node (lf 1035927981128999074) (lf 96767761776648) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 100949364644900102929432590) (lf 12617416760) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3408193)) (node (node (lf 2885787659) (lf 113254932676636) (lf 2885787659) (lf 2885787659)) (node (lf 8707709976289488437388) (lf 855787292689154060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 778271) (lf 3416479)) (node (node (lf 114908697059469) (lf 774711503206318120) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015642841255) (lf 765703206855852070) (lf 105015642841255) (lf 105015642841255)) (lf 7315497005) (lf 98960341893155)) (node (node (lf 3959660571) (lf 100061195862070) (lf 3959660571) (lf 3959660571)) (node (lf 565315) (lf 96768029556772) (lf 565315) (lf 565315)) (lf 3211529) (lf 79170474868752))) (node (node (node (lf 872488965) (lf 86866250678300) (lf 872488965) (lf 872488965)) (node (lf 92919941079177) (lf 747672308692598792) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750395977) (lf 1071986466303623276) (lf 53331750395977) (lf 53331750395977)) (lf 3342667)) (node (node (lf 42333143965709) (lf 6641584558137745408030) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879678096) (lf 846774596010393614) (lf 11879678096) (lf 11879678096)) (lf 1990891) (lf 10939269144)) (node (node (lf 6493974569610265067656) (lf 819749695819005996) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11511056563710617616424) (lf 936842191719497770) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 7449976937) (lf 13086818368)) (node (node (lf 10551960965571011592206) (lf 927843783054786618) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 6912811079) (lf 103365905530918) (lf 6912811079) (lf 6912811079)) (lf 3277077) (lf 5637373976))) (node (node (node (lf 11074183301) (lf 819749693805658140) (lf 11074183301) (lf 11074183301)) (node (lf 1053944578930204834) (lf 74773770469384) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12544200348022960848916) (lf 3490135)) (node (node (lf 918828891648401546) (lf 810734800788160542) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 133602945163411) (lf 882793497827508244) (lf 133602945163411) (lf 133602945163411)) (lf 15906676933) (lf 102265520603164)) (node (node (lf 46731190542357) (lf 6863008549512073887796) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010609527555859234970) (lf 936846589766008882) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 13724904574675183108148) (lf 13087244372)) (node (node (lf 319523) (lf 6443040832) (lf 319523) (lf 319523)) (node (lf 99740291179273090748661770) (lf 103365502369834) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3522847) (lf 92365419511832))) (node (node (node (lf 40133852209157) (lf 100059853537308) (lf 40133852209157) (lf 40133852209157)) (node (lf 130303739125925) (lf 738678309214519308) (lf 130303739125925) (lf 130303739125925)) (lf 1663131) (lf 3285391)) (node (node (lf 113810124955787) (lf 86867056263198) (lf 113810124955787) (lf 113810124955787)) (node (lf 64324987297813) (lf 81371645542420) (lf 64324987297813) (lf 64324987297813)) (lf 7449960491) (lf 13087014940)) (node (node (lf 2080563219) (lf 927840484922605620) (lf 2080563219) (lf 2080563219)) (node (lf 4362592287) (lf 12617777268) (lf 4362592287) (lf 4362592287)) (lf 2056431) (lf 6346391609265000529936)) (node (node (lf 99517413499013) (lf 8322285652) (lf 99517413499013) (lf 99517413499013)) (node (lf 130306960662733) (lf 12617908340) (lf 130306960662733) (lf 130306960662733)) (lf 3457327) (lf 100061195714584)))) (node (node (node (node (lf 1597573) (lf 112158508154904) (lf 1597573) (lf 1597573)) (node (lf 31338833174565) (lf 882793497022201864) (lf 31338833174565) (lf 31338833174565)) (node (lf 114363102478478) (lf 1062953978281427006) (lf 114363102478478) (lf 114363102478478)) (lf 3522881)) (node (node (lf 10403029131) (lf 113254932742172) (lf 10403029131) (lf 10403029131)) (node (lf 4228210703) (lf 1071960074803331084) (lf 4228210703) (lf 4228210703)) (lf 1585320401457348688) (lf 3539325)) (node (node (lf 114909770817679) (lf 837761893963087912) (lf 114909770817679) (lf 114909770817679)) (node (lf 12752183462) (lf 103365234393126) (lf 12752183462) (lf 12752183462)) (lf 130307833233612) (lf 837769590745808950)) (node (node (lf 3959644171) (lf 918834387863830582) (lf 3959644171) (lf 3959644171)) (node (lf 1613893) (lf 846774597486788644) (lf 1613893) (lf 1613893)) (lf 3178765) (lf 79171280338960))) (node (node (node (lf 1409392645) (lf 86869740339228) (lf 1409392645) (lf 1409392645)) (node (lf 96768366002340) (lf 792727002032717832) (lf 96768366002340) (lf 96768366002340)) (node (lf 5436448785) (lf 936853183077679166) (lf 5436448785) (lf 5436448785)) (lf 3359055)) (node (node (lf 81000834017446539126980612) (lf 756691605259616286) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 32439284441139) (lf 882808890587643918) (lf 32439284441139) (lf 32439284441139)) (lf 1990819) (lf 10939432984)) (node (node (lf 1204243) (lf 837764094328520748) (lf 1204243) (lf 1204243)) (node (lf 34638576115755) (lf 97868347342898) (lf 34638576115755) (lf 34638576115755)) (lf 1657385143260479568) (lf 5637693504)) (node (node (lf 105014166282395) (lf 7600977394952135344186) (lf 105014166282395) (lf 105014166282395)) (node (lf 40136939708425) (lf 91266444886054) (lf 40136939708425) (lf 40136939708425)) (lf 3424537) (lf 774706000279355416))) (node (node (node (lf 1105927) (lf 94564442800156) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 103363220668424) (lf 1417261) (lf 1417261)) (lf 12618104422855913029654) (lf 3375457)) (node (node (lf 1140973579) (lf 7527091324072197799966) (lf 1140973579) (lf 1140973579)) (node (lf 8929061900174174208146) (lf 87970863284244) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1892455) (lf 4496818204)) (node (node (lf 46732801187861) (lf 819754094670823476) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227823600260169882) (lf 107762877497400) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 2056315) (lf 819734300642705424)) (node (node (lf 1368227) (lf 112158508154944) (lf 1368227) (lf 1368227)) (node (lf 8634004080183119200394) (lf 12617908280) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3309861) (lf 94564442800152))) (node (node (node (lf 79790579942186610048679940) (lf 100061195714588) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130304007577765) (lf 801728703997820940) (lf 130304007577765) (lf 130304007577765)) (lf 6510321741) (lf 3457393)) (node (node (lf 927828394321764490) (lf 86869740683294) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 103915996881045) (lf 103364026073108) (lf 103915996881045) (lf 103915996881045)) (lf 15906726091) (lf 878301993499017246)) (node (node (lf 3691175943) (lf 837769591081353270) (lf 3691175943) (lf 3691175943)) (node (lf 4228309023) (lf 1062957274937262148) (lf 4228309023) (lf 4228309023)) (lf 3162371) (lf 711647910256951312)) (node (node (lf 8412490009117514285188) (lf 1071947978162036774) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130305886822541) (lf 11812110440) (lf 130305886822541) (lf 130305886822541)) (lf 3309875) (lf 102259413696536)))) (node (node (node (node (lf 1597575) (lf 8322187288) (lf 1597575) (lf 1597575)) (node (lf 57728185999399) (lf 6125057697579801018376) (lf 57728185999399) (lf 57728185999399)) (node (lf 1712209) (lf 107764756840516) (lf 1712209) (lf 1712209)) (lf 3227973)) (node (node (lf 13624270987) (lf 112156629106716) (lf 13624270987) (lf 13624270987)) (node (lf 7449600039) (lf 96767761825806) (lf 7449600039) (lf 7449600039)) (lf 1892581) (lf 107212047908880)) (node (node (lf 114908697043081) (lf 92363809095720) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772813337) (lf 1062940782262845478) (lf 31339772813337) (lf 31339772813337)) (lf 1957999) (lf 102259078201402)) (node (node (lf 12550627475) (lf 100063880314934) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115941660810297348) (lf 90167738564644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 3162383) (lf 94560953008152))) (node (node (node (lf 4630814725) (lf 837761893560287260) (lf 4630814725) (lf 4630814725)) (node (lf 96768365985928) (lf 103365905285128) (lf 96768365985928) (lf 96768365985928)) (lf 6510223377) (lf 3490127)) (node (node (lf 95117487743115) (lf 774706003769131038) (lf 95117487743115) (lf 95117487743115)) (node (lf 92487031301390908245950482) (lf 738678309751390228) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 7852597349) (lf 6442999832)) (node (node (lf 12013707411) (lf 918828887084367916) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957843482) (lf 107763951992900) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 202317388120144) (lf 10939760704)) (node (node (lf 855771900802187406) (lf 927843783457488954) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 57729796874249) (lf 103365233934374) (lf 57729796874249) (lf 57729796874249)) (lf 3440925) (lf 86865713807384))) (node (node (node (lf 9597689991) (lf 98960341893148) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 855758702970912776) (lf 59926403915789) (lf 59926403915789)) (lf 1007691) (lf 3490145)) (node (node (lf 2080497671) (lf 819742001921966110) (lf 2080497671) (lf 2080497671)) (node (lf 31339638579221) (lf 738671710534139924) (lf 31339638579221) (lf 31339638579221)) (lf 7047274569) (lf 113262784528412)) (node (node (lf 10000416900) (lf 837768495059386420) (lf 10000416900) (lf 10000416900)) (node (lf 103916332548268) (lf 130852622024760) (lf 103916332548268) (lf 103916332548268)) (lf 2056427) (lf 79171279847440)) (node (node (lf 88253503491431971867082756) (lf 6443139136) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 59928551661581) (lf 129754184122424) (lf 59928551661581) (lf 59928551661581)) (lf 3227943) (lf 98960341893144))) (node (node (node (lf 92918464454789) (lf 102259413696540) (lf 92918464454789) (lf 92918464454789)) (node (lf 103915460010125) (lf 936836692819181580) (lf 103915460010125) (lf 103915460010125)) (lf 8389369941) (lf 3277173)) (node (node (lf 44531361898505) (lf 86869740879902) (lf 44531361898505) (lf 44531361898505)) (node (lf 103366241058964) (lf 96768030408740) (lf 103366241058964) (lf 103366241058964)) (lf 16040943787) (lf 86865915412510)) (node (node (lf 1261038683667218452) (lf 837769592691966006) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12819292319) (lf 129753110380648) (lf 12819292319) (lf 12819292319)) (lf 3227907) (lf 810727102059282448)) (node (node (lf 3691323431) (lf 7674476113383164837896) (lf 3691323431) (lf 3691323431)) (node (lf 8707854109071898132620) (lf 855787295239290930) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3227961) (lf 102261024309272)))) (node (node (node (node (lf 1335443) (lf 810734797835190300) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 7231862342004387381256) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750412361) (lf 1062963873886077008) (lf 53331750412361) (lf 53331750412361)) (lf 3408201)) (node (node (lf 1155085) (lf 6443139100) (lf 1155085) (lf 1155085)) (node (lf 1360147564766511118) (lf 7674584203072756809742) (lf 1360147564766511118) (lf 1360147564766511118)) (lf 1876131) (lf 102258473984024)) (node (node (lf 97317584773257) (lf 92367298756648) (lf 97317584773257) (lf 97317584773257)) (node (lf 35737953542185) (lf 93469226237994) (lf 35737953542185) (lf 35737953542185)) (lf 909391) (lf 102265520816186)) (node (node (lf 1279072873654468628) (lf 927843783054721082) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1026932878448541828) (lf 1071960076413943844) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 3522833) (lf 4295196696))) (node (node (node (lf 13221568645) (lf 92364614205468) (lf 13221568645) (lf 13221568645)) (node (lf 7181131819) (lf 1062946278210371592) (lf 7181131819) (lf 7181131819)) (lf 14027423888) (lf 3473749)) (node (node (lf 112711552868493) (lf 810734798640676894) (lf 112711552868493) (lf 112711552868493)) (node (lf 133602945179827) (lf 801728704534691860) (lf 133602945179827) (lf 133602945179827)) (lf 7315693637) (lf 107212987154460)) (node (node (lf 46730922074131) (lf 94566322012204) (lf 46730922074131) (lf 46730922074131)) (node (lf 103916399648923) (lf 130853696176238) (lf 103916399648923) (lf 103916399648923)) (lf 68727329415253) (lf 113262784905294)) (node (node (lf 1319070) (lf 102262903570490) (lf 1319070) (lf 1319070)) (node (lf 1663051) (lf 103365501976618) (lf 1663051) (lf 1663051)) (lf 3359007) (lf 774711497837576216))) (node (node (node (lf 1122313) (lf 98961684070428) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 8781587002582412951560) (lf 97318390292621) (lf 97318390292621)) (lf 1810635) (lf 3228003)) (node (node (lf 113809185431691) (lf 837756398552432670) (lf 113809185431691) (lf 113809185431691)) (node (lf 64324987412501) (lf 801722101290909716) (lf 64324987412501) (lf 64324987412501)) (lf 13282128667113555558440) (lf 13086916636)) (node (node (lf 1677910035) (lf 98961684168756) (lf 1677910035) (lf 1677910035)) (node (lf 4362592315) (lf 114361827065936) (lf 4362592315) (lf 4362592315)) (lf 1711436586065756268) (lf 837748699420655632)) (node (node (lf 95119098552453) (lf 112156629172300) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912724082829) (lf 114361827197008) (lf 114912724082829) (lf 114912724082829)) (lf 3162411) (lf 98964368424984))) (node (node (node (lf 92368641532038) (lf 102261024309276) (lf 92368641532038) (lf 92368641532038)) (node (lf 8707709976289488486564) (lf 7231862344203410636812) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8389369885) (lf 3187075)) (node (node (lf 1225023080250834952) (lf 7527046293573482151976) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 65424767508531) (lf 936838893184614436) (lf 65424767508531) (lf 65424767508531)) (lf 8389501035) (lf 107212987695134)) (node (node (lf 1269787) (lf 927841584031465526) (lf 1269787) (lf 1269787)) (node (lf 175926223028280) (lf 747687701855387684) (lf 175926223028280) (lf 175926223028280)) (lf 3318163) (lf 819734302656217104)) (node (node (lf 100616656707719) (lf 7674512142180183867400) (lf 100616656707719) (lf 100616656707719)) (node (lf 61028331806735) (lf 104466221613112) (lf 61028331806735) (lf 61028331806735)) (lf 3506491) (lf 113254932676632))))) (node (node (node (node (node (lf 1138821) (lf 6443040792) (lf 1138821) (lf 1138821)) (node (lf 1035920284480454790) (lf 801728703729385480) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 131405666967695) (lf 882809993186279486) (lf 131405666967695) (lf 131405666967695)) (lf 3440961)) (node (node (lf 5033271307) (lf 5637668892) (lf 5033271307) (lf 5033271307)) (node (lf 4228210727) (lf 936852085981970444) (lf 4228210727) (lf 4228210727)) (lf 1585320401457348688) (lf 3441021)) (node (node (lf 88520417992841) (lf 810740296198815784) (lf 88520417992841) (lf 88520417992841)) (node (lf 104465887019174) (lf 96768164626470) (lf 104465887019174) (lf 104465887019174)) (lf 68726792233005) (lf 98966985769012)) (node (node (lf 2080595987) (lf 100062001168438) (lf 2080595987) (lf 2080595987)) (node (lf 614467) (lf 103365905514532) (lf 614467) (lf 614467)) (lf 3260681) (lf 79171280175120))) (node (node (node (lf 1409359877) (lf 918821190502694940) (lf 1409359877) (lf 1409359877)) (node (lf 97318121824393) (lf 846767998537875464) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436448841) (lf 129754989494380) (lf 5436448841) (lf 5436448841)) (lf 3391821)) (node (node (lf 42334217707533) (lf 6715371534432717832222) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879645328) (lf 103363622928398) (lf 11879645328) (lf 11879645328)) (lf 1925315) (lf 4496818200)) (node (node (lf 7674566190327676371080) (lf 819749696624312364) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11511025036863824265240) (lf 93469226631210) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 7449976913) (lf 112163272884288)) (node (node (lf 10551960982613777399830) (lf 102260219117626) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 6912860231) (lf 96768164167718) (lf 6912860231) (lf 6912860231)) (lf 3293461) (lf 6442680344))) (node (node (node (lf 13221666949) (lf 837764092583575580) (lf 13221666949) (lf 13221666949)) (node (lf 1053936882281627786) (lf 855787292420718600) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 12544308438262509879316) (lf 3359067)) (node (node (lf 918828891447050372) (lf 6863008537417445982238) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 6863008549520194945170) (lf 936836693356052500) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15906676901) (lf 107214866432028)) (node (node (lf 46730922074117) (lf 819754092523339828) (lf 46730922074117) (lf 46730922074117)) (node (lf 9224227824150620029098) (lf 97867273142322) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 112434676543674628493180980) (lf 13087244384)) (node (node (lf 352291) (lf 8322089024) (lf 352291) (lf 352291)) (node (lf 13893214411) (lf 1062952877561839658) (lf 13893214411) (lf 13893214411)) (lf 3178789) (lf 819749693805658136))) (node (node (node (lf 22541666230281) (lf 100060390408220) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739125901) (lf 747685508469276684) (lf 130303739125901) (lf 130303739125901)) (lf 2056347) (lf 3375473)) (node (node (lf 113810124955783) (lf 86867861569566) (lf 113810124955783) (lf 113810124955783)) (node (lf 103915996995749) (lf 855787293226024980) (lf 103915996995749) (lf 103915996995749)) (lf 7181262891) (lf 10939760668)) (node (node (lf 3691175955) (lf 98962489638964) (lf 3691175955) (lf 3691175955)) (node (lf 4228341815) (lf 936853186835775550) (lf 4228341815) (lf 4228341815)) (lf 2056383) (lf 6641539514444890226704)) (node (node (lf 125906229436549) (lf 91270203203622) (lf 125906229436549) (lf 125906229436549)) (node (lf 121510062301325) (lf 936853187909517374) (lf 121510062301325) (lf 121510062301325)) (lf 3522863) (lf 100062001020952)))) (node (node (node (node (lf 1138823) (lf 113255335444504) (lf 1138823) (lf 1138823)) (node (lf 22542605918217) (lf 936836692550746120) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071971074416656526) (lf 1071961177536184382) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3547567)) (node (node (lf 11476770955) (lf 6443040796) (lf 11476770955) (lf 11476770955)) (node (lf 7449600043) (lf 738678309348737038) (lf 7449600043) (lf 7449600043)) (lf 193520556818512) (lf 3383707)) (node (node (lf 114910844559503) (lf 837761895305265192) (lf 114910844559503) (lf 114910844559503)) (node (lf 104465887019174) (lf 882796797167697958) (lf 104465887019174) (lf 104465887019174)) (lf 130307833233580) (lf 100059853537315)) (node (node (lf 10671579283) (lf 927841585239539766) (lf 10671579283) (lf 10671579283)) (node (lf 46734412161093) (lf 801730901410463780) (lf 46734412161093) (lf 46734412161093)) (lf 3195149) (lf 79173159387152))) (node (node (node (lf 2483134469) (lf 774711497837576220) (lf 2483134469) (lf 2483134469)) (node (lf 792726454291169416) (lf 846770197561163784) (lf 792726454291169416) (lf 792726454291169416)) (lf 6510223433) (lf 3408207)) (node (node (lf 81000834017453136398098442) (lf 6715389548831227346974) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 63225878470707) (lf 936852086116188174) (lf 63225878470707) (lf 63225878470707)) (lf 8929278100447367282850) (lf 13086916632)) (node (node (lf 3422724115) (lf 837764095133827116) (lf 3422724115) (lf 3422724115)) (node (lf 11584834533905444192282) (lf 11812470840) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 202317522370664) (lf 13086916672)) (node (node (lf 105014166282383) (lf 918836584202731578) (lf 105014166282383) (lf 105014166282383)) (node (lf 57729796874309) (lf 855787294433984550) (lf 57729796874309) (lf 57729796874309)) (lf 3490073) (lf 810734797835190296))) (node (node (node (lf 1006706695) (lf 94566321848348) (lf 1006706695) (lf 1006706695)) (node (lf 24741897609229) (lf 1062952875280138248) (lf 24741897609229) (lf 24741897609229)) (lf 761931) (lf 3408225)) (node (node (lf 1140973575) (lf 7600878300367170224158) (lf 1140973575) (lf 1140973575)) (node (lf 8929061901273685835922) (lf 6567779561946705330196) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 7449944167) (lf 13086752796)) (node (node (lf 83418980840614172431630340) (lf 837768491032854580) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916399665325) (lf 114359947362360) (lf 103916399665325) (lf 103916399665325)) (lf 8389615723) (lf 837748699420622864)) (node (node (lf 1400995) (lf 113255335444544) (lf 1400995) (lf 1400995)) (node (lf 1679437) (lf 104465416306744) (lf 1679437) (lf 1679437)) (lf 3326245) (lf 94566321848344))) (node (node (node (lf 79791760605864921497911300) (lf 100062001020956) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915728511117) (lf 87970325921804) (lf 103915728511117) (lf 103915728511117)) (lf 8389402717) (lf 3482023)) (node (node (lf 927828394321764486) (lf 918821191039942686) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 846776247694688404) (lf 7674701299961603538964) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906726059) (lf 837756396002107422)) (node (node (lf 31337759301641) (lf 7527109351664846848054) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015911309471) (lf 107762877890628) (lf 105015911309471) (lf 105015911309471)) (lf 3187075) (lf 711647914283483152)) (node (node (lf 8412526037914533249156) (lf 720652915320127496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8707854109071898132676) (lf 129754184188012) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3359031) (lf 918836583665713176)))) (node (node (node (node (lf 1204363) (lf 8322285592) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 792723703497785352) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523156041) (lf 1062957276816310340) (lf 44535523156041) (lf 44535523156041)) (lf 3260741)) (node (node (lf 11476885643) (lf 112158508154908) (lf 11476885643) (lf 11476885643)) (node (lf 7449403407) (lf 87970460139534) (lf 7449403407) (lf 7449403407)) (lf 1925349) (lf 13086457880)) (node (node (lf 97317584773261) (lf 918826688061112360) (lf 97317584773261) (lf 97317584773261)) (node (lf 35737953558569) (lf 91270203473958) (lf 35737953558569) (lf 35737953558569)) (lf 7449960527) (lf 107214866481210)) (node (node (lf 12550627467) (lf 100063880413238) (lf 12550627467) (lf 12550627467)) (node (lf 97926681115943859833552900) (lf 936852087592583204) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 3375377) (lf 98959536390168))) (node (node (node (lf 9463472261) (lf 92363272028188) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 855780695350951944) (lf 1400875) (lf 1400875)) (lf 114912858316945) (lf 3539279)) (node (node (lf 112709673787531) (lf 774706005648179230) (lf 112709673787531) (lf 112709673787531)) (node (lf 92487031319405306755432466) (lf 747685509006147604) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 7047258181) (lf 13087014936)) (node (node (lf 12013756563) (lf 927836086473326636) (lf 12013756563) (lf 12013756563)) (node (lf 11585104749883086422042) (lf 114361021759568) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 7852679219) (lf 13087244352)) (node (node (lf 104464343359630) (lf 927843784262795322) (lf 104464343359630) (lf 104464343359630)) (node (lf 12101532530700077023300) (lf 1062952877293404198) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 3473693) (lf 86867055984664))) (node (node (node (lf 11208302727) (lf 98960878764060) (lf 11208302727) (lf 11208302727)) (node (lf 1351139264859242508) (lf 7674728314962298044424) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 614427) (lf 3514795)) (node (node (lf 5301854223) (lf 837756396404949022) (lf 5301854223) (lf 5301854223)) (node (lf 64325255864371) (lf 103365905383444) (lf 64325255864371) (lf 64325255864371)) (lf 7047274537) (lf 5637431324)) (node (node (lf 12080816274) (lf 98960878862388) (lf 12080816274) (lf 12080816274)) (node (lf 12685050028) (lf 10738368568) (lf 12685050028) (lf 12685050028)) (lf 2056379) (lf 711647907975233552)) (node (node (lf 88255274378863047984037892) (lf 8322187328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827939109294114947140) (lf 130853695766584) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 3424553) (lf 98960878764056))) (node (node (node (lf 756683911430455428) (lf 918836583665713180) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130304812884133) (lf 87970326315020) (lf 130304812884133) (lf 130304812884133)) (lf 6241820701) (lf 3309941)) (node (node (lf 44531361882121) (lf 6862963506918730334248) (lf 44531361882121) (lf 44531361882121)) (node (lf 1499191) (lf 90170691354660) (lf 1499191) (lf 1499191)) (lf 16846250155) (lf 107212987432990)) (node (node (lf 10330428896601853558792) (lf 837769594571014198) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105015844192414) (lf 10738368616) (lf 105015844192414) (lf 105015844192414)) (lf 3252619) (lf 810727103401459728)) (node (node (lf 3691307015) (lf 720654014831771656) (lf 3691307015) (lf 3691307015)) (node (lf 8707854107422429315212) (lf 1062952878098710578) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3277113) (lf 102262903357464)))) (node (node (node (node (lf 1597587) (lf 819741997224149020) (lf 1597587) (lf 1597587)) (node (lf 57728185999369) (lf 7674584199774221926408) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436465225) (lf 1071971073140834384) (lf 5436465225) (lf 5436465225)) (lf 3424585)) (node (node (lf 15944059559947) (lf 8322187292) (lf 15944059559947) (lf 15944059559947)) (node (lf 97318390276241) (lf 846767998940528654) (lf 97318390276241) (lf 97318390276241)) (lf 1925351) (lf 102259078152216)) (node (node (lf 114909770817673) (lf 810742495222071340) (lf 114909770817673) (lf 114909770817673)) (node (lf 35737953542169) (lf 103365502828586) (lf 35737953542169) (lf 35737953542169)) (lf 16040943823) (lf 107214866645050)) (node (node (lf 1279072873654468620) (lf 102260219052090) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 125357547602052) (lf 103365099814948) (lf 125357547602052) (lf 125357547602052)) (lf 3391763) (lf 4832067608))) (node (node (node (lf 10000375941) (lf 92365419511836) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532266470469812234) (lf 7674647250169005228040) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 696403) (lf 3490133)) (node (node (lf 112711552835717) (lf 810734799177547806) (lf 112711552835717) (lf 112711552835717)) (node (lf 102816485367955) (lf 87970862792724) (lf 102816485367955) (lf 102816485367955)) (lf 7315693605) (lf 98966985670684)) (node (node (lf 46731190509587) (lf 94564443127852) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015911276715) (lf 11812470900) (lf 105015911276715) (lf 105015911276715)) (lf 68727329300565) (lf 6443139107)) (node (node (lf 10805821584) (lf 102262903668794) (lf 10805821584) (lf 10805821584)) (node (lf 5302231115) (lf 855787294702420010) (lf 5302231115) (lf 5302231115)) (lf 3408159) (lf 819747494782369816))) (node (node (node (lf 40133315338247) (lf 98962489376796) (lf 40133315338247) (lf 40133315338247)) (node (lf 130304007577771) (lf 936823497069035528) (lf 130304007577771) (lf 130304007577771)) (lf 2056413) (lf 3309923)) (node (node (lf 87420906365063) (lf 837756400431480862) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339638464533) (lf 801722105317441556) (lf 31339638464533) (lf 31339638464533)) (lf 7315742795) (lf 6442737692)) (node (node (lf 2080579607) (lf 98962489475124) (lf 2080579607) (lf 2080579607)) (node (lf 35738356244511) (lf 12617777256) (lf 35738356244511) (lf 35738356244511)) (lf 1711436586065756252) (lf 79169132396560)) (node (node (lf 125905692598437) (lf 112158508220492) (lf 125905692598437) (lf 125905692598437)) (node (lf 130305886871749) (lf 12617908328) (lf 130305886871749) (lf 130305886871749)) (lf 3244331) (lf 837769590141796376))) (node (node (node (lf 92368641532036) (lf 102262903357468) (lf 92368641532036) (lf 92368641532036)) (node (lf 8707655931444491223180) (lf 846767998806310924) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1810636) (lf 3219847)) (node (node (lf 79724190736521) (lf 7600833269868454576168) (lf 79724190736521) (lf 79724190736521)) (node (lf 34638441930791) (lf 90170691747876) (lf 34638441930791) (lf 34638441930791)) (lf 8389501029) (lf 94568939257900)) (node (node (lf 2080612379) (lf 100061195796534) (lf 2080612379) (lf 2080612379)) (node (lf 21475369022) (lf 846768000416923684) (lf 21475369022) (lf 21475369022)) (lf 3326211) (lf 837748699823554576)) (node (node (lf 127005875314855) (lf 738678308946083848) (lf 127005875314855) (lf 127005875314855)) (node (lf 100949364644900102929465414) (lf 12617318456) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3522875) (lf 5637668888))))))
set_option maxRecDepth 524288 in
private def p20371 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16ca2e4c36318720df42de868f0c0516be0ce85bd0d1e16c2272c1910365075e01a81d687f3023c62e4137894a12a409b82cc867700fc06343058cae16ba158c1030181032651c8a4300a6287c06489f5005e172419d81c314b60cac19f82b11462075404285c70cfa177411f84e5129106ee04b8468819307440dd833b0192316c51885e914ba0fe404589f9051228a41828a3e94b3040c15245e98ad20cea1fcc1d10376032462d8a3114b206ec08183f9000a03021fcc33b020617a2064c33b0672292a062c0c5000e032219dc33b1462294c0dd8a0f051a0fe219dc33b14b5297e277824494b7292c0dd83529487290c0298a1f05c2297a52cc29113f106ee2e481bb149517265218053143e086c52c41bb98d628c413789f5010a014c50f802f04e2296c27084bf049a290c0e181d70b8e172433e867f0bba17cc11f81bb14a60d9c1ae8a5f05c20c920ddc27114b606ec5148c6100b20744182820909a629642928a5c98c331ac51889f9051a0a444a48a52837731ac5188c6518c2283c08581ba98d7096c5254c678126091a632c28714a5318e1c283d5072d17a62f480e88c33192c30c42b180a6287c12782b098b7023c1214c2f810a02c252bc38508860e5251fc1d1001e005c10484a1059d27f6274850e929315a452e4195832e0654010458f8cfe163a2b6c56d0005014e0298a388ceb06541a445718ae2000a30ac4c70a1d17a60d78a0e8bab0e142608443072d0fae0e5804505da07c21efc3eb07be11a22e8c67d0bd115f62be867687430e241d045798c2e15de33286748ae714dc30b85790cea151213ac1cb008209d40f4456f80b2081a101c203040a003c24f824a8a27072c28944ed8cfa1742275c1cb009213240f7430b8aee1752158c33b1461080628681eb89d613b423441e7895e0084100830c80a7290c18589fd18ce0c2c4fe86150396014c1118c6914ae31940f38a5303d607b4002820305ee0c1452c8a3f096e04bc52f84430a6e15bc15a41e780a6319411181e70ae630ba0f5c30b13fa297c30a8053044631a44a484b1092a24845188c6503ce295c019838503960814103804d00b227e404482b103d6294c1828a3f025e14dc001854518b615b2158c2f7061627f452f8053044625242588c6503ce30bc52983050561248611181cb18c607b424a84971241319611181e70c2a072c0e381c9146228fc63181ed092a125c10282b90489318e0028007040e127c12345738446079c30a81cb065607ac51882450486125c00381ec83d70cb42b941e78c2a31a452b81cb03d6079c0f44c5b8cfa19ca617ca43185e0be42b9c573147d30be185861500a6088c6348a570ae627f452f844309820ac651f8537056215be2f4856f0ce6151253ec4ef048d0ac609782b080a7014c52f445d8bd219f42f8405394521854521845d147e014c17b82ff14a6292c0e582e718b50e761c4804909920e724a4c44314ae17ae1c4804909920e7a029ca2908ba28fc18589fd0c2a072c02984430bd5014e514861508ba28fc0e580530bd7295c02484c90ae607c2029c30b13fa00cc4a48a590c2a082c0e285eb0ade174402945eb870a12d43088673072e17ac2a449498c2a0a8a2f5c3cf0a02144452d45a7829e15f62be85a68ae70b9c52544f38cfa177222ec1c5061627f430a8a43025e14dc17d82b50bd215bc339845d18d2295c26084430a89117630a8a4305f6071429b830b13fa04bc15a85eb0ae6174c1058a5900a713cc0298a0f07f327e408582a4861718540e580450616296c26381ed044628a428784e909de29741458a308617117418589f5008a18540e581e9044628a41fc8a311292030408b8a0e9293022c63043f98c2a072c617830b13ea023c123430b89f6011430a81cb013a0fe4518845d03e207a463284990992088c52b83f314960f546318a43145228fc17d830b12912486103800f048d0fe612983f908bb0bb452543f9813a13ec02286151486072c0f881e9093213241118a5714be0f5452583f312420b5c51f813514fa0b3419c830c87e70fe422e83f28c2b09a452541bb835e06ea2c9c64b0b250d5633c861483cf01144fe804113ea008c00383850396125c25884c703ce296c52f83d508860e5c308856f0bba091c51881c709c20214129823f06560d545254c698396012426481ec8b9719e42e54c6598ca27f46338a4286770cec5254c6785c6297a632c04503e212645218a5f05ae292c51f8c63867604d41664c61851227e232ec5770cba124a62fc09318bb13d41234c5b8672144e16382c9001212640f845118a22125c28940ef8d1e16f2076c0ed001e03ba51bc45707fd28b65168a23050e28da62cc09908d1315e04984ef0495315627a852297ab2f4c2958bd498a7156c2ac84ae98a330fc0dc8191004113ce26881fa89e313cc2788468989f193c626c6850c71312e238819b091231262d986358d0a193a2c0c5810c69311e2ab8539059931165118a33042a28ea621c4f5049531062de868f0b510d1e0c28332868b0d1c2338344987f063c0dc4c39890a05fc61c4c3d832606ca61dc385085e10a41c94c3986c630ca61bc5290a4e308261ac48108d6122a619c16b034d30c62408435091d0246046809108d130be2548497008a07c253ec135059528760e181d693e72874017802913e5287653e80251439) (ReplayFast.packedGroup 6 0x23e2324c4851915191e24089048ae70b5c2b946458902312a321c46b147d18a623e8c9a8c4f120463a41d78986075a101c1cf0405183e0e78a5e891f12f463141a9890a06a215ac481091d07260e482b48567072415942b783920ada11fc1c7047d0e4e1c28392872b0e141ca4397870a0e5a200c4830801111e21f8446834b12140d241ab890a06aa202c48308090ffe24183fe8807120c20141d9838607620eac1c303a904c630781308bff183c2ff45db8c1e176a2d0c6570b41166e32b859a8b73195c2dc41fb8cf207ea2fac6790be915c633f85708c2719fc30946258cde18a22ccc66f0b31113633d844c8baf19ec2eb46218d0a18822bac6850ae9180634286268bc31a142f0445b8d1e116a2fcc68f0bf1178e34785e28aff18042bf461b8c02186a1e2c64b0789162632585888bef19942fb45a58cca1692249c67d092515b633e856c8b2b19f42ca44938cb6124a311c65f0925116e323845a8c43192422d444d8c8611322d0c64508990f1631183c48b3f18841e2457f8c4a0f12098c5a1026115d62cf8130800715fc00141fb8aea000a0e2c1c503f532762408c9c998305ac0d3c485034d122624084889927074464945d580661752633c1cf18cd15be0e6856e87f3073c1fc4c57839e315a656c4d318a9311e0e88c469887073c62141f1839607c20f7c1cb03dd0e6e1c4839a873f0e241cf41ed839607b20f4c1cb03d108260e682088487073c1214207839a081a102c1cd04090f361c583cc8497073c1254245839e0912124c1cf0491091e0e78246943f014c50f42cd83a20b32167c1d1059d0b2e0e882ca858f074416342c983a20b2252dc36f196d248612c8920923f069422b8400890f058c24081791202121a31cc375195916ce17182e5172116b62a08a5a891b120418d8cc0891705fc0ce417b927210fc49e847d091a24cc3e5893b028a01ac240848b0c9e1944342867b0b6618e42d6844702f605cc2a0831b02be247c49188b3146224ac677c36f18c928c623e8c908cd71504518461f8a6619ac30f462b8d16195c3154a5b887e11f42af814d14b531ae2408c6a99db036c06f802099d7140459d45bd8d1e16f46194a3188fa28c2674c4810915339e0bf8c3299cb12140af81a699c711dc0a28c9099c319ec30f4cdf86f23316662817899bb16b433d860706f9336e32c8c910b77183c2dd4cd981760082222c43f0889335e052819e99ab17743024cd387460ee22cbc62d0b2d19ae33d866a862f0c5c1c04a31829a28c2668c14d0339333e16e819c8af7000c325857a999b11c40bf85c5890a171262ec1cf18b9332e0af8174999304e40ce4c33890a30ca2cec60f0b3918b6347862c94fb073c53e4cc788b211440ce4cc591fa181a661c6590c1a0e0a336c66f0cd933060b1890298bf317c47d4cbf82fa0672622cba7043e31122f3c60f0bcd179633785e4997b05140ce4949890a03444a4837e9977316c3024cb988fa050c64d8c8d02e9317e2ab83710326317c65bc193037132d60c28c9a91ef0d7432ac8f70ca932ce0b880fa996316e432b868a995f0f1c21e40ed880e03b2656c461036532ae1b88c648bf71a142fd45ef8d1e17ba654c3a30c831a3c320844c8c1b183c30646338cde18ca653c36106f932960a2817498670db46194c5f98be0d2a651c35b06f932861568346993f0dcc61e4c9d885e121a64dc14303393266225817298ef01a40b94c7588621222635c471091528de1558308920b182c32b865509151716245815f0cb2069c30785c4920711c424581751203194447ec67b0b591a0e34286830ac123e6301860b0d1e195c2de8655034e114c245448d891a23e2417c48103161224326868f02be0dac63a47bd98ee16f23b8c5550aa612ba246c90512061204237882f0ee223f42808429091a193c34285b30c4e1a0c2b0856308b211540ce83d7088624023b8c7710f7923fe61c85c38b8623de635837e91470a445f147bd920a20bc451890308de120424587bd037a240432781450d0a16cc0ce818511ee23ee2ab83730ad51dc6482882f1146240c23784810ee2145447d848d0c9a193c34786850c5a16cc51b81bd11fe325e21b83c701c6103247dc903085e23ea451c905120611bc2408771192e122c32a86570c16228c47b855700fe15aa451c6550cae182c32786850d062414195855106a615845b1852706fe2cc45ae835906be043c0db88a29293182c4a481a8992f15a41518b3316620d941a98c3d114528de3de890111f605141d18a370339325632b8654992704d41634c91830a0672647c19d191b17742d54c8b82fe057c2d781a6988331040ba477185521dc43de807d11f601a40e08a0499130d741bf407f86b20dfa03ec07d000a01fa643c48501a206aa642c0cb01f5320e18c8380946310fc5184c818aa2157a63fc2ad17e931f62af8c7b8d061a1463cc60506fd31de347864c98eb16f40d34c738322036c0d84a39887e28e2638cc3518df0df4636c65518d7195c3054c6585720c22630c36f1879316e342868294bb12141af818b034d296e343863b088d290e3278c348c7f18fc32b868b0abd18761dd86390d0a187231dc67b0c7528fe21f8447189e30d251cc44702ea18e434285aa9463111c514c63b0cf616d40ce46358c6a1a0a4fac2b906ad252632b85c28bd331240ce45dd8d0a)) (q (ReplayFast.packedGroup 6 0x365e03785890b99365626982049b27013c0374d858b9636126c8c64d01de035c0d44d8f844e015c196c4d3040d0ace19682f90565363602881c49b1714242574d898126310a6c3c4d30add361601781d49b070b7c5cf4d8180b210326bfc4ef04be319a50ec02f143935f60378d7b8c36162a6bcc51d0846100a6bbc4e90a1935d602c8d629a1b0d3c6864c6f88e231bc6744bad95062e1c12a8be097170914125808f05092e06088811f07e129160a2848c9457092c13d4a2194562e4c5c08213144128ae522820d043228aa522ca45041e2eb2511c66d0ca5285e50b821d0422288a50bcb8b142d2fce5088b13041e2bfa540cb97049e2a1a167c2f5026a0b3a53dcd7517e62a041288a7a97e7094c5f94d7595162e6c1278bc69ae7040c08d840c9ae3001400881549adf30345df8253150935b626381ec9a4b167432c4bf384aa2e0a5c7c4f504892b2e1288aca9717085c5bd4adf9a4a32d256ec22903d12b3e56e8adf171e0b8c5674adf85c20b7c56f4add97e62b741728b8a924700fc0ac41a189a6248a0ccc19908a606826b5c403089e12226b4c46d0911359e23684290911128e25184a70a45359624b85229ac70824269856a9ac311bc2444d5f991a28c26aec1b908ca1032676c18f19da06da6adc07500e600826acc08b01d534660c981b4998334646604d5781c210320c7c18f036535562a086428caf057c32b4d538c9e31aa6a8c4191a9f0efc2014a39829228e231fc14502fe18fa654c4831951353628085609a4714042a88560988305246914a3988ea28e231fc16b18823302223c63f088d352e2aa856a9a93090c6a14d478b9616426a2c5070ac1350e5c38bb9049e2a0a6a0c25117c11876213861c82eb058c0ba4d3f871e1112691c4751a45099e1338a7c9a7b061423e819e9a7710d42444d3986c605ac69bc64b06f9195e0a186569a43050c6904a438b7217f20adc5dd1485055e0ad800902ad34d60a286569a671dcc2024d2382c615046914d3180820302697c0930041167e32e859e89c7138c28d86229a5b101c21d45bd8b7a193230ac4ef0c2934ae0a28d2988ee340a2f4c5e918d5349e5188d25989231aa691c3151471348618a81749a3f023c1234c8782be321a68ec6590b3a03ea68dc46b091134663de8c349a2f034407d4d158a823202689c4f90132091a688c18b06d606a2687c04103e1343615c8d0b8aae0d22684c18b06d63392033c067090d173e30d85ce81cb064407281b09a0f154422d4d0581a206a22ffc3330bfe1a32681c48b189233a2680c08b018133fe2ab856a8cb7177462d865a997f11541ec4c8588ca0fd249dc3a3120924e62358425071e19fa499c39f098a0fd2491c0590411137e26f845a91670ebc1d9892290930b0c29d47cb81e206fa337c3a30cdd1dce3198652881314542b5417b927221243e58145127611c40bd8773086a23e432785dd197e1f2c49d8849028a05ec3b9843511f219642ce865111fa1024499806902e6057c4598c85036118761c784730c3a111267ec043074132661dd83b90886326267dc475029233e62a0844699e70dd4184493d88c60fda49bc09d07ed24d61ba856a8ab700440a943458572296c1a483450ab6319a495c03900f113c60498c5c881305ec0e043cd89e210241e6492380a608d2380c15f02fe069237fc47119d205fc31ec64d01de06920bdc93b02f610bc49943d7871e11141eb86250c7919fe2228c4d0cbf193c244464587fe14b42c0c5810ce105ee49d864502f624e232dccc70abd05ee3e582b50c9e212423885dd0cbe05ec0b1815f124622cc6308c91125505ee0bd82b50c9e31344248471088a24cc1c78935086e24dc1d185dd0c9a18b4077865b116624dc1d1893d08e219fa322c7cb1092051449c417b927224ec3228cf308d61f2c32f817b0dfe1c045078489158e01cc03a865111fa05cc0b1815f124622cc63980210266326e1ba81b28c8b33cc49d846b087e1f2c2408c9b0cbe01740b784890c9a193c07785dd189a111449983ad0c82212432288b3127a28c44958c6106e6248c1808b668c8b05fc32281a5013a032c0934cf7878e102a67ac3a3080933ce3e58145109133c62448c4f989e111a64dc65f169d322e269820898eb15ec3114c638192014c1784c4b88fa3202577c32b06a5297e083807518a128fe0fe830c923f140429645a38ada168a482c3bf07fd240e2ee862891f311c4244468f85720c1a342c3d70cfb11542b04679878e103232fc93b0cbe21243e58939028a11dc24481bd0c9a193c328862d0bba23f40b9844b02c6248c33c868e8cbf212449c84770cfa197c49a87cb1272051423b864f189a11141c789328cfb21243e589390cfa10dc49d81bd126624dc1d186848d1f296c4958a3112791a160a284770912193c2ee864d0c5a19fc49e43db87b611a233fca31125623ec28a83ff08ae067233ec93b10921f2c49c814508ee10fc2408489037a19343278651189a23f42228933075a19f404e80bb020219140c2892b14b6248c0b18ca50c820c041b98c3f02aa2bba33ec8490f96051423b84890c9e3134222838d12660ecc1f984fb109211dc244867b8ca619b429a46798196038c49b866f8a3a1012332c1fb0b21196e06b865a890f0c6c243465f891224ea0bdc17b1091196e241891e8caf1204481464b8902) (ReplayFast.packedGroup 6 0x2fc65c38d41177116ce2d98ae0971b2fc416b82e117192fc65c882db17e116ce2d98c04997f11dc668445d864e11740e444b5804e12d41d98443072a1e3e70084dc8f1b09a456e478588fa380a3a9c7530f091dde2fc87768c6b18d46b44781831635aa3bec1431a4d17a60a185e88eef154465f43478aa20d1a3a9c78d0eee1df43a983191caa38323bbc78f1cba1e041b88c650f1a1ddc3a9831f1986383272ec78d1cb7373c6444e5982720aac1794e5783b608b2323c60d191115f623786470af9395632c860d194d17fe2a882ad0bfd394e0bf8dd69ca315ac6c3830e8af313042bc4e4f87a20ec41c945798886295c2bc85489c9b046c0624e4b810a3926270823e80f7003c003807a839314dc0e444ed85f613b2723c56b08ce06e22bec319194505d618c81748a8f140436e414f825e110c29b814f0afa151a2d2c14f0b4a0e5a722c46b08da11c4449463d82fe18f4244447b88f611f44f0465f8bba197a3dec17f0f7938de69280f89b1b38dc57a44ed89da17446c68491039135ee6bd83929b6736cc14081e89c871a2c64a8d1a9c8315a459e4e3f809e0094079806e9c7b024c12543b988960ee26cfc1930aae23ec278834a9aeb0bb46cf4bfb9aea06e20b7c44b02de0ee2124c4f704912e7e5fd8b9f05a6301271dc64d0bf228dc1994e3988ea18ca51cc31f14712b4661a863518950b7656882dd172938de59c821b165d38d627b82449c67050c324442b88da10ac2444e318266054a629c43318a538be2188c528593009425983d5058f0ecc1c94011858e0b2400884a1041138b607887830866271247fc36311fd38ae0bf81a69c53330c69d420789de319a02bc057044e081a319c1450c910de61888378835318cc0d44e278c9e316c27cc46f1c09026627c8098860f072c18344e3870e138a6f1cde307e1389623786269c4711bc7034e2188620ad270fc64b06fd387621184889c37136c33d4e19850236cc13d444788de111a480c90102e534e622b8d7883cf0b0c0f3457b89aa31d228bc38507220f342bd85190a2e188a672c3191a7116a62d488fd01de194467244018ee610024e0c42f1381385e14f82349c1f140c7074ce599d2114c672448780d6121a032c065028e05ca706cdcd1c19188e29e853f0c45385629e853f18e9384e09183f28797108c4b2409b8796026a708c4fb1c1f108c2984e0d986a0ad421a878e8f0710bc21a87829c1710dc704c3c7081d381e31a85608b4b169430b4e058aa2380e28185609c03184c3304d6b86d61712319c453091117062e080ef0c6619346b54d0388e2340a2dec5bd0911270621189c09bff0dac4b54dfd86d633326fdc251163d37e601484bf03b137de1e38569081d049605a81249beb182c64a82b49be710bc15a4df182d60d8c0d54def83a207341874ded8c0a37ae2ee8cc69bd3288c2994b678ad22d9a6e3c15f1b8d379e1b88cff061e32b41a64de592ba32ac4bf4de3898a143a6f0c1db053e0a1233cc4370cf1377e1b485c4893f127c28749a5885e108c4d24ddd8952143a6edc4eb07ed241623a89048b8b11bc2e24dd983b60a7c1154dbb86fe33540cf49b3935636ec4d9493b82420a9a499c93307e117b623d80a9033d169e09785a70bd91896051819e834f170c0d3455d8a0211f4052842d033e16dc2dd86250d1a157220bc4171275375e1b280d71b51375620f85329ba711d46404dd18c8e0dfa63ec55118f9373e6368dcd88de33a22c0c5330b0210126e5c36506fd37261b281a88d0b11e4342494982fe25221c0c3650701371e0bf8365034d37160ed82349b870dc467f4d4588f235126e0ccbb06f90cc615c83309b7f145467f4dbd8c0e0e0a6ddc38f137924160a484468893181422c8682877f0efc316845b089224122ffc5ff190136be24a8dae9b73076c17a42cf859e0bc26dbc1350599026604c824a9b6b072c0e7827a83cf074416081e6869304d41a44db3898e07ba6d8c4ef0a1936be24f850c9b5b08b468382348ddb1264252850c890b12143764d8389f60a023e2c1f50f89353e6bb8d4b0a1931662ab8c590695341e02b8208997f08e419a4be58cda182236ec51d0dba160429846dd8a3a353a2aec56108a232fa05cc5010ab902d605a80b900411b665ed8be508862b5a361c6d90dba0082360c6c30d820082376c18b1a0d1bae37586ed004110262a684089a7f11cc69f4a398a8228e2691c4791a45335e23d8cd69a43058c690494986ca2522678c46b19e134361718d8289170dc4686444188e2122a098c441026115d62208574878b0e1c1e2457f870e15fa56ec03b15b9075e04982428387070c0eb448f8062123a29cc4a50942148c29c856a8cff11ac33f4dab85560cdc11b828105ce09fa694c14d1a5136a62e181a88cf73274217867a860f0ae40f181e1060d0f3620e83a307fd025623480950799369e33584590b5936960c981b098a701a407d4ae5958e05c45a74ad59802309c1708b9a888f15042234a81959e2b941698ad4942f08a40f6456395022f0a1a0c34108d1083e50b8a3b1712083c5d34307860e07f40ff819518a60d22198c34f03b60bc2197c33108b20cba2aec55d08a2158a6d1c5030a611ef624487bd035136861f0839c9b3f0bac1a44267811e099a03bc05700ed35b60208d6c9b3b023c1214d9b808207b26ccccc31869))) (q (q (ReplayFast.packedGroup 6 0x30c53c407180460ecc1648253049a01c45048b2f14de030e114803b05f101c60f482e700460ebc1d982c904a601c406189ef14ea08a449d40c3811200cc503822900f900ce2218033097a09342b98a93072d0226089811b141d01c6221803300460ebc1d984bd0592094c27d8a6b140a2cdc59681150ae62cec1e78396804707a416482530052008c0388af514d609d416882ed167e13b455d4071804600de12682a280470b241298029049a00dc011802b00e215e40448a6513fe044c6808289151d0226038857904a608a4144854280e3094c57a8a05044a12cc1448b06806f0b241298029006e1244268807115ea29ac5838041044a2cbc5028b3f09620b4417182d7157602245964071806e134424882c904a600a42bc807104462c2c5338041162e12c416882e305ae2adc5848089826a0562038c0290592094c01b80c309a215e402780890922082c25e81c7049a299473580710726393c1e78e4d15f901c61c286110c3615b42c5812d00e205c455a803f02a60b442588b028187133c26880c3056229945478af11602040c02c8d59080e14ac57e42b189a209341118a6705622a42061c4d10922093457a8a6b152a12cc58381cb0082022c02c8543165e2cfc25882d105c60b5c6878abb165a126c09a8020806f082c0f484bd0592094c014824d06ee00dc57a8a6b096601042a18b3f096a137455d866105da0cea01bc377006e082c25e82c904a6093430c822314ce2a4426e80410116040c33080c30c260ada30cc02906ee0b24129824d14ca29645474377841612f416482530052093414483770cc2198c309858907260f3c30c8579009e01bc078878f04460314532478f818a299a30cc20b00522bd45838e67044a03c46c98a0486ef082c1bb45798af2280411189fe8af3089c1148af08967093457a8a6b152a00ec30c403784160b241298029049a0a2414582870966150c2bc8229006e29922bcce411665150e12689ff140a27bc4fb82b180820ac2259c3770cc2184c28282c686ef12f426e41e9897a0b2401484fb049a2be46fd8b31008207a410582290446282c5af8b0d00560ecc26882891532022c08180c3079e1e3c16341e989f600a457c8dfb00822cc412681e916be0ddc5608b6505a2093425984ed8066140c2bc437796622d94126804116be07a416882eb16820ddc259c3b305f2282a1bbc537166209342588377141512c625e802b1cd2185c2bb85030a85123e09784ec859300a457982c90bd62c8a164cb1900522bcc1648b2704462c14268848f0966082c58f8a03076600ac1c6824d14ae2cac3eb80450962137453486610677184c19d4a5785da2ae45958acb14ad0b26593802915e60934164804503d20bb458f42c9891e280c0148af3049a31a459183b3005612f427d8ab915ba37ec53482c915961f5c5954b1b80a2134410b81c48faf2ae45018b1d02e20b8c3eb4acb9656110c5654add98d22c8c25e804103d22cac2218a57163e2b2e1738b1b0ae62c7219dc02b058e0f3c0ac80170675123e2478b188c3303fc680448f80522bcc1268b27096600ec27d8add142e08a42648b2b16460be46fd8a6905ce0bb424742f982260be2128c2fb08b900a61288029140609545348b19049a00de0898037097f01e400780c086ef044c01b82f980f6030215bc3cf072500a6128825514d22c6425f84fb03a6093401482b716da39ac10c82f91cda2ae401f8619164a0ec41bb85cc8c3300fc08d85cd8182005c0ac42f983a639ac10c84fb056e2db4014825104aa29a458c84bf049a0b446fc85cd0c32393c17c8b2495270f3c062437781e2040c08d8a93164a013c6be8e4e856f13ec1288e731cde0adc565817116390be608d82a4856f093427d8b7504a209545348e73008600a458c84bf03a62de40ec85c71cd62cac2e8815705d22c6c29b8155002e04b409980c103920adc60282f705f20cac1bb8b209cdf094412a8a69008600a458c84bf09f609347388b7903b217342c48e6f00d92de65bc82e1163939ce10c8b1c9ce303c402180c51a020f8c54980f5164939be0278a930563022c1584e6d83a639ac0b882df0fbb140c3ee4b6d96da2bea735caf704a22c72734c505072537ee7348a7096f32cac1288b7896db2db41288b2295972b2c55c4b759bf62d82247cab916362c742218573091d285e01d8a16965300941e982c6962b2c7c1278af8896309341f582ed0962131c1268025008a07a410582231652094c5ba8b6d1cd62c54268805109ba198433186130b120e4c053806e96532ca45938b23160a0b241d984d10f1d39ae5ba83b316d939a65b08253163d399e59d8e65849a1442731c24d01892cee1268b3b018a29aa59dcb3b04a62c6266accd5191134160bf8d049cc311c46e84e3b830a38ea2e7c5cf0385397e64d8467126918fe1b183190c7d192623b814506be192272ec3a3084210122f3c5e70c6d373e6e7837e9c6f11c40518e0c9a8b0514222462b8c5615822f6c5ed08b235120cdc477028a066a66dc14508e2336c2444caf995e104a706ce37091138063278dcc9a0b0d946824d6b831617126b4c0bb07e10b1e25b82c69ac7064c2ab8373069527ce01589f288bb0b5c22e4d419ac608c2668c36506c20d74463449f892a127a61bccd1186e306c2928c1c99a3307c611852b1849301608b81030361) (ReplayFast.packedGroup 6 0xd442aa81590f1a311c00b8009037a30fc0e0824b021604046d98e191a861e3e1ae88468f1b1d1c1ac830882b30d940ac81bd06b2119c3a381b90aae0d442a981c102160c246db8ad682b31d1c1ac855706a2154c2aa846702861e340dc81c11c7a042c08081591b6638646a1835d0f911e362ab835d0f651d1e1ae83610aae218c3ef831f12ea330c63547458ace2ff23a1cba5052e2f8a0acc00902b11cf626385b28e77378c2884739852e0a2c5528e3d17751c6e2fc86028e3306bc08681be8e0703c415346fd821e34b237dc4e90a45094e5f08a8304a62ee219cc5b306720b6237cc17f1b5116ce2d98d0d15a60b845764343938e0e3c4eb434186860d02375c13502a91b7671182b48dab09c415246b98326342a1cac3b307291abe1b98d9e8c7b11c431e439789860e5a30ac2650c291aae02e89f288f711c423d469b84f235b2241c5571bcd0efe24183be88e7106c36e4197832e31621ebc47307ad0e5e01a83968ab3156442446919726085c5be46658cca31145d186658cca28cc10b8bd28ccb08541098a3a8677199419d8b85042a2e22332cb7b1746086c5d3433b84220cea319cb7107aa2da230cc4710f79185e1b288d08c23182c64a8d3a8bab23dc63545cd815a018c33245c381ae372228bc13b03f513b60a286428883070468c415d89da057422087330dca394c37e4507863205d447e8dbc89db057428384ed0e41128e1f58c6d1acd10760bf862885ff0bfc55b415d8946141c350869108821b1c2a1871f028a057467486430c9a193c328862d0bba23f40b9871900c61c8c0a284230cfe16e422b81810a2d05763638719083a23e432785dd0c9a18b40a2867f19e205740b086910e4616e422b85178306145a25fc4db19a5128e276800d003e006c00a84a30dee12fc37586bd0d32058c18c8d350df5128e2a18441094633fc6e1835901ae108c006801f003600543de84890d9e1b0432680ef1be116f6481864e8b7311c465e45a586b636ea20bcd670ee6105a2cfc5510b2f0d7471d457981ae34422bbc3751c8d0b760e081b685b701a439242d985b22b3c16b82db05b9141e28386a90e6611043678725083a336c3974549971a2e7a2a1c5430dca11f43a3454388de150a283c5490a0e1ada2b9c35f0b8629722a4c5490a0e110434c857308de38740c5835f1b2115ce28386b88a93141c22086b90ae61a6c1ba86af0a9219342fc830905560d741a386968ae70d6c6e745498846346a2a1c4710dd1141e28385430c1632222a1cc950b72338c61a86e48a0f1d1472d8742899f0c8c1c144418e76133c39e86f90daa1aac6e6864f0bba11040a28738899f1cec267871b09db128c47d44cf8d561cf46e6864f0bba1ce467186d4897f128c6e142d9959e2a0416a82d9172912d66928e2e89672aa454e821913f112c62378e431a290e961d183a50b3d124664a8d6088bb050c55f43eb8632329a1bbc16300d20c6466f433b841a2f4a176c14518ed0aa615489428543296c0c98dc30aae0a82154c84f0f9e0aa445b8ccd06ca05ea154c33b12620bb4154892886771f3c4278c6b0c9e1774671894085f731ac17cc3191ca90bb64a187cf02f60c644278e5518d50b261cc84ca83e307c421542c788e234ea15bc0d10dfd0ac6677835718bd0aa66e183710aae1c0c0c98a5b0543317c27889f5069909d61b28e3884a311dc65e41f19892335a0f4cb1304362bc20e3cc8d02e505661668308829f11c40bf85bc825b338c6468ca481fb00ac16340c380d20e8c069842101f6165c20240c180d605e2044cba515460a245dc407d88fa38ca03dc4770c6500ce1ad8c7e805305fc0af8cb8804700a4164825300f629940118afb15ea09340198afd0a562bfa036c58300d901ee01182c904a6093403d807d166a29cc5a68b6f01122da408d80c1158a030c1738b43025e03f4154820b045211740b88a0c81fb0bec58782230541030e5a6824d16de046c0608ac505c61e3450681710fb9030602082ed0b9902262958b6a80fb01ec1648253005201f45358089166e14ac59c408987c60e7203ec049049a13240f882e718d2082c1f58253142e088c04480c1006627bc5378a7914c629b403e8a6681832d3c5a28b73143e2b1c03e8b108113093463482230992285c02481f105ce082c1f5852b15922ddc5a38a1116a22c4c03ec171025e094203dc02309f609346fd8b5b16622d7c019852b16b900ce08d83e30189008e011802900662bfa038c11b007f093415240338066008c0f4803f05da055a01fc24d16ee2d440158ac902e20b8c01f8b4705ce0d5a01fc443097a04bc0a785070b4900ce01181e90592094c01f8a11167229dc5a8878d02262ddc17682e7159200cc5a3403f80522bfc011c1e90592094c014824d00460ecc1d7807100fa2bd453289ff011200fc0608d0100f62a3c144857880fb011403e8a6b140a2cdc08a84be80fb0bb4022878d13de02242e6407180460ecc1648253005201c455a89fb14c62aec114811300f901c601482c900e2008c1d783b304a629941268af501120a92038c023075e0ecc0f484bd0592094c27d80710186110c07e8a6b140a2cdc597811505c62cec1e785d50c2e15dc281854881fb030c3c689ef14120224171875312ce03f46928c3081872cfc3c68a1280e3008c1d982c904a609340388b3f1426)) (q (ReplayFast.packedGroup 6 0x165c4ae45558fb215543ff45d58baa25fa32ac6551ac11ab624485a38cb21834248c36106fd10761b28dd087971244345415182a20f2c43d88870f4a227c6e686590c1a1074677892910b91076443889f1b9a19643068dcb10510f2e1e585a302a2072420e86ad133e26f46e686530cda19642ce860d0c9e1774326862d08e20dd41c18323121e1c743a981c1086a326c0db817d019632cc0ce471d86ea28fc38e871f0fe6297c4028c971369201628e8e0f125a0a7c6e247f386ea397c0db85150196038c4da89a7134a33d2356c5a30796267c4de8dcd0c9a03bc6e388da883b168c1e5899f02ae25441a88143063e2b821e5c5a302a210746308a5b19de0704065810b020e038c08681570d5a31ac32c860d19de064c241872b079603241c1817115b11cae63586db8cb21b5e30689288d5b31ac32785dd0c9a18b44eb895d139e34e4314441d82a232ac2d18c6b0c9a193c32c80ef0bba183420e8dc71252230a20ec9d712ba107447245178282145a2d1c47102a21ab43f987ff102a168c0c98c6114b60dbc0e080cb0216038c086880f0542122c0ab87d9100a108c326864f0cb22b643168c5b0c1a35e41c1845505c6157a2d1c7ff0f6e06261b28e6082a3224c48f815112e621ec17d899e82a305444ca886d18d6194c33686590c1a1934077897f1b8e23440c9855706e62fec1c18323121623ec28a85a30db6062436b82a48db70a7c4928da3085e26122d1c5a300ba08ca2d1c86d18d625fc32680ef1b8e23440c48c3d196e041c5168a35069e13c20c4c7530882032c45b415182a2227c4828886830f02dc66c415185f605440c383730326155c5fd818918d6194c33688fb0a2a168c3a98441086a032c6d188b702f61b5e02e85a983b608c22d1c8fb0a2a1cbc39585a3046601d46768107196d168e14f817b1b4610bc4e1418998d6194447e816312320c6c0bc806b1385061e17d89d682a3058c16889330dae1b6c44f88871052373418c83630b52193466581790b8a03bc0138187031237c40a8804f0b4524ee4798c3913ad24ce635864d01de339c17d88e49263189422c878487c70f8c142491f8fca1ffc1b0837f11f3182c64a8804912723e4449885d113e21b418a888719863732449c8f9112631ac32888fd1a420bec4ae48f98fca1f643ff83111caa20166f9880491df339c472489398d61964306897f101324a44a541c9839223bc47c89c8839327240e4891f131507264498809135e0dd44ef855103922772404c80913ba277c4e48dcd123e19644c5860d19de258c494c31f070515561888554923f277c4ee8809120b0be46e648f993ba0d947308892825f06141a3847d189628c469e8ccf025d23de6108b9904aa2a2239ec2111449173e6ce8bac897f01ac25f43978b9e0e5a2a6c54d0e7a1e7233ace4519d114ee29d831f06221efa29dc909062a1f0a063c005001e031a205c38b0816057215fc2bf0ce912b61718b02858b12b401082c50a7506c604b81b083d323dc0f48b0a91ef23dc5a8820d15fd23de108821515ed22ee0688618916f10d468e8c308d1f1a3c6e182b909a60812427c30d1093397c6c381b6908f0a3454b47dd88ca11841358dda840b0c24102437986b6328438d83788faf0d7c6e743d9885a14041ec477d8852247a3bbccc70ac1153e2378e0289bf153c26f85608e8b16643298488848f055c37582f0848b3344122836706da235a122cdff1191065e1228197048d196e23e865a8d733354671465f86e61ae225ec4bd00620e4a22ec31f08b918ce3198a748c5711c432f819887b3115c22c862b07b115760c2855c8c6b17e419b455b800a156a2d3c4290c6a348a223ce050eee1a0200bc0170efa1f542ab83510e8a169c223818508fa257c0ab895d028a16e42da85dd0c76193c4ab84451a360ebc574477d8e8a169c2238185002e1df433587fe8efb1d142d38447030a005c31485b50c7633ec3be89d48f9f07fc18647bd82b616e22a6c14d02861ffa223c0170aae253c22380170aae2682223c5a70e8a005c2ab854d0fd6050c223899e8f1b381c2444745802e1e7400b87450b4e153448288868e8f02f41fb4745802e215239ec149110d189e0c58dde8b4f169c00b888a8c2310bc0a745a78c22169c00b89d90aae11c46a985dd196a268a308c017100512d62388ade825b12d409645a7802e2582096c4710c4d005e00b812d10c225a42ab85d512a9165e18c855586b631ba2a9c47105af18441bf420198f61582096c557002e080416b812d1b9e1f6a096c557002e080416b85550aa615f418c816310be04b44b345558aae005c10082d7129a3984428455390a61f4c4a98511863231ba16bc35d06c225120e4c59718d504be097802d0b4e0722100c2d7002e155c100836506ba22ea100c3590aae15941a8855508ce118c22f8c9b037207041848e3d021604340808c47001224cc61b85110402131c13d452997be2f742948be285af155c1a8856716b2159c2b2855706a206f40e0857702162f6200bc55706a2005c2a982d71b6e159c3a28ae705c6304216bc55706a2005c2b3874517ea0b5c60841599462290c1a340178aae0d442338747002e326c1b2835d0f660c7c5a440178e8e0d642ab83510aa6119c00b81bd037237bc186830903fe311c6db801f0ee2070439e810d0aca30da00bc3590aae) (q (ReplayFast.packedGroup 6 0x11cc23b8ce90cb2183406a847719d219643068c890bda052c09f8da708ee33a4329866d0c9e316c2ee864d0c5a1a7434f87d30d42032c07187f1084614746bc840508aa0f0c1e083a7075238542af46a186ea15dc0dc851502fa06440cf8c43013a1a843e087ed085e185a350c6a11bde28fc62881e10fda10bc6d185310f9213ec37cc29f04fd185e26d85328bdb11dc674864f18b631342ee8375033a1114663819902fa0e343c685608b3f06e427d874688e70dd40cd82a1102e1fd418482ab06ba322438d834687a311dc405880d0fde167c67443bd8542066c1de847719d21964306864f08520f4405c80d487a311dc674864f189a177464884450c2e1fda1dec2a10336205c3fa85ed07a1066e23982a10df21c843ec8c6b0c9e177467186590c1a066c267891283370dd4391847718d6193c6268d450ca619b46f78a3f135610bc0cd845f08c218e449a81b914be1454085810d116614ca0cdc42f0e4611dc635864f189a35141c686530cda1774326862d0e3e26e428e83cd0a62115c1de84fb126e066a3ecc47718d6193c6268d45071a316c2ee814506ea331c2dc81990ac205f43c6c09d09f6326c0dc8747821a0fca390c6b9028a0dd46f784770e4226fc6d38953061a0c2415d8747033a05f464d81b901c6042c06f810701b626dc010851d0f1a361c488832317ad1e360f082348e8f0dd44df830d1bde11dc2d885b50b6e1774316863b0cda18146a28383071a0c8c4888a3f03fe26a43a3845f08c218e449a81b90202038c086852309d20fca3a3c7210e3e26dc28e841f0746368c29883ff125e13ec1de87468e3f038c21b83c71ad2314225fc41f097d1be61ba8a37028a11dc31f8c6b0c9a193c31685dd19c606740be84570372032c0718d79135918fe4f089b106ba0562150c3751bde064c2ab8cb7187a23ec150810101c6042c06f80db021a057424182c1004202542bf852318aa13a413f804907e515fe269830c812b11fc04a4473879e11fc05483cf028a11cc63584290c9e19fc2ee8ce30c2e26ca239c6b9028a0dd423b89bf0a0211cc0dc817d033a16d431d8d3f135111ce06580e308e626da054c3cf06ea064c2ab8cb7012a23ea001c0a90c7e11dc001857f0f721ec42d1c5a319d115fe0c484e791fe1f9a001c0a90c7e11dc00187bb0f7233a46d386590f5e18346558c890f65000e38f81890005035664487f6800705fc23b843f102e1ad435887f506be15443c6813f02961ca42498dd719121be4301808301aa17e42428003066a139c2bf478d86be05fc394819c8e3f062438f463f8e3a18fc0a284770e5631ac326864f0ca218b42ee8c4d18b623f46a28175071a23544668cc7033a06642b08457013a13ec1f984371196233c28e83cc8e57051428388d28c7f06f438e81450c7e055c3398c6b0cb21834560835707062aec18f8323053e2292339c8f51b4e231231fc2d1037a1c740a280f108ee18fc63584ed0c9e19642ee8c4d18b618346718d45098232ac46f8cc70f0a0e0c0ce819911620c8c0c18031115202b40ed829f0b222bd42e581d88c7f32ac33a42758c7e09d44cb40e7885214c2054c0e70ce61cac47a80a90f711cb618c8cdd02e9080628082008153369c0a28477118a1404396819d0332331c0be80a90ac222d4345848b060a05d4469472d828a16d431d8d3f11d51cae33980e70e3a1c7e38f88168e53177463c471f91fe1f9c1b88c651b4e1f6a38ec36500f519ce07386730cea1ecc32387ba8ceb19d42ee86051912237233acce311b919ce324881706ca0dfc65d83d08c930d943248e39137d0f4669187f4871f076c2d240e7879e19d432c860d1b960e3c21480e6871f0f3c33a864f18b631342ee84771a8a05141c788ed198e185c1e885608c2f331c0cc83d50db9039e1e786750c9e17743dd850101ce02e662d86010a0202e4221868481cf331c36e40e581ca039c01045a5868e3964518454586c2185a210c069084203ea069c51d01a6397202dc0df00b513860c285a4892706140cf444186e611021dfc3bf1a450abe635864d0c5a3544395896483f311f40c2855106b6328c1bc86030c0a17bc2fc8c5b068e0cd46258561055e138427f85450ce6124c2a581f9060519f623e89308bab25cc2ea8992880714c433386690c5a316c33e84028cef32244de46479a4617b6323868c877f1a0428e83be8b2f10a46b0455598b617742f642998852140414c45178576356a0f1c1e304690a6614c85308a23061423e8446897711f43c28cb10c49118e11b8d8288a311bc2a8878c889b114c228871b066505462b48b628147028c6dd414188be118c1f8413b9b560bca097c151027604bc63586590b3a18343278c5b0bba19342fc80ef096a06142388d09191223944ae89d7033a067c2a885611c0a13ec0bd809d0aa20dd43968729030a0c241558dab068e0cdc11d828d0282314c4e1414186ea0c340a08753015a0a7c2c8884f0a2e042c026832d0aed04be17b87ff06ba322430186050bf2177462d812f102904ee0a885d50b2e31ac3278c5b0bba19342fc865102c61554168818508e212041b385110e521cb44eb8551146234f42af84f90ac20d1c19a8141027612ec27e82af047615143398677092615b42c984cd03f2152c02683ab015a082422680f10382279a2cbc7ff11f232222aac555096a) (ReplayFast.packedGroup 6 0x327c097810d0216278c4ed841f17ce0d841508992871f04bc4f2435b88ee0d6a1c2c25514e10de603a823480ff181403f4355829a0d521adca291a7d0d562a0865a869b136c30e430d8bba17ec2d243078a16362a177cdef0612145c11a42b9823a042468c42a586ea0c3213ac34f1ac508fe55188a3177107de3a18aa2838b040413f41b186e6064c1a6419b988636240d8417587ba0f9c234416f87f22eb2026c4a10099058627d813a825b0a742f2860881cb017411a40d58bba17ec1c740b98a4a2f8a051c14d1aa9000e00180b901460354072847719d21934077812d1a0a11dc67486590c1a193c62d85dd0d321eec6448da70cfa1ecc3d787ad06e20ae4347848b069e0c1c0be8cc905dd04b60c4874a81cb1d544a487b881ab11dc06a8ce90c9a1964077860d01ca341424887b081cb1d3461c874a81ab139c3dc40a38172000c0e080a301aa0bdc1ba8e5f193631840db851502fa032c427830d041607cc23b8ce90cb218343278c5b0bba19342408383197e0c9c2f884f3191211dc0cf85e3087e1fdc3a784df0c4a0a6c04f823e81ab028c0e0847719d21964306819b0326155c1b988fb1a322fec28a80cb08ee33a4329866d0cb21674306838309221d343f484351c6e369c07d85330f8e1f4402e821f0b521efa051c1c10eaa1adc35980a306ea18e472f8c9b18c206dc272818f02fa11943fa88170aa2157425d880b0f9a03541ae840701ca2d6459980bf0daa0fd2051c7e7025a1fd41ad81850eaa1ac40e08477087e1384051837f102e027c05287cd0c0618142a88c7d0bf2177462d83790ac214fc29e87db09fa05842b4816f071e0a9a0b7c9e9167a188428e816d878a138a0b0c35b06fe18142ee86030bf22d64599826902d904b63f381c106e60d845ac8b33054a0d3c3ed814d038902e600181610172051423b817518d613b4695864f0ca217746268c5b19c223f46718d45070a13040fb88df0ed61bbc29e8cc70ac213f421a8e29033a06640c08183006223640968c77019e15ec0b741f79b860dc4635864f18b617746958145038211dc0ce8cc702fa07dc714831f18ca0c340ab88bf157601a46c789fa83ef1dbc6d387850ece122c3b2417582ea192433a41758e3a0dc4632867282c302e40a281c108ee05846358d2b0c9e194432c85dd18b623f4306817511aa1da46d3867d06fe38a445c88af06b20c8c45381f719c6231a0fbc1db0aae0d3c5608d71125635020b0c2750e5502e60e0809501720dd431c8e5f193606dc272851502fa119406a840706120aac0a28477033a16d42db85dd0c7619b4302864f1a8a31ac1c6837f02c234fc31f83ef09f614c41d7852e82c30d744d440d581d6016418640b9828a0584635864f0ca219642ee88fd0b3a338c2dc817502fa1de42a98359036a032c717896c812b070464f404d894a148a001c00301aa0254026847719d2196430680b90337124464487de82db0d6c2d240b988ee33a4329866d0cb218340b6814d03360dcc2ab819317f623ec28a84910fa20e0c1aa80b9069e0e4c3df81f70a66087c10a8a27161a047c5d94393853e395a1aacda303ef10bc3f1416d91f6145423b8ce90cb218340b6819b89221fa20b6c64308ee33a43278c4d088a1304329866d0cb2183462d85dd01e235546638199033a1e142b080310306140405685910bea0d541c98c3b09220e0c29984db064d02e624887c6809b000c04a80d50172205c3f387f50d6a1ac407883a7009a066a0a5c0e31c1501360a5813f06b614442a8818508ee10fc24884e118fa180c305853d0a7e17e419a823d047602b42c881fb0cba01340b681f7099a152c1d5851b041216844f5856913d90e9e2a8835b08ee08020cdc7e70fea11dc1ad8729192102e6001809501aa1f9c23b88170336202c248830b0c0a02e4213880686170d842488ded040107160ab87db06222b8a0cdc09501aa1f9c1b083730aae064c5fd881711f6145424886050c1219b40cd814d0fb607143e68da3100e107c64b8810838b0d3c5ec8baf053e1f120cdcc5b0bba0dcc23b8cc70332196c2b08785013a150427d87cd0fb60d3c32f8ae717b22d6437580471c25025606a8145012a0584635864f0ca2177447e8ce302ea25dc276847718d6193c6268d4509820e340a2865111fa05d42ee8ce30e161c3462d864d0c5a03c429e8cc70b7206642b0878508ae060c04e803109f6140427e896f015a0fcc2c884370cba25c44b68519079905860cd86b912e902560a280d5012a31ac32888fd02ea05840e2898d127226220e2c16108ee31ac3278c4d1a8a0e340a2865111fa05d4329866d11f614541b98cb7187a038c080810d132238441f9416189da11dc635864f189a351426081450ca223f40ba86530cda338462d85dd0c9a18b42f188fb0a2a0cac0d180f1198e16e40cc87850ac2115c0c180310a0202b42c8858d06160d542798595072630ec72483cd074e32640b984db09aa05840e280d905350e9e1d98532812b051406a83a711f60dcc2ab80d50129066e0a28506812b369c28a8193028a32dc61e80cb01c60404085810d012a066c4a6898f075213ec2818927069e0a146ba8ad6875311dc201841f130d066e0a2847702ea066c2d584fb189a0fcc1c68d44874f141c4cb419b828a11dc0ba85ab0bba316c3bb40d586ea066c15083bd07a2))))) (q (q (q (ReplayFast.packedGroup 6 0x16e44328c331045190e6f288ef110d17362ab837303262fec2bdcc3d196e0704085810704650eee0328aee82c310bc3fc40e58aa206142388c6b0c9a193c2fc85dd18b628c469e8561027202740b04065869e1734445887308e61e74443886502c6154423786cd0d923734326864f0ca219642fc8c5b19c223f42ce8c810ac214fc29e84fb110201942d3842f09fa220c072875f18ee01a4629813d08860eec06680cf0af503960ed829f017a09fc11b832f05560bcc09c80e502e517361a785cd100618fe4d1863998d6061432785dd04a2275a2e6c1db069e060c2e687e10ffe0d9c61a830d0c9d17360c28c6b0c9e1774186825106ce25fa0c1c471049a1c543f5871312d631ac0b1864f0ca217746268c5b11fa267c2dc8145074a11640c0818302e60664015856113320f5463b85cc8c4b0d740018dd108d6227a310c5ab06d6222c66688028c3f1e541a7879a8277076c14f813a8c3b2764300c003114117d620e881e8be3199448d45e588fa17922f6ce2f10e91796163864f0bba316c49845d59c4e31aa204c17f0811116e2a8818508b5172648e831b13050c462e4879706221e622e4c319063e2142270c003028a13820c5c18b10e516be44d800313a516ae4748003105916a60348cc50705030e44288810a3a030a20dc17f02be071a1ebc14907ad0efe20d847d0aa206141df45a592f60c6c48b41c784a205140e345a191ca000c4144597800620822c6c77f00061d7223cc76d00061d5a22ac8e1000620921ebc4791a7e0f5c31d84550d0e15822b9c18707e503261b6807a80a7014c06482f288ef136c30f84be88a705fc46b43dd87ba200a1b1c4f11a310c260af817f08ee05146478ca4834f05146af8ca482d70d8c0b581a685d30ba4184444986ca069e281837f034e114c224455f8c02316c342454582be1bfa062c3e901890abe23682ae897b12f42a2455d87d210f22a9cb9d15360a445c145479542093c54d452f8a5e27c216ac02b05a914b629686e08a8b306c52583b3182514be517824f143514b6001873083930e2c0e4451b8006274228ccb991512093c5e24517962a29c2288cd95047d14265ef8bcd043e28d2273cb87146a08745ef40f581ea28d2131c4e71415023e04782631a6103d607a8bdc8a0f042c5b044f782462d82279c11716c1139e53880f3153101be028806e89c7117c49e44e18a9a1f5226ac461190913360e081b4898306fc011428b97662f0c1458c1e89270a245e34211878e3602106c49304222ffc1068b98897b130460a83b5149112ee25e84ba89830ebc1d88a4c897b12f454f8287154112f6149828d174112ee5558baf05122efa108c211092512862508b991436087c5c844a18942086410d8a4c89432ffc10e8a408933308c5e282911561084610a82111721124e5da8b7f04362eaa12acc1d172e095454343c5878a2a0a07ac0f5154502ce0af8a38815f08b42698dac80ef00ec03b4001815e0004059406f804a01ba247c44313ad03a607880e884bb13d412e427384e6351c50e4273805e30ba12ec25d1a3d031608d82730189122e5118d66890f10d4214842f0f1511fe2628cfc88f726040fa891a88e711cc439836710c911ce1ae836110c511a627b8e3c88c7057c2b9445d89de02640dd824a885711e4100442589321294287434982a638c41a4402380462d821c2cb61070a2be220cc5030a0a2732204c5af0e01100e2a08ada87eb0274231437983ba0de21eec5010ff50f660a28ae687a3310c14043a7878e10dc6ab83a6878b28d40798aa2877b101c21a8b5c85df28fc177823514be31ca1cac375109d0b5625b839484270b5410941b18aae06c21d4c3d509790e9623b8d4481db043c0764387870e0e92109c213091d0e9e0c381288617042c52d41f998062ef41488aa6824b0a7c09241f1817a04a20c4c75303e204ba054c51d1ba9029629686450cd211543414003800602a405281f9031204bc47988c30f6e10a42808c6b02861b746f5864e83f3000c05280a912ce06f4409815708b902a600180a501520c2c097818903f223ca185c0030152029447889bb10260d7c0af8e2a8153000c0528cab015107e62d388da815302a42a2837f0c06182c0778c9503f223440c4899283f323fc49d859711e102a609783a711e2264c18c85c8814b0c2c00180a90ea607e409780a508e210ac32785dd0926067c1ec89bc83f3000c4dd89e501521d4c2ae81f8861702a404a42a188320a846a842fb83823182157c425090d0a863b98488839310340ae40a98542000c05481c908f60abc17d837518d6193c32c865318b6183433686770a0210a42b084090a610bee0e480a908f6175417d83c4855f000c4f28647137502a60e488fb0a2a0ea4054830b14b6032c07182af101e205420d8546861702a41d481c908f60f1463586590c1a0bec40440a9875211fc0e4847b12ce2794409814301520c2c4c943a991f614540e48cef07520ef44ca84a310290f163f284290d590ef663583ab8ca619b4073c50101cd0ea6677837313ca204c4c985010632329c1b086050aaa24fc13a834f17b2097c60642a185420f3c0fc438f8a1228aa0fcc003025e1d0439f838f074e26ec644835d03f2180c2ea85f906ea28dc1a341f980060c640b181f883d707ac28743a7825e204a150c373192e064c1e780030372) (ReplayFast.packedGroup 6 0xc37286e10aa2076c1ae889d08ea02d44378375054a33cc51f8c89040207fc15582bb057a07c43018895017e17e4183832f066608dc0be827f19360a7c0e040b583b61544001816306321cb41be81390c0618142fc8c5b1a46158444a84fb05e6223c15585a9065e1d8411b80bd0df1021e0258003010e02d40b5c82d0f52057c1b28e1e816b012c05a8353010e32ac237832b000605ac6e686590c1a0fac2fa416b80061e4430f816b0f3102d61a7804b0006021c05a882d10fe118c3d440b5869e000c2378e5b083a2082043c04b010e0d4c67780b500061ea443883190706182c64a8c35113d02d623788fb0a2a000c05a85a30f3102d60018dcd0cb2194c306866d07d621146d1842f10cd021e0258003049a0d3c04381c102da163443f861f08de33a432c859d016a0dd40db80cb0bd902d667486590c1a02d20b6c04b0277396c3124087869e09340258003010e1b1443f86c70c3e11bc67486590c1a133c41a81db053e02d41ba82ee816b000c2398c8310c5021e025835d010e33cc1558c89089a3742043c04b0006021c1ae87a910e20c6400180a998e2227a043ce5b0097021c02580b51341012e054804b01c902d60438801016a239c1b58889018701ec4ea40b5810e27642a8832b015220040258cf3072a22241a981c108fa06144ea82510b6216d42dd85f90c761a341d28d230ac20e344e584fb017a0fcc0918daa810f021c054804b016a03943f540b58152021c02580c3016a03961b8868e818733bc439890d18d6194467088fd133e13b40648998810f030c310804b0186120423780e50d461e743e187b5030a1ffc21f8ad1186a169c29f853d0c9a193c32884850bba316c6708a311a7a137c22180870ff210bc26d8387076d0396061846f19d2014c32680ef0389030e19583530152012c1ba82a51092070467982e701ca030c40140e599e60aac1ba884908de1544072879d0f861ffc0c28c350b4e193432787fb0bf2316c18680bd02c20cdc2b08237051a13ec13f810b0246047425940e588de33a4029864f0ca220dc4438c5b19c223f46408881019301ac21784db193102a6054804b111220044e2891b09b601ac4c0831b02c611ec11085d9060a05dc0a289d48153012c07280a910061f843ce87b50f8611bc06487eb069e05ec2818e1b0ff103260bf836919821ffa054c0e50152222c2d58c6b0c9e177432140a981ca37343278c5b0c9a03bc237804b01922194411862701520d3c0bd85030ac2116461940c98096014c06440e581ca04ec3f58803069e23ec0bd85150ffe058468d8a231b4504ee025813b01ca012c054834f11f605ec28a816d1b9a194c3368da3085e22020b6c04b019102a6054887282b314042af40e581ca1e74401804b0fc21ffc032c5a7087e1f0c35187f909b60d9c03240e58096039409dc91d1306222c246814513ad0396237805310ca20dc18d81f5110201ac64e84db0442176c32c40c998d6193c2ee8c5b01520d3c0bd8555025e05146638784815325ac4868a45133d01960c2855108de12042178c9d0cf61934327865309fe13f42fc845b18b619b41a38335190202a42998537047605b2029cc6b0c9e17742d381c68097019402589d513b211d402988e71002275417b820b05a222240de814500f60c2420d817f033a0d6419285b50be618ec4e28613074a34fc17480fd1591014e025806513aa0dd467982ab05760af44e28cef13420ba43e78a3f10021ccc39889d911120d4c0f88145030a1544399873104a205641ad85b10b6e272c2fc8599060e02fc19b813b051a314c3c3404b8096019402980c919561faa064ccab016b267c4398d2b11ad014e195835303b6014c401879d0f6a0dac1868e0080a7076c0d38dcd0c9a193c07785dd038a061407283bb053e0622025c06519e633bc15e82e705760dd46f78a3f0f9e0ba4152835300a61fac38b88731332267c0f88c6b085e051432789390c5619fc2ee899b013a0e34128830709c6012c0be89351b1e326c0dc8d890191014e0328cef06a633cc15e82e705760dd46f78a3f0f9e02d424d81f100a6200c2d387fb060e0b22029c49b19de0d4c6f782e900a6132c27d82710a160bbc0e08487087a11445b48ac7091e2dca029c03d0732385c0e08487087a2b9402941f198a2008406d81c109c902d60328cf3057a0aac1ba8def0f9e02d440186a90f3a1fe40b0846f0aa21dc42578185193a24d428f864d0a2a1ff42fc862d074610141a3828d066d02d66778353016a030e31c888a816b0dd417485a70aa211bc67982bd05760dd46f78a3f0f9e3734326864f0bf218b42ee8c5b0ac213ec0e386cf11021dc425789350a3e145444280c3079a1d7c22b80b50275071e1dd812e838b342441141a7911637f42d540c986a607140e0406580ca26044008889034e239c06489d4834f173403289d5138a22244c0880113b226841a98185028a058c0e3835b034e017403489cb13a21e1c0718437053e07c20d3c1850aa2051421f8163034e28c42d885f919520bf41808332877706142dc40658776019440189a3111631ac32785dd0c861734474464382fe16e44eb4065877601940bd86430fd61f843ce81611ac2193432980ef0cda191467387b48c8b23ec28a8da28c8701941a9817b08de0b446e6864d0c9e03bc2ee8c5b0b9a140c2b084590c86)) (q (ReplayFast.packedGroup 6 0xc7c6618ce884a7094c140c28102f50aa6001836510390a0e1418a7b02f70aa4001817a85cf0c5432b42a9855205ec173836510350b9e0bd82a905ce0d8442242e782f61e54426830505ce210c18f830306010c160bd878f055321341548303885e212a154c2a90caa05ea180cdf507050bfe28d889885fb272c001889485eb26841b588e685e71c1c00186be85e322ac0018818813b027455f42cf8b9e2fc20b7c16f17e10b26214883a858b0e3c14241e783be07740f342c38f3200ac3f342bf858a24e215bc549192616ca158c47d029a33e209ac251026a0712147c43501f509e61528dc31b0e296a11ec46508c20fc413c83ee84770f841f141fd988220ca0cfc039069106762958bde8333057c4808ce882fb10a43be8a231ac105e60af82b682e716f463541619bd233a209fc13f0ae9056e02582be81ab00ec01c8250813b0b8455a4065829a24e2031c1d103960712029cc9d085e136c6f4402b80560194029800301a900ae01580530382327c00187eb00c61ffa032c065002e014c015800303820dd449a8c61193606dc0be809d18d612d4327890313450276100800303821d441de809c80a7019401581c10006056c4a3805306e6110447d81a100061f540b1815712ba138469a82ff1585056e01581c118c2014a098cc3f0599032632685e30535018e0a6847102b63242015c0630056000c06480d598d6194447e8d211306369c4bf40c9805611c4001854d0ffe200c2a08c4f05e1018e0318a5b01c63184080810d0196064c0328017126a0dd46f7802b09060ac4161809d18d6193c626815d0a2a000c06481a7025e369c1d289cd071a0fcc2bf83068193000c4e98da7139d027600187fd1006108c6b0864f06aa1ffa031c37500ca005c015847100060804031814318d612d432789a30bba316c66386290332153c2b0817d013a05ec27d816080c700ac00188030fd615442d687fe8057000c0328c6b0ca619b402988fb12c2145401580e712b100ae03280030192251c02988fb0a2a25840158c9712b500ae001895d00061f540b18c6b0ca223f43278c4d0c9a18b432c87050e12120427084ed1a6a0e9429f853d02e600ac4ab8179079a018c2a582fd08ae0f041e1813118e9032602988fb0a2a01940018c6b0c9a18b452d80cb01c6256c21184050746255a029c00300ca1f54001894f00a62582032c065012a0b3c032819f19de155c0c9837317f623ec28a80c918d6194c336819d01aa039c09740d582c631ac32888fd028a12340b9805d1bb2051469a800301aa169449c891481ab02f406a40c998d6194447e8ce100060e4c484897f09da03244bc419f80ca025400187ff186a000c0328cef0fc2064c167804b06e6155c6b188fb17f608dc28a83930f8619342f181f50536032c65b418380963782075c1070381019600180eb00ca268c16780030305019603280eb00a60b3c0cec0031306058c635865111fa275c0a28d3502e6172402e81db138e31dc11a829f0f1105860d981b90ad6036c08583d081d70194001863f00ca000c0298375133e31ac3278c4d08e20514222838d0bba331c62d80030f7a06640be8561013a0f540d981b909f6266c3a381c081ab31ac3278c5b189a177423881450f7a1114663817d071a15842cf81b280cb000c07587e10fd6200c167804b06ce01940e08751058e193c59880d5054d019600180eb10061fac03285a70ff5019600187eb0fc20d9c2a8818508e2019411b83350bfa3254178406580061ffc0018161059e02f43f08551009611c468d864f18b6158427d8281053e0192075c0030fd6000c23888030aa2067c0258375054a33cc155819d03821d441ca8e5f036e139421a81fd01d6101c5ae419f90060f743fd856108520f2a0cec0f10aa2061400186a70d460b3c126804b08e20f3c0b08d610c9a193c32985f90bba316c3368333066e067c0ce8c4b059208ec147823d005a02b414f85330b261f0c26b86230ffd0bc664e87f885cf0dbc17342cf85e2012c1b982ce85e3000c0bd82f105e6000c4eb85d5133d0bce635864f18b6177400181450776331c3c289a285e311c400187eb0472061417887e106ce111c40142f199e60aac40184f90aa218d434042e98a220222173c19300960d12167c6af196d0b260c28d3d0aa215841fa8336858b04e412842bd91f60d8c6b142a380960b3a150c04b18c50a76001831084ff012c6dc4077844a01da128c04b05e9088602583568403012c1a841ff87da11fa0f8c07314bd071602582f0834f11b4150418d89560b120c4c26d0fb905e621f8145074a19041d6817282ef0a742f3840482db1b940018732828f2604001886e810f09341a9406191ce000c415404b810e0184300804a80c3051c0bb804b0006021c030816d1056057c2244177828e012c001808700c205b412686e110fa0ac42ab8373032621bc18c8bfb06c22f3c2bd82a282db21f41a7884c80c3051c03080870096000c231882a80c301840a3c0870096000c3d340618656021c025806106a502d626d806b044101862a88003016a20fc19184cf0c06181430385ef0bf2316c47e8d23112a227423a8dd30ac214f429f84fb09fa0d74030886f06ea0e545e781c104de042c09ec12309aa06e2030c32300061b8c36f81630e5a05e409e814700c207d4181854b18ea08ec0c68334816b) (ReplayFast.packedGroup 6 0x4c0ee80bd03960fec026815b03fb1f3c6798a3f18aa0b6c164828101b60804160802082b7072c02d802b0026077416c81db01bf11cc0548193037204345e840a9853a1e7442a831510c901e614e8d98802702f4054837300f2037c1f9801304c207f465b4013886e01341b982750026043465b40df84ee09946b1407986e6155c0c9804909d606e40ad827501be01e2054c05b005614541b480a9111611bc02988808153016c015836906f202a443f437980b600ac1b4805b08de00ac28a805306df396c43a40a98f520d7419180a886d320dc4208e5b1069016e02d82cb8096088410080bd04c209dc1b98cb701c60134165801286cf2fbc5f5852b17d906ce1b083671341016e2b4805b01b606cc1868363017702ec0e8c1010216094a05dc0df039602ec16c818f0092094c08781d0836715942b4805b192e01340fe81cb06d201140ee800903ca0b341bc81b31ca206241b74379821639441b7436981b6310c05e856905b2042c083825305b6134c2bf8369000608cc2f841fd817a15a40e58d630c2a07f416c82cb821a17ac1f941fd81be072c004804903a2043461e405b8ad2016c23281b880b715a464b804d0596001400781b7037232dc2308c4300b612ec2698523092e13a42f58d7103da07f451f836e80b702f41bc805b0bd62e021bcc1cb09a60b6c2f583f6859715a461f8c97009a072c0c3837900420df40f281dd065a0e0c32f8a5b05950e0e62184ba86fb0c3425d84d3065a148c11184e904a50de60e58569000e0b221b7c14706d2000c4d089d510020d9c1ec436988e62f621aac1cb00920d540e884c706a609b21b1c4c706a50d6e1f983f1098e0f2414f435786ae226420f888e86af10bc211888c816f000c0a383190f4d026e05b819101350d56020803b02510936001802b13b1072612681c886a709344fe4271849a09c2167c24d059d0d461268d4882f70de40bd400d801a05ea162c2c502f505be126816e847b08f40bd423b847605ea0c1c18302f50af612682bc869f093424f4347849a366a1a2c24d084909fe13f817a824b04940bd42db85b605ea198c33102f507ae12681ea867b093453e427584ea05ea063c24d018d0ce61268d30831306240bd4197849a065a19bc24d0e75081e1268206866709343574249849a0922197c24d1c690c961268d12863709343074311849a2e3a187c24d09e10c361268c5c8613093468041d7849a075a183c24d18bd0c161268c66860709341fc42f3849a144a13bc27702f509b6136817a83bb07740bd41e583ca05ea134c26902f509ae135817a84df09bc0bd40bf817e05ea132c26502f50986130817a84b309640bd425f84be05ea12dc25b02f50906120817a83b7076c0bd41ed849a07b2121c24d04850a16142817a85df142c0bd41df83be05ea13dc27b02f50a7e126850e8443093411041e7853e05ea05ec0bd02f502ee05d82d883b3365c0ec400d801a079a173c00d05dd0b9600683a6824b003409242db801a0c1a0c3c00d030d07c600681f0832b00340ca42d9801a33b2169c00d0ee10b260068c5080430034010427d90b200ac4604271893a37720fec3f702360fba0e8c00d0ae5072662e8282836314ec189831d06421f820a9c8e30006209a04ec9c1138a107c4e84065837e00ce019806505be12b2032cb5705ca2bda00cc00d0052088413b82710402012c0058339003208d40328c9f03e20702032c1bd00662bd417282df16ad00ce04e8acc80330804110827700520b6419e804b002e0ce42b5827100320cec6c381b9037a363200cc00d0096005c11082770052080419c856b001613ec019855904f215fc1838019107a210441f8793107220ec16483d68033000c00c891b1232019448a40338066000c3e1891b121200ac17388aa806720f442081fd0f2500a602581568033000c00c891a803b1e0c71687868033000c0978d291155004e0c78c61059606c2005c52d00261a9439a87070396007400581d10d96054c01581430de606f455a8abd05a600a2009c52d002609f400181cf03a21b1400c81b10d750066237841c802707241958003095200740058019039a074400982f3033208043608033055a15a45fc87391751072629681c90fae09f600186e68393000c35d4199839a07441ba830e82fb073c0e58db51a8605ea0b6c27d17e205ea0aec4951ac901e600681cf1a5d007e4af800310bd006e24580e6801b00340ae801b086e07240658c9702fa05b4006815d003610dc20581c9192e000c35e8365003e042c5b3842f0da1007e2058569037a2cca00dc49b094e14340b6800d02ba0e241c5801b00f2072406580e302fa000c00f86d31ae610a4319417d82fa05b203cc01b02da150c006815d00f2032c08780e3003e05f637b86a90a8a1b3a03cc16d02ba0e2c209851502fa000c36886d300f21ba20bec7270e4a1cdc03cc3ab1939007e24d84a70a1a000c3698ceb0dd1006e24d84a70a1a05b4006815d07120e2c0de80e30056104c0e486d10da61ba428a811f024614040be8a3d07662fa2006c00d0d52000c34b4015875e2952006c389001a007c00d801505b6066418186c3038201e43688069141a110c50943038006051439742db8d26000c34a4199801a005403c830300060b6c0b685430056066437b430383821b44006801f00d205544fd430188d6))) (q (q (ReplayFast.packedGroup 6 0x6c4134826f010e03fa03cc01f0166052403c831f0f55052648687c3123a1e0445540ff8402370c07f81e902030bc419b818d00f2069c3e140ff9b0e363c0934019820215a400c82a701fe048c5a98b550a4a2d42080c2a70442096c07f8123021e2d2c4238b1c81ff021c07f81bd16a214ac5a740ff803206f45a940a7896e029a063ca2104360852043c087040202be1b98cb6810f021c00f804b0402327c00c81c1021604340578157018e03fc3d48301113d03fe6e686590c1a007c07f82c10a820d9a07fc929003d031e45087a7113a052420140af863a222c444846f19d2193c6268cfb110d021e00f8003049a00ac6d389d480c70d74026400f802615aa002c04b000a07840ed800f0622031c03181af01fd018e0e582d906c60742007c1db00960dcc0c9833303710016025800503ce0b94007806319de02ba031ce3d0341003e0f3804b1ac609ec0d0810101fd0016025816f000a129427a8d63010e0a8a002c16f001e018c04380050336038c0cc4005800a01d46458230810f018c0258d63030e021c08b829c833705bc0f1811d0335078e118856909a60b6429181231ab9003e0b781cf060a0c34188800f000e0dcc15c81e3046105be025816f069e09c411a86fb045a01cc03a80e303c50686063804b03ce06040d08d771b5e12742b482e71b590686063804b03ce02f40be82c5001e001c0f1822c818f076c0f0804b0622004c0d081cb0446078c0638e6504a5078e6458375059106860ed8311009615a425d40ff830e36240d080e301fe072c0f0819b8ad20b6207fc04b033208ac07f82768333012c0f3810302ba0d4c141418783320dd467982d904021f3c0c781f1033606dc07185390df60b340f082350412079a043ccf305760dd451f81c1030e07c40f18013046a079c18881230216021c0dc84610569078e1ba81f10f9e24d42bb82d30216078a18ec79d005620020fac08b08f600ac0fa418b83160614229418b8316208a0c4c01f06420c740c44137826e092a032c065003d04ce09989228263296c09841f583ea2192043c0870505029e1d980a6866f246c001883e865f09ec22e826086170fa473242f983ca1d7c3b6877b0ea60db417c43078ebe1dfc3c382db03ca37f43b642f982fe33043c3408f811e1302179c21715e1087e4ff821f15fd022e045891a842b085410f8a1481fb03c401f40a789a213741d986610cc6184c2c480fd014e01ba0c0c18105cb13d4274816c85b71d44001874885af088c15342cf8f42000c3fd42cb8006225a160c7ff00061e9215bc0c90fa90ad61a784e90df60f1c19b42a9843e3002121c54714c106ee1928341064a0cbc0dd8242853b3994141428581922152060c3230181032600180c905520a7442f40c980060324428879710be0a1417c82b4850b10bc42b40c9856e296c0658003050a1d6400f8017126a358c28a823710be10d443082a51ac207cc06442b780b6000c142875910be0d74430846f05ad0a1614282b70616327a15bc00300b60adc42f42bd8472079a15bc35d00060a766e78860850b005c49a801f050a296c6b180e3195a0a92142c37500b6007c1ae8bd883e301d40f882d881d7296c0758c6084e7093c139417b83ce05ea140c2d1056d06065c5816c827f060409f427d883e19ba0e6c199060d01660e6805884ef350c13d406380c6002a13ac41f08ed09865d6828483bb02fc0ee8284811700ac41b405981160164010421186e60af2104ca7b02060b3a0fec981005621920f2c78700561d7a0dac2070251069e0bf84710bd2007a0c6c81900f220da00cc019003d06263ff88030fd612c4400415b8422082209ec003025e275206fc3e507b502ce45680791235027604e800306ad01e6059800301be01e43d240df816611ac20e40b38006007c3d3889d0166228203cc36500f102a6001886280f3007c0af831f1a6d007e025801f01be00ac054817f00f2012c4ae87bd0fa9037e0ad807981be068c03c40df8096000c430846f083a02a203cc2010152037c09e802b009601e442a415b8096215209ec02b0096217206fc0a90056012c42e804b015200ac42a8c61186a19643068a5b0196370c28a80bb0eb2042c07181070f2e216c26781a7106209f40098234817703c40e040a9809622f4001881c81372f946d1405b90a6000c4a7404d9342000c43e40138ad2004c09e815b05960d8c05d8c3f01be016c6b1809b0aca00ac05482f3059a28fc026818d086e0d52054cd6319e611cc0548bfc827b15a4009813d02b70c3c65b8310827b004c1b181cb0ad2012c06f81e105b2358c009805b005602ec1648a3f08e635bc08b8bd881bf004c2b480df039600dc1b180bb04a630fc1a382e502b9037e0e5803b05b207c408e811103da131c1294013817a004c12c826d04d2037c0f28569039602ec09e82d88137036c04d40df8026079c13680bd09d606241f98123021e15a40da40138ad2016c01580df0026056c21b80e31ab9056e44d8dcf1109004e06f81cb002607740ed805b00560fec0ad80a9179d056e02680bd03f9037e02d80df0846037c0e5801303ba076c02d802b02b61f3c51f82c901c6013444287a310b60b6c18f8bd482b711cc0c981b901c622141b0886a81bf072c02d802b0026077416c81db02b6037c0158a3f05920ad40718659110a1e8c36b885a82b7) (ReplayFast.packedGroup 6 0x196430680eb000611cc1bf40eb805e388432c859d0c1a11040658e2f09220b0a03cc51d05110036300813b005e000c43f837319fe10bc6f985150cb2194c306866d0c2e029c17b837319fe13d418680030f520fac4388a5b18c2073407580930382003403c41ff86ca321a0a4c501004900be0a4800303fe2244017879f1b9a196430683eb02de219c655828483ff0524001889106de00ba0b7c6db1b9905260b78455110205244bc836d03fd05260a487f883ff00bc66687f8829322040b7845502fe00bc4e3814906e205cc6328956829305bc22a8881005e37f44cc402f805e2712072cdc11a45029e07280a706fa000c19b8841120a1e4a053c0e500060cdc42081491cb6029a0a4c27901ca000c1788365029220d41b881bd0461052617880e500060cdc3eb884081cb1f0c41b8337011622ac48a817f123a05cc48381490c2203941be4105818e072c1d882b8818b07fc0b78357018a157408c810504ce05c42b481b6849b0934445437d9066000c4844379910600ac17e4369848e094217ac06305e90d9e0de802883ef009405cc0b9030d006600c81f686bb00642944357803212f2025c019009502e600c80b8811f0064047432f80320cba0c0c0190301083600c820c86ab006428c41dd8032077207ac01901e90d4600c852e839300640e4434b8032128212ac01904a9054600c815082fb00640be434980320d42162c01905890a0600c8280833f00640cf423b803208ea145c01905150ba600c82e8842300641084347803214221a0c01909cd0cfe00c84ba866700641e241f9803207e2198c01909310c9e00c855284c70064131432180321b6218fc01906910c4600c88f6848f006412341978032065a129c01904a50c3600c865e8603006458a42f78032358a175c019186d098600c826085cf00642b14277803209da0e6c01903990b9600c8a7e85c7006454442df80322ed216cc01918150b5600c8aac859b006460342bb80322f0215cc01917b50ad600c8b5a8567006460a42a980322ec214ec019155d0a4600c8c188513006460f428380322f8a13dc019151909c600c8c0e84df00645b1426980320a0a12dc01915f105b600c816c84930064560424380322f6211fc019181108c600c8b588457006413d422180320d2a10fc0191795086e00c8a46842b006460d421380322e92104c019170d081600c8bb28403006454341f1803229c20f7c019172d07b600c8a4a83d3006454f41e380322c320f0c0191415076600c8b4883a3006454141cb803228d20d9c019156106c600c8a9a835f006453041a780322f220d0c0191785067600c8b1e833700645e2419980322ef20c9c01915310636281802483130064542418780322f7a0b8c019047d05be4e2802b110102b60de80ac826f000c01589d0825b006412140d980322d72064c01904ee0fa40b640ad8032145a02cc18f00b206da055c0190b65029e48680031069022614280c90056257a03dc473000600ac0d981fc809f006404440458aae11a2012c01916c200940e0402f8006223a016c0430611009600c812d149e04dc0c4819b184200945cd81871566013c0788123183a064c545802f09720ed456a81d8804f0ec41e98d7b1c7d009600c816f015a064c545812d149e061c559802715d601140cd818901e230840b880a7176e088c4908d9503da07bc5e382f7184e0b441758c0117ee14dc0168025009e020c1d98e3f0b0616142c385950ba2163c30985f701b20acc05582d500f60c9a0b8c019030e2acc0968a4f0336064c54581890992305c1d98e3f0b0a184c5948198815b00640c4818715660fec0568c2507fa06620b7c019184a061c559818d003230940c48187156624840b740ad8032009c5758045031205740538bb70446134c0f782eb0ad20812053c18902e200640c98a8b025a293c0cd8c21014e00b62f58c16804f00640c48027005a04846c78c36805b00640c48027044630840c98a8b005a066c0c38ab3010603c45278137024600dc60e83b51c7e16142c78613015a2ca41e7839d182d009e00c8bb70312009c0b8c1e70339009e00c8bb7025a293c0c3813903362acc0788c0102e2009c144829705262f1c6128c0d067e0c42096c019025a06220cec0190312061c559803704b2124a0cdc0190312066c0968a4e8337006461080190551066627b8c1c832700642798188831b0a5c5db418980322f820c3c01917c20064283416f85222f1a09bc01916c104b608e8b608203006411c8bb906362f8207fc2db03821d7c3b080ff08f233943ad837102be0d94599864b054e00fc1c0831f0662032207fc019000611046308d6311f6032c3ad82370a2a0d8409683ea818f00645ee40b380322d7a011c0190045025e00c8384810f031c51080870e7a2862043c21d0d2101e60f3823480db025c09b405189de0a7a00ac01514a630a41d98c2c802b005452883b5185500561d88014804f30045758bf7176e293c109802700a201b2025c19d17b900a600c8b30803f155c1244019810e06f400f801900f2012c0148019157501e600c8b3e80cb092c6218d4a80970b8c5974019844209a4043801903ce012c0ab806480330064059801f036208841348087009610541538121024601e46e18101018e087c196821b05be156c5644079831201e2059c087037a088400c82a7003e)) (q (ReplayFast.packedGroup 6 0x3ac6d0809d813a00ba07fc46703d503ae072827706c60d72072c01f036a024e73284ef07ca039200fc089003e03ac199820704ee131c014817d06c60d3c16987190ad5007e044833301d600a438c80890666094c1878093003e15aa056c0ff015a00fc13540ff8466029a056c11b046602b207bc1e101660ecc15a409d839602740c340eb8396031c07b81d081cb06ec0cb40d383660ecc16a40c584c2315c13b40b7818e149c14140ad816e044405380ad068d02de01480ad822e044c0f080a7015a009408d80d90a5602ca056c69b04b608640ec409d87660ae204dc0d9056a0ebc0594099818e061c1d782b8812b044c0848121023a079c05680d9064a103404e408b84c236c413b406583ae01941208e3c8113002c23c82db0112000c3b080ff0b1a0d7c6b5876281130c1c3af8789001611e40bf878705b60be40b98cab0ee901e62bc89a280ef083c11780a680db2fcc10e82f280b30d5c017404f90f2000c4ce404586ca035c211851d0b8206ac2e181a90896115c200401982fe11c42e081a5089634cc24440138676029a008cdbf01cd003e0ed823480170034002c24d012a0cac009800b0022001400784fb0a0614040f3837900320dd42bb82a505ae016200cc00b00220934002800f0a06079c04481fd063a070418a81d88023002c0098095065600bc05384db002207d416f82031b2a0cc2008c2a7014e0dd42bb82a5072a06e428a832d02460c742328d5704ea0262005c02f0016029c26d81868017001400784fb049a140c280837903ba002c009809500220dd451f82c88023022419581fd00f60ab4115821f00220062007c0250112004c1268095005e003c02281e5009e01e401b404f83ce097c13680a7009e15dc0fc831303f9013e1068d8f0695003e0128017002602541958101001e079400e80c7087a15741f2833308ba0cbc03b804e801f02541958101004a0224009800f00da1854140406d82e20ba402784e903be134c68380c4801f005c1ba8cf3037204c403686ed017a003c13b4079804a0224126832b008a07940f3831d04720c6c1a28199062a07f41ba813119e501160128551065603c4219808b007e222412f826d08fa06142b086890cda14c428a857703f20c9c0fe807b05c217fa002c013012a09342a8802f000a079400e80790116222423e85610d021a24316866d01a614c404c8515008901e6126850106f2140c0ed84fb000a004c04a832b00f215a402cc4cd0322310c134833f017e070402c4079800a004c022801d013210ec03c4005849a001401285030135001604a832b002600142bb807b016e052c04e80990a3a09c4144856707ca11740b882bd034d02de73286ed03b60a8a04dc4fb0a02060c05e8378808b32bc20840138026038c0f280cb012a09342a8802f008a13ec045888908fa1584345859b18a60c72045ce231c490116012801301c601140e0826f0a4a02ca022c013080e02541958d8901c6079400e802f0342031c2b4823f050e08146c781ed00d20c72009c0cb012a09342a8802f013a026428e827d0c5e18dc31685fb18b6167432686671ac2185c444808b08fa06141df87850ac20de427d801303ca108418e40138656036c0f380bd058a094c0098237008a24d403d8334812b003404a824c813304dc442409580c6013404a8063013200341b98557005e222418e856b015e032c07189d104fa18bc3188c4d19c212fc48d800512be0ac44ea4099809a018e015809900c60034017837319fe11bc64e86530cda10bc28a801b00a6368c2988379011613ec05e801303ce098204cc02f01321104065800d0f0607946b086590b3a38bc18e40998056018e439800d8132027409d80eb001a00bc031809b1ac219643068003016e14746448878816f3584329866d08de014c6d182790505026e04c809d001a00bc0318d610ca619b4237813b01d6145402985311b46029c27d81e70302031c009843880c7026409d80eb001a000c03188990a3a02dc0ae809b079e14046bb8024813704ec031800301d6026444c851d016e08ac01783a3013a2254009809b0196043c081858102ee07bc10084db09b209ca04dc09902760034031822b0006226404e80eb01360dd4121823e8137000c017886f0f4e09d418c80a706f6026c0f340b7813a0a0c13882890246054204cc13b01d60034001802f01c60264125814b0aee11cc133887d05fa02dc0724267800611bc64e864f0cb2316c306826710ee21a4702831704f3079c053426788de32743278c5b0006348c43184a30f35092e07185691aba038c121c123036d026607580e30276090c0b880990825090e09d80eb04ce147c12180e306ea06e40db81910496031c08c843704a609dc263850c84cf03ac071841504ce0dd46ae42678276105407580e304ce103c04c817084cf04ec121c00308e608ae2b4824283bf08ac12981df0026143209dc373027632da0e6ce65031904ee07580e3013a0dcc61e810b021a031a075c00d000600bc075813b0ec210bc6b0864d0bc6073417b84411b8608dc0658515053607cc15241cd805e000c09d8761085e00346b086590c1a32242c6413b81d604ec1ba802f03820b7472f823100521bf4031843101b104ee17d80eb801a000c075875b00061d8416d80ff0afa1632075c003005e03ac437836106ee1e9a075c02f1c42) (q (ReplayFast.packedGroup 6 0x28e0958088814302f4044409f886e022204bc10d0111025608c80888127048c0444091821e0222047c10b0111023608e808880fb047c044407b8242022203cc113011101d608a808880e701d4044407183ce0222036c0730111019e070808880c3038c044405f81b60222029c1110111013e06e80888097041c044404582120222020c05d00d900fe22f80fe805b01ec122402b92f6000c43440278fd6000c3cd401d815225aa00cc59711ad00461a482c48013000c004800b002222f42d0814d11ce355400640118012002c2d0800d0006002c00488e7004e00b40a28d271956235a004c02d0016000c0088801001a002465582f50185002623e800310021cc400581bd12be005c0a1807d049210241ac82f5063e156c0cf80cb01a20a4c2b58009003e02240f181250659004600680190006004400e8c6b0a8a05e4326865301960224077866d0cf2011200ec011001606f400c80030fd60dac0158089003a22ea015c02f085e169c06c8437059d0046016800b037a05fc6558011056e19ac1604011805a370c28a837108e200640bf800318d615140b981790ca6032c044866d0022256421b802f085e014c6d1803f014d00660bf8019005a000c17f800d0ffa33340b9836b12b632ac0274019808200ac00c805f02a6012c017405f805a010400c842308e2122432785dd0056000c006805f11ae32ac03c405f879e000c0e380b88083002c020804d0006239c06b817f005a200438085bf001a32ac2ee862912bd010628e800311ce0dac0de803582a208c2016c00b005a00d40208611005d0106016803506da000c0618800806b01840168003006a029c3da848d028a168201ac1bd006a00b40208061000600bc6f987b50ca2017c47e8d211179017e0ed817b06d10106014801f0452025201fc0bd03ce04aa01ac061037e019c04482c70cb2167421a800300e20f3c0168029007e0034046828f01f2027c09e80a3117a01041c6802f00be00d2046c00d00c2022421a81bf019e0334017808d006a0e342d08041808219fa01ac061058e194447e864f006a0ad2046c00300f322f405185a0806b082c1e780030dea1bc40ed803515ee168416880030722071415580790ae217cc194816305d900d6168803503aa0e5c2e381c50ada0aac03cc167027d019e0448435000611c401680a700ce1ed2038c06102a6000c6b3865111fa193c01687b51a4222f4006855500e2029c0ed8153005e0afc2d04071855e00ba025c51d082d00b600181fd005a012c0a38003199a1f82025c003005a09141ac800d028e33fc00c80710a2a25f40448521037a1f8463585450ca60a4c33680e712f610dc0ad8b07009600ba038c003001a1c3c38884710346034421a82c70bca383430c87450c7a1934329809f01420d641b582451a2e05a40b285e30cda15c40fd8cff0ba6177c28a81610a622c6c725829a8033108c28e80d7003101be0948088809710bc0d181bd01b2048400f81e103ce01ac05340459a12057c0d1818b1336171414c81a4808304e413f400d801a000c12685ab13b201044b088030286340a020c00d00062764238802f19d21934077824d0b5610bc02080451306012c1ac83710c3201e406580d10b5e022421b8df680970034001802f008a260c4ec842f08e209342d58c65134620bc4014045801a000c4ec842f049a053c2d54041801a000c4e6800d000627642388ce90c9e31344eb8343074a200a006c8a1111605ac006888a806f08d41a080a6805b207c00188c8804f02e40018790802708b40094023853a0a2414b8204802b0054017401f8046009c00f807100b1009e0118059004e00b401b806f008202340d880f30112023c00f4027804e00de0258044804f007c01b806f00820234016812d01e6022412780230576130c355801f004e0b9c047c12306010236022801f1afe01bc016803f02160c02037c01f01fa007c044806f00460162022c02300b200b400f8045007d01be09181f0805b008c0168059082a007c0e9806f09f6023c12b85e10cd20234172810f035e0a5c298408f8082023c011801f00b200bc016810f01a5023e02080f3005e007c0448023011e0162037c041011a008c00f802500b201bc047803e80df01bc15482b3007e043c29282d505260a442b482cc80df00fc078810f01220ea430d858b012606cc0f4821700dd024e1d4861b0b1638fc01bc20b006d02460d782e305ca1494149827b0ad20622047c12301ed023600f8223006d012e011809300b1010600f803f003e008c02c812303c1008e016801f0096045c08d804105d60974011404b8082007c2f58045004a09542958310808b048c04b4041808a13142f5839f0736001c1f0833d005e0b9c1a883b506a900b601f801f803e00b4020804587da3992020c01f005a0c2c022402d805a007c05b804100960c22016c01f016e00b402580e507ce0ce4047808d0122159c26640e58096398c00f40b782da007c18181f6805b00bc025808901ea007c01681048097009405b804a81730c743da40b7804a02e400f81190606008a022c105005d007e07280b7004a007c2818103086e16bc30e80e5004a140c00585ab0a0a0404022888b049a16ac0978d0302720c82081c0e5004a141428182cb083102de0728253004a007c094830f016d040607280eb8bd60982072c0e504ee) (ReplayFast.packedGroup 6 0x3400080050a02009400f80070012031c12f800300b2015c0d0828b040a15a4143823e8007000400180090a0200941c684c502b201fc00b40098002109c0174005801600042808025000a004c27780150012024c04b8170801300bc003804301a603da002c0010a02009401784c7000e010c002808b037a02ac01c80f6800b000c0008011003200141ac80d70aa210aa002c00b000e001404580cf005e04e40ab80d10156002401c800e8033052400040118002169c0314009800201ac1a64005898e005a001c001000a030c026842908da000c0048019105e032a004c515001a000400d804c80070004001851500120132001c0030002013400685a7008d002600d800c800700040268d670c9e316c32680ef08da030c0668c3308b235340064001801a000c0de80008007002401080111b9a1964306802707d605bc01180030039009e0048e5b00410006003800b005201c4053800103b1002e05d800b086a009c06c400b804210b400580270171000600080d4804f000405b4023800200aa010c00105f9007e0008dae802f00046a74015800235da009c0010a19004600082ce801300040134007839a0006000800700d200ba003c00700021c0c02d40078012001c0088133002e05d2008c007002202fc0ed8009026a0552004c0010176001c008802904d600ca001ccef0005001e009801103e200a40048083010a064c0ce82590022004c0038001002a03a401487031ae200ca00ac0810013000400380130022010c1e782b503e200c400485910b9600a402182b50e06082c0e1825b044608a40564007800e00bc0098011008603da003c015002600040038703044e017420a80b500ee00b400f859901f6078c14b8034803f003430486531ac20dfc026401581520002009c0bb0001004600080fd000f016c000c01f000e027c0088013002a032403a800106ce084418d40018026001c017801f0022027c00a80c900ea0f841f480f707ca082c1e7802108ba005c1688209000207c2010c1cf0aae001c0368073032a037a009c011000e00bc05384db030e01ec1a54011800e027c01784150042029c26d80110086061c048807b04b206cc0cd828d00260cc2010c0070042005603d8014804300a400fc01f000e010c049807d0139007e003807d003d004e2b480b105b1004600685030a6a199c338862d192a358417f83a30a3a0ffc22780a4800f001c01780a10026001c008802f004201c41a7801f0df6011411380228043029c26d8214802700bc00880070026029c26d80a10429004e05e8070800f001c02c8007002200bc046809a800f0f1c0088007008a1032003c007002613142f58011078e019c67b835300e2029c1968040802b007c038401380a6001c044804f00260e7c02482eb00a60f1c03380210021004e02980890022125424b84c904d20c1403880a70ade0102003c011011e001c264801f1c120f1c03380130021001e02980150022023c70483c700ce0e7c00380490043072400940158022023c70483c700ce13141a985eb002701c4053832d010d00460298367002600440518c9f0bd60312008c05306ce004c00881ad0ace0052008c053002600bc008803f012a0bbc1cf401587be0252008c0530026001c01e804907320044130827700a200da009c053002a09dc0a080790ad60d9c01080651aba32b4009402180f2014c01783f3002a09dc04c8367187a02bc0258036802b01e4029805507e618541b3817d002a00ec01081b880ab11841ad823c80430154025805f031e008200ac36705ee014c0a083f300de01842b586fb0afe00b400a4037812a155c0598037047a099411040b38bd600da01fc095013209dc2638363007e15aa04cc4ef01820262050c42f083e0bfa03cc56906b9014e050805300f200a2029c053003d01e60508079003d02ae123808a812b03ac1f9406780ce1032000c0011b0a1642023c8fb0005010e2f5804701560254049823b008502ae05d8046806709fc019408b84a202ac00e404384c21314021407791f6101c6d24047808e01da019c033003901de2f5803304a20072020c04103c1011e2f58047048d010e1d08043011501d6130816d03ee01d46568076815b02cc1058233015a01c41368263004a03b4292826e81af0dcc00140d5804e0c8c16740d380f600a2058c21b07660b32004c00901610006004800081a3002444e40cf80121e9a066c00910c9032e004879c8187002441140c1898a0a7a05ec18d001902e63e580d880d310cc05d80d880b702ec014404d80122222013c0091105007600482848033370c001c027017a02e400e802f009a10bc6f9800d00b601a406086530cda1964306864d01de030c00182a1017607fc05480b50031030e06a83690452076c1128da306fe0a541094069801a016c017802700ba01a400140c1804e013405e802f014e01ac6f9842f09b6194467088fd0772030202dc05b017a01340b78026816b0dd472f8407036d000e05a887b0006267a007c00f014d02d605e804d004e30d432c860d0172007400f80b5005201c4053839506460e0400c40b5817200740de8027186a19442eb801f054a07cc017800f014e0c8c05a400f80e2003a05ec00910e502e6013804d0632003472a8dcc816f03c421e40a981e210ea044c1270111))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20371 : (runProg 6 (evenMask 217) (s20371,get4 s20371 0) p20371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z6237 := (m.poolC false [15, 18] [40] 0 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [18, 30] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [18, 54] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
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
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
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
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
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
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  intro h16 h23 h24 h30 h56 h64 h78 h87 h92 h108 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u111 := (R u108 (R u107 Z2227 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u124 (R u108 (R u107 Z2271 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2274 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2276 107) 108) 124)
  have u76 := (R u124 (R u108 (R u107 Z2278 107) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u122 := (R u128 (R u124 (R u108 Z3090 108) 124) 128)
  have u116 := (R u128 (R u124 (R u108 Z3095 108) 124) 128)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have good : Claims4 f s20371 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5016 u76 76) u96 96) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z982,(R Z6765 u16 16),Z982,Z982⟩,⟨Z2018,(R (R Z7737 u30 30) u92 92),Z2018,Z2018⟩,Z3613⟩,⟨⟨Z194,(R (R (R Z5148 u78 78) u96 96) u100 100),Z194,Z194⟩,⟨Z1145,(R Z6962 u30 30),Z1145,Z1145⟩,(R u45 (R u43 Z2383 43) 45),Z3873⟩,⟨⟨Z381,(R Z5321 u106 106),Z381,Z381⟩,⟨Z1367,(R Z7304 u16 16),Z1367,Z1367⟩,(R u56 Z2748 56),(R Z4332 u96 96)⟩,⟨⟨(R u45 Z625 45),(R (R Z5667 u96 96) u112 112),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z7406 u116 116),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,Z3337,(R Z4853 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5062 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1014 u24 24),(R Z6788 u116 116),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z2056,(R (R Z7787 u30 30) u116 116),Z2056,Z2056⟩,Z3665⟩,⟨⟨Z258,(R (R (R Z5185 u78 78) u112 112) u126 126),Z258,Z258⟩,⟨(R (R Z1248 u87 87) u96 96),(R Z7098 u30 30),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,(R u113 Z2512 113),(R Z4080 u76 76)⟩,⟨⟨Z398,Z5435,Z398,Z398⟩,⟨Z1427,(R Z7324 u16 16),Z1427,Z1427⟩,(R u127 Z2830 127),(R Z4536 u112 112)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5712 u96 96) u112 112),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1782 u106 106),(R Z7492 u30 30),(R Z1782 u106 106),(R Z1782 u106 106)⟩,Z3410,(R (R Z4913 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5086 u78 78) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1078,(R (R Z6839 u30 30) u92 92),Z1078,Z1078⟩,(R u45 (R u43 Z2115 43) 45),Z3716⟩,⟨⟨(R Z294 u78 78),Z5239,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1292,(R (R Z7179 u16 16) u30 30),Z1292,Z1292⟩,(R u49 Z2530 49),(R Z4142 u78 78)⟩,⟨⟨Z470,(R (R Z5497 u106 106) u126 126),Z470,Z470⟩,⟨Z1506,(R (R Z7344 u16 16) u30 30),Z1506,Z1506⟩,Z2965,(R (R Z4675 u106 106) u112 112)⟩,⟨⟨(R (R (R (R Z829 u76 76) u78 78) u96 96) u112 112),(R (R Z5754 u96 96) u100 100),(R (R (R (R Z829 u76 76) u78 78) u96 96) u112 112),(R (R (R (R Z829 u76 76) u78 78) u96 96) u112 112)⟩,⟨(R u45 Z1904 45),(R Z7598 u30 30),(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z3464,(R Z4941 u76 76)⟩⟩,⟨⟨⟨Z149,(R (R Z5125 u78 78) u126 126),Z149,Z149⟩,⟨Z1126,(R Z6892 u30 30),Z1126,Z1126⟩,(R u109 Z2317 109),Z3794⟩,⟨⟨Z333,(R (R Z5268 u96 96) u100 100),Z333,Z333⟩,⟨Z1322,(R (R Z7248 u30 30) u92 92),Z1322,Z1322⟩,(R u49 Z2688 49),(R (R Z4170 u78 78) u112 112)⟩,⟨⟨(R u43 Z521 43),(R (R Z5615 u96 96) u126 126),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u23 Z1577 23),(R (R Z7366 u16 16) u30 30),(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R (R Z3182 u30 30) u64 64),(R (R Z4763 u78 78) u112 112)⟩,⟨⟨Z923,(R (R Z5830 u112 112) u126 126),Z923,Z923⟩,⟨Z1981,(R (R Z7656 u24 24) u30 30),Z1981,Z1981⟩,Z3528,(R (R Z4992 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5030 u76 76) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z988 u87 87),(R (R Z6769 u16 16) u92 92),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2038,(R Z7770 u30 30),Z2038,Z2038⟩,Z3617⟩,⟨⟨(R u1 Z206 1),(R (R (R Z5152 u78 78) u96 96) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 Z1160 23),(R (R Z7004 u30 30) u116 116),(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R (R Z2457 u16 16) u44 44),Z3877⟩,⟨⟨Z385,(R Z5353 u96 96),Z385,Z385⟩,⟨(R (R (R Z1409 u75 75) u92 92) u123 123),(R Z7309 u16 16),(R (R (R Z1409 u75 75) u92 92) u123 123),(R (R (R Z1409 u75 75) u92 92) u123 123)⟩,Z2770,(R Z4431 u96 96)⟩,⟨⟨(R u45 Z633 45),(R (R Z5678 u100 100) u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7429 u24 24) u116 116),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z3357,(R (R Z4866 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5067 u78 78) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1027,Z6800,Z1027,Z1027⟩,⟨(R u56 Z2063 56),Z7797,(R u56 Z2063 56),(R u56 Z2063 56)⟩,Z3675⟩,⟨⟨Z267,Z5197,Z267,Z267⟩,⟨(R (R Z1253 u96 96) u120 120),(R Z7131 u92 92),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,(R u113 Z2517 113),(R (R Z4084 u76 76) u96 96)⟩,⟨⟨Z402,(R Z5452 u126 126),Z402,Z402⟩,⟨(R Z1439 u60 60),(R Z7328 u16 16),(R Z1439 u60 60),(R Z1439 u60 60)⟩,(R u56 Z2846 56),(R (R Z4565 u96 96) u106 106)⟩,⟨⟨(R Z748 u16 16),(R (R Z5720 u100 100) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1802 43),(R Z7513 u30 30),(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z3432,(R (R (R Z4919 u76 76) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5092 u78 78) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1093,(R Z6849 u30 30),Z1093,Z1093⟩,(R u43 Z2216 43),Z3735⟩,⟨⟨(R Z299 u78 78),(R Z5248 u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1302,(R (R Z7183 u16 16) u116 116),Z1302,Z1302⟩,(R u113 Z2558 113),(R (R Z4149 u78 78) u96 96)⟩,⟨⟨Z475,Z5590,Z475,Z475⟩,⟨Z1515,(R (R (R Z7353 u16 16) u30 30) u92 92),Z1515,Z1515⟩,(R Z2972 u60 60),(R (R Z4733 u76 76) u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5762 u96 96) u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1924 109),(R Z7602 u30 30),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z3489,(R Z4955 u76 76)⟩⟩,⟨⟨⟨Z159,(R Z5130 u78 78),Z159,Z159⟩,⟨Z1132,(R Z6919 u16 16),Z1132,Z1132⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3827⟩,⟨⟨(R Z347 u87 87),(R (R Z5275 u96 96) u126 126),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1339,(R (R Z7260 u30 30) u116 116),Z1339,Z1339⟩,(R u113 Z2708 113),(R (R Z4184 u78 78) u126 126)⟩,⟨⟨(R u43 Z530 43),(R (R Z5645 u112 112) u126 126),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1584,(R Z7377 u16 16),Z1584,Z1584⟩,(R u128 (R u127 Z3246 127) 128),Z4772⟩,⟨⟨Z930,(R (R Z6247 u16 16) u24 24),Z930,Z930⟩,⟨Z1985,(R Z7669 u24 24),Z1985,Z1985⟩,Z3553,(R (R Z5000 u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5037 u76 76) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z993,(R (R Z6774 u16 16) u116 116),Z993,Z993⟩,⟨(R (R Z2047 u99 99) u111 111),(R (R Z7774 u30 30) u122 122),(R (R Z2047 u99 99) u111 111),(R (R Z2047 u99 99) u111 111)⟩,Z3632⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5163 u78 78) u100 100) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1164 23),(R Z7054 u16 16),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u49 Z2496 49),Z3930⟩,⟨⟨Z390,(R Z5368 u112 112),Z390,Z390⟩,⟨Z1414,(R Z7314 u16 16),Z1414,Z1414⟩,(R (R Z2784 u120 120) u126 126),(R Z4475 u96 96)⟩,⟨⟨(R u109 Z659 109),(R Z5691 u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1746,(R (R Z7444 u30 30) u92 92),Z1746,Z1746⟩,Z3375,(R (R Z4904 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5075 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1039 u92 92) u116 116),Z6812,(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,Z2067,Z3683⟩,⟨⟨Z272,Z5211,Z272,Z272⟩,⟨Z1275,(R (R Z7140 u30 30) u116 116),Z1275,Z1275⟩,Z2522,(R (R Z4101 u76 76) u112 112)⟩,⟨⟨Z429,(R Z5462 u126 126),Z429,Z429⟩,⟨(R Z1488 u30 30),(R (R (R Z7334 u16 16) u24 24) u30 30),(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z4570 u96 96) u112 112)⟩,⟨⟨(R (R Z772 u75 75) u111 111),(R Z5727 u112 112),(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,⟨Z1850,(R Z7532 u30 30),Z1850,Z1850⟩,Z3451,(R Z4925 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5115 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1102,Z6856,Z1102,Z1102⟩,(R u45 Z2300 45),Z3760⟩,⟨⟨(R u23 Z308 23),(R Z5252 u106 106),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1307,(R Z7192 u92 92),Z1307,Z1307⟩,(R u49 Z2579 49),(R (R Z4156 u78 78) u100 100)⟩,⟨⟨Z484,(R Z5602 u106 106),Z484,Z484⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z7357 u16 16) u92 92) u116 116),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,(R u45 Z3115 45),(R (R Z4741 u76 76) u96 96)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5769 u96 96) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1955,(R (R Z7646 u24 24) u92 92),Z1955,Z1955⟩,Z3498,(R Z4979 u76 76)⟩⟩,⟨⟨⟨Z165,(R (R Z5136 u78 78) u126 126),Z165,Z165⟩,⟨Z1136,(R (R Z6923 u16 16) u30 30),Z1136,Z1136⟩,(R u45 Z2333 45),Z3831⟩,⟨⟨Z353,(R (R Z5298 u106 106) u112 112),Z353,Z353⟩,⟨(R (R Z1355 u92 92) u122 122),(R Z7293 u16 16),(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,(R u113 Z2718 113),(R Z4213 u96 96)⟩,⟨⟨Z579,Z5656,Z579,Z579⟩,⟨(R u127 Z1611 127),(R Z7384 u16 16),(R u127 Z1611 127),(R u127 Z1611 127)⟩,Z3319,Z4784⟩,⟨⟨Z934,(R Z6722 u30 30),Z934,Z934⟩,⟨Z1991,(R (R Z7688 u30 30) u92 92),Z1991,Z1991⟩,Z3581,(R Z5005 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5057 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1003,(R Z6783 u92 92),Z1003,Z1003⟩,⟨Z2051,(R Z7779 u30 30),Z2051,Z2051⟩,Z3639⟩,⟨⟨(R u65 Z239 65),(R (R Z5173 u78 78) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1168 23),(R (R Z7059 u16 16) u30 30),(R u23 Z1168 23),(R u23 Z1168 23)⟩,(R u113 Z2508 113),(R Z4056 u76 76)⟩,⟨⟨Z394,(R (R Z5376 u96 96) u106 106),Z394,Z394⟩,⟨Z1419,(R (R Z7320 u16 16) u24 24),Z1419,Z1419⟩,(R u56 Z2793 56),(R Z4520 u100 100)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z5708 u96 96) u100 100),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1776,(R (R Z7456 u30 30) u116 116),Z1776,Z1776⟩,Z3395,(R (R Z4909 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5079 u78 78) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1044 23),(R Z6823 u24 24),(R u23 Z1044 23),(R u23 Z1044 23)⟩,(R (R (R Z2096 u100 100) u112 112) u120 120),Z3708⟩,⟨⟨Z285,Z5235,Z285,Z285⟩,⟨Z1281,(R Z7175 u16 16),Z1281,Z1281⟩,(R u49 Z2526 49),(R (R Z4116 u76 76) u126 126)⟩,⟨⟨Z459,(R (R Z5467 u96 96) u106 106),Z459,Z459⟩,⟨Z1493,(R (R (R Z7338 u16 16) u24 24) u116 116),Z1493,Z1493⟩,(R u113 Z2937 113),(R Z4652 u106 106)⟩,⟨⟨(R (R Z776 u75 75) u111 111),(R Z5736 u126 126),(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,⟨(R Z1862 u44 44),(R (R Z7569 u24 24) u30 30),(R Z1862 u44 44),(R Z1862 u44 44)⟩,Z3456,(R (R Z4932 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5119 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1122,(R Z6869 u116 116),Z1122,Z1122⟩,(R u45 Z2311 45),Z3764⟩,⟨⟨Z322,(R Z5259 u100 100),Z322,Z322⟩,⟨Z1315,(R Z7232 u24 24),Z1315,Z1315⟩,(R u56 Z2640 56),(R (R Z4166 u78 78) u106 106)⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z5609 u96 96),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1572,(R (R Z7362 u16 16) u30 30),Z1572,Z1572⟩,(R u109 Z3150 109),(R Z4755 u78 78)⟩,⟨⟨Z907,(R (R (R Z5781 u96 96) u112 112) u126 126),Z907,Z907⟩,⟨Z1967,(R (R Z7652 u24 24) u30 30),Z1967,Z1967⟩,Z3514,(R (R Z4985 u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5141 u78 78),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1140,(R (R Z6930 u16 16) u122 122),Z1140,Z1140⟩,(R u45 Z2337 45),Z3854⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5317 u96 96),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1361,(R (R Z7298 u16 16) u30 30),Z1361,Z1361⟩,(R u113 Z2726 113),Z4228⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z5663 u96 96) u100 100),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R Z7393 u16 16) u122 122),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,Z3324,Z4838⟩,⟨⟨(R u23 Z954 23),Z6742,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1995,(R Z7702 u30 30),Z1995,Z1995⟩,Z3589,(R (R (R Z5012 u76 76) u96 96) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5019 u76 76) u96 96) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z983 u87 87),(R Z6766 u16 16),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2020,(R (R Z7738 u30 30) u92 92),Z2020,Z2020⟩,Z3614⟩,⟨⟨(R u1 Z195 1),(R (R Z5149 u78 78) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1146,(R (R Z6973 u24 24) u30 30),Z1146,Z1146⟩,(R u45 (R u43 Z2393 43) 45),Z3874⟩,⟨⟨Z382,(R Z5322 u112 112),Z382,Z382⟩,⟨Z1385,(R (R Z7305 u16 16) u122 122),Z1385,Z1385⟩,(R u56 Z2749 56),(R Z4362 u126 126)⟩,⟨⟨(R u45 Z627 45),(R (R Z5670 u96 96) u126 126),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R Z7414 u30 30),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,Z3351,(R (R Z4859 u96 96) u100 100)⟩⟩,⟨⟨⟨Z35,(R (R Z5063 u78 78) u96 96),Z35,Z35⟩,⟨Z1016,(R Z6794 u24 24),Z1016,Z1016⟩,⟨(R u56 Z2057 56),(R (R Z7788 u30 30) u116 116),(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z3668⟩,⟨⟨Z261,Z5193,Z261,Z261⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R Z7109 u24 24) u30 30),(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,(R u113 Z2513 113),(R (R Z4081 u76 76) u96 96)⟩,⟨⟨Z399,(R Z5444 u96 96),Z399,Z399⟩,⟨Z1430,(R Z7325 u16 16),Z1430,Z1430⟩,(R (R Z2836 u87 87) u120 120),(R Z4548 u126 126)⟩,⟨⟨Z724,(R (R Z5715 u96 96) u126 126),Z724,Z724⟩,⟨(R u43 Z1789 43),(R (R Z7502 u24 24) u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z3412,(R (R Z4914 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5089 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1089 u87 87),(R Z6842 u92 92),(R Z1089 u87 87),(R Z1089 u87 87)⟩,Z2175,Z3719⟩,⟨⟨Z296,(R Z5241 u106 106),Z296,Z296⟩,⟨Z1293,(R Z7180 u16 16),Z1293,Z1293⟩,(R u49 Z2532 49),(R Z4144 u78 78)⟩,⟨⟨Z471,(R (R Z5501 u112 112) u126 126),Z471,Z471⟩,⟨Z1507,(R Z7346 u16 16),Z1507,Z1507⟩,(R Z2968 u60 60),(R (R Z4676 u106 106) u112 112)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5755 u96 96) u100 100) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 Z1905 45),(R Z7599 u30 30),(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z3465,(R (R Z4942 u76 76) u96 96)⟩⟩,⟨⟨⟨Z150,(R Z5127 u78 78),Z150,Z150⟩,⟨Z1127,(R Z6901 u16 16),Z1127,Z1127⟩,(R u109 Z2325 109),Z3799⟩,⟨⟨Z335,(R Z5269 u96 96),Z335,Z335⟩,⟨Z1323,(R Z7249 u92 92),Z1323,Z1323⟩,(R u49 Z2693 49),(R (R Z4171 u78 78) u112 112)⟩,⟨⟨(R u43 Z522 43),(R Z5626 u106 106),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1578,(R (R Z7367 u16 16) u30 30),Z1578,Z1578⟩,(R (R Z3184 u30 30) u64 64),(R (R Z4766 u78 78) u126 126)⟩,⟨⟨Z924,(R (R Z5838 u106 106) u112 112),Z924,Z924⟩,⟨Z1982,(R (R Z7657 u24 24) u30 30),Z1982,Z1982⟩,Z3536,(R (R Z4993 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5031 u76 76) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,(R (R Z6770 u16 16) u30 30),Z989,Z989⟩,⟨(R (R Z2043 u99 99) u111 111),(R (R Z7771 u30 30) u116 116),(R (R Z2043 u99 99) u111 111),(R (R Z2043 u99 99) u111 111)⟩,Z3618⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5155 u78 78) u96 96) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1161 23),(R Z7005 u30 30),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3878⟩,⟨⟨Z387,(R Z5357 u106 106),Z387,Z387⟩,⟨(R (R (R Z1410 u75 75) u92 92) u123 123),(R (R Z7310 u16 16) u92 92),(R (R (R Z1410 u75 75) u92 92) u123 123),(R (R (R Z1410 u75 75) u92 92) u123 123)⟩,Z2779,Z4469⟩,⟨⟨(R u45 Z634 45),(R Z5681 u106 106),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7434 u92 92),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z3359,(R Z4868 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5068 u78 78) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1036 u92 92),(R Z6801 u116 116),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2064,(R Z7798 u116 116),Z2064,Z2064⟩,Z3677⟩,⟨⟨Z268,(R Z5198 u96 96),Z268,Z268⟩,⟨Z1254,(R Z7137 u30 30),Z1254,Z1254⟩,(R u113 Z2518 113),(R Z4096 u76 76)⟩,⟨⟨Z403,(R Z5454 u96 96),Z403,Z403⟩,⟨Z1466,(R (R Z7330 u16 16) u122 122),Z1466,Z1466⟩,(R u56 Z2852 56),(R (R Z4566 u96 96) u106 106)⟩,⟨⟨(R Z749 u16 16),(R (R Z5723 u100 100) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1804 43),(R (R Z7522 u30 30) u92 92),(R u43 Z1804 43),(R u43 Z1804 43)⟩,Z3433,(R Z4921 u76 76)⟩⟩,⟨⟨⟨Z87,(R (R Z5093 u78 78) u100 100),Z87,Z87⟩,⟨(R Z1094 u87 87),(R Z6850 u30 30),(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R u43 Z2223 43),Z3756⟩,⟨⟨Z300,(R Z5249 u100 100),Z300,Z300⟩,⟨Z1304,(R Z7184 u16 16),Z1304,Z1304⟩,(R (R Z2574 u116 116) u122 122),(R (R Z4150 u78 78) u96 96)⟩,⟨⟨Z477,(R Z5592 u106 106),Z477,Z477⟩,⟨Z1516,(R (R Z7354 u16 16) u92 92),Z1516,Z1516⟩,(R u43 Z3019 43),(R Z4734 u76 76)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5763 u96 96) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1925 109),(R (R Z7634 u24 24) u30 30),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z3491,(R (R Z4956 u76 76) u96 96)⟩⟩,⟨⟨⟨Z161,(R Z5131 u78 78),Z161,Z161⟩,⟨Z1133,(R (R Z6920 u16 16) u24 24),Z1133,Z1133⟩,(R u45 Z2330 45),Z3828⟩,⟨⟨(R Z349 u87 87),(R (R Z5280 u100 100) u112 112),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1341,(R Z7261 u30 30),Z1341,Z1341⟩,(R u113 Z2712 113),Z4206⟩,⟨⟨(R u43 Z531 43),(R Z5653 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u23 Z1586 23),(R (R Z7378 u16 16) u116 116),(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u127 (R (R Z3263 u111 111) u123 123) 127),Z4773⟩,⟨⟨Z931,Z6371,Z931,Z931⟩,⟨Z1986,(R (R Z7676 u24 24) u122 122),Z1986,Z1986⟩,Z3555,(R (R Z5002 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5042 u76 76) u106 106) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z997,(R (R Z6777 u16 16) u122 122),Z997,Z997⟩,⟨(R (R Z2048 u99 99) u111 111),(R Z7776 u30 30),(R (R Z2048 u99 99) u111 111),(R (R Z2048 u99 99) u111 111)⟩,Z3633⟩,⟨⟨(R u65 Z232 65),(R (R Z5166 u78 78) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1165 23),(R Z7055 u16 16),(R u23 Z1165 23),(R u23 Z1165 23)⟩,(R u49 Z2505 49),(R Z3980 u78 78)⟩,⟨⟨Z391,(R Z5371 u126 126),Z391,Z391⟩,⟨Z1415,(R (R Z7315 u16 16) u116 116),Z1415,Z1415⟩,(R (R Z2786 u120 120) u126 126),(R Z4513 u96 96)⟩,⟨⟨(R u109 Z660 109),(R (R Z5693 u106 106) u112 112),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1754,(R (R Z7448 u92 92) u116 116),Z1754,Z1754⟩,Z3378,(R (R Z4905 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5076 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1040 u92 92) u116 116),(R (R Z6819 u24 24) u92 92),(R (R Z1040 u92 92) u116 116),(R (R Z1040 u92 92) u116 116)⟩,(R u56 Z2068 56),Z3684⟩,⟨⟨Z273,(R Z5212 u96 96),Z273,Z273⟩,⟨Z1276,(R Z7141 u30 30),Z1276,Z1276⟩,(R u49 Z2523 49),(R (R Z4102 u76 76) u112 112)⟩,⟨⟨(R u65 Z437 65),(R (R Z5464 u96 96) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1489 u30 30),(R (R Z7335 u16 16) u24 24),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z4572 u96 96) u112 112)⟩,⟨⟨(R (R Z773 u75 75) u111 111),(R Z5730 u126 126),(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,⟨Z1853,(R Z7533 u30 30),Z1853,Z1853⟩,Z3452,(R Z4926 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5116 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1105,Z6857,Z1105,Z1105⟩,(R u45 Z2301 45),Z3761⟩,⟨⟨(R u23 Z310 23),(R Z5253 u112 112),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1309,(R Z7193 u30 30),Z1309,Z1309⟩,(R u113 Z2614 113),(R Z4160 u78 78)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z5603 u112 112),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R Z7358 u16 16) u92 92),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,(R u127 (R u109 Z3143 109) 127),(R (R Z4745 u76 76) u106 106)⟩,⟨⟨Z883,(R (R Z5772 u96 96) u126 126),Z883,Z883⟩,⟨Z1956,(R (R (R Z7647 u24 24) u92 92) u116 116),Z1956,Z1956⟩,Z3500,(R Z4980 u76 76)⟩⟩,⟨⟨⟨Z173,(R (R Z5138 u78 78) u96 96),Z173,Z173⟩,⟨Z1137,(R Z6925 u16 16),Z1137,Z1137⟩,(R u45 Z2334 45),Z3842⟩,⟨⟨Z354,(R (R Z5301 u106 106) u126 126),Z354,Z354⟩,⟨(R (R Z1357 u92 92) u122 122),(R Z7294 u16 16),(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,(R u113 Z2719 113),(R Z4214 u96 96)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z5657 u106 106),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u127 Z1614 127),(R (R Z7386 u16 16) u122 122),(R u127 Z1614 127),(R u127 Z1614 127)⟩,Z3320,(R Z4803 u96 96)⟩,⟨⟨Z936,Z6724,Z936,Z936⟩,⟨Z1992,(R (R Z7695 u92 92) u122 122),Z1992,Z1992⟩,Z3582,(R (R Z5006 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5058 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1004,(R Z6784 u30 30),Z1004,Z1004⟩,⟨(R u56 Z2052 56),(R (R Z7782 u30 30) u116 116),(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z3641⟩,⟨⟨Z244,(R (R Z5176 u78 78) u126 126),Z244,Z244⟩,⟨(R (R u23 Z1171 23) u24 24),(R Z7073 u30 30),(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,(R u113 Z2509 113),(R Z4076 u76 76)⟩,⟨⟨Z395,(R (R Z5377 u96 96) u112 112),Z395,Z395⟩,⟨Z1421,(R Z7321 u16 16),Z1421,Z1421⟩,(R u56 (R u23 Z2794 23) 56),Z4528⟩,⟨⟨(R Z693 u16 16),(R Z5709 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1778 u100 100) u106 106),(R Z7457 u30 30),(R (R Z1778 u100 100) u106 106),(R (R Z1778 u100 100) u106 106)⟩,Z3397,(R (R Z4910 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5080 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1056 23),(R (R Z6824 u24 24) u116 116),(R u23 Z1056 23),(R u23 Z1056 23)⟩,(R (R (R Z2100 u100 100) u112 112) u120 120),Z3710⟩,⟨⟨Z286,Z5236,Z286,Z286⟩,⟨Z1283,(R (R Z7176 u16 16) u24 24),Z1283,Z1283⟩,(R u49 Z2527 49),(R Z4122 u78 78)⟩,⟨⟨Z460,(R (R Z5468 u96 96) u112 112),Z460,Z460⟩,⟨Z1497,(R (R Z7339 u16 16) u24 24),Z1497,Z1497⟩,(R (R (R Z2942 u105 105) u122 122) u123 123),(R Z4656 u112 112)⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u96 96),(R (R Z5738 u106 106) u112 112),(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96)⟩,⟨(R Z1863 u44 44),(R Z7579 u30 30),(R Z1863 u44 44),(R Z1863 u44 44)⟩,Z3458,(R (R Z4935 u76 76) u126 126)⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),(R Z5120 u78 78),(R (R Z139 u75 75) u99 99),(R (R Z139 u75 75) u99 99)⟩,⟨Z1123,Z6870,Z1123,Z1123⟩,(R u45 Z2312 45),Z3765⟩,⟨⟨Z328,(R Z5262 u106 106),Z328,Z328⟩,⟨Z1316,(R (R Z7236 u24 24) u122 122),Z1316,Z1316⟩,(R u56 Z2647 56),(R (R Z4167 u78 78) u106 106)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z5610 u96 96),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1573,(R (R Z7363 u16 16) u30 30),Z1573,Z1573⟩,(R u109 Z3151 109),(R Z4756 u78 78)⟩,⟨⟨Z920,(R (R (R Z5802 u100 100) u106 106) u112 112),Z920,Z920⟩,⟨Z1972,(R (R Z7653 u24 24) u30 30),Z1972,Z1972⟩,Z3515,(R (R Z4986 u76 76) u112 112)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5142 u78 78) u106 106),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1142,(R Z6937 u30 30),Z1142,Z1142⟩,(R u45 Z2338 45),Z3861⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z5318 u100 100),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1362,(R Z7300 u16 16),Z1362,Z1362⟩,Z2734,(R Z4232 u106 106)⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z5664 u96 96),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R Z7399 u24 24),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,Z3325,(R Z4839 u96 96)⟩,⟨⟨Z960,(R Z6748 u16 16),Z960,Z960⟩,⟨Z1996,(R (R Z7703 u30 30) u122 122),Z1996,Z1996⟩,Z3591,(R (R Z5013 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5023 u76 76) u100 100) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z984 u87 87),(R (R Z6767 u16 16) u24 24),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2021,(R (R (R Z7739 u30 30) u92 92) u122 122),Z2021,Z2021⟩,Z3615⟩,⟨⟨(R u1 Z200 1),(R (R Z5150 u78 78) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1147,(R Z7001 u30 30),Z1147,Z1147⟩,(R u45 (R u43 Z2395 43) 45),Z3875⟩,⟨⟨Z383,(R Z5325 u126 126),Z383,Z383⟩,⟨Z1397,(R Z7307 u16 16),Z1397,Z1397⟩,(R u56 Z2750 56),(R Z4429 u96 96)⟩,⟨⟨(R u45 Z628 45),(R (R Z5674 u100 100) u106 106),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7424 u24 24) u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z3352,(R (R Z4862 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5064 u78 78) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1018,(R Z6796 u92 92),Z1018,Z1018⟩,⟨Z2060,(R Z7791 u30 30),Z2060,Z2060⟩,Z3670⟩,⟨⟨Z262,Z5195,Z262,Z262⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R Z7119 u30 30),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,(R u113 Z2515 113),(R (R Z4082 u76 76) u96 96)⟩,⟨⟨Z400,(R Z5448 u106 106),Z400,Z400⟩,⟨(R Z1435 u60 60),(R Z7326 u16 16),(R Z1435 u60 60),(R Z1435 u60 60)⟩,(R u56 Z2841 56),(R (R Z4556 u96 96) u100 100)⟩,⟨⟨(R Z746 u16 16),(R Z5718 u100 100),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u43 Z1792 43),(R (R Z7503 u24 24) u30 30),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z3417,(R (R (R Z4915 u76 76) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5090 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1090 u87 87),(R (R Z6843 u92 92) u116 116),(R Z1090 u87 87),(R Z1090 u87 87)⟩,(R Z2177 u44 44),Z3722⟩,⟨⟨(R Z297 u78 78),(R Z5242 u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1296,(R Z7181 u16 16),Z1296,Z1296⟩,(R u113 Z2554 113),(R Z4146 u78 78)⟩,⟨⟨Z472,Z5587,Z472,Z472⟩,⟨Z1513,(R Z7347 u16 16),Z1513,Z1513⟩,(R Z2970 u60 60),(R (R Z4688 u106 106) u126 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5756 u96 96) u100 100) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1913,(R (R Z7600 u30 30) u116 116),Z1913,Z1913⟩,Z3467,(R (R Z4947 u76 76) u112 112)⟩⟩,⟨⟨⟨Z156,(R (R Z5128 u78 78) u96 96),Z156,Z156⟩,⟨Z1128,(R Z6917 u16 16),Z1128,Z1128⟩,(R u109 Z2326 109),Z3823⟩,⟨⟨Z341,(R (R Z5271 u96 96) u106 106),Z341,Z341⟩,⟨Z1327,(R (R Z7255 u92 92) u122 122),Z1327,Z1327⟩,(R u49 Z2694 49),(R (R Z4172 u78 78) u112 112)⟩,⟨⟨(R u43 Z525 43),(R Z5632 u106 106),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u23 Z1580 23),(R (R (R Z7368 u16 16) u30 30) u122 122),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u128 (R u127 Z3239 127) 128),Z4769⟩,⟨⟨Z926,(R (R (R Z5855 u106 106) u112 112) u126 126),Z926,Z926⟩,⟨Z1983,(R (R (R Z7658 u24 24) u30 30) u122 122),Z1983,Z1983⟩,Z3540,(R (R Z4996 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5034 u76 76) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z991,(R Z6772 u16 16),Z991,Z991⟩,⟨(R (R Z2044 u99 99) u111 111),(R Z7772 u30 30),(R (R Z2044 u99 99) u111 111),(R (R Z2044 u99 99) u111 111)⟩,Z3619⟩,⟨⟨(R u65 Z225 65),(R (R Z5158 u78 78) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1162 23),(R Z7006 u30 30),(R u23 Z1162 23),(R u23 Z1162 23)⟩,(R (R Z2459 u16 16) u64 64),Z3879⟩,⟨⟨Z388,(R Z5363 u96 96),Z388,Z388⟩,⟨(R (R (R Z1411 u75 75) u92 92) u123 123),(R (R Z7311 u16 16) u30 30),(R (R (R Z1411 u75 75) u92 92) u123 123),(R (R (R Z1411 u75 75) u92 92) u123 123)⟩,(R (R Z2781 u120 120) u126 126),Z4471⟩,⟨⟨(R u45 Z638 45),(R Z5685 u126 126),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1731,(R Z7435 u30 30),Z1731,Z1731⟩,Z3372,(R (R Z4889 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5071 u78 78) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1037 u92 92) u116 116),(R Z6806 u24 24),(R (R Z1037 u92 92) u116 116),(R (R Z1037 u92 92) u116 116)⟩,⟨(R u56 Z2065 56),(R Z7803 u116 116),(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z3680⟩,⟨⟨Z270,(R Z5203 u112 112),Z270,Z270⟩,⟨Z1255,(R Z7138 u30 30),Z1255,Z1255⟩,(R u113 Z2519 113),(R (R Z4098 u76 76) u106 106)⟩,⟨⟨Z406,(R Z5458 u106 106),Z406,Z406⟩,⟨Z1477,(R (R Z7332 u16 16) u24 24),Z1477,Z1477⟩,(R (R u56 Z2861 56) u64 64),(R (R Z4567 u96 96) u106 106)⟩,⟨⟨Z753,Z5725,Z753,Z753⟩,⟨Z1841,(R (R Z7526 u92 92) u116 116),Z1841,Z1841⟩,Z3434,(R Z4922 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z5097 u78 78) u112 112),Z88,Z88⟩,⟨Z1095,(R (R Z6851 u30 30) u116 116),Z1095,Z1095⟩,(R (R u43 Z2225 43) u44 44),Z3758⟩,⟨⟨(R u23 Z303 23),Z5250,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1305,(R (R Z7186 u16 16) u122 122),Z1305,Z1305⟩,Z2575,(R (R Z4151 u78 78) u96 96)⟩,⟨⟨Z478,(R Z5593 u112 112),Z478,Z478⟩,⟨Z1518,(R (R Z7355 u16 16) u92 92),Z1518,Z1518⟩,Z3105,(R Z4739 u76 76)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5766 u96 96) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1939,(R (R (R Z7643 u24 24) u30 30) u92 92),Z1939,Z1939⟩,Z3495,(R (R Z4961 u76 76) u112 112)⟩⟩,⟨⟨⟨Z162,(R (R Z5132 u78 78) u106 106),Z162,Z162⟩,⟨Z1134,(R Z6921 u16 16),Z1134,Z1134⟩,(R u45 Z2331 45),Z3829⟩,⟨⟨(R Z350 u87 87),(R (R Z5283 u100 100) u126 126),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1350,(R (R Z7263 u30 30) u122 122),Z1350,Z1350⟩,(R u113 Z2713 113),Z4208⟩,⟨⟨(R u43 Z532 43),(R Z5654 u100 100),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u23 Z1589 23),(R Z7379 u16 16),(R u23 Z1589 23),(R u23 Z1589 23)⟩,Z3317,(R Z4774 u96 96)⟩,⟨⟨Z932,Z6391,Z932,Z932⟩,⟨Z1988,(R (R (R Z7680 u24 24) u116 116) u122 122),Z1988,Z1988⟩,Z3560,(R (R Z5003 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5045 u76 76) u106 106) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z998,Z6779,Z998,Z998⟩,⟨Z2049,(R (R Z7777 u30 30) u116 116),Z2049,Z2049⟩,Z3635⟩,⟨⟨(R u65 Z233 65),(R (R Z5167 u78 78) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1166 23),(R (R Z7056 u16 16) u24 24),(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R u113 Z2506 113),(R Z4012 u96 96)⟩,⟨⟨Z392,(R (R Z5373 u96 96) u100 100),Z392,Z392⟩,⟨Z1416,(R Z7316 u16 16),Z1416,Z1416⟩,Z2787,(R Z4515 u96 96)⟩,⟨⟨(R u109 Z663 109),(R (R Z5696 u106 106) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1755,(R (R Z7451 u92 92) u122 122),Z1755,Z1755⟩,Z3382,(R (R Z4906 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5077 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1041 u92 92) u116 116),(R (R Z6820 u24 24) u30 30),(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,(R u56 Z2069 56),Z3686⟩,⟨⟨Z276,(R Z5217 u112 112),Z276,Z276⟩,⟨Z1278,(R Z7173 u16 16),Z1278,Z1278⟩,(R u49 Z2524 49),(R (R Z4103 u76 76) u112 112)⟩,⟨⟨(R u65 Z440 65),(R Z5465 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1490 u30 30),(R (R Z7336 u16 16) u24 24),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z4582 u96 96) u126 126)⟩,⟨⟨(R Z774 u111 111),(R Z5732 u106 106),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1856,(R (R Z7534 u30 30) u116 116),Z1856,Z1856⟩,Z3454,(R (R Z4927 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5117 u78 78) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,(R Z6858 u116 116),Z1114,Z1114⟩,(R u45 Z2309 45),Z3762⟩,⟨⟨(R u23 Z317 23),(R Z5256 u126 126),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1310,(R Z7200 u122 122),Z1310,Z1310⟩,(R u56 Z2634 56),(R Z4164 u78 78)⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z5606 u126 126),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R (R Z1570 u78 78) u126 126),(R (R Z7359 u16 16) u92 92),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,(R u127 (R u109 Z3145 109) 127),(R (R Z4746 u76 76) u112 112)⟩,⟨⟨Z904,(R (R (R Z5774 u96 96) u106 106) u112 112),Z904,Z904⟩,⟨Z1962,(R (R Z7648 u24 24) u92 92),Z1962,Z1962⟩,Z3501,(R (R Z4981 u76 76) u96 96)⟩⟩,⟨⟨⟨Z179,(R (R Z5139 u78 78) u100 100),Z179,Z179⟩,⟨Z1138,(R Z6926 u16 16),Z1138,Z1138⟩,(R u45 Z2335 45),Z3847⟩,⟨⟨Z360,(R (R Z5305 u112 112) u126 126),Z360,Z360⟩,⟨(R (R Z1359 u92 92) u122 122),(R (R Z7295 u16 16) u24 24),(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,(R u113 Z2720 113),(R Z4215 u96 96)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z5658 u112 112),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u127 Z1617 127),(R (R Z7388 u16 16) u116 116),(R u127 Z1617 127),(R u127 Z1617 127)⟩,Z3321,(R Z4828 u96 96)⟩,⟨⟨(R u23 Z941 23),Z6725,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1993,(R Z7697 u30 30),Z1993,Z1993⟩,Z3583,(R (R Z5007 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5060 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1005,Z6786,Z1005,Z1005⟩,⟨Z2054,(R Z7783 u30 30),Z2054,Z2054⟩,Z3653⟩,⟨⟨Z247,(R (R (R Z5178 u78 78) u106 106) u112 112),Z247,Z247⟩,⟨(R (R u23 Z1172 23) u24 24),Z7076,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,(R u113 Z2510 113),(R Z4077 u76 76)⟩,⟨⟨Z396,(R (R Z5380 u96 96) u126 126),Z396,Z396⟩,⟨Z1424,(R (R Z7322 u16 16) u92 92),Z1424,Z1424⟩,(R u56 (R u23 Z2797 23) 56),(R Z4530 u106 106)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5710 u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1780 u100 100),(R Z7458 u30 30),(R Z1780 u100 100),(R Z1780 u100 100)⟩,Z3399,(R (R (R Z4911 u76 76) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5082 u78 78) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1057 23),(R Z6825 u24 24),(R u23 Z1057 23),(R u23 Z1057 23)⟩,(R (R (R Z2101 u100 100) u112 112) u120 120),Z3712⟩,⟨⟨Z289,(R Z5237 u96 96),Z289,Z289⟩,⟨Z1284,(R Z7177 u16 16),Z1284,Z1284⟩,(R u49 Z2528 49),(R Z4124 u78 78)⟩,⟨⟨Z463,(R (R Z5471 u96 96) u126 126),Z463,Z463⟩,⟨Z1498,(R (R Z7340 u16 16) u24 24),Z1498,Z1498⟩,Z2952,(R Z4668 u126 126)⟩,⟨⟨(R (R (R (R Z826 u76 76) u78 78) u96 96) u112 112),(R (R Z5741 u106 106) u126 126),(R (R (R (R Z826 u76 76) u78 78) u96 96) u112 112),(R (R (R (R Z826 u76 76) u78 78) u96 96) u112 112)⟩,⟨Z1890,(R (R Z7588 u30 30) u92 92),Z1890,Z1890⟩,Z3460,(R Z4937 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z5121 u78 78) u106 106),Z141,Z141⟩,⟨Z1124,Z6871,Z1124,Z1124⟩,(R u109 Z2315 109),Z3769⟩,⟨⟨Z330,(R Z5263 u112 112),Z330,Z330⟩,⟨Z1317,(R Z7238 u92 92),Z1317,Z1317⟩,(R Z2652 u60 60),(R (R Z4168 u78 78) u106 106)⟩,⟨⟨(R u43 Z516 43),(R (R Z5611 u96 96) u106 106),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u23 Z1574 23),(R (R Z7364 u16 16) u30 30),(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R (R Z3180 u30 30) u64 64),(R Z4757 u78 78)⟩,⟨⟨Z921,(R (R Z5823 u106 106) u112 112),Z921,Z921⟩,⟨Z1973,(R (R Z7654 u24 24) u30 30),Z1973,Z1973⟩,Z3517,(R (R Z4989 u76 76) u126 126)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z5143 u78 78) u112 112),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1143,Z6939,Z1143,Z1143⟩,(R u45 Z2339 45),Z3866⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5319,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1364,(R Z7301 u16 16),Z1364,Z1364⟩,(R u56 Z2736 56),(R Z4236 u112 112)⟩,⟨⟨Z618,(R Z5665 u96 96),Z618,Z618⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z7401 u92 92),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,Z3326,(R Z4843 u106 106)⟩,⟨⟨Z970,Z6758,Z970,Z970⟩,⟨Z2006,(R (R Z7733 u30 30) u92 92),Z2006,Z2006⟩,Z3595,(R (R Z5014 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5024 u76 76) u100 100) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z985 u87 87),(R Z6768 u16 16),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2032,(R Z7769 u30 30),Z2032,Z2032⟩,Z3616⟩,⟨⟨(R u1 Z201 1),(R (R (R Z5151 u78 78) u96 96) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u23 Z1159 23),(R Z7003 u30 30),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R (R Z2456 u44 44) u64 64),Z3876⟩,⟨⟨Z384,(R Z5342 u96 96),Z384,Z384⟩,⟨(R (R Z1408 u92 92) u123 123),(R (R Z7308 u16 16) u24 24),(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,Z2754,(R Z4430 u96 96)⟩,⟨⟨(R u45 Z631 45),(R (R Z5675 u100 100) u112 112),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z7425 u24 24) u30 30),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z3355,(R (R Z4863 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5065 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1021,(R Z6797 u30 30),Z1021,Z1021⟩,⟨(R u56 Z2061 56),(R (R Z7792 u30 30) u122 122),(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z3672⟩,⟨⟨Z263,Z5196,Z263,Z263⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R Z7128 u30 30) u92 92),(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,(R u113 Z2516 113),(R (R Z4083 u76 76) u96 96)⟩,⟨⟨Z401,(R Z5449 u112 112),Z401,Z401⟩,⟨(R Z1437 u60 60),(R (R Z7327 u16 16) u116 116),(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u56 Z2843 56),(R Z4560 u96 96)⟩,⟨⟨(R Z747 u16 16),(R (R Z5719 u100 100) u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u43 Z1801 43),(R (R Z7507 u24 24) u116 116),(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z3418,(R (R (R Z4916 u76 76) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5091 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1091 u87 87),(R Z6848 u30 30),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R Z2178 u44 44),Z3733⟩,⟨⟨(R Z298 u78 78),Z5247,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1301,(R Z7182 u16 16),Z1301,Z1301⟩,(R u113 Z2555 113),(R Z4148 u78 78)⟩,⟨⟨Z474,(R Z5588 u96 96),Z474,Z474⟩,⟨Z1514,(R (R Z7348 u16 16) u116 116),Z1514,Z1514⟩,Z2971,(R (R Z4704 u112 112) u126 126)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5759 u96 96) u100 100) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1918 109),(R Z7601 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z3488,(R Z4954 u76 76)⟩⟩,⟨⟨⟨Z158,(R (R Z5129 u78 78) u100 100),Z158,Z158⟩,⟨Z1131,(R Z6918 u16 16),Z1131,Z1131⟩,(R u109 Z2327 109),Z3826⟩,⟨⟨Z344,(R (R Z5272 u96 96) u112 112),Z344,Z344⟩,⟨Z1338,(R Z7257 u30 30),Z1338,Z1338⟩,(R u49 Z2700 49),(R (R Z4182 u78 78) u126 126)⟩,⟨⟨(R u43 Z528 43),(R (R Z5638 u106 106) u112 112),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u23 Z1583 23),(R Z7371 u16 16),(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u128 (R u127 Z3241 127) 128),Z4771⟩,⟨⟨Z929,(R Z6237 u16 16),Z929,Z929⟩,⟨Z1984,(R Z7661 u24 24),Z1984,Z1984⟩,Z3543,(R (R Z4997 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5036 u76 76) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z992,(R Z6773 u16 16),Z992,Z992⟩,⟨(R Z2046 u111 111),(R Z7773 u30 30),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z3620⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5160 u78 78) u100 100) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1163 23),(R Z7053 u16 16),(R u23 Z1163 23),(R u23 Z1163 23)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3881⟩,⟨⟨Z389,(R Z5367 u106 106),Z389,Z389⟩,⟨(R (R Z1412 u75 75) u123 123),(R Z7313 u16 16),(R (R Z1412 u75 75) u123 123),(R (R Z1412 u75 75) u123 123)⟩,(R (R Z2782 u120 120) u126 126),(R Z4473 u96 96)⟩,⟨⟨(R u109 Z657 109),(R Z5688 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1742,(R Z7442 u122 122),Z1742,Z1742⟩,Z3373,(R (R Z4892 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5073 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1038 u116 116),(R Z6809 u30 30),(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u56 Z2066 56),Z3682⟩,⟨⟨Z271,Z5210,Z271,Z271⟩,⟨Z1267,(R Z7139 u30 30),Z1267,Z1267⟩,(R u113 Z2521 113),(R (R Z4100 u76 76) u106 106)⟩,⟨⟨(R u1 Z414 1),(R Z5459 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1487 u30 30),(R (R (R Z7333 u16 16) u24 24) u92 92),(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z4568 u96 96) u106 106)⟩,⟨⟨Z758,(R Z5726 u106 106),Z758,Z758⟩,⟨Z1849,(R Z7531 u30 30),Z1849,Z1849⟩,Z3437,(R Z4924 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5100 u78 78) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1101,(R Z6852 u30 30),Z1101,Z1101⟩,(R u45 Z2299 45),Z3759⟩,⟨⟨(R u23 Z306 23),Z5251,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1306,Z7191,Z1306,Z1306⟩,(R u49 Z2576 49),(R (R Z4152 u78 78) u96 96)⟩,⟨⟨Z483,(R Z5598 u96 96),Z483,Z483⟩,⟨Z1550,(R (R Z7356 u16 16) u92 92),Z1550,Z1550⟩,(R u45 Z3113 45),(R Z4740 u76 76)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5768 u96 96) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1943,(R (R Z7644 u24 24) u92 92),Z1943,Z1943⟩,Z3496,(R (R Z4964 u76 76) u126 126)⟩⟩,⟨⟨⟨Z164,(R (R Z5133 u78 78) u112 112),Z164,Z164⟩,⟨Z1135,(R (R Z6922 u16 16) u92 92),Z1135,Z1135⟩,(R u45 Z2332 45),Z3830⟩,⟨⟨(R Z351 u87 87),(R Z5286 u106 106),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1354 u92 92),Z7266,(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u113 Z2714 113),Z4209⟩,⟨⟨Z573,Z5655,Z573,Z573⟩,⟨Z1610,(R (R Z7381 u16 16) u122 122),Z1610,Z1610⟩,Z3318,(R Z4782 u126 126)⟩,⟨⟨Z933,(R Z6715 u16 16),Z933,Z933⟩,⟨Z1990,(R (R Z7683 u24 24) u122 122),Z1990,Z1990⟩,Z3572,(R Z5004 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5049 u76 76) u112 112) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z999,(R Z6781 u24 24),Z999,Z999⟩,⟨Z2050,(R Z7778 u30 30),Z2050,Z2050⟩,Z3637⟩,⟨⟨(R u65 Z237 65),(R (R Z5170 u78 78) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1167 23),(R (R Z7058 u16 16) u92 92),(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u113 Z2507 113),(R (R Z4052 u76 76) u78 78)⟩,⟨⟨Z393,(R Z5374 u96 96),Z393,Z393⟩,⟨Z1418,(R (R Z7318 u16 16) u122 122),Z1418,Z1418⟩,(R u56 Z2790 56),(R Z4516 u96 96)⟩,⟨⟨(R u109 Z664 109),(R (R Z5700 u112 112) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1756,(R Z7455 u30 30),Z1756,Z1756⟩,Z3392,(R (R Z4908 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5078 u78 78) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1042,(R Z6821 u24 24),Z1042,Z1042⟩,Z2079,Z3688⟩,⟨⟨Z277,(R Z5220 u126 126),Z277,Z277⟩,⟨Z1279,(R Z7174 u16 16),Z1279,Z1279⟩,(R u49 Z2525 49),(R (R Z4104 u76 76) u112 112)⟩,⟨⟨(R u65 Z449 65),(R Z5466 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1491 u30 30),(R (R Z7337 u16 16) u24 24),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u49 Z2902 49),(R (R Z4584 u96 96) u126 126)⟩,⟨⟨(R (R Z775 u75 75) u111 111),(R Z5733 u112 112),(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,⟨(R Z1858 u44 44),(R Z7535 u30 30),(R Z1858 u44 44),(R Z1858 u44 44)⟩,Z3455,(R (R Z4931 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5118 u78 78) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1121 u24 24) u30 30),Z6863,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,(R u45 Z2310 45),Z3763⟩,⟨⟨(R u23 Z320 23),(R Z5258 u96 96),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1311,(R (R Z7229 u24 24) u30 30),Z1311,Z1311⟩,(R u56 Z2635 56),(R (R Z4165 u78 78) u106 106)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z5608 u96 96) u100 100),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z7360 u16 16) u92 92) u122 122),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,(R u127 (R u109 Z3147 109) 127),(R Z4751 u78 78)⟩,⟨⟨Z906,(R (R (R Z5777 u96 96) u106 106) u126 126),Z906,Z906⟩,⟨Z1964,(R (R Z7649 u24 24) u92 92),Z1964,Z1964⟩,Z3510,(R (R Z4982 u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5140 u78 78),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1139,(R (R Z6927 u16 16) u116 116),Z1139,Z1139⟩,(R u45 Z2336 45),Z3848⟩,⟨⟨Z366,Z5316,Z366,Z366⟩,⟨Z1360,(R (R Z7297 u16 16) u92 92),Z1360,Z1360⟩,(R u113 Z2725 113),(R Z4216 u96 96)⟩,⟨⟨(R Z589 u44 44),(R Z5661 u126 126),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1619 u87 87) u96 96),(R (R (R Z7390 u16 16) u116 116) u122 122),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,Z3322,(R Z4832 u106 106)⟩,⟨⟨(R u23 Z953 23),(R Z6732 u16 16),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1994,(R Z7701 u30 30),Z1994,Z1994⟩,Z3585,(R (R Z5010 u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5061 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1009,Z6787,Z1009,Z1009⟩,⟨(R u56 Z2055 56),(R Z7784 u30 30),(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z3654⟩,⟨⟨Z249,(R (R (R Z5181 u78 78) u106 106) u126 126),Z249,Z249⟩,⟨Z1239,(R Z7086 u30 30),Z1239,Z1239⟩,(R u113 Z2511 113),(R Z4079 u76 76)⟩,⟨⟨Z397,(R Z5433 u96 96),Z397,Z397⟩,⟨Z1425,(R (R Z7323 u16 16) u30 30),Z1425,Z1425⟩,(R u127 Z2827 127),(R Z4532 u106 106)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5711 u96 96) u106 106),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1781 u100 100) u106 106),(R (R Z7459 u30 30) u122 122),(R (R Z1781 u100 100) u106 106),(R (R Z1781 u100 100) u106 106)⟩,Z3403,(R (R (R Z4912 u76 76) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5083 u78 78) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1067,Z6833,Z1067,Z1067⟩,(R u45 (R u43 Z2103 43) 45),Z3713⟩,⟨⟨Z292,(R Z5238 u100 100),Z292,Z292⟩,⟨Z1286,(R (R Z7178 u16 16) u92 92),Z1286,Z1286⟩,(R u49 Z2529 49),(R Z4138 u78 78)⟩,⟨⟨Z466,(R (R Z5494 u106 106) u112 112),Z466,Z466⟩,⟨Z1503,(R (R (R Z7341 u16 16) u24 24) u122 122),Z1503,Z1503⟩,Z2963,(R (R Z4673 u106 106) u112 112)⟩,⟨⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R (R Z5745 u112 112) u126 126),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨(R u45 Z1892 45),(R Z7597 u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z3462,(R Z4940 u76 76)⟩⟩,⟨⟨⟨Z148,(R (R Z5122 u78 78) u112 112),Z148,Z148⟩,⟨Z1125,(R Z6872 u122 122),Z1125,Z1125⟩,(R u109 Z2316 109),Z3773⟩,⟨⟨Z331,(R Z5266 u126 126),Z331,Z331⟩,⟨Z1321,(R Z7246 u122 122),Z1321,Z1321⟩,(R u49 Z2687 49),(R (R Z4169 u78 78) u112 112)⟩,⟨⟨(R u43 Z519 43),(R (R Z5612 u96 96) u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1575,(R (R (R Z7365 u16 16) u30 30) u116 116),Z1575,Z1575⟩,(R (R Z3181 u30 30) u64 64),(R (R Z4758 u78 78) u96 96)⟩,⟨⟨Z922,(R (R Z5826 u106 106) u126 126),Z922,Z922⟩,⟨Z1975,(R (R (R Z7655 u24 24) u30 30) u116 116),Z1975,Z1975⟩,Z3521,(R Z4991 u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z5146 u78 78) u126 126),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1144,(R Z6950 u30 30),Z1144,Z1144⟩,(R (R (R (R Z2381 u78 78) u106 106) u112 112) u126 126),Z3868⟩,⟨⟨Z380,Z5320,Z380,Z380⟩,⟨Z1365,(R (R Z7302 u16 16) u116 116),Z1365,Z1365⟩,(R u56 Z2745 56),(R Z4330 u96 96)⟩,⟨⟨(R u45 Z622 45),(R (R Z5666 u96 96) u106 106),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R Z7402 u30 30),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,Z3327,(R Z4849 u96 96)⟩,⟨⟨Z971,(R Z6764 u16 16),Z971,Z971⟩,⟨Z2017,(R (R (R Z7736 u30 30) u92 92) u116 116),Z2017,Z2017⟩,Z3596,(R (R (R Z5015 u76 76) u96 96) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20371 ok20371)
