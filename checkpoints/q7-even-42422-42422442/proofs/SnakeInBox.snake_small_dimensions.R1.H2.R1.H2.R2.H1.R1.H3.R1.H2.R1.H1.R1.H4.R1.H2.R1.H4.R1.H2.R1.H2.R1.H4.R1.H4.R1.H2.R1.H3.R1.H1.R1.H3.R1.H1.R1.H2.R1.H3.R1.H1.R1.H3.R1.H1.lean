import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s36728 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178809) (lf 97867272749106) (lf 57349)) (node (lf 31338833174537) (lf 711652310450946072) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551710733) (lf 9372080995515052818484) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742763) (lf 116009885630506) (lf 7315742763) (lf 7315742763))) (node (node (lf 110512261111943) (lf 3228009) (lf 7674701312056231444522) (lf 110512261111943)) (node (lf 130854635782286) (lf 98967589650460) (lf 130854635782286) (lf 130854635782286)) (node (lf 62128917192781) (lf 918839883542921280) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946281) (lf 950367286265937982) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1225023082331226120) (lf 131954482479132) (lf 8707908152260916215888) (lf 1225023082331226120)) (node (lf 103916399648923) (lf 113260301500446) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827037) (lf 950367282642059272) (lf 1827037) (lf 1827037)) (node (lf 17114783975) (lf 9002812823478508863496) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551960982613777399830) (lf 16912449571) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 112713432342661) (lf 1134999473396383784) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 134154579509268) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 90170691190804) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 3440961) (lf 134153036365940) (lf 1204363)) (node (lf 128104447385737) (lf 9371756720948718764056) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306155323589) (lf 138551351017536) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930661) (lf 1098994318964588586) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2885902347) (lf 3539313) (lf 127555966140464) (lf 2885902347)) (node (lf 133603213598867) (lf 786460) (lf 133603213598867) (lf 133603213598867)) (node (lf 696403) (lf 9372081002112122585152) (lf 696403) (lf 696403)) (node (lf 132507192107217) (lf 1062977070374420584) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46732801187861) (lf 1135014319085289502) (lf 46732801187861) (lf 46732801187861)) (node (lf 139100906021037) (lf 8855301933377975222302) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510321749) (lf 950363984375562252) (lf 6510321749) (lf 6510321749)) (node (lf 17114816755) (lf 846754804666581004) (lf 17114816755) (lf 17114816755))) (node (node (lf 105563922088088) (lf 918839882200670272) (lf 105563922088088) (lf 105563922088088)) (node (lf 13893181639) (lf 16912842876) (lf 13893181639) (lf 13893181639)) (node (lf 16443613413) (lf 122608298491966) (lf 16443613413) (lf 16443613413)) (node (lf 3457297) (lf 1098968476816801812) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074084997) (lf 3375437) (lf 7674593222366639472676) (lf 11074084997)) (node (lf 129205167038635) (lf 864774697781821464) (lf 129205167038635) (lf 129205167038635)) (node (lf 61028197556295) (lf 13825212494) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127393965) (lf 950367285460631602) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552835717) (lf 3383707) (lf 1062952878098710578) (lf 112711552835717)) (node (lf 64324987297813) (lf 927853678659469340) (lf 64324987297813) (lf 64324987297813)) (node (lf 729159) (lf 9372081008709192351820) (lf 729159) (lf 729159)) (node (lf 9224480056519836713138) (lf 7010402333927667777544) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1253401) (lf 918833290969448500) (lf 1253401) (lf 1253401)) (node (lf 106115691405471) (lf 7084360464600666636328) (lf 106115691405471) (lf 106115691405471)) (node (lf 778319) (lf 122605076414478) (lf 778319) (lf 778319)) (node (lf 16980549821) (lf 103363488645132) (lf 16980549821) (lf 16980549821))) (node (node (lf 88255274414891845003001860) (lf 918844288233209928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912455614661) (lf 116559776055380) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 116009483042852) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 129754989428756) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 1071960076413943844) (lf 11208351879)) (node (lf 1062944631225090188) (lf 927828389891653660) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8781650092566125265038) (lf 9371810782835944980538) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503584177088541573198) (lf 129757338239032) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 113810124955783) (lf 107212987154460) (lf 1071986461069115448) (lf 113810124955783)) (node (lf 1405154423310975000) (lf 9297915704756752678942) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1630359) (lf 116009215262728) (lf 1630359) (lf 1630359)) (node (lf 16980549861) (lf 8560027915313891016712) (lf 16980549861) (lf 16980549861))) (node (node (lf 1946378259) (lf 13690830915) (lf 1946378259) (lf 1946378259)) (node (lf 12953559201) (lf 7379562412976084877352) (lf 12953559201) (lf 12953559201)) (node (lf 942183) (lf 116009482878996) (lf 942183) (lf 942183)) (node (lf 2089213) (lf 87970460073998) (lf 2089213) (lf 2089213))) (node (node (lf 1324080283297005574) (lf 138546787385379) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 5302231115) (lf 8855274923874838855732) (lf 5302231115) (lf 5302231115)) (node (lf 15638257833) (lf 122606686961702) (lf 15638257833) (lf 15638257833)) (node (lf 3309863) (lf 1098968479770247204) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548875) (lf 3326265) (lf 104464342564920) (lf 548875)) (node (lf 26940786647049) (lf 7822176175558769311768) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551661581) (lf 113262180548666) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 116011094589482) (lf 16040960235) (lf 16040960235))) (node (node (lf 110512261243017) (lf 3244397) (lf 1062947375842476080) (lf 110512261243017)) (node (lf 7583703081) (lf 131952938975260) (lf 7583703081) (lf 7583703081)) (node (lf 6510223433) (lf 7822347334334842257472) (lf 6510223433) (lf 6510223433)) (node (lf 62129856913457) (lf 1044957721847988286) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403111059) (lf 10940039198) (lf 10403111059) (lf 10403111059)) (node (lf 138001260109995) (lf 138549069316126) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810587) (lf 1062965519663857672) (lf 1810587) (lf 1810587)) (node (lf 16510779624) (lf 1098953083654176776) (lf 16510779624) (lf 16510779624))) (node (node (lf 88521357615247) (lf 17046683683) (lf 88521357615247) (lf 88521357615247)) (node (lf 117111747289221) (lf 918833291573428276) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 122606687879206) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 10737877012) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3547567) (lf 1044949473497514064) (lf 1597587)) (node (lf 127554691580040) (lf 112160387203096) (lf 127554691580040) (lf 127554691580040)) (node (lf 130306155323533) (lf 116561655005256) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057873069) (lf 14161510448) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476770955) (lf 3252619) (lf 936853181466918960) (lf 11476770955)) (node (lf 8929061900174174208146) (lf 864793387331960860) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728659) (lf 7822347338732888768584) (lf 1728659) (lf 1728659)) (node (lf 16175177961) (lf 1071986468652433516) (lf 16175177961) (lf 16175177961))) (node (node (lf 1237015) (lf 107214464712756) (lf 1237015) (lf 1237015)) (node (lf 139100905971885) (lf 8855337962174994251806) (lf 139100905971885) (lf 139100905971885)) (node (lf 6241820749) (lf 1071979316256817164) (lf 6241820749) (lf 6241820749)) (node (lf 16846250171) (lf 76969035333644) (lf 16846250171) (lf 16846250171))) (node (node (lf 303139) (lf 954868685058244672) (lf 303139) (lf 303139)) (node (lf 13893165191) (lf 954865387127341114) (lf 13893165191) (lf 13893165191)) (node (lf 16443547813) (lf 127557510103144) (lf 16443547813) (lf 16443547813)) (node (lf 3227925) (lf 12616859668) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221798021) (lf 3359055) (lf 1044925280483147812) (lf 13221798021)) (node (lf 103915460059301) (lf 8855364980474223640600) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929432590) (lf 14227865684) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298240007368015970476) (lf 1071972721737187378) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 918828891447050372) (lf 3539327) (lf 8781695112063214223410) (lf 918828891447050372)) (node (lf 134702859460773) (lf 113256140750876) (lf 134702859460773) (lf 134702859460773)) (node (lf 679959) (lf 9372081009808703979598) (lf 679959) (lf 679959)) (node (lf 64329148440629) (lf 74770548949000) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10330573011789929414664) (lf 1080962877555081268) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200551866527) (lf 102265856147496) (lf 140200551866527) (lf 140200551866527)) (node (lf 2089183) (lf 950367283044712462) (lf 2089183) (lf 2089183)) (node (lf 9335178535360133824700) (lf 1098955282677366796) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125905692598437) (lf 1080976073842098252) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912455614601) (lf 1144046258291196016) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 950363985986175012) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 1071984262045827092) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 103365233475622) (lf 7305658333200028598407)) (node (lf 11476983951) (lf 1144001175226662940) (lf 11476983951) (lf 11476983951)) (node (lf 53331750412365) (lf 9371900854828492554298) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194343) (lf 122608298721342) (lf 16175194343) (lf 16175194343))) (node (node (lf 1006739465) (lf 286748) (lf 1071961177536184382) (lf 1006739465)) (node (lf 67624193450027) (lf 837764099294576670) (lf 67624193450027) (lf 67624193450027)) (node (lf 5973385289) (lf 950350789967396872) (lf 5973385289) (lf 5973385289)) (node (lf 16443547829) (lf 7674593206973476683784) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671579283) (lf 14227767331) (lf 10671579283) (lf 10671579283)) (node (lf 614467) (lf 864783493874843688) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 14160363540) (lf 1925349) (lf 1925349)) (node (lf 2089153) (lf 936836692953399310) (lf 2089153) (lf 2089153))) (node (node (lf 11342766215) (lf 1144046259834699888) (lf 11342766215) (lf 11342766215)) (node (lf 13893214411) (lf 7600923348458071916596) (lf 13893214411) (lf 13893214411)) (node (lf 132506789388457) (lf 116011094556710) (lf 132506789388457) (lf 132506789388457)) (node (lf 3244331) (lf 103365502828586) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 129753110380600) (lf 1138821)) (node (lf 57727112224777) (lf 918828892184739864) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947084) (lf 138550948364346) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846282987) (lf 950367284923760682) (lf 16846282987) (lf 16846282987))) (node (node (lf 7379454317793297612932) (lf 3211631) (lf 114354578456624) (lf 7379454317793297612932)) (node (lf 32439150206995) (lf 98962489376796) (lf 32439150206995) (lf 32439150206995)) (node (lf 132505178595533) (lf 9371873836529263165504) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129722499121) (lf 1099000917376532542) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 15944596496403) (lf 878307491057238046) (lf 15944596496403) (lf 15944596496403)) (node (lf 9224227824150619963546) (lf 837756398552432670) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1728715) (lf 1004380791624548364) (lf 1728715) (lf 1728715)) (node (lf 8389615723) (lf 7674701293364533772296) (lf 8389615723) (lf 8389615723))) (node (node (lf 8191075032088930599054) (lf 864793393975787578) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412670170696942895236) (lf 12483657786) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693605) (lf 14966587440) (lf 7315693605) (lf 7315693605)) (node (lf 3178765) (lf 127554087092244) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 1062977066146562152) (lf 4630585349)) (node (lf 1342104577679573002) (lf 131951596797976) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 130306960629901) (lf 139651399532616) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057823949) (lf 122609505796144) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13624270987) (lf 3375485) (lf 1062963868517138480) (lf 13624270987)) (node (lf 31339638579221) (lf 927847081589604380) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762089264516544363790356) (lf 1080973869248675912) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367919587536) (lf 720652915320127496) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2080563219) (lf 112163273670732) (lf 2080563219) (lf 2080563219)) (node (lf 1564735) (lf 927828391100006430) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 950349690858405902) (lf 6241755165) (lf 6241755165)) (node (lf 1711436586065756268) (lf 1098955282677137420) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1351843) (lf 1080969474624847936) (lf 1351843) (lf 1351843)) (node (lf 44535120437257) (lf 1144024268058640456) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 130856850292846) (lf 7449944167) (lf 7449944167)) (node (lf 3408153) (lf 134148203610132) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617319431) (lf 3375445) (lf 9002812838871671652388) (lf 2617319431)) (node (lf 130304812884139) (lf 1143997876692320280) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405666967695) (lf 16107044960) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574827) (lf 116011227922488) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2080497671) (lf 10200834072) (lf 129754989428792) (lf 2080497671)) (node (lf 134152566751396) (lf 138546787385372) (lf 134152566751396) (lf 134152566751396)) (node (lf 974871) (lf 9372026969911710318676) (lf 974871) (lf 974871)) (node (lf 64328208916533) (lf 87970057486344) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 88520954929289) (lf 12482797626) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738356228145) (lf 116559507521576) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457348696) (lf 1044957718626762766) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544365527102) (lf 936852085981970444) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125906229502117) (lf 116561319559252) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595131529) (lf 113261777895476) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807456308923179341512744) (lf 1004417077119418404) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227941) (lf 801730904363253796) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1677795333) (lf 3162467) (lf 1044926379994841126) (lf 1677795333)) (node (lf 16040419471) (lf 864783491727163420) (lf 16040419471) (lf 16040419471)) (node (lf 62127843434569) (lf 7527172407557188288576) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718443) (lf 122609506680912) (lf 17114718443) (lf 17114718443))) (node (node (lf 5435940873) (lf 107214866432028) (lf 1062963873886077008) (lf 5435940873)) (node (lf 11585104751532957909018) (lf 98966650126366) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 5973286937) (lf 122604673695752) (lf 5973286937) (lf 5973286937)) (node (lf 9298262528114529304756) (lf 103363220209672) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12550627467) (lf 786467) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 7527172394363048755240) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 14161510420) (lf 1990887) (lf 1990887)) (node (lf 1974465) (lf 936826793187737614) (lf 1974465) (lf 1974465))) (node (node (lf 1384489) (lf 864774695634042904) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 9298023803242437673012) (lf 13893197963) (lf 13893197963)) (node (lf 16175145161) (lf 950367284655325222) (lf 16175145161) (lf 16175145161)) (node (lf 3178801) (lf 97867272699952) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138823) (lf 3309887) (lf 114361827065936) (lf 1138823)) (node (lf 57728185999369) (lf 1144008873553674264) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912724082829) (lf 113262583201856) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023324234301610) (lf 1044957720505810986) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1006739467) (lf 3408241) (lf 134148203675696) (lf 1006739467)) (node (lf 92487031319405306755432466) (lf 13422362652) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912791199944) (lf 9371900858127027437632) (lf 114912791199944) (lf 114912791199944)) (node (lf 13577312605488242360368) (lf 1062965524495695952) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 29139004497941) (lf 86867861331998) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115557187757) (lf 7527136360068471586846) (lf 106115557187757) (lf 106115557187757)) (node (lf 1663131) (lf 950352989259120652) (lf 1663131) (lf 1663131)) (node (lf 17114833147) (lf 8781587002582412951560) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191210140077751713934) (lf 1135014320964337722) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 6912811079) (lf 13825835086) (lf 6912811079) (lf 6912811079)) (node (lf 15906709733) (lf 12617777235) (lf 15906709733) (lf 15906709733)) (node (lf 3293455) (lf 801730896981164052) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483200005) (lf 3457353) (lf 1099008062188847212) (lf 2483200005)) (node (lf 12550774955) (lf 8855274908481676066840) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132620) (lf 131955086458956) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057627309) (lf 130856849883184) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1946263557) (lf 3473789) (lf 1071986461069115440) (lf 1946263557)) (node (lf 64324987412501) (lf 1135012667535654940) (lf 64324987412501) (lf 64324987412501)) (node (lf 120960574963908) (lf 927853679867445324) (lf 120960574963908) (lf 120960574963908)) (node (lf 16846332147) (lf 7674476113383164837896) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268893319) (lf 12080144436) (lf 10268893319) (lf 10268893319)) (node (lf 69823216705567) (lf 1144001175227203614) (lf 69823216705567) (lf 69823216705567)) (node (lf 16980353229) (lf 950352989393338382) (lf 16980353229) (lf 16980353229)) (node (lf 1711436585663037532) (lf 103364831576076) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1351717) (lf 1135012667535679552) (lf 1351717) (lf 1351717)) (node (lf 99135164195684672269221896) (lf 113261241172046) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 950352990869733412) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 12616925204) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134560903) (lf 3539285) (lf 1098968476816965668) (lf 10134560903)) (node (lf 130303739076749) (lf 756691601501437980) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532684431) (lf 139654083887216) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826438324303) (lf 122609505796152) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10671480971) (lf 918841536568459288) (lf 1062963868517138488) (lf 10671480971)) (node (lf 31339638497305) (lf 92369580261406) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827015) (lf 950337595827666952) (lf 1827015) (lf 1827015)) (node (lf 16980549875) (lf 6125057697579801018376) (lf 16980549875) (lf 16980549875))) (node (node (lf 87971199107208) (lf 12885450816) (lf 87971199107208) (lf 87971199107208)) (node (lf 175926222979120) (lf 139649252048936) (lf 175926222979120) (lf 175926222979120)) (node (lf 876645) (lf 1071979316391034894) (lf 876645) (lf 876645)) (node (lf 17114816703) (lf 7674728317161321299980) (lf 17114816703) (lf 17114816703))) (node (node (lf 8412490009117514285188) (lf 1144030864524427348) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1044945627757707400) (lf 138550545711156) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175145191) (lf 1071972720797663268) (lf 16175145191) (lf 16175145191)) (node (lf 3162407) (lf 936838893184614436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40134926082057) (lf 3309923) (lf 7674701309857208188966) (lf 40134926082057)) (node (lf 16040583311) (lf 92365419511836) (lf 16040583311) (lf 16040583311)) (node (lf 7583965263) (lf 8855337980866691924032) (lf 7583965263) (lf 7583965263)) (node (lf 16040911055) (lf 129757338894444) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436219405) (lf 116559171977244) (lf 1071986466303623276) (lf 5436219405)) (node (lf 105016045559987) (lf 102265185058846) (lf 105016045559987) (lf 105016045559987)) (node (lf 1007691) (lf 116011094310920) (lf 1007691) (lf 1007691)) (node (lf 2023667) (lf 1044909887320358920) (lf 2023667) (lf 2023667))) (node (node (lf 1279072873654468620) (lf 16107044899) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 97926681115941660810297348) (lf 9371873823335123632168) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 127558314950676) (lf 1925315) (lf 1925315)) (node (lf 3195139) (lf 7674728318260832927758) (lf 3195139) (lf 3195139))) (node (node (lf 57727112241189) (lf 774706007527112728) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162635) (lf 8855364995867386429492) (lf 59928820162635) (lf 59928820162635)) (node (lf 8855486620552901755048) (lf 1062965521677123622) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3195187) (lf 127554087092272) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 90117) (lf 3211577) (lf 936846589766008882) (lf 90117)) (node (lf 57728185999399) (lf 6641584554839210524696) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928820162629) (lf 105565599039546) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960523) (lf 122606955397162) (lf 7449960523) (lf 7449960523))) (node (node (lf 92919001325701) (lf 3342697) (lf 97860293378096) (lf 92919001325701)) (node (lf 130854635749518) (lf 1409052) (lf 130854635749518) (lf 130854635749518)) (node (lf 6510223437) (lf 8855355995265201438784) (lf 6510223437) (lf 6510223437)) (node (lf 62129856946257) (lf 1004410481794383934) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1225023082331209736) (lf 138551552344092) (lf 8781695128555888640080) (lf 1225023082331209736)) (node (lf 138001394393267) (lf 116558836432926) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810643) (lf 950373879711924232) (lf 1810643) (lf 1810643)) (node (lf 2023669) (lf 103363220275208) (lf 2023669) (lf 2023669))) (node (node (lf 10551960982613777399822) (lf 16912769148) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377215173) (lf 9372080988917983051816) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 116009483894820) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 93469226123284) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3473729) (lf 1044939577892864062) (lf 1335435)) (node (lf 92919873962120) (lf 102264782405656) (lf 92919873962120) (lf 92919873962120)) (node (lf 114912724033677) (lf 139650862661696) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930637) (lf 116010422517808) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5033517067) (lf 3178869) (lf 129754989428784) (lf 5033517067)) (node (lf 837768498751226002) (lf 16107044892) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1745107) (lf 7600977402648716738632) (lf 1745107) (lf 1745107)) (node (lf 16175194345) (lf 1071984268823871592) (lf 16175194345) (lf 16175194345))) (node (node (lf 46732801122309) (lf 1144021518340046878) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115557138605) (lf 9298023791147809767454) (lf 106115557138605) (lf 106115557138605)) (node (lf 6510321741) (lf 1004407179904008204) (lf 6510321741) (lf 6510321741)) (node (lf 17114816747) (lf 7010402336126691033100) (lf 17114816747) (lf 17114816747))) (node (node (lf 12886220958) (lf 918841539252813888) (lf 12886220958) (lf 12886220958)) (node (lf 15503794375) (lf 17047060606) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 116011631378500) (lf 15906676933) (lf 15906676933)) (node (lf 3490065) (lf 103365501861908) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221568645) (lf 3391821) (lf 8560036937906308562980) (lf 13221568645)) (node (lf 12550758539) (lf 8855337958876459368472) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465414) (lf 131955220676686) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298240007368016167116) (lf 950373882530496562) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 94567463469188) (lf 3408255) (lf 1071960077353467954) (lf 94567463469188)) (node (lf 103915996995749) (lf 954875276826345500) (lf 103915996995749) (lf 103915996995749)) (node (lf 974937) (lf 8855392031758801862734) (lf 974937) (lf 974937)) (node (lf 2007157) (lf 7674485120582419595272) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301641) (lf 918841538447507508) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953575583) (lf 7600869298665473605672) (lf 12953575583) (lf 12953575583)) (node (lf 1040479) (lf 116011094360078) (lf 1040479) (lf 1040479)) (node (lf 16980484285) (lf 855760899175481356) (lf 16980484285) (lf 16980484285))) (node (node (lf 10773348927598900822020) (lf 927851487487967304) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128106595147973) (lf 1080980470345105492) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 122606552809508) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 134153036005396) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 1098981674178215972) (lf 13355835527)) (node (lf 1062952877763674252) (lf 954849988058529820) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8781650092016033906830) (lf 9371864826031473524794) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192090831) (lf 130856044576824) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 13892706439) (lf 13087637532) (lf 936853188714823742) (lf 13892706439)) (node (lf 11511056563710483300376) (lf 9371702681051725103134) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 2023575) (lf 122606285029384) (lf 2023575) (lf 2023575)) (node (lf 16980549845) (lf 747672308155727880) (lf 16980549845) (lf 16980549845))) (node (node (lf 1946378251) (lf 13691805772) (lf 1946378251) (lf 1946378251)) (node (lf 106115624304800) (lf 7527136365566029725736) (lf 106115624304800) (lf 106115624304800)) (node (lf 942187) (lf 116009617113108) (lf 942187) (lf 942187)) (node (lf 17114833137) (lf 801728704132038670) (lf 17114833137) (lf 17114833137))) (node (node (lf 1324114368224616482) (lf 138546787385411) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 7181295691) (lf 9371783757939645825076) (lf 7181295691) (lf 7181295691)) (node (lf 128108608430249) (lf 950357389050527782) (lf 128108608430249) (lf 128108608430249)) (node (lf 3326247) (lf 103365234393126) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548883) (lf 3359035) (lf 107762877497400) (lf 548883)) (node (lf 57727649128485) (lf 756688306724732952) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939109294114947140) (lf 116560715481146) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846266603) (lf 122608164356138) (lf 16846266603) (lf 16846266603))) (node (node (lf 756688309476966532) (lf 3309933) (lf 1071954575231434800) (lf 756688309476966532)) (node (lf 7583834161) (lf 12080021532) (lf 7583834161) (lf 7583834161)) (node (lf 7583965257) (lf 927847082797678656) (lf 7583965257) (lf 7583965257)) (node (lf 62129856716849) (lf 1062965523287736382) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013723795) (lf 10603749406) (lf 12013723795) (lf 12013723795)) (node (lf 7010609527555859234970) (lf 139648580960286) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827019) (lf 1062972116733624328) (lf 1827019) (lf 1827019)) (node (lf 2056315) (lf 936852085713534984) (lf 2056315) (lf 2056315))) (node (node (lf 105014166282395) (lf 17046986878) (lf 105014166282395) (lf 105014166282395)) (node (lf 8412670172896167502018) (lf 954862088592457780) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 116009886548010) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 12617777172) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 1062963872007028816) (lf 7158066364012550996100)) (node (lf 127554691563656) (lf 113259898847256) (lf 127554691563656) (lf 127554691563656)) (node (lf 130306960629957) (lf 13422559304) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639757) (lf 14966816816) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624254603) (lf 3449251) (lf 936856480001851440) (lf 13624254603)) (node (lf 1089973376418857106) (lf 1135009369000722460) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1744981) (lf 927851480844189768) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 1099008065611399276) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1677910035) (lf 1409059) (lf 1677910035) (lf 1677910035)) (node (lf 1135012671898730676) (lf 9371846796239801221150) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 8389369941) (lf 116008006352910) (lf 8389369941) (lf 8389369941)) (node (lf 9372081034555501134010) (lf 801717702841499660) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 319523) (lf 954868679756505152) (lf 319523) (lf 319523)) (node (lf 8486430125394151096454) (lf 1080966176693944378) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 129756533358700) (lf 15369543845) (lf 15369543845)) (node (lf 3277077) (lf 127550328537108) (lf 3277077) (lf 3277077)))) (node (node (node (lf 882795696314450053) (lf 3408207) (lf 1071946878650023972) (lf 882795696314450053)) (node (lf 95119232770189) (lf 9371873814539030609944) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300615) (lf 131955623329876) (lf 114912858300615) (lf 114912858300615)) (node (lf 9298226494919463764140) (lf 1098994319501459506) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112161729912964) (lf 1597475) (lf 8781713126461723738162) (lf 112161729912964)) (node (lf 103366241173668) (lf 1080977167783411740) (lf 103366241173668) (lf 103366241173668)) (node (lf 778263) (lf 1080980466318442580) (lf 778263) (lf 778263)) (node (lf 68727329300565) (lf 936823494652624904) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10330573028832560988180) (lf 1135014320561684532) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 17114325151) (lf 105564391079976) (lf 17114325151) (lf 17114325151)) (node (lf 1826975) (lf 950373880114577422) (lf 1826975) (lf 1826975)) (node (lf 2089087) (lf 801717703244398604) (lf 2089087) (lf 2089087))) (node (node (lf 99517145063557) (lf 1135019269370642508) (lf 99517145063557) (lf 99517145063557)) (node (lf 128106595147913) (lf 102266661453876) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 1004407181514620964) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 1071986461069115412) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1122313) (lf 3490145) (lf 936839987327270950) (lf 1122313)) (node (lf 16040419495) (lf 810740295393411100) (lf 16040419495) (lf 16040419495)) (node (lf 62127843434573) (lf 1135009369001033786) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114734831) (lf 116011631607876) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288457229) (lf 1335324) (lf 1098982775300456510) (lf 3288457229)) (node (lf 32439015923739) (lf 927836091842150430) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973385241) (lf 950352988990685192) (lf 5973385241) (lf 5973385241)) (node (lf 16443416757) (lf 8560036922513145774088) (lf 16443416757) (lf 16443416757))) (node (node (lf 10671579275) (lf 14228414548) (lf 10671579275) (lf 10671579275)) (node (lf 1614019) (lf 8855301938875533361192) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 14965669908) (lf 1990885) (lf 1990885)) (node (lf 2072817) (lf 1098966279539032078) (lf 2072817) (lf 2072817))) (node (node (lf 15503532199) (lf 1144052856904466556) (lf 15503532199) (lf 15503532199)) (node (lf 15772262603) (lf 7822284277342989189172) (lf 15772262603) (lf 15772262603)) (node (lf 15638241481) (lf 122608164323366) (lf 15638241481) (lf 15638241481)) (node (lf 3260715) (lf 936842191719497770) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1204357) (lf 3162431) (lf 134151156957240) (lf 1204357)) (node (lf 31339370061833) (lf 954857689203769368) (lf 31339370061833) (lf 31339370061833)) (node (lf 100344827939109294114897932) (lf 139650460008506) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 950373881993625642) (lf 16040943819) (lf 16040943819))) (node (node (lf 900812294652502150) (lf 3285391) (lf 127550328602672) (lf 900812294652502150)) (node (lf 11289668610479358230546) (lf 1080962874132037660) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 132505178595529) (lf 954868680561950784) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129454063665) (lf 1044951125180874820) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46730922074131) (lf 900827138461597726) (lf 46730922074131) (lf 46730922074131)) (node (lf 9224218816401005428890) (lf 9297996769550045495326) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056403) (lf 116009215295500) (lf 2056403) (lf 2056403)) (node (lf 8389615675) (lf 7674728314962298044424) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191210140627843104918) (lf 918841538850160698) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172895966150788) (lf 12886310976) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 116010423418930) (lf 7852564549) (lf 7852564549)) (node (lf 3195149) (lf 129753110380564) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 1071984265401319528) (lf 1409392645)) (node (lf 1342130966965346338) (lf 138548666662936) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 8707854109071898132676) (lf 113263388508236) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823917) (lf 127558314950704) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 1071971067906097200) (lf 7453250302387237781643)) (node (lf 64325255864371) (lf 954868679756480540) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632852) (lf 1144024264971386952) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1990771) (lf 630578717843881992) (lf 1990771) (lf 1990771))) (node (node (lf 2080563207) (lf 131954482970736) (lf 2080563207) (lf 2080563207)) (node (lf 35738356244511) (lf 9371873817837565493278) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389369885) (lf 1004392886386851854) (lf 8389369885) (lf 8389369885)) (node (lf 1711436586065756252) (lf 87970325856268) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1368227) (lf 1080971125838446656) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 954875282731991116) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 134154579869812) (lf 7047274535) (lf 7047274535)) (node (lf 3424537) (lf 97860293378068) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3391829) (lf 103365099323428) (lf 4764803079)) (node (lf 130303739125901) (lf 9298239960631389061144) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405532717255) (lf 16912449632) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826572574823) (lf 122608297689144) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5301723143) (lf 10939990040) (lf 130854501072952) (lf 5301723143)) (node (lf 134153036538020) (lf 139646433230876) (lf 134153036538020) (lf 134153036538020)) (node (lf 1728711) (lf 1135039055815114848) (lf 1728711) (lf 1728711)) (node (lf 13724936101522781798452) (lf 103364831543304) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 87971199107208) (lf 13087752250) (lf 87971199107208) (lf 87971199107208)) (node (lf 1441187619047669808) (lf 11275075624) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457348688) (lf 1062965520066510862) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884494345342271550) (lf 1044938477039058956) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 125905692565637) (lf 1080980466318344227) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107132035209) (lf 116560312827956) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282128667113555558440) (lf 1044951123033391140) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3260709) (lf 90170691354660) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2751668233) (lf 3195235) (lf 882808892198256678) (lf 2751668233)) (node (lf 12819161231) (lf 918826688060915740) (lf 12819161231) (lf 12819161231)) (node (lf 5436465225) (lf 7600959383852160712768) (lf 5436465225) (lf 5436465225)) (node (lf 16040943823) (lf 127557510332520) (lf 16040943823) (lf 16040943823))) (node (node (lf 5436219407) (lf 105564055535644) (lf 1071971073140834384) (lf 5436219407)) (node (lf 11585104751532957843482) (lf 6862999530218191224862) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 761931) (lf 950357387037261832) (lf 761931) (lf 761931)) (node (lf 2023543) (lf 855758700152225800) (lf 2023543) (lf 2023543))) (node (node (lf 1279038238836817932) (lf 1335392) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 46734412161093) (lf 7822338313941447966760) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 116011227922452) (lf 1892547) (lf 1892547)) (node (lf 139654890127552) (lf 936852086116188174) (lf 139654890127552) (lf 139654890127552))) (node (node (lf 26940786663461) (lf 954846689523630104) (lf 26940786663461) (lf 26940786663461)) (node (lf 15772246155) (lf 9371810779537410097204) (lf 15772246155) (lf 15772246155)) (node (lf 16175145129) (lf 950373881725190182) (lf 16175145129) (lf 16175145129)) (node (lf 3211569) (lf 10737877040) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 127555966599272) (lf 1204359)) (node (lf 92919941079177) (lf 98966247473176) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886871749) (lf 116561118134336) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 1062965521945559082) (lf 1941613) (lf 1941613))) (node (node (lf 2885787659) (lf 3457393) (lf 104466221613104) (lf 2885787659)) (node (lf 102816485367955) (lf 13690830876) (lf 102816485367955) (lf 102816485367955)) (node (lf 131955422773452) (lf 1080969471202164800) (lf 131955422773452) (lf 131955422773452)) (node (lf 13577312604388730732592) (lf 1062972121565462608) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 46731190542357) (lf 86867861594142) (lf 46731190542357) (lf 46731190542357)) (node (lf 139101174472891) (lf 7600923336363444011038) (lf 139101174472891) (lf 139101174472891)) (node (lf 2056347) (lf 122604942131212) (lf 2056347) (lf 2056347)) (node (lf 16980599027) (lf 9002947931467330224136) (lf 16980599027) (lf 16980599027))) (node (node (lf 106113677910169) (lf 900827140743299136) (lf 106113677910169) (lf 106113677910169)) (node (lf 4899528711) (lf 14228488276) (lf 4899528711) (lf 4899528711)) (node (lf 16443580645) (lf 14161510560) (lf 16443580645) (lf 16443580645)) (node (lf 3375377) (lf 90163711868948) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630683653) (lf 3490121) (lf 747687701318516772) (lf 4630683653)) (node (lf 11611234443) (lf 9297996766251510611992) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 138552156323916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590605) (lf 116010422566962) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5167620109) (lf 3506557) (lf 103366038847538) (lf 5167620109)) (node (lf 31339638464533) (lf 1144019866924613660) (lf 31339638464533) (lf 31339638464533)) (node (lf 134155184283858) (lf 8855365009061525962828) (lf 134155184283858) (lf 134155184283858)) (node (lf 16443662515) (lf 720654014831771656) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546515) (lf 13087703092) (lf 10671546515) (lf 10671546515)) (node (lf 1432179870104240158) (lf 9372026940224896368670) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 138553297895628) (lf 122605076348942) (lf 138553297895628) (lf 138553297895628)) (node (lf 16980599029) (lf 936836692819181580) (lf 16980599029) (lf 16980599029))) (node (node (lf 10773132748219717271556) (lf 1135014321366990912) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 99135754491495030974873608) (lf 1080977171810222158) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16577798375) (lf 1004396186398179364) (lf 16577798375) (lf 16577798375)) (node (lf 3440925) (lf 114354578456596) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 855787294299766820) (lf 11208302727)) (node (lf 130304812884109) (lf 10603446300) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092566125297862) (lf 139654889193596) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438291535) (lf 127557509644344) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 113810124955787) (lf 954870333587488792) (lf 1098992666072973368) (lf 113810124955787)) (node (lf 35737953443865) (lf 6862945487022662680606) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023647) (lf 1004380791356112904) (lf 2023647) (lf 2023647)) (node (lf 16443662549) (lf 738665108900970504) (lf 16443662549) (lf 16443662549))) (node (node (lf 10738671752) (lf 13087801408) (lf 10738671752) (lf 10738671752)) (node (lf 106115691421857) (lf 7084387486198430908456) (lf 106115691421857) (lf 106115691421857)) (node (lf 942181) (lf 1098994317085540366) (lf 942181) (lf 942181)) (node (lf 17114783983) (lf 8707800028486463782924) (lf 17114783983) (lf 17114783983))) (node (node (lf 8412526037914533249156) (lf 1144030866671910996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1044949476249747592) (lf 139650057355316) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132506789404873) (lf 1071979317867429924) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211559) (lf 1044925284241702948) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605869319544422404) (lf 3342691) (lf 1044928579018031146) (lf 79791760605869319544422404)) (node (lf 104465014505614) (lf 1080956277062172700) (lf 104465014505614) (lf 104465014505614)) (node (lf 53331750395977) (lf 9298059838636526469184) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718415) (lf 130856045215854) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436219401) (lf 116561319460892) (lf 1099008064067895404) (lf 5436219401)) (node (lf 105016045559979) (lf 105563719991326) (lf 105016045559979) (lf 105016045559979)) (node (lf 614427) (lf 122608164077576) (lf 614427) (lf 614427)) (node (lf 2089207) (lf 1071931485487235080) (lf 2089207) (lf 2089207))) (node (node (lf 1279072873654419468) (lf 16107462768) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 97926681115943859833552900) (lf 8855392010868080934952) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 129756532932628) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 8560226076996030562318) (lf 3219847) (lf 3219847))) (node (node (lf 31339370061863) (lf 6641539518842936737816) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535388921869) (lf 8855392017465150701620) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925227) (lf 1062972118746890278) (lf 1925227) (lf 1925227)) (node (lf 3227955) (lf 129753110380592) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 90119) (lf 3227961) (lf 1098976176351641650) (lf 90119)) (node (lf 57727112241161) (lf 92369177608216) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388872717) (lf 109963645616186) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 950357389318963242) (lf 7449960491) (lf 7449960491))) (node (node (lf 110511187370117) (lf 3178861) (lf 103366038798384) (lf 110511187370117)) (node (lf 4362477609) (lf 113261241024540) (lf 4362477609) (lf 4362477609)) (node (lf 7583965261) (lf 9298077853035035983936) (lf 7583965261) (lf 7583965261)) (node (lf 62129856946225) (lf 950373883335802942) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1204243) (lf 139651063988252) (lf 8781713142954398154832) (lf 1204243)) (node (lf 138001528610995) (lf 10603986974) (lf 138001528610995) (lf 138001528610995)) (node (lf 1810635) (lf 1004417075240370184) (lf 1810635) (lf 1810635)) (node (lf 2023657) (lf 936823494652919816) (lf 2023657) (lf 2023657))) (node (node (lf 10551960982613777367054) (lf 16912449603) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111478853765) (lf 12081004596) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 122606553661476) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 10737811476) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3506497) (lf 1098982773421408318) (lf 1597579)) (node (lf 127554691580068) (lf 105563317338136) (lf 127554691580068) (lf 127554691580068)) (node (lf 130306960662733) (lf 112163608428616) (lf 130306960662733) (lf 130306960662733)) (node (lf 13429788193594314408036) (lf 14160429104) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9597722763) (lf 3228021) (lf 130854501072944) (lf 9597722763)) (node (lf 1089973376486105250) (lf 16912449564) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1728707) (lf 918844281589432392) (lf 1728707) (lf 1728707)) (node (lf 132507192074449) (lf 1099005866588143720) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 83417800140907063963435012) (lf 810740296400142376) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 139101174472885) (lf 9371810767442782191646) (lf 139101174472885) (lf 139101174472885)) (node (lf 8389402717) (lf 950373879980359692) (lf 8389402717) (lf 8389402717)) (node (lf 17114816699) (lf 7674485122781442850828) (lf 17114816699) (lf 17114816699))) (node (node (lf 105563922088088) (lf 927847087293972544) (lf 105563922088088) (lf 105563922088088)) (node (lf 13490512007) (lf 900822191598796858) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 116012436684880) (lf 15906676901) (lf 15906676901)) (node (lf 3522833) (lf 97859890708500) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074117765) (lf 3457357) (lf 90163711967268) (lf 11074117765)) (node (lf 15772115115) (lf 8855355973274968883224) (lf 15772115115) (lf 15772115115)) (node (lf 100948774286038799349235726) (lf 138552290541646) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298240007368016167084) (lf 1044951123972915250) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112159649513604) (lf 3473791) (lf 1098981675117740082) (lf 112159649513604)) (node (lf 134702859460787) (lf 112156629106716) (lf 134702859460787) (lf 134702859460787)) (node (lf 729111) (lf 9371900865823608832078) (lf 729111) (lf 729111)) (node (lf 68727329415253) (lf 87970057191432) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 31337759285257) (lf 954870335466537012) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819325087) (lf 7822230227550390878248) (lf 12819325087) (lf 12819325087)) (node (lf 778271) (lf 122608164126734) (lf 778271) (lf 778271)) (node (lf 16980353213) (lf 882782497342357516) (lf 16980353213) (lf 16980353213))) (node (node (lf 99517413531813) (lf 1135017070347386952) (lf 99517413531813) (lf 99517413531813)) (node (lf 110514274869385) (lf 1144030865128407124) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 116011094540324) (lf 16577781927) (lf 16577781927)) (node (lf 3408159) (lf 1098992666072973332) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 9002947946860493013028) (lf 11208417415)) (node (lf 1062952877763625100) (lf 86867861291036) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1712209) (lf 954865382027067450) (lf 1712209) (lf 1712209)) (node (lf 16175194347) (lf 134154579509304) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892837519) (lf 98960543219740) (lf 1044939579771912254) (lf 13892837519)) (node (lf 1531963) (lf 810742501530304542) (lf 1531963) (lf 1531963)) (node (lf 1108007568218308758) (lf 950349690455752712) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 16980549813) (lf 747672308692598792) (lf 16980549813) (lf 16980549813))) (node (node (lf 3959660571) (lf 13825761358) (lf 3959660571) (lf 3959660571)) (node (lf 1597507) (lf 7600923341861002149928) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 116009885581332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17114833089) (lf 103364831592462) (lf 17114833089) (lf 17114833089))) (node (node (lf 10847144904496058220550) (lf 138551552344160) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302214667) (lf 7379562419573154644020) (lf 5302214667) (lf 5302214667)) (node (lf 16175145189) (lf 116009617260582) (lf 16175145189) (lf 16175145189)) (node (lf 3162411) (lf 936839992696242214) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 114359947362360) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 8855193843688383250456) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344237589254090412032012) (lf 12483035194) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 950363986388828202) (lf 15906726091) (lf 15906726091))) (node (node (lf 900803497552822404) (lf 3342701) (lf 1098976173398310960) (lf 900803497552822404)) (node (lf 1369155863667154984) (lf 864790088797028380) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 7584096337) (lf 8855365002464456196160) (lf 7584096337) (lf 7584096337)) (node (lf 62129722695761) (lf 1062972120357503038) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013756563) (lf 13087522846) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 7084387480700872769566) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056415) (lf 1071972718918615048) (lf 2056415) (lf 2056415)) (node (lf 8523849851) (lf 1044938476770623496) (lf 8523849851) (lf 8523849851))) (node (node (lf 88521357582479) (lf 17046683715) (lf 88521357582479) (lf 88521357582479)) (node (lf 7822338331541218279556) (lf 1080962878159061044) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852630117) (lf 122606956314666) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 104464342564884) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3195205) (lf 1071971071261786192) (lf 1089541)) (node (lf 1400875) (lf 116558433779736) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 131954818023496) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639725) (lf 122608297689136) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10403045515) (lf 3187075) (lf 1044942872669356080) (lf 10403045515)) (node (lf 1482805) (lf 900825483422728220) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 8855365006862502707272) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175177937) (lf 1099009165123027054) (lf 16175177937) (lf 16175177937))) (node (node (lf 2080579607) (lf 1409187) (lf 2080579607) (lf 2080579607)) (node (lf 1135012671898730668) (lf 8855355976573503766558) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 6241820701) (lf 116009215311886) (lf 6241820701) (lf 6241820701)) (node (lf 2072701) (lf 76969572204556) (lf 2072701) (lf 2072701))) (node (node (lf 352291) (lf 954870336271843392) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 927851485944463432) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 129757338665068) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293461) (lf 129749620228116) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1105927) (lf 3457359) (lf 801730897383931940) (lf 1105927)) (node (lf 130303739125925) (lf 8855392002071987912728) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405666967755) (lf 138552693194836) (lf 131405666967755) (lf 131405666967755)) (node (lf 9298240007367613317292) (lf 14161510456) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1171471) (lf 107212584484888) (lf 104466221613112) (lf 1171471)) (node (lf 1098981675319574692) (lf 116554675683356) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 974919) (lf 1144030862041153620) (lf 974919) (lf 974919)) (node (lf 68727329300533) (lf 1098953083653881864) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10330573028832560988168) (lf 12482723875) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1144019871287689374) (lf 112161460944936) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 12986944728738600517712) (lf 1004417075643023374) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902529118) (lf 9002812825677532119052) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125906229469349) (lf 1144026468625399884) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107132035269) (lf 105565196386356) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129453998121) (lf 950367284521107492) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178789) (lf 765702107344224292) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1677795335) (lf 3514795) (lf 1044926379994775590) (lf 1677795335)) (node (lf 12819193999) (lf 11274616860) (lf 12819193999) (lf 12819193999)) (node (lf 5436465229) (lf 1144016568389992506) (lf 5436465229) (lf 5436465229)) (node (lf 16175194319) (lf 122608701374532) (lf 16175194319) (lf 16175194319))) (node (node (lf 5435940877) (lf 548892) (lf 1062957276816310340) (lf 5435940877)) (node (lf 11584834533905444192282) (lf 94568603975710) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510288969) (lf 1004396184519131144) (lf 6510288969) (lf 6510288969)) (node (lf 139104664461493) (lf 7674611221371986198536) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12550660251) (lf 14227767363) (lf 12550660251) (lf 12550660251)) (node (lf 1630403) (lf 9298023796645367906344) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 116010422517780) (lf 1876163) (lf 1876163)) (node (lf 2072769) (lf 103363622862862) (lf 2072769) (lf 2072769))) (node (node (lf 15503515783) (lf 711652306021744664) (lf 15503515783) (lf 15503515783)) (node (lf 13758980235) (lf 864790090944610356) (lf 13758980235) (lf 13758980235)) (node (lf 15638241449) (lf 950363986120392742) (lf 15638241449) (lf 15638241449)) (node (lf 3309867) (lf 1044928582776586282) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335429) (lf 3211583) (lf 104466222415934) (lf 1335429)) (node (lf 57728186064937) (lf 94568201322520) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912724082885) (lf 109964048269376) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943787) (lf 1004417077522071594) (lf 16040943787) (lf 16040943787))) (node (node (lf 900812294652502148) (lf 3342703) (lf 129749620293680) (lf 900812294652502148)) (node (lf 11289920815357093109794) (lf 12482723868) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 132505178579145) (lf 8855392024062220468288) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510992464) (lf 1062965523690389572) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 46731190509587) (lf 918841536971112478) (lf 46731190509587) (lf 46731190509587)) (node (lf 9224227823600260169882) (lf 9371783745845017919518) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728667) (lf 122606285062156) (lf 1728667) (lf 1728667)) (node (lf 8523833459) (lf 8560226073697495678984) (lf 8523833459) (lf 8523833459))) (node (node (lf 8191210140627843104910) (lf 954870335869190202) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630279) (lf 13423181896) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 14161281080) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 130852622024724) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 1099005863165591656) (lf 2483134469)) (node (lf 1342130965958639626) (lf 139648178307096) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8117504253868195217548) (lf 116561923440716) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091597) (lf 129756532932656) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1155085) (lf 3416479) (lf 1062977062656868400) (lf 1155085)) (node (lf 29140480991253) (lf 105559559241756) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206597) (lf 9372026963314640552008) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852679219) (lf 846753704886501384) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893331) (lf 12080021539) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956091) (lf 8855392005370522796062) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832804045) (lf 950350790370050062) (lf 14832804045) (lf 14832804045)) (node (lf 1711436586065690716) (lf 801728703997820940) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1400995) (lf 1135012667535654947) (lf 1400995) (lf 1400995)) (node (lf 57729796874249) (lf 112161729544268) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927751) (lf 950350791846445092) (lf 7449927751) (lf 7449927751)) (node (lf 3522841) (lf 103366038798356) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617368583) (lf 3424597) (lf 936838887815708708) (lf 2617368583)) (node (lf 103915460010125) (lf 9372026936926361485336) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813078204559) (lf 17046683744) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856897103) (lf 116011630624824) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5301854223) (lf 10201096216) (lf 134153036005432) (lf 5301854223)) (node (lf 35737953542185) (lf 1135039055815114780) (lf 35737953542185) (lf 35737953542185)) (node (lf 2023635) (lf 1144046255204073568) (lf 2023635) (lf 2023635)) (node (lf 13724904574675183108148) (lf 936836692550746120) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10738671766) (lf 12885426211) (lf 10738671766) (lf 10738671766)) (node (lf 175926223028280) (lf 131952670539816) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457315920) (lf 1062972117136277518) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17114816759) (lf 1062952875548573708) (lf 17114816759) (lf 17114816759))) (node (node (lf 6641602578041397330052) (lf 1080980466318344259) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1044949476249747652) (lf 12080382004) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13282160193960348811304) (lf 1044957720103157796) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3309861) (lf 103365100175396) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4899151881) (lf 3228003) (lf 1044938478783889446) (lf 4899151881)) (node (lf 16040583335) (lf 927833887449874460) (lf 16040583335) (lf 16040583335)) (node (lf 62128917192783) (lf 7822320312737077985344) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773452495) (lf 127558315638888) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3288440841) (lf 107215269134364) (lf 1062977068025610344) (lf 3288440841)) (node (lf 11585104749883086422042) (lf 7084360459103108497438) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1007709) (lf 116007603994632) (lf 1007709) (lf 1007709)) (node (lf 8523800691) (lf 882780298319101960) (lf 8523800691) (lf 8523800691))) (node (node (lf 10478164980977407000588) (lf 786499) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 55530505183301) (lf 918826689403387944) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892515) (lf 122609505796116) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 1044938477173276686) (lf 3162371) (lf 3162371))) (node (node (lf 31338833174565) (lf 83569326391320) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634004080183119200394) (lf 9371846808334429126708) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789159081) (lf 1004417077253636134) (lf 132506789159081) (lf 132506789159081)) (node (lf 3244337) (lf 12617777200) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 129754989854828) (lf 1335431)) (node (lf 128104447402149) (lf 7822230218754297856024) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886871693) (lf 12885688384) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930667) (lf 1062972119015325738) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5033271307) (lf 3482023) (lf 107764756545584) (lf 5033271307)) (node (lf 133603213615283) (lf 13825064988) (lf 133603213615283) (lf 133603213615283)) (node (lf 131955422773448) (lf 1135012667535917120) (lf 131955422773448) (lf 131955422773448)) (node (lf 132507192107241) (lf 1071972723750453328) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46732801155093) (lf 1080971123556745246) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916399665325) (lf 7822284265248361283614) (lf 103916399665325) (lf 103916399665325)) (node (lf 9224371956932425629850) (lf 116011094343692) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980599019) (lf 720654015100207116) (lf 16980599019) (lf 16980599019))) (node (node (lf 105563922088088) (lf 918839882200645667) (lf 105563922088088) (lf 105563922088088)) (node (lf 6912860231) (lf 1409120) (lf 6912860231) (lf 6912860231)) (node (lf 15638241477) (lf 14966816928) (lf 15638241477) (lf 15638241477)) (node (lf 3408145) (lf 103365099159572) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630814725) (lf 3244363) (lf 747687701855387684) (lf 4630814725)) (node (lf 15772000427) (lf 9371783742546483036184) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898083468) (lf 139651667968076) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590573) (lf 116011094655026) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9887797112474035109892) (lf 3539325) (lf 1098976173398360114) (lf 9887797112474035109892)) (node (lf 64325255864357) (lf 918844280247222300) (lf 64325255864357) (lf 64325255864357)) (node (lf 134154714497220) (lf 1080976068271931468) (lf 134154714497220) (lf 134154714497220)) (node (lf 16577880243) (lf 639585917098639368) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546503) (lf 864790095440904244) (lf 10671546503) (lf 10671546503)) (node (lf 1432213955031851066) (lf 11544100904) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1826911) (lf 950357387439915022) (lf 1826911) (lf 1826911)) (node (lf 16980598973) (lf 1098966279404814348) (lf 16980598973) (lf 16980598973))) (node (node (lf 10773348927599102173218) (lf 1144019869408149568) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 99135754527527676485877768) (lf 1135020367338766414) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 122606552743972) (lf 15638257863) (lf 15638257863)) (node (lf 3473693) (lf 134148203675668) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 1044938478649671716) (lf 13355786375)) (node (lf 846771849111306380) (lf 864777994168942620) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8191291231262545068174) (lf 7527136375461634375738) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503584177088541573222) (lf 127558314950712) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 13892706443) (lf 1135014318682636312) (lf 1062977062656868408) (lf 13892706443)) (node (lf 11511056563710483300376) (lf 7084306415907579953182) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1826967) (lf 116007603699720) (lf 1826967) (lf 1826967)) (node (lf 16443662517) (lf 846766899026231304) (lf 16443662517) (lf 16443662517))) (node (node (lf 1269787) (lf 13423370312) (lf 1269787) (lf 1269787)) (node (lf 12953575613) (lf 7600896320263237877800) (lf 12953575613) (lf 12953575613)) (node (lf 827459) (lf 14161281044) (lf 827459) (lf 827459)) (node (lf 17114718399) (lf 8781587004781436207116) (lf 17114718399) (lf 17114718399))) (node (node (lf 8412526040113556504708) (lf 131948912312355) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044949476249731208) (lf 7600896326860307644468) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132506789404841) (lf 1098994318561935396) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227943) (lf 1062939682751217700) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92919001325703) (lf 3178857) (lf 1044938479052324906) (lf 92919001325703)) (node (lf 130854635782310) (lf 1134999473395925020) (lf 130854635782310) (lf 130854635782310)) (node (lf 62127843418185) (lf 7600977398250670227520) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017742) (lf 130856850522222) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1225023080049508360) (lf 10939531292) (lf 8560226103384309628990) (lf 1225023080049508360)) (node (lf 138001528627387) (lf 109961766567966) (lf 138001528627387) (lf 138001528627387)) (node (lf 1007643) (lf 950363984107126792) (lf 1007643) (lf 1007643)) (node (lf 2023655) (lf 801715504221143048) (lf 2023655) (lf 2023655))) (node (node (lf 1302559) (lf 16107044931) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 9298113868637915480104) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 129757338238996) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 8707800029585975410702) (lf 3227907) (lf 3227907))) (node (node (lf 26940786663433) (lf 86871619387416) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551710789) (lf 1080962874132398132) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 1071972720931880998) (lf 7449976939) (lf 7449976939)) (node (lf 3277107) (lf 130852622024752) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 155655) (lf 3277113) (lf 12617777208) (lf 155655)) (node (lf 31339370061861) (lf 7084306412609045069848) (lf 31339370061861) (lf 31339370061861)) (node (lf 59928820162573) (lf 112162668904506) (lf 59928820162573) (lf 59928820162573)) (node (lf 7181262891) (lf 116009885696042) (lf 7181262891) (lf 7181262891))) (node (node (lf 110512261111941) (lf 3195245) (lf 1044932977064558640) (lf 110512261111941)) (node (lf 62126769446953) (lf 116559775957020) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192777) (lf 9371864829330008408128) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 1044951124778221630) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3422724115) (lf 10603487262) (lf 8781713156148537688168) (lf 3422724115)) (node (lf 138001528610987) (lf 131951999451166) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056413) (lf 1044951121154342920) (lf 2056413) (lf 2056413)) (node (lf 2007273) (lf 1044909887320424456) (lf 2007273) (lf 2007273))) (node (node (lf 88521357615255) (lf 16913031292) (lf 88521357615255) (lf 88521357615255)) (node (lf 125908377247941) (lf 864790096044884020) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 116009618112550) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 97867272699924) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3522881) (lf 936856485370658884) (lf 1335443)) (node (lf 1044928033423917192) (lf 109961363914776) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121510062301325) (lf 113263120072776) (lf 121510062301325) (lf 121510062301325)) (node (lf 13429734148749317144652) (lf 14965735472) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10403029131) (lf 3277173) (lf 134153036005424) (lf 10403029131)) (node (lf 1089970077883973778) (lf 17046683676) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1990867) (lf 8855355999663247949896) (lf 1990867) (lf 1990867)) (node (lf 16175194321) (lf 1071986467847127148) (lf 16175194321) (lf 16175194321))) (node (node (lf 83418980840614172431630340) (lf 13087604776) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 139101174472877) (lf 900806793335734302) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510321693) (lf 1044957718492545036) (lf 6510321693) (lf 6510321693)) (node (lf 16846315707) (lf 87970325626892) (lf 16846315707) (lf 16846315707))) (node (node (lf 12886220952) (lf 954868679756480547) (lf 12886220952) (lf 12886220952)) (node (lf 15503843527) (lf 918836590108311610) (lf 15503843527) (lf 15503843527)) (node (lf 16443547845) (lf 122609506451536) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 3758489620) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221601413) (lf 3490125) (lf 103365099257892) (lf 13221601413)) (node (lf 8633913990596238000266) (lf 9371864807339775852568) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100949364644900102929465358) (lf 139651802185806) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855504637150434525356) (lf 1062965522482430002) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112161729912970) (lf 3506559) (lf 8707908135768241799218) (lf 112161729912970)) (node (lf 134702322573477) (lf 1144026463994478620) (lf 134702322573477) (lf 134702322573477)) (node (lf 974931) (lf 1080977167783559246) (lf 974931) (lf 974931)) (node (lf 68727329415221) (lf 801715503818244104) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10330428896601853558792) (lf 107214464090164) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17114325179) (lf 8855247895680004816936) (lf 17114325179) (lf 17114325179)) (node (lf 1827023) (lf 950363984509779982) (lf 1827023) (lf 1827023)) (node (lf 139104664527037) (lf 936825693676109836) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 95119098552453) (lf 927853686511222860) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107132035271) (lf 139649520484448) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 122608164306980) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 1062977062656868372) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 91263223595046) (lf 13356032135)) (node (lf 12819194023) (lf 1134993975837704220) (lf 12819194023) (lf 12819194023)) (node (lf 44535523156041) (lf 8855392020763685584954) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192058063) (lf 116011228954686) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 927828394254614662) (lf 107214463729692) (lf 1062953978281427006) (lf 927828394254614662)) (node (lf 34638576115755) (lf 11544018974) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288981) (lf 1004392885984198664) (lf 6510288981) (lf 6510288981)) (node (lf 16443547861) (lf 846767998537875464) (lf 16443547861) (lf 16443547861))) (node (node (lf 3959676955) (lf 13826023502) (lf 3959676955) (lf 3959676955)) (node (lf 565315) (lf 7822284270745919422504) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 122606955347988) (lf 1892581) (lf 1892581)) (node (lf 2089201) (lf 882793497424855054) (lf 2089201) (lf 2089201))) (node (node (lf 10847144904496058220550) (lf 1135039060579942512) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99740291179273090748661770) (lf 7527136372163099492404) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789388489) (lf 122606687027238) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195179) (lf 93469226237994) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 127554087092280) (lf 1106053)) (node (lf 57728185999397) (lf 11543969816) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827885064449117683724) (lf 131953878499386) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726059) (lf 1004407181917274154) (lf 15906726059) (lf 15906726059))) (node (node (lf 900812293645844612) (lf 3162479) (lf 12616925232) (lf 900812293645844612)) (node (lf 1466419) (lf 927840484519739420) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 9298086860234290741312) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129722695729) (lf 1071972722542493758) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 945853788618670227) (lf 878304192522305566) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 9224227824150620029082) (lf 7822257243650597011486) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826971) (lf 1098994316682887176) (lf 1826971) (lf 1826971)) (node (lf 8389615731) (lf 1062952875280138248) (lf 8389615731) (lf 8389615731))) (node (node (lf 105014166282383) (lf 17047249022) (lf 105014166282383) (lf 105014166282383)) (node (lf 8412634141899923931268) (lf 1144013272942362676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 14161281072) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 114359947362324) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 1098992669026058320) (lf 2483101701)) (node (lf 58827831861259) (lf 10201333784) (lf 58827831861259) (lf 58827831861259)) (node (lf 130305886822541) (lf 138551887888456) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 116012436029488) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11476787339) (lf 3219847) (lf 1044949469739221040) (lf 11476787339)) (node (lf 31339638579237) (lf 918839882200645660) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632900) (lf 9371873840927309676616) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175145169) (lf 5239505895649074839560) (lf 16175145169) (lf 16175145169))) (node (node (lf 1677910023) (lf 1597612) (lf 1677910023) (lf 1677910023)) (node (lf 1135012671898681516) (lf 9371864810638310735902) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8389369933) (lf 122606285078542) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675347548) (lf 936825693675880460) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 417827) (lf 105564055797824) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 109962706288712) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 130856044986478) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 130849266073620) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1006706695) (lf 3539279) (lf 846774597486788644) (lf 1006706695)) (node (lf 103915460059277) (lf 1134990677303361560) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405666967751) (lf 139652204838996) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 14966816824) (lf 1957999) (lf 1957999))) (node (node (lf 2080497675) (lf 878300893584719896) (lf 127555966140472) (lf 2080497675)) (node (lf 134153036538034) (lf 1080980466318344220) (lf 134153036538034) (lf 134153036538034)) (node (lf 581655) (lf 9298239993616737894484) (lf 581655) (lf 581655)) (node (lf 68727329169461) (lf 87970057420808) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10330573028832560971784) (lf 12483584058) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1581121) (lf 113260972589096) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 1044951121556996110) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902398014) (lf 1098955282677432332) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 99517413499013) (lf 954876381639639118) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455598217) (lf 112162266251316) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282160193960349040680) (lf 950373881590972452) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195173) (lf 90170691289124) (lf 3195173) (lf 3195173)))) (node (node (node (lf 22541666164743) (lf 3539297) (lf 103365233541158) (lf 22541666164743)) (node (lf 16040583339) (lf 837761893560287260) (lf 16040583339) (lf 16040583339)) (node (lf 53331750412361) (lf 9372026955618059157562) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773485263) (lf 116012436914256) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3288457225) (lf 1597468) (lf 1044949475376562256) (lf 3288457225)) (node (lf 11585104751532957909034) (lf 1144008873956327454) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510288921) (lf 116007603929096) (lf 6510288921) (lf 6510288921)) (node (lf 134705544077493) (lf 74770549178376) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12550627475) (lf 14228676692) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 9371810772940340330536) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 14160429076) (lf 1925351) (lf 1925351)) (node (lf 16980517057) (lf 855761998687109134) (lf 16980517057) (lf 16980517057))) (node (node (lf 1035920284480454790) (lf 10200776728) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15772278987) (lf 8855301945472603127860) (lf 15772278987) (lf 15772278987)) (node (lf 128108474212521) (lf 1004407181648838694) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326251) (lf 1098971778305130538) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597573) (lf 3244351) (lf 107764757299268) (lf 1597573)) (node (lf 57727649128457) (lf 1080958478770372632) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323595) (lf 112163071557696) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846250155) (lf 1044951123436044330) (lf 16846250155) (lf 16846250155))) (node (node (lf 1138699) (lf 3375473) (lf 130849266139184) (lf 1138699)) (node (lf 11289920812058490978322) (lf 12885426204) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1080978823360118984) (lf 9298113881832055013440) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 13577312605488510795824) (lf 1044951125986181200) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 15944596496389) (lf 954870333990141982) (lf 15944596496389) (lf 15944596496389)) (node (lf 106115557187765) (lf 7379562407478526738462) (lf 106115557187765) (lf 106115557187765)) (node (lf 2056395) (lf 1004393985764278284) (lf 2056395) (lf 2056395)) (node (lf 8523833403) (lf 8707800026287440527368) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140627843072142) (lf 1080971125435793466) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5302198343) (lf 13691617356) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 14966587448) (lf 6778560549) (lf 6778560549)) (node (lf 3326221) (lf 134151156957204) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3424585) (lf 1071986464424575084) (lf 4630618117)) (node (lf 10994736881380117200906) (lf 837753100017549336) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8707800064226900869260) (lf 13690994764) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091565) (lf 129757338239024) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1946263563) (lf 3441021) (lf 1071984262045827120) (lf 1946263563)) (node (lf 64324987412517) (lf 1080969471201902620) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269653364932) (lf 9372081006510169096264) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986896947) (lf 7010393326728413020168) (lf 7986896947) (lf 7986896947))) (node (node (lf 10671562903) (lf 12080930868) (lf 10671562903) (lf 10671562903)) (node (lf 69823350956063) (lf 9371900839435329765406) (lf 69823350956063) (lf 69823350956063)) (node (lf 16980353237) (lf 1004393985898496014) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050675347548) (lf 87970325921804) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1466531) (lf 1135012670153392192) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485877828) (lf 1080976072298594380) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927719) (lf 1004393987374891044) (lf 7449927719) (lf 7449927719)) (node (lf 3375389) (lf 1098976173398310932) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597689991) (lf 3490133) (lf 1044925280483213348) (lf 9597689991)) (node (lf 130304812884133) (lf 9372080980121890029592) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405532717199) (lf 138554572243056) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574799) (lf 116012436029496) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9961593097067773902854) (lf 13087473688) (lf 1044949469739221048) (lf 9961593097067773902854)) (node (lf 35737953542169) (lf 1144052852273938460) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728663) (lf 1144052852273938528) (lf 1728663) (lf 1728663)) (node (lf 13724936101521842143284) (lf 1044923083607834632) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10268885128) (lf 12886237248) (lf 10268885128) (lf 10268885128)) (node (lf 175926223028272) (lf 138549740404776) (lf 175926223028272) (lf 175926223028272)) (node (lf 843877) (lf 1071972719321268238) (lf 843877) (lf 843877)) (node (lf 17114816751) (lf 7674701295563557027852) (lf 17114816751) (lf 17114816751))) (node (node (lf 8412526040113757855906) (lf 1080980471888609364) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 936859236700815496) (lf 131953475846196) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13282160193960214593576) (lf 1062965521542905892) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3326245) (lf 855774099891798052) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4899282953) (lf 3260771) (lf 1062952877293404198) (lf 4899282953)) (node (lf 16040386703) (lf 954855485616750620) (lf 16040386703) (lf 16040386703)) (node (lf 6510223439) (lf 900825485033406528) (lf 6510223439) (lf 6510223439)) (node (lf 17114718439) (lf 129756533588076) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435924489) (lf 109964249595932) (lf 1071984267280367720) (lf 5435924489)) (node (lf 94905178124557991190806554) (lf 9297969747952281223198) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 761883) (lf 122604673761288) (lf 761883) (lf 761883)) (node (lf 8523800679) (lf 936823494652854280) (lf 8523800679) (lf 8523800679))) (node (node (lf 1279072873654468628) (lf 1597536) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 97926681079912863791333380) (lf 927833888658145320) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 127557509644308) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 1062952875682791438) (lf 3187075) (lf 3187075))) (node (node (lf 22542605918217) (lf 1080947480969052184) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 8855355988668131672116) (lf 1679437) (lf 1679437)) (node (lf 15638012073) (lf 1044951123167608870) (lf 15638012073) (lf 15638012073)) (node (lf 3162419) (lf 114359947362352) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 130854501482606) (lf 1597575)) (node (lf 128104447402121) (lf 810731502253277208) (lf 128104447402121) (lf 128104447402121)) (node (lf 121510062301381) (lf 131954281152576) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792478797) (lf 1071972721200316458) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2885804043) (lf 3506545) (lf 114361826410544) (lf 2885804043)) (node (lf 133602810945683) (lf 14227767324) (lf 133602810945683) (lf 133602810945683)) (node (lf 131955422757064) (lf 9298239982621621616704) (lf 131955422757064) (lf 131955422757064)) (node (lf 16175194349) (lf 1062977069569114216) (lf 16175194349) (lf 16175194349))) (node (node (lf 46731190509573) (lf 1134996726899245086) (lf 46731190509573) (lf 46731190509573)) (node (lf 139100906021045) (lf 864777996316704798) (lf 139100906021045) (lf 139100906021045)) (node (lf 1810525) (lf 122608164110348) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 639588116121894924) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805821592) (lf 918839888039215168) (lf 10805821592) (lf 10805821592)) (node (lf 5302181895) (lf 16107536496) (lf 5302181895) (lf 5302181895)) (node (lf 15638241445) (lf 116011228725310) (lf 15638241445) (lf 15638241445)) (node (lf 3440913) (lf 936838887815544852) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9463472261) (lf 3293515) (lf 846768000416923684) (lf 9463472261)) (node (lf 102815948431499) (lf 7822284261949826400280) (lf 102815948431499) (lf 102815948431499)) (node (lf 1695823) (lf 116562057658446) (lf 1695823) (lf 1695823)) (node (lf 130307497500845) (lf 950363986925699122) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835723) (lf 3359103) (lf 855787295239290930) (lf 112711552835723)) (node (lf 64325255864341) (lf 109957605818396) (lf 64325255864341) (lf 64325255864341)) (node (lf 729171) (lf 9298239989218691383372) (lf 729171) (lf 729171)) (node (lf 16846315699) (lf 846754804398145544) (lf 16846315699) (lf 16846315699))) (node (node (lf 711652314142883974) (lf 878307492533633076) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953575611) (lf 954857690277511208) (lf 12953575611) (lf 12953575611)) (node (lf 794719) (lf 116008006647822) (lf 794719) (lf 794719)) (node (lf 16980549869) (lf 7674584201973245181964) (lf 16980549869) (lf 16980549869))) (node (node (lf 10773348921001831055364) (lf 1144021520621748288) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99135754527527676485861384) (lf 1144027566593523790) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 950357388916310052) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 104466221613076) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134610055) (lf 3490139) (lf 1062952877159186468) (lf 10134610055)) (node (lf 1062952877763674276) (lf 918821190502694940) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8781650092566125297806) (lf 7822284280641524072506) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13503521126143666995278) (lf 129756532932664) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10671480967) (lf 1144021517937393688) (lf 1071984262045827128) (lf 10671480967)) (node (lf 1405158271937314856) (lf 756691605259616286) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 2023623) (lf 122604673466376) (lf 2023623) (lf 2023623)) (node (lf 139104664576181) (lf 7674584199774221926408) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 2080612379) (lf 13690830883) (lf 2080612379) (lf 2080612379)) (node (lf 12953575585) (lf 9297996775047603634216) (lf 12953575585) (lf 12953575585)) (node (lf 876647) (lf 14966587412) (lf 876647) (lf 876647)) (node (lf 9408965512754617893054) (lf 87970459844622) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1368103) (lf 131948912312387) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 837768493180338228) (lf 1663051) (lf 1663051)) (node (lf 15638257865) (lf 950352991003951142) (lf 15638257865) (lf 15638257865)) (node (lf 3260711) (lf 1071946882005975076) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110511187370119) (lf 3211625) (lf 1062952877561839658) (lf 110511187370119)) (node (lf 130853293572238) (lf 1144006672784883740) (lf 130853293572238) (lf 130853293572238)) (node (lf 5436448841) (lf 7822338327135587500096) (lf 5436448841) (lf 5436448841)) (node (lf 1974385) (lf 134154580099188) (lf 1974385) (lf 1974385))) (node (node (lf 1225023082331226124) (lf 13087014940) (lf 8707800055974254477374) (lf 1225023082331226124)) (node (lf 103916399648939) (lf 112160789856286) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608356753915930) (lf 1004407179635572744) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783987) (lf 7674647250169005228040) (lf 17114783987) (lf 17114783987))) (node (node (lf 10551960965571011592206) (lf 16107724912) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125907840344261) (lf 9371900844932887904296) (lf 125907840344261) (lf 125907840344261)) (node (lf 1597603) (lf 130856044576788) (lf 1597603) (lf 1597603)) (node (lf 3252619) (lf 8781587005880947834894) (lf 3252619) (lf 3252619))) (node (node (lf 57727649128487) (lf 7084261376612771282968) (lf 57727649128487) (lf 57727649128487)) (node (lf 42336231399437) (lf 1135006070466150452) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742795) (lf 1098994318696153126) (lf 7315742795) (lf 7315742795)) (node (lf 3309875) (lf 134151156957232) (lf 3309875) (lf 3309875)))))))
set_option maxRecDepth 524288 in
private def p36728 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24bc5c9802b0b020c5c14d91cea3b307540f8860f0c2a3c64358821d1dd247560d585b703c50c6e0ea81f11dee1fc418d867f05190c6e8ea919b06362e4a8ebc1d523a207348cd81b10c1e091c322831f1e15475677b9157815202bc8ab431b86361fc40ea91d10396466c0f88ef7051a443c13880c322ad474e0758eb8863707548e881cd233606c430782470c8a0c6c785464d9d72193477b51d1a3361e145c251cf8afa1c9c015816f061d47360d58294a397169432251bd8b6e46f28e4c1ab03c607842db80551e3209c476151c78b62471634485cea38706bc35a8294a383099c77451bf914a22a4444439386d610bc1c947f786ce164c256837a83ab075478547b5915a1fda3c5c78b0f6946f61378f18a377145c21c51b98ff622a43f451b78aca22144568870a36b09cc76151a38e0a13928c8c06309c946161b58392967f019c27248a78b7217e2418c8311126229a3cac2751e2107563ca8f1b1dee06c46818ecb1e0a0754022825503b2459c2cf8f131e2a12b410a84bd167d075675c919122ce3c4c3ca8f1b0b26075476584ad0f0a0b0c77f86b5230a075476582c31dfe041c3ca8f1b0d6a06bc3c291a2a367041c35a81af105646a63bb91a38fee0a5a8c8c1d51d960b0c77f81070f2a3c6c35a81af0f0a092412b8eed1e2e18040ebc09b046a1fa43bf87fb052d07563ca8f1b0f0a3bdc8d68f130b26075c2cf85a51e2a3c5c34781d51d7210dc2048b890492462c77641d58362011412a81d4a31718040d6919083af1e5478d91ad1e26164c1b381b103ae076c124825504ae00b47768eb91e2e3b2c0d6809b0c021024256823506f61f94456882a8f2b06c42d487951e160b2412481d68ffb22bc3f947958b5206c43fe8f0b1dda465478b86010f2a06b41648255235a3ae4789809b0812163c8c55191813610248c547858f0a3c123c8d1951e2d1e163c28f1b057e3b2a3c2d1a31dfe1e443c282e5055a06c435d82a4a317189c44287770fca08d2446c2791d851e263c4888c905f22b43ec4791835a3bb48cd81af1dfe06b48c88eec8f0b0ab48c581b10f0a16948ca81d68f0b0ab48c591ad1e260d9c0d88f170f0a3c6c2c6882f2352466c77691b303b600b40228eb91d96026c204879122e608da8d9d18b0f0a3c6c8d4919b1dda20bc78b858d055a46b47898ef70b3e3c5434791af23633ae412a8f0aa35f026c204915b046d46b60d880490b56076a8d4cf17055a06c48b381d51e2601148d48eb8905f3c5c1568ef7036217f43008f191dda466c0ea804504e2455a3c2cf17055a06c42d481d703b600b402280491d723c4c76587950f0a18048d74795a35a3c5a3c2cf170b1e10241b386271112222c3bf8785105e1e541bd8121017a026c8d7d19b1dd9462e8c58eff2347468c78251ad9dee1a3c3838f14a35722143135199a3321f628d4c43708122e5a3eec77f0fb9469e8c786010fde21ee2b2878910f5469602281dca3470ac476551a186da018c22c85c10755457e8af8eeca317462c765519f8c86182c306851ca33b0d44146518ba3163bb48c8919b84923c2a8c8c2ad036246442b4856b1e160bfc1548021048d464615681b103ba0044009915f055215dc123518b855a46448c58f1b057e3c128c8d1911e0946663bb919790fa173a8cac2571e15464e8c682331d72180412c8f16a32307c477b82bf1e163c6c12a82571d723c5c04d8601046e1f943bb887d110a464410e8f150b0a1a3c31383f708123c4c8be83ad0ba946463838228a31f1804119518d813608c28c5c1b10d7616a40ee8013054d46263ed9187915e1f9a8bac2e722ea3bfa8c2c77711461b523fec1d705923c2a149c10705251e063c087fca3071fdc8c0c8ad100145fe785915983620b0c8ac517d86d601242d5838ea2f712ac2568f1322f30dac02485ab072145de0d581e28f5b049c3c287aca2eb0b0c7855173915a1f928b8c7db22df22bc3fc516d809a07ba21ec007052d10de21e8505086d45ae4308794a2d322a44175167836201242d581d8a2cb22248b1c8a90fa145862c880390385457e17f8f0a8f231e4441580bd02420dea43ac77f10ea15928aec5a50d61456e31387e5115a22128acc2f905460a94009856b03b9455e75c864d81d63b0a324c25b0c9215a43265155835a01540f2515391821f0a309c0510c2520e644e8838a2a3128c2724ee183fe07cc770514f8a8e44a2690cd211a4613928a6d14d0d261a4486e514da1261a3484a514b8c2219f28a4c313228f1ca43938580a28b18ec0cc914382d600aa309c5b303cd184630986110a39450643285d7916a214a2eac5d70aae175289fc16b016544f642a88ab0f7544ee29381750a9e44e63dc9137916a219289ac3e1081944ce1f88462a263152427287550a39132e26884cb0e9d44be2a383a107d2123c22e512d84720a02895c71f04720c84188512987421182893c271062144967718eef04063be2891c54502ce1c5c0c191218e9e1f2443688c6861b0594178430b861a146c185465f8b62181432f463b827605a40cc462b8c5618ec2c0511f8516121405d80fea23b18b431e8580a23705b40c9511989be445e04483d8a22b1a1c34190f4a22714fc27385210aa1444629184830819443e78c8f170d0a3bda886c53f091a13bc2aa510b89de1532055c0a701561472884c1a9037d) (ReplayFast.packedGroup 6 0x22b43e6877f1e091de677b80091dbe3ba40f980cb1dfe07547888f0b05ce3bb417281a9019a015414181e10c2a1f643ed88ad115e1f343bc822f05221f9475c8035013206fc2ae800c8fcb06d4054824f048d1dfe0658eff00123b7c15781f5045d07560ea843180123b7c77b841d840e3c120eac0cb1dfe002476f81a903aa3ba4133827504e63bb478c8ec30fce1fa445487d1086107560658eff00123b7c20e877f1dda002476f822f03ca1f3476188ad04f207523bfc26f1e3216dc8bb87d9115a1f34324c0cb1dfe002476f8431845e10761578f048197032c774915d23361f3445687e50fb23c140048edf1dee081c0d491c903c60784776855f0efd032e0658f1122ba466c3e688ad0fca002476f81a904ce09d413991591dd9032e8ae919b0f9a22b43f280091dbe3bdc0d480cb1d7203ac761827704d23c6477686052329032e77b8f0506a245740048edf040e06a48cd87cd0f9e1f5445688af10c21f943f98833051a19fc8c68eed083a3b0c13b8f19221e181434482351e163c5400187070e863c6c32483f7085e032c765441d883a45748cd87d510c220cc3e688ad0fca06dc0048edf0352340c682809f1e1608d43008f1704b6031c1fb8431085e3c4c8d280c3004202ac35f82aaa34b002476f803d083a06dc00982a31d960b143fb8f1aa31b10740db826b221e457e30780a904a6091a20ec41d22bd2e1e2db8b86883b3c2c0048edf05ca06a46818d0506060c048ae919b0f9a22b43f2918d231e3ae478b841d04b6031a8cdcf0500123b7c77b8207045d032e3fb8f12818f031c00880ca845f002476f81a9045e06ea8cac09b046919360db86bd0c9a07ba8c9c7430c89460635e84e4a2ff1bec384517b8e860cb28bac1a9037a1f3c457880305c1457678280091dbe0aec76551599e323b0c3f3c60522b1079602a81a90fce07942ab855f037a22048ac47e783521f643ed88ad115e1f343f381bd0ab2456604f8234a2af17dc3844b87835207d40f1489186ce10241bd4881a2e61f323fec86110651e5641787cc883b1074218851c8f230e94015478586ce12b41bc47778352027c11887e911521f440e1464d80360aaa18dc33315e10b7e3e787fd051908be0048edf00723b2a0eacf190b6e18143c8406780ce07ba004cf0b03aa0024117821d1e2a3c1418d8eed035a07c477b825704aa3c5c75c86010d1e026c11a87e50eee1fc4146835101d646d47884009845e0c6c77681b1001218043028f171e32169416f81dd008a09dc32642df8012157c78582c311023bfa004c1d5045e087478a80090b623c64782831b1dda06b40f88ef703620b7c13a82771e223b0c3268351013e011411a81dd0fca16943bb8f170fe21a3c14642df83aa08bc10e8f15001216c478c879503aa3c1418d8eed035a07c43c28ef706a245d411982df111b46043f240099e16223416180091dfd22367828ef7111a3c441a88f0b0f0a466c5c3488186363bb40d6878505923b2c78d81070d6a46a4440488d845e3c2c8ac8eff03aa087478a87851dee06c4004827304ea193478c80450d1207748ae8b8c80130754117821d1e2a0c6c77681ad05923b2c78d86b50b0e22043bb87e510e208d4004856491030754117821d1e2a161c0f8878510fa228c2e986d5075a45ea3fcc8a911011dee0b8816f005510f619f830a845f0c6c7748eed035a07540f882290b3e10f41178eff03c61f6c3bd87e70ff23c2c446831b1dda06b43c281b11d96041c14b85630d6a08d478d809b0592469475c488d86363bb48d891bc845f07540f88f051dd208bc78887851dee0d4418d8eed035a10f40f191570fb108be117917e8f2306b43ec87e503ca1dfe0028234845f10f418d8ee91dda06b40ea81f1045e3c64302877f03ca45540028ec3046a1f943f387770ef61fc44488791069e3c2c76a825705f2063c887834d0e9619723c8c1d503e23bdc1469195221d1dfe18d8eed1e3218140d687db0ef61f9c8d88234845f0c6c77681ad111a464c3c8822f0efd1e4618d8eed035a22343c84793915e1e4a446c1d5087a0c6c7748eed03e21f9c3bd87db22aa22323bfc31b1dda06b43bf443d887a0c6c77691cf2363026c8d851cf83aa3ba42db8f190abe0c6c77681ad03e208d43f3877b0fb6078402a8ec304f23c4418d8eed035a07540f8855f046a1f943bb88011e0a1e1477b91c186a20b7a21ecee90b6e3c642af81d51e0a0c6c77681ad03e21e1477b843d008a3ae4326809b04f208d478887e506a2455e3bb880105bd10f62b081d50452167c18d8ee91dda06b40f887850362077478582c31dfe3b2c21e8107000a455a3bfc235013e223221ec31b1dd23bb40d681d503e21e142af8561046a1f9c3f4877b0efe1f6c3fd843d03c146f618d8eed035a1e4611a86010f21466e1b08ed4a2af0a5c8b881e08eeb1dd4006431b83aa07c43c28ef71e0a474418d83511e163c4416482c31d963c6c77f81070d6a06bc8ab8ee9052e1fe43bd87db237a078a8abcf051dee0c6c1a882671e210c6e18d8f1123823bdc8ab831b1e2207540f88ef704de47243ec87770fe20a3433f91d7221d0c6e0ea81f106361ddc3ec919b23923ba28cdd1cf23362e7c0ea821d1e2a3bdc13586891e31473e77b915706361ddc3ec91d9066207548e881cd0396466c0f881b1048e472477481e903d6)) (q (ReplayFast.packedGroup 6 0x594293853f0e2e0cd42a8886310ca21ac46088b510da202c45f87b9104a0bc4179874f0ea247e40bc9281035e041c35b860503ad1fee45487faa52b149c38b929382ca0ce48eed1dd252313142619120a253152c0729128a51b1284258528b823249bc1ac52899dda207a3cfc83711561e7a930c52d24a949761cb83bca49314c492447c3973a1f0c2738b3d24c22e4c944925d24be2e6a92ec6e50dc62e2a3e1d26117262cf4944928d0e3e2e1418f925f17364a2c29385450ed62e7c2a88867115620dc435886d113e219445a884310c6230445f87c3050e057c19b91dd0302060c27c8129099e134406687530c9e195c5cc854724ba4a4426f84630a0a0fa43a48b970c3649e420852918ed62e7c38485cb25214976232848724b94a462a3869b0c361d24281853909ca2e5c1d08b95251f0dcc1db528d8dca2e12944d28925171d845d152898a4e057c2a2833723d64a02943c28902014a1609081769e33048478c4783801a21843c152838a4e057c90dc54524354a0616a8354a4ff16642c0527d825a052a93dc33706a949e605d8b96a4ef219493ac8b50f7205e2932c53124c9215e43688568f4b20a43d248498f661e7a0a7c8c11091051e0a784c5028d49ce27e84f502ed49c615c8176a4df052c936c7b3104112ee25184baa4d711dc293853f07c249a43cd87a1118222744248869088a13042a744b7894612da934c0bb08da03fa324c4a30c91499e34c889b913a226a932c0bb02f549863b09260a4b7128c92d526197462e4c9308ae689771b8c25d5261868a2e740b6854b167a498416d82d5141e2e1409b86e50332497c0668b9b050a444c43788290f4a03945cc926388ee3ba67748156a4c3150c930926524c6283a932c54b034e446a931c12909ae486408c811b170a496c5cd526182da152c2a18b3d026e0664072852717320a1423b92590aa548b6275922ca4bf128c25d525da29e2e52892d06d0432449292dc6e509754966435886d104a0d6292bc6350a721d2292ac11b02ed340e2a28d02a4a703a40bc4833866604b41aa8833233549468d2881ea49f14cc08c922523ef47dc0a5524d867244862a19120a363150c8d8524b82ca4892924c0bb02e9491e1f4851ca48b146421d51d38a7e149438691d2a487051408052418f7e21b445d5121a2420602401c80306ad48fe0758356a47b1c4c8c6480d916a203291dc4a106e612ba91cc6ff0e02160291bc829104d48d6462884d913a2132919d11109f605e2918c075029948be1458358a45b046c0a551d38e9e474c2a8522b8a960d2488d454d89da121c2a65229894e1472913c0ab0055489608c8176a447133c0a44f1b80ea05223bfc15f0e1a0ce40bb877f1e3548860bb877f117d48762a5921ca43f13b4244854ea43b0d0488d44bb8a6e12ea8dac527236947ae40e8825118221b43e1886b23d6060290dd1b5025a21bc0c087cb90521f2a90cc52709de46d490bc14b242b219c3d9c8ab0f65484e37e86f90b01484640e8825118221b43e1886b030213dc2a84d039a060602401c803117d229645488a4a41f152c1a2911aa3f7150c29391fa8ef3152c1a28778a3bf477c3e1520d8e461c842c0520b894e1c8436044bd894612f2904c5490e4a0d243af5207894614d425d5205894612ea25bc37d096d480e292853f103a218c45883570aa61a4439a52018b3219128ffc4a3096d47f6436886aa3f713bc8ec8550a3f305940bb51f79dda1ec28fac15f025a1f640c051f3825a466a8f8c33106ad025609e83a509c9024e049800f012947be3e191ed918220741ab51eb898a15428f4c6db0dce479e33886770b01479636e86e90b01478e08d8f1989423c628f0c7130e6547762a191dca3bf23044314f1b8a863c6a8eec55110c6230478dc7c3117e3c6a459c5431165443e299910ea3b7444c8ecc35523af21ac4368824a39314848e451d390c6474646088bea39f03a40ba51c9823a45628dec2450b01443e19b910ea36b13bc2a851b18e9e22fc460881d06a946a619b8545116714943f291371166130c45a88650aa1469645a88b2a337151419981670301465645b88550965463642b886d11761cca8afc7331e26444a42ac8ab10a9457629691598942139c2599141222544de2a1870d0fca1d3c45988b51185214e42988b50f61443e2a1870d0fca22cc45a87c511863c6e0c084d10e9d3c66259885511561eec0bb4f17833604dc0aa4f158e661544789d13711653c4625186e70c221602785c6c30e653c1636c86e10b011f2643687c89dff44e40bb4eed916a1ee2774c06b0201340e1aa88338f86200e460881c8fcb1c3439947d982ee1f463e1877f91821eda3bcc137223506fe01e81be8c9314d41be84b8845f171c2e284e480cf06cc2e3806683c715dc2bd810d05510756785915d03c63bdc0ea8f1100123b7c782820706a208bc3e687cf115a22bc409880306760b740be81411daa0d840ce443184720cba20ec7b50f99078e77b81d51e22032c77f82e71dda078c1348ec323a6075478880cb1dfe0b9c77681e304d606d478582e51dee002476f915f049e1f9478b910f0bf6164420e87cf0fa222bc45487f3111218943968431051a0d3c196441d9dee002476f841d0c91078e0ea8f1101963bfc1738eed1dee002476f81a91dd207cc3bc8ec304e23c642db81e30fb2) (q (ReplayFast.packedGroup 6 0x4cde9828748a357217c8d553358bfe20fa999c775232d4cc632792f8a65f11240778698a65b13840ab532b8bda1602994c5ab23093f968148fe503f23f62993c84d10d14c962678444a64711a4945532186e20f6298fc1cb00554c7637c82a4a637195c98cc449088e133c98bc4fb02fd4c561d0849aa6270dc49465311a3a2053c38686570e9a133422452d9a5b2055a987c05b04494c36327874ca617110c91a874ca5cb124c972485390a612ca984c8370771488e1df83bd095a488a96cc4e109c60f6496c8708a60f14ac08e86cf09654c1628b843aa6071b9c1c191fea60303340cc52ff882221143de52fd80ae023297dc84d0f8d4be6386874ca5ef18ec01552f5808600fc21b52f389f21d32978c4fd0e9d4bbe1218310a5db16041f7866308b54bae0b68198a5d3133c1dc52e78d86481222bc61108ae0fd2972c3a108b94b6636192d8a5c70e5c22252e18b9e216c43f52df80860e3296ec34b03314b6e2d08644a5b30dc425752d787d6147296ac12d02be05fa969c66d08bd4b46293855102be4b3e431915302fd4b362eb88650aa14b2e94685d7259321942a752c7827600aa962c70d0e9d4b0e28c8462a58349cc39952bf8c461a5a95ec5f724320f6245bc8b70e654aee2e58708a5730fa422d52b787c2111295ac4fb08894ace2c59108a283153c8a084b2a56304ec08752af8f062172956c59d071d4a8e29991e090a7214c0a4529da2a6218c2aa528b87c2110a912ceed111d487e293920aa433137c38452118e120dc42e583b6a3eb102c27c8734a3d71edc0bb51e38de61c2220bc4170a3946ce1d083d4a35f010c25c51a780ba13928c7c38723fd45b6361861b0e5d4586396929c9e231b6c788515f8a824a8a8acc2d7251545160d691a6a277163c8d74f198a5a3c62891c52522bd1dfe299877e9dc314fc90c48c18a7e484245ac54523e922be29691e2915b14fc8f548a9856646ca44ec1b322d922562a59144912714fc89d48918a424562447c5332449221e19c9122910714fc90f41bf8b2e06fa04ac54b012921e62c7889090ef07f47704293835e0a4a309c2050c2521b60d6918e905306a48b041838a8a060a0f0c1ab03c1155629f8554852f06bc14b4295835e0a5214cc1af053108d60d68234846306b41184237835a08da119c1ad04650dde1b3837686f30d9c1bc437b86ce0dea0dec1a90379070e0d481c2888b150422244b3894212ca257c4a1095d154e29f85528e9f150c3a7417f8a8a05fa0c2c54503091d462a187508e9b150c3a644498a821122221c5410885111e2a08446838306a40e041bb835206ea408c829102113fe43684fe8f4721b43d147bf90da1efa41dc86d10751df6454877c8f5322a43d448059152201242dc8af10b520b6457882c8f9f22bc3e74873915e221a422c89d10891e8644e87a0907b22d441e4843916a210a41fc8c1107d202e460880a9037206c44a48619036220a41ac81b10690f9e43083e68f3321843cc478f90c21e3a403c893100d1eae44987aa90bf22b442f4775915a1dd2438c8ad111d204e45688128acb21dc2b2485f90e2159242ec8790ac9216e439856489ff217c27f483f90b613fa41ec85d09fd0f9e41f83e68f0f20f41f3400d8f0e00323bec77d0019493638b816724994aae2d981e78356079a2a6c53f0a9906062a28180a41713bc2a7c53f0a9d12de29a84b68f7304dc0c947538a861d4a326c4930f7117162e2864c8fef00ec3fb47e7835a1f9a899c547226507760d881dc83b706c40ed438b86d60e2a1c8c36b07211b0625386c0821f12a408741d9836207620f7c1b303dd12e625184b887eb0dbc1fa438d86d60e321c7c36b071d11762a3845c87570db41d54247836a091a22fc54708bd116e2a3845a88c3151c23044638a8e118a3afc5490ebd3b7e0048ede855306dc15442ab836e0aaa153c1b7054d0a8e0db82a2854b06dc15241978a96065a0c8c54b0321446e2a5911a8327152c0c941958a96065237fc6ff241518ee2a5863aa553037401552a78be21c220ccc54b03314a961d184e4a54705fc27d8444a21713bc29f814d242a442a950c03f01154a7e2a383a109c94a763a5870d0ee61ccc2f8929b8d861c2294bc5cb077d47b615f82c120a546d640687c4a32b0f2c2724bab8d9e2eaa89ec53323f12e963678ba4908f22ec4368846975712842998baa9e2b057c0bb4bc98b3e17e25e2c70d0a661cca5d8c53f1e292eae399812123292ea629f91b4974f19ac9044ba58a663c625c6c1372455154629f855083af1d840eb48bf8a8a04b40c0486b8a5a046c8fc4827942e046c5e147c388de49720ebcb9d17261dac3e18b3d10d60b545c8882724b62e8c29f8717066a075c26184e70e9e2f0c45f828723d9209e29f8b8d171e0a1c38b833503ae0d5c26188270e9e20a4464471b8e3a1c6c2c0486b97261dac3e18b3d174a2e9c94b8bc9050e0d64412886d10d6444c5e24ba78a4e14fc5d5828706b22094436886b2226154c5d484810dc614dc25b8ba6974b149c5c9853f0ed61f0c59e8ba5252e2f2489e8bb0974b149c29f8bab174a44f614392590a9922ae284851b0e9120de45588368963128408d91f9227a12c294cd215028d2f1625d8bc4a52f0cd438b81d7098646c2940c86f23f21f0641487c08f7319b489446b79182150c45f874e83af) (ReplayFast.packedGroup 6 0x2d7c292870d274e154aa33c50d0a021b943a443138a1e14342808313058e1d249028b5723a6139c5a84b79838a152c56c4adb84aa0714287850d0a9603cca3393bd15b62de452c854b15be059429392770aa52de62a3854901aa2de45bb929514e9519e5b2945c95b7151c2a58adb01aa2d72a32c14105c52d962a581a296c72da45b2846916c5518e43087e2a8c3015c073545f9d5209d46fd545d9a2a09546ce545b8c0a0ab42a384dd0a96026c07580f5046a068c6978ce30fd2015c8b180e7002251646c281c502aa022aa2cc0350375515e2a494558cfe1dcaa29c881046939762a581a31b6137566ea8e5d1c4e082c6e14e338576418a6eacdd51c66083c6de4dd5840e08546ea52c986864b24045544f805e44228b2c591289e459431354518b62162c9fa944f806a4422a26c3cf22f9512e2ab855f0c4d512604d8234a88f035423b929d030551161cb846f0889510e35d82a6a83f00fca0f4cad995a329c2378cba99471204651544188d611c46524ca388ea121c6514cad88d211ec656543f8c12190a333c5370dc647fa318c667074e116a1c3c53507d212443188387086550f61e8859d00860e42a1dc03504164acaa1cc4ed08de153aa06c4ed281950de2768554a86b1304267854f23be0602a19c4750cae50c43a684c3099a153c9938442a8632314463884d23fa110c260854ea85f149c8ec8550a39b17b438450d98d6a473286bc70902ae40de021859d07a20e3a819d0d921221a3c86b4ffda06e3ff434790328193092c02280c89f6f226c4344ee38a6e14e48c24edb802a008c0614ed99db6082c0ff82171db13b6e76d821103f23b8a76dcfb71db550b600980c4a85716940ec514189ce450293cd27915054e963d2886ea593066c0c951f789ce4e9285ec0bb02053c660b28f18a0a33bb4964504d811212727dbc20520753ece9cd924a9f3313bc8fb417b82f63ecc82882bf1f313ece15e82bb1f6d05ee85e8fb3058241320b9c17309ee05ea522c483091a2912a14c447284f13cc2a754258a46153aa11c5230902153aa10c047283f0294062523390ca210c7768527246550761348226a83702a4062541983d6451aa0bc1b30362089aa0ac0490971504e8b98232a82308e4a07d40724094f0e9e18864a81b14942a7540b89f2110aa04c16d033d501e2838509062150160f585c8a8070e8422883daa80302ec23f80fca7ff1274324849a87e30fc401553fd88c2117c270851903314fee30683f4a7f3011c25c5143a7d2065c0ca813d22854efe02293bea7ef13bc2a853f58ba24fce43087d6a7e3210c96453ef8a2e10ca9f6c16d03294fae27083d8a36b46d417853e982d204ec0c953e78d9e2242966c52125994f969b88376a56305a495853e38472098a989c0b926254f864328ba8a3ef046429391f724954f7e228849aa7bb00fc06253db88d24f661f08446a7af05b489553d584720c2a9e9c6bf054d4b1e09e92c6a7a30d0c0cb53cf86324ef29e5c62327954f3605d853102f14f2e389873489ff13fc45d518da31a12ca983c7230ebd48f6275852b0d9e48f498353c98c6e09929e3c4f50aa14f161e384e48b7b16f42dd84e4a787210c20853c1a74e153a9dfc5a504b207729dec33f277708e418853b9847209729dbc2410b014ed614691870fe54ece0b2853302f14ec678e8ebb01ea3d829d7c48d0aa53c562938f149dc3046477053ad8f12189a9d5c16502f14ea63d9922ca74f1adc43153a5a3be4e229d1c073028d18d629c863508654e8624180bb11254e5e072912ea39f4c9c22448598be20f52429c52d272e444a328c65117261dc45cf4851825a057c275811b0a5a214c259885110b2454c3e091cf02fd4e7e41f87b6a62702ec05b800d86ee20d40064bc1808a030a495c0af00551e1e43a87868ca32e4c3b6865090b70fa440ac0e508c519465cd8651141d194e3868baa8ca34e7c5e08a83173a2e845c987690a5a046c5d488651dda05dc296811b175221942eb84b30d8a3bb489e928d0b260d9c43191d109fa24ac5d1931309a2474c3a686530ca2216c40a833aa62714b408d8ba910ca175c25986c310ce1ecc770814900e601d459e93131729472e30791caa73f2e6c5419395141d4e7689e939ba2722ea29ccc11b0a5a2ea49cbc8651dda3c529cac11b0a5a057c5ce8eff9dfe2ea29c9c29d0b014e461b7851ca71f01ac1ee538d80ee04029c5c86f0f4a04029c4c5210a9d4e1e36791e0a70b172c34c538389c606629c0c5b90b3616029bfc16706721c5c8ee45ef8bc617bc2c0537d8b424dee3048580a6f321743fe8376a62f035498b8446a6ef0914188537581aa05fa989c06b028a4c4c95e5373a2d20dda5e0d373142613bc5e0537389d6139c50a5371906a1f5a9b7c6750cde16029b6c15f03014dae1d584e4a6d305ac06c8190a6cf1b3c0908fc2a6cb1edc8a9814f264b4c940bf536380c60eaa408c2f1102222f29b0c33122354d7e78a91390aa14d768fe8550a6b704e4047535981aa3da29abc7250ebd4d561d0845aa6a701f409c8152a6a32194960ceed234a4b029a7c4f908214d3645d91fd0aa54d2e03e813902ad4d2637c86c0a68f011c1c6534589c605529a1c51908714d061cb928aa67f139c77f854ea59b4b34259533d8722168c21c533b83324ce606c80df00554b4e24883e925a5)))) (q (q (ReplayFast.packedGroup 6 0x7143f382e916920ccc19a8ae285d306f42a4854b0699093e189824f064602846de82e91b9609e41368ddb28b636ea174c24f1b7a0ba4191831d0652093c1898dbd014202d43f38b751b760984a2d8ddb28ba09dc1124b7584d209c46db8ddb28ae16dc14687f510e31f748bb431390e20c4a5b7c6b50ff60a5a438c329063a0c8c05081c50fce15242a58b5310e229645378a7f14fa059c19987170a4a4772438c54b15b21f9c4388adb86662d22438c15f0a4e1f9c456887106ad1f9e2a4854b16da2b745b78b6916b629c42dac5330e264a4a189c24f064602844388dbc85d30d446e1424f8b6a0c4c05081b9064602d413087e7049e0ba23f3c06b09ba152c56d8d908b6b0c4c15680a128b21f3441785b50fce38e45ae8de101d209a469d4b5d80a22de23f3c26b28d637822dac31301ea0282189c3230626152c0d18ce28627028405a81b90626186c19182610b6a08ec3f348718a9603ac0d18d2e8fcf151c2a580eb0346518469747958f9a45cc3c7c60128910a56173829486270c4c2dac3230a96068c6c843138646152c12782e9034636b2174c25110e1093e05081b906520c8c05a85490a9608b4130945b01f239740d18da70d421dca0dec54b0b6902861568b7501420c8c194831305d2096c12781bd0f9a45cc3ca878f1a16387474686611aaa07943f3945e8f1f096c0de87d70f121f348b9824f10e2180411a809f28ae025c2c8862707ee0314007803f0f1e336a438c54b16b91e56156854b0f2a21c45aec1a31b1921c615681bd0f9e1fcc3e691730a922d74330887119ed2d765ae85491a8221c61a89455051906f60dd81bd007221c25aec2ad03ca151c2a4853d0fce17ec2ac8601037a3aa46fd87cf0b861fcc33e8e610cfe46723caccf11c6e380c33085910c0234ec0de88810a791e3e2a3854b012e039a29ec09f04690c4e1898d1b06262dd405083290646096c1278e371c0618042c882ad005e06ec3eb87890faa1e3c3e691730a8e08d400294570c4e0fdc6b58e27028a01ec1d6853d093238c2189cb7501420c8c18982e88b6b068c6d04313855a00bc0dd87cd105e151c2a580ef034634bc05280e7009a01840f08d8885d3152c0d18d1481430c4c5ba8e2b01420ba4156802f03761f3441787950b69210602881e68f2b03bc6a282711cf916d60d4825f04ba16d473e945d0f2a03bc6a886131a6d1e5607d87950d4239c23cac54b0a8e0294073804d0c12152433e85af03ce37d421493de8b6b16d413b8e7c8b6b39f42a385490c12170c33e86a101de03ec6a642e9814238ac18982e904be09742da8e7c8cc3151c2a586608b6b33ec2a3854b0b6a2104330c0a528c116d62a384290d42126a174c0a116ea0ab417482531a525174693858b037a1f3441785b504d6345a2dac5b303ce01541388d1085d302847158b75055a16d43e787f305d116d60de85911cf10ba6174828d0cfe151c2a48e791cfa1a3c30a867d0b7239d2174c6611cfa09bc73440a19c562dd42a3854b1a3e028405482e90b6a039c02b8cfa8b6b0ab45ba8e2b1a3e359c050825305d216d414687950cc22d722dac6850b6a342a5aecdeb04ce39a2438c5911af91e5673c8d450b2251b43ca81bc908335140798e708b6b151c33f86850d1216d424e83d31d4119861a88e4e8b6b1a2c3428e9a85d302a4156802f03761f3441785470a9603bc6a280e704d20134a3440a196ea38ac68f831304be337c3e687d5105e45cc43887fd19da028417485470a96198407780fb1a9a0294073804d00c22de46fa44978c0a08d2174c06b0a8e13641eb83d908521aac24d40a19cda00f42cb861b014216d41bb88410d16125c21482e8908316d42a3866105d211cc2448cc70c7232e2330c54708521262174c5470a960ba22dac5470a960fdc24c82e90a7b151c241846d08fe32aa24bc5470a9619fc345849705d3385468286050fce08d46a6809728c1028673683ad06f20ddc250852907ee14f470586050fce08cc11a8005014602845bc85b50d161044420883f05d239a46a282731bd516d629e84d90b6a11945ae83d48b6b1044420814f107e1c5c330865d0b6a11125aec547090611b45ae85f5198d33b666f82ad008e10bc2d1838f075a4fd46764cdf855a06ec66f81bc99db168c023842f071e33b430287cd22e635e2676ce1928de33b29fac58b0d1216c49fa81bca8e31a242d885d0a8df0f3407d8e1499db33b41e88e189af308d404b80c499bf162c2cb8583005a00bc01c8e6d085e0e3c66f83d11af1359e3fa87f122c645cc0dd81bd000600e42ac85911afa094c11a8d66a8db01545bc487b8532002c43d546ba2ee07842db80551c7209c469d546996f237aaa09d4130f99519e3e6882f03c151762dc85470a92182434e867ca713029403080e696f316dc0f34b758626152c5ba83231b8d2dde317858096eb068c6c24b4f80aa4aaa189c3130492092c68f431386262d3c68f4b5d8a8e2ddc2368b74969f51742a5832303452b6e0ab81a0862709541898e2a910f154c2aa84f309821112189cadb038a2de4189938916a6059c19c818322a6218c2a38b4f16ba221a9c4c54916b12d7e2739388862707142a48b59038a2d4c12a8259038a143c286831306620c445a443138a8e0c4c268818522a6218c5a78b5d898611dc2aa43138a8e0c4c5ae847728ce) (ReplayFast.packedGroup 6 0x118422f83a907e135462a6848710d2226c34d4d4d833648722a2c46f072e110a264d1530a8a1c4c8cd8167099220fa22bc51d0162115a6a2c05d078a0eaa5dfc48308262efc5af4d33974a13f45d54d2f82da152c38f85390a39348e0b681909a3f0f84a224d17894a0db468ac6fb09c924ce367918c926324c431189329a234404857868522052ef60bd8fbd055e3e8243bced9177a21dc82182091dd534161b5836d07b12f1e0b389c78672270e3a789c189a206022fac36b06da17d488b463588ca216431a89c108d211ec4e149c1938e11bc4e0463586d60dbc31a4bbf908a21a25deced91df241240fb906c90b30dac1b688589773148493b8b5e975f05942804bada43e44e49254aeda3ee0602542c1c5045522be7c382b71f011ce686190d3055e4182398c9a306e626b2309c1c50599124e24292be85df124c8d942ed85de13f4176450f8bc24caa280c4eb115d093e39884f50e71030e06184dd0a02143428780a11b1a093c5c8830f02ae010414d83110362151c5cc892f01aa090c01580571a89093e1278a83252a2e72280cd8d018606f4050850f0a1a194468f830f049e34145078d851739093e2a48ba2818702842a58ae70c26030c0508501167a143c2868549150a057c5768bad175e149c2a9886322a6053c5dc8bbd01aa05fc2678449088a180c1f08ba31a0a4c6c1888b9f049e35346998d110d5a45946aa4bbd8142151c5cc4bb99c5a348c0758182975f02845ce4aed96ca184c0508501167a0d8c68b8aeb811217dc1154a8581422a0a309c0c30142140459e8b6509ba0d7c309815901122eb468a8d911b4e03ac5e38d2f0d5e09cc11240c3814213740618d891b2e37540ac86610662151c2a4854b15da2ebc5df8aeb177a36c45424baf8a9635445734aed8a8e152c5768d5117712eb62a38bad177211cc5d74bad88ee12245d64dd581860d7c5b24db18a4e057c1744dad8aa6477c0c14d979b1202842808b3d16ca030c1af876f178e369c6c484dd02b219846c880f31a5d2f1e2a384dd209a0562309cd8d066202842a38bc7173a283c198812d09de365c5cc861309ee511a309d1dd0aa213ec431943322a606143b88612978f151c2a48a19178e2efc09684ef01aa11dc94e81849b2f13d427e921a9b1b02846c64d898142030c1988a0f173a36246c6c54b15cd36260508d85a5062a0a690c7070455030e16982cb0d762d941b180a10a1e143426e854b033e055c01f80c3004202a418882aa9a0b0ce45c84bbb8b420b4a280cd210a0234a46ea4b65837a02845c94393808e168c1c947e78cd219942c0461381aa2eea0dec1bd16ca36720dec1bd1a0a028426d86130e1236c46ed8b3c8eef18642c04613837a028416487071baa2cf20dec34f1a0a06f418f84db1b861c246c487e705920b94156822b0cc2365c30982fb1b0a36b46af8d2f1b1a16443bb4d97869e06f418f8dc30a92136c38482c9044a08ac02d8d05007e362437486eb0ee61364356839307aa0232309cd971b220d446d041ab8356184a20ec41d053136de02d808a99b70114a1541bd99b636dc0de4db18b3e01140ec4d8989ba152c6bcc1a302a906f61a781bc9a0b35e46fa8b651a5e34546d08d8904e634126c4c26d04f209cc6c68db11b1218142db944910e321c43f44dfb910251626facb651b2e0d446c84def875a51426f5c6050465379e35a82989bc3082c59e4ddb9a4234a42804dcb8f521fa26e3c2c90e11370e2a48dbd8be61dca6ddc70705a135f62cf8d7c9b6f152c2a4834f069935e65b28d789afb088402081d89a53087c6944b65869e2d926bccd1501d6364267dc50f0a1a4eea189c23d047607b418981ee99ef08ec0154cf18b8607ba673c3e10e1a50ca280c50119ce36f41068cf099cf084c1038ce68a03389c6e1820919ed02862808cfb014135ae1e9808e99f707c47158e4f042a084c0fd8e7519f634a46f54d059a0a36420f6c57303da00aa6b3c5bf03dd356602d805704fd1406191831d1a8214026a8c0d51a5d350666d85490a9634ee57d8c230672300a280c31d064615242a5834d0a0134de3da82969a4334847138dbd03ea3782690cd211b6e081c6f34d2183f607cc6e14cff8b1e462a280c3290646028426c84db09ba140469b8dcb0492095c16482551c5a383c7468e531d22481469082150426515c2c68e8919fe462ca1e8e829a6f02840f88e2d041607cc1048e891bde33fc694c5bf1a4f016c0f74d0b8c0208d2682cd8903f6365a3f3c54b03411dde01c8776849f02bc68540a19a52093c05080b50fce341412e81c50a1a143c9de8d271cd134a612787e706be3672682cd05049e1f9c0508e6904da0d7c6c880eb1a5d347e28082c724093416682854b15b234a46828d1e9a531f9c127850d0a1e4ef46828b489a4f152c5a48ad91a3f152419c8b589a0b0cc411d824f038a342c6828dc69a17151c2a5826928c2088a682c2ad014251643e787f30fa6201c12787e706c6071405a8265069e34141358d0b1a3e03ac71394651a2d347e69d8d511ab2346e344828c9a17342c68bc54b033d342e10f84dd02ad3416112945d050533b60f5822499c713b463a4cdb8a96336c66fc337066a2be266dc5490a96304c1998b0a96eb152439f87728fcf093c5b28d9c8627007c2c042e98e1a4772127c5490a960c8c18e8329049e)) (q (ReplayFast.packedGroup 6 0x1bc2460c337103a209446091d123fa4f1c2655525811a08a2a91c0ed0aa554864318552aa3f0e4421b551d83d608a290ad2150291546e2d086f0aa331c9c394850f228e1bf438455178e1a1cd2792cf2501ea3dc2a8ac4a9094e0a9aa89c5490e4a4e4421c84350b4648a2369c8a30da536163a984cd1b0954461f49122aa1f143c115550d8d86478aa85c6f30bd61c2242ec6c50d96217295ac14f22a603540c28183099e4ad2a84c67b1811475e24691d6aa0f0224a8451d7a3ae15522f3c5e72a0d54269f58156aa0f176c2c05391894a4e42a82c5250e69540e246855498e711dc6394c798912123463c55018a4a1f92a7fc5a708753aa60db8ea8a9fb01fc0ab445f87d2117aa7dc6410e9153e63898525290653de7898734895f148425754f58952129c15554f3891a11dc6214e3983d238e2a78c3e9092210e2a77c08902ad53b624a86b08c6312441c3836d25710e1e251854707d212443188386a48f151c923532588ee03540a7915309fa13e499254eb871212e298dc0d52635436606e90d8a62f53ac23b9316a633035498c54eb899e1122a74c28900ee3be2a73c875102d51b61f4848f26a9509e3e39153109a218ca138444870f0e1ca3652298b02451c91454e587c2538e06a9324a9c305fc98b84f7029e218c90554298f8e454c426886328514c2623793092871489e26b8139244d537e0ef864f04fd53761d384e4a6bf149c9af504d89024132977c77b25de00aaa6dc6571561536608d84b2a9af046c78a52af8c9e48e43af439f873e4abaa6ac5a32309534e8d894c1a9820d52a68c2391fd1533e4568356a99b121c2aa54cb90361f8aa64c397286e218c0a79322a98f4d7441254c5903e0d62a61c337154d530640f8eed24e5337e19b8cde9f6f3edc34c54bf915a0d52a5ec15f1a0552ee0e7825ca97307f45ae54b786a23fd2a5ac1b7036a0c2a41cc83910d152ce3619206a96321947768f14a95f0a04a56c06103dd52ae2d185a123fd213e42787cb02fd52a63118c16a94f071411c831d04bd52969208734a9471b0c25e54a1a7364eca499c52b1265486e292921aa93f015c015528986ae4a240bc549d825a28caa4dc0eb02f139a60b78e68a67b4cf421a54998106056a9a3c423268d228e42f88a2a92f0a3c178549582ce2f1a3d6c1070f59524e9038c36a8eb0c74a3a5491851e0b42a47c58b03855176a2e8864a91b48dc1ab47ff868e46ba2adc2990ab6070a3d6c7ad0ffd48fe91f8182a91702ac1fa51af863a4f52025c385235e4fe4a0a804aa3df47bc0c054898c4614cc05d848502f23a263de87c1108a22f4744534188ce4d02a43c52b23c13a6e3898e9b0e654c269848866a90b0fac1228618a90714942a8444f889e13928dcc297237208d2a40c333182147d629791f4a8ff49040bc536581aa0f849b28178a6430e54990547d84720982a3dd1a109c951e61438358a5ff02ec97f93cca8ef046c50d54758472501a95bc469256d51ce1998bca8ddb0f84a3246df8dda1b7c2c0546f88da44d2a36d1470a3951ae11682f2a8d3193c9ab546588da1112a2fc1d104bd1e461b68790a8bb4694127479b8f360402880c3a12201516e33686b0926704744995457819a09eaa2ac33718a95146235928aa88f0ea403454418c6616a4130542b808a4532a05d05321760ad47dc4811902247829fac51108c54f2e11781eea527159c94953bd88c61a9c22e534f811208a2995c3cf079a08ac994c04926510e361c6838b22fa010c2ce822a9093212408042f7835a06bc17b5315838a0b4a987c3a909c94c1e3078246882706c40da825c881f103c2798412a597303419c8c54a57f07ac2c052ad838a097294ec3cd25594a4e2b78642a4a30e9404083d8a1c30354222408b80ae022a86ed09521ba1a24870521d8b4e011c8c251f78ad615dc32151df874a0f6a8cec4692849463611f8310a317186c131514d8b52076a8a0c6c3051e0b3a891c3a908c5445e2d88874a21f08e413e5103815e0a0a880ce2d08c24366071802aa0c3418411550d380ea3012861cf1323c143060e78264a14f18a42c05061a61e0232826c469191940ce4bd897f00553ef61ec931507b93e860bf80cd08c53d2602d808e9e53117c23183a1093d3b66a1f93070c853aa60d882ca9d4307341694e19a35e054a66fc33318252c5666f8e1916293a6e92883569d230a1459e4e8d850e2cf2744c7351d0713d49a74e7d8c46093a73ace351d3e1a247534e71a1ce41fc17390c083bb091c2b481dc9cdb0db425284e49cd30a6c0874e6189ae054a72ecf49095a3ca2087c135021d394e26b81549c9f07b40f74e39827201a271bd09d214e12b47d44e198666386247dc80d05e123e647c88fb005538ce47788eb005515963c085649c630b4c16586bb055538b606e91329c572424486802a923f247c490802a9c4f0d149f64e1d866a2a9a70cc3351615385610593f49c1f45348194e0b8a5e4f2a701c6cf224507b60d981ec995b328c6564df588ea51026edc2b321b1375629091409b630afc71943e786d20f9a6cbc15f221d345e2a48d16819302a406441bf835206fa43cc03710f1364627385212595353609b8d4c9b1b0a7437f4d89851e0bd41168263058609826c2c65728161d42429c12110a53556386833723b92f1e178880f101a1f244618bc687e3) (q (ReplayFast.packedGroup 6 0x152428184e5072a1424283834b0ebe066432780cd08b2310ca7991cf224d57d61cb8c2ca6cb057c05d846d26c948fe6288769247d57ce21c8c38abdf1d8462b523f8df62c1c91f95eeabe313e41db95e9895a1cca91fcaa30a4e307c0af911310ca3bb40bc886322a621bc91b8aa302be57a491f55ef983e2a8c37d8b070a4e057c2a48c4b0946068caf488ad2a5e0d5c62182850cf6056c0aa8b552b8e138409a80831c5a40caaf4caa30a4e0cc4ae493570e4a57a2af6c649187157ae36195008967052425980750d86455c61651a380b201748d155e9a62e19ec621521b82ce0ccc90d52bda57a2d52af3c4c52905579603a8c2ca66f14e43209336abc7108ca10558b8b520c2ca0382c70d7646b482b519982da1c941a483109ef716dc302958a9ef346640f34ec39ef63b0c1d98f78abc30d2c072875f0a2e146c23184e10331460e15991829b7b36f438455df826a0552aeec25d1725576e99c826d27d14a6694c8550a3b347645d455d981d20522aebc49b096e1272aeac0a70189574e0db81b50629574625382a88817102c34083b6ab9f00fc0a955cd8eba09faae5ce9117253cce79980e91d9d57261998c0eab8f04e48d3548ba9161472ae2c60128a620a2ae1c3c900ba0eaa913c135244d570619b815f0e1a46c48f6c4d11a0544568f6911521de1a0487851eda1e643dc34690f8a07f0834100903ea1ab43547dc50bba1760acc15e904ea177414c15b90baa1ab47b486a52858a5a4a12adfc47926314d262c091470dba0a749a4518385c2460cac9528b829e474494584cd0e9956f627791d2ab77159c2df95b98de21c22a12cf1328492f1e38b816706722f1a9cec1192739559629995649dff046477f55b78e260c32ad6c16d2b59531ea638356a6bb130c9ae48a385ae228c36a55b58d862f12ad9d2a3051e1b0c16855b1838a143c11255afa5ae1602ad6c34522554f5e1a593d6a5e30b54a3c48118e262042460c81d118222b48e884c325e14a4694889c710c54e0e9c1875eab57135c2548511033210cc21c8047267156a63c187ecab4f135c0ab530989da0e5c98455a5817e030401555a3834e064a9bcc36726f152de80a94b7200d10762ac8563083a070a3bbc4a5094e14442898776ab4355343af453d8c0214f2418c3cd07151ace35984ad0f0a20c436a4da1856a0ae47f04d9f9b42367c272455b8fd2458c3fd855a80cb019c0f7806509c9567e19f91aeab3b31dc2398c8aab3709346be55999faa3fd40f98fe2ab2f03b47995595820e049aac9c6b5052d56462ca82c100720702ac7c58b038156360fa81c08fc71f8c3f7958b83ce001411a5589a842507c1eb53fd869619ec07293fcab0f0cdc45a523189e248c2ac2c169032153960a7915302be53929adc15526b6056a03dc1070249014e029807aab070fbc2315563867e558aac0c8632aff195cab64ac38a42148c2938ac2a59f057c9678552aafb019c0f785bf07b13c6627386cf1e3155ee4328552aaf314bc9e1556ba35a076c2cf83d89b5b057c6d653c387c211a431193c30aa503fe9d280feaad355a4ab54841905e1ed44208561052d55de89c913caaeb22ec8fe8b5eaae70104ab8c59f03b54f4609b819b27a155be35d82a4a0a314bc05d9051276506ae2c481ab06ee20b43ed512788ee4ad21dec4c5099e0ef2881d103048d43160b68725224e48220a1c4f1099e050c1de506383f645da6d3d0c520c60abc86a4da59b4a369c28e46b78e1a0cdc0af91ef06ae134435b556d829e4744a9f555b8a56555282bc4b90de10776161824905fe556c154802103b94116822905703fe40f2ab5cfcf1fa608547ed4f9b9f360ae482c5569aad2082c103900eaad33fe41078ff2aacf08bc9b55565823222d2ab1c31906c5538e0a7915329c546ce24791b2aac3148c241855289e7225c44f814f23fa154c2aa84f30982110aaafc4a3094e1bc2a9fc449088e1334979484f88ee4c64431953f109d5576009800f054e15c40f7555b8026004417f8249048e15dc154555998f231dc2458c9aa4b30a2c92c93aea26f130c89b55578a4e1542aaac11b1169554e0b38333030554ce19b95329f4304a42708fa0aaa3038ca88554fa87a10ea96cc15125b155362f585df24194a460b3871725221552a99d1d122a654ca98cc14f22a64c62aa5c285271950a63e39429109a1304224484f8aa61554279884ea56b14942a950e1a56a218c870518f8dce463aaa4c2d710652c5666f8b14895f139c257431383660c4a911c4f124454cbe23c932e90f706bc43d4d558a4a355289dc1ad22753c4678884b6aa8f0fac30c50c38a4a430ca415545858e550e35d86f0a61b0a242e68101077a03341ca84cd261a118aaa0c52529ed271e0b391d122a61c5c4e352fb866e313a870c0d508ee54bc2aa84f709e613040c192fb21c1213e262884eaa7f13dc2a9484f81aa213c223553d8df654ee33d952aa62f035423b952f0aa60cc4431875f22a6053c3279316a91b5234437553980ee4972a9bd43d00860e442d38708aa6b11dc95a55338306061427e84caa86f1224a1b553185aa0d62a97c4770aa64ad44314ca989da139c654552d8cf2118aa13c2d71841457e23b80d509da220c1cb8863284e053c8af552b868e4d5aa94c4750aa51ade35b881caa4f454c8e887510ea613f44e053c78b52) (ReplayFast.packedGroup 6 0x4a4271922d05b612cc5aa55fda47e312c1f88c0f1546036c518811b1b220dc429384ef0a9e219c3d986c306824bac0948149257b01ac03a8073257a30b21f8caa301b628c408d852709de4a042a7419598a248fc3618195181e0fc4afdcaa301b628c429384ef0a9e219477695e582ca4f32967c0db146213bc55185370a6a315c8288c38832b4b3c60f81950ed231620cad2cf183e0d04975813d02da06540be95e4abef30e425b8c2cabdb14dc28e55e5983e138c27082e509461b0c4bd897f0e120d843b68c570e1a57ecaf295f70b7257b422e95fd0a6a491c8c79146abfb127c1e684bcabcb172c628923f1546036c518852709de153c433883710c647440a786c312fa25e462195d72bca1d3426686f50dee0cec2219323102e0f8c61c8875096e164c1db8c2cabcb036c518864f0506359c10f91572bca0752afdc70d18a248fc55180db1462149c277854f10c647443a8864f2bee575c87155f788c657b62829204a59f314491f8aa301b628c429384ef0a9e2194776834f034e4b3c7138c0ea59f1b0c5518165279a0fc69038c3881b7036c967834f07e21dca920c15f1aa940ce9208bc48fb314cc19b815f0d6e57046cb93fd01d60afc3ec818287e331441f884bb18950fc6551852707e22f5c27391130242457443286c31dda175c8fc8173251a303c05a80bb06e22e7c61c8321266d19d63db8eed23a221943a784c30aa10fc66288675181e036c62c83f108ca4b3c55185270aa6218caf680cd2a662c1c07280df01b240cc24e467581b631641f88465259e2a8c293855310c62194776880b02ca0cd438b82f32bee05e45cf822d065219d2819c0db18b20fc423292cf1546149c2a988632bda0334a998b07026e39a481995f9810a055aaf6d5ed2bef036c96795f5869e1dcaaf6c0db18b24b3c551852707e211942a98863101657b46078165066a1c5c1788b9f051e1b9419482ceabdb57b458395f3826e57be1a292eaabdb036c62c92cf1546149c1f884650aa6218c8a9834f02fa0cdc0af81810346573e094815487e34b3c1a780db18b22a8c4bd897f18a2149caf68b0703460cdc0af92952a5e47746aa8c0f18861c2c62b8e6924b6312c889886310ca454ca9995270bae0604066864f2bf604a491f83f12b9e3ceaaf6cc512bde0394af6923fa47e122461655ef98a253ccaf6c0db18b24b3c6288aa30a4e154c437923710ca3bb443191d110160ab40a095ed06620d1460781650e2e0bcc3a8835506ae05e4302809b100b08d414287e9100a0b82af6c0db18b24b3c1a795ed181e0cd48718b9f06521dcaaf6d2cf18a22a8c293855310de1e9409b897b12fe39a497580cd2672055c035808302020a145aa53fd82be0cdc0bc87b722a647449b684d125894b3e1de8c5090bb51fc3f243bd877a307c9678eed1546149c42e93fd02f1544e0418156a7fb544c9fe8c0eaa27036c62c951327a22c1aa89d29515454ff65518b9f016a149c96791a501b6316418c823904c619d430d951718ad4cce3759204a59f2a8c2938865110630b42a9923f890653cc8978c3890bb2a8c0af8165160e353460743bd9546307c06d8c59077a303c94a8f17160d0ef660f80cd01b631645518d4d067e2c1c1de876d18ae48fc05a80b9017602dc5cf8c39063208e412e82630616501cac5861b0c7e18bc42e9205189521763868aa302be149c2a1897b12fa25fc4bc84a109ce2eac88992d117ae218c43284d1026204cc14e91d1107e46943c185810e9a1cbc2d7860310b948fe06d8c590e1a2a8c967948325a2218c437812909a247443d281570e9a01ac32780fd0912120ca798c2d28da30e21dec3bd0eda315a1decd4d160e033455192cf29064b4491f8867025220dc0ab806b011230b424483bca59f2a8c29384c509da139c9678c2d1896120caf6523f81b6316438681f1154625f44bc948325a2218c433886f0252133c26881310266474441b87a502ae1d3403580890b6230b424483b901fa00dc2c480b7266519d655180b501762e7c61c864104c5036e06d8769183d19be2de85f881b71d8406d437f85560b4206dcaa318a2149c1bf8c0f01b611942a988651dda05940bc80bb187202d48d288630a7e48fc09b8c570e264a8c37d87350d8657dc30d92051896128441f83df0876055ca1e870886ff036c91f813706924bac1bf828501ca2d54a77849c86ff48fc09b834925d603345518c510a4e036c232855301c321bc3d28ee881b72a8c62885272bde303c06d855310de1e9491f813706924bac066866f01fa01ac0ab40dba47e04dc1a492eb02da25ec4bf848929e630b406d80e106fe120c61c437f874215241f4946d0ce21d6c33a929f0a0612a4914802b06fe02141eb53d781fe154a337d23f026e57bc607834925d603340b68aa318a202d405d8c3927ae315c37d93572bf2193c431886f029e1e943378ee9247e0a1407a93fd16aa075462180892bea1122337c97b091253cc61683e90cde19d494f85032a254f5e9eb8b9eabdf57ccaf755fb816a2a8c05d8b9f187219041948539086e1d241b886c3095d47c606680eb23e20662af9caa302ca3144293853f247e04dc38986fb2bee57e443188651dda46949d98735254602d430d86c3240a312c250883f07be1004af955f9a9064ad488984ed189630b4251929f29e557de628923f026e))))) (q (q (q (ReplayFast.packedGroup 6 0x2e2c5404f1b89e23c6a932c1b30362089292dc4df0df24bb2918cb3f2acd1f460af8f150fa2060290fd1392799455616b8f88a243007c014813f1cd94446838820b20cd3ef681f8ee69ef305fc43184c50a9d3cbe77693cc95033cbc54043878a6a0e1a5dac0bb17692e2e08c8b8a9eb314b4aaa4f578a624d925c5c11b17153cfe0af812d249d212603a884924613cbe08e8119150d1a762cc869d0c893ae615995929bcf108c94e4c598b661744a3191548daf1cb436b4c5785ca0aaa3c2c03b0f092106083884098a3041c6f34c4b8b663de243cc4ad115221e2621c6f9054d30e61d6808c985b1fe43f44c1fa6722252607c2d71dc123260af8527299d1f2e19b95268f8f1f2c46487c7109a035432b953e8997230c3e287170996466a5ebc335285d2e7e9b881be96ab069c0d1813725d522d6296811b066622d2583d2c709c92a8e1cb8473089128c69d2954a92ff1a143478ea292fb057c8f7835709a2207440f91d11dda49cc3a7497ba5e615124bcc11b251922fe09483312b4522de19b928291274e6c8fc48478a4e47e2027c04f025e0522409c12d02be0cdc89043f1908e1cd21a9c16d0a3907060e293b8828714b4a6c407182862f5c628800d00e22a8c06d8a310a4e13bc5d488650bae536462586eb273d051e42a84fd116d050e0068aa301b628c408c814302e602ec07b8c39028e1ecc43383f0828f036c5188aa3023200342328071028e0b645aa8c5109de1224a7992cd185a0e8462585f702970df41ea414381b628c44498aa281a3046416b80d102e61eec77687b3103e051c07d835881a303e407b80cf86b249b40a3400d80e22a8c06d8a3112fa25e4628852709de487c43285d729b2312c0e08c39019e03440a58bd702322eb46078341001a1924616400da43e21bc3d288670f6620dc27780750292051c09484cf025604bc0a192eb07721624066800d017202dc3ba882b06f5052e62880db14622a8c90f886500e2149c27785d729b2312c0e08c39022f1bac90340d1819e01c406d8a311546314429384ef243e21942eb94d91896469460f81a7022e2f5c068814b181e2e7c19491e118ad052e18e8b9e822f036c5188aa3243e21bc91b88670f66219477684ef0a4e04645d68173181e0b5c0a5814701ea04a49b0835281a3036c0d380710dd64082067c1c11872036c5188aa318a2487c43387b310c6454c277897d12f22c1c0cf812d02be22fc9ba817f0662310c06680d1019e44bc616807502920464088811717ae1df43f48b9f0dde307c8f995c904620c74a6846ef86460d8a0e0c0db14622a8c628921f10ca3bb40e0830f82be4f320e0c0db14622a8c628921f10ca3bb40e095e5181d070606d8a311546314490f886501763bb40b98b0702da204c0e0854b222201c406d8a311546314429384ef243e21942eb94d9189625ec4bf811917ae496c3778b9f063a31641a4872523320c3c11f8241258e48e48a8829b0f21316662b8c5101b628c4551921f10ca46940388bc518b1204e0e08b07154601c406d8a3118a2149c277921f10ca175ca6c8c4b1e5e303c0b68eb9019a012c2838813173d3cbe967804a9d73314455180db1462487c43787a5017603f4035807316aa01c429384ef10ca175ca6c8c4b03820e141fb85f71f79204e71393cf034d0dd606695ee83832c1c1fb80db146230b424f807524ca070401f81d483832c1c932802d01b628c45518c51185a01d41fb849f01763cec75c81a70126010c020834f2bf607c47978f591e7e303c08c837503820d043e68f5710260cea932caa301760fdc24f80db1462314490f886f0f4a30b403a940124ca03344bd897f018a4b1c79d81a72bf6303c1a092eaa4cb036c5188c2d00ea0064008808d03a944468888c50a4a70064062511180e2036c5188aa30a4e13bc90f88650bae536462580bb10863bb492984fb245a4442929d3cd154501c655180db146201c4583812d02be499493b8c510a4e487c431886522a63bb4929817ea4ef2a8c95e8c39017614c49328071160e057c06d8a3118a249dc90f52bd80e22c1c93292bd2966312a95ecaa301b628c4096811b09d605243d98867243e3142932caa300e22c1c0af80db146204b436192bd24ca312c08d84eb02921ebc3d891531dda05fc0768194a4cb1b0c93252bd9546057c06d8a31025a03dc078817f0f8a3bb40ca8c4b24cb4e7c62841958a5a046c0ba407180e2065462880e529e548fe37d915691273bb443283f197523142038cc5101b628c491f8c4b09d62a8c08d852d032a03340be897d12f22d7c6c883f110ca219c4378593181e3bb43d987a524ca30e400680b5017202dc5cf8071034e224c03a806d262605840bb489381b628c40a48129241d01c655180db14622d7c43387b3181e046c6c8837109d614b4361897d12f20d3c18c933718ae1da462c870d00e20524268812b025e4f043be8817067501c606d92bd1461003607e889300e201d4036816102c60032932caa301b628c491f8c4b16be2194776811b24c948fe0ca80e5247d4e7e24484832bed48fe62880db14622a8ca79921f10ca210c62186c3296630e4691922d86e212f2691c531017651ba259c5430a5a12840b2886b0e2e4e7a0cacc51032a312cafe8c51247e0fc46078aa301b628c408d852709de153c43387b310ca175c60f81a71a46) (ReplayFast.packedGroup 6 0x1d3432d86590cae21948d28365002e00a4012801f1c66232ca8b8bc50b1a189c36291b688d3235c234896708ee005c4a1801f011a216433f849d002e00a4012801f12ba38cc4b7807502363b2a42cc0170052007c0468477004a00344ae8e3312de01d408d8ec50ee2069a234c85900e213bc4b384771a0a11a447088ff0a9e21942eb886323a2069c3b4834f12860dbc2528d2f02fa0bdc4c78d85130e195c2778365002e00a4012801f0e1a4be4a1986f70dea38cc465896f06760f8c0a186cb29cd23862348d0509de259c23b80170052009400f88ff1286153c43387b311c22ef471948e186d60db49078129029201ac03983d90bee249a234cd0512ce009400f80e711fe250c0cf88f710b223e447089170236252c6af846891f313bc23b88ff0a9e218c8a9836b002e00a4012801f01aa24ec096953526ea3d9c7af864f0662057c47c8901095a195c7b589050e064d5a47bc4ef08ee153c4319153002e067c00f808d1ef204b49ba915f02be23da7bcc91311c2245c03a8f789b4f11dc1b591271b4d216624a88589ef3046c7624da796be2664333899492f7195c4bd4d0585ee254a4a5c92312ce15e42b9867d1f2a24724a2c5cd24b9070618e81c092870dac49fc535097124ee09680d508ee50a4a7049298a4e057c23b80d5120750a498c8f7891cf1c9482c834902da15f4014947504720a9c18a48db8a4e49523dfc7bf2279233e2369358919b4e6c43548938a6644f43e088bd23c11e1ea1193272681102e23a8b5f10ce20dc43288430a4213b41cb83e106e6102ca6444ff8e2615041f084fe864f13cc34c42f7864e0bdc3b68986864f224c46b89770a4a259c19382f708ee0b9400b857d0052009400f920b10ca46941558e33254624bc361878685ef0bdc4ad432792ce224c19388ff12ee11dc46b920b10ca469449d836b29a24784a518944864f25dc4b3889308ee0c9c4a588dd11fe2eb4481432792ce11dc449836b0cce0c9c46788db0a4223340b28121267d0c9e4b3847705ee23fc193893f175a23d2193c47706d6199c4a2920b10ca175c77684ef1a0a239c0b281950286046c92480b512521b0c4a18327266d341623b80170052009400f8bad1c65251600b8029004a007c47c8bad12892ef608d896e82f72ef40bd82b3056e3e6a681c8632339276e1b5857d0ada0b2c82b49d7a176369a4e8c0890bee3412449c2f712b6224c3b88070928f0aec800491f86d6005c0148025003e245c333891e91ff276c47f85330a5a2742449c9671126218c4bb847513ae2d7c4a349d79126218ca948966928f14944a3489392ee259c17b895b08ea224c4eb49db8a4a4e9a449d1d11126195c19c956d019a005c0148025003e4f4471549d785ee256c3b4898e88df1b0c8f044698df6448217bc97705ee005c0148025003e38ac4b382f708d211bc4c78d170252466c8a988632226276c4a3c527284d11be199896705ee11a4948937f08ea11bc290894688d31c4c29284690daa0ccc0b391dd131d1b5600b8029004a007c71544699a2e04a400b8029004a007c71585250e260ccc0b38d0323361f148a9880d234a218c90182f105e61cd48f091130aa61ad415986010b1a11a436a91bf0c4d0bde17b89d70c6a235a4ebc2f712ce275c46b87130a9604dc736912710c64744a3c49d793ae261a9d3c5270a42509a4edc96708ee154a4ebc2f711ae152c09b8e6d0de60dac333898f12de1c5c19a93a7222518d609b8d1688df259c23784650c6a21644e2494786d6275c33389e685ef251c17b896691271c5c32b875085ef55cc449816505ee276c38b89d109de2f5c5d4852705ae219477691f902f204448dc49db86d6276c33389eaa373218c8e8880b02ca0cd417882f30ea21d3c04d86050dea46e24e8c36b13a10bde1b2898f0e2e150443587b70a5a12840b2883f07c63bb440f87bb10aa474440584eb066a1d4417b874f06aa196c37a86d385ae1b4a449c89306d625bc4bb898f066a528c4594893802e00a4012801f1c6614ac08d8892a8f31bcc4c783350e9d3e5632b8f9493a3279433389d0a84f0dac00b8029004a007c47c86671205251e4a39573023614b44494947928e25ba90bc2db28f1251e37d8549069e0dac3338e6d025212e425e95730a3e1b0c375942723c2485c45d811923fa2ea44a354279296509c77089e49127005c0148025003e25dc4498e32a42f25dc49d84ef05ae485ca415573802e00a4012801f1c65521e3619486926713ac49953918dd612f282cc54b02da4e425dec17b177a0ac415a9058aacf0884ab94ba589d22e92187ceed061d5556289850d09c91f0e27687c2aa9705e407e930182ba4c023bec77d102d5516a0a9570aa7f14dc8ff50a78c66429aa98c5a10b014d465d4811926a1549e2d49544a9b3108c06254d18a4a55d49c3478786460b3a1ccc39707321e1a758c0eb1d6152f6164914ca8df47f495a5463a906130c962542f8b7a1c22a00c539248d4ee619b8ba2a74b0464067539f81ca4b4a93ac0eb24e94dc60fa9092a6cb1c5ca4a46d3828625e42c986d2a6c30b5ca5e53138a3210ca979c22d05e94bb61458ee8a43f487cab052cf8176558489c8172a57b0a14a98529d8aa213148cd4d85a3a2053c32b84791b0913fe27f8e0aa4ef0394713526d88ae4d5a401c8030ea12e2e27f87349503)) (q (ReplayFast.packedGroup 6 0x6ea15ac2b5128d23761d683aa8f0f149c6d64731a456138c904412798921da460d812718161d9c038876918360cc43b08c4d189214949d7886f246e21a444d87a510ca4694776848d05161bec9ab864f0d32172c38486c30e6613f454f81790f0e2c0c09b816d23e23ba2093ca9f0223149c0b2811116060ccc9bf88ad189e23c41ab886310ca454c776949b2aa5044608881650a4e1cc46278717066a19d446e8c3f08ee154c431886f1016474491b82f3024e18143a848dd8a4e1cc46278717066a19d407283350e2e04440b285270a7e4f3461a912f185213b424494372782218c43784c71016474491b883f024e180c3a841119752218c8a991f31606149c4328eed249605940bc91f90222237462787318df61cc461f88f58cf65782478c5270aa6123446c4755869619ec07295e10eaa4e0a398c477069e25ac4b4896d12de149c0b28553173621944378eed246e47e40bc8033016e23c406680d501a603ac581835906961cc451681a7175a044416d914317a61e0c0e787d528b23f3a398c4770a4e154c437923702ca2194776817911e203ac06a8b03069602d49e68c3510d2226c5cd843f069e25ac4b7813723e2142428c851b0e6201c43b1861b0c7e18bc95786968ec710ec21c849d079e055a398c7630e623132478c52702ca11dc2a988651dda05e443191532aa62c0c4788a2d026e238e47188d8824f059438b833523f205e417882f306aa00cc08380b7056208d46e5812691e32ea429388651dda47e443787a511e201c423a92590516490a478cba90a4e2194776924b23f2044446e88e78ece313a471c4770aa621bc3d292ec91c319ec09b834b01ca57840cc84df2585237638b91b891b31d9c03848cf8ec2313a3c3d241189e14cc39283470f0e20869ab87c78cf64c5c61f4787a4821bec627473198361d9c62787870e620d5c45986c30f8e0a145a847c78be602243848c290de613b48e94731a4822c0c09b806b0e1a1494198833518164bac06680e50e6230fc39a8477224e186c431886510de2e6cab68eed0f4a08e4327954b1dd209f405a828504c2086c5a8478798364904581876f826e055a398c525117647f444191271852193461f46d589ce2eaa0bac52d0172047c0ba45798a4e4d422b9c11b2599060e0af8182899f11e43e340db81b625da1bad3a910410d96ab6952085ef13b49a0814f1a05036e1b282f712ce009400f80db01ce0dd426785790ece193c4b38477109e245449089230e1a15ca2bcc4770daa4384198892f050208e44a945738a460f84a18928b0e9a218c261854e899f1dac1ba440b90de1e9407e437592ce11dc1b5836d0936133c1ba872d0ae6035448a891d1222247c3b0828b08162d7c491891310d2195c1ea889b270915ce1ba84cf0936007c01280e712ce11dc2bc85730ede1d8433e8f7f0cae248c39889cc8edf24744e487318346233a1bac4cf0936007c01280e712ce11dc17b85790ada190c1ba87730df61c943988f7d0ede24744e48523262d1dbe23b876f21c2213c19894688edf245431189208e6311dc06a8915123a2484488952b0516193c2798492899f126c00f802501ce259c2bc85730eda1da433e84cf01aa245448e892308d22482267c56d0af2190c23b8f7d1efe00343428f7086eb15b42bc864313262664487899701aa188c7be40db86ca259c1ba8d0502da133c06d87310eda27ac4e589e707c2148ca19870b279e2e82398c3750ede261a06dc365099e34141ba896708ee0dac00b836d004a036c4d189bb0a46199c4d680c511ea139c05d854f10ca21bc42187a51a461cc44cd87870be20f6403580fd019a0d1442ccb551c4d1e1e4df89670af215cc24d867d1366195c7ae40db86ca133c6828967002e15e401285730f0e031442c849b0cfa23644b184772b5a036c05d88e281b73cec7ae81a70cae036a46cc017004a031423b89cd13d2241414580bb24d63cec066834516a921663b5878786ca0dd44c345f58b124b82267cd0506ea259c23b836b06da1da437d87670ec218d4904849b13ce26ec4e588dd0c9e0a2c277878709e61a644e285cb07a90dd6682872d0ada15e41ba86430936259c23b84cf205624c42fa88e70ee517d618c9018899f133c1ba849b0a4a259c23b80170af200942b985f50ed219f40628859139223644e6920b0cae218cab68f5d01d642ca42cc72d0ada15e4321847710b2240405d8f5b06c24f8c49848598a4a11a49e180bb120917d60d384cf8e5a0dd431a8d4d0ee50dd63b8895b12ce0bdc42c852508ee1d9c2a98863029e258c1ba88d7131e11dc292855307c221bc3d28863029e0dac1b68573003e1c34945892f0c9e08e41a2828104fa03340f78d1f28ca17cc4ae84cf099a56f41ec806b02020d44885437592ce11dc2b9801f026e0dd468f93d90c9e0d14497895d047217d4465c1ef04f9216629289931b4e21947768843234a23c41b580bb1a464f340b984fd0e661b0c25684bd132911a62918ce686cb11a44b38d0506ca21644c7847721c2213c19b865712b61dc406d48598df61c9447f931686cb007c0128365002e00a471543659a0a259c1b784a51a5e261c1b28635131d0e761ce937886cb11dc47f855310ca46942a581371cda1bcc1fb836506d6005c0148025003e38cc4b785352b6a47fa1b2c70d08ee23fc2a9886323a2) (q (ReplayFast.packedGroup 6 0x38125a1c02f1b7238245018a93894e128c2d482c90e821bc2535ca6b1c0d2a3e26a8dc694d733ac5c4802f1b7233ac70484d704aa35940ab8a31828a283a50ec2750eed24961fb932891cb128c26983d907b6108c99447758b521c222abc04329a90de635293de841b166435585f8822716e40894031876600c2017c02f1c0d06a635a8107052d00be0178e088227129c252859926f500be6c58e01022600bc6b280390aae377c0d98bbf007e016c1038c29094606ec3eb8861041a06a470b821f287a2cf40478e1104b60f4c4898e1b0806384a0d4cd39040e06a40798e12835306a470d868f0ba908366b280391852081c0dd87d710c21e242ab8ddf0366016c01f8bbf075a023c10f8e170b16249470883af1c2606a450e8e1b07ee2392017c1131c02128c675802f1c2e08341d683b3076a38449a38e12841b30a42ab8ddf1c2a1dd2017cceb005e081c61485571bbe06ec3ea87fd041a03bc69c8c51036635942df81a91c361644af182771c221ddc1bc859b095a3882106c20d1ac91dd670f827701de34e2106cceb005e30a410381bb0fae1e242ab8ddf0946135c0a28157194a38442cb83b11c2603bc69c82771c3e06a470d86850bfa189c1b986af149906a612d8429018d044e70082070aae377c68c8113041a16fc68c81b30372129c25284a3043e50f459e8e1104c2166485385f9075a0f4c48984051c25044e68c80351852380410381bb0faa1ff408985571bbe06cc0dc85150a2614442818e1706c21dd46b281a91c2228c453587f7122638841d782c50e82384c0d18a8104c210ec1968a1d031e0c52540c5130a22129c25284d309aa1ab42d0849d0ee64dbc231818f0ebd29ae1fb84050812384c70d86ad093d28c67088e17006a06ec3ea87fd09a60eb41ea8e1512261e1470f83f7081238843538e1b0e8e1684a1f41a98aae377c02d858b1a3200d4614820703761f5c43087890366145428884a50952010c01580b30352249602184a325be0e441fb85a31c362396347944b0b9d1dd67008d19041b03d467541a9875a385413b8e1e822730a42ab8ddf09aa35941068ceb168638041038a6b0e12359401c8b431c02081c61481b90aae377c1068ceb14d6385cac787d50ffa1f342c589250282016c0d981a90a22129425184a90d3a386c3478a31007e2efc01590611a722a0404b83ad017e044c90e83791c21044e08d811315264b9454780d311ca1dd2518c69d04c228c2535c4a3043e2d1408d8a6a9687083467585571bbe34a470082071aca00e461485571bbe135470b858b2b1e1f4c3eb880710c21c247008e170d3a386c34782e30b9e0d442d88e0d04ea387a50ec51109a612649de849e924b359401c8e01040e30a470b958f0f9a155c6ef820d19d6016c0d981b90352144425284a3095224945a28a030d3a386c3478b3d168e098401f8bbf0056023c69c8a6b012e4b9408a8b4301a61dd2106cd651852128c26b806b028a055c50e820d1c4212b47088a031c02329407a8d18994b011c6f38c5181f6384a501c4d50e11083661484d700d6055c6b28145041a280c2ab8ddf03721a746288d3901de3802628c06b0366144c28882770c32129c252950e9713346407a8e0094631a7470d8d190a22140c3a0955f0b4e384421d840917111a763a38a308aaf155c2ca858b1c421c1c70b45578aae1f6c3e78c292b1a00e46b24557985207d4251869d0f6a1f3462892ab03ce385c2ab958d007a00bc708943d19d531460fa84a300020144ac6958f19d6165c70b943d1c2130a615682af2a2a381234ec1f522ee38240fa85610d3a381414b800703c11a762d98e17170e387c0fa84a7095206dc15582a7058a0c7c18e8d651c421a74ac88e1b0faa1ff40f084a300aa014469c8ceb287a2efc7088d1908121fda5dfc03f094a12a4052949e977b35c40a28cf8975b33a40a28d6296bb35a40a28cee8f2721f443f882f0f264aac00080bc94631684aaf49eb8912123465349e993960be40bd49e789d248ea4e6c485091a329222ac54709a6115428e49cba1aa36c47ce82bd1f85272663d8373192d27163028b5d231208d24ddc7730e0e1d224d9ce5d1e891556aa0855493473f5c7e783511fa5230619b88c083570d248624031806206aa4cdc48320a1244e01e89128ae7139c2b949998a66545a4cbc07d1c7125e6275897886f7165c1bd4995849a472a4c9c2b918a11a76304869c828713ac0a147858b261e124b5c25919b5259e29a918e92bb1dc48b0494b88f24c6a318c5350c61251e2918bbe871b4cac1c6493b8c0244ea498c52b270d249e27694cc924313bc93e437b807a0dea48fc74d246a2a8a193c475064d22e629888b909f613e4a5293cc917314c405d841125fe211427e88b90e6924765188882922f0a2c8f78357098a475a48ac1670a4a533a489c59727ca06fa488c59122110e061c283810a75081629a94ea840308041029125042a084c775420584023b94833821720e10806100820503fa07fc783420584023bbc1029092840307ec10182011df107e648881f9208a07ec1019048922324448888207041e41b2488d03d2076085482141f983e607e49b8490f8a96147426b8192920b3c2476682b11e0124067968f3105663caa47fcffd11f323e43428689206123e67fd86811ff123de21c849d070210ea478c05528ce) (ReplayFast.packedGroup 6 0x16c40f2c215238906b62ca81c2835307449bd8262800f06a400381b9051e026c1568d6f05a2284c3e6882f22e6125c6bf87dd1ac606cc2e182991a1635ea0d4c007006a026c0d682ad020e06a40f284970fd21fb48b181bb038607c410581f30aba1e0c0268de51ace396a0f2c1a9000e0a541758e6305ce079472882791a7d07960f2835b83e637920f2c2ad03ca3792175c9930353001c0dc829505ce0a3c04d82ad094e12941038a1305960b443e687d7105e45cc4308497035206cc68582350bf615642af82eb04ea36bc753835b0b421d1c2c085bf1d46173c2e98693075a3a7454081a285d706cc7478e8b0b860a6625384a526f906a604d8497046a157c8318dfd1bda03ac13c8d34800f0ab420e80071ac2041c0d48db50fbe1e0414b85630ac251240f0d18920c506a6003829505ce3724139800b81d634c2003c29505ce002c0038b430016001c14a82e7055a0b240d481e1045a02d414c805b04ea03a467e41e185ce0b9404d8d7f1d1e3ab408381e1046a2dbc3f441e18c023a9c12b835d22f506a60058007052a0b9c0d4827704e63a3a0d4c2e71aae09d46a34007883a002c15681a903f621e417587df0f02564c003810703c235ec3ed91870f1d1f7e3ef87eb0fbb418c2af944885d721e40fd81b1052a0b9c175822d016a0ab428a8511094a128c25484d3113a1f741648e6704c62a0c59e8b9b0a02072c13c8a0f0166265c01547dd9b023aac083878f0fd21fec3ee82970ac2418a43cc1b1051e0ab425384a50b4a21e444e86090b0216bc83187db22de461ca248563052e041c6b882c91b01227673d82c91d5921e60d886c3059e095c43c81131afa35fcad38a311a1921e63618a02835306c426a8dfd11521b0c0d4855b1bf106a611684a30b1a06a4348868f1be637dc0378df1079a45e20d4c09b1a161fbc3c4860109462272005c41d01360ab424b87e90ff61f7400588791ac606a4454489d99fe189c4928df090f307ec8ea400b8136125c3f6864f052a0b9c147800b03a2073c44e85bf151e026c24b91730fe208b405a82cf1ce6098c43d8879069e1d2c07c8e6f0e7e1ab43b9489d8362026c11681ad016a145428884a7094a128c25485810eee18bc12b94d51ae2399c7358033020e0d9c3c1804d171200aa005c00b0136125c3f687e90c0a08b459e9167042a084c44e8d7d19f23404164820d1a1d227604d81ad1aee39cc7498033020e0b2444e8ea48017087410d800b05922292005c09b092e1fa430281ad001603d4687400b8ff61ad475c800b020e35dc2c39116883b026c156841d1b82264c24b87e90ff635bc72681070592564c732489d8d6a0d9c2c9878310ea16bc44e4b439cce09d473d4993852a0b9c72882751cc521e630284970d1216c43f7881b0cb910766e0829505ce0b940d8809b09aa39346f28e510592107468584971cbe398c2adc1130e11107672687e90fde1f7440d8d9506b610741a6874b0eba398c30285b72972197467a86890d0a396c72f82571af910760c780eb1a7d0a5604d8295083a37046b78e4d0592264c732441d852a026c1568035083a041c6b7441d883a156c11b42998366145428884a50952170c13b81ef01664c7a14ac09b055a0a545a18292852b0ab404d829910f21f345098d711ac20b245a18d810d6a0ab46ed82951ac609d46b94879a2e608c214cc87901360ab46bf8e7b020e2d1c6ec8a130f9a45cc3da82370ac60a625a3c09b05923ab44c9c99316871e043f58230942700d410381ba915337a46ff82c91b6921ee10a8d1a90f3026c24b87e90ff6458c3f78605055a21e46b888a91aee08542d894591ac20b246c085870d6a21ea454c7fb055a1c1c8e18d8090f3026c24b87e90ff60ab4149420d841a01bc71284a309ae055c6b48b5d095a28b236bc0b50a060dc4288843b094612b45098bb3028a102472f406f841a0dc405a85110946140c037843b01ea342420486d71a12102405a802f0136098c1618cdd10f233ca438c0b50a060dc4288843b0946342420486d7976612b466e406f805e083404d81b10946135c089806f03e208740e286d7115212b40ab8a13028a2eb468685b710e2125a454c21d03e200bc04d8d7f19ba27146b146d799ea398c4e28de480df08340d88113005e01bc36b88a581ea33e236bc2571ade33741098b3c80df00dc1b3809b0946135c25681570dae0b0c12b8a13167a01bc16d865080df06b467a8e3b1cc601bc08395a9092d1b5e26b81570946393467c8bbd04262822106c593005e026c15681b1044222a45a18113168e12b461483f7080a39ec737849707a61aac10687e92526229436b4c2981361fdc4159173092e39ea5c4c27301652d1e4548d70968b03ac6964b43915235f405a826294d745cc68548a9844235f41b880b50a22128c28182c304ae0c8c21d8d29115238ec7238d6d1bc6388c20484ad03f62dca454cd29016a140c1b885110876088445484ad1ade35a46bd84091ac607ec5a648a9816a140c1b8851108760884017809b094622a45b98c7f10f235a46bd828719fd22a611084a3080a102471a8e991cbe0f4c4548df903f62d42454c2210b3e06c425384a50b7e16042fc86650eed21e63fb882b115245cc6858e5e805f128c0178db91c1229ac5a18d7d2ace50f412a825705920b0c7088d191c3638847038d6510f2)))) (q (q (ReplayFast.packedGroup 6 0x8c60f882991a4e001c0178299058a07c42ac823119f2343c124916710e23402118c559000e00bc14c82c5046207c426b82131c9a09248b38e6502ae1b5c72a4559859233e41098e4c85d714442518503265245e41e68438858b06d425384a50c1e16942c042998b7e0a6410982171cb50a662df82991a0e085467a42998ace07c4003802f036a1294254804100b633dc0ec4231800e00bc13480eb1a550786307927e806b001c0178271006901be0ff8b4e806b01bc3238035055a07846e08d3f03e623c20f0c035000e00bc1358de4835336ec2af406f800e00bc0da861500de00d415684a71ade396c72681dd059209c41358e3b1cca34fc6f2810703fe2d3c8b8959280df129c25285b90b3e160201ac035000e00bc037824904d609bc0d48ded06a22e4c1b08d868353001c0178615006a01bc12484a7059213540da84a503f62cf40e685810b721c22037c007005e09c40758d42806b001c01781b5016a01bc01a82d304ca0a642d785c3055a06a45098dc483531f3441790631bd100d603784a709520c741bf8007005e01bc13882510c2a06d41568035035207e4005802f036a185401a827114261f5c43080eb1a6a354c6a785910d1e070e2d985ce8353001c135802e80df001c0178615036a06a40e1806f05a1070e17f94f48353001c0178615036a0b4c037c26b0abe00d625384a52701001e00381b700de0b142e18035046206a41698299055a37140f08e76835301bc16285c30462070c1758007036e08b405a84a7094a0b1c0d48558858b02d411881c305d6001c0db806f045a135416282c70ab2156c13145599ae2135438484a309ae1a946be8a8902ae209a162c0b5046208b4169825d0e0e157a118c1c3006a001c0db806f055a129c25482c3058a10742ac855f02261574118455f844a07e459e4559894e12a42ca441d894e12a41a882ab062e0b7e18e8b92858b0b141a880eb083a284c10382de883b09dc69842c581d615620e1c00700de070c162841c8ab309dc2af8d46858b0b1426a81b70ab510761568007006a070c161822d016a09842af823106a2158420e8a131b05107604d87cd22e6342c6d5423181363724745841d142507863ca8a12838702d433f803500de08b415681c305a609746e28a130f9a45cc3c78e770c12168439f86448387001c16382eb045a135473f81c303c239aa0e1c4a3265245e421083cd1cee1a3c7394035800e00d472682c31b8100d672681c3006a36541b0828b1725070e0dc8007036e01bc11680b509aa097413082c50ab500d61758007036e01bc25384a9006a070c1628d6f1cbe1a840898e5b0b2a128c5e18de106b610841c641c3800e01bc11682ad0a2a144c0e187e922c651640f994f5062209d46f441c3800e026c25384a9046100d601a809b055a164420e81c285d7001c037822d016a0ab42888503035a0b0c16282eb0872098432385590faa165c1068e570bf6397a3eac503016a144421c8dd71b9e101c2fdc6910d462eda2cbca130f9a45cc3c780f91d3115662ac8e9f1ba6396c74b8601080e1a4410391648ab308b405a8261036e026c25384a50b2e08542ac8b3d0b5a08942e185810bf61e04a29948e8f0303e46e74647806a00cc6b04597841a383c72f8dc10c02082c8b24559836e08b405a85150a2212942548215167a0894115805b008600ac13b80b285d7001c0d682c5036e01bc26a855a841b397c2038e56835b03e4737400780de001c6b68e3d0066026c11681ad1b7e0bac3ea916b041a03ac05e8d3d07ee03e472186a727bd083610680f91c850bae1568a131c7508361068d93045a026c0d682ad0d4e0bac2ac86090b4650fc19486468ab336fcae28e46883b29ac3e642eb9b7e08b405a83f70842098472385910c0220a43eb83610f122e4c1458626841b08b40d68dbf00660ab4720859703861f543fe820d1c9638ec10382eb12260eb407c80eb1c8634f422886a709390bae1fb84050812391c72185a10e8e0a56350943e841b02ec3fb41ad89aa0b2472581ad1c8207861068708835b128c8bc80f901ea390c1e78cf280df001c04d81ad05d601bc1618e491bc6078471d406f800e38f417581ad058e026c11684a31bd239ec73f8e4d03f60a544e28e7319f201bca1e8e6a86b739942568e5485d706b4156800705d6026c7248de31b7e125c0f98dfa85d7026c15682eb1bb237046da81e1892e16dc0f042eb806a0bac3e68a1306b606ea175c09b094e12a48b9823198ae08c20d6c00701360ab40d68d711ada35fc6b782c3092e15646b041ad800e0bac04d82ad035a10743ee82c51d5a39943c08ddc8fbb026c73d8e4d1b8a1e0624b85599102284a20ec2c7058639fa0d6c00705d606cc11684a7094a128c20e81ad058639cc2df821d0b3e01bc3bb85811cd64ca43179166835b001c20e86c300660bac04d82ad05a6156424b87e922c61e040d68dc08f03157c15684a70952284c6c18dc906a215842cac31d055515861b08b928abf129c254855d85f20aaa2acc1b30136129c2528e631bb23a8c50985bf0f9a45cc11a85fb0c0216042cc8ea6883b1b0c26a92ba852b161c73d8e4d092e30b414a42eb813608b41568e491c7a125c3f491630ff238ec5098dbf0592392c1758e4503cb16c42c381e485d70b2472581b30b7e08742cf806f0eee390412b9166852b) (q (ReplayFast.packedGroup 6 0x2b6c71692f11812209423a946e858b1c941998a951e7e13bc60642998e321c941c6829929020b121c6c7210e4a0a9214cc7250e320a641c6834f065610143b387570eb24394874841d80e21a2484d44058e32141c20281b1083a55145be81210eb23efa20ec7210e461c644c3850e880b1c8439187190a0e10144eb89db1306143a202c71916ad0e363928719069e0cac16a835c86ff46b42d4905686bb1d6486642c58e320b14584435b8b7a0eaa17dc1c904ba097c31f80c4858b0d2c14c87190a360bec1ad8c53069e0b14ad1435b8e32146c09b8199019a314c293813711c2238c62242fb8e4a1c6460842c5825204dc51982d71f310a6638c8aa48527202c40e4231895257420eece8d00e1076619b81a993824b120a2c6851331034e1a2933a806b1c5c19a835523624d74412400b813245ac05e80d3022a1e0a003c1a905260d6c0a2835d03ba0ab40dc81d90c8e002c0dd87d70f1200d42518007041a03d40758cd91aa6355c2c885fd053245946a483f7046108360c781a2800f00d40dc82ad03b2191c00581bb000e00bc3eb878903ba0832149c03503ba0d6c0a28007005e0bec0ec84a709520b141498e74858b0d6c0a28035000e00bc17d81d9094e12a44bf82938e0e0dfa106c1b5094a12a407a8b4519c236ac6d780af00ae164401582990086368a0d4c007005e051413680f901d6352a0a2c1dd055a06e40ec8647001606ec3eb88610f1200d425181a91d163a3c16285910bfa1a148b283f7080e3a140a291c71d0d06a61ad81a9052600d40ee82ad03720764323800b03761f5c3c487d3100e4704191838d09aa144c3af820d1cbe398c2fe868522ca02ec537833514fd0e361068b4a835300d40ee835b055a06e40ec8647001606ec3eb8789000e00bc59e8405041a0d445c98361035209a45a241a9883a06a2106c4a31cbe398c2c885fd05321a148b28e5507ee0e34106440583722cf401a81dd055a0764323800b03761f5c3c484a31d163a3c16285fd0d0a45941fb8407071a3a12149c03506b60ab40dc81d90c8e002c0dd87cd0f6a001c01782ff063a0c5c5c982e509aa144c3af82ad0a2a135c0d4826903320a4c9dc8ae6852735cc1498e3e858b3a2c7478e810b220a620eec35b055a06e40ec8647001606ec3e6882f006a001c01784d50c1e1d0c1288b3d03ba09a420282c5239a1912202c6ad01f23a748ea8df283bb001c017835b04a2156417f81d90372101459e860f006a06d425384a5050607ac0ee4559806a001c01781d903720d6c2028251167a183c0da84a7094a12a488181eb0b020aac2d082d0880b09443a182fb06ba0cb21adc40503720764003802f09520d6c0f58e3104722cf2202c405006a134c26a85c906b707641ad8007005e183c0da84a5094e2eec2c0440583b21c1c169435b8372002c01a835b1cee10142ad8559081239aa2adc4a30ab20fdc20381451cdd15668b285fd1cf510163428e7a86b739dc0dc81d9016a09941568647001606ec3eb8789006a001c01780eb055a25fc2c88b3d094639ec7398d430bfa0a6470a91651cd60eb41fb92df28390b163a392da828b1674418400b83b200d40a28dd30372001c017800b1b8a376434485b1094609446eb85850bfa471443f88730532189c6e683f7080e03d46e78ce504630f3c96f400b837207640a28007005e2cf400581e184d208920a2c1d9046207646b0814503c200d46ec8dd70d0a371425187071bba0b141948bc3104e12b4ad3943d1b990b160ec81e1006a37646eb86851b8a1c1c6ee81451b060d840dc8007005e0b441ad82ff058a0cb21adcd610946135c5bd811b095a28346e6943d02ad0b16003802f036a129c252823d0a1d05160ec81e1006a37646eb86851ac2128c1188acf0e0e37742568dcd287a370467295a7028a27da118c6af0f0107860ec81b9000e00bc6e281e10b32183c1288b3d0bba464a0eed53105a107661ad81dd03b206e401a8007005e134c26a823105890d6e0ee81d9037200d4003802f167a0934162c4a31cee39ec739897f0bfa16c42c285cf10fe21cc14c8627124a39aa123cd7b1d5612b474a4231a80a0b120eeca8f03b306e4003802f016a0ab428884a709ae140c0ec82eb087608c412481dd059235f40ab824706b603d466e435b86b634045188e5486b7128c2048bb3142212b41ad81451a1d091e26b8157016a0bac2518d7b1a123a547238eab1cbe00cc25681452b2a28243d3821d108237e2118c0b50a06076428882eb087606e425188a5044239dc6b88e6b08122dcc25687071cfd07662cf81b9000e00bc0da80b50a22129c25285030c1e0b14126959b046217742f386ab22ce076421a80110c964c1c18f8cf91cd639bc1d8840516e108c6003802f132a566c3a188a4837306e40f981fb1b8206e40ff81fd03f6001c0178cf51c9a09246be8e5a8373156411880b50a22128c281824703724ca48bc82eb087237dc1e7821719d106e611882471bf215640dc8d63006a37f46f8858f08120a6444491690fee22a2123c559046207c401a8007005e134c26a860f049a169416281d90b9200443548247132a0c7c6f44559846236d41038de485331a142fe84090c4d08c6003802f04620a642ac8207041234a467a455984d2002a0f0c1b5094e12940f0429984620a64103820b1cb50a666e982151b81) (ReplayFast.packedGroup 6 0x306c5e982d702323b848ec892102ee04a41988b0302ba568a4a4c735016a1b0c498c61b1b120b3a492c3490e4a05b427084df09a649b4975403382ca56dc29992a3227a4ecc938803291471c3429284ef1166520c8e9886310ca21bc37a86f723a2469491b87512a2e0d542c685fd1145244e376859509824fc22cac6ed264244d21bdcb9f06f510f60da81b708790d4e2a582a70546545435f8352823b165408e89f08b4b16945a548fb89de4a6247bccf104f523c63f3827c88b70db41b7845b01b514a629489e68fcf19b406d87e691c7423c7d482b1210922a615f8fe0914b128caf6489da672450a207c47d06e6103a440c2b31b7d21e6a56827c90e703ec0778f248e0319dc380952a90e3055409a8e30908312349c5910c81ff123407f910c9063123434d4829804250b2413c30b27a60c423fed0071faa0aec7c547fb8e3e1fb629c94fa8fd73f6480682af20051f7e866905b05763efa3eed0cd20b60abc85f47d7846a2d5a3eac13929f91efe38f831f25dd1b0614e86c08bff14d48ff45fb8b1a46aa0ecc337258a1bd437b84c70e1a150c299815f1b2e07649fe87c5234a20f44cc85ff0b1a10048d541d982be076211ac23515b10c362928e0b09024d3211ac23514da2d4c5a485b50ed22d6211ac30d14da2d4c5a48b4b0a66057c389833326fe2d6439192830ece01c49019153101613240c095b705e6028c0988234861b29b45a98b490a664dfc5ac8a6d0a4a1d9c0388b4916961c4c9ce83330e46480c2fd880b098a04c418687b5a306430a1f8c4850c460fc23d6c711266a1cd2205c40b16bd1e9e0ab815b026e068a3cac4ad0e5d1e3e39283148f030d5c40e88250eb347448fe94628eab14cc24280bb0c460fc49e647478a4e4a0488947378d1e33fa391c167066652fa38cc0e50cf23ca236cc4d50c22484a36bc53325811b56163914c8ac7158c07980fb1d75158e76780f11ec10a5e7fb8ed501ea3cea11ac2e1100245cc3da82970ac608d2325ccaf01aa2caa323c6d90d81191629c84388c1f14d492343f189f613f41f884108c070594a4445fb82ca4db43e887c5056223ea2f3d5e7030117760b2853328fe4a8a2b0c1b3036a09f21f3c769020d0d7624094251c15041e3b3856107ce0d74083870b183a1b5460d80710b9f14cc2ac8865275d16be31086cb0e6d165e2ac93e08b2b048408c8a3e8ac3041c5e6455d8a664f3431180bb1d111076a7b854e87cf041c3b48a96823b0474559435d8ed20d721c6c52727c23bb49258c1086bb041c38c8c208637149c7d941278cd601c2083c719024e2f64083831b0a361d6409387250e420a943aa835d0ece2f54545870b0a4a0e3443291a50e6a186c43787a51dda04dc28d8199019a05949d993cd016a043c1f3848d25d90f9e06d851b0a2e141c4a48bf711ee4cea1c6c525224e4ebc5fc41af835e0594292853f1dda20348d2883d279a0bcc399873506d2180c05182350d6a16343f487ed0fde21d41f387890caa189a1aec51b020e1d5418d81370eb2066406681270e4a2f7c5ee912708ee21bc3d287670e4a4bb45f041078e4a049c08387590e4a049c38c834f06561d5c874835d15e21c943858bcb17aa245446c92030d161a148a98555098a4db21aec12715150c6e392812717962f545458a1b175205944328eed11b615645e94107863651cc5794033820e00cc3d69592824f1c9439082a50e321c941a7832b024e1d5c3ac876706ba43a485f82b321d61c1c20e90e485cf04744fa42c58b820eaa14cc7092ace272a093c299071a1c2c16281270aba14cc2af87c1117a24c4173455f82ca4a149258a2c824f0b1414c838d0e161574173838d0e160a64162855d0242049a2aecaa11c062a7a173c1111891049e093893127ce22ec3df8aa0858b1bec38c8725069e0cac14c8721054a0b14391850705ce47fc1b585950e12275c28791ac85cf1c64392834f06560a6439082a5071a0b142b0855d036a234c47581191f6a0b9c7d1455d8dce141c38c8725069e0cac14c8721054a0b1419885610b2e157c37385070b2e483437d87250e420a9438c834f06561c8c28d91e72b46138438385c903d6157416a85a585ae28122cbc36b097115862ca85610c6a24322cac51b11d624244b9875512ca156443291268ac31b9c37d83310e461c6428d85130a9248342af81372aaa16f40cc85c107460e9c3b38071093a4454321810f040a4ce22afc7210a2e296c58291e70a6615643b3886500e2154c2a6846508ea2bf49aa8b008abb12e4902940b0b4e4afc8d6455b82523b821c6c725152a0a641628af9071a288c385855b1266302a2adc72505322a541c68a230a66156c36193511819156e2839204871b14cc39287210e461c2c2838137181a380c60586fb2aaa48144a789530d861b9c399858111760e8c8fe888318090b1614c87210e461c94385833312a62a544a78533058a0b5416b8adb1446143c37d8709181a1b0c7018733181622ec2ad86e723fa30142c0855301120e8c23283da858b1c941998a9502be0a641628a23071a30145d28c0b0ab630322acc5330e16141c2ac455b8a661c2c28384ed290621942acd1a5080b4b9c399438d8e4a0ccc4a789530e421c8c28d85170e16144c2838c0d1c06302c02586fb2a9a4c0c8f3858107461d9c89885c900e204e409a81eb1c9e))) (q (ReplayFast.packedGroup 6 0x4e64432886f1dda48dc4848b091a661d549178af115ce2bfc16d8b3715b1313e08d852d160a057c62095bf23d530d691f849d1fed30b61a781a7023630a61a58f8d1f0a0d447c44c0b8e1211d49c244578a76115a5fdc7b71dda1f04405881f117a56dc1aa835723c20a1c8c14bf990d62be25fbc48100e12f86ad995b697bf0d2442c4bdd9e5e230a5e1cc0b022231225dbc46918352e9611c8b928067203401943ef87de18622aec6c3257511a654f84690aba3534587cb03141b2e946248c35061f558418788648ecb506c12f455d8ee211a478b8c0b1606157494a8c488abb1d945d28c4d186a28345878c6518ce12042ae4b0f81764ecc77688650c065584665400f801e494a3b2c765189d2936020825c941b057c0b28b0e88d311a454f471985b24e8a328cf29093511a63b68a2d189a1dc42348ba5186a19445db8bd28ca322e46654469945a31343b88a4d0ed22e946248a0d02da194411c93cf0a2e1c2c61a8ba910ca46941a08317296a14c44b78c4f00e2188c234872f187e1b0c07287191e524bac13d9147027a3a846784651869e194245cc623090a22e25dbc119259d28365168c49175221947768a0d1606057c626888f17a528363b88ba5186a31245268c4d141a2c0c3868317087a0cfc5d48865234a13bc298812d25a203344b78b9b00e2567c11c862308d20a74140827b0e5e30fc2e186c30ce616040e882d2949b2a7c6058a2d18922e94526876d1899293618d84ef186a0d74526877117f52936277877114992d561ae8070949b14bc1ae8a4d1752218c4328bc310162d525d9c5170a324f3a5d6c68721410d7e1af909a974b0fdc5d28c48974f08b48c5441d8a4a1c4c20e4ba583722a7a5cfc9c710c6540c26284c324992e2619a88a285270a4c178432785120c9a5bfc0c1039e4f225b8c1c516e12df629393ae96e702243d3482188ea55ea0dcc1b910420442456c5070a2e10d23c3c1650a4e0ccc456835716e605e407c80eb0f0d2dce3db8eed22a6219494e49d5a52a3262410c769037220844ea8f1716052dc66c482d09043208408881b896df01d49844821904206e25aec0f51fe52d5619191a50e262d52410c769104228b25aac7332282269e0b289a705e920864108c4f175221948d28eed10c6202c0b285270e2e2e6c3b68323189a25269d989490e65276632d85fd0bf5275694a8c4e93a7525c16749cf90c621944058eed0067469401949a7845a2d12088c11118352086516831b17a506e60dc8a9e8f8f0a2ca4693ae837306e460543bd8cb617ea0ebd4850b0106e63e383bd1042149c0dc89d316061de41a28b55019a03944ec89cf03ae154c43787a5026e269c9768bc2934f0c7411c91990ee5075e07280db01be0d140b68e690e3e56b418f95d325de0c4413481d70396269a4e7c9d90a4e32244e789931725274e0dc8b030ef20d145aa80cd01ca306c4ec8345026e05b42a5852716a2154c4318b9b029e08e44e986fb0f1e54aca8a864f09ca0e542248c3e93a72764293855310de1e9409b8c3f25da274c4ea8bfb19a22d746674b51ab5a2e6a4ecc48d08ee330a4e7cc95193256042a949ad81ca036c1a2831d135a52d499c49ad863a18e44d5c0c12181269e0418222837319fc2938c350ece1dac0dc8b0302da04dc3bc834516aa033407280db134e39a44d585530aa211dc65489cf2bf2034a4d5ce6901b604dc0b6876710de1e944d589d9198a034c23b81571dd2020c1428b7e935721bc3d281371356498c61f49ab90ca469414289ab13322e6c5a8861b294d26ae5be8a091741269e07280cd0ece19fc6278c4d12da25a45e98b5d187d06e64d489ad134e26ac58e8c971932152c0b681370ef20d145aa80cd01be03946448477256a218c437956d0f4a193c5ae8beb1cd2034c0ab806b0106040407e8b6703724f2c8878b9296bb11dc95a88632ada196c32c8865234a1c3429395010e6a2d1e36385fa8ff70c843fd47758b3e1dd2410c3bd18362d1c5a786fb068e149c4104b4f989e49046264b478ec21dac97d815f122e01c21dec3bd0f8d206640c833a968b3bb48d281790e6a2d0e05a918a966f1c04a5387ff0c7e18bc9c948218e4a20821dec769077a313a56dca810cf219cc547c5810c7e517a540d55125520a024bfc0c129750ef66a68b030ee21db41a7852702be0ef4626870d091a4ad44328eed234a25fc0bc4a6ba8de22ea4edc4752ad92596317823d04c5248643295568f8f30d44b28921145a276c3e38c0a932b1bec3af47c7989a2a7c5d4886510de469491b87c702da0d14ad189950ee6264c5cd499589c6306c4ca8b51174e31346278bc50d8628c24cac2db050a0d623e3ca9f1836149458188b7189e265439286fb0f8e1d7a518c4e30be61c22504c639294d265619883471329276e6058a2d141225bc51889db173528c6504833f16a201cc3b88071051221045cd80cd142708e4975828104f604f46784a0d8ed2313a504c33f062e067c1b149e789c24baa4edc317068252d40b6959f0472071414d825d018202fc96380d29383108c1324995a5062cda4c9c31d04724662490ca9f145a25942938ba910ca3bb48d28c4d17a6302c490888f023213f40b9897f8e6a02d430d8b9b06324f8a4b2cc3512ca302c18f86e50ff62e6a4b2ca9f0eda28b4490cba910ce1ecc4328eed0a4e) (q (ReplayFast.packedGroup 6 0x132c4e394951dda2074147928506ae287c50a82870dca184c505450189d6046c083852d1672561c588891b1232059443584b3066a1c5c28087b70f763bb440591d110aa207c17882f30e9e0d5435a86070da52ce659c88b518d934261948d07839e0b4a2afc52d095628bc273911310c621944058eed144628d40b283350e2e157ca6382f114360a1c507828f0dca2814309c3290c2534160838d03181a25d44b88ccf82ca21ac25983350e2e14043db87bb1dda202c8e88855103e0bcc66782f09a0731544668c129a034e5457342458e3e574c18f86e50d820c4438482450a1d33f6ad68ba299970cd46654cf78dee17ea665cd972b82332c3bf497d8252138c0a4915721a5051638687b70f8205121f9c3f30c311e7e19b812112f90dce24284e900ee17341b990bd0f3e0efa3c5cc0b050a0b54a62412f8a5a04ba0a3c0bf01824b1c99d414381ca117a097c501028e050a067c2db00e6033a036c78b0f8205dc0b9816302c202e43c1812f00da0522605c121181533d65bb94a699e70cd45e54ceb82da0d149dd4ce981ca57ca450c137114257ca673c7ff17b5339603a8489244533765a48b5319b70cd43e34c5798ae2c2a66ccc1119a32c2494a8c52999f181c35a84eb0a5a1d3c1aa86d38dee1b4a665d495022a460a1fed2c513321eb437b83fd0bf53316629911310ca3bb4519886b182105168e888bd028a1d42111c1b30362088a661c52d0d9e44dc3294763866e057c3b14caf820e57d2654c129181d329e5ed8bd518cb49046324c5798ae4e6451a4c57a8aa3d645284c5182da0d14ad14c4fa22621948d288430a5a26cc9678d2309fa57a2605c6cf0dad0a4e14983568dab203436a4b778c7e2dda5dcd4af221d26ce24180bb177125061458070913f0d3cae58ff491330d2c44c93e901b6227244cc34b11ea039427181968f233e2c80b84ad20411d561a4816d062911be20c84270a39110612f942b04c50ede1a781a113fa046c7c482d715e1041e3b3810686b719ec06d91e6820f01c41ad83b7069e1e440d18441069e041c37d852d08de1d7c19887c688df123414584e70a5a1544434889b0df6193c33d86990b9611bc94d889088df04845e8884f15e11106273852d0aa221a444d84410a5a1f1c19884e70aa2218c8a9886911360a2c37d846f02be1e1c60581550ebe04a428b93751f423022237c52d0f8e0cc4273855110ca3bb48d2886911361d84246828b0df612ac4868b0915f211bc3aa91e10e264eac3af8aff0d861cd405a85070a2e1c2430d954f02b5110637d952b0cf6036c145848d088222623c8c35b076e227c1a78107026e139c296855110d2226c43787a510ca175c77686fb0a9223841a5875f0c9e19dc145848d0d2e1a6430d85cb0e121b0c44884af02420dc47748157019a01ac31d81992a9642f428485150a3205ac05a84e52b8e10ec1d58941010a1e4244fc3b706b61d8431a813709ce14b42a88869113621bc3d28865234a1bec1a5889f05161234237875f0a360664450c0cd1dd111be6058899036e06c44c1846f05a1227e1a58635026e1bec1a7816d0e4a482442c8e690e02574c327867104e2034c8f291991b1a1c2418e81570b96143c746808518ad0d6e1ad80708dab46945f0435b876e0d6c36a47a39cde39cc3468e768dab1b5444f87610f45227e37d952b0cf6193c582815f17aa313c62046d58ec21b543d1cc53181a2f5409086cf11251b5637d834f020e0d2c3af854902da2164138831508e209dc09b951509ca468409b8157010a0f2c38486d503f22d4a238c277026e545427291a10bee4d3a1adc34f076e0d6c0d1847105162c14606815f06661d8eae791ee88e30a2c3b08b0508e2314a1adc761136618d409b86fb0a5a23841a58c0d12e6314c620828b0e26180c2a08479186e1d8c44c875f0a3655540cc8063019a0d6c361873311761e8c774435b8df61d7caaa85130a920d6a44cc6fb0c9e19dc338869923ca4aea3b1c71302ca04dc29684a1112e226444f88a1107e3bb48d287a3246e0f7c9d98735016a186c77487630a1247c21adc70918a20d6a5dac1eb23c926ce1a4872502da574c734834f10b21bec9048635026e1d8447087010ce24cec13891e5233236343848157063a143c0428043007e3a34900849d086e2ed44d94ca5a8a230da63fd28517a9302e4a9894f0df6193c33d86770ce2302c6044c578d32121c5ca4c0ba3ca302a41dd3850e1111c637d952b0cf6036c338864f0e02057c2968973188247946c6870923ce172c2f58c2b09d20e5c2388699112e226444f814f1dda469441d8c5698cf08d45c04ae1846a2b82632cc5310a62f6262bc4432be205da59bcb0515e22c243ffc12127cd11060db87ff12590ede59b83b70881314637d95a10e11313e94295bf0f6d11062208a2f185327f43c38a2288831bec29687252a5619ec51789fd262e28aa1dbcb37185201c451784e70a5a1544434889b10ce20dc43291a51dda218c511816523f21bec47a80db0ec20d2c273853f0942234c5158a3308ea0a2c38991e1107e1b0c25687090b961a6432784412b420edc5134c29869e1bec1a581a724124fb461482710242466450d831d141d30b6aad8c52966f30b40388b37189e2fe65d4939910ca3bb45fc4c4f981a22d45824b378df654ac33d80db0c9e1d842758c4f1752) (ReplayFast.packedGroup 6 0x1e9443291a51dda218c29f806d026e064c33f81070a5a12842598c13131a26245ac816513361c4c8fc93ab23c20a143d68175187a1cd43658627273e222c623800b24c512ce273948310ca4694776806d026e041c296878b01ca055ca778c13188e01ac61891f9096647823c5c06d032617cc932852d020e139c09b951303e2520c43291a51dda218c4058141131e304c3b181650e2647e48f0833105e204548c191da8ec704dc9a588948963041c62a43fd80da064c33f810709620ff43b1878b222621942eb8eed10c6053c273806d0a5a57cc67480cd17b231144c08121250a11dc8ae92cf02e64a3427d956d0da21b2405c94450cb2196c9bc478ba22621948d28bc50d8a218c3ff893512722664af98ce9019a2f4423b8c4f13b255b23b1cc530ec62f543c58b528ec704dc5ea8d3309d253bc615455f88e60e5c9718aa30dda0f8c1de43fd98aa339c2af8b83050a300409084e70a5a57cc67480cd199249ac23b8cc10a9e364448e886f06e20ff43d285f1092a4e3c080455f8be6300409084e70a5a57cc67480cd199211dc2a78dd51b22218c43286c306e2053c7768709250a446427d944507f912ce2569308896301b40c98107096633a425844cba58a54345e244b181b612c42658b9d222621bc3d28ba10abe3a4445086b5890611dc619455fa22621bc3d28865234a036c4cc861b1d2224b4af98e69026e4ce4450846525ea055a265d5f301be0d1473481370a960c748d7823919d652d414e851326724f2c0e78501177623c2259cce9096614b462a84e70abe39a4af980cd099633046648b83050a49aa265c0cd01b6520c43291a50b263a442654593868a0c7467594b50e164ce439a861b0a01157e06d84b0899730f49358c46896739a4af989ad174512c6734816d026e17cca89926501a50ff665b8bf50ffe32ca1bac47f00ee42f2036c1930ed6041c0c98375099619fc1fe806d198a444c43291a50a5a1f9436289990e1a3bb443184e70a86128451188d511a2059419a93b3107a1eb48e9840119ed01b6083819306ea132c1fe8cc50ae614b488988650bae25e42c9837106ce3bb4435811b234a218c0a7886f09ce266446d8173081213ec05a861b0cfe25346038437092212540368c09180a222c2a286590c4d0ff6083819306ea132c1fe8a4f18d6278c4f08cce87fb28bc33f812f825e1b1427585430a5a1284606897512e2059419a886b096612c43db87c123a222f41fe44cb9a0628d2218c4cb17c2071419643758326041c2af86b5086228cc0b68c53069e2f641ba82d7117e3b82218c431145e1ffc50d44318d6a1c34172867f0a5a0d3c08d84eb12662f54a4188651dda175c8d2817312f2266449d81a71f1610c47c146b598b61ad451087ff14a11ad62758d3317b5157e0c9834f18a204f42718345034e216407280db0d6a157c369c31d296d1ad62f986a30bca17643838d670ac2451c13e86c12379157e50784e30abe314c94d85728abf138c94d812e8a0308e418e81cf04bd0dd616b811b29a60d5426883748997059438b833513a50c7e2e0914a832701c40c98107063e132c2af85010a5a1f1c58a852d0f8e0cd4198911310ca3bb409b852d17960484942927302ba13ec0cc943301ca30222afc5010516157a149c1650e2e0cd4149455f981a059419a87bf06ad140662a911310ca3bb442a44cb863e064c65781070996157c280911310ca3bb435a852d0f8e0cc419b912b15e2057494246b58a5a1f1c19b8ae68a030a2c280455f851604dcad695f3019a2e7488980e1891a0382265ccfd0da50c7e0c981070a5a0c7c2af87630d6a132a3b1c52d18aa1ad658a87c68abf0c7c0c98caf0516041c29681370d6a1d8c3cf911310de1e9419486e5037a14b43e38331066a253c4a9855f0fda301c4d99301223d1e7e19486e5037a30344b9897702ca0cd42af92890fda02ec61b4763820e32bc0c9831f0d6a14b45ce8cdb17211ad609b8ba318aa0ca437281bd1826263c4c581650abe26cc3f68c3c8abf0ca437285130e3a0b4c0e8871b242650ba18fc193195e0d3c35a81a3063e0a2c7fa44cb869e068c145876316090916090947683270a2c08382450326132c2af84e7069e069c145852d298e315c19b89fb02423e122afc1071402315c3cf8a1e8997064c1228caf020e157c5fc84ca8abf0d3c0d3811b0a5a157c9cc92591f160b5c1908ae48abf0a2c62b8501960a1e7c5ea4193848a32bc08385010abe24641228caf0ae61b0c08385010326227a48cccaf048a2464280c34f034e0a2c90795ad025214042738a0f22b22e12280ca2f09d645645ea44cb8e5a041c28084ca848b041c6578245123614b458a87c7020e32bc122891912370a2c62b891b2226219477684e70a5a531c198833713fa236c0ae912b1a01246e62b8a2f0a5a046cac38b04848b32bc372834f034e041c122889f1232064e889886f246e219c3d988651dda139c1a781a7051614b42af94c7023621ac46d92170662057466e897d0325246639681071a0a157a44fc1071a06157a122c31f1c4e483c0b695ad068a039427180db048a227a42acc1302ca4a145ed47bf903e3bb463f46d396162f6c4298c548c8f1c7c37c829d0c8d1ad6af980e501b6037c38f834502da574c09b831f1cd21b943df82d30082055a265ca37140229440b283350e2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d9c251854b01fe04dc31a84e5072a11648d085c11006203414580e1275d03fe37d834f17be03349048767034e047c91593df00e228a4094828b091a303c07f9019179e0c7493c45318ece227c1f8c53100e20fc4629489f8df64824392816d0692574c1a78bdf0946152c44f81370c6a13948d085c1100630da44fc1a7023e30da445c4990d6121ae1ca886a829717c424a814a90d7149c2a9886310d62192442c6fd2426451c96b486b829e11142acc4a307be156428e48558db2452c2e084e4902b491c394914724265372406ccbf1976449c23b91ce900b0e1425e411f8692446c0b687252ba61bec9048943023d200e29a8f10823f14d448783ed023e4b1a3dfc8cf11ce1e7e0388c4d189214cc0dc83f181760fc4a444675944628cc019c70d0a4e0cd44e7867528c600cc461478b9752219477685270f3e046416b817723f605743c5479f979624e449a8b8917b11e2e0a0834f066233cc65495a28beb14249024543822a30345ea87170be9131e62981150a8614cc3868c0d02ca10c425983552362207440f84c7107e3bb48d28117275626642008c3688631bac3a5834f0ec61bcc962843111851d8e3758dbc8da71bac51887728acb53042b246078e9657d22fac11905ae15968d8835509a2130c937410782820d3c624810717a5156e47f8070899b128ca55919e820f0b5c08344c9946a316c0388ba90902219442191a509910e361c68bd8899339f436184c889971204264c623245a47d2259c2db16a50e0e1c184bc88f706cc0da827a87fb234c8f443b78016075a179c0db0a9606cc963923083af0d3c5e1419383723332097c1b91891047e1c491e90bfd041e2ad8c508147164caf9400b8146041c0c9800b023e1dac0978c65066e329c6618c52825f04bc3b58b08825f1cb459b411f823e028c005819303ae04bc3b58cd8825f028c35b8285014604bc0a092410e1a332c60641d78016047c051819303ae1dac6688b1283af002c083811f162a028c39681d715c20a143c08b0483af0d3c396811f0016041c1a68b1503464054196812f20120ab40a0819303e217cc0e290231fae162c8ba411f8146064c005811f066e057c3b5852d03ae314c2739113298e218c43292752a65075e29692410d6e4ff414280bb16a62e745048c36823f047c582911310ce20dc43291a50ed6075c58484e70a5a2f148e98aff0d861bcc266895d0e122bf42e5847b251d075e1a7833115ce0c740d194b6823f14b4582911310ca4694273876b069e068c08f83310da62b9a08fc11f0d8622cc584411f960a1dac48689091612545c8e9861b0de61c242f285d90d461c148a386c103ad028e0c9876b020e064c005812f07fa0edc58a8c5502be14b4889886310ca304c62d898d1312454c40584c91dda4694389919b2aa60bcc051913d0e6a04cc098853d023e56a21fec00b020e2c2a1dbc76b16160edc62d8c550ffe329a1dbcc5b161614b425583b718aa139c5ac83fd050a23221fec15f290621947768179016a262c4c7833117460c7411c91af04c6097414e952706de429c2ec8708876f057c296834f131e262c62a911309ce218c43291531dda175c8d281791af204a451892d126da1b0c37486dd019a0cc4399824f095e1c2c30d84090fce30f4a428bb505050dbe37e86f9214d04be0c9876b06de04bc1db83fd198a490451743fd8a5a046cac343b7825e0dbc0838a35116a304a097c00b13fa0dbc0058b09020e2c2c0c9867f17f204ba1b7c1930ed6002c08383b718ae0dbc88988670f660dd44fe8ad902360b6c9d143b7820e002c62b852d06de444c43283b7234a0dd458489fd2a2e186ca538d00876f0edc1bad241116e28ca1b7c1070016315c005836f160a30b4517436f866e2c12005c1930ed6002a0d7cb5305aa2f5208ac335181901b63f3836f102a036a005c193020e0d3c1fe800b065606bc1ba84e72906219443191d110161ffc250811500da2f2a08ac4e7290621948d28eed10c6202c3ff853f0cfe14b42508be302ca1c4c4cd91e1227a1eb439a8b8f0d8a1b2c08a89a70c4e34dc4424375a22621947768c1102ca4a145ec41af98a63154606833519862f5205bc165101a51ac5a2406d8e1a06ba005c00b0a860ab41fe806d0282064c29684a10966139c889886310ca202c77683751822059438b833517ae4eac41e82f3298e02dc3038804877b1f0c32d85f526110dd6259911310ca218c8e8880b09421c341ba81af82ca0cd417881af0ea10dd68898865234a2f14362886323a221bc3d28867106e139c29683bd16920a142658c4f06ea30243268c04899725444a68bc50d862664386867f180e4e7c604847709961bcc4ec874c899725743848c050b9654e21ded11310c647444a78951129a254c43291a513322f1436286c30e1a139c09b867f0be6544c38486f323a61d3419885fd0ec603946048c4f077912ce62982ad0a5a303419a84b309963bb440f8357050a2d4a265c52d066a059438691f9279a04544ba897116a630dc142939f10060a4c74d8c410cb2564c36286cb0cb61592259c3350be612cc3db87c123a222f426544b38be649940b293ab279a02d45ce8c370c7225dc2594431901a469421844b18a06144421d400b87fa041c258800b18b512ce09b85f32a2607149a58261044a08ec134826725ed002e273948310de) (ReplayFast.packedGroup 6 0x1bac5d4807110ca21bc42191a5246e132c90b9207240a2d348e68162835f2c244fe86eb1752219442191a5035e132c03841af822e2bfa0c9c6fb0dd61c24a95867b0ce21c048908d8d094648fc287801d004e04fc9b541638a12141c1a395d3029505863758a2f181a0ccc8f988330f8a12cc90384bd0daa48fc8be414b9b1a047e1ad952a822b003458241079e2a1f4477684c512410386299815f2b82365c0ec82bf2441033e1a78bc31892033c37d81b9189a14cca95864f00e21204311855310ca21a48d2889b1cfa157434a40cf969e2c0a05bc6fb11e9028e918910e80671b5c3d8402d868a03944f3845c801b002c00680330059014e3b58070806712ec0eb402d801a0384005802d0a4e075c0298137006630440b28335243e1f1c0ab806b187601c4324893f273e30bc1b89309188900ce0eb8053028200cc29380a30a6a02dc43291a525ce2f1205bc883275e449c60280710c9a3022029c0530f1619d2051c0d10066301a029c1d700a630440b2921f022e30ea029c52701a2014c19a8035006610c416d81171699014e08b8c06805b003400580e103ae00b40a0813700a60d3c1958115181a314c5ea81650e2e14cc5ce80a300e202dc40f88c306aa4b140d786f30be61c24361889305622042051c53302ca0a2c1498e9b05222fec9384053822e0edc08a8c0d18a630dc379816517ba4b12016ca2f098e150c517400d8016003425d8b50801b038400580a3001a00b4029898300160384051802d001a014caf980cd19d2033c09b8527069e26044c28c4508ee154c431886710de2e84ab688370f4a196432b8ee900e20a145ab87a716e601ac0418c2f077a1c540a540d1aac221ac4328371234a56d425e405380a657cc0668ce9019e04dc1a786b5256a218c432886f029e46943d28bc513323ba43618285051612f41b8886b179e2d344b0895f18661b1c5b9855f1849014e6748527240e19243618bc5117647f44419127184d00b6070800b001a028c3a5802d069e069c5198c51025203446078bd8805b0d3c070800b001a0d146288129005a06dc4698c0f126e46bc496402d80160384051800d069e069c62881291c4e039406d80cd068a4fa406c816d0e964b1c01680d1020e303c46a88d1145611dc893886310ca21bc0a7956d262246943d286590cb62f144cc86cd0d8e17ec2af885f017649ac95b878d01fa0a1402941078e1a286c5e884ef175211dc2aa886310ca053c42191a5170a2f1411c86c30b1a48142838535062a2f3c1538d1f1a461acc96740d19c4e03940668527069e1bac08386d31d22045c35a927927ad0036051800d12e6314caf980cd19d20344620811f02c22d4c0d7828506b2207c41191a50f422f1493486c3292505866748c410e1a0d3c3d38b73010630ac5ce814b99d2036caf9813702da034c95882a10be603342a5814b0de61bf41b7891f01fe193c445414babe6036467483450946152c1798471221d047e1a787a7188201c4035847905164c443cd40d1826e05b49c88e6912ee25cc0ab804301a5033e09b86eb272239a4902815706d6141c021816d068a047a006c0a302da0d3c0d3897718a625cc517853302962f5408c82d701a21594198885922364fa407280d9019a04a4963800d019e4e944248b5300d630ac2fb838527d500365178bd505ae25cc4bb834f034e0a2c142800d173a2d4c11c85f302c21b6c373944311e2506418a4161988203345178bd50232481429a8c37017605cc80687b70f7a12640a78845010e16520a5c6eb173a041e1a294752409028e0838c490a4e06e405d84832ac2218c432814f10864694051886b243e4b3c1b3803b09f6058c0b084110b1e06e4626896917a62f1430f8ce92be61b1c61f80cd27b61bb432d839e8147041c62481b92ac221948d285271cd22e6c4b780a31899041e1a781a71892149c0dc956110ca46944b78a2d189a25a44b688a3020e2e6c1988e2727d2164a070c00b01c2052c0c987610c22199c1b886e310d6481c61e46118ec231520c9c761032633346348165243d052e070814b0c221efc44f8165243e316c61e92070d86430c27686491861227e070814b0c22304a27ed561243e21ac43284fd06e24694a51873290d702ec91995608f7f03840a58c550c23184429387bf0df604dc1db83e70c6a1d9c470834b0ebe193c03894f305164ebc4328869234a226c34c85cb0e121b0c8f4898323c2253a3dfc34f034e1bec3b388f500e253cc14593ff1fed184643587be83c7078c308486b8df604dc1db83e70c6a1d9c1a5875f12e60fc48f49492901b1bfc1ad47bf8ece0d3c0d387bf065625047fa47bf8dd615661f89492876f1bac1db93908a6340dc38443b7822e435a0a5c3b701c3002c3df84bb01c1047eae9933a81c3002c3df80e1023e052c24180bb0a4e55844328eed108646949e684fb09fa10341b884bd0d861ccc62d414b81c2052caf980cd026e05b42a584a3131e316c4c58c3d12ce14d440a8885188e139423b886a829703840b6854b069e069c4c78c5b146a262c61e8ba90a6a218c432814f0ab257d41c38e27188e033423b844525c60e540a58c30823f1efc0708c5481ff128c4b38535228e56ba070c34f17be1d9c066853101c2149c03884810aa621bc3d2911e81c314c429386fb2412193c392816d0692574c1a78bdf019a)) (q (ReplayFast.packedGroup 6 0x2d2a019cb9d17aa00cc359876d18a500ce01983f10d6631540af84eb2aca223c23483310f8222f45e286c325961ade18c941087e32e741f886b300661db435b8c548ddb08ec47b82808d6f314c9658bd50eaa30321f8cbd50d6600cc62a8a2f0ee20c640af817d0eda0cfc21e897718a60fc43768c370d6e11a23b1c77b0056451c8c647558efe271c9b288b105722f1238ac00b18291bb636790332509133e267865726ea252c268884d118a4be2373c64f221d00ce019876d0d651b5e03a807316c117d636185f4806700cc5ea4531a28e14c2360c11b240e11a2019cc530d821acc0198b048ab302d45d34033973a3154019870d126611a408c8c0d11261b0c3b88558828b0a240384033863204641a0816d0ee252d4386893308d2128c2a58fb90dae0fc40388c3712ce14d40198649185500ce4bb8119028a310492388152a3204a436180331e351b5e16c8b528da74ba478d44fb80162f320a2c3970916046432b84fb09a23c6c3d787b1029e3bb40a2844289f71c34985874d09f6489446144eb89d634ca229c45309c91b360058c028d831acc5178f1716091ade11c82050d6e04d409c877b104d1ade11c830b280e33ec4b39515240a510c00d8021021a205442a80e722591ad62e0910e8d67002c60e467580163082333c00b1449198e0058c228cbb04ec0b495a2861b0c34038463186b60a02309cef101d23db2308c16d01a5181e8d7829d047223c431985008bf718e4a76459787821392028c60500a216dc0f394cb0cb9164e0e282248acb195c4ed455da28e15560f588f08a87021c9f54531a76e0c42279c5b9221d132e19989148993011ca6c44c78dd24732259c54912490db623694e480db0db403644718e4a1d52208c7270d810ff6296897887df11a455943998a0656aa1b4c36907310f862b895ba877b52d497742238446543a1cfc6fd24b50e1626e922686eb1becad0436788b644021aac1b52bb50bce9d88f3301de3ac2176c22f11e10a4ea538b5885230c7467542418cc609041f741bda7f2505413041af87c21042036c56d0afa01b20b1d20d0ebd051627d888e822b08b417640cf82520522006c77b01fd002e00680cf001612ec58740e18652184c3f681b70e35033e006800b022a033c0a280e102c60d3c0d187670a4e057c0de8787243e06bc62d8c3b066e54bc622866d09224ae42708154835f49044c5898f182630f429a81af0522311c31884912aa24ae43bd84e11c310a46293912710c6219499281d7a34a52cc39941af8c9e19b44948c46828b0384629876718aa1f645ea40e1960a2c0c293876716122c2c0688aff01c221948d294b30fc90386441912715fa2c042f8837d05dd033e005800d022a058c1a781a3019e06bc07095f507ce1bec293878700e21f1c14593af24b21234198886510d21d7c776889b0c9e3c5434c85cb02aa1c2409a86db0dce510c0a282b11fe105161798bca81c3003408a800b019e06bc0eb814501c1075e08a86fb001a002c067834f034601c44b983f1051630dc0eb952b06563fd20ebc97723d2481a0d7c34f0ee62c1429386fb07ce01c448689090f8e4ebc246828b066221a43af889b0c9e47a441d416382c606bc3b38384835f058c58285270ece27f45788b0916164d4436181ae82c7033c0b181d70e960e120ebc16302be075c2938071073e1bec1f38917275e123492c828b066221a43af889b0c9e1a642e587090db61b9c148835518510a4637d82d705e60d9a0ebc16318a60a4c1488c5482c72c14293807113fa2bc416b9258822b00341a781a3001604540b18161161d06f60af819282c7058c0de8a0d06ea1d2c1de41bd82c62c0c3758b09035f2c0c3a58b050a4e27f4486890b120e242445180d1162a2bfc2fa84b70bfe0e1c57e837116de2c020b1c163141a11c43b383fd18b5064e90f81b882c71d9c58541158c0e00341a781a3001604543cf81618dd6045c9c8815b268a14c208ac00d001604543cf816102c606bc0c981d714ad06bea4e815f29024a0c8f7828b14a5064e37d85270e4a54ac33d93171889058e3cf8161037a1e7c0b086eb0df6058c38481af032617dc11a82db1851064e37d819309664a0a0c9c1930f0e28e2259c52706620ccc5118c05025a165c8af95090ebd06be293925900e1058662986eb12e60ef40b086fb0296259c1f88c36822b003400584b3035e0452259cc4d025e22e459a44718ece3152218c2391771104623392e2870b0e7c1c243fd8dd6490451a9283240a0cc466f947517450ef61fe841128aa057c8f683bc882312cc51743fd869e1d8c37983bd98a63154517870d102503865fe80e119a505160af945518a614cc5ea8c552b82365c35b82bf028a05da1cfc39f077a0dd452b43bd916e04b46078c00873f490451a9241025a303c5ed4385945e04b41c28cd717fe0cdc9b040e193ba277c0708cd4870b2f54a2a956486cf04b49418c0f28e50d5637d854922420ff4a9542f3926e047a149ca2f17aa5524606429182be1bec2a48a2f224225cc038812d2a5647a433d864f17aa310444782d7249e1edc26084f1029e30ac25b8ca483b31b6c373811e83af22dc62d41bda482132408b8c3c8327288c5138333139e249a0b1c07102c61bec37581bd2a5619ec327819311a628ac502814b08ea13cc14389670d2e188c51441638df6) (q (ReplayFast.packedGroup 6 0xc9c58d41818346577c37d85490a8206040e7824904ae056c729935b2b8e177caa6802b07e60b0a0c0c21f1806577c168815b02aa0a3c1e9808502520d9c0c045418346577c37d833106ea1d7c39082ab05a2073c9ad437b89ce338a161c1d105861bfc2c0421fa922087a0c0c713030214945908a5d16361b54410421f98061c4c10f816705e2203c8fe87c90bcd087e5908a5d162e1b5424388652819025e60e8097043e0b7c4c8421f843e1bec263832d02971bec08f86dd0295087e4e78097853e0b9410f88db03e20ab419681c515d6068c63c95df2932255c3ae815512b6050427081390056025c11d8e2d093a40b48068feb092e2234171421f85ca0cb40e289570df6131c10f8709044a1b740f5835b12b6058a10fc8db05ca0cb40e28aeb18f20a7c0d1895712b6055409c84d70bc2071457594992bbe058437d84c703e2056c10f83910df61524015920d04761d7c383827b0cf602b424e84571fb2409c7c7902f07ee12b41bd429f853e2762290c1b7036a11c44c844ff8e121b0c861447b836a24ac44a429f853e3072162c4a706b50a7e14f88db11c20d2c09b86fb076e277c172832d0a92444c43787a5058a2db455c8c9f02ca123414489b3190a055c0358101019a066428485150a32146c272875f0b82570c6a28968858b444c434889b09ce23841a586350df604dc2a490c3058a1b0c4798a71156e1c2424682890b961a64327875f06ea144c28d95550b7a4d8c0cc42c582ca1c4c29084e70c6a444c861886310ca1b0c4058eed234a05e439a80b50c36274c1a58d8925621bfc16881cf267211ea14fc8db11c20d2c31a81370df60edc4ef84a105ca0cb42a481c5098e544c14f8c9d135e2ad464d8c8b0a561c4c0b2854109fe32045758c77093a0e4427487bb016a278430d8735116220fc1ef89690a06141c9a584e5058a1d7a3ddc39708f2059437d85dd02f21b0c3db87bb0f7a1c240a788371136172c2f0925d241a278a4f0c49d2a3d0a7e46d8635026e1bec1db89df0a42139ca8982e5065a23841a585492226219477689e1136e2ae40b28179279a02d4642815729de4d2ca9b849d183e10dc25492b10c5e48c414f95b093c321a444d8867106e21948d28863029e1bec263871321861cd4361861b22ae1c242e585e113c223cc55b8ab1155a48341cb87c313c71d7c327932e93c31c4c4328eed10c6202c0b28179016a2dc24efcc9307de05940c948db8ed2236a4edc5251761236e60e8a2518421d9c54b89d913b6236a4eec117182d276e08b84ef16aa305a4eccb93139f0c7460148db89de2ea44328eed11b6273a4e9c1b703620b424e7c9cd06ba32524e6c1b911b7059446d4631a42217fa23dc47b03a2092431849a780162a824ccc4a10a5620f24c5c489090631c2398c66b0e6126161918b9c93071c4c0b2883e930302ec311840e85af0b5c4f7497d8be60a1453642d785ae2a2a4bcc167155125d664f800b15a925ce591800b14cd25c658a8d3a8eff1dfc55b496f8cf250124b6c52b0d9e1f92376c47b0dda00aa4b4c43304b610d24b0c00b1529257e58e800b14c5253e24581d49287057c58649419b4240141608fd092773b445ae8f36913b4fa444e493980162a6249bc00b151524260058908926b002ca61493386e2210c8d291f48da7188c369492d88f255fa494c00b153524960058a9e9243002c52d491f80162a9a48ec00b1505246e00589ee923303cc07c8eae922b03dc78f490f80162a92484c33714b523f609684ef25a1031e88e80c691ef10a424f48e791ce23f2233ccad196232f42338cc691a73aa48f248d182160a8a23ecca308f9233e46888cf11a5239e00589ae91ab04ecac248d191a23c82469cf6d01da427a468cf4101e63d42467c0f901d63dca0c0c167236a0602416c82d1c5118ae0fd81ff219d031e76d862b018d085e34780708423085c850908f04323bc2104c209208e3bc410890a0904708741e980411e91184e4118612849702a41258bc091930eb424f405980b2469a462c0412299230e2849312917f01043c683d3093a023c3e89510916f141c8dd48b58a0e4c12450c5092685227e09b819891272dac0058a7a911f2ef472641f7891627320fac1f51f7a41ba0fac1f503ee40fc82941f59dba07d4781488b9116413c1588f9c91170abc15d8fb491070e84ac446138c263d0242ec15109c920460d8881090ab06c48f2942a909b152c5834849a58e0662183c6b9060e13c2422c0411b6d20ee11a8a7c90670114024843a80bf039c02f9190905b001c68e482390463ad40758ebe904703bc07a8f208127023cae3809280bf017c073481f9cfe39ac2568d708ba345cc7bd4217842e3c3410990ce842f085c10a8f028413082476e821720b9082610582091e190e3e9f981be83cf0eb41c740018b66174443e887f105e20b40f3800106ed204e09a93ca902316a43f347d980b6086c67847d180ae023a3c6c3d30f191efe30093ad0fc51e36352878c8f63120c53947af807e35aa3cfc48313d51e6e2d985d110c21f8a3c6c5b904422f223c5c3ad09311e1e01f808a8eff536c55d472b952e387454a447d9bea32ac23e8cb886bf0a241af46d38a5e545a19cc339190e0ccc6314339866e0ce462e46178d1e161462544f18c2e1caa03ac07509e220dc3d986d28eab14cc42e43f18016) (ReplayFast.packedGroup 6 0x1006027800b0ab2300c5d48865234a218c02780350a4e002c33a871329420b0c39a8111022e305c29f840108ce069c6cc4559809e199a2a0c00b009e2e4a291c4770815013e3b8804e89ef072c16944a5a5461294265c6c3098f0a3c167416383d609ac0b144a582ca4ecc38987350ab20bd223ec6c305a5013e3b480710eda013a233c53313050b5e00582d6883b11f42334411806a00ca120c72904810fce01a931487c300d49564399806a25fa1cbc46912bd0dd610d8844859f00d416742d3806a0b4a166c03505990cbe01a832e865700d4195406d8afe01b21b9c0350d390dae01a8ea8818700d406143698a46244a1b3c54710290c76236859485bf135444242cb8ac22a0214cc2ad05310a6e252839883c70a241b94149806a0b2a095c4db0db1034e37e83e0819f08c40f14099806a2dfa027c0d3009e0a6c02780d305be0d0c04c8b3d125e00d41a1816d064a52d405c8ea1242502e6208850f0e1102662468ba910de1e9443387b309de0a240398841217a03340678b96809f034c0278c5b05be0c72027c0d306ce013c60882df006a026498a8b56813312345d4886f0f4a2194776828900e642f44e692071875013e16f848d02fa00d43868369009e4c545a4404f891a2ea443787a510ce1ecc277800b051201cc4a8894d108242f40818099180e02e43608149009e13440958783103256f21b4cba910c6202c277803502ca528420e80b512610d9e5d080d305be2e445d488651dda528489e86c124f10a6e1488513068646bc14d8bb328ea08e401a94b502da152c16f832906ba4bac140827b09c604f467885c30382529c8ab914b11ee00b21aec0e501b64ce2194c0351a0d0c96394937681a7034c0384323948a122423b8a43272e2922069c76d068600d419194b5141e08e414886ef16fa218c1928a5711be034c271813d031a09ec1408cf10b86131c8a340d391be46bc14d8239006a52d40b692eb01a603940e7897f1496097452380b52af10c961488729068646bc14e86ef047200d4a5a832509c604f40c6827b050233c42e184c711ae1602192c34325d60334072892d14550c8e5078b7d10c621944058eed234a288c293803502ca0c8c52b871312910c8e0b28527006a1c5c4a48a32819f4bac36080ce863b2ea443291a509de304c1438e0b0d8230f217bc03506c50b7e36186eb0ae611a2168ca9b15320bdc54e403585a200d4194891c85a300d419283291725087e19b82d0806b087c00580351549087e01a8323184100d601a8aa1006a261435941dd94d2002c59240978be61ac201ac035063a247404b4035806a258404b4181872e18c204bc1810ee20b7c0c08771180600d601a8097123e025c1918c23006b00d429281dd043d00d601a8137043e0cd400587130a4a060419388b32a2e1b0c30d835d0986139c276874f118e47f449292b5022e0edc23289d30df21c14358836707061f9a1b3d56115790d7619a87810016474c379897d09fd087e1918a9706ba0c8c10f435d806a04dc0b283231726060404e85f105b6064c1db93910dd6055c4e983830df20dac1e7836f0fce1ac216dc5f102ca1c4c292853f0942139c88984ff10c6219437991d113063bb48d2874d02f2545c32784010bf6305a04ec165013a045c90f8c16813b0594292853f03260dec250911321860a1c431886510ce1b1436584ad13063bb48d2883702ae05e4a8b87ad00d6255460a809d080212241b483b8806b00d404b891f06b900d63898525030219fc1ae800b066a00d445983272a2e163448d84ef05b6520c8e9886310ce1bcc37a86f723a220dc3d9895d0ea217f447688e91532228c9708ce486bb0c8c5128a9702ca0b0c90f89dd03250d661939516865b09e4358432791621d6445d43238ee20602161c4e705850c5e3598aa085e32c7c0058a6485c31424922418183022a840c086b3064606045ce42d1903a23048a991d109ee13d44e1418183020b4433a8aa485a306041918ba08587046c14341dda6fe24820c0c18103ba0c8c18b8b908303077416182d106460602168c0711e2e0c8c5418323141e13bc164828706ba1b045cb42c98d861bac5d784688587025c1918ba2853f1b0c3604287aaee520a10fcafb252a2a5a0eec0970ee50606541929515cd025e0c089a7012d06063b38097123a025c00581dd03022a9418e800b152a050449080710a4a1c8c265816706661c4c901828722a6202c8cd82f1098a04c43da41dd812e247404b800b03022a9418e8961001627bc90d8a5a83031bec04b800b069e060409b83b70ece0774196834925d603340ab806b150e2a24889828b091a4e2a0eec181012e002c3b38aa5063a002c54a834b0df623d42928137076e18d40a0800b055a23ac47688e900e253cc54f8a9d24b24ebc14584e710ce21a427f90c3083a20dc44d85cb0d8a1b2c30e86990c9e19541ba885f1532200492e807705c1060604b834f03020cb448786fb02da1c941a495d30ece002c0a584c703ba27bc00584ef290621bc91b835905b629b20c0c097063a258404b800b154a1d9c1a781a70df6246c47a8525001613bc86194f300e21b0c92c828b05b630d453640978ed21d9c60e82df12ae308446d829f12b60cb404b81a3046a1bec0c08709059255a20c0c7070b9608d429286fb0302193c3ab867b043e4c5c60c421f9642)))) (q (q (ReplayFast.packedGroup 6 0x53c8d280cd088a481c27c8f0a8147149c27e406d87fe0e3402782870a4e002c0bb95f319d2033418e80d1191e11dc1b285530c9e218c437814f0f4a01b42f8864901fa3212036c287009e33a40058c8f094657cc066834502da01b409b854b18f606bc0518c8481a3013c0bb95f3063a0334674867f050e149c00583690abe19240688c7d133a268423b83650aa6196c32c8865234a545c5a395008abf149c005854f0aa6218c432814f234a545ca8086c30d8e12f4903837110d631f44ce89a10abe31c21b4c04f2be6033467482870a4e002c5f484770aa60d94431886f0c9e053c3d285730be219245f380fd817603f403583688ae70a1c0278ce900162fa425195f3019a0d140b6806d026e152c5f281af17ce028e29a896717260b7c051431d809e57cc06f80cd19d20d1433f809d050e04dc2a5852700160c745f88c97136a26e4647812108ee22441b286d10d92193c32d865910ea1fa43fa8b93046608e4887802f279607c42f992e1051a41ea18ec04f2be603346748345050e04dc293800b0ae632240dc84772ac202ec431886510de053c77688430f4a06bcaa58c7500d617c418e4573850e002c3ff8bcc8abb2fa43ff8c8e87ff0e3401a8287009e04dc00581771cd201b43088157008200fc5d295dc85b732545f787ff193d05de0058287180602760bb809d02ca0a1c90f800b07fd05de0bb876b02ee1d9c143800b184205dc04e8165050e002c0c98b9305b6308a04ec287013a1c5427684bb0016059490f8c17240e1b0c8618c20813b0274143855c8acb1bac9c8811722fa0b4a04ec09d0ece05da04ec00b050e05dc3b58c23050e002c02781370139158601a89aa8a9f122463944ff89da305227dc00b183105de27d876102ed0dee23b8c8c82ef05dc0b282870016487c1bd819307ff192460b437b850e153c37d817705ca0cac02781370a96002c27383ff17de2fc424690c30d86455c5a082891c5238dc2cb909e82ef153c37d876100160a1c63c8165243e0b94143832b0a4e154c433883710ca469402781370a96002c0ab806b02ee45441ca837b0d864a8c63d8c8509da0ee41b8893e86f7481c14c8be682ef149c2a988651dda0594143817710ce20dc005837b032604845f88be5218613fc25692968a9f153c027813702ae021403587d529de0dac68b87610df60edc0b282870016064c273911310de1e941a588950a82033406c84a9109a0f2c27f897516da1234943454f809e04dc37d83b70ec20b942a5815706d654dc2b086c30dd21b74143800b0a4e31e41bd854f10ca469495185d71dda05940c98179016a12bc4e48c85069623d41ad875f093a22b22b0c15705a61c2411084ea89f70a1c27d838d097615760b2800b179a0ffc0c944fb89f60e322a0c54b1cda0d7460f81990a2a025227dc04f0dca15041728287026e152c0ab82d3059e53d403a85590dca274c17287090df20aac014803502ca002c90f8b93182e074427d45598e0a46522a6c76504c9150602782e5050e04dc2a5800b071a1b945c982d3038a13ae0ab82d3059e0104047801b0556129c37c95c6813b0274610438d850e1dca191c54d090e17347db42879e2e013a088c6812165032e28c85092baa25ac21940758dfa4a92027c11100ea032c005804f0ece1d840388c2109d60c8c60d4075850e032c005804f022204645d48867071a1dac61085790d864b3c03a438d8016306c275876b18410c8e5d488670232002c2bc88b90d8601d660b85ff096e0dc403a8c14850f002c02780cb02222e4c18d8c032b5a1dca088c00b009e2892065c111009f1da43b68323009e2ea443387b306860a1c0b680cb071a04642a0806d0e322e8418c8ceb047252d43938b57104e008400982fb0ab915061918ba901960a1c0b6834310c6013c5d083190472316c03888270c760334072856518890e36065804f17b1032e3b8828702da0c8c5d488651dda032c08c857909d605cc3618469240a141c29a93cf24f1032e14383231752218c027816d068601c45c283190472209c31d80cd01ca032a143c323009e0a1c1c6440583921602143c323050e046418d857909d64b3c3618469240e301a14fc07305122102143c32309de013c14f828717950a7e191804f175221948d284ef1796266c951829f179d100611f882680eb122403a42378c02456c11b4323809e0c8c1f3840102da4f3c50743fd8946183a191c76d14660ff43ff8469080a1dc4200834114aa0c8c95a8865234a2f1436186b7142d1016200816d0a4e2df445c8865234a15045238a190a6a4f3c38584048a8322e41a08bc50d861adc9038a108a0329ac36944018ed2100451144fb8e361fb2200c76d0802059490f8a290a6a28cc3248a2709da4b9c861440187fa11a42738401147a194c3b68a3a88030ff41ffc1210e8d0ff60278a1a829b56b45c94111809e13ea065cbdb0aca2f42027c541022256b42a08111132615645d488670f6613bc0888541009e00d400581a707fa0d14628806d0cba0a4411c8e27235e52d4094813d113a26b439380e5039e181c28090a704ba07ac2df8787284255f436b849901963b5c0a68ecf042a2d8a1fec04f0ee504462a0804f001610042ac8c03006a1b943b084bb02ca2ea443285d71dda218c293853f0016044433184a1032a0ff438b883f016a0dc41ff9337182d) (q (ReplayFast.packedGroup 6 0x4c43be40bb8176188c741833a83530a2419140118a4e11a427382c3013a15440d78863029e454c0af870d00e2252c19d82cb08d2139c293855110c647448a9815f03520cc438688650bae0dac8d2804f00220e545cb89632b3e0a74061864f0cf219cc3a691e52a161602061c23907420a0471683e28023030c1b58e6901b630cc5cc95630472567c14e844500210b2e161809d035e11a40af870d0a4e139c2a8886500e20cec43191d122a606a419884a10a7e20f41ef848d06d621bc3d28867106e46947348035088e0b2c11c959f081a0a7422c864f0cf219cc3a686f309a24b44066827b094a47942c0870903a2166412f44a5803e07bc0e2831c88b308e4887828101ba038c0f6802b03de116ca5388f703810b2e7348035172a24bc5cb8405167a03440e5802b0ef6090c19282cb0173193c33c874d23ca1bcc05c444788d2057c29384e700e21544432886322a6053c4a58eed234a027401a8b9905bb08e416e4395a8da44bc32780cd072a1d3219dc4e70a4e154443291a50176188c4a38795274106be1618035013a11a4273804f0a4e1544432886710d2210c8d2883711360dac19f833b1676248c2468aef2ac62ecc11c959f053a06bc22384590c9e19e4339858103a22bac12f8ae30c360a2434b44598742013c5778239091a149ca3682811c5a2cbc1f180bb0c463a0a223c29d009e2bbc11c80c3091a248c29384e70aa221942eb836b234a218c0a78e69166600443278459165e0e64111844516ee13e42e19457088d116605d9578888b1034111861b0c5e2ddc31f872f242616e494d4223806a098c05f87d50055004611c8e69006a00420d7c04f16762bbca3a8239091a248c734803509ce2cac4c08b2f07322b6c11c83991656248c59d8e69166612740d7933d15c602fca5381c5005618bc03e822286770274161844500e21c34293846909ce1544432886911364694431804f001616bc19d43e3847239a48878061081a00ac4e88e4e8023443c140806101ce004405283bd0382144c6b392d927950cee24683ad0e1a0cfc8e88e6905ca242c4838ae704720f8c58083a10676193c88782811c5a01842068e2a86771c343a8874d06761bdc37a88170ff221d430e86970d2a0a242e943e3a3a2195c6c2943307c61d32222c07108d2139c293855110ca46941b584450e1a210c734804f001616bc4c084588397072c27b80831a411166244833f0aa221bc3d28867106e218c8e882e51216241c4868ae715fe2ecc11c959f07320a7422c8b010596101433c8cf515b111668e8814f1b0a50cc4bd83e387c60cec37b86f529cd11160278afc881b073c18e440580ee4c321ffc2892719053694a8c5a813b02745e5814d013a4a543b48bda829b0b6c04ec14d1822053404e838da52a1da462d4235aaaa1d7a0a6c7710ed20b0c04e814d172208d46094365847a479211ac14d08d201c429384e70aa2218c8a9814f129630240af88650a7e1c344cc83df091a0dac434889b234a474402795eb03520cc44a980a107e608d414483650e12172c34d86990c46193c6038fa128da13aa1b2c6f326620d920a6c46909ce149c2a88865234a3bb4431880b252a1da40a6431d806a0b4c8b6825e813b090404e831c86cb137c37e82d303a20714909823d10f2560a04ec46909ce149c2a88863009e202c43291a51dda0272161c2c3071a013c0cf956308d2139c8898365141d0e5626892d0871b11a427382c322260d941c6876914690e3694a8a2286cb219c3d988651dda218c8a9815f023604b496a95d903290b0e1b282c286d3067cab14365809e067cab1831d809e2b9a161c469009e0c7457b89fb05862bca18ec46909ce149c2a888651dda0c748d288631016013c584809d813a2be218ec04f15d223344fc42ddaa2e2d0c0bc42db809e2bc2068c0e301a109060278b0883570af47c04177900e0b720a6c09d174503f60278af8813b00d429384a480db429c1208404809f03f4143800b009e1d9c4de876b00d9013e0bb816d009e04dc04e82870a96002c0d5814d1a2e1d8437d8bdf0a4248248a880cd0c9e0e548d084590b82200c16d8c9f0146320a16dc00b091a2df4431814f0892323c45c8c7c835705dc143800b029a1d845ef81ab05b6053437d88f500160a1c0a68761063a06e445c8c96863b05dc1a4816d00160a1c5ef80cd091a2df45c982390f1e218c0a7804f03561bec904864f0ec204dc2a5831d08920e54a8a84e4863b002c2ae41ab8df606aa16fc6e905a505360a6838c835f01dc4a241ab806a06aa07ec0fd0ed60c740d7874b050e002c03689b70c92028c4cf40fd863a05dc0b6854b01fa1c7c45283df05be14dc2939561090602ec4328843081a0dc425c42df809e06bc18e8177050e002c67486491906123416f40fd82ee1d2c0278287001601b44d8848d19d203f218ec14d0e960a1c005806d063a26a20a6c177050e002c0a6431d89ce1d2c143800b00da26dc0db81b10e1a2eac0a4893c835f05dc0278ce9035d0b7e25d80fc835f0a1c005854f01fa05340bb40fd8a4e154c43181770e960a1c027800b00da06cc4d295f3068a0334a5a956d0dce0cba068c3a9132d01b61ff838d009e027414381370a96149c005806d18c226fc6508bf302da1ffc64c80a3190e0e1c29a896719220b7c23b91510aa60e5443188652be6) (ReplayFast.packedGroup 6 0xfcc36187070e5e089430d81eb06ca097a065caa10196034c78b8525018621948d2807115162a544f7923d23c2382c23486c3240e2a6a069c76901962a840698a5a819701cc18c833f087a2ecc065816d1a9a33ac192872700ea529c0e080db81a215b406d8643085200b2068c1c52b6207ac8f282d280eb33ac393851302da0c9411c940719f605c4413801b002600a409d82fb2452143c0f580752a49032eab1819f06320cfc21e80730ed2027455080710a4a123495a8865234a071411c8aa70e1a0c7204ed3d5047254540b880cb104e0a9c28d85710afa03441de809d04be097406091f681a315dc2b880d103d219f488740cb805233ec9ea8239002605bc09a82a105f60c940ab85312426090c42e409da96a07240e3876280e7032c0a0807306d6067c04e828716a5032e039836b013a06a403980ca8353066c1438a0a81970dfc18c81a916a50276536807386d60d84039407989964a8a039c07301960a1c1b5819b0ed21dc403c8033145e314c0388c0d0512180c1648c370d823ea203cc3430ee21da4143819b0a96502467582391426141c289818d01ca02740f18075093a30ac517807100f2253a0f1d14b0861027606f809d2591032e039836b0352032c3b48771160a4b2c1af8070819701cc1b5819f03521da419f843d0ee20e542348c53006639a41118b050862193c9ea829d02be31544bb807101960a242678c371882124c0f18673112e30ac8f2858123a217ac8f192f8844708e437e82232b161c242df84f2844708e412f825d252602fc06082dd03da16e40fc40cba7aa0a74734823907322ddc14989650446097c2b483250ce612741c880ca835303f405d833f02fe1dc412740c3a56a520c24684ef13ed01ce0398aa0813b1e1c52640738ee20dac061819f06861da45538aa500e205144f7848d221a01cc277829f10c621bc43480cd23a21e9444d8103016a06a404e864f04d6462c34b409d80e227bc8868865234a0a7c06684ef00e612343868525028a0a0c54e8657013a425c77d820f06ea412a141c06700e2118c42d85191536066431184e3027a1cbc6b3929a835318ec246852511de23ac13d82830476193c0d4809d25f22a642e586f3040207e402092c70a81030e3b8836b0336296c3b480c31542034e553838d0a4a2a92061caa515420cfc11c830b176610f43b48525154e1c341f180d302fe0a744778071028a11a424684e72226218c432886710de21a48a9814f23a2469441b87a51136252c54e84051532030c165864f09262a6a1f1c27b04fa193c4278071028a2a742468451256a41ac84888690406499a069c239061633ec12782db01a652b21cac17f049d0dae1b58b53072a29b41b5c77106d61da41f18aa100e20a242088ff487c70e543b889ef154a2a9c29281452ac62a549bf8a5b06860bdc7f982d915150dae1b583e306323c5c3eb43e386d60d8cab1834306fd0e56ab180fc86d70e541b5831901fa1da4208436b8ee20dac0384395954a558c3b48aa10a4a3c5c1ca43df8ab219ba1caca5b154e0e369bf8a9486ff319c07e883a86d70a247fa40b9890602e219ec76901fa00ca19dc0fd18a50c8e0278032861b1464284843504b210ca16ec2390862443c949839903d90b6ea8a828104f6170c67880650036310a161c421138105c60b880210801093e67d8239280e0c2ca0786bb28860dfc22084b902de097421784cc848707ac35a417f867e51d4999412d89de04b490a93f6829b101c1fd8b8a81fb1da40a68c1101fa05343b880bb02fe318c63782418902188c95a8865234a093c361824082ff301c0bf8070848324cc25e417f890214020a6c17f029a09040bfc77101fa05fc94a830d187905fe07e8165243e013c57f40fd8ed21dc407e417582be149c38695010eaa276c45888bb098a454c8fe952302fd03f60ba8c1102ea03f405d86491826057c3868071180a173c26784ed18120ff42fa89da835f3f441588fd282eb05d41c680fc82eb03f405d85b502be013c324813302ea131427687c510ca05fc5be80cd0ed232d4969864a81fb03f40278b090176013c324813309da05d44328b7d0ee22ca20bad1a529664a8a099d4b3218504c638684ef13b502ee3b6801081731234596409d9f6e1542008c4690022214c23480110ffe0902008c01117b21da405c809d00222f6c234815f09ce149c2a888651dda46945c2831905b902e616d80118ed21dc4098801118b60044161809d0a4e11a4273855110c6454c0a78071129631144c391d1006a10f419f8e6901762d5c0e580d1077a00ac38587290486037405c82808177004404e852708d2139c2a8886322a6053c038894b188a261c0af886f0f4a00d421e80bb185e2e8411c959f053a0b2c90f8c3a8263004412040bb8512123419f852706460ffc5d0864f019a44b2008c7710ed201c404e81af0022149c23484e70aa221941b5815f1dda05d4431800b091a04cc05d82e5174626344c4898f187a08e4acf8131053a0b2c62340bb891a139c293855110ca210c05d42cba8da19e433982928267027416181af00220dac7348132852700d45474133891a0cfc234815f09ce149c2a888651dda05d4421886305ca002c5d1898d1312263c61882392b3e260414e8c3d073204c462384590c9e19e40d48b77052504c68a9953529c64dd41f2833d0266))) (q (ReplayFast.packedGroup 6 0x1696005804f1939168688986cf28b91666031802a8b2f1be437e83f106ca1d2205dd31d0e11004600880ba835306a405d4015802a02ea186c30d017516569ea80ba80db01b405d44cf899e02ea2b0c561017515362a680ba85870b0c05d431d863a02ea194c3290175132e26580ba8b2717ec05d43f387e602ea218c431017507060e080ba8b0351f405d41bd837a02ea070c0e101750f861f080ba86df0dbc05d447d88fa02ea0a3c147017515fe68480ba8afb33ac05d4441888202ea2b9c96501750e661cc80ba8133026405d40cb819602ea2b6d337017515a688780ba8acb510405d455f9b1202ea189c313017515769e480ba8ab344ac05d436586ca02ea2a8c62f0175150631680ba84af095c05d425984b202ea0e3c1c70175073e0e780ba84b7096c05d425584aa02ea190c3210175094e12980ba8183030405d425184a202ea126c24d0175092612480ba847b08f405d423b847602ea05fc0bf017507160e280ba8a6f18a405d45318c7202ea130c261017514a631f80ba8a4318f405d41c9839202ea287c6330175074e0e980ba83a3074405d425d84ba02ea11fc23f017501e64e38bc7116201e2286c7ed0175142632080ba8a032b3c0058c9489fb036405944f7880213ce22d870885cf0b9c5484023905e1742008c01100162da402781a2802f005c01141a9802e06a2275c01721b101b600b806c899f005cad2447b802e11ea0b1c01702c5133600b889c8997005c37640c7802e031a262c01711a5129600b88548943005c4264493802e2122006c0170019038600b80e0890f005c60f436f802e0dba23ec01716ed051e00b814681ff005c07f4367802e0d9a22dc017242504ae00b812a88b3005c308439f802e0e7a223c01723d1111600b86de887b005c9634355802e0d521c2c01707090ef600b83bc8827005c9a4440d802e5462202c01724510e1e00b83868803005c28743ff802e1dea1fec0170bdd0fee00b936e87e3005c38d43e5802e47921f1c0171e090e5600b9238871b005c906437f802e451a1b5c01711290da600b914886cb005c88e4363802e1602015c01700550d7e2ce828286831d0c3b9426584ca02ea11cc23901750cf603894a918410b662d282d505b2289215acb190016297a157c3ad0bf1090e15a82af004a1dcc012832b0db6168414f8242865f005c272884d031a44fa15ac2af004a0cbc12b832b13d2481c25e85a306790abe012832f04a20cac01a829f067615241af82af06922e342388137068221640ab86fb0e124824089855923422172157c035004a0cbc12b82af0682068c0b8c171056a0aec45442b5a0260b047e942af804a0cbc12b81a3035f0abc15a81ae86bf00941978257006a0d8c0d0835f055e047415a82d71fa50abe7c38f89055e3e021afc32f04ae0cac01a82f906820d7a1b1c33b004a0cbc12b8251065600d4238834106c20d8c16b90131fa60b040b84363823a05c21b0c025034d0d7e0d08171023a268c16082bb202505c60b88f96868700941f88a6c86831684aa1433f952e0b54536433d8ee61bec76c42b7867a370473282b71c750cf619e88811bb90cf615782bd1c950cee0128772864b00d454543198572404a17dce59057635d216ec2f705ba11b423b8cbc85ef11e4242848d19710b76663848319750b2e31b80ba853f0a7c164c02512ad0a7e00588ea853b104c05d425f84be02ea149c5f304490a463fd80ba850f3cdc805901119fe3f9a141c50727dd098e00b81b5125500a60fc88c50e11005e00b8025802202ea00fc2630175005e00b8029004a007c4ad800b1c65093e561855284871bec08f414b8296087e374877505a5073610f927a82eb073416f40bb973a2a0c0278ae71506002c5c98769174602ec3b68ba1014605d4a598b9684471c347014201834e065a0fbc81d104a053c8fe888682ff05fc0cd41e3878a13920e1c2030385072e640800b158906ae0058ac0835306d49db419f95ba002c52c4111822242bc85a8683216d0446088868d0d0e42e2088c1112161066e688868b0d22441a0bfc6890d2644120b8c1ab1f1105be135820081fb104455040db80e2121c54c40d18bc25472008c76d0021008e289850d0b7a1c6a00ac023002a031420940a1a35a50548a691fe813b27bc0278a2e80eb1e7c0fb8cb108fe32f2039c47d0a510046050809d067602740398075006a02840088341050e05b4a5a89e501a100461b4809d00e601d40e280a115d615940088c5281a30a44192872701a102760508aa480eb1dc40508769013a05bc19f831900e902763b480a1013a036c07e8ad515ae2aac5cf8f1714cd02766a6809c82df036c07e8aa480eb01cc1b1819f296a2ecc03a40db80662b42069c68d2141030e04091de8143036c06180a101fa01cc0698c0c81b7030c19e80a18ee205bc18c80732ac60cfc21e8bb327aa529c0e0829d0142067ca04832501b5028618c833f27aa0a7421e95630142072c9a583f30e061c1c3748a850b2605440f58e6d0ef614c20b7c16f0ed200cc061416f818602ec0bf87710186013c04ec769063201ccab1833f087a02741b440d38e2605940e2814905a60a3c36192a30bba22c405a880b25e60f82061c7710185032e356869f08b6429a061caa101a601cc1a180cb05ee066c3b481c5006a14940618865234a23ac4778aa70e1a) (q (ReplayFast.packedGroup 6 0x137405886a710221ae436d83152a6e0cb414380fd030a3e140758f26830b0ac47f880eb1e6903f67af82b11ec502c6195809704fe09f423280cd01620cc417e851d01fa147c2a9886310ca454c8d2818512e61f940ee415d85ae09540d7411d8e0e0b44016802506a609240e3811d26a6156c012815d06f50e06190877282bb0a7c3b0832b0eba0ffc3c7411d8b521b0c14f837b0df6047425d86db02b9047616b8341023a3e447c982171f090dee3a0877286a70b5c16881ae86830b5c00580db14ca27b48e48396867f36546c982b11ab90bee0d782d685db0bb417d909521120ac47d642fb85f60cfc1588faf0d023eaa19fd0930d02425a17dd08b0d02421a176c2ed0d0a1a3c7e490c90562437a176d0dd05da0ac47e386891f950bb686386892195076637d81d885a300940d14091875a0242065c5c90195066e1c6875e81db03cc0768eb281e303c40cd42cb9e4a03ec48a42bdaab2036c19f82f0856f25044578f9684b7296406d8a70834b0b5c0d28170817b08c415b4037806e00943fb84ad106a1e5c05e800b04af06e464942518a8e113a016c02d0a1214c40e64243884a105a025c03506020434151402d85a20b2c012832b05a200d402582430d5a0a7c165850f06de1aec3f380cb2a8600b412b82d705f215a42e382a70216454417d8dd084870b44016825705ae1ab40d5c1ab1f3e419415f9054835706ac7e282bd1f7506ae15d82c121b5012e16886ad009600940d18257005a1fac16b415d823e0caa091c861238d012e01a80250e86012c121815d23ee0cac1a28779024505763a180250656057435586a10486012c3a18035053e00941a28e270ef2483c93b85690cba133406c93fb093255741a983810a85057634f86a90cfe090c0258743005a095c12d8035053e00940ae834f068a389c2b4865d099a5574a219029205a3cec7ec81f11bde06aa0aec02502b9090e025802d04a2095c16b802506f60d140b6878f06821ab43f5415d8ef20caa025c74304a20094025815d05da0cac1a2824285db05b419542438f1e0d020aec243031e090c0c4818d00961d0c2a58251053e009419583150a261c9c0ae42438e860944012832b068a1014975404b8e86009419580352a2a1d0c2a58251053e0b5c012834502da0c0c1218537080a31449758ce901be03641fa851d0a76012c176815c880b0b5c121818d0d3e0a021bdc743069f0094195432f9fee3cec0758f6885db15c439383ab23020c520d5c025068a05b4ad1802d04ae0b5c072818d0932050e8178fd9057a4032091c65d054d012e2518025065605b41a2854b04a200d414f804b026e048c283831502ba0a840a1415d8a1e0bb40654143853e1164a2188048097143c29b84a3004a0cac0b683450a96094412d8035053e568c32e84e109c6050c0258507062a510c402832f0999012e0b683450a960a7c20286690502012c1ae41438c9a0d1401283f501622162091c64d0a1e14dc0b683450a96094401a829f2be604dc06c83f5080a15c4478822f0173144ca8a8314805b00941bd80b9039602e40ae80db005a1194012853100e2122c23c8143024651b459341438016050c56440b986f6057405c800b091a11dc0d58531159506ae23b81aa817300b42328251004a02e489480e50502117c1a2807505960caa05cc15d01b600b41a7833f28da02e21a7c34f06f7120c1bd815d01b6002c242846d00e22b243268a6486f70574005848308fe2afa0aec4b7004a00b41bd850f0a6e0b2c241829f156a0cac0ae8410896f0094016837b0a6232044c5847718fa19341a7437b896e0decaac44b7890a01c21bdc4b706f651b42468c8286f70ccc1bd44b780e23204a368332888713ec55880db14c10d3e2988025056a036c60b415d872a54aa016c02d02ba1234221415d82ba19b40e6433f891a1224594402d869e009419f815d08ca00d425b80330656072c55a83e901b600b417844b7804a14240e5434f867e03f40ae866d17ed057619f834f02ba11d634f807088d7002c54e4443859601c20aec025088619fc240847503560572221c1cb082211ac564439d81b62ad21a7c33f0a62142419d433f8cd60b4219bcadf01b62da2199c48d08f2322a168c743039b090c16b412388f2048a0c0c2d710a606e20b3c6db096d0576826847518f9048e5988c8b01b7048c3b58071134e036c0b38333122d048e06d82e50b4d036e4b0800b08862a940ae876712c2002c2218aa502ba1bec392834f062e23a416b807103020cc43af953b0c9e2a7423a92b510c62194437814f0bae48dc9788a6d01b62a7c70185a10d9e4f9c27c87110e1e188431184af02460e7206dc34f062e0a7c22380da8303002c038834f062e110c55285250f8d036e03886fb001648fc54c80db09da249c43388372a5654ec3278a9d03020b420aec34f062e002c16b829f154e24d40e682232352355419b870d0f020cfc54f86c302ba136c2e1807089b717cc38484db0de61be437e92c501fe231c54d91fd2ac1110e190896086b34af416b43378a4a0cdc1ac439d8a8a0e7422145a7869e0caa192c6fb26ad078e2d395372abe078a16bc025064a0b5a2e1d2030d0a1f2a192c00b06490b5e01a8bcc833721cc79280e91e8d064616b8a9682ff10f40c84111822205fc347819a8b83116c8a845b584de124a2d7c04f062d) (ReplayFast.packedGroup 6 0x2da20acc54f2b39044e592896d163900c687a803121d90326445940a80f71854304825e80d3015c015403b80fa00aa01bc5010516095c1f7402f805e00dc01d84a3265210841c9807b235900ee01b802509464ca428a85130a22140c01d8423019250f403481a71b4a338407d8d8e80d300dc25180c9287a00ec1259329036212a42678025009216ac28a84d702b2068c08984a909a6135c1ae806882270bf42df8a1d0331032601b803b09464ca40d884a9099e108c01288e5177e01fc0d385150a2614442818da51a5a03cc6c7403b806e128c99485110a060bac21c83cf004a135c0ab803a805f00bc3968037094616ac25384d5038a1bc48ab403b834e128c01b932909a60f6c24a84211b1e36a410b8daa805f00dc25193290a22129c25484d70a0600bc01a82d7004a09540168439079e00ec19082a902ae069c19f40c38b661efa01dc037094600bc01a8255005a0bac2d584a709aa56e2017c02f0e0e00bc01b84a3265206c428884a9019200ec2848645099e030c372942a807700dc2d584a70946032499481b1004a044c1c987a3007625d2089c02f006e16ac25384a3048e1bc2064c02f094600dc2d584a70192044c37840c98192044e01b84a32652108c12340c9894600dc99483cf084606c48d68573046d00ee3f38592805f0324501824d005e128c01b93290362129c23e8551072650f408983fd0b7e00ec8d640c9806e135406484a3006e4ca421185130a1a009471484d51cee39bc34892a712e90326175870880f700d471481ad1a3900ee01a8e291a3a37a467c8e7b013607f44e2403780760e5c01b403b806e0ddc1638035055a0eb40d883d7019200bc1cc8bbf04b201ec1e98d711cd6350c73b8e6f0076163c29e840326e61fa203dc25903622efc6b88e6b1ce6393471e8d431cee00ec3478585042a14f430083f50fd245cc6f487a90fe20dd41468141001601ea064c0370192091a1ebc37709a61c1c1ec437786ee00dc01a8e7e86ef00dc1bb8397806a38a21bbc037006a39ac1cc8037006a0eb46b8881f0f0a20ac8b98037006a06c4269837707ae39bc5df80f31a850dde064802f006e00d40d884a309a6009412c81c503a239dc204853d072e350c5df83d881930ddc064440988120a141448c9488132d9c1458b7a873300dc123c035105900de0d88247073201042048249005e00b454980250a2a144425484d709f201fc01580b3006e083424381a2806f00b401b44f9804a069c01b44098732559c0208247036212a420485a92abe2314928873f005608ec00f44098732559c5014399804a102416b83991cc2134c1ec82470bee11a616c893a8813134c1ec870707323984251881f111e11a21ccc02509ae055c0d343978d4a176c3bb40379a2636ac6d18409006d091e012804509a6091c1ec85f72ad5091e9df9567048e07240448a032abe1dac03881a71b56363c3478da8848f559c1bb804504aa032401781b1177e0eb40ed85671c52349c9df8255285639cc02281db0b060e64123867f072e350a123d42b277e128c03895150d1e0a2c7238d7b048e0ae45f543999d561a3c6ad83979bd239cc0ff8c58806f128c6898da31b66357404d803686ef0e642888503072e10ec0d884a708fa009427c8495075a134c26b81550bbe0ddc1ec4399804a068c2888503072e10ec253824d005a142428984a309520e64a8d84fb096e15f41548d711cfe0ae471e44fb8016013c64e8bed26ce324a1ccc0250346069c0d885150a2212a41cc87d509fa00aa1cbc1b10952135c26794fd04aa00940d38d9a86ef069c6d183f703620e5c6d48d5d0b1200ec1bb882b22e613ec12c824b177e36ac017853d1a5913ee2888503087600b46cd44f98a22140c2198259086911a62348a3f001627ca279c10d059d136e16989cb089d1316246847915910ea623282dd229e01d2071c3a901c6117225bc937151912162348bea88db1aac132445f926e2f32227c9370ee22f32184c30906fd109605a8580882f2b3425d8ad0881b0a7c206441183fe185a202c29f09e50c262ba830885971afc16542fd83660bf20dbc1b70d760d8a1fac1ff0f350e5e11088be86f700d4438429b8a2a0a6a197c03509890c262b885670aa90b2e18484f0850f015c13140f1865e03c478e80f91ec103c6079959681db158c7fb8f6901de3b52004c0f100120a1c0768ebc83bb03c40ea80ed03ba3af2078c0f105950d4e28484368683013c53842fd814a0184015428783ba21cc004423781a20f8a0eec8731231075e37282d2830b30740278a968023004453840ab81560312098c627046e222400191631221047629281d681fb057c2938eff05ad02c601a82d1016203f408e95df288503f6361829f004a04c41a086e30656076407e4131804a02c4361829f05ae1d041958773026227c455a91c903b20fba098c32b0d860a7c09882f1148221440ec8c9282630cac361829f05ae04c44ff885303b228fa098c18505ad02c636182d7004a02c43a0876701fa04c4208815d030b15e408c8ba9296225ca0aec025144904c64f88ab5157604c455c40fd8016036c17889ed03ba04c453340b181620b44aef40b185a200d4058944302b902c63b382d126a619fc38386c3005a00d414f82d7004a1dac19582390b02510c2b281c72abe00ac1ff815b02aa4d14044821b0252))))) (q (q (q (ReplayFast.packedGroup 6 0x4c3b3832280cb1d6ca3d4029815e004c016834f006a0a7c00480650ee600cc01484430a8e02844b980970146128c05982b4814300d4019834f053e0b5c0af8853243e02840c940b38a6a08144b38387092253c41cf851b07fe0e1498740a18016305c102838709220fa407183fe805300d4019802d069e002c05084ab18422bec61180a3182e192401440a1806a00cc04b8f570301025e01a803300160b5c4b980bd020d0196009800b183a002400980af0df602cc00580350ece01c41f3834f05ae149c03293172a763062032c48d0df615240d1829f12e6067c45c87ff056a06e429a84a3014254f438081d900ca575c7f240298a66057c005870d0226306c60a86c328722194776811d097a05e48be842480272a5c1008aa1026e02bc016834f006a0a7c01495f301b233a404b80b900260a8407f8649018a1604a77803503b652f41c140ff815e0d3c67483452be6128c09b854b01fe48c48a891a10ad103fe057834f2be60a7c06c816d026e152c01686fd0e0603fc0ab84bd27ba45f42c040b981be152c14f835d28860a9c402856b0ae215dc1d585c0812f08e41a295f302da043c18a835d0a0e06f2014c0af069e57cc066823919d204dc54b829f05ae00a423892b107320d7423b81f706b2544c53e8a77044629fa014c0af069e0c0c0b68345006a08e405c95f3019a037c67481370a9600b4004815700521be438186fb0ee60e6423b811f279609dc10d8089012e09842378498823f02bc1a78239068a05b42a5802d053e0b5c478856908ae1a9c0d582550b5610da014c13702ae152c38484e503c6549caa185670756541c9e5806b04c200a405a8a750a4629da089c70d09fe276a083c2d7162e044c2448f13281902f658e81130d9e22ec8fe885716be12bc23b837105de2c6a059c0b10e1102be05e810706421db43a082d70ec202cc090925f015d041e3b68a97017b1d8448f800b06422a5419a80bd0ed601c4005828b0f8e0d5c27a881d104a47448fe950309861d3c55340bd8eda0c5a059c03500660c8c4b88106815f00d41f78c5f19260c8c1b940958d6201c2049d00106323e2203ac2710b69017e02f81651285017e4bc8a5c80970ddc8d6400980120b5c383817b004a012c3b585d90be61a8c19582f90861012e05e807500960c8402f404b817a01d402585f70e0a1c1c004802501260cac0e68773081a0bfc18080af09ba135c13080b305ae068c04a40b385ae11bc0d182bd028502be085813d2a760d0417c8301053e16040a3841d015d01d605e804b0bee1c143838009004a024c14f80750656370c3b982f9068202cc97591a109ca129c08f4095857a127c0a14075817a012c3828707001200943a2873d01660c8404a854b09ca17dc2f0829f02e24d2c0ab83ab010601d4086816b005501d616b851d2802112c03a81aa82e30b5c0d38170817b1c1c16b800902f5025616b80350179012e04980090e0e1c14025834f0ec201c416b803502f608c404a81a50a960c8c2de85f9253e4f1426281aa834b0094004870700960254059cd790349025616b817b00bf00d4468404b804a0e04382952b0ec2009438287070012024c3ae804b114e05b401a85b900be02e404a81cd01661194238829f04c206a4267885911060b720d4c29f0542047a059c16d006a02e4238854905ae0984057810b278a06aa057c29f05ae133c42c83790355017e0d482ff0dfd012e3ae80930ec207343828707001200d42a4829f04720d6ca9d880d05b6129c057805e8013009401a95670f4e00d400482552ace009416b81a708d100262fb8035057254540258009038e08741249567004a0a7c38285e10be61dcc3a2873d06420a9446882a302ae15dc00d8021016609ec1d584e5094235041a681a11b3d09ee2a384e508aa09fa059c67d0a8e114c28e4009838e087415c8255049200d4ab3802501260a7c20186a30b721d6c3ae87610bee0cac18080092a2a09ec150849d04a2114422680b3005604e424981a105e509eea8a8549053e0fec153801b02164daa004c5490012042c14f829706ba09ea14bc2bd03460a5a004c0352a2a13948d0800888070ae41a08761069d0dde2fb917886e70b5c0b28373163a444c89c928486e70b5c42989d485731c1c15c42018016080215cc255006a559c16b837305720ddc76480f51f4d0dde16b825506e600d4ab3837708060acc07a8ec6880703d448242b985ae09541b980352ace0ae41bb82bf056203d478042b985ae09541b980352ace0ae448280f521310ae601a956705ae0ae484180f51df90dce1b989008403036c52d40938b36167c2b58567006a0b5c0bd8403054a0a9c17f801b01261a8c2f488ca812715ac2cf859b080600d416b817b054a5454153859f05ae166c0bd810b0026009419087730a920c9438285ed0bd6024c0ab84e5034a4684100440385ae00d44f482a502f50ff6227807087af4ac4249859909410e662358ab0872f1314005833286ef0ddc15f82b121190dde7d882b31f490dce1b98f4d05623d3a1b9c2bf05723d2a1a0c2f9064902be05780a504c10cfe1aa88d4820f041c57d42fd8a22557c1b994fe85d72da40058a78855306c40da825e84af13ac891802a849b12242418477155a2abc8d98ab0848f03240a4844e846f19b40728460842f113ca2180c883fb0b3422741ad8682) (ReplayFast.packedGroup 6 0x68c8688351005a01c435190f5042a06b404491a1046e0562016c0e5072d008e004802d21e2008c7aa80f92145008e004802d21e2428c01180f31eed008e00480392146092c83f8605005a43c434580e30c9e0134787805121ea1ac42d8808b043641dc01187e310fa206c32f84730ba9022e012889280a300e401682210115013600490a3011a00b60048039214600b478780f501de3d547bb804d00a241dc10e827321a243d48738351038a092c43d907f0fea1fc430287f922e6079411990fb05ca55bc7384051801200b478790a301de3ddc06d805101fb009410640518012428c0168f0f03be193c01c80f501fa3d52026c009005a3c3c85180f51eaa00e4327804d00a203f6125827c80a303f4004802d1e1e428c0778f7704da41fc06d818f009a41dca5c87db230e0094071828b1bd60144172874b0699013602680fd81b600940718010809b00240168f0f214603bc7bb827321ce0d44868402d801200e4071864f009a41fc00f80fd014a041483b85b7020e088487a802d099243b42c48023232d041e004810520ee03f402b90a3009a41fc302801f0072010432787d10f5e0eb41e790f5005a43b42c483f4820b002401c81b1009a007c07e806900ae39dc73c821b10260dd207ec009009a41fc01c80412146038c7bb809f29be41dc10d8f4910460eb41e790f521da1624a38887d22e6125a026c00901fa013483b40fd801200e41258f55214603ac1348f76809b002401c824b1eaa428c02680eb1eed01360048039009a20bc3f890a321a20104071864f00ae09b48738351051a00b41108d6a809b002485185b70099038e00490a301c63c3c868821503f643d4694907681c70024851821321a1022e00480390082022c0d88069026a015c047864f1cee39e42cf83cb07a216f4272958911860a0c08795470d7a0d8a026d06321a100e6004905f21a200e410390a280730024868905f1f8200e407f80fd0012013413480e320ed03fe004825e81fb0024868905f03760aec7e040e3a0be1f344178b86811b03ec878404d80123ddc851804d01de3c3a026c00920be428c046805b20ee07cc0268b790fb61f3c07f80b304be02a407e408d801203fc071867f016600fc12f80a921460aa482f802b020a1abc87a820b02260234264814121da06fc3e787f3051a002c0838fc082270024105858b075a0f3ca38838f21d9041e00480390fa61eac09282bb21a103fe00490a301fe3dda071c00921463ddc07180ff81e643c2071c009016600fc12f80a90552038c02d802b004a0024133863b03464072071c00901c607c40598f7720be41dc02a8b790fb61f3c00481bf21da108c1e7849e81c70024059825f0152428c7bb905f01c641dc02a81f316f21f6c3e780fd837e132487640e3801202cc01f825f01520aa473b8e7900b64a84409802a81b7002480e40d38012406a05ec13900b2055a05cc00913ae07f2059c00904c902c6004801e815f161430082150b661f8c43081c280d300fc0528068814704dc0f08198814306843fe409d8ae215ac1f8850c8137427c5d690a4812f17b42d6409385560a9c11f81cf0055019600484da80c725c42d7872a806b00d434880d2806b43bc347909e805b428c87a868921f100a60048790802729f40278b808013009400980290342018c01a81f100120b5c0168255049201940498097013602747ff409b81420afc80790110b0e1a3c79b8fe70c02026c67f8d0b20161fbc3c4862707ee101c49d944d2019028681a90390d1e028204bcf911f0a3e4c7c68f271f063e24347809681433ffc81c8fef20263cf4812809781360d449da8d0a812702bc16b806501260be41a740938126025c7cb82b12009025e15982bf1f0d019601a80290161018e057834f0472018c01a802905ae019405882b680cb00b401a802905ae01947c982c1016240e2032c0af069e0b9405180090b2201943478f911fda18040504065815e0d3c17280a3006a07c401482d7012e01942c886010261028e16b8f8505763fca04bc0970b2202bc1a782f905ca00d40f88029002618040508f8d10da1fa43f7917322c61e243f8944f0c4a0a34297800b01b60d4405988fb13d9028601a81f10072504c8844097806a00a416b80658162025a031c02d006a07c401480091f9e3f6c7ee868f0b0a0bec03182e505fe01c47e6860110da1fa43f791730ff21e243f88627051a002c05984831fb21a9c8e38fde806b00d403291ad01410196009802900ca06840049568814302bc1a78239002600a403281a1001200b405082552ad1028605180130052068400480a081670e7417840a380260b6416b40a19fe6403c8088f371fce1cdc805409d857e3fca032c33704b601940cf40979fde0b047c1406581b603f45034029802602bc0048029069e05b401a832318a208e41a284e302761c243619443062a1c2c04e8aa109de276c55240298026069c03187310051018e057834e805302bc3b98035001200a409d834f0df61c24a21823908e100a6057801318a20d3a009c0af006a0a7c00482d70026002c1a780290a9604dc2d28323009e0d245ef80cd012e01c419286fb1172193c0e580631926048469986cf18161304274884b18ee019494f94030a062efc17e8d8080cb322c199844880c71bec2519151040a01941d1806302ce003204bc029006a)) (q (ReplayFast.packedGroup 6 0x45fc19d422987b205da0d5c2db00162b220d4c6af00e106961f885390341066607a8130827b12540bb413b834a06643478192820f044406983b3035103ee08281ab02b103e6114834281ef03e407d814301ee041a07dc0fb01ea04f207cc10503aa03e409d40e99de63d0c0748f6e866f1ab419d433584da022a199c99506750cae13482f286471bec19d423184621a4434181988463050c342819e8427084c01b41b9846206e20a3c2150406051a08fc151013e07fc08f41ab876606aa0d2c6850d02056208ec11d034a0ecc0dc4081810205da190c3a102ed070605a81c0863309c4045406384e202c2012c02500c50c5e012845e80bf009402f424d804a093218ac025096d0ad601282b4832300940c84311804a0cf2185c02511cd072e01281ca861300943bf4303804a25c2180c025067107ce01281f285ff00945b242fd804a2dd20cec02503390bee0128c2285f300944ac42f1804a2552177c025190d0bae0128c7c85bb009460c42db804a322a16cc02515690b5e0128bcc8587009457d42c1804a2c7215ec02515e90aee012834c8547009460e4247836e091a149c877044e0d0a10bc6690bb21ac2017c4a3005e45e2014c02507fa044c014828b17d5082e1ee8176811302240bb41fd82be149c48141bd8916069e1f4935502ed068e0fc8342832f20e43e14185804a061201ec025007905de49c8176831b11f445a4177804a3052051c025184100fe082816703fe047201cc03f008202ca00dc6f90e060aac05c40138026113c00d8239011603fc34f8039283e0a041a282d1005902860db81bc8073028400fc0250f4d006e00d8767089e00941a681fc8037009405080130036007c0598237007e1e9a00fc0250ece0c8c35686a9003e022c111826d04d2062405181f914e229fc01c818d066a05da0c6c0250f620baa00fc829089e085c0f0401b80260284089818d0036007c12986a90d3e036c069818f0416000a00fc1370166007ca0f8152803f03fc059813726d2065c133829306864f7400f40a186c200b4227401b831a044c05981310d521a7c069818f0b16082ca1d93f3238d004e012844f0a6202cc07f80c10472004c0d3801b004a028200dc33f054606ba009c44f0a6203fc11c82bb057a04d4254801b0ed61d9c22781a3064605a40098293057f099c05140138a964f2c012872b03c207e4361801314fe22cc53c41a3804a1dac0d180d30226063410587d7004a1d9c227829304ce07f64b881fc857b113c29880ff04720a8c06442bb8e0e078215cc025152d000e2c591c710fa21fc8b987cf092e000c95942b78476022a159c22504d603fa158c34504720c2413e414b8df6052a154c025155e013c0e542a7804a305a14ec139167d0a6609a8156813b009418b40098012027204dc009013500d6004803481430024050429780120aa2123c009048d085e004821680f7002403d428d801211b213ec0090af909ee004855c84cb00242cb40158012005212fc0090ad90976004850c84b7002414e42558012495a124c0090b2908fe0049598846f00242a6423380120b0a118c0090c55088e00488ce8423002410842098012082210ec0090c25083600488aa840f00242204205801215ca100c00911c507f600487de83ef002441341f580120a620f9c00913750796004919883c700241de41e18012272a0efc009296d076e00494b48193002406441cd80121ce20dfc009280d06f60048368837700247a941b9801241d20d6c00921c906ae004909c8353002480b41a5801241ca0d0c0090e91067e00490f2833300248524193801243da0c7c009203d06360048fd4830300247c5417d801238a20bbc00921c505c60048d9c82d70024188416780123c320acc0092141054600490ce828f002483441438012427a09ec0091ea104ee0048eb48263002479c412580123f8a08fc00920dd04760048ee6822700247fa411180123b4a083c0091e8104160048ef081e700247ba40e380120c2a06dc0091fd1035e004907c815300247b2409f8012423a04ac0091e05023608880948117002412e406f801243ba02ac00920310146004825d0852097a026c3a712dd00f63668a94807700243ee403996b6002c53740378012401a018c0091b3500b600487fc80470024284825e803f00240fa40119cd200ea000c009004643e473b82a92146009401686a700023ddc07780eb1e1e40747aa801f0f1a43d401883f70846109c87681a7034643440a884b91f82085401b8071095a0a2c87d80110b52022403e849d099e09440b4812a806300240008f77214603ac7aa801f049641fc04f802d01de3c3c01190f90f1a43d480e86a7004a126c21f87d920ee015403787e10f32035c0be81a2803f002485180011eee03ac7aa825f0152417c0778f0f27ba002485180011eee03ac7aa901d004643e401686a7004a108c87681a7007a43440a08fc10576081c03881bb051605dc3e940018012008c87c8271001200b401190f90d4e4f7c00f842321da09dc83b80a5214609e4228849d075a0fdc01282a9007243d4018858903fe3c3c000806928c20a2c09d816927d2568c044801080730024016802321f21a9c9ef8419084e114424e80251cee39e42dc83c7203a068c0c4818d2262452a016c009004643e485190f101e63ddc07d8f0f203a09e48738025034e) (q (ReplayFast.packedGroup 6 0xcc14380612226218c8e888650bae14b414f876b00e212040d1815f0c8e08e438f86e5029e454c005820d02421564198936d030650d426880cd05f61d4c1d1864f00f6186406a846306c60c840e8807282670a1c097c03d025b07f4030852d26fe068a00bc6e504ba0b4c38e81d1002e1012090c5050a2e068208dc26f01fd00ce030800b0066048416b403380160b5c01980612226224443286c31dda211c01e82910482046c0af81a28237018488988651dda046a08fc11902b90186143800b00c2002c5db81650a4e047c3b3876b01461c4c0968133276602d40a0814d10c6219440591a525465414361861b016204bc116927105e9053629f94830aa612fc0a6414185524a5411741338ed6028c389816505ca149c027853f00161edc77687c110ca22f4a4185532a0a12fc23383f905520c04036411f823e04b438980710a4e04cc39a88bb23fa2df2099c72d00160c42097c44f016208b426382f480c300f40308bb6825b018401e813309da0d6449f411b8242492208cc141050e013c0ce8093050e2ea44328eed009e149c0058119007a017c18d8179016a046c09681c505ad04b627780b30c3653e408fc4bb0145046e143804f17522194776800b0232017c9308bb682330a1c0a0804f033a046408d8180823304b4051828700c2013c277800b0582057c9af8119023d04b6143804f00c2002c096812f061e0b02096cba910ca3bb4277804f0016046ca6b8d3302e6070415e411f850e2ea44328eed0282013c0ce800b025a0af4242811b032a02d408f412d838a075a08fc52711fa04b4066811e850f002c151423fa65a05da109c489035507ee02381e2833310840f3414584d202c2088c11303320442085c02b27d2039a078c0ff085e022a049c3430123044c1098113028a04440f8809107520e9c35486a30162024c3c3827e81270e9c04886a901620a5c35183a904fe577c0344091875602441d4823e81230ea40488d871b1e07ec6ca4091874e07c402095670b3e0bfc08580912bbe03c415785710b76016404983ac81e30e9c12580412ace0bfc08580912bbe0a1c35780f081230e9c0f891a30121042e1d395670082092c17580f1050e0d1c08583ad8e0e0b3a1a3c3a72ace0bfc2cf83a703e20d1c1ef43ab8756044a1d3c3a702250ea608983a90757084c08843a99a520e9e0698215006d0e9635680708747195c99143a1868e01c21c5c33d07150e0e1f4838282c70e540b1439d80b6023a1ccc05909ca023c1a742dfa6520b7c8c24397839e071426543918cda01c21c7c53100e10e2e1538372870f0c842304383864211720a5c29f0295024e0da8092863f136418f43819d86082a03ac1b500e90b9e14f84f6848b091417341a58a120692030c04f00c10df62848644811f0eb40474379875a12721bbc3ad07150dd61d6839082ef0f6c0bb437387aa05da1b6c48f02ed0da61e6817686bb0f3c0bb435986fa05da1abc3c902ed0d3e1e28176869b0f0c0bb4349878205da1a3c5f102ed021e04381768683178c0bb433d8bbe05da17cc3cb02ed0bde2f5817685e30f1c0bb42ef87a205da175c3d302ed01fe03f8176810b02140bb42e9874a05da153c3a302ed092614f8362848324a4153415d92360572117c2ef00162b1a0fec91f05f5076e178800b11d106fe17c800b11d9058e0d9816281ab0e9ca96406181aa07f40d188d902be028c293800b00c20cc4036c2e905f5018616880d5034601c4293800b05d6193c030824108ee154c431836d054e14c411c856901624e24140406185d6193c0ed8071047209242b481bf050201842a384a32666004ca0a84eb02160a84117806d27950bae038884f048219b40c7424180160b720fec05301ab12ec0d180d503b319fc19d40d58e4a0d1c3b086fb03b62654051953b03b2193c120920700160bdc17580d503f90ce614c802a864b134c9fa42b58bee05da154c00b05520ad20d1c00b030a068a074c0e9064a03bc07a8f22864b3adc0758ec085e70fc41b281a0806b00d400042cda6521b8c99480490b563b8c90242bb8cca1ac2131c0b104c60bca155c2392add08de15d82ab008608da15dc557206e148415d42aba06e16ac99482ab0577150437184048557010c2d58ee3265240dc37181a10e3a10120f2c3dd02ee079415583391ded0aae1d783b51de907961ee81e502ed091eae682ba83df1dac2e68070831709a41494187830e062a0f2d0af1df20ec485641b986560a4a0c5c18903160daa0d7c1b1036a008a0a3c48908fe072a08fc06b05e5028e552800b014503961a595f303ca09c41924003847a000a032c297007208841e992fd016603fc03495df044202cc3308039050e0f4c97e8135095208f42de80e50bd2091c03240e5893a039416840c7823e051c0dc815880f711ac16e402983a2143c07f400f8e0e0cf2001c0ff0aa203fc04585370af615dc2b780c70c1601ec414833b132a0d2c1a382d10556000c1a0942104e60a4c0d78707097a0b34014400381fe022c29b857b0aee15bc063833b0c1601ec4ca834b05a2003c306827f0ca20ea40f780ed1fb23fdc8168feb03e234a4001902886831544a0f433f847a03fa19ec22b04120d0a0d1ca5b00160b0a041c225034500460418010827704ec000416384ce058a19cd0ab076642ba0a4c149062d0c0618082b485b7) (ReplayFast.packedGroup 6 0x3600f806d019246b402485ab0362045c1ba85350db64d2c0658249099e04d4aef815705a208842a592b1011a00340674117803e46b404482b5047d032e064843907d60922036c01f235a16ac02481e700da02240a0406d803e46b42d5804903ce02240ad405580120b32002c01f0b5601248d681f106e201ac110821b0112079c1fb805508ca10842118005286e13b44338837030a0ee41cd81130002104409240058546044c000803702620494069828b082216140e1800502bd0156044822100aa122c02680710a62516a00fc01f2652045c0b082d1003e4ca408b86eb059e4ccc28385ab0092079c16681c505fe00bc0d8813704fa01b40ab84df08b61be437d87050b8a513419d80cb0575045e0e280dc81ef06740484093858e4ac200fc1c50126007c1b0406d80da1c2206ec1790685007e0d8804901ee007c08b807f05de0d742d581c505fe00bc06e8259099e023409a839902aa060409540dd803e045c177835d01ee16ac0d880dd0a6210e445083eb07da013c08782c7080903760d8804901ee007c08b807f06ba16ac0e282ff005e037409b839902aa116c0c3855107d622dc28e40dd85a2007c08b81c5068601c4144835d02f603740a14185877613041df418386761c2419e838c8303061c16840f7883e10b42158535016203dca1e808d04e2088a06ec071091a11e40d580dd070505eeaef8049036200ac09c815482f30d840484173891a11e40d541178b56012408b837482df09b43dc4007800e09320b2c0070321057e003879282bb001c7194153800e2b320a7c007057105360038ad280df026c0378689033d052e24d80090645032e34f86a906de032a0a2d1310675048e07b821101f2126c004812306761d5c13882430161048e07b849b001201c4091813b0df60cda07cc6ad028a03e2091c29f09360de4004833b132a55543908349054e0632090c1c90165047e2cf828c8193085c03880c90b7200d2064c21700be01c203cc2d100a90136239821280131dac02680710e5a0024003831506c2015424682d9082e27d4122915480470d8402a400980f20024370804d0ec214e4284829f2696047c288850b0a2e14641f483eb07da07cc22d80230a7214240e3802b026a032208fc4bb0a7214241be84330182133c1ba8135021b02240ab4009800e0c5414f80090522097438e840101760b9c0e4817a8193139418f808c80f3001c1a18315009a01c4284807901920d4c1be91ad021a0482064c04d0a12008ca1591ad05060972011c007062a0134284802303c21c1c046826b010501e61448200809b001c2848079009a047c18a80c906861dac0388123118a1c1c0b782ec8247001c0648343062a047c02680790ec201c414485090e0e0004091836d03de0562091c123039a09ac0fc4123800e01c4184868105aa0542064c00702460c5403c80c8825f001c0974123809a092c29c8509029610ec1f481230ed60de4044813282471424026824b0a72052c21d83eb023e0a7c0a6812307c50536284804d049614e40a5843b07d21dac1bc414b838e0134125811f0b5214240a584bb06e9052e1ae8119025205063b782d082534d4c0a9813504c5047e026811f0252092c8d6825e8253001c03c817b0629047e003829f001201e418a817b023e097208cc3610221013629c829f00460464094800904ba1c740a081c90ed60a7c179837904ca100402641418a7214240118129024220cc08c9571068607bc0ac828900a504a62848207000e008c2d481290232071c1ba80790a72142414f873b0e0e1dac381837900e20fa421d831502664d2c1c284cf095209441764133800e0d84097c191006d04b61b0803682531424371953f084602c2091c2a7068208a208fc71d053e072427b4119827a01e4003831500e2080414582b8821b0aac0114079821a01e4284811e821b01e439d810d023211bc2549442821b0434a21411f855602c208cc54b05a205c203cc29f00f1035603b81ef02cd01e600482910549013e042804e80db0d342724067a796019c03f817680c3071400183f30dba0cbc2008cec80bf08c4000404f80fe00aa005c2390079001e0058185009e001c051806100160352027c11f009e046402f811f00160a8c0d1815f0296018429680070146444c036833105f61c3443291a509ce39a40ab8239025204e4968831d019a0e5a02fc0070146002c01e805f0346048c0968079023e00f40968299000e028c389800b0592018415181fd09ce444c861876729f2218c36181570c360c4440582cf0272133c2af412d800e028c030800b05ae3c641514123809e047c08cc08905a2024a06ac2d70ffe0a8a039c2b50e11013e143804f00c213a400380a31a660464005848905a20154048834300e617cc0698113006e1ab435382e30002063c4048585024501ce143811f009e0b440488343053e4d4c244805506f2232406a95df038a01cc26782b681ab002c03084e9000e028c69982d680e7047caef8007023e00ac0e7934506f654ec19d4033826e4b72003c761050e00cc372800704820a4409740078066047c372857f00c20a1c3b580710902001c0948139026a04b401e871f0346078c0af833115d9001e0308287222621942968033053e1dac03886e510860bfc099864700e6186c2a0852106ca101419e85cb0b7a103c0038d5080e7)))) (q (q (ReplayFast.packedGroup 6 0x109c05f80690f0e2efc02b8135011e04f41b6835701ce05a40a24031806214a40198039027a047c090834300ee02cc05881d304d2010c01f4039806600c4294807100c614a4059859f027500ce0188529016600e401881c90686074c2cf8033027a08741ce80c680670124018852905c20d84168803301d100e601881c90686167c1d340318092026c01c806d00920104018849101d100c60328030808300c402080658072044404882eb06860de429880648083081412d80390cf60444048834304420cd42f080ce806300e4020811101220d0c039805702e200c4043809301ce124433d806f00e1024e11d80ad07c202c41f38242810f0cec19b8491016208ec0734073807201b6054811301d604c2020c25b0072010403680b30a62024c1bc808700e5024e05b833a810f021404380dc8083096c01c8049012614c417080b104760264020811902de087204cc35502fd024e12d80910686071c039c899067500e603986af0a6202c411d820504b602cc02488b505a200e412a8009013211140e2809303da032e0638342807301cc357820504b614c40598049096204f4248836105a204dc2a5845b007203f410e885d2b86038c49f84050ae24f1a01cc04900e6124409e86af0146032c102825b08b614c4058823b05a222d413e80b309620b841b081370a96227c13480e3062e00e407c80fb03fe047201cc03903ea55bc1eb40cb88ca032c0ac81bb00d603ac046815101e60d4407e81ac80e70d8416881370a960124074834b016e0de4076829f07ce052c4ca835b094e13941ab82f105a2152c1b08137016e0d2c0398123043903b61b082d1009203a405b8379069604dc2a587610df603b414f82db03060bc44ca82c509c903b61b0804901d21bec16880b706f20d2c09b86dd04b608141ad8363054e08d2074c33b0137026c00440e38ac207140ab80bd011d016602c808e81a3577c01540cb81f6059c07a81ba815716f4157409b8dca097a046c2dd0546065ca06406d80da0a4a037c0d302261a240c7404b8a62012a02ac5030a2210d2025c055086d011e7178d4b01d63492021c057011d00ee0e581a703550086024800d004200ec0258043008e21da025c04900760234006809b009601bc2a482ff00260cea037c021007600340fc80490076023404d804b019600840f8800d000606cc22d80ab01a215c4037812901e2190c00986eb0e1101be0f8806f00b64f2c00680030366116c11d8313094204d407b40d1804207c4693809a815713842698398813700ec010800d041101be00684a909460c4c094404b8a1208da01dc00d00750086006802100771c1c037402180420034041401f811a14c400f807080430124065800d000606cc02580470076099c094808b01e2128c0f380ab1ab20d3c1a18089033a0314010845b027e026a055c03b009609cc02482d101d9011e0238043011609a40ee403b81a201240658343001a000c0f5806f036e00ec0a4404b81a206cc02480cb001a000c1a181eb06c6038c13380ff01e2012c35c80e8809709cc133808b008e032c07881e7070e04a40d981eb06c6129c2a5804b015503a60d981eb06c60fc435f80b90c85038e02480cb001a000c0d981eb06c6036407186bb021e011c02180e8821f07a40d992b1005503a6045826901d1036606c823b0501038e006806e81a306cc02480cb001a000c19880d1068607ac067802506fe09f2068c0d103d60d0a068c33103660124065800d00060d8c067834303d20c0c11c80e306fe0a840fd808a819f0e540cd40cb8b46167404640ab808e0314053948a809712d4037404980960da41ae800d0156062c00680ab047a012c1b4835d0196089c06780d10b460122068c1b502c5033e055804b06ba0da400680cb044e099c11c8049004a094c07440ab80960da41ae800d019e043c08b849b0a8e19e4065941701fe022c09485a301a2011c2518ee30155032e0658342825303fc1c9808a822f1a8407f410f801a033c025834901fe022c023810f018a44cc356849a821f003408740ab87e202aa087d5e3011503462d18294819f1084211826081970034025835d06d2082204dc17109c901b6195808a80970034119804b11920ddc28780488097012c168800d00da011c1c488c90f1602dc059827b066d01be0f082d3062d012e006806f0096011c045404b809603fa037c00d00da011c021806f051a06e2037c00d04662322036c04b00930034119804880ab0034059404b8b460662024c0b301fe011ca0d402f84d60a4a00fc06f01361a4c3458192801b007c0028165025a001600f806d001a012c0658005235a105420f8423084216ac0248055005e0b4409b81b12696055c064818701120f9c35c80b106f20d9c27840cb8096007c8d6806d001a105420f84230842012402a802f03621d9c058934b000a0b440648137030e0b2c183810f08f50016006806d003e46b421184210092001409440c985a2152c0c3851c8097007c8d6806d001a108c2d5804b0be60814202404b803e01b402a82db240e012a039c2d103120872006c00d003e46b40648089056a01cc26f8176819301b400685ab0092481c1ba400d8b56012400f91ad001a0dd40258089047d0036036800d083610ac2a885310b56012400f8055235a00bc0d886db2696092419d82fd07ce147406881810009) (q (ReplayFast.packedGroup 6 0x4005808b0012005409b8329012900260008828800f0904000c00d002e00240008007005601e40de8010800f002400b81d90df6006c0038001004222b43af401b8cf600460068017000205cc03c400d800e0044010800d063200041114017800e00040254011801200040038437071e0764456834b01c619dc05b86fb00aa152c0b98023026e139400888dd01be01740ee4011800e000421b838f0012076405b81730046005c105808906860a240a14007803e005c0008011071e0a5c00d801d072201b4043804d004e05e41b083430102133c01688d50566001c006824b043607241868405019e0282003c02702f20d0c1b0801b0022007c00b838f0566077c0068007054500b600e801b0022007c1c8804d004e05e41a1808106c20e3c14b80bf0182005c00080ad0215009e00d8011003e0e440268001002e0e3c043806d003a0224016827101fe00342528026805b00441c78297017e006c00f8391009a00740278089068600fc09a807f002e03041b58275018d007600b801f003a003401780f0803b006c008838f002e000410580bd0099006e000801700220e3c004801f003601e404380430236003449f801d2562549c05981d108090076000801700220e3c0118297003e006c13c811b001a007413a84cf00fa032a00ec017000207940ea80ef0701006e00080790a96005c008838f00460a5c06084cd053600b400e88c302d2061c006801b053a020a00ec011071e000403c801700460074016801f017e03041fb889f00ea09dc01290a921fa420487f90790b0a07fc061402d80de002c000806301fe0034141401d824e007a008c01f0012028c00b800103b21bec00e80790046004414582c90546035433886770e12111c1f28bb729a20c5a00ec009003900ae3ae81d8803f005c000801e804f48641b94017829e005c000828b0286002400b801d80020fdc2468479091607640b9867b0075005e2e58001002e152c039806907420d0c03b801d02861224026830b012604140be806525ea016200ec0770012028c1428099009a023200bc2d1012201cc1a140118002050a004c50900a6000401a8009002216e437285090a7206bc00081a106be0692008c0010a12017c02940018002005c1a14001800200c401980a3084e02d406080bf0092119400e836105a212e409b829f02ae4d2c03580890056061c07384a92562491c013828b02061e743d091a510d24ad40a9802d07e6521c008402d8a560c5c1f386cf0fca0532013c2a3176e102c066836b00ae53440308316803b00c406080bf005a0074013815c805b00dc0188001006610a401680e703b204bc1f981750dba1c1c1fd88fe805b00b4018842900020db415a8113051623e415182dd109e0b0a01bc031018202fc0aa813502720572016c031018210a414b8001006622640ec400180a200040ad8031018210a414b80bf05a210f4000815700a100060288031008210a414b80330832109c06080bf009201f401584a900020b4406484b925620f9c03982cb0d7e03fc9e381c90166023a000c0310852010418b802d0442092c10d81130002036c09280d3015e00da028c13300830374024804100a206a41b0810680a300c402080c1038a037461c805b03520892020c1c500a200c42148297018202ac168804100fa061c03982bf010501060e280dd008208aa055c1c5015600c405f80c108520a5c03e80d0815706a41154033806600c42148009038a0cfc0d7804919da11142d680e0806700cc01840718cfe02aa025c04b00e103a633f88c881cf19fc1bc40e58cfe126a071c67f0665037609e8070807b104c01e40d581ca00f2067c2e5048d02f6a2d8070805300a403840a1814200f200dc2e5003601c2008c0110079004e0098070817700f41588070817302e403840b385ca02ea056c32d00e100961728024815357cc01e409b896600f204cd39f00e1025e0fb803c812b116401e4093873e01c2047c40d0079021e332807080e717cc038406f82da00f2036c66900e101a62f2807080cb1aa4038406382d600f202bc3050079010e1a2803c8083005c3578031068610a414b80c1083202fc1bc8547008217b42f0870706760e3433d8257095211bc279810902ae04ca020c031002e0d0c019c429052e00240e280030bc200240e280310852012422280970349005e00b803300821abc00b80330082002417f803102f210a414b80c100e20a24021807706f233bc3828299099e13ac09c829d288d010e00b8033008200c4214829700121b9419e82f7034901060048049008201c402185cd0452137c3728708808700c40bc8429052e030405f804929d208a417483388083035409e4033802e028c0198491027a01dc0208105042a0252020c07708ca023414286af1df100ce018817908520a5c06080bf00660cec38185492b4e02f419c403385b600c40bc8071051210a414b80c1084e041403b82f705e20cf419d838d070a05f401c4017806200cc0518429052e030405f803f087a005c004403f85a20242019c03108520a5c05f872d007e00cc018872d03e203041ce808f03f21abc1bc95510cf60cea019c1f10e5a00cc01880c1049601041ce827f0f1a1a9c03882890b9a0562020c0310e5a10a414b80bf007f04f41ab8179009e12a409a833b0073152468a4033806210a414b80c10832) (ReplayFast.packedGroup 4 0x28a001c00305f1001e00884df0df607f4003956110de21a43d2889b0202002c066864f0026118403d400180d6004400f800100920d5c9c8801d10de21a43d2889b0202002c00c80cd0c9e186c23183250a0a145c42e803900121c0c0d04029804a05041b04027813a009c00880150285009e000802505a20d8409b810c804b005408940238002007c02483210451000e03880028003000407480028043000416f401f80060004072401d8002093a00dc001158500664188002802f000404d40158516000a009c657000500462468002801f000429d400d8b9a000a005c699000500260ec8003829e027400082412ac221948d28053014623640fe870d001a000c0d895050c36002c0588009008a031400c80a7014a003c1988909012e132c0e880ba801f000400688d900a6028c0fe800b04821c34ab08865234a541430f85250e66163443191d103b606fc3c0874f050a1bd437b8343228a4b8403980d6801b000402980a311b20094389824103fa5584459878110c61b0c14291d106861d3c03991e28007000402980a300061c4c46c8025048207f4ab088b3064e218c3619505101602e430d828f022a03fa001c001002a00441fe800b0006022c07f8029007a0e9423a80210716051c03c8023001a010c06c93dd001d00461568012801b))) (q (ReplayFast.packedGroup 2 0xe09b854b0006135426f806706e600148204003826e0edc384801b003a008436186e510ca0dcc0518009001e46948f08016800300941b0802706860b5418b82d1026e152c04e8011002a00a40358001000e0edc10f801b003a219443791a50f4a040408180cd016a011c42e80030e121b0c37280a923c2) (q (ReplayFast.packedGroup 1 0xe01383430002083c1018219001a172c012836105aa0c5c14f82d1026e02740088015010a01fc0c3800300924e4400e886f246e1e9408091f10205) (ReplayFast.packedGroup 0 0x14f002a027c0138343013a004400085cb0432083c00180231dbd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36728 : (runProg 6 (evenMask 217) (s36728,get4 s36728 0) p36728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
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
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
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
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h64 h74 h78 h87 h88 h91 h92 h108 h112 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36728 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3581,(R (R Z7343 u16 16) u92 92),(R u1 Z3 1)⟩,⟨Z997,(R Z4932 u112 112),Z997,Z997⟩,⟨Z1953,Z5652,Z1953,Z1953⟩,⟨(R u49 Z2688 49),(R Z6402 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z177,Z3795,Z7606,Z177⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5089 u22 22) u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2063,(R Z5763 u112 112),Z2063,Z2063⟩,⟨Z2841,Z6602,Z2841,Z2841⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4176 u78 78),Z7833,(R (R u8 Z378 8) u16 16)⟩,⟨Z1498,(R (R Z5251 u27 27) u91 91),Z1498,Z1498⟩,⟨(R u109 Z2313 109),Z6002,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3042 107),Z6837,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4505 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1770,(R Z5410 u112 112),Z1770,Z1770⟩,⟨(R u113 Z2521 113),(R Z6226 u74 74),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3324,(R (R Z7173 u16 16) u74 74),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3616,(R (R Z7368 u16 16) u30 30),(R u65 Z28 65)⟩,⟨Z1031,Z4990,Z1031,Z1031⟩,⟨Z1981,(R (R Z5670 u27 27) u91 91),Z1981,Z1981⟩,⟨Z2745,Z6442,Z2745,Z2745⟩⟩,⟨⟨(R u1 Z211 1),Z3832,(R (R Z7655 u30 30) u88 88),(R u1 Z211 1)⟩,⟨Z1299,(R (R (R (R Z5133 u27 27) u78 78) u91 91) u112 112),Z1299,Z1299⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5788,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2869,Z6676,Z2869,Z2869⟩⟩,⟨⟨Z478,Z4248,Z478,Z478⟩,⟨Z1554,Z5273,Z1554,Z1554⟩,⟨(R u45 Z2330 45),Z6070,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3143 109),(R Z6892 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z826 u78 78) u112 112),Z4559,(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨(R u107 Z1815 107),(R (R (R Z5452 u22 22) u27 27) u91 91),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2553 113),(R Z6264 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3395,(R Z7200 u74 74),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3671,Z7405,(R u65 Z64 65)⟩,⟨Z1077,(R Z5016 u112 112),Z1077,Z1077⟩,⟨Z2008,(R (R (R Z5688 u27 27) u91 91) u112 112),Z2008,Z2008⟩,⟨Z2780,Z6506,Z2780,Z2780⟩⟩,⟨⟨Z292,Z3881,(R Z7701 u30 30),Z292⟩,⟨Z1327,(R Z5165 u78 78),Z1327,Z1327⟩,⟨(R u43 Z2212 43),Z5837,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2942,Z6740,Z2942,Z2942⟩⟩,⟨⟨Z565,Z4438,Z565,Z565⟩,⟨Z1601,Z5342,Z1601,Z1601⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6132 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u128 Z3197 128),(R (R Z6973 u30 30) u88 88),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z907,Z4592,Z907,Z907⟩,⟨Z1864,(R (R Z5494 u22 22) u112 112),Z1864,Z1864⟩,⟨(R u113 Z2613 113),(R Z6310 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3458,(R (R Z7261 u30 30) u74 74),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R Z7458 u30 30),(R u65 Z126 65)⟩,⟨(R Z1144 u88 88),(R Z5066 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2047,Z5716,Z2047,Z2047⟩,⟨(R Z2811 u23 23),(R Z6556 u92 92),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z344,(R Z4124 u78 78),(R Z7763 u92 92),Z344⟩,⟨(R (R Z1437 u27 27) u60 60),Z5206,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u107 Z2239 107),(R Z5966 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z2983 124),Z6788,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4483 u27 27) u91 91),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u128 Z1667 128),Z5373,(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R u49 Z2496 49),(R Z6174 u74 74),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R (R Z7056 u16 16) u88 88),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z4701 u112 112),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u45 Z1892 45),Z5604,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2663 124),(R Z6356 u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3505,(R Z7305 u16 16),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3587,(R (R Z7354 u16 16) u92 92),(R u1 Z14 1)⟩,⟨Z1001,Z4946,Z1001,Z1001⟩,⟨Z1962,(R (R Z5656 u27 27) u91 91),Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R Z6414 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z187,Z3813,(R Z7639 u88 88),Z187⟩,⟨(R u8 Z1220 8),(R (R Z5098 u22 22) u78 78),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2067 8),Z5768,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2847,Z6612,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4206 u27 27) u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1510,(R (R Z5256 u27 27) u91 91),Z1510,Z1510⟩,⟨(R u109 Z2317 109),Z6014,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z6846 u92 92),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z752,(R (R Z4509 u27 27) u91 91),Z752,Z752⟩,⟨Z1775,(R Z5435 u22 22),Z1775,Z1775⟩,⟨(R u49 Z2525 49),(R Z6240 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3328,(R (R (R Z7178 u16 16) u74 74) u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R Z7383 u16 16),(R u65 Z32 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z4994 u27 27) u91 91),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1985,(R (R Z5674 u27 27) u91 91),Z1985,Z1985⟩,⟨Z2764,(R (R Z6458 u30 30) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R Z7661 u88 88),(R u65 Z226 65)⟩,⟨Z1305,(R Z5138 u78 78),Z1305,Z1305⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5796,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 Z2877 128),Z6692,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z512,(R Z4320 u22 22),Z512,Z512⟩,⟨Z1563,Z5281,Z1563,Z1563⟩,⟨(R u45 Z2334 45),Z6092,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3151 109),(R (R Z6905 u74 74) u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4566,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1828 107),(R Z5458 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2557 113),(R Z6274 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3415,(R (R (R Z7229 u30 30) u74 74) u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,(R Z7429 u88 88),(R u65 Z71 65)⟩,⟨Z1126,Z5038,Z1126,Z1126⟩,⟨Z2021,(R (R (R Z5693 u27 27) u91 91) u112 112),Z2021,Z2021⟩,⟨Z2784,Z6522,Z2784,Z2784⟩⟩,⟨⟨(R Z298 u78 78),Z3886,Z7724,(R Z298 u78 78)⟩,⟨Z1351,(R (R Z5173 u78 78) u112 112),Z1351,Z1351⟩,⟨(R u43 Z2218 43),Z5852,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2956,(R (R Z6754 u74 74) u92 92),Z2956,Z2956⟩⟩,⟨⟨(R Z587 u16 16),Z4454,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1614,(R (R Z5352 u27 27) u91 91),Z1614,Z1614⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6142,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3209,(R Z6980 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z922,Z4636,Z922,Z922⟩,⟨Z1870,(R Z5505 u22 22),Z1870,Z1870⟩,⟨Z2626,Z6318,Z2626,Z2626⟩,⟨Z3465,(R Z7284 u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z139,Z3761,(R (R Z7503 u30 30) u88 88),Z139⟩,⟨(R u87 Z1186 87),(R Z5072 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2051,Z5742,Z2051,Z2051⟩,⟨(R u87 Z2820 87),(R Z6572 u30 30),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u8 Z354 8),(R (R (R Z4141 u27 27) u78 78) u91 91),(R Z7773 u30 30),(R u8 Z354 8)⟩,⟨Z1481,(R Z5211 u22 22),Z1481,Z1481⟩,⟨(R u43 Z2244 43),Z5974,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z2987 124),Z6800,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4489 u27 27) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5377 u112 112),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2507 113),(R (R Z6186 u74 74) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R Z7062 u16 16),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨(R u87 Z968 87),Z4720,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u109 Z1918 109),Z5610,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2667,(R Z6366 u30 30),Z2667,Z2667⟩,⟨Z3521,(R (R Z7323 u16 16) u30 30),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R (R Z7358 u16 16) u92 92),(R u65 Z20 65)⟩,⟨Z1005,(R Z4958 u22 22),Z1005,Z1005⟩,⟨Z1967,(R (R Z5661 u27 27) u91 91),Z1967,Z1967⟩,⟨(R u113 Z2718 113),Z6422,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z191,Z3820,(R (R Z7646 u88 88) u92 92),Z191⟩,⟨Z1260,(R (R Z5122 u78 78) u112 112),Z1260,Z1260⟩,⟨Z2078,Z5773,Z2078,Z2078⟩,⟨Z2856,Z6624,Z2856,Z2856⟩⟩,⟨⟨Z460,Z4216,Z460,Z460⟩,⟨Z1516,(R Z5263 u112 112),Z1516,Z1516⟩,⟨(R u109 Z2322 109),Z6032,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3113 45),Z6857,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z772,Z4514,Z772,Z772⟩,⟨Z1781,(R (R (R Z5443 u22 22) u27 27) u91 91),Z1781,Z1781⟩,⟨(R u49 Z2529 49),(R (R Z6248 u16 16) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3372,(R (R Z7183 u16 16) u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,(R Z7388 u16 16),(R u1 Z39 1)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z4998 u27 27) u91 91),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1989,(R (R Z5679 u27 27) u91 91),Z1989,Z1989⟩,⟨Z2772,(R Z6472 u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z233 65),Z3873,(R Z7674 u88 88),(R u65 Z233 65)⟩,⟨Z1310,(R Z5150 u78 78),Z1310,Z1310⟩,⟨Z2177,(R Z5807 u112 112),Z2177,Z2177⟩,⟨(R Z2889 u88 88),(R Z6715 u16 16),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4340 u22 22),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1572,(R Z5293 u112 112),Z1572,Z1572⟩,⟨(R u45 Z2338 45),Z6110,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6915 u74 74),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4574,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1850,(R Z5480 u22 22),Z1850,Z1850⟩,⟨(R u49 Z2576 49),(R Z6284 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3433,(R (R Z7236 u74 74) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,Z7442,(R u1 Z91 1)⟩,⟨Z1130,(R Z5050 u112 112),Z1130,Z1130⟩,⟨Z2032,(R (R (R Z5698 u27 27) u91 91) u112 112),Z2032,Z2032⟩,⟨Z2789,(R Z6538 u92 92),Z2789,Z2789⟩⟩,⟨⟨(R u8 Z305 8),(R (R Z4073 u27 27) u91 91),(R (R Z7737 u30 30) u92 92),(R u8 Z305 8)⟩,⟨(R (R Z1357 u74 74) u92 92),(R (R Z5185 u78 78) u112 112),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u43 Z2224 43),Z5859,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2966,(R (R Z6769 u16 16) u92 92),Z2966,Z2966⟩⟩,⟨⟨Z596,(R (R Z4471 u27 27) u91 91),Z596,Z596⟩,⟨Z1630,(R (R Z5357 u27 27) u91 91),Z1630,Z1630⟩,⟨(R (R Z2458 u16 16) u64 64),Z6152,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),(R Z7003 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z927,(R Z4676 u112 112),Z927,Z927⟩,⟨Z1879,(R (R Z5591 u27 27) u91 91),Z1879,Z1879⟩,⟨Z2651,Z6328,Z2651,Z2651⟩,⟨Z3491,(R Z7296 u16 16),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3765,(R Z7526 u92 92),(R u8 Z152 8)⟩,⟨(R u87 Z1190 87),(R Z5078 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2055,Z5753,Z2055,Z2055⟩,⟨(R u87 Z2828 87),(R Z6580 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4148 u78 78),(R Z7783 u30 30),(R u8 Z360 8)⟩,⟨(R Z1489 u30 30),(R (R Z5235 u27 27) u91 91),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2251 43),(R Z5984 u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2997,(R (R Z6820 u30 30) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4493 u27 27) u91 91) u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1731,Z5382,Z1731,Z1731⟩,⟨(R u113 Z2512 113),(R (R Z6198 u30 30) u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u128 (R u124 Z3308 124) 128),(R Z7112 u88 88),(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩,⟨⟨Z989,(R Z4911 u78 78),Z989,Z989⟩,⟨(R u109 Z1931 109),Z5615,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2671 124),Z6374,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3545,(R (R Z7332 u16 16) u88 88),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3611,(R (R Z7364 u16 16) u30 30),(R u65 Z24 65)⟩,⟨Z1009,(R Z4965 u22 22),Z1009,Z1009⟩,⟨Z1973,(R (R Z5665 u27 27) u91 91),Z1973,Z1973⟩,⟨Z2731,Z6432,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z195 1),Z3827,(R (R Z7650 u88 88) u92 92),(R u1 Z195 1)⟩,⟨Z1279,(R (R (R Z5129 u27 27) u78 78) u91 91),Z1279,Z1279⟩,⟨(R (R Z2097 u72 72) u112 112),Z5778,(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨(R Z2865 u64 64),Z6658,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z471,(R Z4233 u112 112),Z471,Z471⟩,⟨Z1547,Z5269,Z1547,Z1547⟩,⟨(R u109 Z2326 109),Z6050,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3134 109),Z6871,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z776,Z4548,Z776,Z776⟩,⟨(R u43 Z1792 43),(R (R (R Z5447 u22 22) u27 27) u91 91),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2549 113),(R (R Z6257 u16 16) u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3388,(R Z7191 u74 74),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,(R Z7393 u16 16),(R u1 Z43 1)⟩,⟨(R u87 Z1070 87),Z5008,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1993,(R (R Z5683 u27 27) u91 91),Z1993,Z1993⟩,⟨Z2776,(R Z6484 u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u8 Z258 8),Z3877,(R Z7682 u88 88),(R u8 Z258 8)⟩,⟨Z1317,(R Z5155 u78 78),Z1317,Z1317⟩,⟨(R (R Z2203 u74 74) u108 108),(R Z5818 u112 112),(R (R Z2203 u74 74) u108 108),(R (R Z2203 u74 74) u108 108)⟩,⟨(R u113 Z2924 113),Z6725,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4423 u27 27) u91 91),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1588,(R Z5306 u112 112),Z1588,Z1588⟩,⟨(R u109 Z2363 109),Z6118,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z6923 u16 16) u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z883,Z4583,Z883,Z883⟩,⟨Z1859,(R (R Z5489 u22 22) u112 112),Z1859,Z1859⟩,⟨(R u113 Z2602 113),Z6298,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3452,(R (R (R Z7248 u30 30) u74 74) u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3715,(R Z7451 u92 92),(R u65 Z116 65)⟩,⟨Z1140,(R Z5057 u78 78),Z1140,Z1140⟩,⟨Z2041,(R (R Z5704 u27 27) u91 91),Z2041,Z2041⟩,⟨Z2801,(R Z6548 u92 92),Z2801,Z2801⟩⟩,⟨⟨(R u87 Z340 87),Z4092,(R Z7755 u92 92),(R u87 Z340 87)⟩,⟨Z1427,(R (R Z5196 u27 27) u91 91),Z1427,Z1427⟩,⟨(R u107 Z2235 107),Z5958,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z2973 124),Z6779,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R (R Z4475 u27 27) u91 91),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5362 u27 27) u91 91),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2491 49),Z6160,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u128 Z3241 128),Z7016,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨Z932,Z4690,Z932,Z932⟩,⟨(R Z1887 u108 108),(R (R Z5596 u27 27) u91 91),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u124 Z2659 124),Z6338,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3498,(R Z7301 u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z161,Z3773,Z7540,Z161⟩,⟨(R u87 Z1194 87),(R (R Z5083 u78 78) u112 112),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u8 Z2059 8),Z5757,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u87 Z2832 87),(R Z6588 u30 30),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u8 Z369 8),(R Z4166 u78 78),(R Z7791 u30 30),(R u8 Z369 8)⟩,⟨Z1493,(R (R Z5247 u27 27) u91 91),Z1493,Z1493⟩,⟨(R u45 Z2309 45),(R Z5994 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z6824 u88 88),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4497 u27 27) u91 91),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1755,Z5402,Z1755,Z1755⟩,⟨(R u113 Z2516 113),(R Z6216 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3319,Z7152,Z3319,Z3319⟩⟩,⟨⟨Z993,(R Z4922 u22 22),Z993,Z993⟩,⟨Z1946,Z5634,Z1946,Z1946⟩,⟨Z2677,Z6386,Z2677,Z2677⟩,⟨Z3555,(R (R Z7338 u16 16) u88 88),Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3582,(R Z7347 u16 16),(R u1 Z4 1)⟩,⟨Z998,Z4939,Z998,Z998⟩,⟨Z1955,(R (R Z5653 u27 27) u91 91),Z1955,Z1955⟩,⟨(R u49 Z2693 49),(R Z6404 u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z181,Z3800,(R (R Z7633 u88 88) u92 92),Z181⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u8 Z2064 8),Z5764,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2843,Z6604,Z2843,Z2843⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4184 u78 78),Z7834,(R (R u8 Z379 8) u16 16)⟩,⟨Z1499,(R (R Z5252 u27 27) u91 91),Z1499,Z1499⟩,⟨(R u109 Z2314 109),Z6006,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z6839 u30 30) u92 92),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4506 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1771,Z5417,Z1771,Z1771⟩,⟨Z2522,(R Z6234 u16 16),Z2522,Z2522⟩,⟨Z3325,(R (R Z7175 u16 16) u74 74),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3617,(R Z7372 u16 16),(R u65 Z29 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z4991 u27 27) u91 91),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1982,(R (R Z5671 u27 27) u91 91),Z1982,Z1982⟩,⟨Z2748,(R Z6450 u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u1 Z213 1),Z3842,(R (R Z7656 u30 30) u88 88),(R u1 Z213 1)⟩,⟨(R Z1301 u91 91),(R (R (R Z5134 u27 27) u78 78) u91 91),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5789,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u128 Z2871 128),Z6678,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z479,Z4252,Z479,Z479⟩,⟨Z1556,Z5275,Z1556,Z1556⟩,⟨(R u45 Z2331 45),Z6072,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3145 109),Z6893,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u112 112),Z4560,(R (R (R Z827 u72 72) u78 78) u112 112),(R (R (R Z827 u72 72) u78 78) u112 112)⟩,⟨(R u107 Z1818 107),(R (R (R Z5453 u22 22) u27 27) u91 91),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2554 113),(R Z6266 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3397,(R (R Z7218 u30 30) u74 74),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,Z7406,(R u65 Z65 65)⟩,⟨(R u87 Z1082 87),Z5025,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2017,(R (R Z5689 u27 27) u91 91),Z2017,Z2017⟩,⟨Z2781,Z6510,Z2781,Z2781⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3882,(R Z7702 u30 30),(R (R Z294 u72 72) u78 78)⟩,⟨Z1338,(R Z5166 u78 78),Z1338,Z1338⟩,⟨(R u43 Z2213 43),Z5839,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2946,Z6742,Z2946,Z2946⟩⟩,⟨⟨Z573,Z4440,Z573,Z573⟩,⟨(R u87 Z1606 87),Z5345,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6134 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u128 Z3199 128),(R Z6974 u88 88),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R Z908 u22 22),Z4596,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1866,(R Z5495 u22 22),Z1866,Z1866⟩,⟨(R u113 Z2614 113),(R Z6312 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3460,(R (R Z7263 u30 30) u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R Z7459 u30 30),(R u65 Z127 65)⟩,⟨(R Z1145 u88 88),(R Z5067 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2048,Z5731,Z2048,Z2048⟩,⟨Z2816,(R Z6558 u92 92),Z2816,Z2816⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4132 u22 22) u78 78),(R Z7770 u30 30),(R u87 Z345 87)⟩,⟨(R Z1439 u60 60),Z5207,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u107 Z2240 107),(R Z5968 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z2984 124),(R Z6794 u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4484 u27 27) u91 91),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1672 u88 88) u92 92),Z5374,(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u49 Z2499 49),(R Z6178 u74 74),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u128 Z3292 128),(R Z7057 u16 16),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R Z4703 u112 112),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u45 Z1904 45),Z5607,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2664,Z6358,Z2664,Z2664⟩,⟨Z3506,(R (R Z7311 u16 16) u30 30),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,(R (R Z7355 u16 16) u92 92),(R u1 Z16 1)⟩,⟨Z1002,(R Z4947 u112 112),Z1002,Z1002⟩,⟨Z1964,(R (R Z5657 u27 27) u91 91),Z1964,Z1964⟩,⟨(R u113 Z2712 113),(R Z6416 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3816,(R Z7640 u88 88),(R Z188 u72 72)⟩,⟨(R u8 Z1221 8),(R (R (R Z5115 u27 27) u78 78) u91 91),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2068 8),(R Z5769 u112 112),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2850,Z6614,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4207 u27 27) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1513,(R (R Z5257 u27 27) u91 91),Z1513,Z1513⟩,⟨(R u109 Z2319 109),Z6016,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3105,(R Z6850 u30 30),Z3105,Z3105⟩⟩,⟨⟨Z753,(R (R Z4510 u27 27) u91 91),Z753,Z753⟩,⟨Z1778,(R Z5437 u22 22),Z1778,Z1778⟩,⟨(R u49 Z2526 49),(R Z6242 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3339,(R (R (R Z7179 u16 16) u30 30) u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R Z7384 u16 16),(R u65 Z34 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z4995 u27 27) u91 91),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1986,(R (R (R Z5675 u27 27) u91 91) u112 112),Z1986,Z1986⟩,⟨Z2768,(R (R Z6460 u30 30) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z227 65),Z3861,(R Z7667 u88 88),(R u65 Z227 65)⟩,⟨(R Z1306 u91 91),(R Z5146 u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2155,(R Z5797 u112 112),Z2155,Z2155⟩,⟨Z2878,Z6694,Z2878,Z2878⟩⟩,⟨⟨(R u43 Z516 43),(R (R (R Z4321 u22 22) u27 27) u91 91),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1568 u78 78),Z5284,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u45 Z2335 45),(R Z6102 u74 74),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3153,(R Z6906 u74 74),Z3153,Z3153⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4567,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1833,(R Z5460 u22 22),Z1833,Z1833⟩,⟨(R u113 Z2558 113),(R Z6278 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3417,(R (R Z7233 u74 74) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3682,(R Z7431 u88 88),(R Z87 u74 74)⟩,⟨Z1127,Z5041,Z1127,Z1127⟩,⟨Z2023,(R (R Z5694 u27 27) u91 91),Z2023,Z2023⟩,⟨Z2785,Z6526,Z2785,Z2785⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z3926 u27 27) u91 91),Z7727,(R (R Z299 u72 72) u78 78)⟩,⟨(R (R Z1354 u74 74) u92 92),(R Z5174 u78 78),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u43 Z2221 43),(R Z5853 u112 112),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2963,(R Z6758 u74 74),Z2963,Z2963⟩⟩,⟨⟨(R Z588 u16 16),Z4464,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u87 Z1618 87),(R (R Z5353 u27 27) u91 91),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6146,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3211,(R Z6982 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z923,Z4644,Z923,Z923⟩,⟨Z1873,(R (R Z5587 u27 27) u91 91),Z1873,Z1873⟩,⟨Z2628,Z6320,Z2628,Z2628⟩,⟨Z3467,(R Z7287 u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z141,Z3762,(R Z7506 u88 88),Z141⟩,⟨(R u87 Z1187 87),(R Z5075 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2052,(R Z5745 u112 112),Z2052,Z2052⟩,⟨(R u87 Z2822 87),(R Z6574 u30 30),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u8 Z356 8),(R (R (R Z4142 u27 27) u78 78) u91 91),(R Z7774 u30 30),(R u8 Z356 8)⟩,⟨Z1483,(R Z5215 u22 22),Z1483,Z1483⟩,⟨(R u43 Z2246 43),Z5978,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z2988 124),Z6801,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4490 u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5378,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z6188 u74 74) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u128 (R u124 Z3301 124) 128),(R Z7066 u16 16),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨(R u87 Z969 87),Z4732,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u109 Z1924 109),Z5611,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2668 124),(R Z6368 u30 30),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3522,(R Z7326 u16 16),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3606,(R (R Z7360 u16 16) u92 92),(R u65 Z21 65)⟩,⟨Z1006,(R Z4960 u22 22),Z1006,Z1006⟩,⟨Z1969,(R (R Z5662 u27 27) u91 91),Z1969,Z1969⟩,⟨(R u113 Z2719 113),Z6426,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3823,(R (R Z7647 u88 88) u92 92),(R Z192 u72 72)⟩,⟨(R Z1275 u27 27),(R Z5123 u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2081,(R Z5774 u112 112),Z2081,Z2081⟩,⟨Z2859,Z6634,Z2859,Z2859⟩⟩,⟨⟨Z463,Z4220,Z463,Z463⟩,⟨Z1517,Z5266,Z1517,Z1517⟩,⟨(R u109 Z2323 109),(R Z6038 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3115 45),Z6863,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z773,Z4524,Z773,Z773⟩,⟨Z1782,(R (R (R Z5444 u22 22) u27 27) u91 91),Z1782,Z1782⟩,⟨(R u49 Z2530 49),(R Z6250 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3373,(R (R Z7184 u16 16) u74 74),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,(R Z7389 u16 16),(R u1 Z40 1)⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R Z5000 u27 27) u91 91),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1990,(R (R Z5680 u27 27) u91 91),Z1990,Z1990⟩,⟨Z2773,(R Z6476 u88 88),Z2773,Z2773⟩⟩,⟨⟨Z244,Z3874,(R Z7675 u88 88),Z244⟩,⟨Z1311,(R Z5151 u78 78),Z1311,Z1311⟩,⟨Z2178,(R Z5810 u112 112),Z2178,Z2178⟩,⟨Z2893,(R Z6719 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u43 Z530 43),(R Z4356 u22 22),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1575,Z5297,Z1575,Z1575⟩,⟨(R u45 Z2339 45),Z6112,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z6920 u16 16) u88 88),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4576,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1853,(R Z5482 u22 22),Z1853,Z1853⟩,⟨(R u49 Z2579 49),(R Z6286 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3434,(R (R Z7238 u74 74) u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,(R (R Z7444 u30 30) u92 92),(R u1 Z92 1)⟩,⟨Z1131,Z5052,Z1131,Z1131⟩,⟨Z2034,(R (R (R Z5700 u27 27) u91 91) u112 112),Z2034,Z2034⟩,⟨Z2792,(R Z6540 u92 92),Z2792,Z2792⟩⟩,⟨⟨(R u8 Z307 8),(R (R Z4074 u27 27) u91 91),(R (R Z7738 u30 30) u92 92),(R u8 Z307 8)⟩,⟨(R (R Z1359 u74 74) u92 92),(R (R Z5186 u78 78) u112 112),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u107 Z2232 107),(R Z5864 u112 112),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2968 u60 60),(R (R Z6770 u16 16) u30 30),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4472 u27 27) u91 91),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R (R Z5358 u27 27) u91 91) u112 112),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6154,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3236 u64 64),(R Z7004 u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z928,Z4677,Z928,Z928⟩,⟨Z1882,(R (R Z5592 u27 27) u91 91),Z1882,Z1882⟩,⟨(R Z2652 u60 60),Z6330,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3493,(R (R Z7297 u16 16) u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3767,(R Z7532 u30 30),(R u8 Z158 8)⟩,⟨(R u87 Z1191 87),(R Z5080 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u8 Z2056 8),Z5754,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u87 Z2829 87),(R Z6582 u30 30),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u8 Z363 8),(R Z4150 u78 78),(R Z7784 u30 30),(R u8 Z363 8)⟩,⟨(R Z1490 u30 30),Z5236,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2299 45),Z5986,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2999,(R Z6821 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (R Z4494 u27 27) u91 91) u112 112),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1742,Z5391,Z1742,Z1742⟩,⟨(R u113 Z2513 113),(R Z6202 u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u128 (R Z3314 u112 112) 128),(R Z7139 u30 30),(R u128 (R Z3314 u112 112) 128),(R u128 (R Z3314 u112 112) 128)⟩⟩,⟨⟨Z990,(R Z4915 u78 78),Z990,Z990⟩,⟨(R u109 Z1936 109),Z5616,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u124 Z2672 124),Z6378,(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3546,(R (R (R Z7333 u16 16) u88 88) u92 92),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R (R Z7365 u16 16) u30 30),(R u65 Z25 65)⟩,⟨Z1018,(R (R Z4979 u27 27) u91 91),Z1018,Z1018⟩,⟨Z1975,(R (R Z5666 u27 27) u91 91),Z1975,Z1975⟩,⟨Z2734,Z6434,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z200 1),Z3829,(R (R Z7652 u30 30) u88 88),(R u1 Z200 1)⟩,⟨Z1286,(R (R (R Z5130 u27 27) u78 78) u91 91),Z1286,Z1286⟩,⟨(R (R Z2099 u72 72) u112 112),(R Z5779 u112 112),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨(R Z2866 u64 64),Z6660,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z472,(R Z4235 u112 112),Z472,Z472⟩,⟨Z1549,Z5270,Z1549,Z1549⟩,⟨(R u109 Z2327 109),(R Z6056 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3137 109),Z6872,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z809,Z4556,Z809,Z809⟩,⟨(R u43 Z1793 43),(R (R (R Z5448 u22 22) u27 27) u91 91),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2550 113),(R (R Z6258 u16 16) u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3392,(R (R Z7192 u74 74) u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3658,(R Z7399 u88 88),(R u1 Z44 1)⟩,⟨(R u87 Z1071 87),Z5010,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1994,(R (R Z5685 u27 27) u91 91),Z1994,Z1994⟩,⟨Z2777,(R Z6494 u92 92),Z2777,Z2777⟩⟩,⟨⟨(R u8 Z262 8),Z3878,(R (R Z7688 u30 30) u92 92),(R u8 Z262 8)⟩,⟨Z1321,(R Z5156 u78 78),Z1321,Z1321⟩,⟨(R (R Z2204 u74 74) u108 108),Z5819,(R (R Z2204 u74 74) u108 108),(R (R Z2204 u74 74) u108 108)⟩,⟨(R u113 Z2928 113),(R Z6732 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4424 u27 27) u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1593 u23 23) u27 27),Z5309,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z6124 u88 88),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R u128 Z3185 128),(R Z6926 u16 16),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨(R Z904 u22 22),Z4584,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1860,(R Z5490 u22 22),Z1860,Z1860⟩,⟨(R u113 Z2603 113),Z6300,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3454,(R (R Z7251 u74 74) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R Z7453 u30 30),(R u65 Z117 65)⟩,⟨Z1141,(R (R (R Z5061 u27 27) u78 78) u91 91),Z1141,Z1141⟩,⟨Z2043,(R (R Z5707 u27 27) u91 91),Z2043,Z2043⟩,⟨Z2804,(R Z6550 u92 92),Z2804,Z2804⟩⟩,⟨⟨Z341,Z4100,(R Z7757 u92 92),Z341⟩,⟨Z1430,Z5197,Z1430,Z1430⟩,⟨(R u107 Z2236 107),Z5960,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z2975 124),(R Z6781 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R (R Z617 u74 74) u92 92) u108 108),(R (R Z4476 u27 27) u91 91),(R (R (R Z617 u74 74) u92 92) u108 108),(R (R (R Z617 u74 74) u92 92) u108 108)⟩,⟨Z1654,Z5363,Z1654,Z1654⟩,⟨(R u49 Z2492 49),Z6162,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u128 Z3242 128),Z7023,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z933,Z4692,Z933,Z933⟩,⟨(R Z1888 u108 108),(R (R Z5597 u27 27) u91 91),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2660,Z6340,Z2660,Z2660⟩,⟨Z3500,(R Z7302 u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z165,Z3774,(R Z7573 u88 88),Z165⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5084 u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2060,Z5759,Z2060,Z2060⟩,⟨(R u87 Z2833 87),(R Z6590 u30 30),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4168 u78 78),(R Z7792 u30 30),(R u8 Z372 8)⟩,⟨Z1494,(R (R Z5248 u27 27) u91 91),Z1494,Z1494⟩,⟨(R u45 Z2310 45),(R Z5996 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z6826 u88 88),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4498 u27 27) u91 91),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1756,Z5404,Z1756,Z1756⟩,⟨(R u113 Z2517 113),(R Z6218 u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3320,Z7158,Z3320,Z3320⟩⟩,⟨⟨Z994,Z4924,Z994,Z994⟩,⟨Z1947,Z5639,Z1947,Z1947⟩,⟨Z2681,Z6388,Z2681,Z2681⟩,⟨Z3557,(R (R Z7339 u16 16) u88 88),Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3583,(R Z7351 u16 16),(R u1 Z8 1)⟩,⟨Z999,(R (R Z4940 u27 27) u91 91),Z999,Z999⟩,⟨Z1956,(R (R Z5654 u27 27) u91 91),Z1956,Z1956⟩,⟨(R u49 Z2694 49),Z6406,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z182,Z3810,(R (R Z7634 u30 30) u88 88),Z182⟩,⟨(R u8 Z1218 8),(R (R Z5095 u22 22) u78 78),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2065 8),Z5766,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2844,Z6606,Z2844,Z2844⟩⟩,⟨⟨Z406,(R Z4188 u78 78),Z7837,Z406⟩,⟨Z1505,(R (R (R Z5253 u27 27) u91 91) u112 112),Z1505,Z1505⟩,⟨(R u109 Z2315 109),Z6008,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z6842 u92 92),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4507 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1772,(R (R (R Z5431 u22 22) u27 27) u91 91),Z1772,Z1772⟩,⟨(R u49 Z2523 49),(R Z6236 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3326,(R (R (R Z7176 u16 16) u74 74) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3618,(R Z7375 u16 16),(R u65 Z30 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z4992 u27 27) u91 91),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1983,(R (R Z5672 u27 27) u91 91),Z1983,Z1983⟩,⟨(R Z2756 u22 22),(R (R Z6454 u88 88) u92 92),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u65 Z221 65),Z3845,(R (R Z7657 u30 30) u88 88),(R u65 Z221 65)⟩,⟨(R Z1302 u91 91),(R (R (R Z5136 u27 27) u78 78) u91 91),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5791 u112 112),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2872,Z6682,Z2872,Z2872⟩⟩,⟨⟨Z480,Z4263,Z480,Z480⟩,⟨Z1558,Z5276,Z1558,Z1558⟩,⟨(R u45 Z2332 45),Z6078,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3147 109),Z6895,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R (R Z828 u72 72) u112 112),Z4562,(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨(R u107 Z1819 107),(R Z5455 u22 22),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2555 113),(R Z6270 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3399,(R (R Z7227 u74 74) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,(R (R Z7424 u88 88) u92 92),(R u65 Z67 65)⟩,⟨(R u87 Z1083 87),Z5032,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2018,(R (R Z5691 u27 27) u91 91),Z2018,Z2018⟩,⟨Z2782,Z6514,Z2782,Z2782⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3884,(R Z7703 u30 30),(R (R Z295 u72 72) u78 78)⟩,⟨Z1340,(R (R Z5167 u78 78) u112 112),Z1340,Z1340⟩,⟨(R u43 Z2214 43),Z5842,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2952,(R (R Z6748 u16 16) u74 74),Z2952,Z2952⟩⟩,⟨⟨Z579,Z4448,Z579,Z579⟩,⟨(R u87 Z1612 87),Z5346,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6136 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u128 Z3200 128),(R Z6975 u88 88),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z920,Z4616,Z920,Z920⟩,⟨Z1867,(R Z5498 u22 22),Z1867,Z1867⟩,⟨(R u113 Z2616 113),(R Z6314 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3462,(R Z7281 u74 74),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,Z7477,(R u65 Z128 65)⟩,⟨(R Z1147 u88 88),(R (R Z5068 u78 78) u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2049,(R Z5738 u112 112),Z2049,Z2049⟩,⟨(R u87 Z2817 87),(R Z6562 u92 92),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4139 u78 78),(R Z7771 u30 30),(R u87 Z346 87)⟩,⟨Z1466,(R Z5209 u22 22),Z1466,Z1466⟩,⟨(R (R u107 Z2241 107) u108 108),Z5970,(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨(R u124 Z2985 124),(R Z6796 u92 92),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4486 u27 27) u91 91),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1678,Z5375,Z1678,Z1678⟩,⟨(R u49 Z2505 49),(R Z6182 u74 74),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u128 Z3294 128),(R (R Z7059 u16 16) u30 30),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R Z959 u23 23),(R Z4704 u112 112),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u45 Z1905 45),Z5608,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u124 Z2665 124),(R Z6362 u92 92),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3517,(R Z7314 u16 16),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R (R Z7356 u16 16) u92 92),(R u1 Z18 1)⟩,⟨Z1003,Z4948,Z1003,Z1003⟩,⟨Z1965,(R (R (R Z5658 u27 27) u91 91) u112 112),Z1965,Z1965⟩,⟨(R u113 Z2713 113),Z6418,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3817,(R Z7641 u88 88),(R Z189 u72 72)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z5117 u78 78),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u8 Z2069 8),Z5770,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2852,Z6616,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4208 u27 27) u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1514,Z5258,Z1514,Z1514⟩,⟨(R u109 Z2320 109),Z6018,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3108 45),(R Z6851 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z755,(R (R Z4511 u27 27) u91 91),Z755,Z755⟩,⟨Z1779,(R Z5439 u22 22),Z1779,Z1779⟩,⟨(R u49 Z2527 49),(R Z6244 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3351,(R (R Z7180 u16 16) u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R Z7385 u16 16),Z35⟩,⟨Z1042,(R (R Z4996 u27 27) u91 91),Z1042,Z1042⟩,⟨Z1987,(R (R Z5676 u27 27) u91 91),Z1987,Z1987⟩,⟨Z2769,(R Z6464 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z231 65),Z3866,(R Z7668 u88 88),(R u65 Z231 65)⟩,⟨Z1307,(R Z5148 u78 78),Z1307,Z1307⟩,⟨Z2175,Z5798,Z2175,Z2175⟩,⟨(R u128 Z2880 128),Z6702,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4322 u22 22) u27 27) u91 91),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1569 u78 78),Z5288,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u45 Z2336 45),(R Z6106 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3158,(R (R Z6907 u74 74) u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4568,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1837,(R Z5474 u22 22),Z1837,Z1837⟩,⟨Z2574,(R Z6280 u16 16),Z2574,Z2574⟩,⟨Z3418,(R (R Z7234 u74 74) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z88,Z3684,(R Z7434 u92 92),Z88⟩,⟨Z1128,Z5043,Z1128,Z1128⟩,⟨Z2025,(R (R Z5696 u27 27) u91 91),Z2025,Z2025⟩,⟨Z2786,(R (R Z6534 u30 30) u92 92),Z2786,Z2786⟩⟩,⟨⟨Z300,(R Z4052 u78 78),(R (R Z7733 u30 30) u92 92),Z300⟩,⟨(R Z1355 u92 92),(R (R Z5178 u78 78) u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2222 43),(R Z5856 u112 112),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2964,(R Z6762 u74 74),Z2964,Z2964⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4469 u27 27) u91 91),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1621 u91 91),(R (R Z5355 u27 27) u91 91),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R Z2456 u64 64),Z6148,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3232 u64 64),Z6990,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z924,Z4648,Z924,Z924⟩,⟨Z1875,(R (R Z5588 u27 27) u91 91),Z1875,Z1875⟩,⟨Z2647,Z6322,Z2647,Z2647⟩,⟨Z3488,(R Z7294 u16 16),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3763,(R Z7507 u88 88),(R u8 Z146 8)⟩,⟨(R u87 Z1188 87),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u8 Z2053 8),(R Z5746 u112 112),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u87 Z2823 87),(R Z6576 u30 30),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u8 Z357 8),(R (R (R Z4143 u27 27) u78 78) u91 91),(R Z7778 u30 30),(R u8 Z357 8)⟩,⟨(R Z1487 u30 30),(R (R Z5217 u22 22) u112 112),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u43 Z2247 43),Z5980,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2990,Z6812,Z2990,Z2990⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4491 u27 27) u91 91),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5380,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6190 u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R (R Z7109 u30 30) u88 88),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨(R u87 Z981 87),(R Z4904 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u109 Z1925 109),(R Z5612 u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u124 Z2669 124),Z6370,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3524,(R Z7327 u16 16),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3608,(R (R Z7362 u16 16) u30 30),(R u65 Z22 65)⟩,⟨Z1007,(R (R Z4961 u22 22) u112 112),Z1007,Z1007⟩,⟨Z1970,(R (R Z5663 u27 27) u91 91),Z1970,Z1970⟩,⟨(R u113 Z2720 113),Z6428,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3825,(R (R Z7648 u88 88) u92 92),(R Z193 u72 72)⟩,⟨(R Z1276 u27 27),(R (R (R Z5127 u27 27) u78 78) u91 91),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2087,Z5775,Z2087,Z2087⟩,⟨(R Z2861 u64 64),Z6638,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z466,Z4224,Z466,Z466⟩,⟨Z1518,Z5267,Z1518,Z1518⟩,⟨(R u109 Z2324 109),(R Z6040 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3117 45),Z6869,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z774,Z4532,Z774,Z774⟩,⟨Z1784,(R (R (R Z5445 u22 22) u27 27) u91 91),Z1784,Z1784⟩,⟨(R u49 Z2531 49),(R (R Z6254 u16 16) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3378,(R (R Z7185 u16 16) u74 74),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R Z7390 u16 16),(R u1 Z41 1)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5001 u27 27) u91 91),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1991,(R (R Z5681 u27 27) u91 91),Z1991,Z1991⟩,⟨Z2774,(R Z6478 u88 88),Z2774,Z2774⟩⟩,⟨⟨Z247,Z3875,(R Z7678 u88 88),Z247⟩,⟨Z1315,(R (R Z5152 u78 78) u112 112),Z1315,Z1315⟩,⟨Z2198,Z5813,Z2198,Z2198⟩,⟨(R u49 Z2902 49),(R Z6722 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4421 u27 27) u91 91),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1576,Z5299,Z1576,Z1576⟩,⟨(R u109 Z2360 109),Z6114,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z6921 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4581,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1856,(R (R Z5483 u22 22) u112 112),Z1856,Z1856⟩,⟨(R u49 Z2587 49),Z6294,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3439,(R (R Z7239 u30 30) u74 74),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3710,(R Z7447 u92 92),(R u1 Z100 1)⟩,⟨Z1138,Z5053,Z1138,Z1138⟩,⟨Z2035,(R (R (R Z5701 u27 27) u91 91) u112 112),Z2035,Z2035⟩,⟨Z2793,(R Z6542 u92 92),Z2793,Z2793⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4075 u27 27) u91 91),(R (R Z7739 u30 30) u92 92),(R u8 Z309 8)⟩,⟨Z1424,(R Z5188 u78 78),Z1424,Z1424⟩,⟨(R u107 Z2233 107),(R Z5865 u112 112),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2970 u60 60),(R Z6773 u16 16),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u92 92) u108 108),(R (R Z4473 u27 27) u91 91),(R (R (R Z614 u74 74) u92 92) u108 108),(R (R (R Z614 u74 74) u92 92) u108 108)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5359 u27 27) u91 91),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6156,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u128 Z3238 128),(R Z7005 u30 30),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨Z930,Z4679,Z930,Z930⟩,⟨(R Z1884 u108 108),(R (R (R Z5593 u27 27) u91 91) u112 112),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R Z2653 u60 60),Z6332,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3495,(R (R Z7298 u16 16) u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3769,(R Z7534 u30 30),(R u8 Z159 8)⟩,⟨(R u87 Z1192 87),(R Z5081 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2057,Z5755,Z2057,Z2057⟩,⟨Z2830,(R Z6584 u30 30),Z2830,Z2830⟩⟩,⟨⟨(R u8 Z365 8),(R Z4152 u78 78),(R Z7787 u30 30),(R u8 Z365 8)⟩,⟨(R Z1491 u30 30),Z5237,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2300 45),(R Z5990 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3011 43),(R Z6822 u88 88),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4495 u27 27) u91 91) u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1743,(R Z5392 u112 112),Z1743,Z1743⟩,⟨(R u113 Z2514 113),(R Z6212 u74 74),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3317,(R Z7140 u30 30),Z3317,Z3317⟩⟩,⟨⟨Z991,(R (R Z4916 u78 78) u112 112),Z991,Z991⟩,⟨Z1939,Z5624,Z1939,Z1939⟩,⟨Z2673,Z6380,Z2673,Z2673⟩,⟨Z3547,(R (R (R Z7334 u16 16) u30 30) u88 88),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R (R Z7366 u16 16) u30 30),(R u65 Z26 65)⟩,⟨Z1019,Z4985,Z1019,Z1019⟩,⟨Z1979,(R (R (R Z5667 u27 27) u91 91) u112 112),Z1979,Z1979⟩,⟨Z2736,Z6436,Z2736,Z2736⟩⟩,⟨⟨(R u1 Z201 1),Z3830,(R (R Z7653 u30 30) u88 88),(R u1 Z201 1)⟩,⟨Z1287,(R (R (R Z5131 u27 27) u78 78) u91 91),Z1287,Z1287⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z5781 u112 112),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2867,Z6662,Z2867,Z2867⟩⟩,⟨⟨Z475,Z4240,Z475,Z475⟩,⟨Z1550,Z5271,Z1550,Z1550⟩,⟨(R u109 Z2328 109),(R Z6066 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3139 109),(R Z6885 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4557,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R u43 Z1801 43),(R (R (R (R Z5449 u22 22) u27 27) u91 91) u112 112),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2551 113),(R (R Z6260 u16 16) u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3393,(R (R Z7193 u30 30) u74 74),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,(R Z7401 u92 92),(R u1 Z45 1)⟩,⟨(R u87 Z1072 87),Z5011,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1995,(R (R Z5686 u27 27) u91 91),Z1995,Z1995⟩,⟨Z2778,(R Z6498 u30 30),Z2778,Z2778⟩⟩,⟨⟨(R Z272 u22 22),Z3879,(R Z7695 u92 92),(R Z272 u22 22)⟩,⟨Z1322,(R Z5157 u78 78),Z1322,Z1322⟩,⟨(R (R Z2205 u74 74) u108 108),(R Z5828 u112 112),(R (R Z2205 u74 74) u108 108),(R (R Z2205 u74 74) u108 108)⟩,⟨(R u113 Z2934 113),(R Z6736 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4430,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1594 u23 23) u27 27),(R (R (R Z5315 u22 22) u27 27) u91 91),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨Z2382,Z6126,Z2382,Z2382⟩,⟨(R u128 Z3188 128),(R Z6930 u16 16),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R Z905 u22 22),Z4586,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1862,(R Z5492 u22 22),Z1862,Z1862⟩,⟨(R u113 Z2604 113),(R Z6304 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3455,(R (R Z7255 u74 74) u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R Z7456 u30 30),(R u65 Z118 65)⟩,⟨(R Z1142 u88 88),(R Z5063 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2044,Z5709,Z2044,Z2044⟩,⟨(R Z2809 u23 23),(R Z6552 u92 92),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u87 Z342 87),Z4116,(R Z7759 u92 92),(R u87 Z342 87)⟩,⟨(R Z1434 u27 27),Z5198,(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u107 Z2237 107),(R Z5962 u74 74),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z2976 124),(R Z6784 u30 30),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z618,(R (R Z4480 u27 27) u91 91),Z618,Z618⟩,⟨(R u128 Z1655 128),Z5366,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u49 Z2493 49),(R (R Z6170 u16 16) u74 74),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u128 Z3246 128),Z7024,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z934,(R Z4693 u112 112),Z934,Z934⟩,⟨(R Z1889 u108 108),Z5601,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2661,Z6342,Z2661,Z2661⟩,⟨Z3501,(R Z7303 u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z175,Z3793,(R Z7600 u30 30),Z175⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5086 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2061,Z5761,Z2061,Z2061⟩,⟨Z2834,(R Z6592 u30 30),Z2834,Z2834⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4170 u78 78) u112 112),Z7803,(R (R u8 Z375 8) u16 16)⟩,⟨Z1496,(R (R Z5249 u27 27) u91 91),Z1496,Z1496⟩,⟨(R u45 Z2311 45),Z5998,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z6829 u92 92),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z724,(R (R Z4499 u27 27) u91 91),Z724,Z724⟩,⟨Z1768,Z5406,Z1768,Z1768⟩,⟨(R u113 Z2518 113),(R Z6220 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3321,Z7159,Z3321,Z3321⟩⟩,⟨⟨Z995,(R (R Z4925 u27 27) u91 91),Z995,Z995⟩,⟨Z1949,(R Z5643 u112 112),Z1949,Z1949⟩,⟨(R u49 Z2682 49),Z6390,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3559,(R (R Z7340 u16 16) u88 88),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3585,(R (R (R Z7353 u16 16) u30 30) u92 92),(R u1 Z9 1)⟩,⟨Z1000,Z4942,Z1000,Z1000⟩,⟨Z1959,(R (R Z5655 u27 27) u91 91),Z1959,Z1959⟩,⟨(R u49 Z2700 49),(R Z6410 u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z183,Z3811,(R Z7638 u88 88),Z183⟩,⟨Z1219,(R (R Z5096 u22 22) u78 78),Z1219,Z1219⟩,⟨Z2066,Z5767,Z2066,Z2066⟩,⟨Z2846,Z6610,Z2846,Z2846⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4205 u27 27) u91 91),Z7843,(R u1 Z414 1)⟩,⟨Z1507,(R (R Z5254 u27 27) u91 91),Z1507,Z1507⟩,⟨(R u109 Z2316 109),Z6010,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6843 u92 92),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z751,(R (R Z4508 u27 27) u91 91),Z751,Z751⟩,⟨Z1774,(R Z5433 u22 22),Z1774,Z1774⟩,⟨(R u49 Z2524 49),(R Z6238 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,(R (R Z7177 u16 16) u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R Z7377 u16 16),(R u65 Z31 65)⟩,⟨(R Z1038 u88 88),(R (R Z4993 u27 27) u91 91),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1984,(R (R Z5673 u27 27) u91 91),Z1984,Z1984⟩,⟨(R Z2757 u22 22),(R (R Z6456 u88 88) u92 92),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u65 Z225 65),Z3847,(R (R Z7658 u30 30) u88 88),(R u65 Z225 65)⟩,⟨(R Z1304 u91 91),(R (R (R Z5137 u27 27) u78 78) u91 91),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5792,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u128 Z2874 128),Z6690,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z483,(R (R Z4268 u27 27) u91 91),Z483,Z483⟩,⟨Z1560,(R Z5280 u112 112),Z1560,Z1560⟩,⟨(R u45 Z2333 45),Z6084,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 Z3150 109),(R (R Z6901 u16 16) u74 74),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u112 112),Z4565,(R (R (R Z829 u72 72) u78 78) u112 112),(R (R (R Z829 u72 72) u78 78) u112 112)⟩,⟨(R u107 Z1827 107),(R Z5456 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2556 113),(R Z6272 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3412,(R (R (R Z7228 u74 74) u88 88) u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,(R (R Z7425 u30 30) u88 88),(R u65 Z68 65)⟩,⟨Z1093,Z5035,Z1093,Z1093⟩,⟨Z2020,(R (R Z5692 u27 27) u91 91),Z2020,Z2020⟩,⟨Z2783,Z6518,Z2783,Z2783⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3885,Z7723,(R (R Z297 u72 72) u78 78)⟩,⟨Z1342,(R Z5171 u78 78),Z1342,Z1342⟩,⟨(R u43 Z2217 43),(R Z5843 u112 112),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2953,(R Z6753 u74 74),Z2953,Z2953⟩⟩,⟨⟨(R Z586 u16 16),(R Z4452 u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u87 Z1613 87),Z5348,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6138,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3202,(R Z6976 u88 88),Z3202,Z3202⟩⟩,⟨⟨Z921,Z4624,Z921,Z921⟩,⟨Z1869,(R (R Z5502 u22 22) u112 112),Z1869,Z1869⟩,⟨(R u113 Z2617 113),(R Z6316 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3464,(R Z7283 u74 74),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R (R Z7502 u88 88) u92 92),(R u65 Z130 65)⟩,⟨(R u87 Z1185 87),(R Z5071 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2050,Z5739,Z2050,Z2050⟩,⟨Z2819,(R Z6570 u30 30),Z2819,Z2819⟩⟩,⟨⟨(R Z348 u72 72),(R Z4140 u78 78),(R Z7772 u30 30),(R Z348 u72 72)⟩,⟨Z1477,(R (R (R Z5210 u22 22) u27 27) u91 91),Z1477,Z1477⟩,⟨(R u43 Z2243 43),Z5972,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z2986 124),(R Z6797 u30 30),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4488 u27 27) u91 91),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5376,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),(R Z6184 u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R Z7061 u16 16),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨(R Z960 u27 27),Z4716,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1913,Z5609,Z1913,Z1913⟩,⟨Z2666,(R Z6364 u92 92),Z2666,Z2666⟩,⟨Z3519,(R (R Z7322 u16 16) u92 92),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,(R (R Z7357 u16 16) u92 92),(R u65 Z19 65)⟩,⟨Z1004,(R (R (R Z4954 u22 22) u27 27) u91 91),Z1004,Z1004⟩,⟨Z1966,(R (R Z5659 u27 27) u91 91),Z1966,Z1966⟩,⟨(R u113 Z2714 113),Z6420,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3818,(R (R (R Z7643 u30 30) u88 88) u92 92),(R Z190 u72 72)⟩,⟨Z1254,(R Z5120 u78 78),Z1254,Z1254⟩,⟨Z2076,Z5772,Z2076,Z2076⟩,⟨Z2853,Z6618,Z2853,Z2853⟩⟩,⟨⟨(R Z455 u74 74),Z4212,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1515,Z5262,Z1515,Z1515⟩,⟨(R u109 Z2321 109),Z6022,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 Z3111 45),(R Z6852 u30 30),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z758,(R (R Z4512 u27 27) u91 91),Z758,Z758⟩,⟨Z1780,(R Z5442 u22 22),Z1780,Z1780⟩,⟨(R u49 Z2528 49),(R (R Z6246 u16 16) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3357,(R (R Z7182 u16 16) u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R Z7386 u16 16),(R u1 Z38 1)⟩,⟨Z1062,(R (R (R Z4997 u27 27) u91 91) u112 112),Z1062,Z1062⟩,⟨Z1988,(R (R Z5678 u27 27) u91 91),Z1988,Z1988⟩,⟨Z2770,(R Z6470 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R Z7673 u88 88),(R u65 Z232 65)⟩,⟨Z1309,(R Z5149 u78 78),Z1309,Z1309⟩,⟨Z2176,Z5801,Z2176,Z2176⟩,⟨(R u128 Z2883 128),Z6713,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u43 Z521 43),(R (R (R Z4324 u22 22) u27 27) u91 91),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1571 u78 78),Z5291,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 Z2337 45),(R Z6108 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3179 u64 64),(R Z6911 u74 74),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4570 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1849,(R (R Z5476 u22 22) u112 112),Z1849,Z1849⟩,⟨Z2575,(R Z6282 u16 16),Z2575,Z2575⟩,⟨Z3432,(R (R Z7235 u74 74) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3688,(R Z7435 u30 30),(R u1 Z89 1)⟩,⟨Z1129,(R Z5049 u112 112),Z1129,Z1129⟩,⟨Z2028,(R (R Z5697 u27 27) u91 91),Z2028,Z2028⟩,⟨Z2787,(R (R Z6536 u30 30) u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z302 8),Z4072,(R (R Z7736 u30 30) u92 92),(R u8 Z302 8)⟩,⟨(R (R Z1356 u74 74) u92 92),(R Z5179 u78 78),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u43 Z2223 43),Z5858,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2965,(R (R Z6767 u16 16) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4470 u27 27) u91 91),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1625,(R (R Z5356 u27 27) u91 91),Z1625,Z1625⟩,⟨(R Z2457 u16 16),Z6150,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3234 u64 64),(R Z6999 u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z926,Z4650,Z926,Z926⟩,⟨Z1876,(R (R Z5590 u27 27) u91 91),Z1876,Z1876⟩,⟨(R Z2650 u60 60),Z6326,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3489,(R (R Z7295 u16 16) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z149,Z3764,(R (R Z7522 u30 30) u92 92),Z149⟩,⟨(R u87 Z1189 87),(R Z5077 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2054,Z5749,Z2054,Z2054⟩,⟨Z2827,(R Z6578 u30 30),Z2827,Z2827⟩⟩,⟨⟨(R u8 Z359 8),(R (R (R Z4144 u27 27) u78 78) u91 91),(R Z7782 u30 30),(R u8 Z359 8)⟩,⟨(R Z1488 u30 30),(R Z5221 u22 22),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u43 Z2249 43),(R Z5982 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2992,(R (R Z6819 u88 88) u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4492 u27 27) u91 91),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5381,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z6194 u74 74) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u128 Z3305 128),(R Z7110 u88 88),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨(R Z986 u91 91),(R (R (R Z4909 u27 27) u78 78) u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u109 Z1930 109),Z5613,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2670,Z6372,Z2670,Z2670⟩,⟨Z3525,(R Z7330 u16 16),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3609,(R (R Z7363 u16 16) u30 30),(R u65 Z23 65)⟩,⟨Z1008,(R Z4962 u22 22),Z1008,Z1008⟩,⟨Z1972,(R (R Z5664 u27 27) u91 91),Z1972,Z1972⟩,⟨(R u113 Z2725 113),Z6430,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z194,Z3826,(R (R Z7649 u88 88) u92 92),Z194⟩,⟨(R Z1278 u27 27),(R (R (R Z5128 u27 27) u78 78) u91 91),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R Z2096 u112 112),Z5777,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R Z2864 u64 64),Z6654,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z470,Z4232,Z470,Z470⟩,⟨Z1546,Z5268,Z1546,Z1546⟩,⟨(R u109 Z2325 109),Z6048,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3121 45),Z6870,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z775,Z4540,Z775,Z775⟩,⟨(R u43 Z1789 43),(R (R (R Z5446 u22 22) u27 27) u91 91),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),(R (R Z6256 u16 16) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3380,(R (R Z7186 u16 16) u74 74),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3654,(R Z7392 u16 16),(R u1 Z42 1)⟩,⟨(R Z1067 u22 22),(R Z5007 u112 112),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1992,(R (R (R Z5682 u27 27) u91 91) u112 112),Z1992,Z1992⟩,⟨Z2775,(R Z6480 u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u8 Z249 8),Z3876,(R Z7679 u88 88),(R u8 Z249 8)⟩,⟨Z1316,(R Z5153 u78 78),Z1316,Z1316⟩,⟨(R Z2202 u108 108),Z5816,(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R u49 Z2908 49),Z6723,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4422 u27 27) u91 91),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1582,Z5302,Z1582,Z1582⟩,⟨(R u109 Z2361 109),Z6116,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3183 u30 30),(R (R Z6922 u16 16) u92 92),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4582,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1858,(R Z5484 u22 22),Z1858,Z1858⟩,⟨(R u49 Z2588 49),Z6296,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3451,(R Z7246 u74 74),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3713,(R Z7448 u92 92),(R u65 Z115 65)⟩,⟨Z1139,Z5056,Z1139,Z1139⟩,⟨Z2038,(R (R Z5703 u27 27) u91 91),Z2038,Z2038⟩,⟨Z2795,(R Z6546 u92 92),Z2795,Z2795⟩⟩,⟨⟨(R Z326 u23 23),(R (R Z4076 u27 27) u91 91),(R Z7754 u92 92),(R Z326 u23 23)⟩,⟨Z1425,(R Z5192 u78 78),Z1425,Z1425⟩,⟨(R u107 Z2234 107),(R Z5868 u112 112),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2972 u60 60),(R Z6774 u16 16),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R (R Z615 u74 74) u92 92) u108 108),(R (R Z4474 u27 27) u91 91),(R (R (R Z615 u74 74) u92 92) u108 108),(R (R (R Z615 u74 74) u92 92) u108 108)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5361 u27 27) u91 91),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2490 49),Z6158,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3239 128),Z7010,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z931,Z4680,Z931,Z931⟩,⟨(R Z1885 u108 108),(R (R Z5594 u27 27) u91 91),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R Z2654 u60 60),Z6334,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3496,(R Z7299 u16 16),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3771,(R Z7535 u30 30),(R u8 Z160 8)⟩,⟨(R u87 Z1193 87),(R Z5082 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u8 Z2058 8),(R Z5756 u112 112),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u87 Z2831 87),(R Z6586 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4156 u78 78),(R Z7788 u30 30),(R u8 Z366 8)⟩,⟨Z1492,Z5245,Z1492,Z1492⟩,⟨(R u45 Z2301 45),(R Z5992 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3016 43),(R Z6823 u88 88),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R (R Z4496 u27 27) u91 91) u112 112),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1754,(R Z5398 u112 112),Z1754,Z1754⟩,⟨(R u113 Z2515 113),(R Z6214 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3318,(R Z7141 u30 30),Z3318,Z3318⟩⟩,⟨⟨Z992,(R Z4917 u78 78),Z992,Z992⟩,⟨Z1943,Z5628,Z1943,Z1943⟩,⟨(R u124 Z2674 124),Z6382,(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3553,(R (R Z7337 u16 16) u88 88),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R (R Z7367 u16 16) u30 30),(R u65 Z27 65)⟩,⟨Z1025,(R Z4986 u112 112),Z1025,Z1025⟩,⟨Z1980,(R (R Z5668 u27 27) u91 91),Z1980,Z1980⟩,⟨Z2742,Z6438,Z2742,Z2742⟩⟩,⟨⟨(R u1 Z206 1),Z3831,(R (R Z7654 u30 30) u88 88),(R u1 Z206 1)⟩,⟨Z1290,(R (R (R Z5132 u27 27) u78 78) u91 91),Z1290,Z1290⟩,⟨(R (R Z2101 u72 72) u112 112),Z5784,(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨(R u128 Z2868 128),Z6674,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z477,Z4246,Z477,Z477⟩,⟨Z1552,(R Z5272 u112 112),Z1552,Z1552⟩,⟨Z2329,(R Z6068 u30 30),Z2329,Z2329⟩,⟨(R u109 Z3141 109),(R Z6889 u88 88),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R (R (R Z825 u72 72) u78 78) u112 112),Z4558,(R (R (R Z825 u72 72) u78 78) u112 112),(R (R (R Z825 u72 72) u78 78) u112 112)⟩,⟨(R u43 Z1802 43),(R (R (R Z5450 u22 22) u27 27) u91 91),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2552 113),(R Z6262 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3394,(R Z7196 u74 74),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3668,(R Z7402 u30 30),(R u65 Z62 65)⟩,⟨Z1076,Z5015,Z1076,Z1076⟩,⟨Z1996,(R (R Z5687 u27 27) u91 91),Z1996,Z1996⟩,⟨Z2779,Z6502,Z2779,Z2779⟩⟩,⟨⟨Z283,Z3880,(R Z7697 u30 30),Z283⟩,⟨Z1323,(R (R Z5160 u78 78) u112 112),Z1323,Z1323⟩,⟨(R u43 Z2210 43),Z5833,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u113 Z2937 113),(R Z6739 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z559 u91 91),Z4432,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u87 Z1600 87),(R Z5321 u22 22),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6130 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u128 Z3195 128),Z6940,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R Z906 u22 22),Z4588,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1863,(R Z5493 u22 22),Z1863,Z1863⟩,⟨(R u113 Z2605 113),Z6306,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3456,(R (R Z7257 u30 30) u74 74),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3739,(R Z7457 u30 30),(R u65 Z125 65)⟩,⟨(R Z1143 u88 88),(R Z5065 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2046,Z5711,Z2046,Z2046⟩,⟨(R Z2810 u23 23),(R Z6554 u92 92),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u87 Z343 87),Z4120,(R Z7760 u92 92),(R u87 Z343 87)⟩,⟨(R (R Z1435 u27 27) u60 60),(R Z5203 u112 112),(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u107 Z2238 107),(R Z5964 u74 74),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2979,Z6787,Z2979,Z2979⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4481 u27 27) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u128 Z1661 128),Z5371,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u49 Z2495 49),(R (R Z6172 u16 16) u74 74),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3263,(R (R Z7037 u16 16) u74 74),Z3263,Z3263⟩⟩,⟨⟨Z936,(R Z4695 u112 112),Z936,Z936⟩,⟨Z1890,(R Z5603 u112 112),Z1890,Z1890⟩,⟨(R u124 Z2662 124),Z6350,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3503,(R Z7304 u16 16),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z176,Z3794,(R Z7601 u30 30),Z176⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5087 u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u8 Z2062 8),Z5762,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2840,(R Z6594 u30 30),Z2840,Z2840⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z4172 u78 78) u112 112),Z7804,(R (R u8 Z377 8) u16 16)⟩,⟨Z1497,(R (R Z5250 u27 27) u91 91),Z1497,Z1497⟩,⟨(R u45 Z2312 45),Z6000,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3037 107),Z6833,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4500 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1769,Z5407,Z1769,Z1769⟩,⟨(R u113 Z2520 113),(R Z6222 u74 74),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3322,Z7160,Z3322,Z3322⟩⟩,⟨⟨Z996,Z4927,Z996,Z996⟩,⟨Z1950,(R Z5645 u112 112),Z1950,Z1950⟩,⟨(R u49 Z2687 49),Z6394,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3560,(R (R Z7341 u16 16) u88 88),Z3560,Z3560⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36728 ok36728)
