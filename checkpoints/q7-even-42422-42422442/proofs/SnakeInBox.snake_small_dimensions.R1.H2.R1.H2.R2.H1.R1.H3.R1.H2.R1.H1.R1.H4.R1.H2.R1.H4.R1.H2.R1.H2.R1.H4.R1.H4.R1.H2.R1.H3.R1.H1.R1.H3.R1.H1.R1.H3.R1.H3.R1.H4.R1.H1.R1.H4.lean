import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s13445 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 17181769832) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 128106595147973) (lf 1711436586065690716) (lf 1134993975837704220)) (node (lf 954846693886673028) (lf 1728711) (lf 3309863) (lf 7822320294045380313118)) (node (lf 57727112224777) (lf 1585320401457315920) (lf 3506557) (lf 1144027563506122816)) (node (lf 4362543129) (lf 7315497005) (lf 927851487487967304) (lf 11006148622))) (node (node (lf 4630683653) (lf 59928820162573) (lf 9445881521099197104318) (lf 837768490630152220)) (node (lf 10330573028832560988168) (lf 14564368585) (lf 3440961) (lf 102261024309288)) (node (lf 3557187603) (lf 7047258181) (lf 1135014318682636312) (lf 14161182740)) (node (lf 35738356244511) (lf 1144045712696983758) (lf 1144030862041055299) (lf 93469494558756))) (node (node (lf 2885787659) (lf 1071978770998051014) (lf 3227913) (lf 138546787123228)) (node (lf 1279072873654468620) (lf 1826971) (lf 3424597) (lf 1144052852273938476)) (node (lf 64325255864341) (lf 7047274535) (lf 107212987432990) (lf 17180549200)) (node (lf 21475369016) (lf 7852433461) (lf 83567179005976) (lf 129753513033766))) (node (node (lf 10403094675) (lf 1744981) (lf 3375385) (lf 810734797835272222)) (node (lf 88255274378863047984037892) (lf 6241755165) (lf 3285391) (lf 102261024358458)) (node (lf 1396146674166186006) (lf 128108541542600) (lf 927848738104918074) (lf 15972810760)) (node (lf 8412670172896167502018) (lf 206715971502136) (lf 954846689523925016) (lf 17181327410)))) (node (node (node (node (lf 1597573) (lf 17181818990) (lf 1597573) (lf 1597573)) (lf 1044953874296258756) (lf 1153060609606975724) (lf 109955994943516)) (node (lf 1237015) (lf 1630359) (lf 3195187) (lf 954849988864278558)) (node (lf 12550758539) (lf 1925349) (lf 3506559) (lf 954873078608461896)) (node (lf 1515672) (lf 1135037413930598604) (lf 927853686511222860) (lf 15838576654))) (node (node (lf 107763146588293) (lf 100344827939109294114947084) (lf 17249059068) (lf 927840484519739420)) (node (lf 14564139161) (lf 761883) (lf 3547567) (lf 113254932676648)) (node (lf 837768498751226002) (lf 7852564549) (lf 13086588956) (lf 14966636582)) (node (lf 69823350956063) (lf 7315726417) (lf 1144052856904466556) (lf 107763145932836))) (node (node (lf 111062084173963) (lf 5436465225) (lf 3195149) (lf 109957605818396)) (node (lf 999903581552459926) (lf 2056395) (lf 3359067) (lf 9297996781644673400884)) (node (lf 134702591025331) (lf 15638257863) (lf 10939269160) (lf 9932275720)) (node (lf 1663171) (lf 139104664461525) (lf 6862999526919656341528) (lf 107763548586026))) (node (node (lf 46731190542357) (lf 134704470204565) (lf 3522841) (lf 954849988058611742)) (node (lf 125355399856260) (lf 16980353229) (lf 3252619) (lf 9298113878533520130106)) (node (lf 466997) (lf 7449976939) (lf 1135009369000722467) (lf 9932275724)) (node (lf 1630279) (lf 8523849851) (lf 900803494800850968) (lf 129754720993336)))) (node (node (node (node (lf 1597587) (lf 1153051262549065832) (lf 1597587) (lf 1597587)) (lf 5302231115) (lf 2089087) (lf 102258474057756)) (node (lf 188423) (lf 6510288981) (lf 3359031) (lf 4295327784)) (node (lf 59926403964965) (lf 1990887) (lf 83567178965016) (lf 1135023662652194900)) (node (lf 102816351084699) (lf 138554371768524) (lf 1144026468625399884) (lf 93468420816916))) (node (node (lf 11208417415) (lf 129756131049668) (lf 3162371) (lf 102258876825628)) (node (lf 3959660571) (lf 1007643) (lf 3260741) (lf 139646432968744)) (node (lf 1089973376418857106) (lf 15638241477) (lf 109964249595932) (lf 14161428530)) (node (lf 12819325087) (lf 16443662515) (lf 83567178907672) (lf 130852890460196))) (node (node (lf 9887652997285959254020) (lf 6510223437) (lf 3162383) (lf 112156629106716)) (node (lf 319523) (lf 1810525) (lf 3440993) (lf 954862082686713908)) (node (lf 134702591025317) (lf 860263) (lf 113262784528428) (lf 11408850952)) (node (lf 97926681079912863791333380) (lf 1135041812513980596) (lf 837753097870065688) (lf 130853293113386))) (node (node (lf 83418980840614172431630340) (lf 9002984002601856041108) (lf 3408159) (lf 1134993975837818910)) (node (lf 10847144904496058220550) (lf 778271) (lf 3449251) (lf 954873077803057216)) (node (lf 3825541145) (lf 16846266603) (lf 113260637044800) (lf 11408850956)) (node (lf 13490512007) (lf 8255266875) (lf 9371900836136794882072) (lf 13153992772)))) (node (node (node (lf 2483101701) (lf 8634004080183119200394) (lf 141304358985975) (lf 113254932512796)) (node (lf 10671546503) (lf 794713) (lf 3506491) (lf 98962489376808)) (node (lf 1564843) (lf 1990851) (lf 900827138058944536) (lf 1728520)) (node (lf 1126004372998013082) (lf 17114718443) (lf 1144027568137027662) (lf 129752305074196))) (node (node (lf 40134926082057) (lf 100949364644900102929465414) (lf 3293443) (lf 109955995140124)) (node (lf 12550627475) (lf 1810635) (lf 3391821) (lf 6442975276)) (node (lf 29140480991253) (lf 16443547845) (lf 116561319460892) (lf 16376291444)) (node (lf 175926223028280) (lf 7852679221) (lf 711652306692849688) (lf 101166210285606))) (node (node (lf 1215988393071165446) (lf 1745107) (lf 3326223) (lf 1144027563506122780)) (node (lf 1368227) (lf 6510321693) (lf 3539297) (lf 954862083492184116)) (node (lf 1098977826827436180) (lf 7047028777) (lf 900827139937992756) (lf 13153894408)) (node (lf 112713432342661) (lf 17114783987) (lf 9371783742546483036184) (lf 1153022671622438962))) (node (node (lf 117108257235077) (lf 1777875) (lf 3227941) (lf 9297996769550045495326)) (node (lf 57727112241189) (lf 12986944728738600517712) (lf 3219847) (lf 112156629106752)) (node (lf 4362543157) (lf 9224444023324234301610) (lf 13087014976) (lf 15570108428)) (node (lf 44535120437257) (lf 17114816699) (lf 810734797835190300) (lf 15570108496))))) (node (node (node (node (node (lf 1106053) (lf 130857722298476) (lf 1106053) (lf 1106053)) (lf 128107668906181) (lf 141304224768237) (lf 2953117724)) (node (lf 954862087250813074) (lf 1728663) (lf 3162411) (lf 900806793335734302)) (node (lf 57728185999369) (lf 876647) (lf 3359103) (lf 116554675683392)) (node (lf 3825541145) (lf 68726792233005) (lf 954873085252239432) (lf 11140382734))) (node (node (lf 11074183301) (lf 59928551661581) (lf 9445881518900173848766) (lf 98960341893148)) (node (lf 10268893333) (lf 14564368537) (lf 3473729) (lf 1135009369000722472)) (node (lf 7718002739) (lf 7047258149) (lf 1144021517937393688) (lf 14161313828)) (node (lf 69823350956091) (lf 7449976937) (lf 1144030866671910996) (lf 1153019372147982372))) (node (node (lf 2885804043) (lf 53331750412365) (lf 3293449) (lf 918844280247222300)) (node (lf 1279072873654419468) (lf 1728715) (lf 3490133) (lf 837768491032854580)) (node (lf 64324987297813) (lf 7449927719) (lf 927848736225869854) (lf 98312)) (node (lf 565315) (lf 68727329169461) (lf 83569326489624) (lf 130853024677926))) (node (node (lf 12013707411) (lf 64327135043605) (lf 3408153) (lf 837756396002148382)) (node (lf 125906229436549) (lf 8389369885) (lf 3457393) (lf 1135009369000771642)) (node (lf 1396149973103722518) (lf 15638249672) (lf 954865381221548067) (lf 16375513096)) (node (lf 8412634141899923931268) (lf 206715971371064) (lf 83569326686232) (lf 104465953177656)))) (node (node (node (node (lf 1204359) (lf 17181868148) (lf 1204359) (lf 1204359)) (lf 127557845983430) (lf 1153060609606975708) (lf 116553870016540)) (node (lf 2080579607) (lf 2023575) (lf 3309875) (lf 9298113863140357341214)) (node (lf 15772115115) (lf 1990885) (lf 107212584484888) (lf 954875277631717452)) (node (lf 12416614552) (lf 138554371817700) (lf 954875282128011340) (lf 2097166))) (node (node (lf 1006706695) (lf 130305886871749) (lf 17249059068) (lf 954862082686615580)) (node (lf 972878684850667668) (lf 680011) (lf 3178821) (lf 116553870213160)) (node (lf 1089973376486105250) (lf 6778560549) (lf 107214463729692) (lf 14161362986)) (node (lf 4228341791) (lf 202317522370640) (lf 83565568294936) (lf 11006509092))) (node (node (lf 42333143932939) (lf 6510223439) (lf 3244301) (lf 1144024264971190300)) (node (lf 1302681) (lf 1663131) (lf 3318163) (lf 900818886352961588)) (node (lf 99517816152213) (lf 15638257831) (lf 13086752808) (lf 11006148616)) (node (lf 1613893) (lf 139104664461493) (lf 810731500105793560) (lf 11409162282))) (node (node (lf 46732801155093) (lf 9003002018649834406084) (lf 3391773) (lf 86867861372958)) (node (lf 1026919682161262724) (lf 794719) (lf 3375481) (lf 1135009369001033786)) (node (lf 4362543145) (lf 7315742763) (lf 1135009369000796218) (lf 11006148620)) (node (lf 5302198343) (lf 8389615723) (lf 918817893310365720) (lf 134152767569976)))) (node (node (node (node (lf 7158066364012550996100) (lf 1153055660595642472) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 13893214411) (lf 1720444884832075870) (lf 4295327772)) (node (lf 10671562903) (lf 729173) (lf 3424567) (lf 6442811432)) (node (lf 59926403964941) (lf 1892547) (lf 89620398735384) (lf 1144030862041153620)) (node (lf 855786745484361882) (lf 1957999) (lf 954876383787122766) (lf 1153019371074240532))) (node (node (lf 13356032135) (lf 1062970472097464516) (lf 3195139) (lf 954865381221548060)) (node (lf 3959676955) (lf 104576584825608356753915930) (lf 3293509) (lf 116554675683368)) (node (lf 1482805) (lf 15638241445) (lf 112163272884252) (lf 14161477688)) (node (lf 17114325179) (lf 9224480056519836713138) (lf 900803493189877784) (lf 134151425392676))) (node (node (lf 9887797112474035109892) (lf 6510223433) (lf 3211535) (lf 1135019264605519900)) (node (lf 352291) (lf 6510321749) (lf 3473761) (lf 98962489475124)) (node (lf 134702322458773) (lf 860261) (lf 116561319460908) (lf 11945787400)) (node (lf 97926681115941660810297348) (lf 1135041812513849524) (lf 7822257240352062128152) (lf 17181261866))) (node (node (lf 83418980840616371454885892) (lf 9003002017000365523092) (lf 3490079) (lf 6862999530218191224862)) (node (lf 126455045701766) (lf 1827023) (lf 3506553) (lf 109957605818432)) (node (lf 466985) (lf 15906726091) (lf 113262784528448) (lf 12348489740)) (node (lf 1646665) (lf 17114833147) (lf 1143997876692320280) (lf 127556503011396)))) (node (node (node (lf 4630585349) (lf 1679437) (lf 141304358985919) (lf 6442811420)) (node (lf 1253401) (lf 6510288921) (lf 3350935) (lf 1135006070465789992)) (node (lf 1958059) (lf 1597603) (lf 927848735823216664) (lf 1826824)) (node (lf 9224227823600260169882) (lf 140203773452495) (lf 116559172075604) (lf 134150351650836))) (node (node (lf 9740205143286557491204) (lf 122059683872966) (lf 3350935) (lf 113254932676636)) (node (lf 12550627467) (lf 2056413) (lf 3359055) (lf 116554675683372)) (node (lf 64324987412501) (lf 16443547813) (lf 13087014940) (lf 2097235)) (node (lf 175926223028280) (lf 8389566565) (lf 6862900447727854010392) (lf 107763280150566))) (node (node (lf 1216014781350232070) (lf 1728707) (lf 3178773) (lf 116554675683356)) (node (lf 1400995) (lf 8389369941) (lf 3162467) (lf 1135006070466150452)) (node (lf 1098979476296204436) (lf 7047028777) (lf 927848737702264884) (lf 655368)) (node (lf 125908377215173) (lf 17114783975) (lf 900803493190172696) (lf 104465550524466))) (node (node (lf 117110136316053) (lf 1777863) (lf 3162407) (lf 900806791725056030)) (node (lf 31338833174537) (lf 12986944728738600517712) (lf 3391869) (lf 1135019264605519936)) (node (lf 3825639465) (lf 1941613) (lf 138551552344128) (lf 15838576652)) (node (lf 57729259970569) (lf 16846250171) (lf 900806791724777500) (lf 15838576720))))) (node (node (node (node (node (lf 1138821) (lf 134156257230956) (lf 1138821) (lf 1138821)) (lf 118760746303684) (lf 141304224719085) (lf 102258474024988)) (node (lf 954862087049461892) (lf 1826967) (lf 3195179) (lf 918821191845249054)) (node (lf 10994736873683535806474) (lf 106994141370981130044981282) (lf 3383707) (lf 1135023662652096576)) (node (lf 1515700) (lf 139104127639757) (lf 109964249792584) (lf 11408850958))) (node (node (lf 13221666949) (lf 100344827939109294114947140) (lf 9408965512754617893054) (lf 900818886352863260)) (node (lf 12416393367) (lf 14564270233) (lf 3506497) (lf 109955995140136)) (node (lf 92487031319405306755432466) (lf 7315693637) (lf 107212987154460) (lf 14966620196)) (node (lf 4362592287) (lf 7449976913) (lf 138551552344160) (lf 101166076067876))) (node (node (lf 11476885643) (lf 5436465229) (lf 3326217) (lf 927851479636181020)) (node (lf 1302559) (lf 2056403) (lf 3359063) (lf 7822257255745224917044)) (node (lf 11363716797751741530132) (lf 16040927463) (lf 89620801650718) (lf 107756703023112)) (node (lf 1614019) (lf 112434676543674628493180980) (lf 83569326522392) (lf 17181229094))) (node (node (lf 1220629) (lf 102762089264516544363790356) (lf 3424537) (lf 86865713889310)) (node (lf 98967120789636) (lf 14832804045) (lf 3482023) (lf 900822186498523194)) (node (lf 4362543157) (lf 15638233288) (lf 954865381221621818) (lf 2097160)) (node (lf 8412670170696942895236) (lf 206715166064696) (lf 1134990677303099416) (lf 107764488110136)))) (node (node (node (node (lf 1597575) (lf 1044942872669454404) (lf 1597575) (lf 1597575)) (lf 127557845983428) (lf 1139548161054703836) (lf 6442778652)) (node (lf 204823) (lf 9076798002143725928598) (lf 3391797) (lf 1134993975838244894)) (node (lf 1053944578863022218) (lf 1876163) (lf 107212584615960) (lf 1144026463994642508)) (node (lf 1531963) (lf 130307833233612) (lf 954875284275494988) (lf 90169885884436))) (node (node (lf 2617319431) (lf 130306960629957) (lf 2105598) (lf 98962489376796)) (node (lf 1269787) (lf 1007699) (lf 3195205) (lf 6442975272)) (node (lf 1089970077883973778) (lf 15906709733) (lf 107214866432028) (lf 14966669354)) (node (lf 8523341883) (lf 202317388120144) (lf 83565836730392) (lf 127554355527716))) (node (node (lf 42333143932933) (lf 53331750395977) (lf 3293453) (lf 927853678659469340)) (node (lf 1294488) (lf 2056347) (lf 3375457) (lf 918833285130879028)) (node (lf 134702322573477) (lf 15503777959) (lf 112163272884264) (lf 882795691481792520)) (node (lf 46734412161093) (lf 139104664330421) (lf 7822230218754297856024) (lf 127554758180906))) (node (node (lf 46732801187861) (lf 8117540287063797563540) (lf 3440925) (lf 1134993975837786142)) (node (lf 1026919682161262724) (lf 778319) (lf 3408249) (lf 1144016568389992506)) (node (lf 4362543129) (lf 7449960491) (lf 109964249595968) (lf 882795691481792524)) (node (lf 5302181895) (lf 8389615675) (lf 954846690329395224) (lf 17181376568)))) (node (node (node (node (lf 1089541) (lf 1153055660998295662) (lf 1089541) (lf 1089541)) (lf 15772262603) (lf 1720444884831944766) (lf 109955994976284)) (node (lf 10268893319) (lf 5973385241) (lf 3506487) (lf 837768490630152232)) (node (lf 59926403915789) (lf 1990891) (lf 83567380529176) (lf 9372081013107238862932)) (node (lf 1126004372998078634) (lf 8523735119) (lf 113262784675918) (lf 101165002326036))) (node (node (lf 108862792450183) (lf 129757137707204) (lf 3227907) (lf 102261024309276)) (node (lf 10671579283) (lf 1827037) (lf 3342661) (lf 138546787385384)) (node (lf 31339638579237) (lf 15906676933) (lf 113262784528412) (lf 14161576004)) (node (lf 140200551866527) (lf 2007157) (lf 918817891967795224) (lf 17181212708))) (node (node (lf 81000834017453136196747268) (lf 12396644407632502292552) (lf 3244303) (lf 954876376337989660)) (node (lf 417827) (lf 6510321741) (lf 3490145) (lf 1135006070465888308)) (node (lf 1098979476296319140) (lf 860233) (lf 13087014956) (lf 12348489736)) (node (lf 97926681115943859833552900) (lf 1103514964915290292) (lf 837753100017549336) (lf 101167015591986))) (node (node (lf 117108257235091) (lf 729111) (lf 3522847) (lf 810734800788160542)) (node (lf 31338833174565) (lf 2089183) (lf 3539321) (lf 927853678659469376)) (node (lf 466969) (lf 15906726059) (lf 116559171977280) (lf 13153894412)) (node (lf 57729259986953) (lf 16980598971) (lf 86864103194652) (lf 129755526299716)))) (node (node (node (lf 2483134469) (lf 59928820162629) (lf 9445881521099734106334) (lf 138546786959388)) (node (lf 31337759285257) (lf 729161) (lf 3375425) (lf 102258876825640)) (node (lf 1958055) (lf 8929278100447367282850) (lf 89620398997528) (lf 1728524)) (node (lf 1564735) (lf 17114718439) (lf 116561319559252) (lf 17181081620))) (node (node (lf 9740205152082650513412) (lf 130856783569098) (lf 3547567) (lf 116553870213148)) (node (lf 1279038238836817932) (lf 1810587) (lf 3342673) (lf 138546787385388)) (node (lf 31339638464533) (lf 15369543845) (lf 138551552344092) (lf 2097363)) (node (lf 21475369022) (lf 8389566549) (lf 7822131139562495524888) (lf 11140726822))) (node (node (lf 1204243) (lf 1990867) (lf 3277077) (lf 1135023662652096540)) (node (lf 1466531) (lf 6241820701) (lf 3309923) (lf 1144013269855109172)) (node (lf 3825623079) (lf 128108541542600) (lf 107214464090164) (lf 15570108424)) (node (lf 117111478853765) (lf 139654554599654) (lf 918817891968090136) (lf 129754318340146))) (node (node (lf 117110136283269) (lf 2023641) (lf 3211559) (lf 927828389891932190)) (node (lf 57727112241161) (lf 1585320401457348696) (lf 3416479) (lf 954876376337989696)) (node (lf 3825639449) (lf 8389501005) (lf 139651063988288) (lf 15972810764)) (node (lf 57729796874249) (lf 2072701) (lf 927828389891653660) (lf 2097232))))) (node (node (node (node (node (lf 1204357) (lf 17181802604) (lf 1204357) (lf 1204357)) (lf 127556839325892) (lf 141304224653533) (lf 4295295004)) (node (lf 954862087250813060) (lf 2023623) (lf 3309867) (lf 7822347315643144585246)) (node (lf 10994736881380117200906) (lf 1892581) (lf 3408255) (lf 1144030862041055296)) (node (lf 12416614552) (lf 139104127590605) (lf 1135017070347386952) (lf 12348489742))) (node (node (lf 13221798021) (lf 100344237589254090412032012) (lf 17249059068) (lf 918833285130780700)) (node (lf 12416393365) (lf 1007709) (lf 3522881) (lf 112155286831144)) (node (lf 133603213615283) (lf 7315693605) (lf 10939072540) (lf 14161330214)) (node (lf 8523358271) (lf 7449944145) (lf 139651063988320) (lf 1153022670682914852))) (node (node (lf 13624500363) (lf 53331750412361) (lf 3178765) (lf 954873077803057180)) (node (lf 10551960982613777399830) (lf 1728667) (lf 3490135) (lf 837768493180338228)) (node (lf 101716973740197) (lf 16577798375) (lf 107212987695134) (lf 114696)) (node (lf 1630403) (lf 139104664576181) (lf 1134990677302935576) (lf 101166478721066))) (node (node (lf 29139004497941) (lf 102762974726248130400632852) (lf 3490073) (lf 918821190502776862)) (node (lf 125356406513826) (lf 16980353237) (lf 3178869) (lf 954865382027067450)) (node (lf 3825639449) (lf 1925227) (lf 107214866743354) (lf 114700)) (node (lf 8412670172895966150788) (lf 2056315) (lf 1143997876692058136) (lf 127555697705016)))) (node (node (node (node (lf 1597579) (lf 140753058463824) (lf 1597579) (lf 1597579)) (lf 1663051) (lf 1153060609204256988) (lf 139646432772124)) (node (lf 253975) (lf 1777753) (lf 3506485) (lf 1144001175227203614)) (node (lf 24741897609229) (lf 1925351) (lf 878300893584719896) (lf 954876377143345230)) (node (lf 11585104751532957909018) (lf 138554371817676) (lf 112163273048140) (lf 1153011674492731412))) (node (node (lf 2617368583) (lf 120960038027460) (lf 2105596) (lf 1135006070465789980)) (node (lf 2080612379) (lf 1007691) (lf 3227973) (lf 138546787123240)) (node (lf 8929061900174174208146) (lf 16443580645) (lf 13086752796) (lf 828760193541537842)) (node (lf 8523341855) (lf 7852679219) (lf 810731499300290584) (lf 129753378816036))) (node (node (lf 42334217805837) (lf 5436448841) (lf 3326221) (lf 954875276826345500)) (node (lf 303139) (lf 9224371956932425629850) (lf 3408225) (lf 927840484519837748)) (node (lf 101716973625493) (lf 1908841) (lf 113262784528424) (lf 11140382728)) (node (lf 97926090784102505085681668) (lf 1135041812513980628) (lf 810731502253277208) (lf 129753781469226))) (node (node (lf 83418980732527781374738436) (lf 9003002018649834406036) (lf 3359007) (lf 86867861405726)) (node (lf 1368103) (lf 1040479) (lf 3424633) (lf 927851479636181056)) (node (lf 532537) (lf 16040960235) (lf 112163272884288) (lf 11140382732)) (node (lf 13893181639) (lf 8523833403) (lf 9298113859841822457880) (lf 17181425726)))) (node (node (node (lf 872488965) (lf 13758980235) (lf 1720444884026638398) (lf 112155286667292)) (node (lf 10671546515) (lf 6510288969) (lf 3391803) (lf 98960341893160)) (node (lf 1400999) (lf 1925315) (lf 107212584779800) (lf 1144052852273938528)) (node (lf 1126004372998078618) (lf 140203773485263) (lf 1135020368882270286) (lf 1153022669609173012))) (node (node (lf 40134925950983) (lf 61028331806735) (lf 3252619) (lf 1135009369000722460)) (node (lf 12550660251) (lf 1810643) (lf 3424585) (lf 1135009369000722476)) (node (lf 31339638579221) (lf 15906676901) (lf 116559171977244) (lf 15839420524)) (node (lf 17114325151) (lf 8389566579) (lf 954846689523630104) (lf 93469628776486))) (node (node (lf 9887797121271134789636) (lf 696403) (lf 3293455) (lf 113256140750876)) (node (lf 1351843) (lf 8389402717) (lf 3514795) (lf 1144013269854847028)) (node (lf 1098979476296319124) (lf 860201) (lf 107214463828020) (lf 12751192072)) (node (lf 117111747322053) (lf 1135041811574325428) (lf 9297996766251510611992) (lf 7010591508201761865778))) (node (node (lf 117110136283283) (lf 12617996333166321254422) (lf 3178789) (lf 837756398552432670)) (node (lf 22542605918217) (lf 1826975) (lf 3187075) (lf 954875276826345536)) (node (lf 35737953542169) (lf 15772246187) (lf 116561319460928) (lf 655372)) (node (lf 57729796874309) (lf 17114816755) (lf 86864371630108) (lf 17181474884)))) (node (node (node (lf 4630618117) (lf 44535388872717) (lf 9445881521099733975230) (lf 139646432804892)) (node (lf 10330573028832560988180) (lf 729113) (lf 3408193) (lf 954865381221548072)) (node (lf 3959857203) (lf 7852597349) (lf 107212585041944) (lf 1826828)) (node (lf 4362592315) (lf 17114718415) (lf 1144030862041055267) (lf 91270471270436))) (node (node (lf 1006739467) (lf 130856783569094) (lf 3211529) (lf 6442975260)) (node (lf 1279072873654468628) (lf 2056415) (lf 3391829) (lf 139646433230892)) (node (lf 64325255864357) (lf 9003074085041038983332) (lf 139651063988252) (lf 2097375)) (node (lf 175926223028280) (lf 8389566517) (lf 810731499300388888) (lf 127554489745446))) (node (node (lf 3422724115) (lf 1728659) (lf 3326229) (lf 1144030862041055260)) (node (lf 55528357437477) (lf 8389369933) (lf 3342691) (lf 954865381221597242)) (node (lf 1396149973103820822) (lf 15638249700) (lf 107214866481210) (lf 15838576648)) (node (lf 117111747289221) (lf 7852597305) (lf 927825091357048856) (lf 134152364916786))) (node (node (lf 810731505810817156) (lf 1777815) (lf 3227943) (lf 954849988058808350)) (node (lf 31338833158153) (lf 1585320401457348688) (lf 3441021) (lf 113256140750912)) (node (lf 4362543145) (lf 8389500973) (lf 918844288233209928) (lf 2097164)) (node (lf 99135754527527676485877828) (lf 1711436586065756252) (lf 954849988058529820) (lf 129757942218856))))))
set_option maxRecDepth 524288 in
private def p13445 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4b2094c0dd025104ae06e812a883f0bd420f43d985ea108a1d9c3d9076504be06d812e816b0bdc05a43c983de082a188c31106bd076e12c83c903b510761ed841c828705040a187a489830f0c260485587862152260c25705c60ffc03684c090af0bd41fc885690c30bac430485585c6215226ac29906ae135417ec2eb05f923c61f6885289f713f427d83fe91df0a7c1f248e585ba01a444248b182fe0d5c45848af81ae22ba46fc065113522c60e084a109e213bc47244b789e212da439c3e510e613aa456c2eb07de0bf445684cc8a070bac43084cd0a0a140c0d6c3ef116106561f781ad03291ae646a86b889ab135426b84f311c9235614c82d905d6235245cc2a31171099612b8264913f227c0e0446591be1192476c46b093d239e06b815482af0554473815690ab01b442a44398002132c21c48eb85b202bc23ac2f108e922e61e688b884df0964173826e91430bc445e88a10999038617881af01c1235646a860291d30d6c47248e7804603a2472c17307c9238e1f288e189de237e27888d88987135c26144bb8a0a12ea46ec2b1054e02fa46dc13b017d227e04f88a90941226612b829300da0f0416e826690db096444c484984b22122272c1a703750e1e17588bd10da0e1a271c4e509c509ae0da80b70332235c145811b113d076e0ed826a91b312840e0446984b20b9c1e6846882d705ac0dd48d7816e032617b80c8917f0a5445f48b984b20b9c45c48d585fa135426b84f3053221360b9835707c913fe03480be8343068404581bb109a13fa469c85b093d1426177850888cf0a7c23348d1853e0b8c12b8069077a099c464c8c907c501de03e80770025233e1df8852919b084c167487585d60b5c1f4887488cf027c23383e291970efc1ff45098a12031a425c84b0379232641584ec90c705e41e083e290a70bac14c82d710a5125e27e84968923141424844c58a0a131413b469387b20f6c18e44a98562218a137c2a304dd129e25484a68d230f34173840a8c071a4c348816f0c06231e17588bd118b135426b84a50381230e23c815a91830bac45e84d509ae12940b781ba917f01a404f481982d22062427c16f109d22f614c82d905f922c617788b09177067c0dd488982de069c177829905b2222245cc07b04dd22de14e88b586aa0f9217cc29704a60be2459c34b06c122c60d68414915f0ccc07348ad8a0a140c432486185b2218223ac8610116136406384a908e9124e278849291570b6414d8861013e1344454c4f108c921ce2828872914f0fbc452446f893a129428284d708de135406382a905f922960d388a390be2192425c84b0a05222e0d382ef05b2222a43bc87708dd0ece12e83f707652286282846f1039227e17a83f9036a109244ec25905ca09ba44dc25904dd22660eb826a912f084c1174895865a0e2a449c25904d5224626b84d4911f0dbc423488d80c604a2445c29b111321bc17e4887811a027a442c0b1017d220e2358462910305b40dd487f88de141424e81bc90fb0d14196836090f7047c3f0439987320e7418e485584ae215243cc11f0fb521de28284cc90e70bbc439487585fa133428288738a0610520cac11f032921c63a6886f837621b626a84d7094921ae26688698a0a140a433c3e910cb0bbc0d3841490c70bbc0d7841490c30a6c17e485f8a06141424e81ba90bb02cc1f6847185e2023c08f81ab031e125c27e8471018d216e27e84fa89ff0bc40d080b3018d130627f84c104cd21661ff88290e99130627884c0897f12fc27e846290af06cc20f485584ce1304278846d017d10761a2841c90a70ffc17e8829905213ea239c4d708e511ae27e846a90a3135426b84f2909f069440e81bb109b11bc425c5050939212617281d704d90d360c0829f014100ce06c834d0065119e27984d708cd211e196838c808b01141674845865a210e1a5835e86730ce41e8484186da20fe02181048967132c259447788f611da18ac30b062a0e3241ec1f1002520ee02080549073070c13181d2906f0cb41af4033806603ca41ac36f071502e605d80b90025112627c8448886310c4000443388660002419c337071520c60e1832904c60752234c2a104dd10f6116822b059d103e21e84688813102415d840e83cf07140f340ed81ae03b223dc4f708f5137e06b8027067a03aa23fc34506bd10de21b847e88770c1421d84de86e30dc41b982ce905f11f4242c4f90909122615c844689070714013833d03c507960e28027067a079215cc4f7090508d623e84f9091108c611a82b9046120b6152820a889b132c2264825889612be27484ae88f3035c013833d01d10e462748478825f0ddc023810c81db0cec1d8812f000e03b21c7c38f06120e421b2c0d3005e03c21b1c50508dd0d06016834101e10c1e02382ce84f713bc27884a0841b0d94183836284070bcc4124201840608041464207841a09ec103482b89fa12fa414c4fd099d209e17981ef042608ea412c1ef047d208e1fc842090430fd4206481f83621742284c41508e6135c28441958162063a0c9c195059a064a05ac097016a03221c3c17903750e161c283870639207617880af0ed9206e0b2819f1033047c0af4145823e051240bc29f02ea0f8a3b6c1a501c11d36175829105a60bf2070c08f018d033e06780e08e8b1d3400e80190e891d363b680170e99) (ReplayFast.packedGroup 6 0xc641ee895a83cf0c34189835c804f009c0f3430f883a1022184c309061e0d7a4b7c14f01d7008c0754155804625ba031c06302a925ce1ba810c90bb0a4c14e87088d4321743504971848624ea4b7c33701d50c1e17a83f9060e06624b6c96d077e0ef4368496d8daa0f04382495b838e096c14643ab87020eaa428c837065a256a04ac30910a100d604a8034925307c401a4857885e215a304c5370a72004a20ac3550c1108fe1cf823e85df0bbc43484c5055a105245ac2df125111c60598470810f023404344dd852e22d21e1c3c309b925361ba838c828305044a648bd853e22f2050c29f014125ae1a2883683b70a840ed43ef87de068c20a469187ea1a424b4c1270765215614984c0875b0be412984d309c60eb211cc24703d608e2260c855056213024b3c0b705ee0fd417482ce92cb07140e382a10409247648e850090270ef440943d1838a0c6418682a304da224c03d83d092930b544a4411182221f2a126c965048609342c049658b12091c2bf4963838a071c152820492c3013c05e495f830224d223ac2a7056211d2358c4c30d61254e2be85790986150239fc9530e7d0d0606883408e531c6c39280f70e5125761d7812486c30d844adc30f071925660d285f692af1224212495586d60412247c48f00a1253e016894e92a70bd4216442785ea109a4a8c02f129f0d0c0784909852224224a6c13d0f65209600f81d1104a014a4a5c019019d163625a84448b1716342c5801287630ec409647a1852e0c023b8c5db10821772143c2d910de0bf213ec3550a610826143827d041118261ab860882231eac087877680c7056c0318130810302043d0877102221daa3d0c1130f4102063bd87af021e1f3a005c1130ff5000e001800b0101252614c82511235251e1aa8584928b250c12982510afd250e2c282490b29250619d80e6881310241af47a1822a1e8248cc91907c9030e19b80e6817b02f415480c2927f0b5c49ec29905f924ee16a82fa92730b5412882fa926f008c013826c8987023c14c81af0986038607082fc926312f4454893089df0a6412984ef11690aae155823883c30e7c0f04935853e027a498c29f1262205a499c4bd116d24c6464809e925b224c496889a925f226c4498063125b009403f492b847e08f414482cb01912126150884890a30c3c1ae483f902e2144430450783a212b4229426785a6099a0a2c89900da051224ac08d121d119e1da8466835706ac24a88f888430b242104497813220fa0d6c06d05ba0f042824195832a125c28381ac8a0b0a4c282427784ee0f92494c37d07da10020d5c08f035512562398494924f0efc47841ab83562062247c39108950e0e1c18400828b123c0a24925867603aa491c29905260a7c2f6492186920d1c146491f86760f52204c32f0811247644882fa92370f8c48cc85105f5240e14f890289870aa41538508891f130c2474917877a0a4c1f1446f834a023c23781ba92070b5c1df890305f9243e03384da810f019c4874083810e001c041491580d2136a27dc3b509f5244e033816709b5102619684089223084c1204305860a12aa419c3751065243e0b3809e920b0ed448240e181c21332230c49108c124360e482ce92170ef442942f185e20bf2484c2d305f5241e14580c885e306ac05984cd06c60bc2482c4bd102d240e428881692030fe40cb48ff895e07421cdc0e90696000c06c439787360e5c18e41e3866a078a13bc27709e523f627988fb91220bf2436c3f908451ae60f78240867b05a41f142b384220aca133c86d04cd079e19e81e68c271ae430948f9835602cc17848f786de0e3247ac287048113e604684f8883f0fe420f48f3872a104a477c34f04110abe1578412895304240cc40e186c621a425480e091bf0fa420948c9876a237a45ec17507c922ae10b822e814302340ba80a0911b21a4209486d9056133c17e485982ea027a41fc09700250f5e1e6827287a70f5c18583d28a0b232413344fd887210d227cc175117d07d60fa84c489ef12f447744f18862116a277c851060113a611282af080108ee109823a89c30ed4032827089bb0b5c42c44db85d622aa237c2eb08dd135e0b784e4899705940a244c985d622f2263c0d1107d0d0607e834086030bac180412581aa0492078c0d101e104160698104820f034c08341d1838607420e9c1c303a5073e0e181ce83ab070c0ea426784ae099a17fc2eb05fd1056177841488270bbc209423985da08e213bc4d704ed00062748000888313a4220443389f210ca256c4f9095912f627884ee897313f425c448d89fa1232159c5050565126e24d84bc896b126c25a44578996115a221c4cb08851176270845c860b13dc182443189ee10c2228c4f708a10c1626d8304886b137418242b389920aca13bc4c704ed000621a800085f30bac17c42f1811e031e17880c685f70bac17d484185420b94436441785de105a3b6c2f10ed9076e17381da883b0bd420e483181ba2232411c02110611096069884081db053407641e185ea208a075c0d701d503ce0e281e081cf035c07340e981ae03a2072c0d701c9036606c80f284e70964139426d84b209b2138c25904e108660e4821883c707140f1423b85e608ea086c0db021908f6179823c847f0bcc11f424185e60902211c2f50849108617a842082630374098412d81ba)) (q (ReplayFast.packedGroup 6 0x1fa28dc09307b9122642c84c887df0b941e843e58af20f5e2a5898b0a5d0d6e24489548567090c15984cd11e90ad608f819f0fad082614f895f109107561fa823c8353082428d85730b2a0a6c0ea859903520ad42cb41a983aa1664104851b0ae6165414d853510c206a426684d10a8621a4454835b0ac20fd411e82e70b2601a409e435b87de15ca0eac5950412146c0ea8535011a0d6a0eac2090a36165414d85730b2e25fc267885b08d60f5c0c0853511a2164c0ea856107f208f41728589070615420eac2090a36165414d85730b2e25fc26c84a703a90f5e10480cc86b7082428d85730302071448a891309b6164c2ad806505ce0f5a104c2090b290ad60d38874841315cc29a84c909b2129c10488490ac108262b985350992134425e8299038a08242cb89830ab605bc20e89170ed908262b98535099213341b183f5041221ac11ec2f7016e08f2104c5730a6a132426884bd05320ad417485890d8205bc1f2854f06b61604152820912b521ae40e8542841315cc0e2816f07ca0d3c104476d8b260ed4151899c8d83165416c80930a8602bc10d85950d8221ac26683630eda15ca435c2ff0b291b064b1824c8d7b0b9c44946b7912223d2338c86b1279055e4738156887703441a1843a8c3b0e544464125894205bc092423582ea02340d388a7046904be03382dd025d171e2e386710199171e30e86710b8e184c0b686bd10c2136425388bb0d6e222c360897b836a02dc4bd80c8911719c42e3816d111507d604688bd03ea028242cc85909b1267603d82708ce319c4309494b82de0f92338c6bd019611bc338447788ee253a425c1a50c25068e0d1884a846b08d40df447788ee252a49bc18111a1249649b89249037124440d414582d205124cdc16d011a220e4728883117d266607f874e88e711cc47c4879833e21e2021c0d3008600ac21843818546224a1bbc1fb00360e041bb4839804220e24aec05f12b9263e0a880c288f711ec1a04235813e08d2092c09f0249257e25088a90279027e046809e91d71324274c4d9094e13a2443c88710c11bbe13d841c855f02343774239855e08e2132c06904c906a60d488ea92770b6444247eb8002115402c44b183021faa1c1c0c105620e0a1f1c18107c6257a210c42109610b3e17382ce9257024c490c1b111ad1d1616582bd03b208ba263c1d904090cee199892081d70cec0754365816e0fe40da8198860711ec15c83650606131a282c01b0e890f060db842305920b341208289019104be1e0817d0a0901160978375008a04323f5c86f10c10dae1b5804100aa122408240dd81ba036c0cd455782d2155a098c00702610f7e40583df100103fe07f80fb0f3d0c3e1f9830e82871e540a187ea920f0b8c4c74829905224ea178c2d905e122b646282fc91570a6443a48a382de2292443c4d9094e24323cbc3e90f2d05de0bb8067034e228a42cc4a7109305bc45d484385ae0a6c25281d4907b0a6445647d9811a21623cbc16d11491e4e483842286970604453428d8536021a10ec24312760acc26640d9843a07e40e840338666210a018c34b00660364018828c8273008409c407180be01c222ec1b7073e24aa0eac16d117504f60b6888680530a9417281d7109200a41028075115620f209cc07108ba075209ac135027a04e43ec41358f2e04d43c949978eca07ec3fb46678cda0df43334919853224624bec46b099e0bfa2c6c3bf12f9107e0da80b7120e107a0a9c58d03a103ae0a980ea930300ac278c01700790dde190834103a212b423e42f5836a02dc1fc82f506ed0b5614c830080df13c403742b385da0b541594931899a21a41f784d1011a069c092487791f221dc49f48f585ae0bfa436c2d71321217614c885c8ddf05d44984509930208ba258c8f507b111d616b84b086b306cc43642a986b20eb2084c39f04250126084804881c3094c377408b8536022c0d780e108ea0aa4284490d8302070211ec25b1219084e109823c932b205c19e85ca93270f0419e44b19052100222ec45d096126461f6898f86fe1002466c2f311991bbe12586ee924324841af44a9817212a4009498d876a25224c5c2d909a90ece49783b2830713542e0417b830617040bd85ca830705f40c186969147228c4c581ba810b008c04241cd839a163a078c47b01e123f6129830091f7019444244a591f61292439c87307ca0a9c47e45bf82f205fc0c085be80530a9403c80289317127c23588dc931321bc18041ef83de08fa0c9c0dd01b6064a4c3c3cd108126161c983aa93070efc19e4981866a0e2a13bc29f02ea09da476c4f3112224fa474c3bd11e10a7614e88e89097212c1f7487f91da0306170804f018116d614c897f09b2129c0b781a5037d0de611185b48053077449b8028818f21fc0634215842a042c1bc497f85ae0bf24bec2d712370a6448d43e384ea0f8a19cc26d0672226a274c16f03810b7e16f84e892f70a2c42b446f853205bc237497986ae0d54352437786ee0b3a1c1c2df07050c761e583c706390dde1fc8307033208661bb821892ef0d5445e483d838e20f24bac3550d95124e224843e84530e04114441d82de0f8a11ac4a1024b060425e88a9092622f440b895f069a057c0b183af00be049411a834088130f2c1e38398813f0a7c24e84a1092212f4454815f102e04ec04f43dd8626) (q (ReplayFast.packedGroup 6 0xfdc1f382bb02f20efc0dd849f10b6232c16d82e3075a0e5405380a9067209a21cac09302f2061c1d64387872a1efa134c8530cb5063e1518338812706741fc83f7025621e41e08387034a0fe41fb812b033a0fcc16682bb0786032405a8093125a0ce40c381650faa03540328269031e070c3f243c3834a0fe405983e7119e19da1e0c0b307f20f9c1e083c310aa18d21e0c3f907ce0f021c3c2cd07f202cc0d2838707ce0f3c31a83c30c650f3e14784c10783233c373438784fe067415180c90b76240c33b40c585c60f9c15d846b10b602fc46483fe816703141fc83f3016606940cf8678816702cc06283c1070e0fcc1fc83e708e21baa1e0c3f3070e1a321bdc18706f50eb63f1841b0fd90eae284838e818b06dc1fc83f7025621e406582cd019202cc1f983f90bae019c2b5856907ee04ac0628097030e063e0b287870faa1e54090807f002a1dcc3aa803f00561faa059c3f907e60fdc31b812b033e047c3ed80b3036e1802059c3f307f218dc08f819f07ce02cc0c7847309310e56080879e86f7047c3ea431184461cd2168c18d05a1050e390809d0e310506017823712a2120422b805a827f050c0a0878d027e1e6a183c32f07a904161b6894f105e0412178c47506010bbe05b890083a707ec0e94291853221ca104c29104110a5614f87d884cb0a5413240d9864a0362168c13b12b90a5e1b7889484330ca441c4047808e0862133c41d1329027e0b4809e84b702ec1834247852e23f20bdc5bf02f5090e011814f01c908f6185831083ab06dc1cf8421078210643c941cd818a03320d4c1a9039a0754427853a83ab15e40e6c3d708de06a60e681d50352159a0eac1a9047a0bc4121853b0a3e07542ce80690392096c4b3858f053e1f64231846b12c21552121c2f1035208f428f85a50af21e5c4bd85a6847b032c178420980d2099a0d4c2f1039a06a42af88eb0a5906a617b8243041206a42be823d0a2e07542bd80b7053207142978861115613440ce84bd1152032413f83aa8353090c10480b7035214fc26484d9094e091c2918181037606741bd853f0992148c26888a9097a0a640e283aa835308240ea824305ee06a4150851b05a2133449f84c90a790b4643482f707ba0224433853d0a4213244898930848f0bdc11e41a98412090c17b81a9047b024c15183dc835308240ea81a90b0e1e5c28c41d585ce07520d4c1a9048e1e8426681eb053202dc0d880c90112069c177420984120b4411e83e703aa228c2bb890b0af50826168823d07ce075412185a90412214a168c2d104fe2482168c24305320bdc0d482d1072a168c2c8897109a222a429f83dd012613e4291439585a2090c0d4829905ee0024008800f001a0e541d685330c1225c426884bd07ba024c4c989310a150eb6444839585320bdc2b7852f0aee25c426888a907ba024c27c851685a30b440e4825b12ce090c17b81a907ba024c1ca857d0b4616a429f89370a450b460e4825b12ce090c168831706260e8418c830d079e10a440a82090ce2237c20b81a70af5090e121897a8757205c27087d886f709fc06442438532072412d8967048614cc26484d1097a21342a6424387f208f417381b5016e0a640d4824312e2134426988a909c6235c3c9809307260dec1d684f9075614a21d6c3ab0aa50dee1d5850c85e314940d4854704960bc42a3829905b20bec26c84a703821502178c16f0a8104f60b68465027908e61ca823883cf09fc0f342b385b213fa136c29905e1093615081e785ce0714004801103ce09b2104c5a3077a16a20e6c3e503520734125829902de067c4c441cd87ca07340e2853b049a167415082b30a3e0824424806509422414138424d8a760934152899b0a3d0936126851f0567213c0658546849b07140e3818111ca11b447784f683ff1bbc0e041e78a6a224a0e6c3e5049a073417381c503ce0a8c45c826d112601941da81ff0532107427684f3091a224426484cb0a5507fe12681cd05ce07140f382a311260ed4136806511720f944a3855d02f20f84276848d0995079e1f2824d039a079c4a3851f030213dc46c41e783520a641258301099e11ac0f3806503fe24ec28541ff830213bc49d853083cf134417381c504e60ed41e681ff030224cc26888a9097a0f8c0f3853083ff0b9c0e28273079a146428781791265079e033854a839b07fc4a283e510ba079c0e6858502de067c1438530839b07141aa880d039a0dec159893886f70024008800f001a162c48482b389a212f40b784dc839b07342ce41ff849a0ba40ff859d0b060d540e2800903920044007800d0c120b6415941ff87ca06a40ff85850496216448441ff849a07fc29d82d305d207140e48355056708cc1bd83ac83ff0f94244885d1286251c16e81a903d6212424f84a108d612f425b888503fe098c20e424d86320c341f2842f049a0f3c0f382b3128e1694409859c856710bc0f382b30b0e0d5440042b383520f94217824d0496217416b885905f509360f381c5049a0acc17283ef07a2153c4a388008a9f0b8c26488f1099e0ed423588fb04e50f462a78520856702c40f381a9128a1d04407894706aa161c2bf83ed056509360f383d105ca14ec13e824d101d0f462a183d10a15153e0c085a509de161a2a5c1810aba13bc2ac4543830214ec277853084ef023413b4535879a) (ReplayFast.packedGroup 6 0x1c4c271879303de261205dc2e10176135417740bb8dce212424f846b01761aea04fc0f1073a022c2f6809f031a023406681eb0e26069c0dec125037907ae0da85ed0b3616740f58709019302dc064804904fe0a24263849683d706044708976813f03c404585ed0302248c05083fd0dce023404f41bf878a11ec27340f1851a1c0a054c86908d6237447940a1814217bc0f5884f0b7a17b4491842f01160944244837d0ba60bc420f83e90be102860f582390151027e0cf8849013e12742508491097a22a40b1815f109a107445e80a1005a048c1a88353078a03c427340a9811a0604217871110c2243c05484cd12621ba41b18715083e06fa11cc1eb04720b8c0c0829f04da022c4308251129213bc48c837d099e0eec1db835105e211ac25c885b07d20fac46e82df0b3e1684123426d8f2e1c4a11cc23912f6033211cc2e303d6060414f808d0472022c430883f04a202a426d84ef12320df426783bb076e158c2b2835105e212e442d83eb05be091e21a84b3043108e60c086e7048e1aea0f5c70505c608e4381417585da05d41aa8249116e07ac275827709760aaa05cc7450171091e171899111a6070205ec04f017908a603284da842f216c235838283df093c122870903de1c3a0f6c04f045102ee05880c081170e7404581ed017616dc31e819f02da21bc14d82470602092c153864683db09b4065821681230ab41f884fd012207b4262426d81161224136867e85770aec164822e842f022c10b82d9015208e210bc08b09121782045c08b05aa02ee31e80cb08de17fa024c2170176012216ac39d01160b54065867f05b213a417c82ff0d02092c413868685ab2284146c2d90473135435541658d6e1402045c08b02ca08e431988870dbd08e61ce829b019a08e432e863d12fe1334434886712f6197a11cc0cd016e218426c84a7047206c4064828d121a25ec383428d85122184266886910ce0fa4209839311e6244437e4239819a1c14036897b0e2906fe345881d0e0905962f785d3019a05944bd85f082cb0e542f0408b873a0ba40b281bf0536022c29c85370c7a18cc0b6806d0cbe0a3420e83b512d208e2146c4ef0c8e13cc44882d5049607bc32a408b837e218426c84a70116243436f406d82da01b2045c88701160ba42ba85770e0e033416d8127107e0ed411cc821065e0e12045c86109b2129c266808b047205b4272423987ea21a425d82e90aea15dc33f80b70362032413f82830512026404b88cd09521bf411c84c70de106fe2db85e105b2248c27482fc82cb0e740b281bf0c5618f40b384ef0c8e0a3412582a7904e1952146c167118a0b52036c1a7053601b20dfc16510c2136425384d111520a3448686d082cb16dc2f085cd05b2059449188ac80db01b40df82a709490e76327839d0ded05f6033808d033e2064230817c84eb09d440d849c873b23ac3854395834e22aa036c86502da217a035c06d00d616c21c3c7690f32044c3c8437b8eca1ed40808800867b09040d442cf84b20b3a139c2e709be249435e413785ce09ca09ac135026e1e3a19cc15112810cbe1ce83db06b106ae14c833c818b0fd4254407b835619ac33182d707da0ff419785b9018a23a449f88f10cd2133c1da82a300f6216c44e866708010cbe4218664835706ac302884f0d3906ae43b860d109e1ab2062c0c5065e1a62062c339018a1a8c0d5866c8673198434d88770d290cbe35a86a10cd50ad60b282b4864705bc47142ef8c161a7c24486b285b706d4177428f864a007c0e8428782ea05bc2e042698646040406741f5821e1c8a082c04101ee043c08241a186660d7a0c7c2e9045d02f616c897d017904de3d381370f4505161288829116904ae106880081670e1c3a7406d80da019c2f040938126029e1f9842e81270fcc05980a70342024c1f3814502560a1c14782a1031e0b6c2e586d304d21b2c17584cd09a21cec25e88a903e90b6e03388cf0bc5063e04980a70166068409580b105c6063a143c12b07ce0fcc04980a7016606840a280b105c60fdc15d833900ca063e05f846b099e09a405980a705c6068405880bf08da22a404983bf11e20a542f1414592da051447886d2828b0514467870282570aec1fc83f307ee024c05380b3034204ac0c7896d07a61f7c478811f0da5063e09580b105c6063c03280bf08d6133c43d8269927e1b4a0d0c0a701260fe41f386c3119e1b82062c299077e23b419e40b3814e024c1fc86310c46249c31f406b80d618f2053c3f3014e024c32040a78166024c1f983f90dc6047c1fb812b03420aec0628169014e1f520ddc331065e224a0d0c1a10166024c1f983f90dc60fdc095816706f5068604983f30bc903160c7870500da0f4c062417d82fa24d2062c96d0f3502ce04983f30da902a614d816d033e0a1a049c3f30152024c36d83f3012602a431783f909121b22054c0b301960fe404980a90126031442788c10ce90316049862d0b6a17e2059c16f07f2024c15d83e7059a02cc0dd81a10b5e173c0588287117621c4147849f018a17320d0c3f901260aec1f382cd016606ec421808d034218b433a8883016206dc06486d9117609fc062849e837718842e484b10d8d02ce0ce81a5033e188433985c90d8e0b8c0b6808d0192218448a827f012e133c36284fb125902a60cf81a50ce5024e04980b307e6)))) (q (q (ReplayFast.packedGroup 6 0x6406e87c51012086c3c5877f01420074029844b086e033c4a840dd822e1f4c087877e80af00ac02d40198f6a006402b87d2819f03dc3b240579012014410d878b084a121c22680c50efd00663da87650246180a000c0191012201c06780010fa6044c3bf40018eca201c02b81170f8a00b4068805104360ccc457877f01d211e400b80230fee1e740e1878b007e014c2258437095e00044a8882300be03ec40587e102921fb2067c7b5100e006408a877e80332024403801900ad031600e883a8033201c00c87650efe2024028821b002e03141998369022e1f1407488af0c0611e40688343004603ec3fb879d0fda070c1928151028e202c3f080c990460ebc18240c586d61f4a02ac35b00a9006640380190ec902661d287fc80331ed4193880900321dfc06287c5022e1e2c3e989570131031607b847680fb005c01f89810926014a02bc3a31001014602b876500a21dfc3fe807d01ba030623c87f680a31d9402b87b50ffa1dfc05080c1100204140f980510fee0cac06440c18eca1ff43bf805701421ed406080c50fee0cd40674105865a22cc4a687c50fa604144478808818b006424781a480fb120c3fb821f03f2190a02bc8070ffa048403e80570ffa201c19983a508fe202203ec8070efe1ff4110807d04a6190a02bc77f100e07cc02b80c50fed04961d38808824703dc08b87c482430ea440040e3823a2022028c77f0eca0cd40f98051019f1ed4087894d0fa501463bf80a1002e0144225844708820ae43c5894d0fa61ed43bf8981084a03dc04b880880af1ff43da8115064e1d9400b8221074a015c404844b0722033c1bd833108fd03760e58851040d035642287c48193087c41240c58f6a007c0c98115096a113c04c878a818307dc10f80bb86422092050c03f0f1501f6328877f0ffa0884403821f0fee0cd4050824500fa195a050c6490ca2093c3fe4099807e014204bc11d0f8902263b987a5021e1f1a03ec8f7071a0dcc35c40778f621df408787d080d30124309406782d206b202cc37d0bb9012642780a10136033402c88eb00ce01241fe81330142060404680691336067c05d884880d30284046829f0302227c191806500d20d5404584690dc9019e0508181013610bc0c487ec809302840c089210112019c024891502d6022c17380c8809306c403383f5016e065c09380dd0142026c490809701320a2c141808904fe060403e841f0092075403b808b03520f2c45f8123018a057c20781cb01c60bd427a8407067e0d3c45e407d87ea03740c680a1053e04a40d385a700fa022c034813c80cf02840c088c701422484145885704fe06340338129014206040d387170382028449b808b093e128410b82af05ca1c32033c0a10b8e1e5c35f40598142060446380a10302026c092812f00b219d436381b7030e066a02cc0a100ce04bc09281810136061c0608795036e20c405a87d50f0e01fc06a8755002a009401587730fca00fc0e1805908aa0484000412f824a028409786dd06961b1a097c0a102fa02840bb86ec824b0494050829f0302026c0c28675009202340458069113d04960c680a1025e049436e412f8142019c0bf8181025e022c17381a302ee1a3a0d1c09b124209fc044809708ce24b20c2c0a100ce0a7c09e417f8142060404d8187034505ae05083b5079a08240454129811a06f2064c0a1030209fc044822911350306050809b01990286475884f025219ac06081a702d604a405081b911720324344416b82520304335817f0822061421687ec82bf057c19782e9070a208420481d30639030642781290cd602840dd80c111721a2414988b0818304a433a81850cd6030433b819f02d609d40f340c1825219ac0dd868f02de02841978357035a1a2415182e701821f9a0ddc84f025219ac0dcc1290d1a04a40b785450142070424f84a1097a245c14e86890d0600a434282170cdd068e21487ec8253032c05040c98526079a060c1bb06bd028606680a1111203042ea81a3014103060508889036204a4050851d0a3e05bc26b88a5093e0ac423580c10bd603240f585e88253028444485c48143085411c81ef11d606dc05a816f0baa04a40cf8247033e06e425084bd116e17a424f846b016202842f5823505ba261c0454235910a01942348234848f10bc3f7423991d617cc0248235924622c42e1421591aa1712094c5d5030e173c09482b483df176424485f283d7238445b41e7909a09ec0b54125834e135c046812483a70fec10a41bf8642074a078c3f901e1069600c82688327088c14740d980360362062c193095101f617383cd018a01f444d4049836a02dc1fc80dd124225ec0f38921012e026413f897b05ce012449683b105b5012617380b703aa09641e6804905e9066e0cf87e2817b094405e4135876204d203bc0c706b1012644e804900ed05b61b8838a82c70ba444b415f878e25a2091c2dd117e12fc13240a787b2029c21140f1836a02dc0cd40c7873e06a41cc409f834a023c063408b813e022c07882e102be032c26a866881e3213c078408b81e2027c045812282bf032c34441238196213c34440bb893a128424884bd1152058c0af8817117a0d34091831f037d028643f81c0813f03c404f88eb0bd9027e078816d013e2314430409f814203c404f80bb019a02dc1fa816d03621aec0e082350946) (q (ReplayFast.packedGroup 6 0x22a00cc1c9001a00240d482f307e60b3c056809e801f003c2618126801f15f4024853e801b003418b8313061a0e24008835d001e15b42bd856f06aa0df42178810801f01241868011001a0c5c1c4853d0a660df4217800e80232594004400f86260c341ae827d1021003600482e5038a07241174009801a0124004801912a5003600480190a7e1494261853a8013049c00c80090022003c00680470a7e18241698047053214bc3a6883d09a214b425e8863126224ac285401986360062045c5170092142a040c08100d301a4045861312b2184c045819f0c2202442d6819d0c360a6c0d3861f016e0fe43c9808d0602134425e81d50c32235c144827f072605d44a58615069e082a048c08b0196212c2fb408b8c36022c046c24b04a2094c30c8617104e1852045c08b05360c0426c84a71102184a045c6130b5a032c23785f6805300a4043c087048a037432b40878df201243284029849600a4128806b80921932033c5490092149a032c29903fd017611e830680b30c2c0964019861a0062026c42f000100a6128824b0ae200a437a40478196011a025c20d054a0cea023c065011605ec24a808b02f6019402c804900ce178402581b5008e235c20f80b504fe0a2411d842f0bba0b9c09140478092177c02580b700ca019c2f0808b02f6016404982f705b2047412585db0b1a246c15085e5076a0b9c167892f1082011c078404b8092019403385e10532145c289808b02f6016416c85d1124e1794173804b017e047426885db097a0a840ed820304ce0e5c1da83b2809701242e885df0092019403385e1124e1794173811f01620a6428a85110116061c0bd82d9017e047412584cd099e176c48c891b09720a8418f8351076a0ee435e892f125a1dc40e5872f00ba084410e8227009601340484065811601242e582d910c2133c26884b9097a22a4083883f117a13e403283b5069e1b444ba806b05420f24367406b92ea092c42082a10d9a226c138821105ce072c112837d0da9016602c829b0116218426888a900d6021c43084d11152133c42d808b0092023428186c3124209fc05486d502f622fc36882e7055d02a602483e9120e184a035c049010e1b5a02cc08b0092172c2f381950ba2207c49080b504fe0a2402c861301520194035842d030e0b9c1398135113502a602480a90bbe08ec05e85dc81530b6412582ff099a02a4267405980920b642f283e900b204a411d88f50bbe18742664123931a24b208ec25306aa246202cc5e500b21774200825102c902fe17c81248117012416c811d017e2484145818301160fd405b81b10332046c211408b90c21344454842d0d2213e404540bf823a04bc14d804910c213440c484bd017e213434e40bf90c2133c23582d90162048c05f808b00ca0f344618136825f0b640248182823b04bc0c4811c825f2484145800108560d6408d8364823b0124309812f009217042e88299023904be21787ed02e20a1a095c3df0fd902461768090824b24e409241278a7601242bc41258bba049c2ed411d8bca0b5c1bf8145023a0aa409285dc8253094c1258125824a176a093c2fb0496049641385de824702c4159412188de17d208ec2d710da092c48e4107852a172a07ac1b303c1035633d80490bf503060b3862280b301642f2409982e60a1a000c7650ffa00044008125023a1f1407e80f480031ff43c58107101208dc04c832d0002012406086ff04a2038437a80d5000201243548765013203dc07d87b50fda11e44c7896f0fee202c420879d04c61bf2083c099068a21f41b78297111e209c18783a0820b026c0e640f583fa00b41a08481088613c43bf40a1814203d207fc785021e1e02076c0ed0e8503e600d81be81eb1fe43ad81fb0fe103b63a8810f0e95038e3e6810f0f59037602486fe81570a0c05540cf8e5607d438e40c98f5a1de408787cc81830cb4109820306c1026640380c10132038a005c7cb00161dda060c0c90efe1f1440380cf0eca0374076843f095a064c06040ed805a13c206ec1f306aa04aa067c0c90efe201c3da81150c0503263e288070eca03dc07e87b51002007404c8808818b1d443af81130e8502ee0a1873280330c640e480c7003102ce05989990f7102ce05980f701fe1e92059c74b01ea1d52050c0a10fe607f43ac40a183ee07e43ae40978166025c07c80fd0e95025e3d6875d01ee1efa02ac7fb0f5604543bb40518446177201ec7390e6a098c3904019838e0cf2000c00100321d9400e8801007a03f404b403d8002006400e88010eca014410d877f0142005c08e87c5005a1ff40fe8053092600f200ec3450341006600080550f6a006408e87c501f225ac40040198f6a014410d80190f8a00743e9877f021e031422383030f150156403877f0eca000408d87d302260104028821b002e015200ec11b0001006608e80018002200400c8051043611e43bf87f7132e028405d4001800200643b283371012014410d88af0efe03a423c80a1002e008c3fb879d038600743e980d306da033c3e28343005a037423e894f01f61fb44c7814710161f8419480c881bb034c0e18485095a10cc083882300be063440580ed0fc1033e00c8001066e0e6a00ec01900020cdc07480050efe1d94028821b022e20cc4b9878b0f8a0ba41fa840b041a263c0f987ed01f601f200cc0510f6a) (ReplayFast.packedGroup 6 0xcd400181e501e608b41158047022e0176004820d012d011e0098111001e03b40fe83ab012a032201ac7b7021e1dba013c71f0e5a043c3924003866a009c116800100d6000c0238009006a045c394805d087900d60238067001e109a001c06d05820b1c19a8027045a0004035806f080a003c06d8075008a01fc08b81f1006a000c0048159031602ca037c335004e08b4036822b0756021441a811100ee0e9c18480c880db0cd401381d901d101ae16282bf059a02aa033c047019e10f2013c33511ee0e344a6802706e6044435c806b010d0196203800080c70624031405d8e461c6407b872680b31d1c3c180f70f01015e33e80490bf9014632c80490e01011e023873f0879011e12c80c103c900de0508207002500c6023863a802700dc03c80370092004c14c80cb0b6600c418084d1097a105445e4031806200dc024864b08ba020a018c031006f004c31c82d909aa1a92018c0370026032c01840378092004c2d98181034e1054148403189860352009c6f300921922004c0090092004c3078059006201b42d540138026002402480370c0a0fe41354037836e00c400480490b5606040c4819a8063032c009c091001300dc00486af00f601640048051085e03d404586a88013181c01b80590992134425e84cf08d6133424880510062170433280af05b2019c02b869d03660024355825911720b9c34b808904b6023c0d584dd076a236c352826f02c2004c05180ef1251002602880570d3a181c01b80590992133c41584b9099a0a6433282d905d6019c12b88990d2e0024353808f04a213140f480650d520e7c120820f00b9019602c805100ae1a7403380090d4e094430384c9099e12e416c821100bb07b403440578c0e00dc02c84c9099a0d8c47c866480a300dc33286b100b100c601b81050cc9003e028803100d20324000842d021204440078049082901460348051104e01a408880310192032c1ab8059012201ba018c081006220da023c049008e1bfa018c347069201a40408001041a033c20184050e7e015c165818f040200c40284057819e10f410282a500a100e60638065014d00863b781130f6d005e11b8056800f07e410f8153130100163af8789000a020408b87c10236200c3d7877b007e03dc0a087fa800b1fec3af80050ef61e2423c87f50462087c0fc86a7009201f2002c75f0f121dec01f802b002e001c3ff833300421f3c08b811b08f222bc07487c110061fd4002802301a203ec1a181c30f321fa419c8147100a1f74194805f075e13f421c836709160b440864021800e1ffc19980330f8203ec3f4896f0f3200841308039100a098c23c87f48073054402e4021800e1ffc19980330f8203ec3f4896f0f32034c3bd80170f1200ac01f8479115e0ce43fa8133028e20140e187dd00be10c422d84ab00e200e410c40078f120d3c07e80b10f82045c3e784790672090c3fa88050f32098c010805f0fba051c003408982d205cc34b408586ea0e2a018c085014602941458289050a0a0c13f80310112081423c813f02b60234059869681130834042c0a5051220b40428089009205bc20a87e6811325e400787f8810b08fc216812a80f3012406a846f0c9101d616682c1058e0af40c8804480df092c354401380f2004a02cc6ad00921832028c18901320222021c0db021601d201ec0b50f8d00de04f86ac802b005401b825905860adc06081e5046602f200ac059002a02ec00a8093006e096405c4037806e010c12c80c103ca0b0c15b822f007a1cf4202838e8087016401bc73705860adc12c80c103ca08cc162803701d6103438e873501d6088c06e83bd0e7100de16182b704b203040f28233002a1c7412c80c103ca024c01b873501760de201bc2590182079402480930e6a02ec02840218386008407c80430955005600a825904be01bc042803680df097412c891e806f005406180be802b096406081e50266053c0a38151017e01a401b872b002a012439c8735007a1c7439887210e320ca4355804f00be1bc401c8138806f0cdc0748005058e0b144b98119032d005619b80e9002a096406081e501a61cd401e871d0e621c8438c81c30c8e182c020805f006e00e403740bf856e096406081e5058608cc05f40c188f2030206ec6fb0092194a060c2790502081205fc259007a02f61ce873706221c7205cc5e1009216da05ac7e902261dca058c7ff0ebe040c3f440ad81fe1d9a055c40302d9016619b802301d1001e07280e7000e0162046c049011a17e4237862c811b012406585af0c5a0a6c055830109b2129c04681c081570944129824b0c4e189441386288153052c0aa409f808e181a049c2790155024602481210c1901d6032835880d70944125806b00e9020e0078049010501d6128824b0de9004e03a8012811b05bc06085b08117092c3fe40838106195c12486488107094c1258644801300240af407f801202e2032c0090d25004e0048012804b01fc04180250d790066144827f0409004608d8080801f038437982490dfd00360318157026203a2004c00f001201242a08047024d0026004800d05ce14bc0e2801111720e0429583b502f2019409340118a5e0024045800c801f00340d481c5001e0124008856d02c615bc170824f039a00442b68355001a002445c81270aae2462007c00f003214ba045c24d0a86))) (q (ReplayFast.packedGroup 4 0x62401e402780060014014801f0042004c1bb802680531dd408987c8804f1f340898778803f000c00f401d83f2141c00b40138006004c076801d0e9e007e0198036803b004c3a880c501da1d0c0138753005e00743a48155029e00a200ec763075e000c3ac8329066e070c00f805f02760074131821b009e01cc47b845f0ec20db421d402f804e1d4c00980ed018a263c014c15d0ea9009e00980ed0006009c0a688af006d009e00980ed018a02a43a4875100061d643a1801d043e1d6a00ec0030eb21d8c02088230956114401b875b0e8e00bc02d8237003a1d82009c0130e8e00941ba8895022e1d3c01787190e36019408d876102321d5c423821b065a1d0c01f80030eb2007c10982bb0eb6011411b804300b6114c2248053009201440d7803100ad009600180368027001408d8761074a1d6a001c47900060046002801100260e9402a40138efa04543d8400388f20cd4033838d008e000c01281dd002602541aa80c8804b0cd4033838d0006096402e8065008e11e4013837111ee0c540f182a10002101444d80610406018c01280290221018e45c80cd016e018a033c05d008e000c19a81df01d2003a02ec04700060cd41c7838b03ae077c02e80e901d901760098479012a04440fe80c8808f000c19a894d03ae045c23c805c8007) (q (ReplayFast.packedGroup 3 0x5c3d98455065223fa003c0090016001c1ba800d0026000c002850501ee037c08b811b012e01643dd87c3108e00fc10d801d0f79001e006800b000a004c003810101ee038c4228034800f00340098005015a043c00187c9065614140038110801f23dc0078834801b004c002876b0006002c01b800901ee21143b7400b80220016002800b009a1014000400b80060014012820d115e1cfc19b801501ae006411e804b0002002c21681b303120032002c003006e001408c833301ae0004005c23d085a0c2401c4005800a007c0098003004200b4014801b004e0ccc0748023070e002c06c81f9096a111401d809b013a) (ReplayFast.packedGroup 2 0xd2000c00980050a0a002c00680070f521e04000803702220cb40078077043e07e401f802b046e005c22a845308b212bc2208449093607440e7803b00a6095419482088003002c1ba800d002600140038781007e000c3d48505006e1eac44a81f9043e046c00087b1080a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13445 : (runProg 6 (evenMask 217) (s13445,get4 s13445 0) p13445).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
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
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h56 h60 h64 h72 h78 h80 h87 h88 h91 h94 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u88 (R u87 (R u72 Z1230 72) 87) 88)
  have u84 := (R u88 (R u87 (R u72 Z1233 72) 87) 88)
  have u96 := (R u88 (R u87 (R u72 Z1235 72) 87) 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s13445 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1866,(R (R Z3182 u30 30) u64 64),(R Z5071 u78 78)⟩,⟨(R Z507 u78 78),(R u107 Z2232 107),Z3505,Z5279⟩,⟨Z1005,(R (R Z2460 u16 16) u64 64),Z3878,(R Z5773 u96 96)⟩,⟨(R u60 Z1432 60),(R u56 Z2750 56),Z4596,(R (R (R Z7073 u30 30) u71 71) u94 94)⟩⟩,⟨⟨(R u1 Z44 1),Z1959,Z3261,(R Z5116 u78 78)⟩,⟨(R Z590 u16 16),(R u107 Z2270 107),Z3616,(R (R Z5368 u84 84) u112 112)⟩,⟨(R u27 Z1257 27),(R u49 Z2525 49),Z4116,(R (R Z6198 u30 30) u94 94)⟩,⟨Z1575,(R Z2834 u120 120),Z4691,(R (R Z7414 u30 30) u94 94)⟩⟩,⟨⟨(R u1 Z200 1),(R Z2048 u71 71),Z3353,(R (R Z5155 u78 78) u96 96)⟩,⟨(R (R Z695 u16 16) u30 30),(R u109 Z2321 109),Z3710,(R Z5508 u86 86)⟩,⟨Z1323,(R u49 Z2579 49),(R Z4216 u96 96),(R (R Z6669 u64 64) u104 104)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R u60 Z2962 60),(R (R Z4942 u84 84) u96 96),(R (R Z7535 u30 30) u94 94)⟩⟩,⟨⟨(R u65 Z437 65),Z2155,Z3432,(R Z5195 u84 84)⟩,⟨Z906,(R u45 Z2338 45),Z3823,(R (R Z5712 u96 96) u112 112)⟩,⟨(R (R u27 Z1384 27) u59 59),(R (R Z2677 u84 84) u120 120),Z4528,(R (R (R Z6853 u30 30) u68 68) u94 94)⟩,⟨Z1778,(R (R u60 (R Z3074 u59 59) 60) u64 64),(R Z5015 u96 96),(R (R (R Z7704 u30 30) u64 64) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z7795 u30 30) u64 64) u94 94),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1887 u68 68),(R Z3206 u94 94),(R (R Z5079 u78 78) u84 84)⟩,⟨Z512,(R u107 Z2239 107),Z3555,(R Z5298 u112 112)⟩,⟨(R u87 Z1082 87),(R u113 Z2507 113),Z3885,(R Z5802 u112 112)⟩,⟨(R (R (R (R Z1464 u84 84) u91 91) u96 96) u124 124),(R Z2781 u120 120),Z4624,(R (R (R Z7141 u30 30) u71 71) u94 94)⟩⟩,⟨⟨(R (R Z87 u68 68) u70 70),Z1967,(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z5120 u78 78)⟩,⟨(R u80 Z610 80),(R u45 Z2301 45),Z3620,(R (R Z5375 u84 84) u96 96)⟩,⟨(R Z1301 u91 91),(R u49 Z2530 49),(R (R Z4132 u78 78) u86 86),(R (R Z6368 u30 30) u94 94)⟩,⟨Z1582,(R u56 Z2852 56),Z4732,(R (R Z7454 u30 30) u94 94)⟩⟩,⟨⟨(R (R Z244 u70 70) u71 71),(R u56 Z2055 56),Z3373,(R (R Z5160 u78 78) u112 112)⟩,⟨(R Z776 u71 71),(R u109 Z2325 109),Z3733,Z5606⟩,⟨Z1337,(R u113 Z2604 113),(R (R Z4274 u84 84) u96 96),(R (R (R Z6755 u30 30) u68 68) u94 94)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z2989,Z4980,(R (R Z7598 u30 30) u94 94)⟩⟩,⟨⟨Z472,Z2201,Z3439,(R Z5202 u84 84)⟩,⟨(R (R Z932 u84 84) u86 86),(R u109 Z2363 109),Z3854,Z5741⟩,⟨(R u60 (R u27 Z1417 27) 60),(R u49 Z2682 49),Z4545,(R (R (R Z6908 u30 30) u70 70) u94 94)⟩,⟨Z1784,(R u45 Z3108 45),(R Z5024 u112 112),(R (R Z7737 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7845 u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u45 Z1892 45),Z3211,(R (R Z5091 u78 78) u86 86)⟩,⟨(R u43 (R u27 Z532 27) 43),(R u43 Z2243 43),Z3572,(R (R (R Z5317 u84 84) u86 86) u96 96)⟩,⟨Z1102,(R u113 Z2512 113),(R Z4081 u96 96),(R Z5855 u112 112)⟩,⟨Z1509,(R (R Z2786 u86 86) u120 120),Z4648,(R (R Z7218 u30 30) u94 94)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1992 u70 70) u104 104),Z3317,(R (R Z5138 u78 78) u96 96)⟩,⟨(R u45 Z628 45),(R u45 Z2311 45),Z3637,(R (R Z5381 u84 84) u96 96)⟩,⟨(R Z1306 u91 91),(R u113 Z2551 113),(R Z4156 u78 78),(R (R Z6498 u30 30) u94 94)⟩,⟨(R u87 Z1612 87),(R u113 Z2928 113),(R (R Z4911 u78 78) u96 96),(R (R Z7458 u30 30) u94 94)⟩⟩,⟨⟨(R Z268 u8 8),(R u56 Z2063 56),Z3382,(R (R Z5167 u78 78) u112 112)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2329,Z3760,(R Z5611 u96 96)⟩,⟨Z1348,(R u60 (R u56 Z2633 56) 60),(R Z4344 u86 86),(R (R (R Z6809 u30 30) u68 68) u94 94)⟩,⟨Z1754,(R Z2994 u124 124),(R Z5002 u96 96),(R (R Z7602 u30 30) u94 94)⟩⟩,⟨⟨Z483,Z2205,Z3462,(R Z5220 u86 86)⟩,⟨(R Z959 u23 23),(R u45 (R u43 Z2395 43) 45),Z3861,(R Z5755 u96 96)⟩,⟨(R u27 Z1421 27),(R u113 Z2712 113),(R Z4562 u96 96),(R (R (R Z6962 u30 30) u70 70) u94 94)⟩,⟨(R u107 Z1819 107),(R u45 Z3125 45),Z5046,(R (R (R Z7776 u30 30) u94 94) u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1939,Z3238,(R (R Z5095 u78 78) u86 86)⟩,⟨(R u107 Z556 107),(R u60 (R u43 Z2248 43) 60),Z3595,(R (R Z5347 u84 84) u112 112)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R u113 Z2518 113),Z4088,(R (R (R Z5994 u30 30) u68 68) u94 94)⟩,⟨(R Z1516 u94 94),(R u87 Z2828 87),Z4672,(R (R Z7261 u30 30) u94 94)⟩⟩,⟨⟨Z161,Z2017,Z3325,(R (R Z5148 u78 78) u96 96)⟩,⟨(R u109 Z663 109),(R u109 Z2315 109),Z3672,(R (R (R Z5468 u86 86) u96 96) u112 112)⟩,⟨Z1315,(R u113 Z2556 113),(R Z4168 u78 78),(R (R Z6594 u30 30) u94 94)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R u60 Z2950 60),(R Z4921 u84 84),(R (R Z7522 u30 30) u94 94)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R u109 (R u107 Z2129 107) 109),Z3390,(R Z5177 u78 78)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u45 Z2333 45),Z3764,(R Z5638 u112 112)⟩,⟨(R Z1358 u94 94),(R u56 Z2647 56),Z4436,(R (R (R Z6849 u30 30) u68 68) u94 94)⟩,⟨Z1770,(R u107 Z3037 107),Z5011,(R Z7696 u64 64)⟩⟩,⟨⟨Z500,(R u107 Z2226 107),Z3491,Z5266⟩,⟨Z993,(R Z2456 u64 64),Z3868,(R (R Z5763 u96 96) u112 112)⟩,⟨(R u60 Z1426 60),Z2731,(R (R Z4572 u96 96) u112 112),(R (R (R Z7004 u30 30) u70 70) u94 94)⟩,⟨Z1850,(R u109 Z3147 109),(R Z5060 u78 78),(R (R (R Z7782 u30 30) u94 94) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7791 u30 30) u94 94),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1877,Z3186,(R (R (R Z5073 u78 78) u84 84) u86 86)⟩,⟨(R Z508 u78 78),(R u107 Z2234 107),Z3517,(R Z5280 u112 112)⟩,⟨Z1009,(R u49 Z2495 49),Z3880,(R (R Z5774 u96 96) u112 112)⟩,⟨(R u60 Z1433 60),Z2754,Z4600,(R (R (R Z7086 u30 30) u71 71) u94 94)⟩⟩,⟨⟨(R u65 Z69 65),Z1962,Z3262,(R (R Z5117 u78 78) u96 96)⟩,⟨(R u80 Z592 80),(R u107 Z2272 107),Z3617,(R Z5371 u84 84)⟩,⟨(R u27 Z1267 27),(R u49 Z2526 49),Z4120,(R (R Z6314 u30 30) u94 94)⟩,⟨Z1576,(R u56 Z2841 56),Z4692,(R Z7443 u64 64)⟩⟩,⟨⟨(R u1 Z206 1),Z2051,Z3357,(R Z5157 u78 78)⟩,⟨(R (R Z697 u16 16) u30 30),(R u109 Z2322 109),Z3713,(R Z5598 u96 96)⟩,⟨Z1327,(R u49 Z2588 49),Z4228,(R (R (R (R Z6722 u30 30) u68 68) u70 70) u94 94)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z2965,(R (R Z4947 u84 84) u112 112),(R (R Z7536 u30 30) u94 94)⟩⟩,⟨⟨(R u65 Z440 65),Z2175,Z3433,(R Z5197 u84 84)⟩,⟨Z929,(R u45 Z2339 45),Z3829,(R Z5715 u96 96)⟩,⟨(R (R u27 Z1385 27) u59 59),(R (R (R Z2679 u84 84) u120 120) u124 124),Z4529,(R (R (R Z6854 u30 30) u68 68) u94 94)⟩,⟨Z1780,(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R Z5016 u96 96) u112 112),(R (R Z7733 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1888 u68 68) u104 104),(R Z3207 u94 94),(R (R Z5082 u78 78) u84 84)⟩,⟨(R u43 Z519 43),(R u107 Z2240 107),Z3560,Z5301⟩,⟨(R u87 Z1083 87),(R u113 Z2508 113),(R Z4052 u78 78),(R Z5823 u112 112)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R Z2782 u86 86) u120 120),Z4626,(R (R (R (R Z7144 u30 30) u64 64) u71 71) u94 94)⟩⟩,⟨⟨(R u1 Z89 1),Z1975,(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z5121 u78 78)⟩,⟨(R Z615 u68 68),(R u45 Z2306 45),Z3632,(R (R Z5376 u84 84) u96 96)⟩,⟨(R Z1302 u91 91),(R u49 Z2532 49),(R Z4140 u78 78),(R (R Z6414 u30 30) u94 94)⟩,⟨(R u27 Z1584 27),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z4905 u78 78) u84 84),(R (R (R Z7455 u30 30) u94 94) u104 104)⟩⟩,⟨⟨Z256,(R u56 Z2057 56),Z3375,(R Z5164 u78 78)⟩,⟨(R u80 (R u72 Z808 72) 80),(R u109 Z2326 109),Z3756,(R Z5608 u96 96)⟩,⟨Z1341,(R u113 Z2605 113),(R (R Z4276 u84 84) u96 96),(R (R (R Z6784 u30 30) u68 68) u94 94)⟩,⟨Z1731,Z2990,(R Z4981 u96 96),(R (R (R Z7599 u30 30) u94 94) u104 104)⟩⟩,⟨⟨Z475,Z2202,Z3452,(R (R Z5203 u84 84) u112 112)⟩,⟨(R Z933 u84 84),(R u45 (R u43 Z2383 43) 45),Z3858,(R Z5745 u112 112)⟩,⟨(R u27 Z1418 27),(R u49 Z2688 49),Z4547,(R (R (R Z6937 u30 30) u70 70) u94 94)⟩,⟨(R u43 Z1789 43),(R u45 Z3113 45),(R Z5031 u112 112),(R (R Z7739 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7848 u64 64),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u109 Z1918 109),(R (R Z3232 u59 59) u64 64),(R (R (R Z5092 u78 78) u86 86) u96 96)⟩,⟨(R u107 Z545 107),(R u60 (R u43 Z2245 43) 60),Z3575,(R (R (R Z5322 u84 84) u86 86) u112 112)⟩,⟨Z1105,(R u113 Z2513 113),(R Z4082 u96 96),(R Z5856 u112 112)⟩,⟨(R Z1513 u94 94),Z2787,Z4652,(R Z7247 u64 64)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1994 u70 70),Z3319,(R Z5142 u78 78)⟩,⟨(R u45 Z634 45),(R u45 Z2312 45),Z3639,(R (R Z5403 u84 84) u112 112)⟩,⟨Z1307,(R u113 Z2552 113),(R Z4160 u78 78),(R (R Z6534 u30 30) u94 94)⟩,⟨(R u87 Z1613 87),Z2942,(R Z4912 u78 78),(R (R Z7459 u30 30) u94 94)⟩⟩,⟨⟨(R Z269 u8 8),(R u56 Z2066 56),Z3384,(R Z5170 u78 78)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u45 Z2330 45),Z3761,(R (R Z5612 u96 96) u112 112)⟩,⟨Z1353,(R u60 (R u56 Z2639 56) 60),(R Z4348 u86 86),(R (R (R Z6830 u30 30) u68 68) u94 94)⟩,⟨Z1755,(R Z2995 u124 124),Z5006,(R (R (R Z7604 u30 30) u64 64) u94 94)⟩⟩,⟨⟨Z484,Z2206,Z3465,Z5236⟩,⟨(R (R Z986 u84 84) u91 91),(R u109 (R u107 Z2419 107) 109),Z3863,(R (R Z5756 u96 96) u112 112)⟩,⟨(R u60 (R u27 Z1422 27) 60),(R u113 Z2713 113),(R Z4564 u96 96),(R (R (R Z6992 u30 30) u70 70) u94 94)⟩,⟨Z1837,(R u109 Z3134 109),(R Z5050 u112 112),(R (R Z7777 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1943,Z3241,(R (R (R Z5097 u78 78) u86 86) u112 112)⟩,⟨Z565,(R u43 Z2249 43),Z3613,(R Z5350 u84 84)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R u113 Z2520 113),Z4096,(R (R (R Z5996 u30 30) u68 68) u94 94)⟩,⟨Z1518,Z2830,(R Z4674 u112 112),(R (R Z7263 u30 30) u94 94)⟩⟩,⟨⟨(R Z163 u8 8),(R (R Z2044 u71 71) u104 104),Z3328,(R (R Z5150 u78 78) u96 96)⟩,⟨(R u109 Z664 109),(R u109 Z2316 109),Z3680,(R (R Z5494 u86 86) u112 112)⟩,⟨Z1317,(R u113 Z2557 113),(R (R Z4172 u78 78) u112 112),(R (R (R Z6597 u30 30) u64 64) u94 94)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R u60 Z2957 60),Z4926,(R (R Z7532 u30 30) u94 94)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R u109 (R u107 Z2139 107) 109),Z3412,(R (R Z5178 u78 78) u112 112)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u45 Z2335 45),Z3765,(R Z5645 u112 112)⟩,⟨(R Z1359 u94 94),(R u60 Z2648 60),Z4444,(R (R (R (R Z6850 u30 30) u68 68) u94 94) u104 104)⟩,⟨Z1771,(R u107 Z3042 107),(R Z5012 u96 96),(R (R Z7697 u30 30) u94 94)⟩⟩,⟨⟨Z501,(R u107 Z2228 107),Z3498,(R Z5268 u96 96)⟩,⟨Z997,(R Z2457 u16 16),Z3874,(R Z5766 u96 96)⟩,⟨(R u60 Z1428 60),Z2734,(R Z4584 u96 96),(R (R (R Z7005 u30 30) u70 70) u94 94)⟩,⟨Z1853,(R u109 Z3151 109),(R Z5064 u78 78),(R (R (R Z7783 u30 30) u94 94) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7792 u30 30) u94 94),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1885 u68 68) u104 104),Z3195,(R (R Z5077 u78 78) u84 84)⟩,⟨(R Z510 u78 78),(R u107 Z2237 107),Z3519,(R Z5287 u112 112)⟩,⟨(R Z1065 u23 23),(R u49 Z2505 49),Z3881,(R Z5777 u96 96)⟩,⟨(R (R (R (R Z1461 u84 84) u91 91) u96 96) u124 124),Z2768,(R Z4604 u112 112),(R (R (R Z7098 u30 30) u71 71) u94 94)⟩⟩,⟨⟨(R u65 Z70 65),Z1964,Z3263,(R Z5118 u78 78)⟩,⟨(R u80 Z597 80),(R u107 Z2277 107),Z3618,(R (R Z5373 u84 84) u96 96)⟩,⟨Z1279,(R u49 Z2528 49),(R Z4124 u78 78),(R (R Z6316 u30 30) u94 94)⟩,⟨(R u27 Z1578 27),(R u56 Z2843 56),(R Z4704 u112 112),(R (R Z7444 u30 30) u94 94)⟩⟩,⟨⟨(R u65 Z237 65),(R u56 Z2052 56),Z3359,(R Z5158 u78 78)⟩,⟨Z724,(R u109 Z2323 109),Z3716,Z5602⟩,⟨(R Z1330 u30 30),(R u113 Z2602 113),(R Z4234 u112 112),(R (R Z6724 u68 68) u70 70)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z2971,(R (R Z4961 u86 86) u112 112),(R (R (R Z7538 u30 30) u64 64) u94 94)⟩⟩,⟨⟨Z459,Z2177,Z3434,(R (R Z5198 u84 84) u96 96)⟩,⟨(R (R Z930 u84 84) u86 86),(R u109 Z2360 109),Z3830,(R Z5720 u112 112)⟩,⟨(R u27 Z1414 27),(R (R (R Z2680 u84 84) u120 120) u124 124),Z4531,(R (R (R (R Z6855 u30 30) u64 64) u68 68) u94 94)⟩,⟨Z1781,(R (R u60 (R Z3077 u59 59) 60) u64 64),(R Z5019 u96 96),(R (R Z7734 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7818 u104 104),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1889 u68 68) u104 104),(R Z3209 u94 94),(R (R (R Z5083 u78 78) u84 84) u112 112)⟩,⟨(R u43 (R u27 Z522 27) 43),(R u107 Z2241 107),Z3564,(R Z5305 u112 112)⟩,⟨(R Z1093 u86 86),(R u113 Z2509 113),(R Z4064 u86 86),(R Z5831 u112 112)⟩,⟨Z1466,(R (R Z2783 u86 86) u120 120),Z4628,(R (R Z7193 u30 30) u94 94)⟩⟩,⟨⟨(R u1 Z91 1),Z1986,(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R Z5122 u78 78) u112 112)⟩,⟨Z618,(R u45 Z2307 45),Z3633,(R (R (R Z5377 u84 84) u96 96) u112 112)⟩,⟨(R Z1304 u91 91),(R u113 Z2549 113),(R Z4148 u78 78),(R (R Z6416 u30 30) u94 94)⟩,⟨(R u27 Z1585 27),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z4906 u78 78) u86 86),(R (R Z7456 u30 30) u94 94)⟩⟩,⟨⟨Z265,Z2060,Z3378,(R Z5165 u78 78)⟩,⟨(R (R (R u80 (R Z826 u78 78) 80) u96 96) u112 112),(R u109 Z2327 109),Z3758,(R Z5609 u96 96)⟩,⟨Z1342,(R u113 Z2617 113),(R Z4284 u84 84),(R Z6786 u68 68)⟩,⟨Z1742,Z2991,Z4985,(R (R Z7600 u30 30) u94 94)⟩⟩,⟨⟨Z478,Z2203,Z3454,(R Z5206 u84 84)⟩,⟨(R Z934 u86 86),(R u45 (R u43 Z2393 43) 45),Z3859,(R Z5746 u112 112)⟩,⟨(R u27 Z1419 27),(R u49 Z2694 49),(R Z4556 u96 96),(R Z6939 u70 70)⟩,⟨(R u43 Z1802 43),(R u45 Z3115 45),(R Z5042 u112 112),(R (R (R Z7740 u30 30) u64 64) u94 94)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7852 u64 64),Z35,Z35⟩,(R u109 Z1924 109),(R (R Z3234 u59 59) u64 64),(R (R Z5093 u78 78) u86 86)⟩,⟨(R u107 Z547 107),(R u43 Z2246 43),Z3578,(R Z5341 u84 84)⟩,⟨Z1114,(R u113 Z2515 113),(R Z4083 u96 96),Z5862⟩,⟨(R Z1514 u94 94),(R u56 Z2795 56),(R Z4656 u112 112),(R (R Z7248 u30 30) u94 94)⟩⟩,⟨⟨(R (R Z139 u68 68) u71 71),(R (R Z1995 u70 70) u104 104),Z3321,(R (R Z5143 u78 78) u112 112)⟩,⟨(R u109 Z657 109),(R u109 Z2313 109),Z3641,(R (R Z5410 u84 84) u112 112)⟩,⟨Z1309,(R u113 Z2554 113),(R Z4164 u78 78),(R (R Z6574 u30 30) u94 94)⟩,⟨Z1614,Z2946,(R Z4913 u78 78),(R (R (R Z7460 u30 30) u64 64) u94 94)⟩⟩,⟨⟨Z272,(R Z2071 u8 8),Z3385,(R Z5172 u78 78)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u45 Z2331 45),Z3762,(R Z5615 u96 96)⟩,⟨(R Z1355 u94 94),(R u60 (R u56 Z2645 56) 60),(R (R Z4352 u86 86) u112 112),(R (R (R Z6839 u30 30) u68 68) u94 94)⟩,⟨Z1756,(R Z2996 u124 124),(R Z5007 u112 112),(R (R Z7688 u30 30) u94 94)⟩⟩,⟨⟨Z489,(R u43 Z2214 43),Z3467,(R Z5242 u112 112)⟩,⟨Z991,(R u109 (R u107 Z2420 107) 109),Z3864,(R Z5761 u96 96)⟩,⟨(R u60 (R u27 Z1423 27) 60),(R u113 Z2714 113),(R Z4566 u96 96),(R (R (R Z7002 u30 30) u70 70) u94 94)⟩,⟨Z1847,(R u109 Z3141 109),(R (R Z5057 u78 78) u84 84),(R (R Z7778 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1955,Z3258,(R (R Z5100 u78 78) u86 86)⟩,⟨Z579,(R u60 (R u43 Z2250 43) 60),Z3614,(R (R Z5363 u84 84) u96 96)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R u113 Z2521 113),(R Z4102 u112 112),(R (R (R Z6066 u30 30) u70 70) u94 94)⟩,⟨Z1572,(R u87 Z2831 87),(R Z4676 u112 112),(R (R (R Z7264 u30 30) u64 64) u94 94)⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z2046 u71 71) u104 104),Z3339,(R (R Z5151 u78 78) u96 96)⟩,⟨(R (R Z692 u16 16) u30 30),(R u109 Z2317 109),Z3696,(R (R Z5501 u86 86) u112 112)⟩,⟨Z1321,(R u113 Z2558 113),(R Z4184 u78 78),(R (R (R Z6598 u30 30) u64 64) u94 94)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R u60 Z2958 60),Z4931,(R (R (R Z7533 u30 30) u94 94) u104 104)⟩⟩,⟨⟨Z406,(R u109 (R u107 Z2140 107) 109),Z3417,(R Z5181 u78 78)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u45 Z2336 45),Z3773,(R Z5646 u112 112)⟩,⟨(R u27 Z1362 27),(R (R Z2675 u120 120) u124 124),(R Z4452 u112 112),(R (R (R Z6851 u30 30) u68 68) u94 94)⟩,⟨Z1772,(R (R Z3047 u91 91) u124 124),(R Z5013 u96 96),(R (R Z7701 u30 30) u94 94)⟩⟩,⟨⟨Z505,(R u107 Z2229 107),Z3500,(R Z5270 u96 96)⟩,⟨Z999,(R (R Z2458 u16 16) u64 64),Z3875,(R Z5768 u96 96)⟩,⟨(R u60 Z1429 60),(R u56 Z2748 56),(R Z4588 u96 96),(R (R (R Z7006 u30 30) u70 70) u94 94)⟩,⟨Z1856,Z3158,(R Z5066 u78 78),(R (R (R (R Z7786 u30 30) u64 64) u94 94) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1886 u68 68) u104 104),Z3198,(R (R (R Z5078 u78 78) u84 84) u96 96)⟩,⟨(R Z511 u78 78),(R u107 Z2238 107),Z3524,Z5292⟩,⟨(R Z1068 u23 23),(R u113 Z2506 113),Z3882,(R Z5778 u96 96)⟩,⟨(R (R (R Z1462 u91 91) u96 96) u124 124),Z2777,Z4616,(R (R (R Z7128 u30 30) u71 71) u94 94)⟩⟩,⟨⟨(R u65 Z71 65),Z1965,(R (R (R Z3311 u112 112) u120 120) u124 124),(R Z5119 u78 78)⟩,⟨(R u80 Z603 80),(R u45 Z2300 45),Z3619,(R (R Z5374 u84 84) u96 96)⟩,⟨Z1287,(R u49 Z2529 49),(R (R Z4126 u78 78) u84 84),(R (R Z6366 u30 30) u94 94)⟩,⟨(R u27 Z1579 27),(R u56 Z2846 56),(R Z4708 u112 112),(R Z7452 u64 64)⟩⟩,⟨⟨(R u65 Z239 65),Z2054,Z3372,(R Z5159 u78 78)⟩,⟨(R Z747 u16 16),(R u109 Z2324 109),Z3722,(R Z5603 u112 112)⟩,⟨Z1335,(R u113 Z2603 113),(R Z4236 u112 112),(R (R (R (R Z6739 u30 30) u68 68) u71 71) u94 94)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z2979,(R Z4964 u86 86),(R (R Z7588 u30 30) u94 94)⟩⟩,⟨⟨Z471,Z2178,Z3437,(R Z5200 u84 84)⟩,⟨(R (R Z931 u84 84) u86 86),(R u109 Z2361 109),Z3842,(R Z5738 u112 112)⟩,⟨(R u27 Z1416 27),Z2681,(R Z4536 u112 112),(R (R (R (R Z6892 u30 30) u70 70) u71 71) u94 94)⟩,⟨Z1782,Z3105,(R Z5020 u96 96),(R (R Z7736 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7836 u64 64) u104 104),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1890,(R Z3210 u94 94),(R (R Z5087 u78 78) u84 84)⟩,⟨(R u43 (R u27 Z531 27) 43),Z2242,Z3569,(R Z5306 u112 112)⟩,⟨Z1101,(R u113 Z2511 113),Z4072,(R Z5838 u112 112)⟩,⟨(R Z1489 u30 30),(R (R Z2784 u86 86) u120 120),(R Z4632 u112 112),(R Z7201 u64 64)⟩⟩,⟨⟨(R u1 Z100 1),(R (R Z1991 u70 70) u104 104),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R Z5125 u78 78)⟩,⟨(R u45 Z622 45),(R u45 Z2309 45),Z3635,(R (R Z5380 u84 84) u96 96)⟩,⟨Z1305,(R u113 Z2550 113),(R (R Z4152 u78 78) u96 96),Z6493⟩,⟨(R u27 Z1591 27),(R u49 Z2902 49),(R Z4908 u78 78),(R (R Z7457 u30 30) u94 94)⟩⟩,⟨⟨Z267,(R u56 Z2061 56),Z3380,(R Z5166 u78 78)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u109 Z2328 109),Z3759,(R Z5610 u96 96)⟩,⟨Z1347,Z2628,(R Z4288 u84 84),(R (R (R Z6797 u30 30) u68 68) u94 94)⟩,⟨Z1753,(R Z2993 u124 124),(R Z4986 u112 112),(R (R Z7601 u30 30) u94 94)⟩⟩,⟨⟨Z481,Z2204,Z3460,(R (R Z5217 u86 86) u112 112)⟩,⟨Z936,(R u45 (R u43 Z2394 43) 45),Z3860,(R Z5754 u96 96)⟩,⟨(R u60 (R u27 Z1420 27) 60),(R u113 Z2708 113),(R Z4560 u96 96),(R (R (R Z6950 u30 30) u70 70) u94 94)⟩,⟨(R u107 Z1815 107),(R u45 Z3121 45),Z5045,(R (R (R Z7775 u30 30) u64 64) u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u109 Z1925 109),(R (R Z3236 u59 59) u64 64),(R (R Z5094 u78 78) u86 86)⟩,⟨(R u107 Z551 107),(R u43 Z2247 43),Z3591,(R (R Z5342 u84 84) u96 96)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R u113 Z2516 113),(R Z4084 u96 96),(R Z5868 u112 112)⟩,⟨(R Z1515 u94 94),Z2827,Z4668,(R Z7256 u64 64)⟩⟩,⟨⟨Z151,Z2006,Z3322,(R Z5146 u78 78)⟩,⟨(R u109 Z660 109),(R u109 Z2314 109),Z3654,(R Z5462 u86 86)⟩,⟨Z1310,(R u113 Z2555 113),(R Z4166 u78 78),(R (R Z6586 u30 30) u94 94)⟩,⟨(R u87 Z1618 87),(R u60 Z2947 60),(R Z4915 u78 78),(R (R Z7492 u30 30) u94 94)⟩⟩,⟨⟨(R Z273 u8 8),(R u45 (R u43 Z2103 43) 45),Z3388,(R (R Z5173 u78 78) u112 112)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 Z2332 45),Z3763,(R Z5616 u96 96)⟩,⟨(R Z1356 u94 94),(R u60 (R u56 Z2646 56) 60),(R Z4432 u96 96),(R (R (R Z6848 u30 30) u68 68) u94 94)⟩,⟨Z1768,(R Z2998 u124 124),Z5010,Z7689⟩⟩,⟨⟨Z495,(R (R u43 Z2225 43) u59 59),Z3488,(R Z5263 u112 112)⟩,⟨Z992,(R u109 (R u107 Z2421 107) 109),Z3866,(R Z5762 u96 96)⟩,⟨Z1425,(R u113 Z2726 113),(R Z4568 u96 96),(R (R (R (R Z7003 u30 30) u70 70) u94 94) u104 104)⟩,⟨Z1849,(R u109 Z3143 109),(R (R Z5058 u78 78) u86 86),(R (R (R Z7781 u30 30) u64 64) u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1956,Z3260,(R (R Z5101 u78 78) u86 86)⟩,⟨(R Z588 u16 16),(R u60 (R u43 Z2252 43) 60),Z3615,(R Z5367 u84 84)⟩,⟨(R u27 Z1255 27),(R u49 Z2524 49),(R Z4104 u112 112),(R (R (R Z6068 u30 30) u70 70) u94 94)⟩,⟨(R u27 Z1573 27),(R u87 Z2833 87),Z4689,(R (R Z7402 u30 30) u94 94)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z2047 u71 71) u104 104),Z3352,(R (R (R Z5152 u78 78) u96 96) u112 112)⟩,⟨(R (R Z694 u16 16) u30 30),(R u109 Z2320 109),Z3708,(R (R Z5502 u86 86) u112 112)⟩,⟨Z1322,Z2574,(R Z4188 u78 78),(R (R (R Z6600 u30 30) u64 64) u94 94)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R u60 Z2959 60),(R Z4939 u84 84),(R (R Z7534 u30 30) u94 94)⟩⟩,⟨⟨(R u1 Z414 1),(R u109 (R u107 Z2141 107) 109),Z3420,(R Z5182 u78 78)⟩,⟨Z896,(R u45 Z2337 45),Z3774,(R Z5711 u96 96)⟩,⟨(R (R u27 Z1383 27) u59 59),(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z4516 u96 96),(R (R (R Z6852 u30 30) u68 68) u94 94)⟩,⟨Z1775,(R u60 Z3067 60),(R Z5014 u96 96),(R (R Z7703 u30 30) u94 94)⟩⟩,⟨⟨(R Z506 u78 78),(R u107 Z2230 107),Z3501,(R Z5271 u96 96)⟩,⟨Z1003,(R (R Z2459 u16 16) u64 64),Z3876,(R (R Z5769 u96 96) u112 112)⟩,⟨(R u60 Z1431 60),(R u56 Z2749 56),Z4592,(R (R (R (R Z7008 u30 30) u64 64) u70 70) u94 94)⟩,⟨Z1858,(R (R Z3181 u30 30) u64 64),(R Z5067 u78 78),(R (R Z7787 u30 30) u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13445 ok13445)
