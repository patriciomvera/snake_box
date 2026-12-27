import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s43257 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3211543) (lf 747675606019375118) (lf 286731)) (node (lf 57727112224777) (lf 963886874261880867) (lf 57727112224777) (lf 57727112224777)) (node (lf 7047094345) (lf 7379472340983537303592) (lf 7047094345) (lf 7047094345)) (node (lf 23757406242) (lf 1125988427059118094) (lf 23757406242) (lf 23757406242))) (node (node (lf 9887797112474236461066) (lf 3227973) (lf 945846087204503572) (lf 9887797112474236461066)) (node (lf 3288719377) (lf 8043618164838932889616) (lf 3288719377) (lf 3288719377)) (node (lf 999913480378728590) (lf 9372026949020989390894) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 138553767592108) (lf 882796797234806822) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 29139004497941) (lf 3178869) (lf 1126027458379579414) (lf 29139004497941)) (node (lf 3825639465) (lf 9372080980121890029592) (lf 3825639465) (lf 3825639465)) (node (lf 48934106587159) (lf 8043744296414825070664) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204444672231) (lf 8559919828922833928200) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 52228882882575) (lf 1116978477548199964) (lf 9076743951245441122378) (lf 52228882882575)) (node (lf 12819226783) (lf 8855392004271011168284) (lf 12819226783) (lf 12819226783)) (node (lf 6241820749) (lf 1157516372826439688) (lf 6241820749) (lf 6241820749)) (node (lf 14020102025499227422780) (lf 7231763265011608305676) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 9597689991) (lf 3440925) (lf 1125977980355657742) (lf 9597689991)) (node (lf 101716168319113) (lf 1144046259834699888) (lf 101716168319113) (lf 101716168319113)) (node (lf 50033081294923) (lf 8043618178033072422952) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443547813) (lf 141301337702420) (lf 16443547813) (lf 16443547813))) (node (node (lf 25839664226315) (lf 3293515) (lf 1107993268392067092) (lf 25839664226315)) (node (lf 16174686377) (lf 6420169582758764707864) (lf 16174686377) (lf 16174686377)) (node (lf 16174948559) (lf 9371909858729212428340) (lf 16174948559) (lf 16174948559)) (node (lf 7584161841) (lf 945863679390810145) (lf 7584161841) (lf 7584161841))) (node (node (lf 1253401) (lf 3539321) (lf 7748542328248197529636) (lf 1253401)) (node (lf 9150418326558640242840) (lf 9371657643955939688476) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1777753) (lf 9150548944137946316878) (lf 1777753) (lf 1777753)) (node (lf 9372058511608756486326) (lf 882780298318872584) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 303139) (lf 981891931754414110) (lf 303139) (lf 303139)) (node (lf 1564857) (lf 6862963501421172195358) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 1157503178955145228) (lf 1826911) (lf 1826911)) (node (lf 1153061708849987774) (lf 1125976880844013580) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 110512261111943) (lf 3326247) (lf 7748515294555805351950) (lf 110512261111943)) (node (lf 1417261) (lf 8855121781696298680336) (lf 1417261) (lf 1417261)) (node (lf 113263389532354) (lf 9298122875837170237480) (lf 113263389532354) (lf 113263389532354)) (node (lf 132506789404873) (lf 91270269943830) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113810124972175) (lf 3490139) (lf 747687700647411734) (lf 113810124972175)) (node (lf 133053390700690) (lf 8043492068447412797464) (lf 133053390700690) (lf 133053390700690)) (node (lf 120410819158163) (lf 9150666024534118629430) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727597867093) (lf 1098989367538040865) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6107144203) (lf 3506559) (lf 7748515307749944885286) (lf 6107144203)) (node (lf 4094074909) (lf 7822230220953321111580) (lf 4094074909) (lf 4094074909)) (node (lf 14564368537) (lf 9371927891819419615318) (lf 14564368537) (lf 14564368537)) (node (lf 9445854497302006923448) (lf 7748371176069194350600) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 125905692565637) (lf 1080959575597105187) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663171) (lf 7600896314765679738910) (lf 1663171) (lf 1663171)) (node (lf 14967038111) (lf 1098955282677243916) (lf 14967038111) (lf 14967038111)) (node (lf 3260675) (lf 9076536751577721241612) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7379454317793767399556) (lf 3359031) (lf 9224416950041839468558) (lf 7379454317793767399556)) (node (lf 11879686309) (lf 7600770206279531741200) (lf 11879686309) (lf 11879686309)) (node (lf 13758980237) (lf 8043618181331607306286) (lf 13758980237) (lf 13758980237)) (node (lf 1007723) (lf 747687708901818404) (lf 1007723) (lf 1007723))) (node (node (lf 44533509398537) (lf 3211625) (lf 945863679390810134) (lf 44533509398537)) (node (lf 65425170161703) (lf 7822320290746845429784) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327135043605) (lf 8043744288718243676218) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618382004) (lf 1099005863232700520) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 51129237020685) (lf 927825091356811288) (lf 9224480013630762303526) (lf 51129237020685)) (node (lf 4228341807) (lf 9150422815860589019164) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139091) (lf 88520082333708) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204713140467) (lf 9002920909869565952008) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 127004935774343) (lf 954865381221548067) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412670172896167502018) (lf 9150512888952648220702) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1827037) (lf 1157515273717448718) (lf 1827037) (lf 1827037)) (node (lf 3178765) (lf 8560199054298754662412) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3375385) (lf 1044913185855012878) (lf 1597573)) (node (lf 89464347826477860678582280) (lf 1144030862041055267) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107132035269) (lf 8043564134837543878696) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990887) (lf 90170758299668) (lf 1990887) (lf 1990887))) (node (node (lf 95118293082253) (lf 3162439) (lf 1125990074983677972) (lf 95118293082253)) (node (lf 7583703085) (lf 7896107262643771342864) (lf 7583703085) (lf 7583703085)) (node (lf 122059683872910) (lf 9371765743541136310324) (lf 122059683872910) (lf 122059683872910)) (node (lf 8523751503) (lf 945847192018108454) (lf 8523751503) (lf 8523751503))) (node (node (lf 1243022086335823893) (lf 3162487) (lf 7453232293481722200100) (lf 1243022086335823893)) (node (lf 8120639529) (lf 6641539521041959993372) (lf 8120639529) (lf 8120639529)) (node (lf 5839151127) (lf 9371909869724328706120) (lf 5839151127) (lf 5839151127)) (node (lf 136905775308983) (lf 639585915353808904) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 122058542678175) (lf 774706000279396382) (lf 9076897073632771997770) (lf 122058542678175)) (node (lf 516153) (lf 8043744272225569259548) (lf 516153) (lf 516153)) (node (lf 6241755165) (lf 909815644542287880) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345000124) (lf 9002650696090946486284) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1122313) (lf 3440927) (lf 7748371179367729233934) (lf 1122313)) (node (lf 6789194545579406164104) (lf 1144052856904466556) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 50032947060747) (lf 7896107275837910876200) (lf 50032947060747) (lf 50032947060747)) (node (lf 16577781927) (lf 141302814277652) (lf 16577781927) (lf 16577781927))) (node (node (lf 43433863553039) (lf 3490125) (lf 1098989367538040852) (lf 43433863553039)) (node (lf 16308953269) (lf 7600761203478323494936) (lf 16308953269) (lf 16308953269)) (node (lf 14027432081) (lf 9372080995515052818484) (lf 14027432081) (lf 14027432081)) (node (lf 1153054011328954544) (lf 1044942876494856260) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 84628054252200188107210772) (lf 3244411) (lf 9224281854147646013476) (lf 84628054252200188107210772)) (node (lf 1548475) (lf 8043537106642709839900) (lf 1548475) (lf 1548475)) (node (lf 5973385289) (lf 9298140911126400680014) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445950812216) (lf 1098953083653881864) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10773132750418941878306) (lf 1144001175226703902) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1548473) (lf 7379481342685233922078) (lf 1548473) (lf 1548473)) (node (lf 6376087583) (lf 141296639590412) (lf 6376087583) (lf 6376087583)) (node (lf 1056889) (lf 909804095509020684) (lf 1056889) (lf 1056889)))) (node (node (node (lf 92919001325701) (lf 3506473) (lf 9224254820455253835790) (lf 92919001325701)) (node (lf 1351112876580175884) (lf 6198808649475800924176) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 42336231399437) (lf 9150666016837537234984) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835899561) (lf 141300800765974) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113811198697607) (lf 3440993) (lf 1044925280483049494) (lf 113811198697607)) (node (lf 11363716799950966136868) (lf 9371657641756916432920) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8929188018558074372242) (lf 8043681238323460374586) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1675405039931916340) (lf 1126010968322555978) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 6107389983) (lf 684626310546522128) (lf 8560199068592405823526) (lf 6107389983)) (node (lf 8389107741) (lf 6863008536317934354460) (lf 8389107741) (lf 8389107741)) (node (lf 9150562459341049888920) (lf 9372062999808240975958) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 69827377979483) (lf 9224110701968642834440) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1026919682362613892) (lf 981883680853491747) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1459212463857270853) (lf 8855274911780210950174) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778333) (lf 1107974028415385612) (lf 778333) (lf 778333)) (node (lf 3326211) (lf 7748380185467472363532) (lf 3326211) (lf 3326211)))) (node (node (node (lf 122891) (lf 3359035) (lf 90162369576980) (lf 122891)) (node (lf 1433647) (lf 9150296708473952649232) (lf 1433647) (lf 1433647)) (node (lf 13758931085) (lf 9371846805035894243374) (lf 13758931085) (lf 13758931085)) (node (lf 16175112365) (lf 909817295487451172) (lf 16175112365) (lf 16175112365))) (node (node (lf 82209907429036952849072136) (lf 3244399) (lf 1126007667169984534) (lf 82209907429036952849072136)) (node (lf 11437512784544570728486) (lf 9371846792941266337816) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 134704738771155) (lf 8855419042361449857082) (lf 134704738771155) (lf 134704738771155)) (node (lf 2023543) (lf 1157560360539963508) (lf 2023543) (lf 2023543))) (node (node (lf 120957017759884) (lf 1134990677302861848) (lf 9076707919149887209540) (lf 120957017759884)) (node (lf 4228309023) (lf 7822320292945868685340) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356811) (lf 137449759055994) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578660539) (lf 9002956938666584981512) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 819750800968704134) (lf 1135009369000722467) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8412670172895966150788) (lf 8043735266125826129950) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1826977) (lf 882794047180668942) (lf 1826977) (lf 1826977)) (node (lf 3375377) (lf 8560235083095773691916) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 106662426886276) (lf 3490073) (lf 738668406630432782) (lf 106662426886276)) (node (lf 92919941079177) (lf 1117010363385823267) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035209) (lf 9371729708147047514152) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908965) (lf 107756703195156) (lf 1908965) (lf 1908965))) (node (node (lf 774704907479523460) (lf 3293511) (lf 1044926379994693652) (lf 774704907479523460)) (node (lf 11879702701) (lf 8043708236831480463376) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 9371864822732938641460) (lf 5436448841) (lf 5436448841)) (node (lf 8523702319) (lf 1157559255793827878) (lf 8523702319) (lf 8523702319))) (node (node (lf 30238650343447) (lf 3309943) (lf 9076545771971115532324) (lf 30238650343447)) (node (lf 12416639129) (lf 7526983236581629083676) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415315) (lf 9372026963314640552008) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310323383) (lf 7748272096877392019464) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 270367) (lf 878304192522305566) (lf 9076843034835289964626) (lf 270367)) (node (lf 499745) (lf 9371927859933582409756) (lf 499745) (lf 499745)) (node (lf 16980353243) (lf 1044923633363648520) (lf 16980353243) (lf 16980353243)) (node (lf 8523833407) (lf 738667307118788620) (lf 8523833407) (lf 8523833407)))) (node (node (node (lf 40134926082057) (lf 3260709) (lf 9224110705267177717774) (lf 40134926082057)) (node (lf 8560118009301034123400) (lf 6346364587667236257808) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 58829979607051) (lf 9371846801737359360040) (lf 58829979607051) (lf 58829979607051)) (node (lf 66528037642281) (lf 135247849332756) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9961448981879765196810) (lf 3227987) (lf 1108000964973576212) (lf 9961448981879765196810)) (node (lf 12550856851) (lf 6198817661073102192664) (lf 12550856851) (lf 12550856851)) (node (lf 1728595) (lf 9371846809433940754486) (lf 1728595) (lf 1728595)) (node (lf 2007283) (lf 1107993271278157892) (lf 2007283) (lf 2007283))) (node (node (lf 101165808427144) (lf 3391869) (lf 9224317882944665042980) (lf 101165808427144)) (node (lf 16845889723) (lf 9297933718055750565916) (lf 16845889723) (lf 16845889723)) (node (lf 5973286937) (lf 9372062995410194464846) (lf 5973286937) (lf 5973286937)) (node (lf 136905775554777) (lf 909801896485765128) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1315079681447600162) (lf 1144006672784883747) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1515697) (lf 7379508364282998194206) (lf 1515697) (lf 1515697)) (node (lf 8523604047) (lf 882794047046451212) (lf 8523604047) (lf 8523604047)) (node (lf 2105593) (lf 1107962482066112524) (lf 2105593) (lf 2105593)))) (node (node (node (lf 110511187435657) (lf 3457325) (lf 9076707889463073259534) (lf 110511187435657)) (node (lf 1450157) (lf 8043483056850111528976) (lf 1450157) (lf 1450157)) (node (lf 114912724082885) (lf 9372080988917983051816) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789159081) (lf 141302814277654) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 927837190414786694) (lf 3539297) (lf 882796790993436694) (lf 927837190414786694)) (node (lf 12685058213) (lf 7379508360984463310872) (lf 12685058213) (lf 12685058213)) (node (lf 48933972369477) (lf 7896134307331279798330) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028053) (lf 1157552661676752978) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1270064576834273290) (lf 783705503086960656) (lf 8560235097389424853030) (lf 1270064576834273290)) (node (lf 16980091067) (lf 8043600157037493141532) (lf 16980091067) (lf 16980091067)) (node (lf 6376087635) (lf 9372026973210245202010) (lf 6376087635) (lf 6376087635)) (node (lf 68727731871803) (lf 9002758780282980319240) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10846928735012546469922) (lf 918834384642424867) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 117111747322053) (lf 7600959365160463040542) (lf 117111747322053) (lf 117111747322053)) (node (lf 761937) (lf 1157562552583929868) (lf 761937) (lf 761937)) (node (lf 3482023) (lf 9224119711366920847372) (lf 3482023) (lf 3482023)))) (node (node (node (lf 15944059559947) (lf 3408193) (lf 115454224023572) (lf 15944059559947)) (node (lf 11879702671) (lf 7600842263873569800208) (lf 11879702671) (lf 11879702671)) (node (lf 5302214671) (lf 9150512897748741242926) (lf 5302214671) (lf 5302214671)) (node (lf 16980418765) (lf 1044925284308811812) (lf 16980418765) (lf 16980418765))) (node (node (lf 97316511015049) (lf 3342703) (lf 1107996566926999574) (lf 97316511015049)) (node (lf 16577454263) (lf 7896161310237346398232) (lf 16577454263) (lf 16577454263)) (node (lf 134705007206597) (lf 9150666026733141884986) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975031351) (lf 1126035157578367094) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1302559) (lf 819740897712562204) (lf 9076743947946906239044) (lf 1302559)) (node (lf 8523341855) (lf 9371846795140289593372) (lf 8523341855) (lf 8523341855)) (node (lf 1126021967399051474) (lf 725157614459142152) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1135045111048782010) (lf 9224416946743304585224) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1035927981531652230) (lf 981896874993221667) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 21878128712) (lf 9371909846634584522782) (lf 21878128712) (lf 21878128712)) (node (lf 1810593) (lf 945844441963970574) (lf 1810593) (lf 1810593)) (node (lf 3490065) (lf 9003056020057410568204) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 11074117765) (lf 3244315) (lf 945833992576483342) (lf 11074117765)) (node (lf 101716168335497) (lf 1135026961187029027) (lf 101716168335497) (lf 101716168335497)) (node (lf 1044953874296242312) (lf 8855256902879259574312) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2007269) (lf 111061479538708) (lf 2007269) (lf 2007269))) (node (node (lf 918828892453707908) (lf 3490121) (lf 909834881834975252) (lf 918828892453707908)) (node (lf 11879686313) (lf 9372026932528314974224) (lf 11879686313) (lf 11879686313)) (node (lf 5436416017) (lf 9150539922645040398388) (lf 5436416017) (lf 5436416017)) (node (lf 1648379043382935598) (lf 1157562554328760358) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 1252030385236410391) (lf 3424633) (lf 8560172045895129923620) (lf 1252030385236410391)) (node (lf 16711622837) (lf 8043492070646436053020) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568621101266) (lf 9372062994310682837068) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9372063017957968363702) (lf 9224011622776840503304) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1319071) (lf 927848736225869854) (lf 9224480056511715786868) (lf 1319071)) (node (lf 401441) (lf 9372080982320913285148) (lf 401441) (lf 401441)) (node (lf 14832803997) (lf 1107974028146950152) (lf 14832803997) (lf 14832803997)) (node (lf 1153061709118619870) (lf 945832893064839180) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 92918464454791) (lf 3211559) (lf 8560036925811680657422) (lf 92918464454791)) (node (lf 12483674284) (lf 7600743184681767469072) (lf 12483674284) (lf 12483674284)) (node (lf 12175328519691929477130) (lf 9371873823335123632168) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 1621361844068098088) (lf 141304022384660) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 87420906365063) (lf 3391829) (lf 1126027458379579412) (lf 87420906365063)) (node (lf 102266796671122) (lf 7379409281792660979736) (lf 102266796671122) (lf 102266796671122)) (node (lf 185823505580115) (lf 9371900852629469298742) (lf 185823505580115) (lf 185823505580115)) (node (lf 16846315731) (lf 945866983227408458) (lf 16846315731) (lf 16846315731))) (node (node (lf 972878685320454280) (lf 3506557) (lf 9076897052742051069988) (lf 972878685320454280)) (node (lf 4094124077) (lf 7600842270470639566876) (lf 4094124077) (lf 4094124077)) (node (lf 16711885015) (lf 9372081013107238862932) (lf 16711885015) (lf 16711885015)) (node (lf 136905641107641) (lf 1125974681820774408) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 99517145063557) (lf 981879282806915107) (lf 99517145063557) (lf 99517145063557)) (node (lf 2105521) (lf 7896026205547059920926) (lf 2105521) (lf 2105521)) (node (lf 17114587355) (lf 945832896219463692) (lf 17114587355) (lf 17114587355)) (node (lf 3195139) (lf 7453223273088327909388) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7379382255801213173892) (lf 3440943) (lf 9076743918260092289038) (lf 7379382255801213173892)) (node (lf 12684992653) (lf 6641539514444890226704) (lf 12684992653) (lf 12684992653)) (node (lf 13758980293) (lf 7600869301964008489006) (lf 13758980293) (lf 13758980293)) (node (lf 8855486620552901755048) (lf 141303753916438) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9346855575561) (lf 3260771) (lf 1098969576328445974) (lf 9346855575561)) (node (lf 1098981675520925860) (lf 7379517368183718068248) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327135158341) (lf 7896161328929044070458) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664330421) (lf 1108000967859552338) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 4093878293) (lf 1143993478645309456) (lf 9003056034351061729318) (lf 4093878293)) (node (lf 12684992669) (lf 7600896313666168111132) (lf 12684992669) (lf 12684992669)) (node (lf 8255135827) (lf 9372063014101892137072) (lf 8255135827) (lf 8255135827)) (node (lf 67627146502203) (lf 9076680864566774104072) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 100617059377319) (lf 1116992771199516707) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907571875973) (lf 8043699237328807100446) (lf 125907571875973) (lf 125907571875973)) (node (lf 729121) (lf 141296773808142) (lf 729121) (lf 729121)) (node (lf 3178761) (lf 9002893890470824935436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 42333143965709) (lf 3522881) (lf 137447140933652) (lf 42333143965709)) (node (lf 855780697969049742) (lf 7379517363785671557136) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6375989263) (lf 8855401021365870575662) (lf 6375989263) (lf 6375989263)) (node (lf 138554573095116) (lf 1107975679092113444) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 7674638256168252850316) (lf 3457393) (lf 1108000964973576214) (lf 7674638256168252850316)) (node (lf 3825655861) (lf 8043744270026546003992) (lf 3825655861) (lf 3825655861)) (node (lf 1098997070630109380) (lf 8855365006862502707272) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1684415537855774774) (lf 6051162634893771505672) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 4228112399) (lf 954848888546943004) (lf 9224471022924181962820) (lf 4228112399)) (node (lf 17114325179) (lf 7822347314543632957468) (lf 17114325179) (lf 17114325179)) (node (lf 6241869909) (lf 88519813021704) (lf 6241869909) (lf 6241869909)) (node (lf 68727732084797) (lf 639588114242846732) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 22542605918217) (lf 981897974504865827) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436416069) (lf 9371927861033094037534) (lf 5436416069) (lf 5436416069)) (node (lf 2105553) (lf 1098966829294845966) (lf 2105553) (lf 2105553)) (node (lf 3227925) (lf 9224470992137856385036) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 17314365450) (lf 3277079) (lf 882783596853755918) (lf 17314365450)) (node (lf 89462576903014139050622984) (lf 981901273039798307) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 7047028745) (lf 7379481348182792060968) (lf 7047028745) (lf 7047028745)) (node (lf 1892581) (lf 1157562552718147598) (lf 1892581) (lf 1892581))) (node (node (lf 9887797121270329483274) (lf 3260741) (lf 1044925280483049492) (lf 9887797121270329483274)) (node (lf 7583703087) (lf 7527172381168909221904) (lf 7583703087) (lf 7583703087)) (node (lf 114363102478478) (lf 9372062977818008420398) (lf 114363102478478) (lf 114363102478478)) (node (lf 8523751531) (lf 1157532867514368038) (lf 8523751531) (lf 8523751531))) (node (node (lf 46731190542357) (lf 3277173) (lf 1108019656671526934) (lf 46731190542357)) (node (lf 3825639449) (lf 6198817663272125448220) (lf 3825639449) (lf 3825639449)) (node (lf 6376054867) (lf 8855401035659521736776) (lf 6376054867) (lf 6376054867)) (node (lf 140204444672215) (lf 9002641686692668473352) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 86441664369572614550765582) (lf 1134992876326117404) (lf 9224317903835385970762) (lf 86441664369572614550765582)) (node (lf 17114325167) (lf 9150539909450900865052) (lf 17114325167) (lf 17114325167)) (node (lf 8389369941) (lf 882794046778015752) (lf 8389369941) (lf 8389369941)) (node (lf 14020102025498824769596) (lf 7453124193896525578252) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 11208302727) (lf 3473693) (lf 6125057700878335901710) (lf 11208302727)) (node (lf 128105521160357) (lf 1135043453861691427) (lf 128105521160357) (lf 128105521160357)) (node (lf 58829174317131) (lf 8855274917277769089064) (lf 58829174317131) (lf 58829174317131)) (node (lf 15369543845) (lf 127550328414228) (lf 15369543845) (lf 15369543845))) (node (node (lf 43431850270731) (lf 3342667) (lf 1126007667169984532) (lf 43431850270731)) (node (lf 16174686353) (lf 6862891440528599253016) (lf 16174686353) (lf 16174686353)) (node (lf 14027448465) (lf 8855419039062914973748) (lf 14027448465) (lf 14027448465)) (node (lf 13577380161131920359472) (lf 945863684692525124) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 13745439023113) (lf 3187075) (lf 8560199067492894195748) (lf 13745439023113)) (node (lf 1531963) (lf 6641584557038233780252) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 9298122896727891165262) (lf 5973401685) (lf 5973401685)) (node (lf 2039929) (lf 909801896485748744) (lf 2039929) (lf 2039929))) (node (node (lf 319523) (lf 1080950779503992862) (lf 319523) (lf 319523)) (node (lf 1564849) (lf 7527046288075924013086) (lf 1564849) (lf 1564849)) (node (lf 6376087639) (lf 88520081440780) (lf 6376087639) (lf 6376087639)) (node (lf 2105473) (lf 738667307118805004) (lf 2105473) (lf 2105473)))) (node (node (node (lf 84122371432581) (lf 3375401) (lf 8560172033800502018062) (lf 84122371432581)) (node (lf 11068316686594672459788) (lf 9150269686876188377104) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 119860459299010) (lf 9371909852132142661672) (lf 119860459299010) (lf 119860459299010)) (node (lf 132506789404841) (lf 141298384551958) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 113811198713999) (lf 3318163) (lf 882795691481792534) (lf 113811198713999)) (node (lf 1482805) (lf 8855148807692109463576) (lf 1482805) (lf 1482805)) (node (lf 133605361377491) (lf 9372026953419035902006) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867061) (lf 1098989370558283850) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6107389981) (lf 3539327) (lf 9002893904764476096550) (lf 6107389981)) (node (lf 8389107765) (lf 8043591149838238384156) (lf 8389107765) (lf 8389107765)) (node (lf 16711885001) (lf 9150666042126304673878) (lf 16711885001) (lf 16711885001)) (node (lf 9445854496202495295672) (lf 8560027915313891016712) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 810742502202318980) (lf 1144009971319816227) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1728707) (lf 7822257243650597011486) (lf 1728707) (lf 1728707)) (node (lf 17114587343) (lf 1098966829160628236) (lf 17114587343) (lf 17114587343)) (node (lf 3285391) (lf 9224110704167666089996) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1006739467) (lf 3408183) (lf 9076897040647423164430) (lf 1006739467)) (node (lf 103915460010125) (lf 7822131135164449013776) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432133) (lf 7600959373956556062766) (lf 14027432133) (lf 14027432133)) (node (lf 876619) (lf 747687706754334756) (lf 876619) (lf 876619))) (node (node (lf 82208726765350394861289480) (lf 3309929) (lf 1044942872669356054) (lf 82208726765350394861289480)) (node (lf 65425170161687) (lf 7896107267041817853976) (lf 65425170161687) (lf 65425170161687)) (node (lf 102762974726248130400632852) (lf 8855401027962940342330) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9150688575524852891828) (lf 1157559260223012968) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 51131384569877) (lf 954846689523687448) (lf 7748542345840383574084) (lf 51131384569877)) (node (lf 4228341791) (lf 9297996768450533867548) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139083) (lf 10805583892) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204713140443) (lf 9076707886164538376200) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 100617059360903) (lf 981886979388424227) (lf 100617059360903) (lf 100617059360903)) (node (lf 7822338331541218279556) (lf 9298086841542593069086) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1827033) (lf 747686058359308302) (lf 1827033) (lf 1827033)) (node (lf 3244301) (lf 9002920912068589207564) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3408153) (lf 1098956382188765198) (lf 1204359)) (node (lf 89464347826477860678565896) (lf 981902372551442467) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912455598217) (lf 8855220874082240544808) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892547) (lf 141298250317844) (lf 1892547) (lf 1892547))) (node (node (lf 112710479126669) (lf 3211591) (lf 882796790993436692) (lf 112710479126669)) (node (lf 3288670225) (lf 8043681215233716191248) (lf 3288670225) (lf 3288670225)) (node (lf 5436465229) (lf 8043618184630142189620) (lf 5436465229) (lf 5436465229)) (node (lf 8523751471) (lf 1157540564095877158) (lf 8523751471) (lf 8523751471))) (node (node (lf 1243039678521868309) (lf 3211639) (lf 7748380198661611896868) (lf 1243039678521868309)) (node (lf 8120639513) (lf 6715326497336932417564) (lf 8120639513) (lf 8120639513)) (node (lf 65426781003799) (lf 8855419050058031251528) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310421719) (lf 6051171642093026263048) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 999903581619609742) (lf 783713199668355102) (lf 9224471026222716846154) (lf 999903581619609742)) (node (lf 516145) (lf 8855419025868775440412) (lf 516145) (lf 516145)) (node (lf 8389369885) (lf 909801900177178632) (lf 8389369885) (lf 8389369885)) (node (lf 2089087) (lf 9076437672385918910476) (lf 2089087) (lf 2089087)))) (node (node (node (lf 22541666230281) (lf 3490079) (lf 8560027918612425900046) (lf 22541666230281)) (node (lf 8560118009301034123428) (lf 5756068777307456864272) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 58829040082955) (lf 8043681228427855724584) (lf 58829040082955) (lf 58829040082955)) (node (lf 135255501365414) (lf 134148203487252) (lf 135255501365414) (lf 135255501365414))) (node (node (lf 25840603750411) (lf 3539277) (lf 1107996566926999572) (lf 25840603750411)) (node (lf 12550840467) (lf 7895909108658213191704) (lf 12550840467) (lf 12550840467)) (node (lf 16174948553) (lf 8043618185729653817398) (lf 16174948553) (lf 16174948553)) (node (lf 16577896691) (lf 1157552660737228868) (lf 16577896691) (lf 16577896691))) (node (node (lf 84628054252200188107210760) (lf 3277179) (lf 8560235096289913225252) (lf 84628054252200188107210760)) (node (lf 16845873339) (lf 6862963500321660567580) (lf 16845873339) (lf 16845873339)) (node (lf 8120901717) (lf 9371927887421373104206) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445145505848) (lf 1107960283042840584) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10773132750418941878306) (lf 927833887449874467) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1548465) (lf 7600842271570151194654) (lf 1548465) (lf 1548465)) (node (lf 6376054863) (lf 738678858970333196) (lf 6376054863) (lf 6376054863)) (node (lf 1056881) (lf 945832893064855564) (lf 1056881) (lf 1056881)))) (node (node (node (lf 110511187370117) (lf 3522857) (lf 7748542316153569624078) (lf 110511187370117)) (node (lf 11068316686594672459788) (lf 6862891436130552741904) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 100344237589254090412032012) (lf 9298239969427482083368) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108474212521) (lf 115459526115350) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113811198828687) (lf 3473761) (lf 1098968476816801814) (lf 113811198828687)) (node (lf 93091568025198314593222676) (lf 6641584554839210524696) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8929206032956583854226) (lf 8855337977568157040698) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1675407238955171892) (lf 1157562556744679498) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 6107389963) (lf 702640709056036880) (lf 9002920926362240368678) (lf 6107389963)) (node (lf 12685107381) (lf 7379517370382741323804) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 9372081014206750490710) (lf 1794139) (lf 1794139)) (node (lf 69827377979451) (lf 7231871349203642138632) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1026919682631049348) (lf 1116991671687872547) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 178125984563269) (lf 9150422816960100646942) (lf 178125984563269) (lf 178125984563269)) (node (lf 778329) (lf 1107962482805096460) (lf 778329) (lf 778329)) (node (lf 3350935) (lf 8560036924712169029644) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5033287691) (lf 3391803) (lf 91262015422484) (lf 5033287691)) (node (lf 3154436111) (lf 7379454313390888255504) (lf 3154436111) (lf 3154436111)) (node (lf 8117504253868195217548) (lf 7896134300734210031662) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980517069) (lf 1157536165915082788) (lf 16980517069) (lf 16980517069))) (node (node (lf 82209907429036952849055752) (lf 3260783) (lf 945866977925742614) (lf 82209907429036952849055752)) (node (lf 12416639143) (lf 7822338305145354944536) (lf 12416639143) (lf 12416639143)) (node (lf 121510330785989) (lf 9150566947541339553850) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827109511255) (lf 1126034055449444385) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 120958896832669) (lf 1143997876691820568) (lf 9224281871739832057924) (lf 120958896832669)) (node (lf 8523341879) (lf 7896107269240841109532) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855819) (lf 630578716837249032) (lf 138003407855819) (lf 138003407855819)) (node (lf 1144052860663513306) (lf 9076743914961557405704) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1035927981531660455) (lf 1144016568389681187) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 5839118409) (lf 8855392005370522796062) (lf 5839118409) (lf 5839118409)) (node (lf 1810649) (lf 1157532865903755278) (lf 1810649) (lf 1810649)) (node (lf 3408145) (lf 9002956940865608237068) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 9463472261) (lf 3522841) (lf 747675606019391502) (lf 9463472261)) (node (lf 128104447402149) (lf 1144031961552699427) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044953874766045380) (lf 7379508369780556333096) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16443580645) (lf 107762944606228) (lf 16443580645) (lf 16443580645))) (node (node (lf 918820095555379332) (lf 3342663) (lf 1098969576328445972) (lf 918820095555379332)) (node (lf 11879702697) (lf 8855364976076177129488) (lf 11879702697) (lf 11879702697)) (node (lf 7583965261) (lf 7822347327737772490804) (lf 7583965261) (lf 7583965261)) (node (lf 7181295663) (lf 1107976778603741222) (lf 7181295663) (lf 7181295663))) (node (node (lf 47830836387863) (lf 3342711) (lf 9224119724561060380708) (lf 47830836387863)) (node (lf 16711622839) (lf 7600770212876601507868) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068499) (lf 9372062992111659581512) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204310192311) (lf 8559928836122088685576) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 270365) (lf 900806791724818462) (lf 9224416987425234813010) (lf 270365)) (node (lf 466993) (lf 9298239962830412316700) (lf 466993) (lf 466993)) (node (lf 14832853149) (lf 1157552656710696968) (lf 14832853149) (lf 14832853149)) (node (lf 8523800671) (lf 747674506507747340) (lf 8523800671) (lf 8523800671)))) (node (node (node (lf 1188989886728896521) (lf 3309861) (lf 7231871352502177021966) (lf 1188989886728896521)) (node (lf 8560118009301034107016) (lf 6641512492847125954576) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12175328519692063703115) (lf 7896134297435675148328) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 62129453998121) (lf 135250735710228) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9961593097067841052682) (lf 3277139) (lf 1126015363751493652) (lf 9961593097067841052682)) (node (lf 16308986039) (lf 6346391613663047041048) (lf 16308986039) (lf 16308986039)) (node (lf 50033618231379) (lf 7896134305132256542774) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846348531) (lf 1157560357318737988) (lf 16846348531) (lf 16846348531))) (node (node (lf 118757994471560) (lf 3416479) (lf 9003056033251550101540) (lf 118757994471560)) (node (lf 2056379) (lf 9371720694350722990108) (lf 2056379) (lf 2056379)) (node (lf 8120901657) (lf 9372081009808703979598) (lf 8120901657) (lf 8120901657)) (node (lf 136905775554745) (lf 945830694041600008) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 99517413531813) (lf 927836086473162787) (lf 99517413531813) (lf 99517413531813)) (node (lf 1515681) (lf 7822230222052832739358) (lf 1515681) (lf 1515681)) (node (lf 8523603999) (lf 909815644810723340) (lf 8523603999) (lf 8523603999)) (node (lf 2105585) (lf 1125976880844029964) (lf 2105585) (lf 2105585)))) (node (node (node (lf 110512261177481) (lf 3506477) (lf 9224281842053018107918) (lf 110512261177481)) (node (lf 12684992677) (lf 9371648630159615164432) (lf 12684992677) (lf 12684992677)) (node (lf 14027432139) (lf 8043618180232095678508) (lf 14027432139) (lf 14027432139)) (node (lf 136904835670185) (lf 134151224066070) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 927837191354318991) (lf 3162467) (lf 909818389160312854) (lf 927837191354318991)) (node (lf 16443220149) (lf 7822230218754297856024) (lf 16443220149) (lf 16443220149)) (node (lf 64327403610195) (lf 8043708259921224646714) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104933028021) (lf 1098993765584617505) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1270064576834289674) (lf 927820693310300176) (lf 9002956955159259398182) (lf 1270064576834289674)) (node (lf 12685058221) (lf 9371765730346996776988) (lf 12685058221) (lf 12685058221)) (node (lf 8255168603) (lf 9372063002007264231514) (lf 8255168603) (lf 8255168603)) (node (lf 69827243630683) (lf 9224119709167897591816) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1324083581899038754) (lf 954863182198259747) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 125907840344261) (lf 8043681222930297585694) (lf 125907840344261) (lf 125907840344261)) (node (lf 761889) (lf 88520215658510) (lf 761889) (lf 761889)) (node (lf 3514795) (lf 7453367388276404027404) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42332338626571) (lf 3440961) (lf 127550328324116) (lf 42332338626571)) (node (lf 12819226791) (lf 8043564121643404345360) (lf 12819226791) (lf 12819226791)) (node (lf 5302214671) (lf 9298086850338686091310) (lf 5302214671) (lf 5302214671)) (node (lf 16980418733) (lf 1157552658589745188) (lf 16980418733) (lf 16980418733))) (node (node (lf 114908697059465) (lf 3375473) (lf 1126010965704917014) (lf 114908697059465)) (node (lf 16577388711) (lf 8043735262827291246616) (lf 16577388711) (lf 16577388711)) (node (lf 9003002018649834406084) (lf 9372026955618059157562) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1684415537923154006) (lf 1157562559697469558) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 2080563215) (lf 878304192388087836) (lf 9224317900536851087428) (lf 2080563215)) (node (lf 12819325111) (lf 7822338307344378200092) (lf 12819325111) (lf 12819325111)) (node (lf 1126021967399051466) (lf 1157503178686709768) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 1144052310303523002) (lf 9076897037348888281096) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1384489) (lf 1144026463994478627) (lf 1384489) (lf 1384489)) (node (lf 21878194248) (lf 8855419026968287068190) (lf 21878194248) (lf 21878194248)) (node (lf 1777873) (lf 1157540562485264398) (lf 1777873) (lf 1777873)) (node (lf 3522833) (lf 9076842996352382992396) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 13221601413) (lf 3277083) (lf 1044913185855029262) (lf 13221601413)) (node (lf 128104447402121) (lf 1144034160575987747) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044953874766045320) (lf 9150404808059149271080) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1876165) (lf 111059332055060) (lf 1876165) (lf 1876165))) (node (node (lf 7527046286980976582788) (lf 3539273) (lf 945863679390810132) (lf 7527046286980976582788)) (node (lf 11879686289) (lf 9372080975723843518480) (lf 11879686289) (lf 11879686289)) (node (lf 7583965201) (lf 9298113875234985246772) (lf 7583965201) (lf 7583965201)) (node (lf 1648386740366983214) (lf 909834881834975265) (lf 1648386740366983214) (lf 1648386740366983214))) (node (node (lf 1252047977422454807) (lf 3449251) (lf 9002893903664964468772) (lf 1252047977422454807)) (node (lf 12416524441) (lf 8855148809891132719132) (lf 12416524441) (lf 12416524441)) (node (lf 135254427492562) (lf 9372081008709192351820) (lf 135254427492562) (lf 135254427492562)) (node (lf 9372063017957968232630) (lf 74768267247624) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1319069) (lf 954849988058570782) (lf 1319069) (lf 1319069)) (node (lf 1056817) (lf 6862945487022662680606) (lf 1056817) (lf 1056817)) (node (lf 16980353229) (lf 1125988426656464904) (lf 16980353229) (lf 16980353229)) (node (lf 1153061709118619838) (lf 1044912086343385100) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 110510650499207) (lf 3227943) (lf 9002758783581515202574) (lf 110510650499207)) (node (lf 1425580) (lf 7822104113566684741648) (lf 1425580) (lf 1425580)) (node (lf 12175328519692063694858) (lf 8043744278822639026216) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1621357445551554600) (lf 90170758299670) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 96216999387271) (lf 3424597) (lf 1108019656671526932) (lf 96216999387271)) (node (lf 133053390700724) (lf 7526983234382605828120) (lf 133053390700724) (lf 133053390700724)) (node (lf 185823505596499) (lf 8043744286519220420662) (lf 185823505596499) (lf 185823505596499)) (node (lf 2056435) (lf 1157540566511796298) (lf 2056435) (lf 2056435))) (node (node (lf 2080612363) (lf 3539325) (lf 9224471005331995918372) (lf 2080612363)) (node (lf 4094124061) (lf 8043564128240474112028) (lf 4094124061) (lf 4094124061)) (node (lf 14564384921) (lf 8855419057754612645974) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812360920) (lf 6125057697579801018376) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 125906229469349) (lf 927837185984806947) (lf 125906229469349) (lf 125906229469349)) (node (lf 2105505) (lf 8043600158137004769310) (lf 2105505) (lf 2105505)) (node (lf 14967070879) (lf 1157540562351046668) (lf 14967070879) (lf 14967070879)) (node (lf 3219847) (lf 7748371178268217606156) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7379454313395251101828) (lf 3457327) (lf 9224317870850037137422) (lf 7379454313395251101828)) (node (lf 1548461) (lf 6862900443329807499280) (lf 1548461) (lf 1548461)) (node (lf 112713566560397) (lf 7600878309163263246382) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150634525732254580904) (lf 137449758998550) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 26939175854093) (lf 3309923) (lf 1107976775717404694) (lf 26939175854093)) (node (lf 1499191) (lf 9371765728147973521432) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 8043735281518988918842) (lf 46734814781461) (lf 46734814781461)) (node (lf 134705544077493) (lf 1157560358258262098) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 6241361941) (lf 702645107102547992) (lf 9224416963235979001894) (lf 6241361941)) (node (lf 16980091053) (lf 7822257242551085383708) (lf 16980091053) (lf 16980091053)) (node (lf 8255135819) (lf 9372081028500401651824) (lf 8255135819) (lf 8255135819)) (node (lf 13946306041455445884986) (lf 9224254817156718952456) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 96218610196615) (lf 1135007169977434147) (lf 96218610196615) (lf 96218610196615)) (node (lf 125908377247941) (lf 7896134291938117009438) (lf 125908377247941) (lf 125908377247941)) (node (lf 1056849) (lf 738668406630522894) (lf 1056849) (lf 1056849)) (node (lf 3211529) (lf 9076680866765797359628) (lf 3211529) (lf 3211529)))) (node (node (node (lf 42334217707533) (lf 3547567) (lf 747687700647411732) (lf 42334217707533)) (node (lf 1450033) (lf 7896026197850478526480) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 9150548926545760272430) (lf 114912858300559) (lf 114912858300559)) (node (lf 138554573095084) (lf 1157560355171254308) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 7674638256168252850312) (lf 3482023) (lf 1126015363751493654) (lf 7674638256168252850312)) (node (lf 3825655849) (lf 9371909843336049639448) (lf 3825655849) (lf 3825655849)) (node (lf 1098999269653364932) (lf 9150512912042392404040) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204444672243) (lf 7231754255613330292744) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 6375596047) (lf 963856087935901724) (lf 9224480030123436720196) (lf 6375596047)) (node (lf 12819292335) (lf 8043708243428550230044) (lf 12819292335) (lf 12819292335)) (node (lf 6241869901) (lf 141296371154952) (lf 6241869901) (lf 6241869901)) (node (lf 14020102025499227619420) (lf 639588114377064460) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 57727112241189) (lf 981897981551394894) (lf 57727112241189) (lf 57727112241189)) (node (lf 5973286981) (lf 9298239963929923944478) (lf 5973286981) (lf 5973286981)) (node (lf 1712289) (lf 1157559254183215118) (lf 1712289) (lf 1712289)) (node (lf 3277077) (lf 9224479999337111142412) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 1106053) (lf 3293463) (lf 909805195020632078) (lf 1106053)) (node (lf 89464347826477860678582308) (lf 1117009263874179107) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 57729259970569) (lf 7600842277067709333544) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990885) (lf 10804707348) (lf 1990885) (lf 1990885))) (node (node (lf 9887797121271134789642) (lf 3293509) (lf 1098968476816801812) (lf 9887797121271134789642)) (node (lf 3288703017) (lf 7600959357463881646096) (lf 3288703017) (lf 3288703017)) (node (lf 999913480378728590) (lf 9372080992216517935150) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 7584178255) (lf 909818394999078950) (lf 7584178255) (lf 7584178255))) (node (node (lf 46732801155093) (lf 3309941) (lf 1126035154961088534) (lf 46732801155093)) (node (lf 8120639541) (lf 6346391615862070296604) (lf 8120639541) (lf 8120639541)) (node (lf 52232641470487) (lf 9150548940839411433544) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204444672183) (lf 9224002615577585745928) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 104464343359630) (lf 1144000075715076124) (lf 9003056054142271029322) (lf 104464343359630)) (node (lf 17114325151) (lf 9298113862040845713436) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 1157532865501102088) (lf 6241820701) (lf 6241820701)) (node (lf 16980599029) (lf 7748272099076415275020) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 11208351879) (lf 3490077) (lf 7231862345302922264590) (lf 11208351879)) (node (lf 128104447385737) (lf 1144050653250650147) (lf 128104447385737) (lf 128104447385737)) (node (lf 43435877294091) (lf 9150422822457658785832) (lf 43435877294091) (lf 43435877294091)) (node (lf 16577798375) (lf 127554154201108) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603766799) (lf 3391821) (lf 945866977925742612) (lf 25840603766799)) (node (lf 12550856885) (lf 7379400274593406222360) (lf 12550856885) (lf 12550856885)) (node (lf 14027432137) (lf 9371927873127721943092) (lf 14027432137) (lf 14027432137)) (node (lf 16175145169) (lf 1157540566109143108) (lf 16175145169) (lf 16175145169))) (node (node (lf 48929945346069) (lf 3195259) (lf 9002920925262728740900) (lf 48929945346069)) (node (lf 8254906427) (lf 6862945485923151052828) (lf 8254906427) (lf 8254906427)) (node (lf 8120901719) (lf 9371909873022863589454) (lf 8120901719) (lf 8120901719)) (node (lf 66528440393833) (lf 945830694041583624) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1351717) (lf 1116979577059827742) (lf 1351717) (lf 1351717)) (node (lf 1564833) (lf 8043555122140730982430) (lf 1564833) (lf 1564833)) (node (lf 6376087631) (lf 141296639574028) (lf 6376087631) (lf 6376087631)) (node (lf 1056895) (lf 747674506507763724) (lf 1056895) (lf 1056895)))) (node (node (node (lf 92918464454789) (lf 3424553) (lf 9002893891570336563214) (lf 92918464454789)) (node (lf 1351112876781576228) (lf 9297843639466133225488) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 119860593516738) (lf 8855419032465845207080) (lf 119860593516738) (lf 119860593516738)) (node (lf 136904835915945) (lf 107762944606230) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 96217938911367) (lf 3375457) (lf 909817289648668694) (lf 96217938911367)) (node (lf 64324987297813) (lf 9150296712871999160344) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929206034056162730178) (lf 9372062982216054931510) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528305913909) (lf 1107996569813041226) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3959676939) (lf 107212852977692) (lf 9224254833649393369126) (lf 3959676939)) (node (lf 4094009373) (lf 9150395794262824747036) (lf 4094009373) (lf 4094009373)) (node (lf 14564270233) (lf 9372026971011221946454) (lf 14564270233) (lf 14564270233)) (node (lf 2056315) (lf 9002749773083725561864) (lf 2056315) (lf 2056315))) (node (node (lf 1026919682631073957) (lf 954862082686615587) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1613893) (lf 7896044219945569435678) (lf 1613893) (lf 1613893)) (node (lf 14966972575) (lf 1157559254048997388) (lf 14966972575) (lf 14966972575)) (node (lf 3293443) (lf 7231871351402665394188) (lf 3293443) (lf 3293443)))) (node (node (node (lf 106507) (lf 3424567) (lf 9224470993237368012814) (lf 106507)) (node (lf 12684992677) (lf 7895918111459421437968) (lf 12684992677) (lf 12684992677)) (node (lf 14832738501) (lf 8855337970971087274030) (lf 14832738501) (lf 14832738501)) (node (lf 8255266891) (lf 1157516374705487908) (lf 8255266891) (lf 8255266891))) (node (node (lf 82209907356971112272592904) (lf 3342697) (lf 1098986069003108374) (lf 82209907356971112272592904)) (node (lf 65424633159703) (lf 8043681219631762702360) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400518164) (lf 9298122885732774887482) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9298262528114529304756) (lf 1157560359734657128) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 85837127663781805736230924) (lf 963853888912646168) (lf 8560199085085080240196) (lf 85837127663781805736230924)) (node (lf 8523341883) (lf 9371783744745506291740) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066955) (lf 10805583894) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105067229371) (lf 9224281838754483224584) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 127005875364007) (lf 981891933633462330) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412634141899923931268) (lf 9371873817837565493278) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1827025) (lf 747675612126429198) (lf 1827025) (lf 1827025)) (node (lf 3211535) (lf 9076707888363561631756) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 1107963581577723918) (lf 1597575)) (node (lf 97318121824421) (lf 981902379597906006) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906181) (lf 9150368779262130241576) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990851) (lf 91270269943828) (lf 1990851) (lf 1990851))) (node (node (lf 112711552868493) (lf 3227975) (lf 909818389160312852) (lf 112711552868493)) (node (lf 7583703081) (lf 9371846788543219826704) (lf 7583703081) (lf 7583703081)) (node (lf 5436465225) (lf 7822320306140008218676) (lf 5436465225) (lf 5436465225)) (node (lf 7583948847) (lf 1044926383820439590) (lf 7583948847) (lf 7583948847))) (node (node (lf 1243039680132481045) (lf 3252619) (lf 8560036937906308562980) (lf 1243039680132481045)) (node (lf 12416639157) (lf 6862900449926877265948) (lf 12416639157) (lf 12416639157)) (node (lf 65427317907479) (lf 9371927884122838220872) (lf 65427317907479) (lf 65427317907479)) (node (lf 135805995245751) (lf 7231763262812585050120) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 999903581619609742) (lf 819741997224189982) (lf 9224480033421971603530) (lf 999903581619609742)) (node (lf 499769) (lf 9150566931048665137180) (lf 499769) (lf 499769)) (node (lf 14832853205) (lf 1157536164036034568) (lf 14832853205) (lf 14832853205)) (node (lf 8523833463) (lf 9224011624975863758860) (lf 8523833463) (lf 8523833463)))) (node (node (node (lf 40133852274697) (lf 3178789) (lf 9002749776382260445198) (lf 40133852274697)) (node (lf 8560081976655523119240) (lf 5829855753602429288464) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 50033081278475) (lf 8855337967672552390696) (lf 50033081278475) (lf 50033081278475)) (node (lf 1908841) (lf 134151224066068) (lf 1908841) (lf 1908841))) (node (node (lf 43433863536651) (lf 3162451) (lf 1126010965704917012) (lf 43433863536651)) (node (lf 16308986037) (lf 8043483061248158040088) (lf 16308986037) (lf 16308986037)) (node (lf 14027399313) (lf 8855337975369133785142) (lf 14027399313) (lf 14027399313)) (node (lf 16846332147) (lf 1098986069003108385) (lf 16846332147) (lf 16846332147))) (node (node (lf 84628054252200188107194376) (lf 3309947) (lf 9002956954059747770404) (lf 84628054252200188107194376)) (node (lf 1564859) (lf 7822194192156302082076) (lf 1564859) (lf 1564859)) (node (lf 5973385241) (lf 9150666037728258162766) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955257345633878072) (lf 1125974681820758024) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1315075283132653602) (lf 963862685005709347) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1548449) (lf 8043564129339985739806) (lf 1548449) (lf 1548449)) (node (lf 8523604055) (lf 1157515273583230988) (lf 8523604055) (lf 8523604055)) (node (lf 2105599) (lf 1044912086343401484) (lf 2105599) (lf 2105599)))) (node (node (node (lf 110512261111941) (lf 3391789) (lf 8560199055398266290190) (lf 110512261111941)) (node (lf 11879686309) (lf 7379400270195359711248) (lf 11879686309) (lf 11879686309)) (node (lf 12249052440094493458444) (lf 9372026945722454507560) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136905372803273) (lf 141301337702422) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 783713206245908614) (lf 3490145) (lf 1107975676205760534) (lf 783713206245908614)) (node (lf 12416622757) (lf 7379454317788934766616) (lf 12416622757) (lf 12416622757)) (node (lf 8929206034056095482002) (lf 9150485882748046737466) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641320661) (lf 1044950569250865185) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1270046982769180682) (lf 711647908310794256) (lf 9076707902657212792870) (lf 1270046982769180682)) (node (lf 12685107373) (lf 7527091322972686172188) (lf 12685107373) (lf 12685107373)) (node (lf 6241869907) (lf 9150666044325327929434) (lf 6241869907) (lf 6241869907)) (node (lf 68727732002907) (lf 7453232278088559411208) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1368103) (lf 1135006070465789987) (lf 1368103) (lf 1368103)) (node (lf 178126521434181) (lf 9297996769550045495326) (lf 178126521434181) (lf 178126521434181)) (node (lf 778321) (lf 1157560353560641548) (lf 778321) (lf 778321)) (node (lf 3416479) (lf 9002758782482003574796) (lf 3416479) (lf 3416479)))) (node (node (node (lf 614411) (lf 3350935) (lf 107756703105044) (lf 614411)) (node (lf 11142112670088899641358) (lf 9371720687753653223440) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1695823) (lf 8043708253324154880046) (lf 1695823) (lf 1695823)) (node (lf 16980517037) (lf 945846092506480676) (lf 16980517037) (lf 16980517037))) (node (node (lf 79724190736521) (lf 3285391) (lf 1044946171204288534) (lf 79724190736521)) (node (lf 16577405111) (lf 8043699234030272217112) (lf 16577405111) (lf 16577405111)) (node (lf 134704470319301) (lf 9298140900131284402234) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827109511223) (lf 1126034058066739316) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 990895282853224588) (lf 711654505380560924) (lf 8560235113882099269700) (lf 990895282853224588)) (node (lf 4228243487) (lf 8043681221830785957916) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029675210) (lf 725156514947497992) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1144052860663513274) (lf 9224317867551502254088) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1035923583082487942) (lf 981894675969933347) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 179226167328840) (lf 9371900839435329765406) (lf 179226167328840) (lf 179226167328840)) (node (lf 1810641) (lf 909815644944941070) (lf 1810641) (lf 1810641)) (node (lf 3440913) (lf 9076743917160580661260) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 11074084997) (lf 3162395) (lf 882783596853772302) (lf 11074084997)) (node (lf 97318121824393) (lf 1080983764853276707) (lf 97318121824393) (lf 97318121824393)) (node (lf 972891882211803272) (lf 7822230227550390878248) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15638241477) (lf 141300398063636) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828891648401540) (lf 3424585) (lf 1107976775717404692) (lf 918828891648401540)) (node (lf 11879702673) (lf 9150512881256066826256) (lf 11879702673) (lf 11879702673)) (node (lf 5436448785) (lf 7896161325630509187124) (lf 5436448785) (lf 5436448785)) (node (lf 8523472943) (lf 1157560355305472038) (lf 8523472943) (lf 8523472943))) (node (node (lf 47832447000599) (lf 3375481) (lf 7453367401470543560740) (lf 47832447000599)) (node (lf 12416622761) (lf 7822131141761518780444) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568621101266) (lf 9372081006510169096264) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 135805189939383) (lf 9002650693891923230728) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 270361) (lf 918821190502735902) (lf 9224480037820018114642) (lf 270361)) (node (lf 466977) (lf 9372026939125384740892) (lf 466977) (lf 466977)) (node (lf 14832804045) (lf 1098966828892192776) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186634616894) (lf 882782497342128140) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1188989886728962057) (lf 3326245) (lf 7453232281387094294542) (lf 1188989886728962057)) (node (lf 12550791341) (lf 7379382255796850196496) (lf 12550791341) (lf 12550791341)) (node (lf 12175256455500821782538) (lf 8855364989270316662824) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 66527500509225) (lf 141303753916436) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9961593105863934074890) (lf 3293523) (lf 1099005860212703252) (lf 9961593105863934074890)) (node (lf 16308953235) (lf 6641539518842936737816) (lf 16308953235) (lf 16308953235)) (node (lf 1522266157846528083) (lf 9150512902146787754038) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16577880275) (lf 1126007669787672644) (lf 16577880275) (lf 16577880275))) (node (node (lf 118759605141657) (lf 3441021) (lf 9076843009546522525732) (lf 118759605141657)) (node (lf 1548349) (lf 6862972507520915324956) (lf 1548349) (lf 1548349)) (node (lf 14564384981) (lf 9371909876321398472788) (lf 14564384981) (lf 14564384981)) (node (lf 136905775456441) (lf 1098953083653898248) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 95119098552453) (lf 954857684640038947) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105529) (lf 8043591150937750011934) (lf 2105529) (lf 2105529)) (node (lf 14967070935) (lf 945832893064945676) (lf 14967070935) (lf 14967070935)) (node (lf 3162371) (lf 6125057699778824273932) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110512261243017) (lf 3522861) (lf 8560235084195285319694) (lf 110512261243017)) (node (lf 11611185293) (lf 6198817656675055681552) (lf 11611185293) (lf 11611185293)) (node (lf 114912724082829) (lf 9372026947921477763116) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063176) (lf 141303619682326) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 927837191354310790) (lf 3195235) (lf 945847186716147734) (lf 927837191354310790)) (node (lf 16443154597) (lf 9150395792063801491480) (lf 16443154597) (lf 16443154597)) (node (lf 51132995625029) (lf 9298086856935755857978) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641205941) (lf 1098993768604794962) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1286173) (lf 954842291477176336) (lf 9076743931454231822374) (lf 1286173)) (node (lf 12685058205) (lf 7379535384781250838556) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694859) (lf 9372081016405773746266) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827243630651) (lf 7453367386077380771848) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1324087979945549858) (lf 963870381587218467) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 125908377215173) (lf 9150485867354883948574) (lf 125908377215173) (lf 125908377215173)) (node (lf 729169) (lf 141296773791758) (lf 729169) (lf 729169)) (node (lf 3547567) (lf 7748515293456293724172) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42333143932939) (lf 3473729) (lf 134148203397140) (lf 42333143932939)) (node (lf 11745419407) (lf 7379508356586416799760) (lf 11745419407) (lf 11745419407)) (node (lf 778319) (lf 9371873826633658515502) (lf 778319) (lf 778319)) (node (lf 15369609389) (lf 1098968479837356068) (lf 15369609389) (lf 15369609389))) (node (node (lf 97316510998665) (lf 3408241) (lf 1044950569250865174) (lf 97316510998665)) (node (lf 1107989974287311014) (lf 9150539907251877609496) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 990910679573217476) (lf 9372080998813587701818) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1684415537923153974) (lf 630578715964833800) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 4228112407) (lf 900805692213190684) (lf 9003056050843736145988) (lf 4228112407)) (node (lf 12819325103) (lf 7896125283639350624284) (lf 12819325103) (lf 12819325103)) (node (lf 1126020867820241098) (lf 88519813005320) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2072701) (lf 9224470989938833129480) (lf 2072701) (lf 2072701))) (node (node (lf 26940786663461) (lf 954876376337989667) (lf 26940786663461) (lf 26940786663461)) (node (lf 21878194254) (lf 9150566932148176764958) (lf 21878194254) (lf 21878194254)) (node (lf 2105561) (lf 1044923633766301710) (lf 2105561) (lf 2105561)) (node (lf 3178773) (lf 9224416948942327840780) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 13221798021) (lf 3293467) (lf 1098956382188781582) (lf 13221798021)) (node (lf 97318121808009) (lf 1135039055815114787) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443753096) (lf 9371765736944066543656) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1876133) (lf 115454224113684) (lf 1876133) (lf 1876133))) (node (node (lf 1171471) (lf 3195211) (lf 1044942872669356052) (lf 1171471)) (node (lf 16174686381) (lf 5829873772398985314328) (lf 16174686381) (lf 16174686381)) (node (lf 14027448525) (lf 9371900851529957670964) (lf 14027448525) (lf 14027448525)) (node (lf 1648386739964330030) (lf 909834887673495620) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 1252047979033067543) (lf 3473785) (lf 9076680879959936892964) (lf 1252047979033067543)) (node (lf 16711622825) (lf 9150296715071022415900) (lf 16711622825) (lf 16711622825)) (node (lf 135254830153943) (lf 8043744299713359953998) (lf 135254830153943) (lf 135254830153943)) (node (lf 9150697582724241866934) (lf 738665108095533064) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1319065) (lf 963857187447529502) (lf 1319065) (lf 1319065)) (node (lf 96718788214909369626001440) (lf 7379454321087469649950) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832738461) (lf 1157562552315494408) (lf 14832738461) (lf 14832738461)) (node (lf 9445881521099733975230) (lf 1098955282677137420) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 92919001325703) (lf 3260711) (lf 9224119712466432475150) (lf 92919001325703)) (node (lf 1523884) (lf 7895891089861657165840) (lf 1523884) (lf 1523884)) (node (lf 120410416455883) (lf 8855401018067335692328) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361843598065704) (lf 90168610816022) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 113809185431687) (lf 3539285) (lf 1126034055449444372) (lf 113809185431687)) (node (lf 133053122248850) (lf 7822131139562495524888) (lf 133053122248850) (lf 133053122248850)) (node (lf 120410953392339) (lf 8855401025763917086774) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990867) (lf 1044946175029739594) (lf 1990867) (lf 1990867))) (node (node (lf 3959676957) (lf 3359103) (lf 9224480012531250675748) (lf 3959676957)) (node (lf 8389107771) (lf 6862999529118679597084) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 9150566962934502342742) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302812360888) (lf 7231862342004387381256) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 99517413499013) (lf 963865983540641827) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445588753034933305504) (lf 7379535385880762466334) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038159) (lf 1044923633632083980) (lf 14967038159) (lf 14967038159)) (node (lf 3227907) (lf 8560027917512914272268) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7379454317793297612932) (lf 3506479) (lf 9003056021156922195982) (lf 7379454317793297612932)) (node (lf 1417357) (lf 7379409277394614468624) (lf 1417357) (lf 1417357)) (node (lf 14832738507) (lf 7896026214343152943150) (lf 14832738507) (lf 14832738507)) (node (lf 9150666052579047833768) (lf 141304022384662) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 26939175837705) (lf 3342691) (lf 1125991174495322134) (lf 26939175837705)) (node (lf 65424767508503) (lf 7379535382582227583000) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135158293) (lf 8855392020763685584954) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298276040563618513108) (lf 1126015366369067090) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 4093878285) (lf 711652306357305368) (lf 9076897053841562697766) (lf 4093878285)) (node (lf 16980091037) (lf 8043618171436002656284) (lf 16980091037) (lf 16980091037)) (node (lf 104576584825608357357961290) (lf 9372081032898448162936) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 13946297033705294348346) (lf 7748542312855034740744) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 127005338443943) (lf 1144014369366392867) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111747289221) (lf 8043708244528061857822) (lf 117111747289221) (lf 117111747289221)) (node (lf 663585) (lf 738678859104550926) (lf 663585) (lf 663585)) (node (lf 3293449) (lf 9224254819355742208012) (lf 3293449) (lf 3293449)))) (node (node (node (lf 42334217805837) (lf 3178821) (lf 882795691481792532) (lf 42334217805837)) (node (lf 3288719405) (lf 9371765723749927010320) (lf 3288719405) (lf 3288719405)) (node (lf 122609439694991) (lf 9371909855430677545006) (lf 122609439694991) (lf 122609439694991)) (node (lf 131956697825452) (lf 1125990077601628196) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 7674638256168252833928) (lf 3506545) (lf 1099005860212703254) (lf 7674638256168252833928)) (node (lf 3825655833) (lf 9372026936926361485336) (lf 3825655833) (lf 3825655833)) (node (lf 1098999269854716100) (lf 9298086864632337252424) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 136905775538391) (lf 7453115184498247565320) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 6375858207) (lf 981870486713819164) (lf 8560235117180634153034) (lf 6375858207)) (node (lf 12819292319) (lf 7896161312436369653788) (lf 12819292319) (lf 12819292319)) (node (lf 8389369947) (lf 738678858701897736) (lf 8389369947) (lf 8389369947)) (node (lf 14020102025499227619388) (lf 6051171644292049518604) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 57727112241161) (lf 1080977167783411747) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047028805) (lf 9372026940224896368670) (lf 7047028805) (lf 7047028805)) (node (lf 9445732885817342951584) (lf 1107974028549603342) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3293461) (lf 78066802130958) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 1204357) (lf 3326231) (lf 945833992576466958) (lf 1204357)) (node (lf 89464347790445215167578120) (lf 1135023662652096547) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 99135754527527676485861384) (lf 7895990182247599030312) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876163) (lf 17247158292) (lf 1876163) (lf 1876163))) (node (node (lf 95117487743109) (lf 3342661) (lf 1107975676205760532) (lf 95117487743109)) (node (lf 3288702993) (lf 7822320286348798918672) (lf 3288702993) (lf 3288702993)) (node (lf 122059751022734) (lf 7822239241346715402292) (lf 122059751022734) (lf 122059751022734)) (node (lf 7584178223) (lf 1157536166049300518) (lf 7584178223) (lf 7584178223))) (node (node (lf 46732801187861) (lf 3342709) (lf 7231871364596804927524) (lf 46732801187861)) (node (lf 3825541145) (lf 6420178592157042720796) (lf 3825541145) (lf 3825541145)) (node (lf 7986667603) (lf 9298122893429356281928) (lf 7986667603) (lf 7986667603)) (node (lf 136905775440055) (lf 639585915219591176) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 122056529404046) (lf 756691601501478942) (lf 9224416983027188301898) (lf 122056529404046)) (node (lf 516157) (lf 9371900838335818137628) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 909801896485855240) (lf 8389369933) (lf 8389369933)) (node (lf 16980549853) (lf 8559928838321111941132) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 91268995678343) (lf 3359007) (lf 7453223274187839537166) (lf 91268995678343)) (node (lf 128105521160329) (lf 1144052852273938467) (lf 128105521160329) (lf 128105521160329)) (node (lf 58829979623499) (lf 7600959370658021179432) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638257831) (lf 127552006717460) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789811215) (lf 3457357) (lf 1044946171204288532) (lf 43432789811215)) (node (lf 12282405011) (lf 7526974227183351070744) (lf 12282405011) (lf 12282405011)) (node (lf 16174948557) (lf 9372026952319524274228) (lf 16174948557) (lf 16174948557)) (node (lf 16175145137) (lf 1044942872669356065) (lf 16175145137) (lf 16175145137))) (node (node (lf 31337759301641) (lf 3219847) (lf 9076707901557701165092) (lf 31337759301641)) (node (lf 1414197357364871227) (lf 7379454319987958022172) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 5973401625) (lf 8855419053356566134862) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955258445950943288) (lf 1044909887320129544) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 29140078370853) (lf 1134993975837745182) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105535) (lf 6862972508620426952734) (lf 2105535) (lf 2105535)) (node (lf 8523604059) (lf 88520081457164) (lf 8523604059) (lf 8523604059)) (node (lf 1056893) (lf 882782497342144524) (lf 1056893) (lf 1056893)))) (node (node (node (lf 110510650499205) (lf 3457321) (lf 9076680867865308987406) (lf 110510650499205)) (node (lf 1351112876781576204) (lf 5829873768000938803216) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 1679437) (lf 9150566937645734903848) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 111061479538710) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113810124955783) (lf 3408225) (lf 945846087204503574) (lf 113810124955783)) (node (lf 11363464596172608667668) (lf 9297870665461944008728) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 8043744303020015894674) (lf 9372080996614564446262) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727329169461) (lf 1157560357721391178) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6107160587) (lf 107212987195422) (lf 7748542329347709157414) (lf 6107160587)) (node (lf 8389107757) (lf 9297969746852769595420) (lf 8389107757) (lf 8389107757)) (node (lf 16711884953) (lf 9298276023513268551766) (lf 16711884953) (lf 16711884953)) (node (lf 69827377979499) (lf 9076536749378697986056) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1026915284316102788) (lf 963869282075574307) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 46734412161093) (lf 8043618172535514284062) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587295) (lf 1107962482066202636) (lf 17114587295) (lf 17114587295)) (node (lf 3318163) (lf 7453232280287582666764) (lf 3318163) (lf 3318163)))) (node (node (node (lf 5033271307) (lf 3473719) (lf 9224480000436622770190) (lf 5033271307)) (node (lf 11611185293) (lf 8043492064049366286352) (lf 11611185293) (lf 11611185293)) (node (lf 121509793800333) (lf 9150485876150976970798) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980517093) (lf 882795697723179044) (lf 16980517093) (lf 16980517093))) (node (node (lf 82209907429036952849072140) (lf 3211631) (lf 1107993268392067094) (lf 82209907429036952849072140)) (node (lf 11437260579666835849238) (lf 9150485864056349065240) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 119311307530437) (lf 9371909862027747311674) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298276040562678857908) (lf 1157562558757945448) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 103364831715468) (lf 981868287690563608) (lf 9002920942854914785348) (lf 103364831715468)) (node (lf 4228309039) (lf 7527172387765978988572) (lf 4228309039) (lf 4228309039)) (node (lf 138003676356819) (lf 134151224172660) (lf 138003676356819) (lf 138003676356819)) (node (lf 139105067032763) (lf 8560235080896750436360) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 127005875298439) (lf 1080966172666970147) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670170696942895236) (lf 7896161313535881281566) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2105567) (lf 1157516373229092878) (lf 2105567) (lf 2105567)) (node (lf 3244303) (lf 9224281840953506480140) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597587) (lf 3473689) (lf 1125977980355641358) (lf 1597587)) (node (lf 101716168335525) (lf 1080981565829988387) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595131529) (lf 9297942731852075089960) (lf 128106595131529) (lf 128106595131529)) (node (lf 133056343867586) (lf 141298384551956) (lf 133056343867586) (lf 133056343867586))) (node (node (lf 112711552966797) (lf 3260743) (lf 945847186716147732) (lf 112711552966797)) (node (lf 7583703057) (lf 7896134284241535614992) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 7822338320538517733428) (lf 5436465169) (lf 5436465169)) (node (lf 8523702351) (lf 1157552658723962918) (lf 8523702351) (lf 8523702351))) (node (node (lf 1243039680132513813) (lf 3277175) (lf 9002758795676143108132) (lf 1243039680132513813)) (node (lf 12416639145) (lf 7379409283991684235292) (lf 12416639145) (lf 12416639145)) (node (lf 7986667543) (lf 9298239987019668127816) (lf 7986667543) (lf 7986667543)) (node (lf 140204310323415) (lf 7453124191697502322696) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1318945) (lf 837756396002107422) (lf 9003056058540317540434) (lf 1318945)) (node (lf 499761) (lf 9298140883638609985564) (lf 499761) (lf 499761)) (node (lf 14832853197) (lf 945844441561317384) (lf 14832853197) (lf 14832853197)) (node (lf 8523833439) (lf 76967290503180) (lf 8523833439) (lf 8523833439)))) (node (node (node (lf 40134926016521) (lf 3195173) (lf 9076536752677232869390) (lf 40134926016521)) (node (lf 8560118005452542083208) (lf 6198790635077291409424) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 58829174300683) (lf 9150485872852442087464) (lf 58829174300683) (lf 58829174300683)) (node (lf 66528037642313) (lf 141303619682324) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43433863667727) (lf 3195219) (lf 1044950569250865172) (lf 43433863667727)) (node (lf 16308936851) (lf 9371648634557661675544) (lf 16308936851) (lf 16308936851)) (node (lf 16174948497) (lf 9150485880549023481910) (lf 16174948497) (lf 16174948497)) (node (lf 16443662547) (lf 1157559257807093828) (lf 16443662547) (lf 16443662547))) (node (node (lf 119309428007049) (lf 3375485) (lf 9076743930354720194596) (lf 119309428007049)) (node (lf 16845889723) (lf 8043555121041219354652) (lf 16845889723) (lf 16845889723)) (node (lf 8120901705) (lf 9372026966613175435342) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554793) (lf 738665108095549448) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1315079681179164706) (lf 981877083783626787) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 2105533) (lf 6862999530218191224862) (lf 2105533) (lf 2105533)) (node (lf 6376054815) (lf 747686058225090572) (lf 6376054815) (lf 6376054815)) (node (lf 2105597) (lf 1098955282677153804) (lf 2105597) (lf 2105597)))) (node (node (node (lf 92919001391241) (lf 3440941) (lf 9002920913168100835342) (lf 92919001391241)) (node (lf 11879686285) (lf 7822122127965194256400) (lf 11879686285) (lf 11879686285)) (node (lf 12249052440094493409292) (lf 9372062974519473537064) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136905372803241) (lf 127554154201110) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 927828394321764486) (lf 3514795) (lf 1125990074983677974) (lf 927828394321764486)) (node (lf 16443187381) (lf 7379481339386699038744) (lf 16443187381) (lf 16443187381)) (node (lf 1744981) (lf 8043699252721969889338) (lf 1744981) (lf 1744981)) (node (lf 139104664576181) (lf 1044950573076250706) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1270064574955225098) (lf 878288798419763216) (lf 9224281855247157641254) (lf 1270064574955225098)) (node (lf 12685107357) (lf 7896026204447548293148) (lf 12685107357) (lf 12685107357)) (node (lf 8255152219) (lf 9298239996915272777818) (lf 8255152219) (lf 8255152219)) (node (lf 68727732002875) (lf 7748380183268449107976) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 30239724216359) (lf 1144013269854748707) (lf 30239724216359) (lf 30239724216359)) (node (lf 178126521466949) (lf 9371783745845017919518) (lf 178126521466949) (lf 178126521466949)) (node (lf 761945) (lf 1125988426924900364) (lf 761945) (lf 761945)) (node (lf 3449251) (lf 9076545758776975998988) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155085) (lf 3375425) (lf 111055640641556) (lf 1155085)) (node (lf 11879702695) (lf 7379481334988652527632) (lf 11879702695) (lf 11879702695)) (node (lf 647243) (lf 8855364992568851546158) (lf 647243) (lf 647243)) (node (lf 16174915757) (lf 1157540563961659428) (lf 16174915757) (lf 16174915757))) (node (node (lf 114908697059469) (lf 3309935) (lf 1098989367538040854) (lf 114908697059469)) (node (lf 12819292327) (lf 7822347312344609701912) (lf 12819292327) (lf 12819292327)) (node (lf 134704738771141) (lf 9371927876426256826426) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440148023) (lf 1157562559563251828) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 990895282853224588) (lf 878288799225069596) (lf 9002956971651933814852) (lf 990895282853224588)) (node (lf 8523341871) (lf 9150485866255372320796) (lf 8523341871) (lf 8523341871)) (node (lf 999920078253867210) (lf 1157502079175065608) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1144052860663316666) (lf 9003056017858387312648) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1035927981128999046) (lf 981894683016511560) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 179226167328840) (lf 8043744273325080887326) (lf 179226167328840) (lf 179226167328840)) (node (lf 2105565) (lf 1157536164438687758) (lf 2105565) (lf 2105565)) (node (lf 3457297) (lf 9224317869750525509644) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 13221568645) (lf 3195163) (lf 909805195020648462) (lf 13221568645)) (node (lf 128104984289447) (lf 1117012562409111587) (lf 128104984289447) (lf 128104984289447)) (node (lf 1044949476249731208) (lf 7379517376979811090472) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638241445) (lf 111055640731668) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828892453732493) (lf 3457353) (lf 1125991174495322132) (lf 918828892453732493)) (node (lf 16174686383) (lf 8043744265628499492880) (lf 16174686383) (lf 16174686383)) (node (lf 7583965257) (lf 8855392017465150701620) (lf 7583965257) (lf 7583965257)) (node (lf 1648386740367212590) (lf 1125991177113255974) (lf 1648386740367212590) (lf 1648386740367212590))) (node (node (lf 47832447049751) (lf 3408249) (lf 7748515306650433257508) (lf 47832447049751)) (node (lf 12416622745) (lf 7895918118056491204636) (lf 12416622745) (lf 12416622745)) (node (lf 122060287959250) (lf 9372026965513663807564) (lf 122060287959250) (lf 122060287959250)) (node (lf 9372063017957968363734) (lf 9076437670186895654920) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 270353) (lf 927828389891694622) (lf 9076897090125446414440) (lf 270353)) (node (lf 1056825) (lf 9298275991627431346204) (lf 1056825) (lf 1056825)) (node (lf 16980353237) (lf 1157559253780561928) (lf 16980353237) (lf 16980353237)) (node (lf 140204578889919) (lf 909804095509004300) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 84122371432583) (lf 3162407) (lf 7748380186566983991310) (lf 84122371432583)) (node (lf 12483674284) (lf 7526956208386795044880) (lf 12483674284) (lf 12483674284)) (node (lf 12175328513094859710474) (lf 9150512894450206359592) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1621361844068098120) (lf 137449758998548) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 9961593105864873598986) (lf 3342675) (lf 1108013059601661972) (lf 9961593105864873598986)) (node (lf 16308986003) (lf 6862900447727854010392) (lf 16308986003) (lf 16308986003)) (node (lf 185823237144659) (lf 7896161326730020814902) (lf 185823237144659) (lf 185823237144659)) (node (lf 2023667) (lf 1157562556342026308) (lf 2023667) (lf 2023667))) (node (node (lf 972878685320454280) (lf 3473789) (lf 9224416962136467374116) (lf 972878685320454280)) (node (lf 4094124085) (lf 7379481341585722294300) (lf 4094124085) (lf 4094124085)) (node (lf 14564384969) (lf 9372026969911710318676) (lf 14564384969) (lf 14564384969)) (node (lf 136905641238713) (lf 1107960283042856968) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 125905692598437) (lf 963864884028997667) (lf 125905692598437) (lf 125905692598437)) (node (lf 1450145) (lf 6863008537417445982238) (lf 1450145) (lf 1450145)) (node (lf 14967070927) (lf 945844441829752844) (lf 14967070927) (lf 14967070927)) (node (lf 3187075) (lf 7231862344203410636812) (lf 3187075) (lf 3187075)))) (node (node (node (lf 6198790635083801870468) (lf 3359023) (lf 9002956941965119864846) (lf 6198790635083801870468)) (node (lf 1417381) (lf 6346391609265000529936) (lf 1417381) (lf 1417381)) (node (lf 121509793849541) (lf 9372080991117006307372) (lf 121509793849541) (lf 121509793849541)) (node (lf 9150666052579048063144) (lf 135250735710230) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1187857) (lf 3228003) (lf 1044926379994693654) (lf 1187857)) (node (lf 134702591025317) (lf 9297969744653746339864) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327672045651) (lf 9371873833230728282170) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641074869) (lf 1157559258746617938) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1946329101) (lf 981863889644052496) (lf 9224317884044176670758) (lf 1946329101)) (node (lf 16980091061) (lf 7527109337371195686940) (lf 16980091061) (lf 16980091061)) (node (lf 6107586635) (lf 9298276037806919712880) (lf 6107586635) (lf 6107586635)) (node (lf 69827243499579) (lf 7748515291257270468616) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1324087980348203042) (lf 981884780365135907) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 117111478853765) (lf 9371846796239801221150) (lf 117111478853765) (lf 117111478853765)) (node (lf 1056857) (lf 88520215674894) (lf 1056857) (lf 1056857)) (node (lf 3383707) (lf 8560172032700990390284) (lf 3383707) (lf 3383707)))) (node (node (node (lf 24740957921293) (lf 3506497) (lf 135247849242644) (lf 24740957921293)) (node (lf 12819226767) (lf 7822230214356251344912) (lf 12819226767) (lf 12819226767)) (node (lf 647183) (lf 8043744282121173909550) (lf 647183) (lf 647183)) (node (lf 16980222125) (lf 1157559255659610148) (lf 16980222125) (lf 16980222125))) (node (node (lf 6493974569610265067656) (lf 3441009) (lf 1098993765584617494) (lf 6493974569610265067656)) (node (lf 1515577) (lf 9298113859841822457880) (lf 1515577) (lf 1515577)) (node (lf 1098999269854716114) (lf 9371864833728054919240) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1684412239320891446) (lf 630578716099051528) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 6375596055) (lf 918841536836894748) (lf 9224416979728653418564) (lf 6375596055)) (node (lf 12819325087) (lf 8043699236229295472668) (lf 12819325087) (lf 12819325087)) (node (lf 1126021967331868874) (lf 141296371138568) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727732084829) (lf 9224479997138087886856) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 31338833174565) (lf 963883575726948387) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 9298140884738121613342) (lf 1646665) (lf 1646665)) (node (lf 1777825) (lf 1157552657113350158) (lf 1777825) (lf 1777825)) (node (lf 3195157) (lf 9076897039547911536652) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 882795696314450053) (lf 3391773) (lf 1107963581577740302) (lf 882795696314450053)) (node (lf 128104984289445) (lf 1144046255204073507) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663051) (lf 7379535391378320605224) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 115459526115348) (lf 16443547845) (lf 16443547845))) (node (node (lf 17043571204107) (lf 3244363) (lf 1098986069003108372) (lf 17043571204107)) (node (lf 11879653521) (lf 6198808653873847435288) (lf 11879653521) (lf 11879653521)) (node (lf 14027448521) (lf 8043744285419708792884) (lf 14027448521) (lf 14027448521)) (node (lf 1974385) (lf 909834885526011972) (lf 1974385) (lf 1974385))) (node (node (lf 1252047979033116695) (lf 3506553) (lf 9224254832549881741348) (lf 1252047979033116695)) (node (lf 16711622809) (lf 9297870667660967264284) (lf 16711622809) (lf 16711622809)) (node (lf 135254830145746) (lf 8855401038958056620110) (lf 135254830145746) (lf 135254830145746)) (node (lf 9372063017957162926262) (lf 747672307484491784) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1319057) (lf 981871586225446942) (lf 1319057) (lf 1319057)) (node (lf 1564861) (lf 8043537107742221467678) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 725157614727577612) (lf 16980353181) (lf 16980353181)) (node (lf 1153061709118423230) (lf 1107962482066096140) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 110511187370119) (lf 3309863) (lf 7453367389375915655182) (lf 110511187370119)) (node (lf 1523886) (lf 8043465042451602014224) (lf 1523886) (lf 1523886)) (node (lf 981897982156300482) (lf 9150548923247225389096) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 136905372803303) (lf 141298250317846) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 96217938927759) (lf 3359067) (lf 1126035154961088532) (lf 96217938927759)) (node (lf 133053390684306) (lf 7895918115857467949080) (lf 133053390684306) (lf 133053390684306)) (node (lf 118211795902611) (lf 9371909859828724056118) (lf 118211795902611) (lf 118211795902611)) (node (lf 2007157) (lf 1157552661139882058) (lf 2007157) (lf 2007157))) (node (node (lf 6107160605) (lf 3383707) (lf 7453367402570055188518) (lf 6107160605)) (node (lf 4094074925) (lf 7379508363183486566428) (lf 4094074925) (lf 4094074925)) (node (lf 16711885013) (lf 9298140915524447191126) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302812229816) (lf 7453223270889304653832) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 125906229502117) (lf 981880382318559267) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 7527109338470707314718) (lf 1614019) (lf 1614019)) (node (lf 17114587351) (lf 1157552656979132428) (lf 17114587351) (lf 17114587351)) (node (lf 3252619) (lf 9002749775282748817420) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7379454317793767399558) (lf 3391797) (lf 9076842997451894620174) (lf 7379454317793767399558)) (node (lf 97318390243469) (lf 7526983229984559317008) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 9150404811357684154414) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150666052578913616040) (lf 747687700647411745) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 44531361882121) (lf 3178857) (lf 909834881834975254) (lf 44531361882121)) (node (lf 34638307581975) (lf 8043618169236979400728) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327403610181) (lf 9371900854828492554298) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298276040563618513076) (lf 1157562557281550418) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 6241361933) (lf 918817891967852568) (lf 9224471006431507546150) (lf 6241361933)) (node (lf 4228341815) (lf 8855274910680699322396) (lf 4228341815) (lf 4228341815)) (node (lf 121510733439179) (lf 88519813898248) (lf 121510733439179) (lf 121510733439179)) (node (lf 13946306040904549089338) (lf 8560199052099731406856) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 127005875314855) (lf 1144021519950659638) (lf 127005875314855) (lf 127005875314855)) (node (lf 125907840311429) (lf 8855364983772758523934) (lf 125907840311429) (lf 125907840311429)) (node (lf 106390194915959185433296928) (lf 738668412871671822) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326217) (lf 7748542315054057996300) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9887652997286160605194) (lf 3195205) (lf 909817289648668692) (lf 9887652997286160605194)) (node (lf 3288719401) (lf 7379535378184181071888) (lf 3288719401) (lf 3288719401)) (node (lf 122059751022794) (lf 9150666020136072118318) (lf 122059751022794) (lf 122059751022794)) (node (lf 138554572898476) (lf 1157562554194542628) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 1728659) (lf 3539313) (lf 1108013059601661974) (lf 1728659)) (node (lf 8120639543) (lf 9372062965723380514840) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 9371873840927309676616) (lf 1761367) (lf 1761367)) (node (lf 136905775538359) (lf 7748263089678137262088) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 34636696838159) (lf 981891931620196380) (lf 9002956974950468698186) (lf 34636696838159)) (node (lf 17114325175) (lf 8043735265026314502172) (lf 17114325175) (lf 17114325175)) (node (lf 6241869853) (lf 747686057956655112) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658288700) (lf 6124958620587021942796) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 26940786647049) (lf 1144027563506122787) (lf 26940786647049) (lf 26940786647049)) (node (lf 4899512329) (lf 9372080983420424912926) (lf 4899512329) (lf 4899512329)) (node (lf 876579) (lf 1157560353694859278) (lf 876579) (lf 876579)) (node (lf 3326229) (lf 738668406630416398) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p43257 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd0c182872d122e1f3449887830b162d4c047816ca5b71eb44ef92db0c8e4b7e35e860ea5b71eb44ef87b30f5e19e496f8ed70f6233146638ee30d86322407f92daa5bf1ec43d785f90bea1abc36e860f07a2191c2094ed78f5a1ec466287b319861ebc2fc85f50c5a18bc6588ed725be186435786790dba4b8e1e88412a5bf3b5c3d687b319861ec4662862f196218c460e862d13be0ed41d786bd01fe0af496d861d05b14b6e3d987af07720ed433d81b30466010496d4ed78f5a1ecc66187b1198a18bc65887af25be3b5c33d867925c611a41e887af0f5a331c3d88cc519721b040b652e38f5a1ecc66187b1198a18c460e83b5075e4b8c970c1b305b13b5e96f87ad0f6233143d78cc70bea17bc30d84f319721b0476b92e11d5d204e3ea8812a5c71eb43d88cc50f5e331c64486c31dae17d42f784f31d5e32e4970c4db1c5d4b7e3d687b319861ec4662862f196218b42fc85f508261ecc3d786190cf21eb466187b1198a18bc65883d125bb1ac436e52db809a004296cce350e4a38a296bc3cb25ab180443e92d39246234a968c61d0cf54b3e2fa83bb076a04d26e2c16f16a505b66e287ad0bde0ebc1dd816d16a6055c71752cd80d610da965c1fb1899474631088b38d6247423e0c003116623b43e052c9906e1f6649187d8a58f47bc0eb52c5908248d691a83f2a5870b140d852c18f661ebc33c52bf8c9e1d0a95ec299036608a2598d2bd067a0ce459852bd96560d1c5b152bb8f5214942d185dea55b129495652b98bce121a95bc3a70bce062a95ac3552567066c0b552b183360d3c1b983bca5370dec0ec929aa5434a842b752af8d5a183a956c3d108294a8e1df849f0b6e4aa495185fd087a14f41f452ab8bce17a41de52a98b1a163c1f44e0b9c1638241de52a7887a1202952c87107394a8e24f8480a543131c26486b90ae52ea695080a9014e2ea2950cbd1014a318a94fc2290466189c0f8529d877e0f9a933c1b304651c7e38d92670e321ad428b471b8e36182438f529b85ea4a6635b82bea52f1f5446852958f9e2462949c93310994a460cd859d251f023c0b648b9926622e2466c7d3119a177a946c509225d4a2e1a392898b0e092c22788531153233c454528790a223ec49b493d927e24f2400c92710014a16898855722514a0e499885ea503150c3a04819921a206293fc61507cd39fe32987429b5b2b1c3618ac49b5736b46d583bc9cfb39f473f83bca4fb067493585f5077949ee359860ea4f3189c30752778c22183a93ac35305320ef2098c19d026106160cc8184a4e70f4420e52719c1a383c1de526f83320674558526d833a151409b526b833a04da934c19906ee06123f2c7e5124e2272933c60b0c52009c008521da43a20e2932c89f1161498e40e88c31259498641d925f921a1f9a92ec26924b114161e084448a03141428085de90d324fc434525b81fe420292cc333047d495e1ce88f911f621d292ac8b124a72434494525184aa0242927c6b10d6e3fda926c6210c1d492e35b860ea4931adc38e5247a3de074a67ac8d50c01309607f8f98984720f460fc8ed10051d662f785e701fe15c23a9c55924491d3e2fc83bb0772023407c47478f5e1eb43a3874f0eaa1d646aa474d8f661ec46128c1f0c5e308a3a3c7af0f5a1d1c677874d19e91d1e3a9874719d948b691683f0a48b230c44847cb908212ec3e588b6a48700840675241a3b220da91fc7bd103148f60b88152a44f1ecc3d89226a4771f2c44352398f96210291bc84107ea48d63e58892a4671eec44583f4a46305cc0a980b7102e48be49387e4a45b2244461883ea4571f040015229802e0042660c7b30f6218cc31a8cc0a44f18cc31a8d42a44b141c911c3f5244312ec90fc88b243b249c457489f921a227a909c7af0f5a484c35d876aa4370f3c90cc87d0f6e1ed63da8002a42f13dc65c52138f5e1eb4909860523cd48563e58834a427482c2f785e723d215bc908c3c1241f1aec307520d8c364822905c7af0f5a18248f352098f661ebc8f652078782006c22d83e8a40b4714456520380ca46ea8fbc7b30f5e47da8dec003237a06c23fac9230fe94806032815702a147fe12b81c6a3d7068c8f548b5918622d246cc8d90c0147f630084b911b323648fdc8ed116547e611a867aa3ef095c33d51f58f661ebc8f9c43d0cf147c613c823ea3df180441c892711a947b622c8678a3d709ac0eb51e98f5e1eb435c91e786661db28f2c1fb03a9478e00d8010a3c3041471751df8c061ecc3d885f90bea105432f51dd82ae043a8edc8d90c014766491882ca3af068c3df4815902a1f8649187e08f7b24343de51d581da00840684c838de2320a8e9c6ef1a6147463d887af05aa1b7a8e7d1c90875473646188a09cd739ac0fd8ebe98931ecc3d887ad189e31243458c0c8f7f10e444f87bf23971ef400151c9a352227a8e3d1ab11394716491887ca38703fc16051b1a36220e28e0c60111b61f163e387c5000546fe00191bd905a248c3da51bb82ae02128dcc021002146de0d18600a36b0fd48d9c88b23631eec3dcc7b9000546be30083f5235b23548d5c927111546a63df91a791ae180262cc7b10f5e316463886c318e5349e695868b1a4d469628b8716a347243446b51a1924e20e28cfc1a303ad46763d887af0f5a1c6c38b82a50c061b7a8cdc6290e31) (q (ReplayFast.packedGroup 6 0x76c13c485f8f5a1ecc54c92cf15fa06540378c4d00560a2c42f9303268a1f3c3f680eb01c6027499a5345851600ac3d687b10f6635641858533032a1e8c2fc85f5101a211448c812b083618b4104872b039a1ba499d485f8f5a1ecc54c8c4d05164b3c57e802b000a1ec46ac830b0a66065403787af1ab61e8c2fc85f50bde0eec1d780210046018442f80eb0fda1f3c406891902564cec374872b0e5218b436084131a6e0f440b5809290bf1eb43d985f90bce123c2438d2e85971eb43d98a990f6235649678afd061614cc0ca87a30bf217d42f382cb10be12542478499037e34bc6889347189a00ac0968d771022008401187d30902381c48f845b26764d1420953478bf217d42f38041082a116c23f42cb8f5a1ec43d98d59259e2bf41858533032a1e8c1dc83b505020a2c1438c81189a31540ed82cb025a20443e98e07123e095499d822b268b1ba4316872a90bf1eb43d98a99000a1ec46ac92cf15fa0c2c299806f0f5e356c2fa85ef07720ed49a08029005a00ac6888c4d19ee18b49a382290596315404a885f0d7e1b046628d3690bf1ebc3d687b31ab60d1c0d287b11ab24b3c57e830b0a6601bc3d1872d122e1f344268242859700a41da83b90f5a1ecc0158c4d268e08a40d2802d1a2233dc31687b11ab20c2c29987af1ab61e8c9a292bd194e1b0c42f82caa68f1ecc3d685e707760e9c01281db1baa063464080a517f94d163d787ad0f66356c2f783bb075e0d249a1c16b17294d060ca812d01d64cfe406891b0fd94cf62fc85f507720ed4118841b26054cee3d987ad0bea179c1da83a70a3a0bd499ccd45022a05b299bc55b1aa14cd63d687b30bf20ee41dd80fb153217d42f3848f093212546978d11037e120422d8414a66724fc4305331919e2042757cd9707fe3aba997c46f1d7d31a66348c7507d631f2996c02500214c661a4816496a71b0c5a952eda6324bb42018eaaa62b3a4472a83b5074e0bd477482e502d92bfe3d987ad15fe18bc98a4aff8f661eb457f8d10a6571ecc3d786110cf54ca62fc83bb077202f407c53278bbe4c96406891b11914c8e3e887eea64324fc413531f825a4bcc0b2531d924e242a98dc6210dbd4c661ff92ec835306a498bd23b07994c5631a8c4ca62718840e44aff8c6230c257dcaff0dde2bea988c7af0f5a1ec46ae87b31ab617e42fa841d1a2a18bc0168d92a61f1bbc6a2530d8f621ebc3d68d5d0dde352a985c5df0e5a4a544645309817602f4642868d1a654c1e17a82bca60b0ee41da83af074e008c93e53038f661ec432e87ad1ab22bf46268d110c6a00c46c951e18d86478242fc72d10be24cc48b5301881e0f9297fc3cf247606ba97ec4f525f703fc00852f98f661ec4313821b0cad4bde02280470cb91f563ea87f29cef1ac430743ed87da34668d686009a2f1ec43d785f50bde1b7c37086af09e933de2fc85f50082106a648c5f907760ee402980fc93e7234c30041bfa5ea324416187af0f6619fc12087ad13e61ec468c8d1b1a2e17e42fa81bf0d8239dc96086110c361edc317841319ed1ede73987b71d5539de3d787b304ae19fa0dfcc910f5e1ecc33f87ad13e61ec468c8d171cee06fc33c4c918f5e1ecc33f87ad13e61ec468c8d1b1a2e324497a86c304ae39de3d787b30cfe090473b92c10c22186c7718eaf0c5e18c41e5923b03594bd63d987af0c3219e2979c81f1266202a978c7d111f14bbe1da83af0cbf1afc16c465d8cbe180c32e52ed9b0a0ff46c952eb8e5a101c48e889791f6225a373c6190d621b7a370c6e70c0a1b82974c60905794b9e1dc83b5045608c4972c01523714b6e96d8406a5bb1ecc3d881bf0366197a96dc3c509f94a3e3ea884aa42f08940e34ed78f661ec43d786130dba182432a4e7b8f621ebc30f92dc9b8b095404a4cc587a213f265fc3cd197347144444cb18a1e32fa56dc28f093603aa0b6c7ad0f6233143d78cc70bea17bc76b816d0c36184430c8ee30d8213f465c416d8f5a1ec466287b30f5e17d42f7867902da2b6c295852f197232c4661c3d109e932262ad8eba983b0a3c24d86a296a70d0c3c14adb82da1ecc3d786790cf61eb42f783bb075e322456d928f16a52b6e76b87ad0f6233143d98cc30f5e331c3d185f507760ed42c583490f0629f4498839306120c2c3e68c1d15b623d409c86a300aa125c6584c898f5a1ec466287af198e17d42f786bf0d82485a53ec3490b161cb43c189df922e1f0e499893082db1ecc3d786790cf63b5c3d687b1198a330c66387a30bde0eec1d7816d183a0c2414687c313be1cb448b89190f9a1f3c49888f70d46174424d878314fa0d240468dc493bf1eb43d88cc50a664b3c56d47c38f5e1eb43d88cc5198e0ed41d786bf0d8632248fb82d88f7717e41dd83b9011a03f23dbc3cf110e48540d8416d8f661ebc33c84470cf6090476b87ad13ba277c3d881f302da1abc36e86df0c1e133c27682c3036603fc16083230f86189c31287b707720ed41d783a71cca39ec8f487bb1cf91ede0d4882d10661edc3e38837110a0f3c0ea8e828f8739cc75587c3035148ee4198835918622120b6c7ad25b61ecc3d7867b076a0ebc0b692e119111f0e41a923b079d1eee0ea8661107220f43dd87c3124a243c3af86f90a9613fc266416d8f5a1ec46628cb10a5e1ecc3d786790cf63b5c66387a30d86) (ReplayFast.packedGroup 6 0x1f1c3e689310f5e356c1a4858b0f461e0a71fc02b189934463d687b307760ed42fa813915fa040465385f9077202e407e8a991a224c0c71f81b300ee3152965cd110f5a1ecc2fc83b9077602e407e8a990bea0ed409c8d77005a2bf2944c7ad0f6624c43d78d5b0692162c3d88d590f46478636087829af71ecc3d685f507760ed40818d7a9c7f1eb43d985f907720eec05c80fd153217d41da8d6f005a35ee09c8afc88971eb43d985f907720eec05c80fd15321f1c3e688a50f5e356c2c585ef0bce35ec1e283d1037e01e424a844b2426107c6e88573266d35ee2fa85ef23a213f23e3c7af0f5a1ecc6ad8349032602e43d88d590f4617e42fa85ef07760ee440589170f8e329c9678afd0a660c2c09581290052040c07e8d37153200ac0168c4d1a2238fc0d281b318aa01dc8f0841d1af613f28f0c287078a0f440df8495251138fe3d183b9076a0ebc16c82331af71afc316872c8f8f1eb43d887b31ab2202c3e387d3a59e2bf23e3c305032614cc080812881731ebc3d687b31ab61ec46ac806f259e2bf40ca853306161f1c65380b90fa621862f783bb075e05aa124c61f0dbd02ee0ca858b02024c6205cc7b30f5a4b3c57e882717fa044c6a28249017602e451085f50bce320497d85188f8f1eb43d98249017228849678afd0176320400880ff054e1f1c430816c9a2f4bec27b4cf7a5b238ba640c7b10f5a18a417986b70e31211e47d8846922b065498f48618f5a1ec43d98d590bea179c72c8519261d217e3d887af09da1abc36e481f873a04ac43987d792362032124c7ad0f621ecc6ac92cf15fa006400d80c50d7e0c2c29987a30772004c1da8249046618b439689190f9e21cc48a87d710c2184c68b882717fa02ec0e6881f02da04441b482e6818b1ebc3d687b31ab61ec46ac85f50bde0ed41d780c4904f179c1dd83a70311207e05d87ad0f621ecc6ac92cf15fa0c2c0ca87af1ab61e8c15281d919e6320419e8361073a0a0413e8a99010e3152124c01b00264b3c2fc85f504911f4e5ca858b02024c6497981288b9b21cc1ce40bb8f5a1ecc9678afd017602e451085cd00221ebc6ad87b11ab217bc1dd83af0f8e329c36187d3104e38ba3e9d2cf01761eb43d98afd017228842e680110f8e1ec43d785f50bde1b843e986df0c3e03fc27a47d38f661eb42fa85e7076a0e9c35586af05ea146499c47c78f661eb42f383bb074e0a9c0b6818902222ff22e6d2cf0bf217d41dc83b50032004c00d82290493105498140c589fa0b6469b91e1194d02ee05c87ad0f621ecc6ac92cf15fa0c2c29981950f5e356c51087a30bea17bc05d8029002604ac00888110fa6247c062862d0e5a1afc3608d3701cb03fc27b40c58f5a1ec43d98d59259e2bf41858533032a02ec014812b10161f344268e4307720ed472880c504564b2c71f40c58f5a1ecc03787af1ab6069412a8c55068e092205dc3a701760ee413c80c48177390c96785cd04d2039499e80bb0c2e47da072c09d01721eb43d887b31ab24b3c57e830b0a6606540378a1f0052004c076812b1532015c02c880d03e60fdc3e781d30fda20fc07287c7091e22441f845cd8f5a1ecc64080c5013a1eb43d887b31ab24b3c57e830b0a660654037802901da04ac54c880d05021f3c3f680e2818b02ec12a823a817735ec72187b30f5a0ee41da82291c7e07e462640b98f5a1ecc51080c50b9a02ec05e8d2f017211bc724823b011a110205cc7ad0f6603149678afd0b9a02e45fe8021004a4cf431687b11ab20c2c299819500de1ebc6ad87a30bde0eec1d7933b02221ba40b6872b122e1f3440f816b172a162c09e931919e604043e8c2a5194d17363d687b10f6635642fc85e707760ee41d380fb007600e40c68aff0cba2ff4165ce5102e637da062c7ad0f660ee41d38a9910be03140148021004601046888499059618b42e68279190117363d687b30bce0e9c1dd818d17fa1ec46ac92cf15fa0c2c299819500de1e8c14080a501d637643f6933b0f9e1ba448c872a85971eb43d98a9910be03140208d110932008c01483b9076a08ac0d287ad0f664b3c57e819500de1ebc6ad825518aa0d1c143824301d6213449987ea818b217c3d687b315324b3c57e80c51a2200b41658d730f661eb42fc85e7090e11dc69742cb80161ecc3d68a210f620ee41da802525ce35ec114933b0c2e189432a40c590be0b2c3d687b315324b3c57e85ef07760ed41d78cf70c5a4cd404e80250b9a34bc2479349190203145fe87d1050e315495e8ca7104f04049a147d18f5a1ec43d98d59259e2bf41858533032a01bc3d183b5074e039c3f687d10f9e0da441353498f5a1ec43d98d59259e2bf41858533032a01bc3d183b5074e0a0407387ed0fa21f3c1b38827923205b439586e905e9173699a8025013a217c67b862d0f5a1ecc9678afd15320b2c3d88d59061614cc0ca806f0f5e356c3d185f5018e03245fe8c8106da0a043e880e701c6173424a8123037e060c95688271a6e1f5c36089150e591f463d687b10f6635641858533032a1ebc6ad87a3076a1fb43f787cf0fa2246443a872d073a1b0c1a38ca7257a315299ac5f50bf2105499a92b910be1eb43d98a990f6235649678afd0a66065403787af1ab61e8c6979347190202a414080e708ea11bc3f78def0fa2116c46581bf0b0e177a9a3c3b9074e))) (q (ReplayFast.packedGroup 6 0x29b43868cc7054e0042536c7b10f5a189438b4a218f5e1ec41da82cb0c321ecc32e86550c12189c36f92bd2655140628e870c85970ebc2f783bb02d60b2a225ce510a123b42165ca210f5e1eb43d88d5d08962e6405c83bb0bce0e9c010818d17fe140468a862f059514062fc85f50a02104a510c7ad0f5e17e42fa8a2108363452510c7ad0f5e4b3c5808727078a1ec46ae830b0d7e02e43d1862f092e29b471447278f5e1eb42fc85f5083a4bb468a444b8f5a1ebc3d88d5d01720eec2fc85f5076a1c9c2258139083a2c0468a862f1c5229b46c9444b8e4e1eb43d787b11aba02e42fc85f5089618bc2098d1488971ebc3d68afb0e4e2e6451483bb0bce0e9c7148a21020634e42258013002213040c48d55027e2ffa225c7af0f5a112c5cc4afb87760ed42fa87ad0f5e2bf2510c7af0f5a17d42f784f5144234e2393c7ad0f5e1afc3d88d5d01721e8c1dd85f5076a0f143938d1515f600a424b830b15fb04d45804afb81721ebc3d687b11aba18bc7148a99877617d41da81391b262c04536c1231ca11c9e3d687af173217e42fa841b0a031ebc3d687b11aba1404286c3090616314402a8b008a0300a441286bf0f5e1eb43d88d5d01721e8c2fa85e70e4e2c0429985010c6231440298a9b051e126c54c87290dd214546a5850d1a360f4469c810314da3882286c1930b1201e407587f30fde21ec47d88d1101e177c286812a953302e424d828f0f5e1eb43d88d5d0a66064c48c891f1236233c3f6881101d604b403c81031a360f4469c45018f5e1eb43d88d5d0e4e2c042998029104a064c35f80b90f4617d42f38e291da21cb40818919123e34e448d88cf07a223244088d1b0256124c2c485010a2e352a393c029104a064c30c86bf0f5e1eb43d88d5d01721e8c028805515363144147849b0c623b445368ee50e4e1aac48c86dd12360f443f68d1b00f203aa536c7af0f5a17d42f386e90a0e14546a54497892e18bc29792ea94a7090404c4a219c523aac26d8ed092631c6c38648bb8e1a331a438c6ab0c26217e312860e909b191c30747d18b164c643e88782904b187c42f470d8f5e1eb4986870d1a951f4649c87cf919e20923e6cedf1d4a198496b47c78f621eb457d470d822a3962292c6190c1d037606e8b9116ca052459040dd81ba2f3c09f8cee889736fc0ab8e28837f495c35140dd828604f45fc40c5818a294c03e8a6c818b01e403d8b3281731ecc3d685ef07760ebc05c80c502de2e52062c7ad0f66031469b87b30f5a17d42f383bb076a0e9c0c48bfd027a04fc679844b1aa1031606287af0f5a1ecc6ad83490b161ec46ac87a30bea17bc2f383bb076a0e9c360852b03122ff409f8d510ae615bc3a284b10efe24d43e788bb09c6040c29240c58f661eb42f383bb074e06245fe80c5027e3542062c7ad0f66288406e80c5037d112e2258525826a2bf20dfc1bf0021112e3d687b3074e179c22583bb03122ff43d78d5b0f6235643d185f50bde14cc1858113022235140b684bd0a3215c437487450a4a1b0c3e845258692162c3bf89df0e5103763d687b3074e179c22583bb03122ff409e852519e503163d687b3074e179c22583bb03122ff409e8cf302ea1ebc3d885f5076a1c343e38d37026a037457e8017022203140b682a50dc11f1e3d687b3074e179c1dd818917fa17d42f783b5026a2bf40898d45097a0ccc2b8470d88961ecc3d685f50bde0eec1da8015003a04d457e81131a8a037469b865f897a13d206ec7ad0f621ecc6ac83bb076a17d409a8afd061617e41dc80b901fa2a643d78d5b0692064c3d192891af61f346d28d7710e203741ce45258f661eb42fa83bb076a0ac40b681350cbd06fe3d687b3074e179c22583bb03122ff40b980b914420ee41da83af0e1a14940df844126522a6403c8da10042009493e8d6f045238fc57e45258f661eb421e85251a5d1c36225817301721c346d081571ba91c363d987ad14420ee41da83af074e0084012927d15fa4cf408981112676185c6a2816d0c4a1c3430745258f5a1ecc1d385e708960eec0c48bfd027605dc05c85f907720ed41d787c7126224d43e687cf118e1494010802501fa49f41148a9915fa31349a293028a4b1ebc3d687b31ab6162c0c980b9143e1ec46ac87a30bf20eec1dc80f91532123c00185df0f92149429792348f8f1ebc3d687b31099197e0888afc88971ebc3d687b31ab60d242c587b11ab21e8c1da83af0f8e1f34498844b16a61e0c32f8ca6818f031c95b484d9ab60d242c587b11ab21e8c5a9878325de329a225c7af0f66187433c87b30f5a1ebc6ad87b11ab20d243e387cd1262162c3d187830d8234dc35f844b0bea17bc662444b8f8e1f3449887af0f5a1ecc6ad83490b161ec46ac87a30896478469b47d38c460f9a225c7ad0f66381c426844b194e04043e9484d8f661eb43d88d5915fe1974728444b889606943e387cd126221343d787ad0f66356c1a4858b0f4606cc108822518aa344496586bf0f054b2e3d987ad144217d42f784f701fe4b9a688c7af0f5a1ecc6ad8349017217e41dd83b901f22a6403b82870485112e3e387cd0f5a1ecc96c86bf1a224b2c3d687b30f8e1f34944844b1a6d34463d987ad251234dc2fc83b9077602e407e8a99114a1ebc6ad858b0bea17bc68884fd078a0f440df8079092a113a96cc7b30f5a) (q (ReplayFast.packedGroup 6 0x17d426e82cb1da200743e980ff0022008420d449380921ebc3d68a29092612fc1658e29003a00440108a98897f00e42fa85ef01c9124e024809d00721ebc3d687b11aba28a405c85f90bea17bc31786311a2a314420d83d107ae0104029802915b6346c0088a9b0926065c07487f310f6234427b84bf0982352c6aa857b25751fc630d83e68e1b09d411f450d9a72040c5cc450180721ebc3d683bb0bea17bc1da83af05b204e438f84fd19522c0471781051a710b2e01c8ee31ce61ebc3d683b5075e2bea0c0cdfb1bee1c946ff409b8c3a47da026c7ad0f5e0eec1da85f502722c0401c87b11aba02e401685011b2e22ec6bb4049809200e43d787ad14520eec2fc85f50bde0ee41da83af009a03ec54d809b059604e40b78b01173206040818d171a710b2e04d87ad0f5e17e41dc83bb009a03ec54d85f50bde0ed41d7813902de2c045cc82cb003a14340c0cda51aee03646ea416388b6024a04dc7af0f5a21845cc806f0bf20ee41dd804d01f62a6c3d88d5d017217d41da81391602060416583c50a023454386802b18a2026c0b1470d809a1c346b945018a66126c14781970c5e00b407584070fe621ec44d42cb8f5a1ebc1dd83b50bea04e458080390bf217bc20a84fd1a2a34e401681031aed060601c87af0f5a17e42fa801b0032105438f8eaf1a29058e3868dd4809b1ebc3d687b11aba02e41dd85f90bea17bc1d780290a0218b431786311a2a314456d841300aa014c0268b0115360654185853309360b2c07593410fe21fcc3f788cf10f623ec43b88d1101e04ac0b1816b013700e43d787ad076a0ebc5cc8103020234e465483d105b206cc04d41638f5e1eb42f383a7077606345ff87a30bde0ebc6d0816f02fe06045cc839d02c6177a165c7ad0f5e02e43d88d5d0a0218c4628881104220b2a408c06f01721eb43d787b11aba14043178d150c62314402a8b010c5a0ee41da822b0a1a00e43d787ad0f6235746408cf68a1b00e43d787ad077617bc1da83af02de0b645cc8101195114063d787ad0f623574408850d10222b6c47b840f0a021eb43d7802916ca23fc43d884b11f223ec48e87b11aba1e8c5998c5100aa089458085330e3e1cb25b2c0b90f461a8a599c209039a0b2a590c7af0f662bf6120867e8bab040c2c289148a0300a401c87af0f5a1ec46ae80b9077617e42fa85ef077217542e8849b09262a6c68d80f900a60144046808b00de31445808c5717320c241a289150206140257dce2905b20b146544adb81721ebc3d6828d051e31440298a9a9023204447bcdf70e1b1ebc3d685f90bce11dc38648bb80721ebc3d685f50bde0f14270850090231ec43d9865d04360b2e2fc85e707720e9c165471f80721ebc3d687b11aba17d42f783b5075e0b6427e8ca90d8a34e2386c4871a65140627e8d388597121c13c87af0f5a34cc40880b8809322ec3d687af009234ca0b0c8cf0fe1012600580050f5e1eb405c87b10bea179c1dc83a70d1a321413c930503c6008c5808cc70e3e140201cc7af0f5a1ec46ae80b90f461afc165862d00924b3c5808195061614cc396891912361fb40b0806f0e1a00e454d828f093603ac0158c51117634cc9a38810917717e495c40398f661ec41dd85f9077203ec01d80390cb91c360b0806f0f5e1eb43d88d5d0d7e01249678b0106160b2c31687a30a661cb448c891b0fda065405c809d0a5e4c2454d452f851e126c07341618f5e1eb43d88d5d0d7e01249678b0106160b2c31687a30a661cb448c891b0fda065405c83bb0bea17bc1da83af02de2e6424b8a9b051e126c2978161013a009407380e900ee01e4016802b18ae346c68a8c51257a4ab437041618f5a1ebc024849715364b3c580870d02c120463468c848e1b1c3406c8dd502463762386cda5024636a20b0c7ad0f5e012424b8a9b0a5e02e424d83af0bde0eec0b78b990f62357435f92cf16020c2c165862d0f4614cc396891f119e204448c891b119206542f383a71ae635bc6bb812b02c2177c0c6818117fd14be05c828f0f461ebc3d687b11aba1afc02492cf16020c2c165862d0a661cb448c891b09361fb40ca83bb0bf2179c1dc83a70052008c01080e9031a121c13c8bff1a6602bc6424497877617e41dc80fd004203e2024c2cb0c5a186435f87af0f5a1ec46ae87b30f4617d42f383b5074e1c3497c8049092e4b3c580830b0a661cb448c891b11ee14bc64886570c4a147417a88ba8a5f18b405c87af0f5a1e8c60e8a9a892f1ebc3d683bb0bea0ed457e806f0e1a00a4165862d0d7e1ebc3d687b11aba02e43d18195061614cc396891912361fb424b8adb1535125e3d787ad0f623574299830b0e1a00a40ca86bf059618b43d1872d123e233c408812b009218643d983bb0bea179c1d380ed00a6063432b8bff0c4a044c28e8d4a80931ebc3d6804900974b3c580404985961c343d887af1dae1eb468a804900521afc6ae8a2901721e8c2fa85ef0616125c1e292fc80931c34165862d0d7e1ebc3d687b11aba02e43d987a30096345432e852f009201145808a9b06162bea025c7af0f5a0b2c31686bf0f62357405c87a30096011c5808a9b061614cc57dc72d1232246c510c8f718391c3651085f90bea1c3420a83d71cf51c3651087af0f5a1ec41dd83b50bea04e458082cb0c3228a42fc85e7082a209428b86b10dbe) (ReplayFast.packedGroup 6 0x8fc330878d064633cc2228def08de156c6954cf38a9633c63af91a9125133be0d191ae99af055c03f4cd588da1412622c7b30f62342c6a686351889302e3d987b1181533360d192c68e9b182c3d892e715f61d3463386330c623332665c09b0455331e745878d0a0e15646a04cc1911a19843c6890d11d21a7265bcdcd00ca470261fcc7b187d32ce305854b0aaa11146f74caf8d1634b25cac7b30f5a2e546354cad84d24b1a654c7b10f5a02e46a4862f1a11329e6598c918dda3482642c7b30f62350c3768cbc95e317d42f784f707760ed409a85e70a2a3b6c71a8e591dd213742848be7196e04445784c8398aa077c63d8c0795fe301c3458c3c98f7141c2878e4c987b1ecc61e4c558c16004430486030f621ebc2fa85ef07720ed41d782bd03d206e462a4c69804a0eec2f383a703120352633caff0f661ec4580874b0e9a33c431a8cca96031ecc3d887af160131966048c0f0d31312e3d987af039e1a2c62587491889317662e8aff0e921e3461f8b9898c7179c2fa851d0f5a3b94728878d0a1e02e463e86f90d1a244492283f498bf179c2fa851d0f663b9c7798e5d15fe143c43e8c3d987a489c6814c5d98ba2bfc3c68c3f9db6142472c4aff8f621eb405c8aff187e18cc6894c5d8f66310c3c68edb097622bc493888b07ea0fcc34492271879315e3af92550975315694f801709ea1b7416c4c51980e1ecc3d68c49182211b41f58c690d123192624ce430a123a2a608c1d7107e2104461886d112223c41f886990c5e18cc6244c078f661ec46034c0f8c6218cc6334c098f5e1eb46088c0f0e923022627c1231599302e63f8c0b0c6a3192621c7b10f5a02e46a48631188521f630187b30f5e1a241fa88890cf2116449184471d6e21f45144c0798f6301c3188c78989b18243d887ad0bea179c38d82c101fe145a60dc8d9097530663d987b1183233046568631195d30663d987b11832306c3178c16988347bc0ea4c35986a30dc3178c26987f1ec43d68aff189d2ffe3c6869c8fe71ec43d687f297fb1ecc3d88c7118de18bc6314b998f5e31049138d06972b34943458d1e8fe71fcc5ca86ed0dd631725cac7ad0f621fcc0b686ef18f9239e49388e6972318bc61f4b659a7e1d2c6a04b338c122a661da83a71531237646e860096433afc3058e6b03fa4b946c64b019aae312c31a8d0e95f7182c2fc85f50826106c56dc02124512a6e3ab875100712a6617a82c094e71d2c6944a6d8f5e1eb46698cd70e923352514c3fd0795288634a868d017124c60d192469233246453380af14e5246605380a9175923de3d987ad17ca2f7c3458baa917718048d683f091370ff43f3cc6319fe1a2c67c47bd97522a12063c173016e000c3de87e680c30eec063405f80c2001402f48618326040c183812c909700b414380772681204614d80f8901b16e43d047f398be320c63d4419895e0a8c07d4417882e17cc20c47ef893a4a9a252c4a50b1e17f2393c4ad01f11c7e36c85970f1114ae3d783190da61cfa0b7c19b02dd143635b850181fe1332260c3490f0112fe359885e8597005c30a930080930c44024416b8c360f9209cc61b07d1039629b85bd093e17f2029c193068a01dc0b2404d800648fc0a6404b861614cc2ef93250251012629d813480731eb43d7804b009a012409c802100a600e43d787ad145203947178011002a1c7a026c05300721ebc3d683bb0bea17bc1d784fd009a05bc28641398f5a1ebc2fc83b90776013407e8a9b032e014c3d88d5d0f4617d41da813716020c2c29993110c5a04e448d8919101a1cb40b58d15005a361445d812c82d717d42fc8053082904e63d687af0bf20ee41dd804d01fa2a6c02993110c5a02e43d18a20809b12fc02487af0f5a28a41dd85ef075e01340108011059605aa026c7af0f5a00e42fa80530bde13f469c83bb0bf20ed409c8b01009a2e640818e151aee10541ff8d14809b00e43d687af0bea014c2f784fd1a721ec46ae84c10d8a32a4280806f0bf21c9c20a8d1525ba013462b8a9b01162c82260c7ad0f5e0eec1da85f502722c0401c8d971c5e048c72a44bf80a6004c00c85008597014c01c87af0f5a17d42f784fd1a720394081804a81cb1ebc3d680390bea014c2f784fd1a7238bc70a84d901fe3882029c05300721ebc3d687b11aba0eec2fc85f50bde0ee41da83af002e006c00e816f01fa0b6409c8b99153632a458081011c5e35dc362802d1a720f5c68a40538f5e1eb451480e500221eb43d783bb076a01242fa8021026e2c0401280530c2a289c3d987b1074e0b2c16d82f50c4a1adc32b865514da07cc1fb84ff097e124c72181231b0112fe7078493a58a0752165c7ad0f5e0eec1da80490bea008409b8b0100a61ec466389310f621eb42fa85e70a2e147435e86250e310396165805300721ebc3d687b11aba0eec2fa83b501ca38bc2078139160212fc69c86c519520a9c4138cc71c0e04445ff42cb80a61ebc3d683bb0bea0ed4072840f02722c0425f8d39020621845cc40e580a6185401c87af0f5a28a42fa85ef01ca0f9a029c049013a1ebc3d687b11aba02e41dd85f90bea17bc1d784931a7214ac165862f0c623454628841b00a601540148adb15362c040cb849b01d20c2c3f788fb101e04b4081816b82d62e62165ce290f5a1ebc2498d3900723b8c0248a290bf2)))) (q (q (ReplayFast.packedGroup 6 0x97421e8235092d1d3607f86250c1618241dd85e7074e132426781890e9a3a3c0d187bb108208f494c82c30c061ecc3d78679088e1eda3ddc6030f661ebc11d867904ba10f424bc0d5092e034a3a6c62515f6182c9738aff0fce1eec4208c670d121d32420c6030f661ebc8fc474d95f6182c9738aff0c061ecc3d7874d0e9619e4904843d1d060ff467e47bb8c4a2bec30592e715fe180c3d987af0f76302c34491f317f91eee57d87ba8fcf189457d860b25ce1eb43d8871b05b619840d18cad03462bfc3d687b10e360b6c33086250f76302c3448c108f772884420843d0f761f9a420c6032581112e030862507ce03fc57d860b25ce180c3d987af0a1a13fc38a8c4d089647e430584430a0a11b41d385e70776062431287b1075e08ec94886611a363a3c1fa888d121a23a46328aff0d162d9462247b78482180c04d92090f6d112e1f380610c16143438a8c4d0c061ecc3d791f90bf201842f3847f074e0eec1f3860b031203fc3128afb25ce08ec06a80d30f76125c04487e7166611bc6048b211d0d0f9e2f385ef0ae201841f3844b1d323b7c42085091cb921060d1860b12523b2c282844308da46d403284611ba1112e2fa85e70a2e112a40bcaff18321a2c6258c450ab23a2a225c62515f6182c97387b10f5a1c6c16d88170a0a110c2368841047e1f341348c49089629b43a68c67153618bc62348418f5a1ec438d82db0c4a1824152919d108231240d18661089632b433081a3074e179c1dd8189075e08ec60892910f621eb45b88b990d1600e457f8d53172632925ccc7b30f621ebc6a78c45194635345c9c6c31dc52dc65b28aff0ab23b425b2c7b30f5e1a2c3a48bfb027e2e4a599c7b30f5a2ccc685868b1a192cce3d68b3316e204fc5eb4b338f661ebc34587491a1d210631286030f661ebc8fc8840914348dc8cf48418f661eb46038ed10ab231dc6a0868b1a75205e1d385e7077606242fc847f166631240d1866116ca09a440b919f108221b4478883f1186228433087b114da33dc34c862f0c6630da5b2c5f90bce11fc3dd87e7265e288462847e78f661eb43f34b338bf2179c23f874714e64cbc5cc8aff244e1d2461d4a738f5e1eb46918d250e9234723ddc60b0c0608ec06a80d3000a00843dd83e525d91d1e3d787ad1a1234043a48d0687cf179c2f7857100c2189430486030f621ebc3d683bb0bea0ed4003800b026a145c38d82db05620a9c11f86df04d213dc3a3850508da030c1f38a6d1d3231243e64a6da45a467a1f3c60b0c060fdc1f3805925d91f363d787ad16ca2a6c673874919c91d1e2fa85e70a2e17bc2b885f908fe1d1c74c8edf1cba3b2c284846f0cc633ba3a3c7cd1892467c420886d11e21d1c40bc46f1d76142472447478e8e1ebc34e8a6d153629ca3e6c7b30f5a2d9454d8ce719c61a246684061966609a41da83a700c20bd441387590bea179c40b85150c12180c3d887af1a0630fc3e6850508da330476d8af10ab21b7c1558b64998333041fa4d29921a23a23e6c061102e30fc3ac85f50bce14542fc847f0f9a3b1c76d846f1a27155c68e47cd80c2179c40b8c3f1a061d642fa85150f5a1f345b28a9b0f1a339a3e6c81700c20aac3e64b33876a0e9c03082f5104e205c30486030f621ebc11f82ab0dbe2bc43e6c5f50bde18243d786030f621b7c27b85e70a2a1eb46818c3f0f1a00e498a8d350d8e3282030c0610c061ecc3d791f91665018640b862b0bce17bc2b8823b0bea14546818d2900c232dc30585e70bde15c422184470a0a11b41208603013648243e64cb78f5a331a3e6c7b30f62068c33087531cde1f341fb86010cba234c0f98137924620b40d640618a0a0eec2fa83b5074e3b6c3308559196e008403082f5187e396409b8bef1976044457c4cb79d2a068c6898cb69a5317d42f385150bf20ed41d3847f19c20bd461f87f314422e52670c7b30f5a3b1c76d846f0aaa3382681c5e70bde15c430486030f621ebc7798edf0a0e2a64282846d07ea222c49388af096e133c36e8eef09b2482475b4a99953211bc7654c478c66311a54ccef31dbe3b2c2ab9224902f180c3d987af102e47e430480ff153120968d0887e902f182c30480ff1a52133431588170c16180c0088d032581205e305860901fe34a426685ef0bce08fc2b98323047618ac2a584c90f661ec42fa83b5075e0e9c01082f5057a4af432e91df07ee4ab4412844105b211b412a83f11116249c40b89251a5e19846998d378f1a1d7a699cdcd240238d2697ce3924023742695c0d7019d34a62f385f50a39346e282846d07ea345e445892711aa345633091b69a0717bc2f38573087a340a689c60b00220ee41da91e30026006411491de9a233b2c494c46f1251340e11d860b0f661ec422080d125ee1eea67bcebf19e719940368c7f8ab610ea494c06d2369235e2fc85e707720e9c7018de719e6189413c84871bee08fc67b854b18fe0c8c33086251bee068c3d987b10f5a1c6c16d860111aa235c493890d111620e449481d703aa1d7c510868b07e218d46964cf78c161ecc3d684451bde11bc2ad8ce19a4e31b263fc4ff047e0c8c33081a30f661ec42a5860111aa235c493890d111620e449483f507e61d7c510868918fe18d40e94b658f5e1eb45b28ce099e7380c6ff8de70346182c3d685f90bce0ee41d38279090e) (q (ReplayFast.packedGroup 6 0x104a01cc609076a0ebc45d860b0eb203fc02081e10022077c15e81b90772189c11982d90026005c16085e70bf200e404e848703ba18a41dd85f50bde4bd495b846b0a3a1f1c23b83bb013a4adc47b8b6502e63962020c03908ee1d3c01c809d074e0ee413c823b0bce17e424388bb03e61ecc3d68c7518de26ec46080410c4a3a543419246808300e404e83a7077209e43ac80ff1176182c30183b5045608c445981b3036a31640088ee300822ff2460c74f007202741d383b904f22bea3a7ca21077600e404e83a7077209e495b823b0bce17e4243875901fe22ec30587b30f620ed43a78a950c4a08ac1188255036a03e400888c100822a141358e8e950b2dc40528a850c5e2a4a5b8cbdf0c5e2f4254ac26b1d291d3e1d383b50dd20bd43a748c197c2029454a474f807202741d383b904f208ec30585e70bf2121c90585ef0dd22dc42b984410e9e0eec95b85f50a3a2d943d887ad118232446924b718eb203fc30586090bea179c3dd40c780d2031a5b2c7b10f5a2d948e9816c96cb1bac3788cb495f7179c2fc8039013a121c1da83a70dd20bd45c848bb9176179c2fc8039013a121c31486270eb203fc57d8b7116ca3b925b8d20b1176189c5b88ee70f1a00e431384770bce17e404e84870f5a0eec95b8b9317c92dc645d875901fe2bec01c809d0bce17e42438b6588ee2a3a57dc6270c1617e42fa84130836008c91448bb807202741dc83a704f222ea54dc7250ded2a3e3d98afb151e18d43188cf8951f1ecc3d88d2d0c6633ea536caff0bea179c1da83a70a3a0bd454787e691772a6c01c809d0bf2179c5b888bb1d2a1894243847714da3a3a45dc75923d200e40d18b7115361ecc3d88b650c4a197477983f708ee198445d4b658bce17e401c809d090e0eec95b8b6514da2eac5c9c1731ca12d9623b803895372dc401c809d0f5a17e42f38a9b090e11dc63a878d24163a6254dc75923d200e40d18b71047e027430586090c061ecc3d887af0bf217bc2f380ff16ca197424383f717260b6c15281d70dbe20fc54d88c30ae622442208b9909fe0fca5ccc7590c1618242fa85ef198a13225c9c5e70bf200e404e848708ee2e4662d87b10f5a31d43768c7096e3179c2fc8039013a121c1dd92b716e211dc47b81731c852dc6135803896cb1ba43154b3387ea1bdc447890f91da243a0d8c1a1036124ae476892a951f1bc460c4a6d8f661ec46028c710c6231ba3e3c60b0bce17e401c809d090e110430187b30f5e47e401c809d047629b43a787c717b602945474b21994e34923e3c0a9015e29923acc5f50bce1f1c31485150bf200e404e84870c12482c590823f03ca0b043ac882708ee30fc6688bdb02923472590d20b0bce1f1c31485f90072027424386030f661ebc2f785710a0a11dc58091f90bea179c28a87af0f5a2e5463a8c7318da1d2443e4b018bce17bc2b885f50a2a1ecc3d68269172a21f42258d2692831ec44a04afb8f661ec461a487d90fa3bca416c82d1d292bc677285071da12a6e2f385f90072027424387af0f5a11dc63a8c7318da31643a48eee94db1ecc3d68c6b18f21a2463e47c78bce17d428b80390f8e179c2fc809d090e17bc90583a7077209e411f85710a0a11dc30487b10f5a1c6c8ce8a6d054a2a6c6368c5908963bba54dc26b189129b62f385f9013a121c23b8b949283302c6078c0d0c5e300a3e3c7c7007202742fc85ef0bce0ee41d3920b1de6121c13c85710a0a3382485c5ef0bce15c4539482d8a0e3a2a3f3c7b1105a1f9a46bc2e50ea63932460ca7b014a2ee23e3c039013a0ee41d382790f8d21f62838ede90833a641728e5c8f8f0ed41d382f50f8d20b63d88c3d244e2e423e3c5e70bde49642b885f50a2a00e43f9826b196e3a62030cee70ea63b4201cc6090f5e1eb48f380610c52189c30486030f661ec43d7803901fe1f1c7018dff0cc21e3433d809b048237840d087a30c020b0c46a86df057a249c0c082db12161bd23e3c0610c0617e42f3827518d211fc8fa87c68fcf30f4682863118511f1e03085e70c1600e407f86290c1217d43ddc51d09991e8e0d8860125a620b23a6c1a125fd00e62f785e70ae2018431485f50bce14543d685f90072380c2438dff1be632cc3c685071a8100e603086290bea179c28a86270bf209d40128c6908fe00e462a8afb03be317c3a68c5d1dc91d3662a82db0c5217d42f385150c4e320c6314039847e018431485f50bce14540e686090c061ec43d782b10556209c36f92cf15e21fcc01c868b18f6321201cc7ad0f4600e405c816d0f8e0a0c1b3819505fa09b442d88fb10ea219c1ce82e706860454650450d85861b7a24bc78d02da2bfc74782e51ca1112e2ac8c8887cf179c2fa85190f5a3a646638e9480c318243d787ad23ce01820d4c54b0975018646b80610c4a0f9c07f8afb0c164b9c25886e90f460eec2f383a708963a647738aff035213fc38a8c4d183206241b5850d083e21f4580874d092e31123a6c57d0b4e15743ca88c1119e2502286ce99034634420d4c0ff0c1618241dd85ef0bce0e9c28684c90ae6133c0c481a30c4a3b9c30187b30f5e0ee41da83af074e19ec04d9209092e090473e8eb7253207ec1fe82c30351112e46b83e700c20eec2f785e7074e112c2b9874d0e2a31340c484968f6f00740e344978c061ecc3d786790cf6) (ReplayFast.packedGroup 6 0x5b413a802507aa1c3411d81ed0562209c10d8011019a021c07e416d831a0f042f385ef02da15c4222416d8bea179c28a846d036e21f474c8ef30f660ed41d382f5108205b40da41b78bce17bc2b88661187e33bc1f3418d88962a6204dc24104790106909804080c309d401280d4808306dc0208061077617e42f383b9074e320407f8e991c86026c0e0848704f2379c0c6847702e623da0e0c1b700821ec43d680390d6a1c5c03086611d1e0f0c30784ff25ce07040f0860111aa249c44583f507e611b420183fd08823604741802107be004204dc1a1013639920f0c5f90bce11fc743846f151d07062fc85f50826106c1ec91b8836f02e402041818aaa488a05cc0390f621eb42fa85e703c1011623b9224808306dc1e0818100c200e42fc85f50bce484c7798ee71d32070435e80ff0c1e01142438e03088211dc020851d01710706030818124263a640db85f90bce07042438e0308ee0eba0e0d213078200e413a83d5047e0ac42b680450c1d02e60e087b30f622a3c05c81d9172a2ff43758cae87b7005c20d43af8bea179c28a87b30f623bcc773887d038234845ca8d1f0c62076461941b7a4261d3c0c0921300c20ebc2fc85e708fe0f6c0db85e70bde15bc2fa85151d963b7c43e8d1287b717d42f385150bf211fc13a92591d9621f42378b94875f484c74c41c196ca1ec43d68b2083030ebc3f38181078600e42fc85f50bce1af407f860f008a121c220851d008203fc35e83c309920f6c3d681c10fe611dc6ff8deb0f761e341fe8d0883833b94728878d0a1e07023f9c5e7074e0eec0c580b90f1a37fc72c8eb302e60ff45e840b98f621eb405c8d310c5e33fa022c03904ea009402281ec8fcf01842fc85f507720ed47478e950f1a026c1158aff241a104a1d7c1810bce0f0c3a285f50bde1af407f83ae8f8f097411e47bb9bfe143c6ec41b788ee11bc6f740458776179c1dc83b5074e09d4012823b002206dc0c48233008a03323a7c0ff0d7a0f0c2fa85ef0bce0ebe2b987ba83831eb42fc85f51a4a11dc6fb8ca908260104904418180720ebc22583c10302183c1e087450bf217bc2f385710a0a110c24382750cea08ea0c0c3af089617d42f385150e8a17e4358856d047e09d42438c3f0e8a07040c08477121515b601c85f90bde179c15985710a0a121c1eac275004a07c21d7c5f50bce145403083b9076a3a3c74a882d0f1a070462187250456474474841d78782183a0e0c7450f621ebc3d685ef0bce351c6a487490ae234f20ddc275004a183c15981f080c30f54030856d0376484c30287b10f5a00e438b81a30e320b6c27f81d7124e23543a781cd01fe3b9c30381c10f8e11b423b84411c0601049738aff0d1e18020e0c0610ada06ec90986050f621eb401c871703461c6416d84ff0e9e39740e680ff1dce181c2fc85f507720ed41d783a704d22884135823b07ea380c447889125ce23b44618803107e04740ea812103f607f473e8d9d0c460704010841300b90f560dd81cd0ada018490986050e9e03fc77386070bf217d42f785e708fe3b2c23787c704d6380c9738a8f08260f542b984ca8e9f18143d887ad00721c5c2fa85e70a2d06ee2fa85e70a3a07342b687e701fe01849098ef303763b9c303860509921d3c53641bb8c0a0ed41d381bb260d1f9e03092130bea179c28a887d153201842b692131dce181c0e685ef0bce0ee41da85710886010466587e683af068c445883907ea28840eb40618f6215b430280390f5a018438c871709fe0b6c0d186611a2e1fcc1fa48178cc21e34678474787fa125e65f83f080c3018407f856d0c0e18140e681a30bea179c1da83a70a3a0bd426482bd099e1d3c0dd8747092e3b923a3ca6d0cc2180446d861b11863acc442850187fa0f32030c5f50bce145428087450ada181c2f785710a0a110c236804100c230fc3a347cd99720f2a3a3c3f50e8e224c91c87cc80c3018477247cd839a068c1dc83b5244e1f9c0e9822b04d206dc11d45018bea15b430287b10f5a00e428087170bce1c6428b80ff09fe0b6c33085f908fe1d1430381a30bde15cc265874f0f9a1fce51092c68f9b18140e681a307ea222c44889271186227441f8cf7151e07cc0dd81d505b60af2280c56d0c0a181c2f787450bce15cc2fa851d0a02112e2f385f50a3a17bc3a285730bf211fc3d987ad089630fc5398d410d1234ea2b6c56d00721ec43d685f50bce1adc38b85170786183a2b6c56d078600e496f456d8bf217d43e683bf0826484c2f785e7078215b42fc847f0bea145454c844b13de27ec1f58a0c8f9b07343f99213047e09a42f385ef0ae2205c222846d0f9a3bcc43e81b48f9b1fcc90985e70bde15c42fa85150f99205e2f385ef0ae217d428a8a990f9b30fc3e6416d82da1a2c65e47f38f661ebc33d85e70bde484c2b880390c1e0acc15b81cd0bf208d445d892711161fcc222846d25720fc41fa92e707ee2bc443e8817128122ee2f385ef242615c42fa8515039a17e446a87f3088a4ae49738d151dce21f445d8c068fe7179c2f785710bea14542fc847f153233843f98a21160122ee2fc85f52412104a459d1b307e11f1e01c87b10f5a1c6438b82db09fe22823d1c1a10f451d6628783f483770ee41da81bb04551d3e2fc85f507aa104a0f0c6b7234906d645088d7108101062fc85f507a6))) (q (ReplayFast.packedGroup 6 0x33ea67fc78d0de533f60fd81d299f708440e34cf9858a06ba09bc1a1026d33de0fd81ad2482074a678c2db19df0b0c15e4ce7834232ca672c90307e906a60d4850499c705cc05b4ce1a48a0fc2668c1f3048206b2665c4470795331e495875e998b19848e04cbf84d6074a65ec0690f8932de12e823a996b03fc2664cb3a5aa0f32657c61d0c1d06f600381bd057d32b63e187ee9953111c26788ba8f971f2c8cf4ca78eee1de41ef4ca5921e476a651c1a3234d020e03180829187018c4614ca18d061802648c1ad191320bc8d081d4990b09742354c8387e232063ef889298fb084463c4c7b88c2110263cc02303d931c61fe8c6b8f9a0fc2634c3fd25ad319e189873e98cb16342b94c5f847e11040658c5e98c700741f24c5f8702062a62ecde91bd617f262dc7250c7131661fb865898ab0354067829501f910de237843698a3141c1fa4c4d82420172625ce511c9e0ef2624c7c32549311e17281d4988b13fc621c4cf099130fe16d919e981f143c6074c3d86a60a441de4c3b9f3213847f54c379b7636dc1de4c358d5a1b643b84c3389b21b2a60ec4d921253066487883c9817189c6054c1188060fc2547c50b151d303e17286f8981b141c1f94c0b842607b2604c3150461301e16a82bc980b0b5c9894bff8a9612e25fec4ff14d929ce2078a7297f715e41e74be186261cf25efc0ff057d2f5e1e58bd1a47606b244cc47111320fc25d5c3ff1e812e66134919e96e3152c27f8b64912f101c44b88028acf2dc426545618ac2159c2fe4b9580360f925c9d1d914f92e4627684c916e3001c1f44b658d7213325a9d1c507952c8690c83ca9603472421b4aff87ee0f8257dd26509712bc639e865c9533137425b4a958d5a2a4e309860e919f155c4674a8f85ca047a542c4a308fd29f60fc81ac94e7005c3a74a6d88de0fd2510c2e5233d20ae415839c941b11b40b880d493f7152c21d49ef921e21ea4a0d1c7087524fe68c83f292670efc30a860e924f0fdc267929c92470ff41f9491b88060fca486c7250d91229e453860092170fcc481d21f096d240609188fb823a307c91548f985ae083c98948a58c46229247bc7610c1d23b648b87c30efd119e23383e88107036404148e988e246d2470c3f707e5237e1ff83f291b7136426e907c91af446c26d908491ab136c1e748d3840206b2468c1f30359233e21d92651109232e26e879d096e232645a8832918f07cc02e48c589b62242461c0d923961f8c04148c189b212da45fc62307d122ee311801d07d1229e45a84b6914b00740e54899886e0fdc22383e4912b46ac1f94891896e48141e7488b8d5a4932442c557097521f623883f490f71be425d878b0a961dca425c49910951fc61df87f08097065402547d183261f4243cc7a714f921de187929a8bab14b42ea48618a5a2182260c7a7098121d63d48b528f631ec495f4873862a49d2437c7b11cfd1cb63d4872c8e571ea43954165832605923cac7a50f29038e0cb80e28e531ea4394477d8f4e1df20d6c1a1035906be0d081ae835706840d540eb832e03aa073c19701cd1a8e3d586a2825b06540964129832a04a2095c19502551dfe3d3877e8f071e9c3c1477b8f4e1dea3c0c7a70f01215643d885490db233c44c482b919e20aa001c86d0005201e43688068fff21b43ff47df90da1f7a40ec8c31039201646188048ffb230c3fe47dd91861f72435c8fb114d216e47d885a90a323ec42848659236225242bc91b10c9211649988a4908324cc4354839927e22fa416c8ed1205206e476881a8ff723b43fd47e3921a1f8a413c92711c11f6e49387da9023248c480480d9246237a300c8db0c01177e46885de9007232c2ef47f39192177a3f7c8c70bbd1f9e46285de873b21dc1ce47c990ea0e72001c7c900051f4e1df91e281d3065c07441d5834607520e8c1a303a1074e0d181d2830706440c147af8b6e1fba3d6c7ad10191c7e3d7871e8f771ec494047b3833e2042393c19f0e4d058e00d81628f4300743e9416b877e05aa09cc3bf027114be0cb852e8f3f1eac60e479d83424b0a3cdc3bf25511e6618a92bc8f130064928474f877e49fa07ec19f01f903de0cf80f681f7067c07d43e5877e0f9207cc19f01f105a60cd816882cf066c0b34441878211020c4c19903111aa63d986a887c70efc1f143e9877e0fa2264c3c30991131e1e184c6898b0f0c26243e1877e0f82265c3c3099513361e184cc826706740994135833a04d221fc3c1087d110e1e084428e871ec43a147418f5a1e8239fc7b10e811cf63d8873e8e771ec439e45f98f621cea0c3c199030d062e0cc818a8beb1eb43cf45ef8f5a1e722f3c7ad0f3515b63d6879889131ebc3c44419833e1062165c3bf059501260ce80488907164c95a444b86b24a42222c39d10e60f9e48d884487bf0e742ef929710f104de300813711a50f66437839c87770e7443d8878877303b404a43b5834647920c0c50703010ebe30091a311d10e9e24485e50905078613581c188ee031a05cc6b924ed01063308bfe807302e41e1804100721af493b41b7927e215a0dad1ab105d02e690980b882db068c24940b9817205b20c6c49b0bbe232c47d88f9183905b6020816d0bce17e40da8487031a0f0422080390f661ec42fc85f50c22116432a92f9082906d60208039077617e41dc818d0782) (q (ReplayFast.packedGroup 6 0x286c09f8984a3d31d2c3ab8a1893fb095c11e49c1a3d247d44e0869513f947d63458689137547be1c18379047d47a64ff8a1f0d1a270a8f3c9ff1352029c4ac4cc386f6330a8f2c3831421318e00e8623235d22fe220801d0c4622fc2218c630a7a16dc2c6849f0bf912962da84a4a3c70c3c0e251e184ae187434040a98152029c4c551df84ae08ea8e9cd5104f146b600c82551a0a3bcc8d681caa3a30d2c1de51c98bfe155c57d8d16a37f00148d7c23d0476071c0e591a3069646ba8d6c34b235946de11e823b235f0dd48d6c293077946a62ce816ea34b21fc1e651a383960c540e3519d920a2432842c01504420722779c2550032341418a81ca895712ac3544ee9802a08447744eef8b2a17f2774c1c706a60722773c2130c4e071c00281ee9dcb094c11e4ee3869608f276fccfb04223b6e30181ee93a314e43a149958fbe221a4afc99513a204444af4ed787fe0f2a508c5c30e8127664ec8a110de22892768c0a512b13b2e011821903d13b1e09180349d7f1e345094ebb8b6e16f42664eb783be08ec7558dff05360ef2759c56b16c93abe4c2813d13d53aae11f834d04753a962e185f49d330d6411e4e958342068c0158307088b11141014e91843631e2747c7691aad3a2e25782a31d0f32dc07c4e838f1a1be2252c537094939fe239843a9cf71e3450d4e7388d619f2737c31318ce1d0c37f85249cd7096c732c32b047939764d3874b1351396612e87c7012e39561a792b29ca308ec1b98e4d861e38ba71ace35047d39261be85c10315390e12d83bc8fcb10ec3f280b69c7f09cc11f4e39a5060b2271ac23b1c5f0a641a683bc9c4313841e64e158426383e313865a9c1b1ffc45b4dff83d2330e1b9823e92eb093411d495b804a37da4a2c5f70bd2067c0cc819b033a06840d18945000e002c07f89751c1a398472087891b5e055c4ad896d0226145c4bd49758bee0ecc0cf819903360eb42f883b7074a06740d08e0312ea381c6ff8e091bba35f40b9805912da25740ab81031b56266c66180929c0f38ec4a38d7892eb380c0cf819b034225d471d8e051bae1e2470a8da692eb380c0cc819d034237fc7048e0f1bb9251e0cf819d0046381a4a2c19f0336068c4a387891c4238bc4ba8da71c6a38e46bf8e29002a25140084e39833e06747038d789c6b067c0cd80d91296055c7024e2982ae38324bac9470336067c3c48e211c5e17dc2fd819d034638d47068daf1c52055c014895b12962514016801112ea007420a4e359c06375a717c19b033e1e240cc819d034637fc7068daf02ae256c4b6812302e638a26ffc19b033e1e240ce8e031bfe381e00a8e069c53066c0d18e0d1bc635fc0ab8015128a46e2710c199033606740d18e211c1a36bc0ab895b12da390409181731afe00846f14e21833e066c01280231bfe375c7028da71af238560ab80d9129537fe0cd819d1bfe367c6b88dd302ae048c4ad4dff8332066c0b9896d1bfe35b40ab8d749bff06640ce817312ba37fc0918da2928f06640ce81a1034639847048947004a008c6ee8e3b1afa383e0b9812312b9251e70781a1034639840cc80111c06251c6ee81731c75383e0d08e09034639841d9819903360eb41db83a5033a00147018ddd1c7605cc4b6895d02ae048c6d580131af9381e10880569c07067c0cc8df69bff067c0cc817301b225326fdcdef079d37de13a80cc9be7111c1e74defa40a12e26f5c50924452e4e0fc81d3172620da6f3c199033a46ac8d083f503aa045408b8ab09bc31af42644dd98cf619f41ab8dd58b3612226e8c4a1052e1aa26e6d24511c536fe30186811b7719ec253c4a70d5136a608f83f5100e224a6d2c5351b4316f42fe4d9d8d760afa6cbc3771b2716ec0c44c7f8cca31fa6c6c2d50575361607680130772024c6c0c359256535ee07e8d77852a08ea6b9c31317c21d0c37f870724ed35be3848be09abb14e439f4d5b8a6a12f428c486f863a21ba6acd293048d0c1618286c30e51355e2df837f0e2617ba60ac4590881213615180fc8a8f151c09a464b8c962132591c01302dd2b2e5658c1502062c8a6aac6170389354e2b58442972b11a45ca4d5184760dd411e4c3d8b1e16542654039807230f22b0c0390ac1129601c84a481cb00e40724d4f80724a8a439c03910e5353601c92b08bfb00e42fe43bd80720ef26a5c6a9052e3526128823a9a8f00e411d81ed03e2094418783bc9a8748641e64d3f8de21a7266ac54b19a934f62238d3b88da110264dc323047d2e3e2a58504968f2e3c5fb4ad799362b5c0818b4696c704fc5b14d3980c61f12699c6cb0972241645a89049a63232425c4d2f879a48ec0d7489189b22242692cd25079d34b658b811115552e965bb8bd9027a333a5d0cb05174a050c5d04d2781da0162692c1a125a9348e978891c9883068c6204d2183fa074a68fc3f707e134768df8a7c971f33b409e8b8e99c701a467143b980260ee268dd1d9035d34662ab84b89a2f01b421d43af875e010267fc4d9079932966528cfe9a2b20d41e64bd197a20f32689c269047534460b8826901a9315e3c68c569837142c60d4d0f80460042686c0692461342e5e28bb7022a2ada5e7c749179d342622d8440980730b4618868b1805341e27f83ee87db1bac1f64d0584aa00640e34d038dd21e52680c023002a084402e4cfb802a) (ReplayFast.packedGroup 6 0x2b8c3da87d923b20b7c0f98ae51afa2dbc73081fd05ca39c45b58e7896df04940f74ae5928a1ed48ec819f03362c840d8844714ff090404b42df806a06bc6be41258bee17a4314851c814325146c18e671c8a1ed43ec803503e607e41008e811d52189c0f782db1202143c1798eb080eb06e400992c3014201d46c140a1800a06e400c801315ca00ac6bc81b9000a00640098a7f15ca00ac0508d7f182e067c0cc80691a2902860928005037200640098a7f0202040c1e68887242a06c41a2887f23422b94145802b060e305c05080691abe063c0718161073a0b7c8cf40a1833e066413480a1019a35c25b5c3b3075a1adc31282bd05b21cae309872f0cb5049600281b90032004c572828b00560c1c53f83b30332066c1d28b0f176235e48d28113024a35fc17a8c1716d607ec3748709013e2dbc071872b252a1fb244ac3cd112a21fa8d2c19b03322c3c0cf8c17013e34566fb8d70982f25140cf819b00061ed4590888723b2111c1e68097020a09040d84bb1833606645878b4b022235e2572ca7f128a0ecc0cc819b076e4b4c9648b0f164e08a4119862715ca07645a581110f6a027c1ea8dd6967f1ac415e4ae583360664587819f019a2cdc0528d710246375a53fcd7d024638ea0dcd2c30766067c0cc819b075a0edc1d28db115ca29fc52e8b0f1ab62e746d1810125a62ec40dc8daa94ff2b949618db1128a0ecc0cf819b075a0edc1d28da314fe04f45268b3f1ab635b40a28015258e1ed253fcda315ca067c0cd8c17149a29fc8d2810114f20a9453a4c179b462b949618db107660eb41db83a51a2a356c9608daf182e4b2c59f82db1ada074400a8837258f4b246d552c195ca356c6d192c31b620ecc0cf83ad076e0e940ce92c11ada251c02f8dab25a64b1c0ec92caa583368c9608ae4a59347148ec83cd020a06ba6adc19f033a07cc015805f1ad92b960ce819b154a305c8d2819d15b22b942f48da705e637249678d5b25914b3e0ce850f15c54b260cf819d182e469456c8a3503322ae468a8acf03b2017c9618db115c2368c270810725ae007a8d2cc17000a17dc2f4819f0332067416d8da7234a07cc02f81ef1ada18a46e4851d0a1e4ab40158ae2a34b06746d392c9182e4b0c6d892cf042206e46b68da3024600d456887db020e4692967c19d0332369c60b92c31b6225141d9819f075a0edc1d28dab1b464b4c51a8ab915ca045c571865f15c2041c0d788330f8a027c9678d9ea5a7040c0808d2ea59f001470152c9833206745ce81111599305e60b8da29a2b00140cf819925a5305e0cf819d2592017c6b68daf258636c42fb83b30be20e9400f92d5182e345456681fd1b7a185c17a86250cb61cbc96752d79b860b54568465f8bee17c432f4ae5833a066455c813f15c93456964819f033a017c68a4c17833e067460b8ad9005629e296ad2c31b62001c2fb85f1033a0b6c6d382e50246372435b82bd05aa4b3e27e8dc309c22b82964cdaf0012001c1d983ad076e368c96482db1b4e0b946e486b7057a06e4115887105b14b260f98005033e06640ce92cf146a2ae496492d384d202940668d9ea5934b0c6d883b3075a0edc1d292c91ada00546d581d1107e20dc41a91d9079a041c0d752c9806a4b240e852cf83e64b0c6d883b3075a0edc1d28103020234bc6d580151a2b4b046b64b3f80524b0c6d883b3033e066c1db819d149a2a940158b27258e09a496582db03b208a46d781b903a2368c59f883f020a3452965c19d03362a940cc8b0f169604446d352c783360664587819f149a001406692cf166d4b0e00b801b1ada0e941db83b3075a00746d592c703e607e49618daea58f005c00d8d6d1b464b1c09192caa59f02946cf52cb8036369a963c017003635b400e8005128a0ecc0cf8199076e067451a8acd157208a401a87db0f72027c6fb8d9ea587006c1d283b707660eb400e8dab001200142fb92c3040236f431386150cb607bc1798e7717c14b0e6d1819d159a4b060918da680eb048c7224073833e066c039807514994afe10c812f00bd4af618a830d03dd4aee00c826703954ae62ac84baa56f164c0b752b580ae017425687b2a56305cc7ff52ad94ca044451e52a988ee0ff41f844378cc610da28fc30b0a6604ac99f80e88a37147c2f1851aa54f0c3c14981d904611ca61858728a54703fc35e92a324d20b02951c6bd01fe0df4724818b0b76133294dc55909714a5e30282af039509962c9857084c7099413083bc84bf097c13183bca52312dc944d20507991c7e1ab871ea50312ac35484af00b549fe3138658a4fb0a441de52758c5249ea2fcc5390bf1495e28484b6a4a313841e6810d249b1ffc4435247895a03ea920c4a3247f16dc243523b8c4e07ba91bc59f2565371600c84611b8948d610880150046185c3138c0b039233ec918c1ef06f648a618680389db7188c0e44d0180460054680831706223b6c0e4522784aa08f2680c0570e4e3402909c3850b8e062a906c61d038926ee30e8d0492a318748df40a992a2265c054894c92a326ec4a880af12a526ee05280a913753b9e13782351dcd482e11e823f04a609348e8c27307793b9e1098617047608f47738d5504e60c348e84a1f84aa287a904c6b3195d47e68f785f4943f08ec11e8d51235928763128d4a93cf279c50f874b143947de26c8dfaa3eb))))) (q (q (q (ReplayFast.packedGroup 6 0x48ee35687850ee148ce244835105a22f7a8d2c4a10d513ac623991ce9cd3171c2f74e6785aa1ac43724e4d84ee09c41de44678036119a707c6dd06321b92705c2bf061a0b026fbc45b087d3696191823c9ac70dcc0e58e4d262531fe036846f14da471c63f4d43893a1ae461e86b916ca36942654d1f8796108c1f84d1589b612e23d0c3bf0f4120c63fd88309963004c8dc4c9b897249543ae4c5d982a16dc2214c578c4a24ca616c6ad0f0a309e3b8876d07061eb260bc2ed01430b3c15d40738be217a405084b100e615ba601c01b08d2024a568c007012505fe91988ae80e701940cf819b00e6058c0bf846d0142152c568407382fe10f4050854b00ca11b40cf819b2446142403980931b4d01ce2fb85fb1b4e391400984151af20ffc0394b3787ea487c25a4ad1a44614246d34a799b620ffc6b64a4d833e06644ad41ff8a1629ea0bfc17f033e0664067802501a609a45678441088e02840cd8a7903fe058c3c48a4d048229fc1fe83cb10fe46ac1f985091c821b6c59b41ff82fe067c0cc80cf159e07fc0128ad097630b549894a7982fe067c0cc80cf03fe00947468acf1b221104223819b15a2058c3c48a4d1d5239c41208a7882ff07fc0bf8df500c631ec6de4b9389b638920bfc44108b205fa5b7c269193505fe2208447014212c42a58c7b02fe018c6d883fd0796220c8fd84b9024e368a0bfc441088e12c42fb85e90bf617c462e8b6f02fe0f3a5b7c4b1110647ec25c817f82fe374a039c07300e907fe5a58c7b03fd2dae13c925883ff02840cf81990a9607fc51ec069147929ee3308c56947b01946cf41ff92b62b3c069826916ce0e941d982f5096217dc2f4851516d612ec45791ab234228f47498dc91cae07fc8cf4a3d833e06741f98a7b1af200bc0188a3c94f7067c5108daf1afe07fc0178a7a96d712c42fb85e90a2a0e941d982f5033e2d9c25d88af235620048d081d31b5e39046bf81ff07e629ec016811c96cf141c2848e5696970f0456e4b379c8a2f5c71d41ff833e06640cd819d03fd2b9633091da950f0fdc0f9865a83ff34b403892ac814307fc1e08a8701422b7631286b724ed2b3e0cf819924852b3635a927695072b340898b9c80e7067c0cd8073150601c45b34a93a45a074a050c0a103fe17a41d9819f03320eb42fd83b7074a067403480651b3e30dc4ad856b1b5e17d43548a9308da2b3c066826915a22b640f9822b03a6005441f8059248a347a56cc5f7033e17ec0ce805700be005c2094ad180ca36bc6de85f7076606640cd85fb076e35b4118841b03fa100c593813b17392b3e6d78dbd0bee0ecc2fd83b7004203246b68231083607f42018c02952736bc6de85f70766067c0cc85fb076e033c0108d6d0462106c0fe84031862309c3448c2c950f02840ff85e90766067c0cc83ad076e0e9403480651b3e30dc4ad856b1b9e17bc6d78dc90bee17a41d983a50f1a369c17a851d05ca32c2050c0a103fd02ae2fb819f0bf6067420980ab00bd29fe6c18e6717263a0253cc3ff14eb07e45eb4a4d833e06640cd8091012e001421e80ce83ff07fc03680691bd928d61ff807483ff067c0cc81ff019e1f662f485fb08fd1b6e6bc81f91c7507fe0cf819b000a009401081ff047a08fc120826900da3a146c480651b661e245c98e6883ff01b40cf8199033601946d980910f12090411a80d308da07fa32fc72f0dbd0b7e35a860e83ff0ecc1db82291d0a36247238e6903fe07e46f3882e83ff3a146c48a7d1cd106e60cf8199033603340698005087a024a0bfc5f70bd217ec2f88c5d09b637c2093c3b3075a0edc1d28c3709b636c2055c3b3076e08cc011822a80eb17dc0cf8199033617c40ce92c3037200640098075149a28d452e80ab020604045438a7509fa1b5c36d817f0cbe049a0bfc19f033229740ce8a35033629341d983ad076e0e9454481131c7635e472292d303e608040fc8c4b1c1e3902055c07502fe02ac702417f833e066452e819b149a049e09f8a8a815700141d981b9075a0e941db80191c16004c6ba80752586384c05581f924e207fc0cf819914ba067451a812705be358c0cd8a4d031e197c54385850fb22b941a081650f9e0e740bf8ace8fb3066c0cf8075149a066409d8a5c8157067c0cc8a5d033a28d40888a79075a0ecc1db83a51c1629ac53f822903b2033453780ab1ba50b7e0cf819914ba067451a8a890226381203ac0050372006400980750fb22a4c6ba802b076606640cd83b7161e2c9c11482df03b22d2c0888e0485bf066c0cc8b0f033e033416f8b36952706e400980751aea1f6401583ad076600641db83a51c164b0c709800503322a4c5ce822914fe067c0cc8069159f37dc6e94a939c260eb41d983b7074a382c09d8a7f928a067c0cd87b5164247642238a7f03591f660dc80752586384c0ce819b154a066455c813b027a2b7400287d9128a067c11a8097088e2c823ecc19d03322ae40cf80cd159e0b7e0528dd28143067c2f884611cb101d60ce819900ea2ae40cd8aa5258606e409d819d03322ae40cd8aa5014204f456e40a1800a001c00c8013001202840ce819b154a251416f81071a850b7e1d983ad076e067456882d90d620a9416f8e3b1af21f6411482330c4e2a4a3ecc3b3075a0edc1d2819d159a08040fc8c4b2476390216fc19d15b2066455c8945022e) (q (ReplayFast.packedGroup 6 0x2a040ce8adf0176314c4258cc900ee0a1c35f815903322f1c2fb818f00a6245441087cf00561f5c610812910de05d45c687a9073905760b28b8d0d82336c3618c8b033a2b7c185815d033e2a0405d8c5300ee0a1c35f81590bee0ecc1d685f105b213f40d283d104963324984885282cb1afc0cf8a810176314c14381ab19d21e9c0ac819d15be17dc1d9818f0e864c643d8864d1842332418393090739057635f819f150202ec6298287035633a403b819d15be17dc1d9819b199e025c0ae8b8d0e861ec43268d5b184105760cf8a81092a02ec6298077050e1afc2fb83b3075a17c436186c11916336c16c84fd034a0f1494540bb8d7e067c54085f707660eb40b28b4701760a2c1478c2119d21ec45c686c325c2322a05dc165168e162c0cf8a8103322f1c2f485fb035633a43378ccf092a01e405d932310d6039c226809d014e057205dc19f150205945a381ab19d219bc6678079033a2b7c1d983ad104602ec8f88c8a8357162c3d38159033e2a040ce8adf03322f1c2fb83b3031e066c025849b171a1d0c98c862d0f3e23f447f92f102c20eec9a282fd18422d2443787051992037429885b3100505960ac819f1502067456f866d0cee33a466780790b1206ac41181650d9e040464546cf87660eb48f841ab833e2a0424d85e90bf64c8c435852f089a0274239815d883e1214669415983322f1c09d819f1502067456f89e507660eb42f883b7071a0e3c1a2815d068205641a48c53191633b43368ce90d9e00a4015802d0356308466486bf0366122411986bb0c951b3e0cf8a810936067456f85f701d64d040b0852d0a6623f466d8b8d0d4618b496541ab98a6322c0cf8a81033a2b7c4f2894507660edc014802b005a308466487c5036620cc11981ab0c961b3c73a48bd8f06125465641bf851e126c0df48138336067c5288b5d050e0a3c597866d15151fbe3358bcc8ef7125403c87ef108a113206fc199033648ec5f984e3027e264467580dd0b4e1e940cf8a5b0afe2a8c35f818f0da21b4c5e18baf0a5a040c18180de89c72fcc551923b0d7e067c0cc818f033625cc5258b0d19d616a406e87a50ef61b443698b5b167a15e42968303020a037e71b855b0ab238642719335117a22e46d188130fde037c096477b8332066c58683710b52067c5258aa30bee0ecc0ce8b63179a15f43bd892f126e24f497887950dd21cfc316879f16be193c326933f16492fce91d86bf0bee0ecc0cf8199033606740a18149148e25bc54e8ceb01ba1d5c2d3836517e62c7c19e877d125e24dc49e92f10f2a1ba439f862d0f3e2c6c327864d267e2c0a5f9c199033a066c54e86d10da62c545848b8b820a38da545c19903362e2c09e8bf28bdf06640cd85e9074a17bc06e85f707661cfc97b819f033a193c326805f268e366c015803115154d1e0cc819b165204f45cf5343a67a4d0a9a2c02b060e03ac0ae83baa68717dc1d9873f033e2a040ce8adf0c9e1934610933f80be00ac6cdcd9b0f1a366299ec5fb076e1cbc3544ceb8bd20e942f7870124e12e365c68cea968f06640cd8b46a6770d943ca4cab84ae08e25dbd1dd0fea1ed25c6c19903362e325a4c199033632ac5db813f169123de40886ca8ce319c447b4a118ee21dbc3598a10a67309a406951f184ae0b62636c3a5076e47c2548c19f03322f7454880a518d94cde1e180ff0c1e0494266533588c2110a997c41500e94cae24d80e8a65317a41d285f4a64b184c39786548caf184c397865697f3141c6724bcf8bea1d465e787510e962fe25e7cbcf178d4c7e0cd8199033a2a742938533162e1c0c58e53078f8a32825fac8130faa4c1a476c8ed0e5905f60be849b051e0f7c1ce815b02be0584998852f02e604a20bec28f02f9012e147853306160d24025817d82fa05ec0bb839d02c24cc45fa404b8692162c24d828f0a660c2c1ef85df02f205d43ea852f02ae012a98cc199178e066c1b8836901ba1c146555309a66205842989308a61b17dc0cc830706062e7c5da86d710dd250e2fb83b30332250c49d87950dd21cf435f86d126191c0e2f483a50e061d0298ac19903360d7c1b28bbb26271c1406e477f8332066c09e870501ba067c533849b067617dc0c7852b17c24be45fb876f0d7e3bc43bf89390f262332382c5e9074a1c143a053118bd20e94987c741260617d2986c77f17ed4c260168499260f04b40ab80eaa60b142425d53038d661dc2980c6d716fd4bfe0cf819914b60a3c5e452fd8332066c5e5813f16c12d8e0cc819b16c52a8e0cc819b033a2a8c09f8ab697eb14bc0ab8128971b2e3409e8bf4a5f304f42c58bf6a5ef06640cd819d158204f4556482b82220bf44158182a5eb06640cd87570e962d1a5e6c19903361d245b1cb6317994bce18682f4a5df141c54c52eda582224c1f852eb820e0f3a973c87f110646ac8fd83f119ab335425c52e5870609e43148740a563164c95948dba56241a246bc8db11ad36062c98d80a5bf0b6415d52dd8f8212e27a2cf1d1e822a647a252d9865208f296bc5b50a2d4b560ca81910a12046a969c819029d24fe1fe893ea59f09d40f652cb86321b5c3a152c9853603f2963c069000513c627784f10bf94b0e22c8442a583068c00148cf80da233a956c6631d6301ac75847e588e609ac3f252718d56149292ac6b30ee5490e221849d0a09) (ReplayFast.packedGroup 6 0x238c0cc8945075a17c424486bf26521cb406e839d994218ea181c19d0336012c55685f710de48ec36986d116862e2c5bf415f82b2039c0cd804b16ba066458c8363033e29442fb83b3031e03a40b0815f06062e3439e815d0a5648ec5a18d69066e0e72181c19b033e012c52880e701d205840ac8b5d03322c641b1819d155a17dc2f483b3031e0e943d4830b0a3e0e74088811306720cdc5a88b89165e2d0c17a85190ce60aa499b415f8336067c0258a5101ce03a43f4893d02c22d740cc8b1906c6067455686e902be2e3428f8111022605dc5a88b890f2a1c4c06e415f82b2066c0258b5d03322c641b1897f031e0574181839d06720cdc5978b430ce602ec37d815e8607066c0258b5d12fe06643d587a51ad22a2c06e87610cce057e380860e82bb06740cd804b155a0bf41818b5116861c1405d415981ce066c0258b5d03322c640a28363033e29445a381590b92161c2c18ba516fe038c98880dd0ede057423c80e90fd2057c49e8d0288f306740cd8aad033e29444a2802d16da2c840d5c3d11d69057e071819b00962d745a3833d0f4e066458c8363033a2ab42fb83b3031e1fac0b087c3073a1df418586bf0e7a2e320aec1990336012c58c819f14a217a42fd809d014e121c5bd4159968e0564071c7450bd20e940cc819b168e012c0718b5c82b3066c0258b5d067a1e9c073819916320d8c0ce8aad0bee0ecc0c78781125e24e449d893d07760bf4185830316a22e345a1870501ba16cc3ca88cd0dd214b4980873c81cf066c0258b5d03322c641b1819d155a067c528818f076e176c2e884950936123c5d28a8b16f619bc3358b471662039c3c0893b07760c1c1858b29171a193c8d240e78bd206640cd83a50e8a038e3a580538bea0372025c945033e066402592f7027a299c073815900a60e241928361262a2e34299815d168e4be42608935126e24ec3eb932302be04b45fa812b02ae123c06380e282bf012c09e8199033e299c97b80e702b2014c1c4832502ba4be45a384c112724c245e9893725e20d845d6835f177600a40158b9f254e18b4328879f1515057602592f7027a039c0ac80530332066c1b280dd06c22eb41af8bbb033e299c19d815d1516057c5d08673033226842f483a502fb17d43a0871124f5057e24d8077048e214c949816111ea03ac3518029005618b49538b9e82bb06644d085e90bf60edc1d286670d5217d425f874082b3067c0cc804b027a299c0cd87ab0f4e2a2c5fb866b0cda2f6404b80791ac1039e0cf8199009604f453385e903360e94143828f17422a2c336930f033e0664025813d14ce0a3c545819b050e2e843378bd900f219b45a3876f0ea21f1c6e740538332012c09e833b25ee063c0cd83ad0be2014c2e585cf0a4e14b4299853117de2fa45c68bd30e064c3406e83bb12861d1497a86d10911014e0cc804b027a4bdc0cd805305fa0c2c1818bbb171a2ed438280dd01762d1c97c876f25ea130449c892f127a039c2d68bef0e1217bc3bf8a8a81cf067c0cc804b027a299c0c788cd09361e5454586e90bdd02ee2fb83ad0be214ac36992550911014e0cf8199009604f4533833b25ee17dc0c7819b0bf64a941ce933126122f4c02980bb01ce0f7c97c858902b616145d2812d17d219ac01483d11516107431681be8253194435440e7813a0664025813d0bd217ec23c848717b902ee0c7804b06764a9402983bb12761f24991819f033204f453385e903360e940af80e70b9201dc03c8ba1174a19dc5a387810e8a2f3a029c19f0332012c09e8a670676066c24a849b174a2a2c3378ba100ee3562025c19f0332063c0cd85fb076e06745e38adf1502056402980bb02522e343d48533009648ec99480dd06e205f40ae8ce882bf1f241ef932302be039a025c19d15be04a45c685330f5202ec0ac819f150206645e389e5031e066c1d685f1035633a4025828f093605f4676837102f205d41b683690912037428f8c6116921d84014802b005a3084664864b254d06ae0cc8bc713ca17a40cd85fb076e0e940d5837101ba1aa42fa8741072f1894125c6b324ed06ae0ce8adf02522e3429980bb00a605640cf8a81031e17ec1db815d82ba059631686a882bb1ea443c872d19da248433683bb050e314a094c0bb00a605640cf8a81033a2b7c2fb83b3031e4c640948d670e8618b40df8ce90f621934610805f00563652094d3190176014c0ac819f1502067456f8199178e063c0cd923b265203743d2812919d20a3c0be83bb0b9e14b449d8cdb0f061b4467641298332066c91d93292686037205dc05302b2067c540819d15be06645e3818f03360e5c17e830b06062d245c68c8b0e0a03742d980bb0da61b5c5a38cdb0b1614b408187830fa224e403b8079119a314c5d2849b0cde33a205dc19d15be0c2c5c682fd169227942fb8d7280a7067456f89e50bee1afc02982fd06162d246b98b8c80a70eb42f886bf02ba33b4244819d15be27942fb85e9074a014c0818cdb09fa13dc30d80ff0d72470c5b2860f0ee61c543a04053833e2a0405d8c53050e05640ce8adf031e04a42eb85cf0a66014c5c687cf26320e72094c3ad0be21afc0ae8ced0912067c54080bb18a601dc143819d15be27942fb8199033617ec4258cc9025217442c4858526822e9466d802900560f44610841d09e61ae43254129833e))) (q (ReplayFast.packedGroup 6 0x57a0bbc02d0932039e5fa85de81c7012c0cc819b161a15fc4c8819f14b602ec551830b0a661ea40c780e301ce18b40a2815f831a2f220a2c5e9074a190c3a0824b0be9039e0cc899103362c340cf8a5b0bf60edc07386a91791039e2f483b3031e0edc1d2849b0bbe2fd43a085f500521acc11882330c5232ba071c1991322012c2f483a50b4a168c5e08bc50e8217d43ec870b0e1e0c0c3b840df8bf60edc35440bb809617dc1d9819f0332063c0cd819d017604fc2bf814314b62adc5e580e701be21bc3a187b1177a18b40718bc925fe14c43d5879f11fa4c2446682fd0b4e4c4c5a440df81ce012c05d813f0332050c5e585fb076e037c97f864f0d51037e35f80bb0096050c09f81991796037c5b183490afe1e0c49b92f1125e24f40cd923b265203745e685a701ce067c52d85f7076605141c487950dd21cfc316864f01c61a8c5e441458d7e02ec0258143027e06645e580df16c60d242bf8783127624e40cd923b265203743d280e7031e0eec0a2836b169105160cc8991033a2adc0cf8a5b0bee0ecc9848bbd0ca61cfc3838e6e81cf012c05d813f0332050c5e5819d156e067c52d857f03362e6c01580e70d7e48ec99480df01ba2d8c5e683490f0624d43eb886117861b5c5d781011c6d039e02580bb028606740cc813f156e067c52d802b05162f2c4c885f70766066c39e87430c4a038c07380eb00ee01e45d08bbf0cee49dc5b186fb0dfe1bf435987511a16396a073c199033e296c1d985f70e86038c316819d156e00ac14585f10fda05843eb886511fa21843518bc3179219345de853125b5038e24d8499179219345de40bb809617dc1d9819f0336039c27187430176038c5518a4b02be051424d849916be19345aa4145833e066c5258b2500560a2c0a280e882bf067c0cd8a4b03322c3404e80a716b205762f481598bf6121a0a2c19f0336292c592802b0516066458685a9076617dc3a1862d031e17c40ce87ed02c21f5443288fd0d462d7c326805f16aa357c29884070bbe0f142bc84fd16b5038e1d985f70096138c3a1862d01c61ba40cf819903360eb40ce8149148e2a740a28b03060e0a2c01581591636193402f8b0f1b2a14c424c815d1092082c10481a502be03a43f687d7025a0b1416c8b0882bf07340cc819b076e0e9404e826b04f22c1a0aec19b033e066452384990bd217ec0b080e9013a11dc2438b1282b306640ce819b0096052454e819f148e00ac1458307029625140c787ab09361e7c47988fd11fe24f40b0928f01d6082c91591cb0ff61f8c0ac931f01ba1d5c99d4159a6620c1c466812d0af615e48ee81a7010902ee02580e7076617dc27187430c5a02ec4378159128a067c0cc818f03362a8c5258b0d16be2d540a385a90f56126c3cf8531005a23f443688cd080e15ec2bc921a82b30ecc2fb804b09c61d0c3168945033e06640c7819b033a052c0a48a47153a2c6c58787ab09361e7c298802d11fa4bc443684070006221c0a288030af62fea0a2c04b0332066c2d385a301ba1c0c58b40e78332066c97e81491639038e02585f70766138c39e40bb809617dc1d9819b01762d8427187b08177012c2fb83b30332066c0a48b1d17e61ec2025c5f70766067c0cd804b16ba294405d828b051e2ca454580e3171a1ec4327933d0e7d038e02580bb03362d740cf8a51051e2a2c0738813168e0a1c597866f16ee161c24a866905162ca41408b3b07260e6c0cc8b19033a2ab44bf83b3031e0e9429980e302560444089817716a22e2446681d912720bd443a8b4305521c5430740e3809602ec4098b470336067c5288287165e2d741478a8b0cde2ddc2c3838f10161f0c0718780825305cc0bd93270255039e0cd819f14a20a2c594819d155a17ec1db802d02522db205dc1990336012c58c819d155a067c5288b5d12fe0ecc1d683b702b2057c04e8173014a029c59d8b7b08f205141c68339066e2cbc5a180bb171a14cc073812b005200ac0168b2916da06cc11982d90d62192a073c19b009625fc0ac815f013a066458c819f14a2029459d80a716f611e45ae8145066e2d0c05d8b8d06722cbc3368a8b01ba147c0bd80e706c62024407893d25e214ac3518631268d05160cc819b009625fc0ac815f013a2c640cf8a51014a2cec0538b7b08f203743d2851f02f605cc5ae8363033a2ab42fb83b3031e05142c18b8d02ba0f642e6893d0fae1e5409586e90a5a1cf43688b7e8b0714cc185881e88f317a42fd83b7074a4b942fa8485060719c422141458a3e066c02581991632067c528815f014a2cec0bd809d02b22d740a28363033a2ab44bf89450bd20ecc0c783b7005200ac0168b2916da1f141818b8d0f520c2c1ec85cd127a4a5423c852b01ba1d84972864b195e08ca295c19b076e0e943ca86ed16a2076413c451f8336012c0cc8b1916ba05144a2851e82bf066c0258b5d03322c640a2894502be147e3a2932901ba1d548e0415f8336012c5ae8199163205140ce8aad033e29444a2815f005200ac59487c51066147c19c8337165e06b45a1879903661c346ee451f833a066c0258aad02b2067c528815f00562ca40168b6d06062e3418587a916ba066458c8945028a1f14014836312fe17dc0c785fb0b9a4a5423c84f30ec2192c20d44f38d761dca23cc19d0336012c5568b2916da0c0c5c6830b0a66) (q (ReplayFast.packedGroup 6 0x12c0298143033206740cd8149153a0c2c0cf8a470f52063c0af8ba1028a052e2be857b163e19dc58841458336066402580530292063c05d87a90286067c523819d153a0c2c0af8ba101ce0374299896f0bd20ecc1db83a502962c7c070880325e219b43398b1b051e06340a283df0c5a2c0c19b85f50e822c243b081b30c1e18a4115415f86720a1c1dd414b8176012c0298143033206740cd8149153a0c2c299819f148e1ea40c7833d0f020eec49c828f050e233458d8ba1092a19bc58840e78176012c0298143033206740cd8149153a0c2c299819f148e1ea40c787570b4e0d940738b1f0afa0cf43c08939127623341dd849509360a1c5888b1b0cde2e82073c05306ca012c05d8143033206740cd8149153a0c2c0cf8a470f5217dc0c785fb01ce15ec2bc8b11162a19ac33b8b1b17420ce4094c1bf0c5a18bc9718b0e81cf012c0298143029203841b285a70eae02ec0cc819d03362a74299814b0f5225140c787e7127a20e43ca86e90dd62c5c07384b10aba198c8e040e78bee17a428a40e18336067c0cc8a47092a126c588866b1635014e05d87a90096067c0cc818f03362a8c299830b00a61afc91d80e1027e15fc52d932901ba169c094802d093205dc07388cd071e0a1c49c8783174219b45b14129809606640cd80532476038409f932901ba169c0cf8a5b0afe1afc05d8aa30a661ea44a2818f025212543bd88cd0842109c48f83ed0e5104a602580e1027e06640cd805324764ca406e85a7028215fc35f80bb15460c2c29987a90bf60edc5df812901ce19ac5b1816510f1039e0cc819f14b6063c5e492ff0936039a094c199177e2ef40cf8a5b0a661ea44a285f70bf600a40158b9b0f8a2c840af817b083a245c1e888b91786040c27240e180a648ec0258aa3128a067c0cc819b14962c340a38129005a2d54070857b0af2153c5ab8b2103562d6a070c04b0332066c5868945033e292c5518129028e1f14016802b00a648ec99480dd06e216a435f80bb061614cc3d4818f01c205ec48f8921119a0eec24a849b16ae2d7c337866b166105ee471830b0a6625141ce872c81c3066c0cf8a4b00962a8c094802d16aa00ac5928199161a014c91d932901ba0dc42d480bb0a661ea40c7828f050203845af8b350fce19449998302825306640cd805324764ca406e804b161a16a40cf8a4b0d7e02ec551830b0a661ea40c7812902f22d7c0bd838f050e2cac337866d16ae22f45b1417b8336063c551819f1496066458685a902f22d7c1b88209092a05ec3f78b5682f30a3c24d82088253066c025857d0af62d8c5ab80e38cee08f2029c19f0336012c071813f1496051c55183ad0be204a42be857b0af215345b18b5b0912014c01581791649014e02581290afa2d8c071813f033615ec5ab857916b6067c525805316be25cc0a380bb128a0664154809d014a029c59a8b5908f24c1c06e417983362d5c4b9819f14962514016817916aa2c8432583d10d723a8a154c19f0336292c24d828f0bee17c4074816111fa1e7c31784fd07a22d520bcc19f0336292c2fb85fb005200b49398b548253067c0cd804b01c604fc525805316be126c14785a9028e02ec551830b0a661ea44a2818f055206343f385df164a18b499987d502f204a41818b350d0e4702094c12901d10c0e02580bb15460c2c1d983b7005208c495381cd1692044417341798176012c5518533033e066c071813f1496014c5af849b0f5216a40c785df0faa0634316830b05522c94147817906da0da40748b35169200a495340538336012c071813f0b5202ec55185330f5217a40cc818f074a0c0c1a48b250712177c40188cd0faa21ac49c839b16560e4c5ab866b071a014c5b1439b8606066c1d983ad0cda2d8c43a92e116790e4e0cf819b149617dc2fd828700f603ac2278029005a0f145aa865108390e36181819b0cde19ac598878116c50e2602580e3027e066c1a48b25033e292c24c8b550ca2037a1a4c04b027e0c0c0cf819b149616a405d8aa3061614cc3d485e90332063c1d282a9092a2d5c3358b630692014e3a2874900a50d2609f819b033e292c0c78aa30b520c0c154849516ae19ac5b1866f166200ac145817b0f0205d449a87d702550c0e0cd857d0af62d8c3358b56855300ac14582098252177c3ea80e882f7067c0cd8a4b031e174424a8b570cde19ac5988b63077624ec3c040e38176012c551830b0bee067c0cc819b0be2296c58680e3173600ac15480dd041205ec24a849b177e2f24337866b17421dbc1a280771b9e175423484fd17850aa60cc80e31736067c52d80bb009617a41d282a9092a126c5df8bc90e8217d4335930285532a8c0cc819f14b600ac145819b161a15fc4c8830b0a661ea42f4818f075a17c41d28bf5127623fc2ef855309822d8c2448761028a2f2406f9277049718943a041458c621e7a071c1991322067c52d819b0bf60edc07192ff050e2e843378bbf092a08240a286a881c7012c0cc819b161a15fc0cf8a5b01762a8c18585330f52063c07180dd0b4e05dc5de815f02f6082424a849b091e2efc5e48bc10cde19ac6e88ba116c62e9c1a2878106de3122104c04b0332066c06e817b0b4e2c342bf80bb154614cc3d4818f075a17c4466893909822d8c279848882f70eb42f8874509122f320afc199033e296c0c7862d0ca2) (ReplayFast.packedGroup 6 0x1db24d0c4430882152c23684bb243e0fba4c8c0990952024222fc3730779115622a845e92a31d9c4a8497f8cfe02644b9c351246d25461a884889287143c54d493d8a1e40ba45ec50524863682411c823117a1df249dc663209924e62f085e309f924be2f685f309f9248601181ee922b221c1e648bd878a181407f839b057a0bac1b98921117a2452490c60501fe0af417583c507360dcc45e8920920b132448284cc917b17dc45e49218c0a21943ca88fc922f0a5407d491587a208bc482c58d09f9240e44383ce91ff0e0c2fa48fd81fe08bc265853509fa178428e48bd865222f413783bc91eb0ffc78948bd865208ec12783bc90cb03fc4324823903e068441188bd2096184482a83fd079a20d4479c6630c0122f63088c7b20aa11b43a348b987fa37bc1e64823903e23cc308870710451ec680b88bd0aaa1ec2411d0170aae22f2383c1a10a12495c41188b90e0d23ce30893350a9623a62f788bd9ffa406c68a88b987fa4a2244cc835116a21e61e7864d097121be2ab843890cb0bcc15e481fa052404428484b7115e46ac308881f07e51f4610d805c8efb18143be88210c5e1b4c0d08865209e198c3009245239a198c267846f14da0fc427f83c70fa21312436c29504f1219627088650cc64012432c4e10342133c300924507a213fc53690049057473468b48218c5e133c1e8846118f64cd42de84870946157c72c47e98342237490a87e88da71b4c81647e983f229f43aa89308efb1fb441087e910561fb441087e90c221df40d088618e162372426c0ff05792086410902290970c8c1cd48398a0e229a415c6630c221df2411c509114d10a630088dd106a47f41e78429000520860d190270cc61804922846f07e2184440fc3fd20551fae16291db0c0223744168835242a1b241e687eb19f1204e2b18442901f20cc0d747eb8c6a1faa3f7cc3f05751fb62308c7b266a16dc24385ed094639623f5c61120a91b46300883523fa152c36847e9a06a198c0d08601106a18441e683fd20711f9e2c6859508851f9614b82788fb3142c3eac70b116e22123e8c54b08651f3e2ab8d148f6340843cfc3330f8d195e6fc84e11ba518be32b862f20ad195e26c86568f33152c22147958b6a14723c1d245116a1dfe1fa81a988da06a23bed04d0e0a1c0a383c70720991dee199839a8ed308ec13481d28e0f068438384b68ecb0ccc15f4761888611042a5846d166d1d5e0fc8a7d03a61d561208d128ea30ff41c747298ad6354c6a185048e1701b40014709a43a12da383c8ad238a1bf41e744fb8aae01b43df44f989f617ac27c470584d232da381c3fd19fa20941e646ffa582237237ec42708564b7237dc3fd19651bae2aa866523f91b5e0fd83fd1a5d1b4e2708ffe8da337cc22146cf87fe07e46974671a5ce0f32334c2591cc9117e22f85fc8ccf2414364465789c2401a329c5e30ae1193e2208505088e152c6fd464d8a96111c221464b821e1e740aa8a528c5f136426d900a8bbf13642ef45ef8a12177e25b88af115a46ac8e283cf1a7a0fd22edc06b1131175e0ca882a8bab067c75b45d18cc232920c6c7ab0319173e33187e48b9701ac47445c9832e3a521c4c61d071116b61088d008b531af491945a78c42358a2d1c375235916160d087c4893b14c4425428f893a0a3a125c6af0495160e22c8c5c8aff09cc6ff457da59235ea2bdc26f12e915de0098d268aeb187c5c8455d8c4a4c922a9c6250cad153e01292ce8a9b1884733422f8d7a32d2116c22f076208b22a3c007252d14b612b89508a571ac460b451f862204d228ac0231dbd13ce30b8e1489cb1ac46c644c18b161302071c37901c5138e29f92ca892b187495d448f870a39a223cc9472469113e29c8d6e880f12bc42643ed8c362e521e8c0ff1bc10eee18f8546873b1af48e1439b8d7a2f7a1c9c44708810e3e26c838d981a141c481438b8a9613fc266438984ae07140e58007002a08ec95382bc870f10141e6420d83de07c4107820d23a10d2619482d105750c0e18d81348553128c07c428f8bda17cc24f83e507c6187c27b424b89da1324003929c841311dc13588a0837f0ca472641ab8b0211320bec5770bc215d20bdc4dd23f9059628783f282bf1ac4371414b8b2212220a2c3510eca12220a1c46f209904a6301845107ca039e24f844081c71da4070c5b90be902ee2f483a50495014e1d983b70c8e077c118404b8bd206640cd83a501ce037498781990336039c06e804b00a605240a180e10176168c58b80e312de4ca43b0860f0ce608f2071c5e9074a1c3c3a040e18e8a4ca205dc1990336039c06e80bb0096014c0a1819d02922a74299819f148e1ea42f4818f074a04a41c3835f161605140708b1f0f0224e4466848f162628442fa40e181761ea40258053028605240cc819d03362a742998129070e039c06e835f1616051407088550716067c523896f0bd20e940718b1102962e84339817c829701ec12341458332066c4b7857d0af62c7c58885e9074a17d43a087110ce104a60cc819b0176012c0298143033a052454e830b0a66067c52387a90bee063c2fd814502962e8419c80e10afa15ec2bc8b1f16222c5433581291635038649d8199031e066c2ef878101c22c7a0a5c19b033e0664523818f0296177c24a849b162219bc58d414b8332066c0a541458176)))) (q (q (ReplayFast.packedGroup 6 0x43e25f9c56b0a092cf659e8504977b0ff4922883517792f265e4806902e611b48e591bd0a0a2064120854b047a0c8c0a940b1816249848cf4bdf8a1e047a5e9c83f233d2f4665e8832979f09a492c913092ff001c308846118f609743e38cb71ba225fa325c4470c952f260348bc8979b07e45e5cc89035d2f268de8755018d2f1e03491c0978b07cc6264bc387fa01a49638b2111262f062238d3b07e12efe1fe8893110e2ef61f88d3d14512eee0058b5e976b18643089174975f07ec419883f175b06b43aa8cfc974f4b1c5bd4ba584d228825d0c509248a22d40d48b34973703b402b4799a43622dc22387991a292e5607680908ce313643384b47851e223c8fd850903522ddc2a58b4708852e4626c90b48f9b1f34147412d8236047c17e812c971b000c5bdc893116e1dfa5bbc50924420a3a5b1c4771bd52d8623b83f096bf380c301827507aa153c728870c96a70ff47a14b47888e31aa5a1c61b22dd22e630d86112231203e30d8f3c8e0f016402b83f703e62f5a211cd1b11110f4e26d88b886431614407408f811e2d0c5a983d30642186407f842303421c1c5af90f720e23ccc03687c50f6a20cc8e28cf916ae08045a34b5f81fe108c3838b6108de2d7a5b0c0ff0e0e11bc5b04707a2fe42947ae90eb058a048c5b191630c2a1c1c8be442381fe4484237842296af0ffc7104321811e2d0c5a983d30c322ddc0d083210faa2d5c83a8b5b09b2186c8364b5786422d5c30d8b7a9717485467c4b7b834201b43da91c516b243941ff84db07992d5e0d08b591e691f5628481a10fa91b3e28487d4864306841908f3121de41bc16284dd0d9e437c30a90ed040233e441987fd116a1f14087814109711b3e30183ff0d9e34bc86981f30a9d0c861908f2321522d5c30d909896af0ffc59bc4d90e050c861908b5716aa459c30a918508062cdc640828e96ab0ffc26d8702864314240d08f611b120b1426e8b5524ae048445788ad116e20043fa91d91022000c0878cf90f3a1b2409d81f304821c8c08f823d04760b6c1558321037d2dde07f8b7716f62c4c865906909ba2dfe5ad846f23912dee83f90c5224a142409184dd096e22bc45688b710021fd408d810b02e204ec03092c122112dde7978f3f0a123d1445791ab14d90f4e58f85e10bca178c6c2857707a61844209457781da002c003857696bf068407f8b5f0e16224c5b6909b0c2a30448574b6d87fe0fc25afc1a101fe2db45bb8615231e01b438587c5114620cc679879d16be464a5bbcb6d024603fc308918f22da0b145b14b6d8806320c59b4b6387fe49425b0c1a101fe3c947b48f5d00da1c2c3e288a3106633cc3ce8f6d16bf09045aec3330479108e07f912108463d04385889307e20ffc20191170c2a44aa5adc55700da4b725acc55700da137496e4b5782462d5626e82c524ae383408645778aee0c0e181805a96a7001c12e87c7196e0ca40618b0696a317842f6847e969349341e74b3d80162cf2383c201166e1c1c67c4b47a1ea18548704b4398f611ec003861108c209743e38d4b12fd2cf60768b1f0b76033a59dc2f307a92c7e0058b1e966f100c1008ec6966b14241fa464b800e0b143254b318282043a0bfc50902fe495a597c61b222d108e07f86030346108c8854b2b88da125a594d219070d2c96334833324b214ac7264b1f81da475458ec0cf070206224d0c50907fa0a3c4d08889088e2d4a58dc4db0c9d1f0612e83b888471c3415883d4811f03fc211808f0c364102047c61908462c6c0d0808f0c36411481f9003202a137403687c124ad12d62ab870b116e12d2211c61908452c6e04780ff2052409c8088b138a122c3e2ab846f24450e4e23683931641232e26d876187fa1c0e1e68cb9051d1b4e1fe81fb0e061d545e8428f8a120fca047c619051e001c04783a90da5023e585808e851f03fc2118761000e09044658d0908b60a3c91f8442919741148019041202a14244654761a05a40948148fff2022116c28484dd0ec1023e003808f0da72c1c58984610131023e04782d9161e058c0cf829b0da52c3e16c84231bd2093c369c60516360ef436982ba811f4acc0478b0e96370cb41de4b1789b617ba589d2b301162c3e2c984428a8b04c409a854500b52c3629a84f49617096496c4b098bc217ac28b4b07812202542ce92b296070ef495585f70a2d2a2e33188dc94cf18143bec32d05821b4e1bd823e88471b4c211877c94b70c643a148fd880a296a211c4230fda0f1447e4a5b840234ba4c8c19b033e024247ec7c7069609746a880ff0c0a180c53382d9054a296c18c89390bea319438c88fc91eb0ff447a48e986960e723f5c35506a626443f5481f89961ec426647eb87560d541a980fb01211ec629a84fc884718bc21147078fba20ca217c4410b6e15c2211c61111d2207c0d0870720ae401c82a8a8b20960ff43f5842f08462c82383c7070f612b7e17981ea9547180c00582ab257a08f41a982d891d34cd42a58c7b08da18444748a8b8e8e4152540c3531dc5299e33482d906660bac1604a5b81fe132426585b504ba1f1c1a5814b0ae630f42c9867f0132025c009841894a70c341ce4a4b86f600e2411c48301311b4e36988229043224c1f946d38c221b4c0d08821149613848278a518cc62182525d009200a0ff43858893110e347c46e49e58f5a) (q (ReplayFast.packedGroup 6 0x333e03c8b40969311245a44c5d8246043261fc6190c224172612d1b1197d2fd60d08bc69777155c68b92651a292eb60d091c0974f07ec5d64ba18ab247f234dc78b0d350ebe33083ae96b301947c147ef8f8a46f441f82c30fdd2cbe5ae8b2f24b12d0e5ae9259209a2cbe120826919ed2c5e04e8173162e266a595c17313352c5e2e28186928703b404948b99036054a442c50b114d21be0a384ba901f1c741bf8ea4811f187404747d581fe43823e7c403024607f401a46d781fe426a338c0ff2149192e2378e64813701b4437408f8c96023c04d850181fe431a04dc08f0c9619c483490c50c32186c30890cb218630fc3e78500811f192c338808f01fe496c6678b2f22421384308806d22560ff41e68497110e11c49608d02811f192c338800b000e142436b88b9174221ac03685571bd62ddc442847107ee100c45888ad011e203c3f188190fea314c62e84dd02ae480408583230242016406b809b00fd1b5e36b88cb1ab2366c59588af2356358a36bc3c50c32184446b87612105192e301800b0c961f544a180ff0c32186c30890f721c243d416284e107fa1b5c1e68d2f21aa220c0f981ef105a0bcc5fa494381fe41c23eac64b034219c43ea8943174e186c5ac90de9287192c3ea81a109b62c5c3e783cd07fa250a58bc6110c32192c25881a10ce234046a183fd1a1614024a1cb591af51f3e44191fb0f9d1f56338906f0c32186c308907520da3464839464b8342180c0058bbb0faa192c07f8b43162e186c308916d00da1c2c3da891323b233e40f981fb228207bc16d82f3128645c258bc61b2135192e3ea8bbb034203fc612864b07fa1864036870b1642224c443844907e20f3423884e1011e3faa325c1a118c21384308806d162e48ac3da921b0c963fa2612c0ff0faa2eec0d0870b0c22224c44390af14520ff422483f11cce3092325c7fb23b2192a693c61b1f291f563ea8bba98d7136c6af4bbb834219c45dd8c6b01fe429430c861b22fe458c1fe84e1079a2c5c4438e691fbd31ae33880ff1ac12eee0d086711d3231ac4658d27182222dc45a92c7175e2eec6f74d278c3618648b34c6b9a4e186c63590989d3319c468d86bf0c223a6276fc4dd09713ade23b90269d3306843389185214e13746088b17116e39a47f04e9586261d0a73ac377031139a6963808e9ccf11c404748918a122242732c94116693946238894110f938362848e0c9c2b13fc43e486b8c3621aa706c601248a22d459a84bb085a4702435c61d2229200e4358802974f186c5d34e038c36184484e4dff801608fc06a8323247937be30d913e97772eec30d903e9bc314244424da188e2031a6cdc61d0c3218448994d8d89b2229a6bdc6190c2243f26b9c6190c2245626b7c3fd051d35a62ab8d6787fa2dda6b1c50914d9356630e8d589ac318448be4d198a02481468c4d5f8c32184485a4d5ba3660a3a6acc6112245350e30890ec9a1721fc8d5828f106a19c46858baf2189349e30c90a89a37184430c91849a33136468c4d13914610da5a4cb4923b9342e338887f110e46ac963828f202e2eec8694d01a2fe42a487788cb230933f69228bae8ce303fc3384c538c3a314a675c0651f212e8630c861b22352c7658e80d08ce31874338497f82ae13844bc4671974219c44bf8fbb24b632240ab8065165e2e843388ceb0d7e0f1427084f912f2340467e4bdf82e62f7a681d10b177640a2680c003177d33f6308912a99d719c45d08ccf8c3218748964ca5a5822efa02ec1f3024201725fdc6190c223fc25d0c0ff19d619c45d08bfb194a186c8704cc981fe3eaa5e4cbbd175d2e8607f861b17f619c45d08ceb199e068484d82c500ca2f243e29041175e3322667c61b01fe333a675cba10ce225fc30d8cea99db17140c44ceb81fe3f525dac61b176933a630d86111fad336e330915699a7186c7ea4ccf8c2245b2664cbbb22812fee3388ba1168718645a1405d87ee01725d0cbfb174203fc652c1a10ce2329430890af1787138458b4ba1834219c44bf8cc9177a2f0c07f8ba0999319c44bf861101fe3fa265ac6111fd12fee0d08bfb194a19c407f8c618c3218448c74bfb834219c44bf80ff1fd6184c7f48bbd17862e865d78f8517763f22338c67117422fec30d861d21852fee5d0867112fe186c7d3906d19662e9e30c90e49743184430c8671096225fc5d0861d0c363edc27c88d720fa322465a8bfa974314240d0861b17422fec0d0867112fe3f5c5d38baf18c132ce26e8b1697f714245dbc065171919c625886709657136492b46718c2219c258bc06503420b145db4671962e2fec33884db12fe2cac1e2861909f232cc6448cb582ae25e2659c6190c3a432487e82c500ca2eda338d07307fa32cc310867120e932ce6528cad834241a2652cbbf194301940014bfb934218645c885ee962f25fc58b8f8f09b63eb4595c3fd16552c5e4bf8b170c4231242f74b17962e25fc7cd8f9103422ef45e18baf17f5322e147921f24ad32260b38c83869e3a62635c3fd166d31867e28bbb1f01317630d907c98a7186c7db439387264bb25c8c4db1721313603292c09893136c26c8f9c96572cac58d48b98c3a22e25ffd21b0006111c45b8bff088530fe30e90c89843186c7d34c178c223f2a608c4dd24ad2fee7bc8bbb1f25140626c850097ef01943e24bf5921a) (ReplayFast.packedGroup 6 0x9961e982650da2232c31486250fb241bc83591b303462182465c00f011e492c13243d384ca003c04786b70c1e136c13286d10c52189446c81a307a6232c0bf846f22910f4e36882650c52189446c81a321a611bc1e948d989b62d6c46c85091196229c330918691b346cc5d090f28e8f068c5ad46d184ca1adc04781d70c52189436887470fb3142446c8bbb034642443ec90969777476c49f91fb257242e246cc08f0cc238dc84b90b907fa46bc1478cfd21111f662ac8d668e8f41ac8e19073034618041fe924507e211b4220844718d11b4658d846d09b6099404786b703ae1894314817f07a7136c36885590cc247f40d183d321ad1b463a3910084cb1f643688bbb11b209943ec86d1177612c40be851b09b614245aa817f25c611b48c68ebf0ab2282a5ddd07721e246cc2378bba95cb136c5ff46d18fb209943689077217e14242ac86612572488c45891fb08da11dc40c91db201a000413a8dfe8da32c6c23684db02fe2c6c23684db0fb2023c13291051cae4a6c33088af0da246ac0d083f1219a0ff4734862721fd1f665fc84b10a363784258817d2392142c3ec8a0b0ab2155c85647d98a162b943ec90aca39341bc8d988cf8a0e11bc467418188de06026f0c4db09622fe40be808f04ca146c00783c50a0e12dc45788ad2356471446f83cd07fa37843ac92e308da3afc5008a0b09f215643589279230d3afe25b88b7114e4b1c00180650cc23d948298fe704ea47526f9c6270436153a6f0d1b3114e282c9718c8b8ab243ca5fccbc504ca12c428d808f17f2322c6f081a1128a37cc8d790889be7142c25885590ea6282c23684410b1e15c42dc8ebe9bc313640479289217a1ac40eb8627134242e2645cbc517f2142c25b88af115a46ac8e2875908da37cc2204bf98a0e41e495c91fb011e4b2c94b8cac978b136c58d846d17f1236685f90ab0f83142463f426584ca12c428d87c11bc2068c5e29077217e42ac28488d8978b068c5e2907920de141c46c4bc58a160b940d184b102fa023c5e284cf09b245bc41f891114421bdc1348723047e0ac41558cbb02be156485e4bc58346002c00384b7114e322c45783f707fe20048d0921f023a2f140ea48d9a572199446c4de1896205f428d906b2392423484a85070aae378450588d88f8309943e081a3259e41dc85f850915cb2b9495c52cf8346345483c8507257247ec965d1c323b5345628582e503464b2a3e0c2650962146c84b90950a0e1d4c23685050882163c2b885b91d7e4b3a132c4db0962146c68a826503464b9c3e08b5b21e11f060d184db16aa495c28488b7118a229c00184470dfa3d8c963806520a21f047f252e7834612c40be84db25ce141c8d988a6a5cf068c26d82e50a1612dc45788b7100246840018a8f144209a411f82b1028e32ea132c4b11a2a05f426d851b04ca436c8a6850925c509962588d1502fa136c28d92e70a16136c971914f0ab219845058264a5cf12c40be90dd21a615543328507141647f2971c55714162d6a96ec5710885345658d846d09b634540d186d125ba05fc3309104a5bb136c5fc4d15963611b4258851b25ba111c221854b0b6e34542b691fb25c637ac86e86610f1a141c50991daa5c737ac86d52e192221be296ec4db118a0f3c44191fb25ba142c94d90dca5bb4a6c8b051f3a17630b61998c2ca20730b48814d639ac61e148f952db8f0a19e2967d06b212e4a2484a52cba2de20fc48892550c0145be8b787c4a513156494452ab89b6155c68a88ad238a0f3c2248b5b034606847da442789b622dc44388dd1a2a109c1e752979c0a46ba947c1a3034241ea945d0a90fb242ea944c6611835345e2ab8d1695cb47ec5724823a66a11841338823092949ce2df856ca3631e148d84c5983e63162932c4e11219498612e87c7266a11843b38680a4ab4954510516f8a16201445a916ea4ab1a4437c4c2d985a08fa8d8c6e50dbe1f9c8d8525184ba118433e4d378cc234da7a2c6611e89493634f86989ac71e146b1923aa47b1e143724e738246047206fc08f235e037c04783c5000e46bc12b8e72a46b15bc02542138426071a739c5f10bf6264473952338cc244a2918ce8d235d4886036806920952bee0b981528137155c57d809aa43f3cb43328f22a43b20640a851af800e095c8d7521989b247f2902c257039547c63309096a3a3155c8a751c9a12e199484651c38cc241e28d9c6610cc643ca8d8c53f09e92e9e91c9215174d2e965d292588da3136c36851ad8b7e17d28bac4db10f12e6e0058007173545be4378a8ea2b301a40b9901b245522e60348173117248aa407c80f0e2d1c26510850b0e1140e67498a1f1f9d09963688885229905264cd89e1029204f4501826512f1406e60f811e9e8b476c79ac90f1d0531f64a38c7c9de7048c161810c932b10140fe8387132a3b1a771c72f0e2d3a662ad84389cd30ad40eb4e67801e2a52732c1730f1a26a263ecee918fa084467d81ef03920a441bd92bd0779302e6058213039248c40e34defa57a00e26b1c76b1ac30de43a04d59943e09544c84d438dca1b7418c8d5c978f068c5e342b580160ad42a38253041934be00382551de6072c15582d11c9a08da68cc241046d139629584e505e20ef2612c1a103f63092685c0ff21e9340e07f90ea816f09ac05b4d01869e059a67bc4051641))) (q (ReplayFast.packedGroup 6 0x1a02322d245178115460d181a121810e4e003882284cb099426a83930a9b1534007808f04ca483c5ae824124b20ccc35d80df0aa249d438681e505760b0c32290c5219a404403685570a0e198c728464581be06840d88833242a32f421390168aa3153426d80df011e15448628747119515462a684db04ca0ccc0d0855116b6037c87885070f8e12dc7d48ca1116d15462a684db001e023c132833301be12fc3e392ab21a61b4c876454d81be32b4528906e872709941c984d584ae2d721c9c265011e003c25883c5072649d426a84db0d76483c19992590a361c3413981e5030a0aec161854d0a0e12dc45687f5021e055436c85ee8a9b136c13280df011e154490a8c0a89ab003c0478265072649d406f8cad20ee49842838bb71f1d0e4e1c984db04ca22644198b5d0482023c32280df0962498426a88cb1f46068c2a644d5878a1e740d882c309aa43f45e490d88c8b0e4c132808f001e12fc132925906661aec26d80df011e2c6c44c846d23ca20cc3b9854b244a15422f7ccd916fa04f45f3455196ba090419988d90f3a440a2a6c0650f310e4e13280df011e003c8358cad24c23e3c0328393171a0ff42839073097e41da272c83123b9135635691b089a3448c8138df31e7d12d61fe890a892746ac8d083f118b2074a1c9c06507250b763ba82dc87a722dc44384d910f10b76120868082db3ba44a3821119f6093473440df84ca0f4c26c80df096a124c0b684db099e0b7426885ff0002251426a864b000e41fc47c83332415135632590a889a30994367928b20fe1e142a642dd89b60b740d1908d1ad2424216ec4d909b6142400386cf20fe42ac84690a721520b941fe82dd176112d624980df02da0f4c26c84db099e099404785ef001e1aec30784b50bfe068c000864b211912d600386cf2516134483f449382da0f4c26d850904ca023c00780070926268484184b51722222c5c681a3176249640ee9090896b0194368449387a6136426d84cf04ca023c00780070926068c9078627251e1344849449382da0f4c26d84cf0a120994047800f000e2e34034806509262a5425a84d197620b54322815e896b49847c8449389b2136c04784b1078a235c7ce8e2d1a5e18ba06fc49304ca0f4c26d84d9001e023c93a84b5097e05b436780df20fd124e13283d309b61364007808f24ea124c25ac1a3128a4a3c8498b5d0666093412984e48927023c007826524ea12fc0b683d309b2136c2848b8d00d20194249854b08861414223846d166a22248e28a29185a40e2249c08f001e099425f891e85bb07cc249416d87a6136c2848265011e002c0d086cf02da17bc16e90a707fa35bc6ad8b771112223c034814723b2307c802811f04ea0b6c5ff42dd811e09942f786f3096a14240d08b8d00ca01a426884d509b2136c3f9854b0aa2051c2218505088e11b43e68b3518e20b72379c00f011e099426c927509b647ca2f7c00f238505b60d086cf07a6136c2848ba10de617bc84690a721560b940b645ef89b606842848b8d00d201942f7891f96ee0ffc3f945ef8a12068426d8b8d0d9e13642a5814708861414223846d18e236a42f782e5212117be132808f001e17bc356862b0c1d1fce5bb83fd168d1bce1e984db1742068436785090de64234855916f05ca20fc48886010df21a448cf46f3896a14240d083d309b62e845c6862d09a2135426c8ba5186a152c2a8814708861414223846d0f9a2cd416ecda907f2223c16e8c1f121e4b5409693310fae247c3f9872d0f4a1bca61ac3d317422e9431681a109a2135426c8509244a12ec5bb88af23f60fe4400931d23b64b5423a868f0df21bcc16e87a926152e9626c84db23e609925d0c1a10d9e0f4c26d8265011e003c25f8ba1211a30d48534ba1896a268428481a1011e003c1328b8d00ca01a425f84d109aa136c5a3854b0aa2051c2218505088e11b43e68b3507f2223c60f92d5025a1f5c71387f2968f37ac2368f9b1e4e2cf480445efa32e26848c444b587fe2d1a1e9c7610962003c0478265096a49d428d8509078a17bc5d08b5b25c628042c683d30add2e8625a8ba504ca023c00786bb0c1e189c5d04c2d96ba0ccc92c8c2d04a609546de8ff103c214ac7268f86985b39c48998fbd164a078481549e58d262882368ce252106287c7cd44b58a1212c41e284b50a361b4450084f9185a099225ad257115e46ac6b78ba504ca023c00784bf096a068c4a291af221912d692b88b70a12328425a92c713c92e965d281a10a1212d4132808f24ae22bc45b91ab258e35bc2f7800f19fa470e313920e99fb470c8264c3599fa35ba5d2c1a10da3142425a826524ae22bc45b91a1258e328436885ef174a1e7c7e346d193ca495c45691c5079a0ffc1fb817f0bde11b48288f630da23f924f2d257115a47141e683ff07ee22bc8d58d6f04ca023c00784bf02fe17bc236904d1fc23d7c368c6d1163d1b6627c86d913ca30d28e1c27524b143ce34786f882db0ff40fd816ca1af0fdc391865aa07348c48864ebf8f4a1e9c3ad4e698afe0ef26ffc3f7051d378628384b68f33136c96087989acf198c8294c0b910e22dc43c4a7b8a0e29ea5ffc1e919a208ea5fcd03922212eee3138c0a8c97155c3254ba19d7a46bc89148d99cae46bc86648cb9c8246bc86047d98d6e18940eb46d18bc615da1e9c5e309e9) (q (ReplayFast.packedGroup 6 0x1ea41018205060e00a4318895708322852377c52f1ac2267c4eb80db009e03ac4a281a1073a35640058d6f077a280c0f786090c520aec28d83191416285c08b86ef219935be4eb8d6f1436379454082ba9bcb1adc35d85e69adf0cd44cf83690322068c3d28d6f13920be42e6885702e60b9a6b7c9e31ade267a6acc9e313ae251416082b90c121adc35d85e7143635641de8d6f86aa04f44be4d6181b606126acc1a1062e0c6495e8967142e008c3768f47219a048c8434cfb9f6a055c83d43398342068c17690c10a164442145c59f0911036e10381a103460e04139899f204605cc860404f840e06840d1804f12ae0a1c4dc8339051609cc81180db04ba3ed2145c04f12ae0a2c4d78207050e26e411a83391406278c0758945077a0d644be818519b304f44cf4a0383420e841d4831b062a259c4e48185133e236c080810512fa280c2cc92b28673013c4ab828704ae26e2027c20701d625140d18339142a0a2414689b9135e336412981b304aa272407c80f70bda179402782210422259c0c383bd02de267c1bd897d13ae0404088906a99b3081c11a80eb128a068429781d904e60e7443989c905761ac40c2899f11b63364027821912ce0ef4080835912f9336607b80fb011217b42f9897d09ee041c501452f8342068c8118207218205cc4cf838103090ce607584af01f21f1c20c80eb040e25140d081a306520cb411a9269077a26e44cf8285135e013c18782190442259c4eb830982224302103c9bf040e0a0c1408a150612255a103c9bf067203ac4a281a10346081c4ab8499133e0294136885907ce215c2978329065a0ef417b89f113ae0c3c18889af12ce00ac10149f185ee068c17382e9022e04443748a0b12ce0c7c50b86ed143627b62df8d608f77167c65b816e8a5f26fc0d18339040e255c24c899f014a09b40db819701d625144f1813d12fa08e43dd8a190f4e0cf41ec82f70a5e0ef211cc359047114be4df83390932267c0d1820712ae029413689e3027a25f40db8197073e14bc4eb89e30f7628643d3833d07b20bfc17e8a170776259a3ddc59f0f8e05ba297c9bf040e255c24c899f014a06840d182ef1956408a24cd269047d0ce61b7836d1436484c4cf430981d60c22103c0eb24b226fc1038a15061312bc74342078d161a3450d89f923de3a92075c20712ae0a8c50a80eb137e0e8c345868d143627e492c8ea4840f03ac4df83ab04f6068c10389af05320a844dc8a150672267c052836d04da21740b0852f00de01dc03d897d235227c2103c3a3040e062c9098cd91435081e1d8802f03e603ac4df827b0342068c4cf80a506da09b442e885902c20f9c67d90231e1603a4103820318f2126431683090c5227b43dd8a16805f00ac017896699f703ac4df81a304f6267c052836d04da06dc0cb83ab049a26e42bd8de51ab2275c17d8cfb07b135664dc80eb137e068c13d899f014a0db413681b7032e37946ac82a513920cfc6b4c30107b135660758236867303ac4df83a32426062c50d85c50d2a27e2075c3a3052203ac19c8a1b16ba17d2697d1110f1a444a67ec16712f90ce61d180eb05220a544ab8293135e0a5c50a87ab0316267c1b889b91a5e35644b381110b92275c19f833919fa27226acc291052a255c14989af052e28543d5819713720ec41d5827b19f600bc22283090776285a222c1a103461112017c029005e49b44f64d2f8b660dc44ab819713720eac13d81a1034633ec69789c906020f643e49321108e21440c1820301b2090a697c3ab137209ec4ab8371060e259c67d83b11a5e25f495981670bd62c1c009926a9a5f0dc40cb81a100ee090c94992a505f604f44eb8cfd854a278a67dc347068a210e50c923712f90c1e0d081a300560c1c2e48203067e0ce442189c913c64ccc15282e713ad03ae2f185e1052a255c14b8a1509360a4c4d7829104de0ec41d580eb2566255c0d081a30f1202440098cfb1e7503ae2f185e1137226bc1d883ab04f606840b7897d00ee0d14121885302c203ac0148cfb805649ac4b34cd98b8a27e434a89bf052e1a2450a4cd1854603e2656c96513aa04444ce4c7d853a06840d19023218205cc0548997095e03e40468471088244222d3c5a7057d3166357800b0992001430f8b90986b1abc26546fb83421bea616c6af09da13225ffc60917cf110c26584cd0b2a2eee29a88bc9167100c4594b0d8b1a12f45864bb78b1a14d42da85fc97232e4494e4ba580ce112421c46df861a0c4c36f4ba181ae02025c8c3e9094a132a5c6d29d07ca14d47774b5f88b60f925adc55911712d1e3588524967720fc8f545d78c2639da2eac3690bad079e0f385d482db008c0b642b58c120ad254ac06b1ca107860d181e0831b065c0c645cf80d6173a2e4c28b0b9129461e0927a9343008c63e47d180461f422d6c3b10b591d1e30b87468cbf184c32f49218c3a46ba432c6b510c9092e30f824a8aeb1abc2ba405b802603b4010805a82ef065c0bb4179832e05e248fccd10771242e1e0801091f31e143b548d98c324aba465c677088522663148b3a90f307ec648483180323562411c02516bd1fce69e83ca8f9b185c5dd47998c4e086c4904225844a00540e44747801200345dd46f384ae08f433e867b08ba051236cc4db09b242a2368c3c12659197e355865e8d9f4934249464b8f0a) (ReplayFast.packedGroup 6 0x255c50a8301005e126c10180e902c221220b3c09b06660cb407581a103460a04888409b81d6036c0d081a301360dec1bf82f124b2081a04dc04f01d6036c0d081a30bfe094c0ba827104720afc1cd8007221609948838167061e08a411582f5059618543ec840f0e9e111c88484cf0135059e0d180eb0342013c11c839b221641ec0ba80db128a26bc16381671c9a0bb419c851b1415059e07581a103460d640b342c78472272418081a101d6068c83d855113c60cdc7318e5f01b626e45ae828522260a041929111088a0bb401481230262259a11cc17501b625141868039047905d64f1804f0342068c0758e631cbe036c04e8945137e496411b8361050244441768175135e09fc136885d036e058411c89c906a60ef414d829d12ae2854017932a84730cdc6b4417581b603ac0d181a124b20a0488882ed046e251414c83bd20f608e40b3c25912fa055c7da40eb809e09d411f80db05de0bac4a28329077a013c44c827524b2179c50d89bf0d2a1a2c4fc8a15054633b44ad40db809e25140d089d701b603ac0b39259050605d444c8205047e08ec1968e2f0a36179c18d8a0b1436259c3788115219905d60b3925901b606840d181750d6e08fc888832d050105d606d80eb02ce496415d832d050205d2141c6bd10990a0637481a30342444c2f38e7a82eb275c0b389bf06ce03ac4e482f901b6013c04e81a10346444417486b710ce0af442d80ff04da442c13d82830502099450a8957220e12bc62b86a882cf275c07589c905f2036c02781a1034609d413b82711cbe398c12982bd0576430407f83230666059c11a910b222626e4132833f220e07fc88882e918ae4ccc88683d90d420a1c50a817512ad094e0d081a30d6e1aec6f28207a22239ec88940eb81b6275c02781a10346081c13a8e5f1cc603ac4f1839d06be442c163831504a626ba163c207009e2514145ca811c99094e0d081a3009e09d473182c3062e0b3c4b3910f20f6137469984b9067a22b42e487f512ae043c05f8cd881d7013c4a283290666059c0df823505ee0c5c16783151372259c4d780eb050a4ccc1ec8347068a2864145897c840f036c0278207062a251411f832d1c69081e4eb89bf06ce02740d081a3135e09fc17d826d10b20f9c42b820305ce08141298317040d094e01481a1034604c4103d07b0246259a102c02503d1036e4eb804f013a25140d081a301b60b4416682d51c9a26fc92c8367040e09b442c83e710ae094c4d782fb0406081417382e9005218b437481310e76259c50b811105fd09f617e899e84a7013c4a282d1059a39340d9823a840f09fc13e89af036626e206dc9d7009e02744a2825301b60cb40b382c712ce0b2442c8207137e393411a831b0685081e4a281a304da081c13d83bc85930b1c4b389d701b6059c19989c905f2068c42b82e90dd20b2418f89f1142e0bfe4cf86ed05fb123c50d42c981b60b1c4b3832d04a625141de824d0686087409842c793ae036c0b3832d13920be4129804f013a25140d18195058e39341de89bf04f6093413689b9068606dc19f82a107b21eac50a42c793ae036c0b389c905f2013c04e81a101d6219c431885b2506081c4df823513720d0c19f831d058e0b2450b81010d8625f44b98a18840f0ec40d1826d04fe0a0c14089af142a255c1118175895e1aa20b3c333065a0dac1b48a1b133e171c2fa40eb865a068c4f882e7133e04540c485c11415036e12989c913ae013c4a281a305760ae420c86050d6e001c11f92270392393413b816706360c746f2897d12ce285c50d81010dda4252027c0db02ea013c1688252809f05d44eb80db009e081c0758945034614bc4f1835f0a8e0b341de83810706267c50d81910f4a0bfc4b382fd0222173417342ff8f4a06444eb89e306be068c1dd8a1705fe1bb417485cda6660f6409e833d1085168e35b82c08a8f05d429780db128a248415c452f82ea036c10380eb128a0cb411a83bd059a0d0c107831b12ce03ac4a2832d077a036c0ba8207046a0b341a18221139226e40d1861d0b4603dc4ab816712fa01dc0808f92868707140e186050487001c15e417581b6081c075894506f60d241de82cd061e05d41a189e282eb03ac103837b128a036c1a483bd0626285c3d48175133e0d8c121434986523b92129c32904a60d242a382b88833251415d82b50571090e4cf8191040e0dec06d804f01d625141de82f7059a0c4c18789c9142e0c1c50c8243068708d415983359aaa0e22121c99f13c6489c09e897d03b3167c0b7417586f6061206dcd610342076480881d90342267c6ef81a32046376c06d804f040e03ac4a2817504860ef417b82eb13ae04444b3831f062e0c6c50b89c9135e0cd419b833f13c608d44dc43358342068c3e492a50b9a211c9418857040a0b2439282e8860f06841a186c31c724a92121c99f0652278c09e8c8312f9076606d80eb128a14bc12182eb077a2a0407580db128a14bc12182eb077a081c0ec89af05e6013c4e48301030a0ca44f183350342267c0c88363060e4a94420813d064e25f43a2835d0bce47a450d430782e638f2121c0db009e081c07589450342275c6b0899f06d21bbc1948235077a26e417b89f110ce218c423885125060c1c4e4833f04860b1c037815719f90c1e17b83690342068c18b8319062a259c50b89af0222)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbc2dd85b700c2068418d902f16c6433218dc02f0b6a16dc2dc831b0a0e0c964fb8a130d2a26f218dc02f0b6a16ec2dc80df065a0ca44a2823504de0ef417b82eb0a0e12ec4ce8a13136e275445781910f4a0dc437691ab13b20c6418e831f138e26b44b2833f050a111401883f28613037c199802f02fa16ec2dc85b7064625140d081a32226442c1848167037e0c9418d9110864b068c0d0910b0b6a16e4176871b0e66443c860907b0a120b1c26e8a00863706840d181ff2181059e22080d501a6059c4e0430981be00bc2db84410b7616e42f2832d064606840d19023055e02a411d808d0f650abe0d081a3204609a413c8297055e43020dbc9a9036e265a157c1731a1a26a40dbc6891345059e11d8021011a101a0a4c4dd029103de1ce92f30735037e1578745005e08fc0db80df13fa06840d180f7204643040b380ff221605f40b98265047a441c148827907060bf42c885830ae1059e07b802f047e06dc06f89fd055e059c0d081a321821d141cf837b07060e74160910b0d621adc0a5911104a60bf428589dd142604442da85190a7625aa157c9fd0342068c07b82af22250bee01c8b5c855f068c11f89fd01ee068417d910f0d760abc1c187850ed90bee11f89fd0d761afc157839f07420dec96f42af847e037c07b8166840f068451389db12d2288c088830881ef08fc139826f128a0be41de82eb01420e7401781b701be27f40d080f705820ae435b86bb1bca0c64163820702960bf446d82ff0a36041495882fa820b0e740d082ae81ef08fc139826f128a0be41de82eb01420e7401781b701be27f40d0800b01ee1d14163814b020a4af424183190c521eb428d82fd11b60bfc17d82af855e137436089d9225d041617580a103420aec3048de503de0bf418e831b11b60bfc16489cd12d2041450342ffa05a05cc86540a18d62028207bc00b000e08fc139826f128a0be41de82eb073a00bc0db80df13fa068410386bb16ba0aec95e887309060c5c18c86290f5a146c3e392b501ee0c0446d81a11d5e0bfc4b8898112f6045c184c6ed21990c064c789a912da261c4ae894d06ca1e9419d85c8840f068481891312276433c163820721110bee17d898285ff055c7d1815702e63df217ece5d131d0bee09e89e885f3096c11e42e98342269c4c18a07139a0b9e08388da85930abc36386c113950b1e2c6865309ed0abe4f0874b141109f616682eb0831096612c914122861374845425984b23074847425989c2136c8a9420789ba2caa06fc1b7047e00bc103828101be09f411f8275128a0964129823d0d6e0aec176825b1c9909660d1802f047e06dc10380ff04ea0684885907b0aa2037c3c5827d0016001c4a280010d762d743b682bb04820d6c16d8e4d06220c3c19c84bb115e22c440087e3023a048c79d80571736035c16340df84fa00bc11f81b7040e03fc00582750342068c06f86bb16ba0aec140855120f6442c982824104ea09a44a281a10002068c2ff88af1162239c98e87e30d3a11b406780d7055e393412c82c799ae3ed2157c2db0342068c17683390df24442140c9451241037e13e802f047e06dc103827504d2251449080ff02fa001c0d081a30aa241ec88580df220e0a0488786b10c3e0aec3cd85710bc616e42da851f051726a44b5811314250a062ff82ae84fb00bc11f81b7040e03fc13b827504d225140d081a30bfe09f483d910b04ca441c140828b02fa08f401c82cf221e0abe26e84b9115e239c34e828d88da3052145c281034600bc11f81b7040e03fc13a81a104fa442c83d8551055e0b0c13b8269128a17fc5ae8039059e443c26e84b91a6622bc456877511ce1fd43b6869d23ba31742dc846d1f6a2c7c79d4281834608fc13e8275034200bc0db820701fe442c132910720f60a9c15782c3000e09dc4a2878b05022d743b680390eea0b3c88784dd1a650a063c5894504a608f401c83190e361c642da86030f3615c2103c275128a081c13e828104fe094c35b82c1061a0a2a140c277128a1aec5ae9229058109fe13b80e104d909f64a28ee5059a3932136c9a904ea25140d081a315023934186831713ba0c244b5420784ee0afc6f286b10c0a4a646ce82b904ea06840d1887705ea0ea417b83130622052c10389a9144e27ac4e789b1144a25ac0c883630f4e0cf418386c30b920a34887915f12b2279c9139085080d081e15f86b10c0a4a646ce839b04a6489c0e4801d256e13e410342538342068c69742078736146c0d182070f1a437484b915f22ae142c11cc4dd0bdd081e28d81a103462fe486d909522aa055c284897a836f08fc01783811b2505d62b8858f0881059e13c8291047903a614e809a81b71e344e18ed11351026e2db85b91381013e1be82c0805f00bc4fe802f01b6013c074809a82c315ec1de40e9865a0ca44a282ed01d103ae0668ced01a1026e1968329005e013c4a2809b01d339344ba83bc81370ccc04d89bf01d20dbc1b6827c81d3036c18789af013626fc13f831112ce06541898a170f520bdc15289c90652013c04e81a304da0c1c0db8a1907b21eec1a0897c8137036c18782a5056600bc11a8334805f036c02789450342068c075809b065a0ccc01781bf05020bb4888402f81b6026c15289c9065a0ca4027809d128a059c17683bd047609ec4a281a1034638bc14d829d135e) (q (ReplayFast.packedGroup 6 0xbc06f8333013605540db91e08443052c8f041b78b1e10f42b941558002026c06f8333065a0ca4017894502ea05541de82cd05060c3c0db8235241906de8ef800082ab06dc06f8001049a00bc199832902a906de4ba800082cf163c2b9415585260a5c074814b25a103a616a86210389000604d80df065a00bc0d081a301d20554811818b0002038c0b390c102e6265c0db86950fca262a0b3c9a913fe479c057886d1385000607481a10346430406f83230666026c074815508da0cb40c581a10346408c88980010bfe05cc6868153103a24b43af8167094208820b3c09b090e05560d181a101be0ccc0749113064617fc0aa826904da11b40b3911104a601043af892b11d5059e136846d01d206840d18167221637ac860416781be0ca44a281551c9a0bb4136802f01c6026c0b382830abe11ec18c85fd0a221c6a136c02f01be05540718329128a3934074809b066606840d1817502ce11042af826d05da0a0c18c82cf0e36443c83d92b30a2212f422a85fd1f6a11444bf910684db06840d180e902aa00bc06f80e306522514726826d0666444c19185ff2222094c4d4827f0ebe0a0c49282db06224c74860896b02263a0a0b3c1a1034603a401780df0666444c04d8c6502cd05d60ba817c82ab068c0d080df066603a4889809b005e0554632817d02cf44241e884ff18fd05560d081a301d200bc06f80e3218209b404d8323128a00040b3843d08da11ec6f5910b01fe157c2fe827b000a008405e8f3b055e223440c815102aa024c67d42af81fe1af40d081a307ea0fc427f83ff0992139c883427b8476090413680df01d20c8c0d080010346033448580d7010e3ed483d81572402205403f426d81be365c0174177865a251418a81bf1c6903a606f802f1b2e05dc06f832d06522514074827512b609b417581e7077a0a7c2a7426d82ee03a44ad8061094609d406f832d06522514102829f077a08ec765826c82ef037c071802e81d3037c1968329128a03a413783bd05d608d404d8333005e09ec0bb85710ae60f0c07f8283059e052c1848441095203e407d82878026343a0bbc0df065a0ca44a280e904de0ef417582f7046a09a404d8333064600bc0d0827b0ae215cc35e80ff05060c5c18a8319059e052c959919b055e13241848441063617f4290853d257e0a2c8f38177219e11dc68641778f4a06841928997131225344c9895d12da16c4143817702b61272192c1730f1a433218dc451125d0c2624387af094219fa157c09b005e12f428e85f3090e037c199802f128a1104252805f0516479c3d28309040e0dc415789b312a626ac4b083470b910c264cd8989129a264c4ae896d02061272157c1a111b6029c4a4894b02062552145c1a1206240448178f0b1ffe1e34091896a84f70bac2f585ed0b1a163c243844102fa1af407f84c90506147418c919a81d309ec074809b01be0cb419489450a2e147435e82f310ca18a438c81eb063221cc8db427b8136037c199802f0bd617cc2b98487088208ec33789c081d3026c06f83330646068419a80e908da121c25084a3041a036c81790cd1a1a05cc4d482218d16268a106ca13137a1a2c50740db8342143c80880db219d03a619a81a104f5026e06f832d065200bc4a281a10b6e16e42dd85b5041a088404d828301d2018419a82eb077a09bc13dc32513823a2c054893d202103a607480df005e16dc2dc85bb0b6a0834110832d0646251411d827b037e0aba13dc0df005e16dc2dc85bb0b6a0834110809b05060ccc0d081a305da0c448608253051503a610680df005e16dc2dc85bb0b6a08842f2823501d2270463e80d501a60084136ccb7259103a606f8235041a026c141802f065a0ca44a282eb01d20ef204dc0df005e16dc2dc85b5041a159411085e506660cb41948945054a09b411a887304f607ac3138d4b013509ee4a281a1034644244e0829d077a0c6438d827a84db09b411d427b84a611bc4ff426d8bc600bc2da80df04f60b3c10686bd01fe24142dd85b907621324199871f0b6e08841e1826d060f186c30786271b7d09b615283190e360ec4199832d04f2094c136427b81be00bc2db85b90b7616d41068221065a0ca41918945077a08ec0df826f055d088607f86bd0bc60cb4194894504420b3416a83bd120a093400e862304f6071a110c0ff0d7a178c1968329128a0a0c12b8221061e0ef413dc29305422702110c1c50c42188c482420d8612095c184827b059a083411183890bc60c242f0894501be0ccc0178c6309ea09ec166820d063a088417b81610b7616e42f28329034618143588a1f029615f412c89b51336281c4e28a0912aa28140c887a706e20a1c183427b81be0ccc01785b706120c6c0b085bb0bc616842f0832d065225140d183bd04f6093411d8c63236e13d414a834305aa4acc12c814b026a26d44cd8979140e258c4aa89d313ea0d143d380a70ba90c6e1968329128a0a94106830f1c5e46da106c61d04ae07120b0c32d065225142bd83bd05d60cb419489450af60ef410782cd02c2180c30482bd000e07220b0c32d06522514106800502c2181415691bf039208d41078e3482c32514194820d00160cb415e82cd02c10c2601785b50b720c2418d83358d6e0bcc3148720863700bc2dd83090b6e16e406f833300c2068418d9029225e44c473290c68637) (ReplayFast.packedGroup 6 0x2d7435d80010a960ccc46587708153051404d80010a960ccc35d8773128a02a406f82bb06fe08f493e823e81bf026c92c80a9013600042a583330d761dcc4a2838305f502a6054809b07420ec45b540db8342068c88485572215034604d833314a61dea054c14501361aec000854b06661dc43b98945242602a4139826f077a058417580a105820e7415d80070016003c551831716ba4af493a92e523ca17842f1850504ba19dc27b83e901360ccc1ce86bb058200040d080d12242153488a40d18342155c8638fbb222e11244af40a9a4b2026e00089450342037c04d80db020a0524141839d065a02a40f581490342000406f80db020a0e7419683290a960554141871f0d7a03fc26683c3013625141378235077a0c6416791ad0a6a466c28e8307127102a60a481a10002037c06d8105073a152c0aa82830e3e026c31380a904de08d46df40a981be036c0d08001020a1af42a580ff099a13fc0bb809b03ce0e9c0a4839d065a18a42f380d113823a2c05441e7834240c463f902682ef05240d0800101be036c082839d050605dc04d41498342000406f80db020a1af42a580ff099a034404d814904ea009406a895b0b7a2a120a4c1a10002037c06d81050d7a152c07f84cd1aae026c17980d103ce156c862902702e605244d441e78342000406f80db020a1af42a580ff099a0b6c27f9129219e40c40b9811f183e223c43e41498ab61e348934105a50a156c2ac912081a3026c068810504e60612082c49901a3026c44c848f01a2171473a870c81a3009413a89451382034425782a30d52189c3868eab065a351a06dc09b0002152c2828443248609b406d827508fa3aac11d81050312256a082c945011a0a6c96483bd01f70bac76540db8002152c282809b04da03ec75286290c4e0524117924301be068424385e10bc6171406d81050e7e0ea418f92b303ce44c4863912f205209ec287899c83cf06840f38559219d079e2848cac81b7052404d80010a96141407d9243090e17143138d4b04da3a94314822f01be068417581e503ce083406d928d219903ee04d80fb03770f043868823037503ee000854b0a0a490c07d8486828b0ca417c40fb847200042a58149013609b428280df128a17842f185c50b8611f407d8329028a0ef40f1c26f1a91051619a854b045e0bac0828319063e0af4358814505ee008c27b81a125660a2c17481e30e9244c4867913b2112137458b41e3834226a450489cf05ce2612082c54b045e09fc0d0825281f7052404d80010a9614142e1833508fa17142f185e1047208bc13692430886037c4a281a1047e08f4137844b0cee090c0f1802303b60b0415c80fb0d6200e418c831704fe0c0427b88db05fe04141034243847a026c11f826f047209b44a28def05720bac72142398002152c0a4822f013609b492184430a0a251400582b7047e08f438682390cee37bc3f38ea5066a090c24385e309ee13d43588248856f0f0415b82af811e183a11cc00b0002152c0a4822f013609b4221850501be25140d0823f047a1c3422586771bde061475282e9066a090c37082c9227a44c489d90890a0e08e2121c3c1055e178c121873d17c20bde18e81ee84871ac42eb8c670575052604d826d0002152c221850501be25142de802f04860554005818906120bdc11f823d0e1a112c33b8def1d4a0ba40a485390a321adc17982ba8293068437082c9226244ec0a4908885931b840d082fd05920bfa184c6290a350bde000854b0a0a026c12182b10b7a0bda13dc1a1064a47d2121c0010a9614142de809b04da090c304827b05660bde1ea82afa486121a129c559218e44bc129902884ff068489e90cf2062094e0b9825284f7026c000854b0a0a16f4921870d090d09b61968e3e84872514000854b0886090c28285bd013609fc13d8319061a09b4752919b0a3109ee04d827f04f62514000854b0886090c28285bd077a09bc11f82a504da145a13fc9450002152c2218243057a0bcc28d427b86522a0415f426d8a722514000854b0886090c282809b05820cb4752919b0a3505de13a8177040907ae0f588730475094e4c689a50dda26a2121c6bd0485026e06f80010a9625140d081a32226156c2ac91090136442a121c155187a2eea06fc253059a09ec06f86b126360c7418982431809037e13d825302c20b34000854b01be09b412b82af061e070c0e2827d000e181411e8e55103e09fa157c25704a6058413680df04f60b340008945050608f46318e5504ff13e413f427d803a3b6a0b0c16104f909fe0d18259140e25e44e286c3140a0c7c4b18101212e1564847426d84f6094c16680010a96068c12b861d23c207142ca845d041e09b213dc253059a0ea413f848904ae187413d820f038909fe12986b1059a095c1c4822301d1094e4a2825313fa0ca419683bd049a15ec13d84890d620b54074821f071109ee000854b0346166c2cb844304db05540db425384ae0d244a292d104760a5c6a883bc836f06dc8ab855b228d06de2ac91d082ab1af407f84ca81bf00042a589450346457c2ac855b22a6452c04dc6bd01fe2f9a017c7e71775000601780df0666026c0008155036e478400080df065a0ca44a28253077a0934199802f029646dc07442538002026c06f8333065200bc16682530b22052c2b8862104ae478c14142538002))) (q (ReplayFast.packedGroup 6 0x1db417b82c0863f0b0c267874c8637000445c41c1800237740e08e3a86130ffc1734307878a0c062fd85f119090bee12e80010a0a11b40cc83c50bf6095c12084470bee0ecc0cf83b70cea19bc17d895b082a08a41838d6d1af20c0403291b50cb20b242a9850f1b310c1e1db83b3045217ec1e285f7082a11b42f483a5060e196416485530c12358c17a851d057a13341618309036220cc41a8ed686130ecc1d683b7074a39e473e87531cd90c1e1db83b3045217ec1e285f7082a06640cd82a3060e0c145ce8b27027e30aa183ce7114ea3a32182c20103fa3982180cc711b210bfe00088c285fb31c46de42fb82ba141217cc00116b50bde3888740859317dc1d985fb05910ba622382e6815f067c0cc80ae85cf000459042c98c4a105457842b9878246e215bc0010f890aa6000921a854f01cc59042a387fa0ffc6c840af97520a8c53780af14b90a8e0cf81990f790a2e23f80ce850b152c191804a850311fc069427f833e067438342258c2e0892129c6b7057909163588c068473165427b4089841e0b3404481c90c0618140f7800b0579082e2f6841a83bf18240ef82bc8407100c31e8dcd07e507ae3149248834f166472a41a387fa2252027c6bd01fe0ddc0274197818204d20cac2f311d221920c9c5b9045d06463148ade831f18a4179816e83171af407f818b10ca138c16a89d107a1062e39f8d5d030b14fc264416f83de0a4c0f8415f862e0a0a060c53b0a82132205fc5410a3d02c635b919b066a022e29c8a5a8113001400392e903dd015614f80fc80a311bc81a40498c2e485a023c5350b2e17f2021c357091100fe30e81c6807b180c33c403b8c46071a01bc03b06fa00dc0c7803d0f8e08fc11e829104b60ef4189830d007e010c95b8195032e28fc5218a33089605bc51b84430bc216642cf818b0dc228ec06586c5147210847604043817e1ecc2f6816e807f0a440ca8193032e28ac05f8727007d00f601b81950326065c01e825d191228ac01d837d007a08d401b819503262a8402180c1155206242e38695155d00fe0c98195154a39241548aab07d62aa201ec03b06fa00dc11d803d007e02fc021c37d030900fe01b85d307320e541c881950326063c0cb8029145628c41a78d4d02ee0c4c1878a33148628bc0d38245109e21441f38937041621d43188a451482167c3358b23012a05ba01ec1950326065c14a82711456062c2f08e54807700dc0ca8197032228b401d803f007a065401b819303222a741a7818f1a9a05dc189830f158a2ac4021862d0c6a18c455c84ab1585010e0ca8191158a2ad42ec85d3072a010c56381eb10ea277c3964043832a064c0c881d9153900f60ca80370326064454e834f032e28b42ee85d307320e541c8818f05b600a403780ed01ea022c0448cb71a9a05dc55d8ab304d20c3c55a8495048e2ac4429884f034e22a41f38ddb089a080c03580b0807701440cb803703220654516818f03262a74661823f052a17642e9839507221f1c11e803d06260c341878ac51562010c3a28049158e07ac476862d0c6a18c455c8ac3008e00ec94040438322065455a8ac503262a742ec85d300862b1c43a8935252a0c1437485e680a3065c01b8191032a28b40c78193153a330c55b85dd0bb20e641ca8ac90f8e08f401e835906260c3c5628ab100a201542cf866d09122b0c35f86310d46348c396405583220654189830d158e07ac3a586e71dd501460ca819303222a741ac8049256e1dba024c1950326064454e804386b2076201fc29b1aed00f611f823d052a0d641de4037806e0df428f85e3031100de18880370a8204d201bc0370026322402140378326064401b8b15007a0c4409a85eb02d100f60c88037032e298c0c98b15062203d40448d4d047900de01b803d009201441e8803e80a30c4402a403f807e3a8470e84e11da500fe01f8e1109ba3ab201fc4d909b638aa01bc049011e181c8dc8311032e0644008803f006e04d45328a5d0be6178c24383eb14c100f6024823900a218143038613011e065c0c88011099200fc01e80370776298c52e8a6914aa18d47118ea709b63b32028c193032e06440288a4712de00dc0af801080a3320c188815f00a2094c0b785eb026901460af8193032e06440d1831100a209fc6a687c684ff093c13dc0f50129094e0c981970322068e523896f0345092612a82368487093410e81c680a308e435f80510492090c0afc3bb054e057a124c5d907320e540c98197032200a401e8037077629545238a5d14d2112c31a8a570e5a2474423820b034e2964152823c8487064c0cb8191048600444b7808b129d090e48581930322090c254846b0b3a166c4b791b90f66334433d4243832e06444a7801080a30c4402842398622187c02ad29d00a3014402a803f0a8908363f187f8840f1ac416a85a683d706540c88dad1569079e1aa816e834700dc0084043832a064c0cb8191153a010c52341a1889a22ac42a824682ef0c3422f4161861a2d74525925882931e1491d876d0b7216342b7414589ba33e43ce91dd021e1b2c1428347048e4a1c26040df8d620afa06dc0ff0d7a240491582db0ff63bcc15e40d18b1a16e42fe40a980d22bea04dc09b0aae15648b5409ba2e6156c8b14001928a000404d8333028a02a438692591c9a034406f80db059a0a046ce40df8136) (q (ReplayFast.packedGroup 6 0xb04039800b019e1ebe236818c8f531aec19982c08f4f0ecc1d282f50f161e4e199839c8f172d9c2d88e4a8b47067c0cc895b1afe1e2c199925901fe012c2d1854b0ad636240cf819912b635fc134919f107e198c237882a851717a40cf81990bf60a2a3c5c7331b1e0ccc6bc8509033e06644ad8d7f00e6152c11f8269031a11b4067800b0f96168e6bc82db05ca168c6cc475f8bd217c41e083c30add1d3e8ec8cf88e9b1adc42f4749833e066c0ce8a49005a2a7a39fc33318d91cee261883e8e670ccc025472d80de17dc2fd801b265d1c9e2a586468e17136c948470787ce224a37fc3e711262d8237ec4cf07a11bbe23b80b48ddb11b468346eb816a1d5403f46e9a58a467a373cd3b11411b8633a81d28d97067c0cd801301251a8e239868b8cc6345a182c68b060a3a32350c88f121e2a6a2ecc5d91afd1a2e0fc81fd1ce11a268ee87f5066d19d615b883e8cd70adc5e94659a3560772329c61b0d0118d62fb85fb0c6917262e484ba8c8f480440c83248c6b105451a463189fe0fdc2e146218c4e49da109c6170425180622c816a8bff11dc0c643dd87ba132a2f7c6271265177633183688bb3100c74645d38766066c1db819d039a07e41148aca8ba307e419045cd856e2cea2e5c4b90b93000c45b45c5968a040c56a45c3800620822dec003122916c6284850f1db1169e6c481231c3116866b880db1ba5167e287818c89e7251c43e83f31b120fdc20184f31d7916762388dfc8b2b0a8c75484031b05163e54d890f05ed162e1f880031125161644f83248afb0fdc97645539d0a155c744427f8bee17ec13f4551833e066c5684405833e066448c8a90860f0ecc1d682d9033606742028d7d1b2a35d418382c5193218d4565430789c235d4100840518261b14617427f8c4e106a055c06d1c31020e223825701060904055827f076e0ecc11482650336067407f8d8f1cda387c7448e4b024607e453e926f153e20cc09d858484ff0994120819f0332066c0ce895b01fe363c7368e1f1be2392c09183e700d205cc443842125d62a72055c2650016001c13f80ff1cd9020e18383c104ae090422380830156012c28282350646067c0cc8551000a004c0668a3d0a9a28f41d983ad076e0e946ee8e3b1c1236ac0b98157009915462f485fb2372121a2a7c4e1055102ae0418241088e01cc055854d833e0674173833707ee4764468805e8003000469c40db8002036a2a3c0011165151600088388a770004494453580023632214c001085114be0008ae48a430004650451980023d1227dc00122dd130e0008bf68983000437f44278002109a257c0010dd512960008860893b0004442449b80022a2a24cc0012431123e0008c1a890700048ac445f800223ca22ac0011d61112e0008e0c888b00046344421800246f220cc0011b41101e0008cbc87cf000496343d98002356a1ddc00116510ebe00084fa873300043854395800224fa0bdc00102f50e4600086fc870300048e0436f8002172a1b6c00125590dae00091fc86d300048e743678002229a1b2c001075d0d8e00085d086c300043df435f8002205a1acc00116010d0e00088fa86830004480433d80021ee219bc0010f690c9600091ca863f000491542fb8002237217bc00123b50a9e00089f2841300048d341df800218020eec00119e9000e0008002818f0004063418d800246d2026c001009902be23b83f48157095c183843d010602ac2fb8e3b031a02bc28785091cf21ad4736418d89864b5a057ce3b159e37740b9819908ee2f6a055c675060e0f0430781dd01060f1412b83b3076e02bc31280ab04562b6205dc2e50a1e0822057c2571cf2020c183843d159e0774223819f033a19dc33780af00be00041fb82a6815f377473083b3033e066c1db83a50456191c31680bb04f209ac057847718ea31cc6378a7116720fec3c9858b03190776041830707820f142fd82570bee067c0cc83a512b6008c33a866f03be377417b860f059218a4313841315b2141473887ad08ee077444d42f78be2095c04183070782343c0ef8e09074a0eb41db83b3002636ac33b8675005217dc2f4819b05ee1af435b8e7d1c0e39b42b88e790a32055c2ac850b1711077e04183070cee19d422381df0593067c0cc895b02b9077e1e080230bd2141417b833d02ea183c313812515b213240f9831f03bd020e18383c104ae0904223819f03320bec21e825d0cea19dc164833712b60c94041833d8bd20bdc35e81748107067c0cc895b0c1e189c1518bd70796080444087e301050c9600083b3075a0edc1d283251b550cde00083ad076e01cc1e085e907660e94114833705ee05d473e86bd0c1e0cf467b8e70867b0f142fb819f0bf6067431280bb1cf210543c683ff18622a340158ae8866f0f0419b85e90be20bdc2b8433780e615ac19b8e970673000466243378002090468e40839b7a020c6fa42c9860e0bec039843d04ba19d433b83c10bd20bdc0ba86bd04ae19d418383c10c1e35b46be866f0cee0904223819f03320b244ad83371ae10b260008d7d04820ecc0cf8199076e08a46bf82c91ae2034c13482350fdd0b2600083c51a7246f490d8baf0586133c6c886e505910cde0008447066e36441fe8b20866f000419b927f03e62f440d64337878a17dc2fd8414864b230c6ee42f78bd20e94199920f0d76) (ReplayFast.packedGroup 6 0xac16186bf07660eb416c8e05013e084c048c0650121084e2fb85e9099e13742708e4b1c8a03fc35e83d1003a1e8428e82b90829027e702802b0586391c04f8e4509c22d2204fc02b0bd217c404f80ff055648d204fce4700ce00ac16182130a96155c725809f02a9084e35f83b300560eb416c80531bae391c16187130366084c00e819f0332256c1df83b3076e46e41184213803a019c1098e412582198c4518091195210e2083c4490882391a029c05300c600ac35f83b3075a0b64702827d099e138472288bb088e055c083808084fb00ac1618063012105e622482a880ff055c03f81078fc60c92029c06300560b0c029809f899e02463448e0480a703646bc86bf076600ac1d682d9128e390403180530d7e0ecc01583ad05b21e841fb80911c8e11c4976409187660eb435f802b05b2116445d405381b235e470280630336391427080530006221c1e7807900f62cb2029ce0509c21afc1d9802b075a0b640cf819d0366017c1fb85bc80571afc029827d0122375c04f8da70056187490285f70be2005470284fd1af203640bc402b9c76027c6d3802b04fa014c35f85f7033617c470284fd058a333c0bc409f80a600ac22380911bae09f435f85f7033e06640cd85f1012e381427e8107048205e471d82c50f3a2ecc419809f056d0dc62248da70617097404b402b84fa014c72286bf0bee17c40ce8e0509fa05e418583cf0106221c90a83711b4e264408380131c7635e41628cf900562b4a1b8c0911bae018c001430b833606746478b7302022baa048c0531c8a02441858e0500ca153a185c6bf00a609f40488e050bee17c427e8179033601e403d8b41165a0b1412b8e3a84fb014c72284e11c0902466d38e05020e38ec162809083a3024c0c1c0831321056e6d38e45002618d46bc409180a61afc70285f70be213f424a8e3b033e06644ad825d1c82264400985d31af1014e0cf819b00a6300c6d3405380ca02447028053099e1a22048c15b1bae02447258e05058a38ec35e828301fe09f400e83bf0766067c0cc83b7074a256c8dc82f518ae08c20adc0911c96381404e815b03060b1471d839b050609f4311801d0396041c19182db03e609046d38157056e0cdc026883f0fc201fc06c80a51c0e07447204183813a056c02984cf1c0a060c3448da68307041c71d801b013a056c21082411321041e0cd819f0f11014e0488e4b1c0a041c029415b9bae067c0cd80630f72058c6d341078d7e066c1cd828307a20554227815b03061b1408386c7172d060e0cd819d15ae1b042e2415b875a17c43b3848880a738140cd8481033a2b4c0cc8bb302b605e40488e4b077e1afc35e839b05060f440aa8e8f089e01cc64e8c990b660dc41858533030620a43eb812b005200ac0168337159632348ec805319f238ec311860e890302447258e050d7e066c2f8819d058a38ec1cd828307a2055422784810afa040457a86c315ed15f65c186c3170912063b385a882b7056c0488e4b1c8e05542a5836c82b738140cf819b02c6369c0ab8e0502f2018c0488e4b0332066c58a80a7031a13fc1e840919c0a1afc2fb819f0332066c2f884b109ba13dc0ad8179012212040b18da700c6000c19b8893116e476425c854b0afa2c545a080a7058a0fc471d83f70f4115f60cd819f02c6369c03b879d1c76381c28287a11c82149e236857c890302742f4819b0bf60674723848108e22bbc5bc81011925024604e819f033603646d3816300361ee419b809123b209043ce87891c7505e60cf819b033a29dc52781011475056e2f886bf0bee12c427b8e0509ba056c25883b3033e066c1d683b7074a149c0b18da7160605e403281570c2a000c5be88b716ce4a6c31292111cb5149e5bf8e4682f30edc1d283b3075a312c6bc85f7033617ec0ce841b08062da4646810115c1056e6eb85f10d7e17dc25884f71c0a13741d9819f075a0edc1d2819d14e6005c0108b0300b20fdc0108ad903e60ecc35f85f70e8600a46b2819f03322b3c066846d04d237440ad82c51c0e2a4c720415b833e06640cd819d16822ecc53b8ad3192a326464b815b0b5e149c18581788f73375c0358e468ebf37a418d8e448e7f0c1439f47498c36183a01fc257007d0c163a48603033e066418280210bf60edc3af86a912b617dc1d9819d15b20a2c115801500b2104c12b84590cf91e9e22c8d528e931d7c1828021033e06644ad85f7076617ec1db819d15b20a2c115801500b2104c31192108ce71aec93b45a3856e2eba182c5a3033e06644ad83b303360eb41db83a50f4e1acc20a83051c821d7c1188c4b080607f45358b270ce638ec3c482571b4e01dc6004673876e0e941d983ad060a1d7c625819f0332256c5978e40860b1d7c18245d98782003414543058b4619cc0cf819912b60ecc1db82310bb20c143a487b9067a01cc09d8141173d1ee60cf81992342379c0e9846d26710c162ca83b3076e08c41828713803a188c8ff46738f4e1acc20a85a3033e06644ad83b3076e1d7c118867316ba1c4c3dc825706091ee60cc819d15051c4e0cf819d15122b8c0158c288ce71acc2fb85e90a2e0f0c3c987150e260ccc5ae920f0ce61db23dac0650b851d7e3d386250d660ccc025875f24ed10562fb85fb0836315c20a47a7833e06644ad87a7033e06644ad83b3074a0bd435d83330096)))) (q (q (ReplayFast.packedGroup 6 0x367c18d854b0e65025e03c819f03360c8c0258073066e476418280b5022e367c6f180970f1209043658136822f067c0cd830b005605cc025854b1b66173c6d740b5860a0c8c025854b033e066c05a87891b660db46cf40b586460c142f485f1009615bc039819f03360e6c1ce82c305b60bcc05a8097048208fc1348421038102d60158073067a20046cf8bdf1b9101e60cf819b00f202d4185811682a737b42ad8e00822f373c6d980f78732228c064c46f19e502d606480f700f200ac220846d088601cc2a585af0d7a02d40cf8199033a0c6c6cf895b1b5e063497683fd0a1e13fc1fb8a791b7a372402f86250fb2192440740c981ee01e422184410b5e1af407f819f0336025c3c481d103060324120807308420b0c15f82350372057203cc065022e02d407b81bd033e06644ad85d90bd217c42b9802b033a01e413f8159013e3b742ab815284ff02d407b81170bd217c42b981bd0bb2067c0cc895b00f23b24164827f1d710b260158199033a15640a9c5c917b2044c57640798056067c0ce84491d920c9440c827f1d7215642e4815102a601e40898a3e84ff0cdc3fa85f7076617c41d280ff0d7a13340aa84cf1c3213f48ee86190586183c15e822b8e2a0bd20dec02b037a11246f68173009a055c70c41bd837a08ac0adc02b04fe3ae40ad8edc84ff00ac18d82f90aae3b22115cded1c0237c4114c665075d06f62f485f10ae605620adc55b063505660aa84cf0551045e0ac8a4d016a019419288190886152c0a88e29088211b407b84c3107e14844498159022e2e640cf8199019a0084015875907e20ffc2ca8b4b1b31045e032802b064a206405a84430a96054c08b818c82b317a40ac8440826f377453e8d7081ef3ad407b8db1020f019419c40f79d6a02d42f4819f0332066c2f880970126001407b8e9d0ae6156c025875f046a033207bc19f03361b2c04b82410f120664221854b0ebe256c0dc826914fd03660cf819903362e8c582807914ad032631a8d7c816b17a42f88323009602442b9839d05b601cc05a8441047e0b24134866b1d0102d62f485f10646012c04880ff0ae60e6c35e83c307660eb41db83a5088208f411f82c901ee09e40648011037a0b64438822b15b202d400f40c582e64b4c19240b585461cb2048c04b0bd217c42b8407f833e066c18540538a121722015c053088e01fc2a88da7001e001c05a802b1ca61ac407f8e4b04ca391430f83e9099e0adc18f8091107e47ec161929b1cb64abc1999259057609a416d81e5233e390203fc137018a375c02984470056394c30f810707d2006c6d380171af20364702815b048202d403f410782b604dc0628dd70056394c0838e470bd217ec2f884ed1c9615bc2ab804b046a1214202415b826e00ac729861f020e391c029819f0336111c04b8da70c96396c2ad80b51c0a08f41918646826f041c7238053088e067c0cd83711c8903160838e47077e00ac729861f018a09041828e5b0cca067c0cc895b1c820ecc1d683b7074a095c9948e3b02b6312c0fd813682b7390472d802b1ca60efc0838e4700a6111c2f483b30bf60edc16588710db608a472b847f08de1e3461c40c5860a396c02984470056394c0cf819b0bf60edc04b8da7265219f406286a90f1a21c472b4107820e12540ad827f099e369c293809105861d92293c10702b6149c2e2427f8a4e00ac729861f00a6111c1f483e1002e17141fb80b500a6111c908844104fe11b49768e408b8b014c22385af8bd217c496e45278056394c30f8053088e17dc2f484ed0aea0fa41f08017082a147225cc4b907e2133c57f41078056394c72286190a4e375c0ad81d7092a369c0298447020e11b405a819f03320674001889307e20fdc1fe83ff1c9e35e4313802100be390406681f30a6709a43704527892a369c02984471c8a041c2f485fb013a121a109c3fd25d9056e01586b11ca502d60298447033e066c05a806f0126006c0ad40b580e6014c2238da700ce110c72340538a66369c03282131bae014c72380b504d209ac720823b0482149c72285e90afb17ec2438c148a4f14cc6d382ff1af2153470340b58426375c2998da70766067c1d683b7074a067423b82b700060c9441f889324be0fc405a83f701b235e402f81f303a63904011821b00b2312c00b92a91c89084e0cf819912b6014c72383c1042639040cf819d0afa0084567852700b115f6720802b1ca6067c0cc8d790afa11b406982690dc207cc5d886da8afb00ac72992ed031a151c1fb83ff09fe393c722887104961e2a109c0531c8e0f040158e53033e0664002857d1bae0c144ad80cd019e396c720826908da4b0437092ed0cc223c402086991cae18cc109457d8afa35e470280171c8a0aa42d784db1c9516be2be8d79002a38ec00b8e450552133c2d78323047a09042a645af800e38142998da70056394c3588727099515f62998da701b20bfc19e8241245e08ec13486ee8a67014c7238495833e066c03781631c8a056c0e8c19f033607420c1c01303061b2a240c3f705cd10e6004899086c3067c0cc80cf04fb00144c8421390e2393a029c19f0332014c72d855b0426375c4ad8e410cc601b48eb421380a601ac72d809f8ab6198c1b04053883e0c143dc8dd70cc611cc1ac402b8766067c0cd83ad0d7e00ac0298da70f120b62029c0531bae) (q (ReplayFast.packedGroup 6 0x1e41d983a5060a051c06c82f50f25051e6e48dfd1c66055c03e40d9860a0244029815900560cf48d583b30bee01e40a384ed0e7a133c28780d9128e13cc2d040d980a605640a384ed07660eb406c41598122051c2678079005616c419e831f235647ec0ac84b710fa0c146f84159896e3ae20a3c1470e65053601585b10b85051e03c85f70bd2147402983bf005617c403992a1000e1fc41fb8305067a46ac0b283f10b3a3b12083c3bf0e91036616c877a81230c1451e407980f21cfc0298083877e186c93a407980a60efc041924b020e0244314862500f1033e32c8b3480f317a42f88571019e01b40328125026e0c8c06c8079051636cc11a827c826f00ac2848053033e066c0b185051b9e11b42ac9222824b014c1d9819f03360eb41db83a51d72058c61b40cf80a60efc015833d063e000c8d591fb114604947448ecf1dba07846f880c91d721414236854707e2363c1fb8017019e46e2092c02b166a142423692b90a0a29b4764410781061adc02983bf0766067c0cd83ad01fe041c0aa822f099e13b427f8125026e189438a82bd05860b643c4801d028e46e451e818d063e11dc3fd8d9f23ba374a0a3c053003a0ecc1db8231007d04de0298127877e492a092c053022f0efc089c6292495041e02985e90be215cc22c80830bd217c42b981070d6e105402985fb076e1f6435483ad07c213b424491ec820f014c00b85e90be215cc07f82b90af903660ad806d1bd9020e30d805280f7001c1ee40798bd2067c0cc85fb050101de3fd810880eb111c240405380f2067c0ce80d90006221c0838075022601ec1fb805f0436067c0ce802b00f2000c449888700f60fdc02f81f3067a4684029875908da2b3c6238de31c5201f2029c07700a6020c3b48e9280f7014c665807680930054024407580ea01e406c83c1022e21c4029807b07fe3664015800311261d6419e91a100ea0f042eb86271afe27941c041178bee00ac029807900ee111c2f482a9099e045c28e807b07fe365444883d11b1d045e03c80d902272d2c03a410780a601d403b8461088e041c53c82e6820f014c03a807708c2036415b88330006221c1e084470bee17a408380071b46153c1e78dc3099e049c43886af0a3a1322083c07700a6020c22383b3033e0eb41db83a5033a01246d583cb07ee017c02c81f3004206bc6d18d9f25d601f206cc07700a6111c001888714520b9c0298325103201dc22382a30552133c06c8b931d9d03662fd85f70826033c03a807700a6020c01585e907a2147435a84cb0a9610f45678df51b4a02a2067c19f033a001c005805881570ff4173407980ea01e4032807300ea01dc0298083147a0c14282823b1b9e11b4134807700ea014c22382fd0c221f641b28dc880eb036405580cf01b201cc08380530be217dc03a86bf09fa00ac0cc819d09c2048c57981471579041e0368d8881b317c403a8053019e17ec03b846b00de020c22389910a9e18d46ba4075819e01dc02980830be217ec235843900de17dc1d9819f03360edc3c4899101b2041c089927711b2107411987431dc213f4183807482270c1465b83b7074a1cb4151862704f1041e2f885e90ae6041c0aa84cf022601dc029844700da0aa2089c07700a6020c2f885fb08d62644067806f0c6a3622083c5e90be215cc0678053005617dc0ce84f5020e3b2470c8eb90b4e156426d8af2820f01dc223806d0732228c0838edd0cca3a62083c053073201dc22383af0cca109c71b40d98bf617c403b846b0f8e111c19986b10d7a3bb476182291da9033e2fd85f100ee11ac0c1805280f7014c174807680a7014c03d807700ca11846d8407b80da3a72029c07b08da01dc2fd85f100a611ac74e830106c211cc6f4405380f611b45c78052816b13fc117407b8006224c029854b0056063459a84ff045e3a8a029c077088e014c6d8807b1bd202d474e830106c211b406780730225033e01580531b6201ec6f48077016a0c044c880131b06384c091836108da3a742238199033606745608aad0276044a05ac053016901ee0298db100f20db474e405380a6041c75a405380a63a8c2f885fb00ee01bc235806501fe15ac75984ff0f5e1412038c02b0a12067c0cd843d0b922e240388a9680a701ec0328053005501ee03b8db1016a0c044c8802b01b201ec0b98de9016a3a740368077088e067c0cc8005019e11b4089c585086903662f880b5096217a42b7407b896201ea05ac0791b6101ee0cd81991632067456085f70be2384c27a810317d101e6230807780ee01ec03c802b0882110c6a9846d0a9637ac751407b80ee01e403d83051bd101ee03c83330096152c01580771d3a11c403d407d80560c7c40d807c812f067c0cd8092810b01942e4407780f201dc2f485fb08820c14243407f8a12063203dc31b16de031a03bc07900560ecc0cc819b074a067403f8065064a20641828085089201ec03b8dd302ae153c4bb8b11154e37e4089811111162dd45a68125045501de015817300ee095c06c408580ca00ac70c8ded02ae01f60b9814d050a031203dc065066e1f84290888700f6374c1e781570cae0214120809680f701940158199033605cc03b8b1105fe055c6ba854d1c1101de0cf8199033601ec588807714bd01ee0cf8199033601f403d8a46812f1864325407f80f20c1404b802b00fe) (ReplayFast.packedGroup 6 0xe0e1c183750ed91d063b885b90ed91b761ba80388b9f47bc3a042998532499a198c5cf16ba1ab430c87850dba0c64198473f853a1aa2198c35304a20364198876d047e0e0c01c473d892a3e9a399d0f108e2407a396c6a701b11ca623b87278cc219641fa471381c617122d3c86505e618a42d346ef88de250453645c585061af411783d10b8a1c8431284e28db716d428e85eb0ae51b2e3c981610ef51a2616782d301b119ae22c861b0c0214f41f445858d6a133216ec58505ba34c43ce464587fa111432281de875f111c1d7421d87fe11bc2c5416381b2058c10e81c28caf1874418464b8c960f0c86a83c116fe434a325c3c321aa0efc86884db20d50a8e20182a28c8f008407680ea8a5b0b6c296435980ce11241ac463588ee32fc135883b1a521a6212fc61f04bd18ce83b850720e117f632c81648bf7441c1fe910c8bef17942f985168be328a465c89228bd30b1448681fb1716241a2ecc0670701174e1fe8e208b9f1ab430c923c8b8f07ec5e545c5873a038c38d45bb800a16dc2dd80d48b631ab447c45af8506169e0b7839c8b4315941d2459d89da30d22cac583033211ec60a444fa48a117a0c2c6110c0e1814301844f030a39ba1bcc71d0e320de48d6416f82de07c495e83008b0b13741628d328afb01b42b7c55b06d1024e0498d8101290ad635787670569159e30186090dc5158643282f30582038c0584553811e1814263c3fd07ba248a21dc47b088101ee30f84ed0d5e0f8403d929c87df0ffc68f83ef087613fc2a583cd099e131a118c6650461154604780108a9b199423882308187128c061452d85862cfa293c2651e9d047e54d811f100e244a289c629241113d62da857289e70ff415141eb85e607aa278c0ff0055071e10f81c681130bac04444b780d60ada254c06b0cc639fa24ac0650c8d11ae35d846a890b19840ef426184c2484a0bbc34b02ed06fe30b81bf24f107261b981cb03920c3c0a044818c4a3b8a03ec40f002e01f45394197832e150428f815e88d70ccc21cc2bf04fa0b02213ccb724a2374463d441d8d6a132c264855f0a220402061c0c3122d09f6186823f04fa08f220ac6070829106e12b803f082b08f411d81cb23460a4c1804413990200d2202c8df19723b5a1eec4ff18860f321edc46f19c2117a1ebd245106a0ef63f983f0876f19941ca43b380ca0c7a1d6c4c90abe03921d2c22f005e05521c2c295248d0c1e1c28306865f0cbc3b9837f058103e614a80f886e3187c357856686c301b42ad866506d10d462218b5086770fa41ed83e0864f0d4406c402b80560912185c33101b10a86150865109550c1e2e3818880f312a403c43058d6a144c266430186960dd406c42ff982a186c96181250c010bf624f841a85eb1104174c12508850b9e32c8c0c843713b410d42e389460152164ccc705ed0ad625e86e4854b2d4c79e42a38cb20fc2145c46907d10a1632c83f285034c5c0d8427f91ae445c89684e1210104c618b813084fb0dec01c42638b76170411742618b8e0e1444c87408433067c4854215842a086406c425f8d5e13b410340b9878602e2118c55506d1081e11884c8805700ac103423180562e42115c02b1719011e0158046805f00ac0174229805622f210dc02b18b107460158bfe82c300ac0b040d1805603420e0c02b176d05de0158176837f00ac3a341bd80560ad20dcc02b0f99067e0158920833b00ac394419b80562c920ccc02b09e1060e01581be82c700ac12f415d8056482a0adc02b04c50566015852c82a700ac726415180563b9a0a6c02b1c69051e01591b6828300ac717413f805622fa09bc02b1a8d00e60158038825b00ac2b040e580560392092c02b1a9d040601585fc81b300ac1de40bf80d6000a046ca8f1a22288203ec799017e1f4203cc08d259100ee13082a1007501ce1e78071a38a0a9a029c0f90f6635da025c6230f6d00b61eb83d0805717a42f8807d00a615cc03c85f70a3a012c117802b0b620c8c0ad807100a617a42f8807d0ae601e42fb851d074a012c117832302b600ac2d883b3033e06640cd819d02a6256c17a802d1a5a2d3a016c0530bd217c403e857300f217dc28e83a5009608bc191815b02a60a2c010819f0332256c2a983b305ea00ac2d8819d028204fc0a68bb9157e299401682e51b3101c61d2807d0bd217c40298573009601e42fb851d00560ecc0cf81990336067457c8bef1712044465d82f5054a256c64f81011ba5014e03c80530336067c0b180731b9201c4719815700ca051c19288190bee17a428e83b303320e944ad82f5045e0e742a5832302a101c603c80530336067c0b180731b9201f477885f70bd214742f885711db216bc282855900e101ce015850f01b2014c0cd819f02c601f403c85f70bd214740398065026e08bc6db40d980a60a340c6409780062dea03ec30500f9024600b82b880fb014c0cd819f012e058c04880790bee17a428e80d902b200ac0b9841f0e8a06640ce83e70a1e01f419e88b7031a170c2418abf100211b41718bf30a0a152c18d812d02ae040c25b8124825b0cec0cc819f14ca067455f802d0a6200ac096880910d20c9a0acc0530336067c04b8163012201e40a340d98056014c0cd819f012e058c04880791bfa143c001818d08da2fcc5bd8df0812f014c06c801b08d2025a06cc1590122))) (q (ReplayFast.packedGroup 6 0x16060fd808f0c0a186c16082bd058606bc8ec82a70666122a291c61b1df5122e3308fdc8357221c44983fd07e20fcc5148d1f079a16ac24581ab0b02148c401453180d611c42c544df8c0607cc10081ef00463bd2259c5d31f21124604786050006170c4438cff079a31147dd444d811e181c00a8d0e8257136416288c50f8a4a4446081f703f2124445687f523b22044087810d0f3a30cc2c483450a6204ac40587c3108a1e04257844c886b077417d91a1242a467c3aa879c87f71a3431d43eba356248a1dec6190c363f620e7c6191e0505c61e18870829f141c090c1df116a4ae208cc50716f5040e302808f0871035e30386050c0618446578fbc818b3f2c4118f868103137c1fd83cc809b013468d8081187e11c4035833d245e03145fd8d7b0e0a338a062c04d1a362ed4224804d1a36020461f806b176a11c41b782a9000603144518c61096610d2062c06b011e18141b78c45055102060268d1b176a023c303860501021f946588bfb0892019c00182a91abe228c26784db18c2132c2a580b38cc62e92053c2db014b33bc0d740818fa22ed41ff804d1a36224c4438d1f05f50136376880f0fe2221c4498bb5011e181c302804d187e32c40108bfb1abe055c18f833710361f84040846d07ea13fc05284950a96110c266844711aa3182052c08f0c0a029a040c5050882152c223814f010205c4695404d809a02946af40a7864610e2052cbb50fe2221c44983bd07ee1bb44078815014a35ec19e922f063e307c0f98173018e02cc0e780d70232048402f40a5976a203c18f8c1f0fe2221c23683eb0a0a11042a58447079e35ec0b980c50206046a026c6ed101e023c3038d731a1e357c0098bfb063e0cdc0ab881b0fc2013423685050882152c223814f014e0202026c80f0dda181c0478d731abe0cf491783370fc2343c0098bfb02ae1bac02680c71af5013613480a5047e0c8c02646ed8fe2221c5da87e50dda201c63046ed901e1fc44438893176a023c30283ff06120f3422384cf08821bb42644817906620fc3ab4815901e366c04786050fdf0cdc19e91d923421fba407c7f1110e224c5da808f0c0e01a40328c3f17f632c43f283ff10130f2c69e8b6c900f0ffc63583cc8ff3152c24a47f38026242a3f8cd9b242a48e43f88d730fe61d5c3f247f387ce30fc0478607196214845fd47f187ce208c61f47ef835e33c40ea47e58c3218447b747d1a47248546cd88230eae35ca1e4d245106a2f041e447b7811e1814301816f82de0af2193c375064d145e187831505050e8e684847b0fc90a7e29b851681a70e8c14f4079847601e40694215842a31e23dac08f0c0a0c4418b82bc85330a6415e47b388ee1d623a9c46f0eb10d5e35d82c10ee20afc1ab830d01b10d0e1fe858a8683490c3e8844285d318241a1834105d244643db8625223a141c5bd880724721ecc3a98c4d1f6d1ece005846d08ee409404690c28ea7141c3a983f5223e223c8fd890f218641f405d82e51442409443d8e7304d21ecc79e42e9811e001c09487b50ef6116c68487e505d11ed61a087f107ee1ed47de806507b243223dac3410fe21fcc1fb86250c4e103c3f78509051e1ed44478fc11f6a3be460f82e51ce51fbe1a087f107ee1fbc28387b51f451fce003808f0fe6133c1f484570fe20fdc094834121061894313840d020241a4147888f183e2ddc2a5850508fa41ec84388db151d1fce3f883f706820e341a087f90c4a189c7e0911100ca1fca3fcc3411f7a44d40328629221a1fce96092ed116e33523f8c0070c011fbe866862521910d0607f85010686002c0039117225604a4312862724b644bc88580bb0a1e0b9481483410fcb023c903877b1a121f9c29e87d788fa04023dbd1190c4e441a202c28d07e10d0e13287d70c4a189c1a180ff225d0d0e13280ff2216099400580070a02143c172925b080a0d067dd806509860d042e18343107e3d041fb87b6880b099428080bb20520b9428784050a3244c2202c2650a1e1f942368505088215a42238b1f080a3d023f2c2e50a1e497445044c589d2144426247d784ca03fc89547d188ba04023e6c06d08bd0a7e14f80ea8f9701b481a47c98cca0e023e2ccf911922a6224dc06d0b4502fe05f849a8f7f128422047bd860208f23ddcba705f5117e15b845e8f73155c76f47b78242231c62347b3801603b4323837786ee03323d7c06d056d120628280611b2e1c321bfc55f0201038639784810e3a0dfc070416f82de0b02068c53d01a10a561488295160d047608e8c23233d19a611f866902a51e8610081ae8dab1b5404540c580d203120a4c14906611bbe33186ee813f01b404f41978d7a065a058c2f301611d263a488a48f1701b474c41858c320612197c6bb065d062e044818a84cf188c1334299862a0a622a8c6070aa11206355848086e313b41b8441b8c3a106a157c00f055d08660ac82188f13186c8f6403b803a00ea3bdc01b16bd090e00a82428ed300544d047658b2225423afc6271d2116fe38e85bf0e310a86312841684cf0fb4234826713760a8433e4749803a188c09c871f0d01104e20181fd0826246a2e0c509072907062fb81c0806346ac01883f28a731c8438c8b090bee170429c81008e8f1f648504031a342200408e803103a91d0e14a91d28a8b136c2a2412d825a2d9231fc63f2349) (q (ReplayFast.packedGroup 6 0x4a7411c83e484c70cb406c4203851e249c92b41ed9fba19840ef80ff1faa3f747d388b50a124ae20e7c0ff0339065e0478605036a11fc0cb83ad099506d604786051d75065e3f3853d02010616138827700721ef208fc2631ce904460348f7e81e303640a9802101e203aa06bc069070102b6137832901b1029626c8667118100de01b86070c0a180c65780a51f7602b42848fa2815b00dc62981b50c0e180c3028caf014a3eec26c84b501ad029601b86070c06181465780ad1f6a04442678037014a3f047d181b518a6035c4118f7d00d205cc1dd8ef900461edc16d850f023d044601b80a51f823e8c0da8c530c32035c308808f0c0a132426585f90b6a13fc392808f0c0a0ff4491851d111e030429b890f15ce2a6c08882db17aa365c16040a5806e314c06b86110b4e21940118ef9014a133c271838703d621fc27f83ea815b00dc30386030c0a32bc7d180370c0e180c3028caf036a314c06b80ad1f820b9428786a1124502b601b86070c06181465781b518a6035c04780ad099213fc4918889238a12ca056c6030c0a00dc62980d70c22023c26780ad057a138c38e80d189fe068a056c1ed03e6023c0c280370c0e180c3028caf05e20bb416d84cf039e314c06b83fd036a0f1430c849703460f34497819709fe21fc266871723421244068919f015a017c1348f7d01e23aac06c41ed85b6181c3018605195e00dc62980d7036a075441f88350965073e01b8c5301ae3be40fe838707f621fa0dac0370c32181c3028603195e3efa0d6c6870c75059615382fb23b2040e91c81af03aa031616182db050502c657e81b0809b0ccc0814037816200dc65a804d19d213643088fad02fe1424448846d06ce0e443278fe0806f02c401b80c502ca334c6108509035a0bcc30d8fda835b023c30287b7057a008c16185230f4206ae0da891a82cb02c430c81651fd63ebc624876082cb03140588037011e18140b28db91b6a3fb417987b7057a008c1618eff0f42476490a81ab054d05961fe862d09b22cdc04786051f620bcc3db82bd00460b0c19f40c5816200dc06283bd19a61c94283812b1842148c01187b705b62a6c48888b51822349a07cc0171215031605880370c320ff4062838f1f561c941fe8b370a1e0594095888f1dfe243c01182030ded03161fe8feb0a0e3ebc2f885c107b22ddc223842b0a96110c7f140b1806e023c3028603016207b430c80c5009a3fdc1fe8faf0a1e0f742f888951066238c22384cf0992132c2da851d0be6030429b81ad03e608040e780f918f106b60478605035e06b431d82c304821a7c15f87650cfd03160f680b1006e03143088ff307fa0f746e58dc703be06ac41183e71f15031630881ed006e03141448fac87bb023c3029245106a0f741f9428987fa0a24922883507e610061e683b589fe1bf2144c3fd0e4a238c48881df0c7a18dc1008ef700461edc16d86830de9031630881ed006e0734144850f076a1edc16d80c5175a000c0c6891321e5031603480c4876b008c0128f011f0e0ffc03485c2851307b401b87250a1e0ff449188951112223c270880d121e18f454d82db09bd080e16d87b683db02c401b83bd1842186c7ed86111fae143c392812b1df6008c3db82db15362444922816507ee2424408880d1666163c04786050c06080c0f981ed0512243426784c9099616d428e85f3018203e602f882301f10a261628f948407184430d8fd70d0a316a095c201040502c601b808f0c0a0bcc4328195058204ac14483050f2602c219fcfad11fa3bda058c0370c32181404782f30582180c53385f506f202c418c864901b209bc0c84289897a091e0718334825700dc30880a58c0a023c2658619011e18142b04037806e029430d86191f9a04ac7e48fc507fa3f3430286031f2613842e982c510fe220c14091ab105a090493286c91f9e1c8c49184ff07a21c5c49c823b0d9623fa095cfc507fa13643818fa481170ca46a480d8806f029404583b5107e491441a80370aa6029404583b5106e47640fd83bd19f2349a01bc08b014a04ac66980a501160ed441f88b5006e495c6104037814a022c1da91a103ba0ef42e38837101a20fc92281fb0d8a18e401b868507e900de04580a510f20ed441b880d03f6171c1de86c50c720a243d5863d0806100426984d7067e140c2c0824710a6233401b8d6a82570ed441b880d23b220fc41a923903f618641fe81af079a18ec31e87ab0d8a37040d582fa814b022c0268c170c22186c7eb80a51fc204ac65a84d916fd04ae30880a51fc2184436585891fe90296308861b1fae01340528cb509b2193c236817f1f590296308808f033a3fd433084351f35022e0528c17011e0b6c30282bd009a180c308812b01160f44271871d0dd5022e308808b0dd73fcc1728fac8117184404782db0c0a0af435f808b0582180c3c983788257184430d8fd7011e0b6c30282bd0582013435f8603196a136437586ed011604ac2df8fad1612224422383331fea12bc2b884431fc11bb616d804d011e181415e86eb05820d2c0d286030dda1c74095cff305ca04ac7cd46ed8d7e0c6416c46eb8a123eb2052c2db014a023c30282c106663f4430d8fc507fa16247e385ab87ae12122c4c06d0cca2eb2052c2db011e18140fd858907f620bc05243fba342074c41391ab07fa0fec1f8458985b6) (ReplayFast.packedGroup 6 0x200e2d190548fe31ab40a4459b8d76166a3f1c3331b391f46036806916b102ae05580ff033a02aa3c0d02904d611dc2ba87031e811a4e3478693067d1d860488017011e09da373cd3d0b150e0e03280691ef902ae37380ab0ec2445c3c083828ec30f943b0477f916a4914283877e8ec30e0c05586e708d62d7412087611f6e41f4861806500fe0c9423687e30882111c8dd40ab87ca199c3738fbb00ca1fc489583fd0fa2019405547f18dce1aec31687f090030ffc1eb47f18fae11aa3f2c3fd0dfd1f5e17482ae80b303b402c47d19a7a4bb23e1d0f710e243e23decf6910e23daa3dbd245102d1eae236876a8f5332c479047a187ee0904468805a81430b6c05046e787ca1b9a3cdcb311dbd1dae1e08b3d19611d860478007039e09da373c76b0ec21b9c0e78b2f1fd11b9e3b0876b08d6023c1e084bf0dce1b2c7f646e78ec21dac235808f078212fc66482e50a1e1aec92c867504d21b9a3cbd245116a12e23b5c3830ec21e5c258876a8f2f0f04026846b06664964597860304ca3e9c1348fd70a1212fc3628fda8f031e9c3b5476180ca1d8237ec2b7107e1bf23bdc003116e224c25cc61b08b24b0c60a854b08da12e23b5c04d08d6180c00382768ec30adc41f86bb06662d7492c824104d21bf68cf82db0dfa0aea3aad2c3182a152c23692248e3b0c8c24a411987ce046238ccde1124e3032389c06500d23e1a1c1c1cd07050bd600d845b05ea1dea1f2d33508c231ec3e38cb704ba1d9c27541258036116c68484430c2a04941f243838d760e0a381c01705fd0e0e1998b5d24b20a4413c839f0742330c1c182bb0f0a0b6237ec2c308411be628586c48ceb0ccc5ae92590cee309a2e6c0690b99075633a81d4809b013490846f780d2168a37ac06706d1079630481e504e61a2415d46ed8cc6180c1fd46c585ca288441e860923f627ba1edc40307b507c633181f08cbf111c1fb843e808309ac02046598116060c1cd431d985a1b142ce42338cb22db20f8c46f0cbd07be1e886c502a9063e1df82f3031e008c3db8112831f0bcc35b86eb0016023c0c781ef03e20c7411946eb85e61adc12982c10c7a0c64196814d815a05340c841178c2a045a36ec50f06dd1b3e92291cd0bb51b2623483b88d8b13fc2a586ee8d6700943e943d587aa12ea350c2c50f4506ae0d588d28d0f000c4498337238a0ff468f83808d0b05bc006811287ab47ec17b4137804a09d41ea8eab198604da333c26508d5065607f8194842f125c1f884cf111a132c44f89fa832b0bcc0ca839d0c7a0cb439a80d9015a085c0c8465f831a2dc41b44651878649d4047864f85e61ea225bc4b703bd192632c8752846311bc11844c58d6a17ac2f1857309890d762dc835c8c7b1adc1bc82c08a9b01ac2a6463b87862b322e4c91f00b510961fe8ba7175e224c44382b707e21094514458185b61602125c8e70d9d059e276807b04960f842da816689eb141c2e4437189da30b42ce837109e918e641f8a2082c31aec30781610b7d0b9e17d921503f2029c17346378d76041a218c4cf095d0e4626d8390816b152c05a4161811e0582214c2c3109505861998161057d0e462148391055210c46fd45f98a0e14ea2fbc1fb188116fe3d4808f241d0b9e0fc8c40853f133c198422b88060b9a0f8c6290e321c742df88ff03e217dc14f822a87f7141c1fd45f59e6a223a231c4631d0505be35b82f302dd174e1ee803f04ae19446ec45c78a12104a093c6150c4a049a2e0c3bf10e1060e0c2823e8117060c196808a8b370ccc0a4458f85aa0e222c4c07116ad161611787130739145600b821a8423084401185150dba07a210dc3c304364bea209c123082516068d591a107e62a1c0ea455d83e6435a1c3c387104a34822a0c93918c90ad630f84ed0b3a30b437285b5056a16442b941c9850607241cd453d878221c205cc6250172184452886b30f0a1cbc2ae81490cbe196c353817706960c5438c879701b101662a0853d00b10c0e1818058828711dc0a1435988de0d62017c6b5099600bc2c24575880648b469045618c921b52046c50b001646ac40091a107ea11b40464133818204ca1aec7171d2a1c820ecc35d03b1154e005846a89d71a04275867e883b1ad420e8565099514e62508c1489d718446e840e58c3e13b42ba80e507c1026600d809886b7186c3c492c306b619f2114c22909a6024c25184408453139c2758229045d065e1f183e9093e065a291c47b0fad0d6e1ad814a8a3f469460a450389a6110a271c53d0a6e0f4221fc007011e0f921a8c55f06a210fa26fc2570e91050635e814089af1af407f843889a7139c1bf44b5a0b61e3482c422b800a08aa259c3a30fa5124600d890a828f0064485414181fe10e428b8329065a05040a3447f84da03621b8c61f0d5e350c2cd859106e1119e275846688c724444028e7288bb1dc44f6876a8817001c047929c82bf147c0af813481cf039c1f0416b88c6102c00b816a886b0fdc1f6404f809e0622215c01d08350fee1b3892705cd0fae28582c509ba467454c43dd84ae22921e5c4ed06610ef627088f7054d0eee21b91c714d90eb69098538871f0b041a582bc86ff15941bf410188ba114c080433f85ca288460c86f885e301c41e5428f89c201ca144c1fd0c75071e0e380d884ef116433592c307d21e6c2ca84f68473))))) (q (q (q (ReplayFast.packedGroup 6 0xa9417f82a50042001460a866b05fa1802322c4d7074a0ca408f855f173a04ec9598b26854b0a9432286e1a05611dc13586e1219119163228841a186409423b826b0dc3135c1d283230a9634322bac47704d615d2152c021054a3d0c88c84b387fe210a152c021006b00d479e82a510850a2617682cf050504560fe840325824bb437088e5051100d60fe840303ba077c62091ab0fb60f5c48d8035022a430a144c68d051110168848841096644340108f3b080621140ee91ab080921168868f3b08062112259c841108e0e0403284b31f69212620185c2908f17ec422d10710870f5c0ef4401866e170c8e284009083408c23b8843000a0bfc420910c9087408c23b8843221643042848b35111a223c92f91fb19c64ae413492592225210e811847700d2443407f88430a8e03e479d48438bf6162a420c4f3220d20f60338bac9073136c25743d5820a0f5241bc66122d520b626d907e905719847b248299f7a07f477c47e185aa0e6c07f824506e60d6a34bc69f0d2d1ede80d831e8f530b3c15e446385ca118a3c5c2e50a310ef616283bc81e703cc58e46fd8cc648ca379c6630cc2453a364c66122891b1680784951f191a1e83c84951f651a162618fb08ceb01941c0413381fe1af4099467180c60ce2334c01509e10d6e044835a8ca701947c645e189ae15041d245938646135a0c9d273032615b22a0c3230a960d7a277c661175912f6117854107a1124e12b80e888e7005420d43cd80e20f3205bc06b08e602da22bc41f0cca359a228c2ef05d60d6e2bd80d905a20ca41cd42b584d2477a015c019005509be35782b481c3189407041e584de07920cac6270329059e30f81668453006c114435788b20d6a197c32f06ad034e14980d2852b0eac14a443f8c0a1bca023c5e1008d09de30d8276882b18a434240e788a2039a056c273015905b6226816c82df18a40b743af88b2194a1a8c45706a1070625e81c085bb19943c5419b801210520b4c59302d101760d2805c8293137416e40478b22011c0aa411d88d6016602e811d01564484055805d20fe052479f90c504ca44540f0902700b201942cd8fb880b341fc13291150016001c19b800307b21f8445b83f7182210fc2059125088e01642778fb90606055c5d04149815601742e390c480b3002c0038058823b207402e806d0732224c451811d0d0e445a08ec06d02390516079805e80bb02ac23583af028a01742498149165e03fc8be90af24b23fa40368b5d04d20adc1208833107e1e74510918f033646420a4c0ab08d6051402e8065056e20cc59780ff0d7642bc1998b5d04821e740a4918e8cbf1ea47ca449b8cbe3e6a1d7c14500ba02ac2358d0b0936340a0a2c3af0289166e12e86c8828b2cbc258805d01561d1485390ed0a12166c0a2918488bf019c22f465f99623c9a2bbcfe119623d7a21bd245239a047202cc0590aed103e00183fb9126228c08e405d80ba0ebe35d833324b22d74134824100da1bf208ec46f086e197c1f840b98aae01b41b440a196fe133c1d783e880bb11ac047800f097e028424980ab023a017407f918080bb11ac055849301420474681867107f60b14047800f097e01741728bcd01fe3d7435d80b887f703fc8bf405d811e003c25f805d0ce90476047800f097e1d1408e918921e242ac2848144823b1d1408e8507081e0514047800707f6141c83782e5011a22bc38c888f1126243c91c9254828b0b140a28a98881f023c007920f0666496420790ee823b0994047800f21be483c19992590a16103a050c46b001e023c05580a1097e19a433880ff24b23d748c08d0304d2143c1728123023919d607f8f5d22c64604681850f0f6d19a6055846b0142017205cc67505950176047800f097e002c00380ff24b22d748c08d0304d2090428782e51922047402e86e8814302ac23580b91052023c00784931cce12fc362808f000e1fd440b8065248a201445a871921e242ac7f285091ce60ccc05086688d8b3d8c19992590a0e3cc4207c2690d8902e641482cb0d5a19d420780b8905311ac132800f011e02ac86f9259097e09a431c9168904f198c1ac48259ec618ee312863a90430efc56d481b80ca3f4a32dc65b07ee0a02408c0ed04ba2c1a406c5070a12439a3d0c7a107711fd615b88168f6f1edc46f4145915a1fd48ec881102891a8e1fb872a8b6348ec4f685b0892711ac07f849308d602ac351880c900701b42eec46f0bb91a8e03686a3100601b4960881a8d4701b400188a30d463094239826b018e342a406cb4300d2078461290ec892711ac07f846b0156203403684930006224c40e808f001e40643a984bf20b1207603680031037228c345c46f0d152036249904b011e003c80b925d0c7212fc828463989f618e2249c0690006228c40d86a3011e1aec2494419a4b209a420c449380d20cf40f086630926203487c481b80d2000c45b8893011e1aec003881b04ca207438c808f03c2124c878481d83c2437a40dc1e121d50ebe33183ae902b11cc33192cc842f11bc3318216901f0c8c2a5831a8d9f1b3c0ef480d84d611c48d591a111ce21f469f91ea8e5718943954385870a0252390c24f01b11a6e30d83e08b9b18541f044938c4a101c4778069067a11dc13585cd031a124c16d84ff0d3e1a6c390480b8aae115207ac0f5160d201e23b826b0495) (q (ReplayFast.packedGroup 6 0x430c042c5090cc20482022c2e50efe2444209402d88d60114016912108de44c404280c91f7622748d5843507e102e628782e50bea1d62042d1212262198408286f4805b01148988661083e021405c902908c600b4885861501761f64897446384da0e1c8148477226244bc28d85e70a1e1e342c08269047e49a40b98bf08173021420f80452262198405c802d221618543ec912f0377143c3c540b98376208c31381ac810b431c022c0b90a122c3c02286b7010a315c01a4045810a19cc05c86fd0c0201144108463119e44a4222d10901b641fa042c6730172021444c862b020a37aa042c0b90ce61bf404280458c02041402240858c0214243598689010a111205cc6730dfa431423780b8810b04140424689919e44a2339c649083e0efc3398689006a18543a64689870e19ce3aa90cc831b01940c6411d811e003c93a84bf0239192660a846d0c9237aa08ed12b023a442a1c2c01b08d20fb412e8385196d19ae60a85830c9b0d5c29c8486873f0e7c1d582791d5519262a592c28c8b198c324462b88de3ada300d13d0f82449a2e2c0690bfd16ee331880a89d717fc0c6846f204d011602284ea8b63431c86690cf03024312275c4eb204d16be1fe83f287df224c451888707dd169e0018d128b2f0ffc1f9c1dd23560fcc62283cc842f0ffc10b445d8d722d9426585b108ba165c3d845818a1e3302292c0250aa2449c28788df072a223c891890f0a4915d61ff84008aa300942d345259d06189c16d85ae82df160431e4023804605ba28fc6ff205112463448b3e88c73d042488f4881ab41ec88884db1bc1013e1ff8132800b00142dd804f01a9036e2878462816b036c05a83688a071ad41b4838b031913ae0c0903089d3189c33944b9a4be48bc446889d0bb5124679f81811e8d11167dc81811f81105e23b806300fd104e2838e82808311dc02043d586be0f2684484951f850e1e31486ea853b421c24a8fc0845b11dc6284229800e08a2109c51f053a0eac0a583ae825b46ac8fd84b8822b11641a8822c80b31af4109403580b200d48919109022a445437e811d0dfa1e7c3008fb8822b00d402c83c52212448c37e86bb10d6041c3cf862b1f72045479f801702d6047435d80ff0f26081c38a84e7025900d601a80588427186427482cf0e721b8a0fec2ff0f8d040645b871881cb31ec65b846104ba13aa01ac0350cc2444c1f286cb21823ed4885850900ca025a01ac0ab0826039430c8101084e06b43308035223d06b622c92c30b0615c42f585ed0fce0cea072c0ab08260f5420280e50cc244c488f821307fa13647a483c903fa0e1c47181ac8827198489b4101874a159426b8329065a03fc35e83c10a4a1864315828901b2352412882970cfa040427184e901821cc4288854881cb02ac1d2855f01ca152c26b832307aa198488f90cf211202ac24a84e103c23f0c4ca903108c236147a440e588b21104072840586ae14e46a543d58cc244ea1dac64d00e50bfe63d8461196e4cd412e82fd8eca13aa17cc55902f506a60ef88b50a1206a406742a585da1ea2146c3230ff108b60728c1480b3101401681970962016488a826508d60414416836a80b3448c25883bf045a3cfc00b8bc7204e46e486280590a120f52116d0c50b8e41fa0cbc02d080a08b405591370ab20a3488c8265093244cc35884390646065c86485091bd60be45bd846d205614843b58fbc851b44dc2ac90c90a1237ac95c846d23f634241d98fbc845b1014016822d051a084c0ef8bbd116a4ae428490c2842702ac1e0911f04ca084c6588035806a3f0a109d03108ee01a4109428d83be4914146846d088231ec22384451e7a04547db428d89e60fc42018f3c845b12c4116828c854715646f5428d81560a3460a846d05450a367a4828d0ab237ac797422d802e08a613b82fe832f44647a183ff079a136c841413389b60f32016c405005a44840999027218a09ac23b8ce324be328a099d123032e4454114822d082e431479f81fd07fa3cfc099907e84530ff41e180ff19620bf47dc4197a246065c8628f3f03ba0ed483f4197878603fc56d413988b6006c11481971a1100b6202802d225604e488b82a50fca40a2152d12b07fa0a947a080351f760f5c41f87051a410a9689583c1006a3eec658808f084d04e68958781225604e47a08021002e1544152845b240e36142cc8942854b19d47dd4139822a3eec00d8276805b00b420240f9802e11640b58503027100d60328ca4805b104c37080ff054a00d424880f9045a00d415280ff078200b40084413854a03fc01a87d308263ef40e0908288270f0415280ff002200d4048822d0fa600b60168f2f1f4604560328114876b1f6c3e7402d805a100c77c8f1d038301940ab84d7074a0c94191854b243900b61c0806519d63be441484130c8a13fc0164035854a00d437081c101fe1fcc42083fd070610020e0c22d082e070480885751e5d070642083fd25460784785811503fa135c1d28b9d065204ec9588b26826704cc6274035854a00d488c80ff03820ffc7a187f30cea3ef20e0c285076a0f32079c5230202110201ac2a5006a03fc3f983a50aca152c05584d701e60c8c01b8065092a329483e40f381fe1af426b83a523f2075c194832d0abe18ac07882ed0b8a0704288841d0a4603ca300c3fd05fb019420042a5800a) (ReplayFast.packedGroup 6 0x39c20485390d9a1952174c4270c3207f2171c661070a3f9a158c6610cc63d92145c01b0c360a2a151c01b04bd0a7604782f483ff07fc87541d98a422efa0b4c1d91a0205a43b8429b8d1643c214cc54b0291066635683310f0a1d040cc40e38a12077c1b3924501c508162248308826f0ebc39f8788825b01941ff86e7061103ae17b812d03b901568c190fb0c8a4652012c13704ea009402a40e3899e37fc205405584da08fc11d80eb1d560ac414d80d9040a3b2c65b805480c303247ae405584ea009407582e300aa038c030428580da206a0f4c6630cc2460a09bc275004a04dc30486270e1a08ec755832d01d60a6c06c82eb1d960a640f4427f80da0c82130c50f0b3e28343db41ffa1ea0f6c79941ef88060a1202bc0ed0026015a0d6c61b035906261fe83ff1ebd03f62f2847d18a903ee26d849c81c717940c440b5802e097a043d20124c634da01ac02d01fe11ac01a8087005a01b435e80ff01f9021e01a80b5005a03dc23780ff223e01b41cc81ef099e0f0c1f789031e9211246588fc2806b021c0718035204e44240f090c4806b021c01a802d0c76038c01683a50a96135c19180fa81c7021c01a80e3225207fc31d802c83ff431488481bb224d038e0438035005a18ec07141218a7e1c5a071c02d010e02d4071806502423f0402c81fc8243135c19183a50a960d7c0904059874a15942af80f300b21962090c0ff0786447c86791131f86143c1728cb11e920ffc38286e881c700b426b8323074a152c05a80e3223a03fc1e1829d196215d47a340e3805a135c19183a50a9602d41af802d09ae0c8c1d2854b223e03fc1e183c9196215d47a44087816a021c01680e3222a1bf431586bd078613cc310912281c700b407f83a509ae152c19180e301f618a40ca82f310ca0cd420a86d50c7903ee07d835f205e0c6c86640fba0620c6c8674087805a03fc04e8899010e449c88a86fd225243142878525072a134205ac02d01fe11ac05a80fb00da04840349026824300b409c838281f702d407d802d0d7a048207dc1ff006a02d401686bd18ae03ec89491090c56449c05c90c483ff00b40ff80ff070d07fe05a81ff0c56449c2cf90c483ff00b41d2813909ae152c19183c906be0a7205ac1ff00da02d210dc01b043502d60ff866308de00b407f8261016a140c84340b584c207fc01680ff104207bc267866308de140c86680b51e8d09860ff866308de167c2b790ce83ff07fc01686bd006a09fc1308c57224d098630a87d904c109fe0ff827f005a03fc41082a32252111479f42a3805a0e9409c84d70a960c8c1ea427f805a431483483a50272135c2a5871d1f4509860168045224d07fe01680ff104207fc175865883ff009413a81e90a2e034c94f41978ab611520bac3ff0b5505be233846904ba1f1c72a80988243000c1fd80fd8cc611bc20f80fd09d50416035836f01fb0e2c1b440fb805a035608a866a808b0454961858308b210142af80f309ce103434d402d805a0114007808f04ca140406a912108de198c036859f06860da4897912b097e041206ac08f001e107c07d80d50fb2044c01a40fb84ca1aec19980ab0fae442c1fe870d0a3d03561328501225e143c28d800f078a44c4330878d0e4e0e54236912b05d214142eb817504fe13e42dc8d34808b011406a912108d6041440140d5808a11ac8988661083e00b406a80fb1132008c130902881f72d2c0cb40d5808a431c2359131225e146c2878727008a11ac898850f0f1a11b423b84410a0a40a40ba80870b72442c19f82690d1a08ec3378d44808b11ac022802d0dfa0354082849901f637ac25290c481f711bc31590c5224a22642848035221212ec31286130e5e05bc45740d58b621804082848e808b011404e846b01aa198409090ce81ab02741c087ed07050116016804508d640c4330841f0782035481786b708720cb41948559093240b4152887101b2078c01a40d588d640c433085070a6a40b435884390646156453d4045883e021c01a8b4b010e00b407d846d08d6011489e82a321990116235850719ca0fd426d888f23f641a406a8045211103ee043846b005a110428284470a9603f435891f701f503f623583c108720c8c07e8b7707fe104c658829d03fe0f22209cf4914f63d1a07ed0cf14f6433207dd0cb227244ec022910e810f09b401286d104ea120411d8eab01d611ec14d808701fa03ec06c426197561bfa090c7ed082e3f0a08ec25d08c232dc3a18e58816f127c02f408d82ea1412016c02d011a445c8618509161e445405b902508ee2cd4446888f24be47ec67192b904d2496488f40b7810a447c19980ab0e1a441a046c08f000e0484114808d074e18ac08e91212052198c25c817319c602dc134910b24b204140be8a9517ba13fc2878261066a44ba08ec62b0a122cd4587888d111e409c92f91fb19c64ae41349259225102361148121011a4484237866300da10dc41f8413221610d48978369023a041221ac0b9179e2882209d12100da09d444c9259225e041428786ee811b08a4090850908262c3c01a81270a122c3c209808f001e02341999259241e09a488486f9224d023628481050c02489425d846f115e023488444138a1209d444c92590c02146c082817d18ee489434a846d1a82098403041218a0208a440e90c4805b00b488b846b223e))) (q (ReplayFast.packedGroup 6 0x34f4057c50f06be41242f890608147073c01940878146021c057808300661b2c07b9020815f020c80b40878146020c01981cf02720e9426b9021203e3dec2a58323010e3ff2051c0a3006602bc04186cb08261292051c0330d7a02bc04180ff20a2143c2f7904d0d96414c1b187250146413a057c1cf01a9020e0198083018e13fc179839d10ca0b0c07f86290ca218f418c80ad032207cc21180ae8147167436d8c2c810700cc05180830d9646cc06b4083814600cc2e284ff045e152c1e884cf039e11dc067849707fa0ffc26b832301f60d7c87f80831e6d03ee88080831e71033e05180330b8a13fc117854b039e135c19180cf0cc20d7c87381390d0a077a067d0e902721a1a063c2f3073a091c11740a38066028c179858500d20cd2051c03301460e9c0c792a30d96171427f83d1045e152c0c9817306360c8c1cd871f018e11dc5f2874b17c5031e1b6918c814701f401940838ebe119c3cc407d874a203c26b40618d9600ce03e8033203200cc03e80a32096018482d846f0cca48842b74061806601f4051904b0c8a018482c4033810600cc03e80a303d243ac0cb90fa80d701ac3e440838066020c03e90f900c318a435d82af0c9d00ce051807d0066033c03081e9096d01868c1847700d20f9c06383430b16228c134917d07fe1d7c03040cf810601f40518419074e1aec8c0862905e611dc1d68173133216fa041c033014601f40c7808321d607a423890fb06ca0d641348cb71f55020e051807d031e43ac35d803308d60abc298862707fa43d203ec0330106033c07d807d0bf2408433282650226008c784846f0465044e41c900c81f72c4c067c0830146405c041803304ca028c067905100463c3c5aa9004819f020c051807d0066104c07d90048147033c01981130286028c80c812b20b1050e1e0816103ca2d74803862720ae09043179055058a1112095c50f078a416c3308519080a0e5416d879920a9044e09580cf0782050c08981430256033c23580a321f1050e09580cf078200cc0a683e708ee2efc0a184e91a15053609580cf006611ac23b8143a1f619841b284b309e609a4799875f21e9044e047811321f104ae0678033031e04ac051847704da0f9c063889307f609a421b8f6b1d560852095c6bb08d60abc3838436819f01f404180a3019e407c81081178cc2053a067c50903522dec3308521075d020e03e80a300d201f404185ff0a0e13bc88240838a12171203ec667006700cc041904100fa458c23883a7019e18a435b82f321c20eb40b9836d133216fc04d40cfa2e2438436e9162810701f40198083207e198c23780cf2029020e03e803300d2207418490de80fb00cc03e9041010645c408b917122e61ca428790e0822f01a423b846b0b3e1f5203ec03300fa045c0419046822f045c82486610352405208bc04d03ca189c8019045202a0fac821407d80fa020e04180a385e61adc314826d055e18f412982c106320532041c629009901f6019880d07ce2dea019c0330106005c03e87032442186c08b812b02d6050c051416b82d6063c33190ea831f0f9c44987b282d7198c8c0414387ce224c45185db04024602080c4ff03d5020e0198143010604aa051c6cf21d5020e1df80830286028c0f48100814713a403480a303fd050e30d84810cd60bd40d6412ba09611bc04190192442167c82c4101a4420e02051c5ff0a1e46447b584030dfd00ce019801700fa045c051812b0c3605ac3e881010826050a080c61b0c6e040458986ed203d0406080905082871f34828814f20a504ae03e801700d204ac30d816b02020e04331814282570f9c45180690c6e180c08085c50a120a6a051c703006501fe826812b1e1d00ce04180330c4e18dc03f80a3031e419c82887c1203d063e3138637070a02fc0a1d18d0ce23f92051c03300fe028c31386370826077c922850707ea22d41df84bb07022d1c216904f1532115a051c03300fe189c1c286370286028c8d941438a0e0dbc0ef8381248a018c11640a38a0e0dbc20b80a280ff189c31b847c8067063c03f814300663c5c82f83db20a100ce1c280330a1210d4035833e8287050c20981ab04563c640c08f0e8357105482641438a0e0e14019c36f0bfe018c77e8fe1014600ca03fc1ab00fe01a4036905080ff0cfc284807f07b217140a184031e2d06ae283844f00d201b45ae838703564132227c5070bfe0e1c424893b07010e1e1c3844f1e1d063e24081ac822f0bcc31483bf0b7e063a041c0830c52045c0c74481845211aa23ec3c10bae19aa233c2eb015904de3c48539026d0796026833303ca4962231c8871126131a116c22d1fc9115e807900503024032222c3fd0501104e22b8412886f18a431392a9232110d6284850721e10406001810082d705ac234842784ba352c33e40978a12025a080c89302011056830818120a9104e3309052880b3c442029040820b11c4082438b8a760e2c2ee42e388064592100c50f0bfd028e1718fd28067077c92287dd0402100c01980a307e1102633083d4880b05d482d431d881e0c721fdc3ff1126221c40441ab848206aa1f7c0f720b50f567b283ff22d50f261fe8f6e875f1fb47c643879e1e3c243a98f16870701947c243698ffa22d43cd433fa1fe3cdc3998546866b13fc2ff43098a1217fa17ac3c10c4e183c2c18c15090e) (q (ReplayFast.packedGroup 6 0x21e84c808722cd027e7ea8495213501ae0ef8285056d00fe35e80ff007e081a030c147060900c63658030807f0e940eb812909a500c6018801d0c46072427886bd0786095c65784df007e376401d8643094d011e126821f01d100de14b830080631b2c01b816101fe1af41e18031008e00548dc866900d6027c80580612169027e03580ff0d7a027c0cb81c10a420ff425e8893230a385482e409f9fe201847c4406ba08a45e47ec909f038201ac8b34047806200dc35e8047013e163c0b080ff0d7a3e7405190b4813f1af42c7809f032e0ffc1e4409f82c203fc35e8f031fe2118c3ef87cf1f5d011e35e80470b1e427a023c04700ca08541d9833d0ff646ac0f2404782c21af42c78fd88063058c30b8037006205d404f804709ae0e940a087d90926152c19190bd0eca42ec330878d1a6e249412b91df11ce07ac968404780ca011c79482052151027e0b08f9d1dea3e8404f883f239a032440080d082eb058484f8f95008f1cec04f403182c2185c01b803109ae0e940a087d903820c8c2a584931fee0d7c7fc4031806e00c402380d1032e130c1ff883f013e3d82068c16101fe3f8c7f38efd05aa027c1cd883f10760c8c922925311be13fc11780d70a9634dc7f24047806e00c40b0806d25820adc44988a3107e027c25e804709fe112446f82dd1ee9027e07f824505b60ad48cf4047843a3c0a018c61702c200c43ec81c11fb63bec7ee80db1f4d00c60b080ff050a4b0419e831f1126228c3fd804722ce3f4c7aa8245032a0b6c27f803121bd011e18f87fb03ca078a01bc6cb01a2005410c816101a2005401b80ff078646e40b1809f008e06b47cb404781a2005410c803702c203fc1e180d1002a46e435f84bd0fa2153c223804723c1027e35f841f097a13fc0ba81f103261124238809f18e242e20bac06d09c2070c0bc81a31fe900de06880ff078600548dc86bd006e428c80180330432426201bc0ff0786034400a91b902c205ac0b18175006e070441b838082eb05ac35f841f097a13fc1b781c32091058e07f86bd0c2e089412182d1059a1df406c40d18d9605840e381cf02c603440ba80650aea03fc35e8f271e5a0ff433083f281a305840e381cf02c603440cb81c1031103460e784e102c2071c0b186bf01a20e941a4814b03562d5c43f91ab11be13fc1e8892f04ae352c96841ab869213841018f0481a312f40688fe082c703fc235841f0d7e03fc35e8163097a13fc0f88449013e06aa0f8cf9b076e3e820e7c1c702c21afc0f88037042a42641d2856b0692052c12b861d040100de7e981cf006d08560cb81c105c63d5201bc6bf1fa60e941a4814b006e095c100d1e103ff19ec2298d4a83e303fc235806d083e1afc25e84ff03863d6c4249176838f058435f86170d96071c0f881ff042a42b426b83a502820d24196814b0401085607f86bd0cc2328c2cb92531e46135c1d287d90646152c69b8f2a8403095c0e2867b059a1cb20bacef51f2e05d47d041ff8d9605840ff8065032e07041ff882b070107fe27086cb0c2e07fc0348349040608047c642038d7e03fc35e866100e6165c2238efd04420e920ffc40107fe0ce478241f18d7e03fc35e841f00da12f427f816303e211241dd41f1842e3bd20b1c06d09c2070c200817902c5071e36581c70c2e1afc0ff90992146135c1d287d90cc20d24191854b029607c485041ff82c207fc032861707661fec0ca84ff038217fc81f82018cb2095c28b82cd038907fe30b86bf1fa6135c1d2856b0fb20c8c3b2854b1fba3f6c33081f18f1a34dc492825723be239c33d81eb84d21a5a0e3c06d038e01b407f846b0386428a0e3c1c707664b043fd889303cb2ff40ca41c782c24b0445181c703c703247ee41c781fe07c20e1c665098106b607f86bd0146429a0d5c0a32171065e03283b30b861fec27f819582ae0f4411784cf0a96043c214849482c3006407f81cd02c2135c12a823b15020b341968153052a09e20c9d00f20120edc8024047808e16a2090cb0d024213f20c8cfef1f1a3f9c13282b8827f116409f418f803a097a0b9d1731bc245ea06bc6af01ae13320b1c3ff1e09058695d82551616181430b81c31aa208ec15e830f02c64a9a021cdd90d52129c2f6804323c1051e2f185b506b902f60b08393028e31ec05e8dc482df15dc826416b80d201947c0416198f63714920933482b7056c0e3414f8c46174a0a6c78d181d050e0348382825701942604113826e12ac1d5848881f7077417b91fb2356080a070c61b02dd035e35580e081ab0e8c14e40578042015a067c6ab0549011e2f68046818f16b401140b1a21602be0128022815b20fc5cc40a38a42118a043d2c1116e3b7a041c3b506d501fe30d801b08d21f1c12e83e901321a042cc834f091101861f38462806719940824023806a021c31482f300661af41ce806106f221940638319015a06442b081f301061c8c27f82c303ae09fc07f8023032a01fa043c0330106018404380a30826405c810846f0af9028e80f85e12041021e01980a3010e020c36584130d7a03fc1e182fb07020e643e8903f050e165c78740a38106021c05180330d7a03fc1e183a509ae09b43f6854b0abe1594191832903c60364175828309220b0c0218621015e419c7c5806509dd02be05780cf088e222422091d9090e128405840cf8eb2) (ReplayFast.packedGroup 6 0x2433091451fba024c15e82ed22f605648744093859e32cc0654031829212c4330812f0012181435b86b10062027401a82c3055a08f412081b1106620d445a917501961374086817280630524330812f001200c47968091012500c6004866102921ac485e86b70cc2002401890be813b052430486b10d6e1814330812f015e002401a809d22c23d4c8af80910a0e061c16291450e161f14052855d22b5027604583a11bca1ac435b860509621984004809d01960b1426e810d22f613e42838c9d0d1e3392086d2c308b20a62065cf75012245e204ec6b10d6e12c404e8009078a063426d8b1b09f20904605823b047a1ffc90a80cb056606241628cf9193a043c0868bb3190e07d43d283450b6617520c6c4db181648543ce8189978a46620a4c4b10cc2198c09780af00120ac437986fd104245ac85684db02921adc358918d231613e42f482c5230e06240c6808b811608f411f825b02a5063633186610d6e46341d08de5193a1a4438491b283131ac4302860915020ab416c823d044e0c64120865a829300243318661056220848b58149215a004c7f3816907420ec40c484911786462a0c4c6610cc60bb48c681592365052600482b10042004430681690752204400482b10042004430686610cc620848b584b1013a064403285a30fde461c0f98149215905a6045823f030a0afa0a4c521116e019426d8bc31bc216f48c586a3231904be0578009000e003c04780ff025e492c31280350cc619840a4826502d20ac4379918722d62ebc2cd817d89863f9a0b4c007001205a4061817d00ca168c114917682fb09dc7ee4149801207a48ab919304ee2f248b9412f81fe02bc097814900160024330817d21f646548ab80c31fde0194056417d8cc2001c004826502ba05a40ac80e721d105a613b86c882bb039c8bd415985ca142c31c84fb0d224b820a4c0af001207a437991b304ca198c330918d22d6142c2cd8693031a3f9a097c12f00120ac2097c0ff025e099400486611e7219247ad412f801219847b64009801202bc00480878112012e2bd804a8013002404380c7803a02aa043c00907ca135406380e706661aec3658b5d02d200d407c8b5d0482496414886cb0d76013419980e71cd60f941e091ef01b209e409e817d0e82158c3d680f3072e14ac38787110e0217cc097825909f20aec6a58549058600f41fb844705023f14043908a827b19dc3b1844281f31db43b987850cee19b42b4825909f2317c07c868317022fac09e8cdc81f32e1c5f6813d19bd039e38180f90ec1031e00484d51e76031c7a587a708b2186c9618f4f1026152c073833303320522063c46b0d96149a004c1c3035a070c2bd8009009707240ae40098386083c0e380c70af6056412b819f0c3a106c8ef823d038a012c0048151257a144c6df876708ba198c7aa8f6303123d720e4c32b0615031e226816d1062031a0e3c1c3038e09d48ef41c7838606b600e84730359070e0c98663015e4424199879f0d962d748468fc70fe2451c120914b0f3a0b1426e84e4835b198c7a641ab8786189416f41a38d7a037a0cbd0a301f242ca0c4cf5f03121d441c6829f1ec106566f590dc8327017401a418789ba0b148ce92ee82fb14143b791ef142105e6221923f088105d62178442812b186c12e846907da109c256809482c7457c438915a823b143c8d5931d21e61d62072c4cf0662452a022cc150b061e9c08a80450c99030e65b80e508c24cd463d85911cb2047407680c282933c7c0a48f5081cf116430d85f30a72039c96d84f682c319847e8411180ca04420adc05d22ee05ac2d1414f80ba2f1c17d921503be22d40a786d900e60f3494d844707ee0f542e49052829f12c484c809b02f6459a0a3d07906361b12094d1d9014d040e17d92151a4a339c22387a080eb312461d405b80b601d41dc40ef83aa14b419040df81fe07ec23192150205029e0fd80a70bed037696183571696084a068c0f30abe0d02056c2e5056e02b413040c580ba028e00e8034813f174406281d4802b005410c40938cc2428a043d203041a4772035c4dd06d1011e90384e706a2116c2918df709a603bc049401d89aa0072018c5070bbd007600e82d50062011c12b819f01d24b6406f822304c500c600e86b10b1d00760e682570c3a007411d823d065a00c401b81c500770a4c13c40378c3a0b3401b8dd880630d2412b823b0c3a09c40a982cd038a088c1c4843f1a96129c21d401d8076195c018809f0fa2007403580870db20cdc18f91c523f64a6c8c590ad16ae3d92043c557064a2dfc44f84d909b6312485e8665174901ae3e881e9070100ee30e8257002a090c0248043039500760188657013e1f44051803b00d6095c32b809f0fa2187400e83dd01a2012a01dc6570fa2073401d806b81360c7c8fd806b010e19948bc87b9214503468d182d103e6056c19685331955028e01886570fa2028c068809b20820db48b140d18062095c0be861d0cae00743a483dd0096049c8d1814f08ca0b446ec81f30472079c0ad869f0bc60cb40f4856d030e037431a84b48147073401d91630f9245ca01dc61d04ae0f740258dd90076302204fc2570c3a195c01889fd083608ec191808b003a09a416681c503e6027c05181d3107e22d426182b7189201b494d8fe6814707a4498409f8136027c142806b0cc6)))) (q (q (ReplayFast.packedGroup 6 0x1af406f800901fe021c21c8141073e030c03e84110d4a114c32e867d0e6e08d4052408781be002401487d1002632dc3e382950125002600480870099039608a81668013027435e8008810f000c00e80350d7a03fc02582e704123c6478b889f010e012c78c80c91e1d030607f8c2d022a13fc06082c3035e20bc8d588e102cd030607f826f0735027635e80ff0182013404e8003003a00d417382a702523c4a04ec00301ca0304026801d006a027435e80ff016a01dc15391d919f2029c80440e580060304026801d006a02740fd81df09860e047c3806d02724132060c01500450276060804d0046022406f807701ca0a0c1ce8211013a23d400186bd01fe165c1e684e11e0d027600180c1009a03941ce802301120a0c108818b20863c340f7810101390396060804d08a2008a06fc7e1004503060148003003a00d435e80ff054e476405380c105d21c4a060c06d003a00d482681a3207d01de03b803f00da000c01184c1207501de060826700ed0306001803f0bb23e2201fd04f0182008c01a903b01be4174001809f20ae01dc30a87e91e2a005c01f40dfa09e000c060802320761eec01a40c1827e01de06090450096419480e8077004640ec06f81bb20c5037e01a802320761ad406f863b20b901de001901d208a039482e83fd0bfa418c00e903b0c521ad403b40e58006007481d84791e2a0ffc2fe90630d6a165c003800b0371030682b809fa03a000c0ef850908961e0c827409da08e000c82184030bfa4052048c0030f45021e1d2854108710136014804d01860442026c04b207a40d402883608097021c02680230742012a043c04d06b6008a03bc2af0085013607f8003070203140ce87ca8087000c2d740298702000e331809100ee010c0018029015e021c02683e508d61aec19985530d9639ac5ae9259191208a412880f923de0c1c09e80d904f203f43b885cf0ac60bb4150870f0e0214ac07982bb09f204c42a4408780ee02440738077012202bc0218cdb010e4b0c60a854b08da19840ca4087812202bc03b80c3010d024603b81a5017a067c00a809108d6021e0018043013901de043807700860054379408780ee010c05786f280ef01dc057808700ef027c02190d300064234091879f033e3f1c3f183b302ae0b0c03b409f8086434c001908d024644243cf8fc70766055c3fd810902160b140724091827e00d2021c6630cc2010c051805d012242b2021c0a300ba007402180a30006205c922805d182a11b41f883f70182027a049c37504f100ee1ba803a8123007401a810f0126024402e8003102e20d445a811322ea19843cb90e88227198487d410f80ba0244049800303f2205c3ee8ec707ee027c00e804281d3050c8ba816a813f4b0c2c184590ae21f9c34d409380ba46cc04f80030246205c0498805116a1424437811a813f024402e81e88123000c0fc80e9013e205c3ee806d00ba00a48d980911d8e038420440e980ba0074073c043018304541ab85390181032e267833104b102460368065012103069618459022a0d44269837f06ae1a6c2068112814b08fc6a482628087010c06180a50086030c0018035102e024c400806509150296001809d82c204b436440938fea000a048c6611fcd00562bd8349011211fa004c1bf0045000e04980030012024437940038006024c04880090cc23d4a001c0150005024e0048043815e15ec12b861d047608f40a88093064e083c0e282d70085024e30e82571b76478201bc1c501d200da048c01d000501f61d28053004300841bf403185fa08f2010c6bd028203fc27180c100bd000e004866100fa024c87d803500620244330809d00d20f0400486f7000600847b881190ef63ddc7ad887107a63dd2010c0310122198404e8069004214bc01a86f7001242e408c8b4b217d00860188021006a0244330809d01ce02bc061800902b604645a5815c813b01f43308031004202bc0048f1920b6030c0738f8d20920194297900e812702440f0807d0cc200c401080af0012416c0618653012d01f63308031004202bc004807d0186135c1d283230a961b1203ec03100fa198401880af012600240618fb2812701bc0108661001200c426b83a50646152c24a8146812300c401080af0012030c08886611ea6039c8a2809322ae02448f840938cc214bc84b40918012030c0e081608063002405786f30042104c0f091b2804304bc05780090cc61984018809103d20ac437986fd078600844108cb122d63f9c0d1918700ca18ec8c680ad236502460188661025e02bc00483c1012600d404e8021012232c4052915722e600247f7806503b2464c5a59195015a43ea052c3a50a96135c19183c119620244010800900b2029424a8160814b1af43308009092a3f747d980df1fea18ec05282e51ff5029633084951fba3fe47d98ffb058a138408e850f0d2602b43fb8da90276043a04ec0091eda030c26b83a5051a3c12049c0af0186024c0188661001200d47968fa12166065c35e80df00ca42e431d90bf0cc241e42cf850f0d2500c605781490062198400480c31f420194004809720f1024e00491f0806300c40a48661025e02bc00480350126136c58d846d018602740bf90dc813b136c605852109b600243698bc51fea2d2c7fd409388720c8c33080090186024c04892c30ff23c12049c0c30116) (q (ReplayFast.packedGroup 6 0x108431f850c819704f407f80c51f92015411491410986019415480cb020501560cf813d00aa00ac03680c501fe11bc207859f0b16455408a80f880ab031407f803502e601540bb80ff018a01740dd918282ef04548c0405582e6017407b80c501fe023c007874d00a905ce07f80c502e605748be417380ba031407f806d01ee464c212840f22e503160628265027a03fc3e6802b0452025a071c2ab0305026614584690f8e09740d38098818b038c042801d006a0314132805d1a2a45ea062c265003a003c01a805d018a21c40429177214614242e3881d175e1bdc7ad916b248a130c82483f502cf1eac0f640c581c609940b9801d018a446c02e808522f1031606284dd02cd031613280e302e6031404290a282e704f407180ff04b2059e284811a82cb03fc114415582ba028a09ec00b015e15ec04481bd0692036419682ef04e615fc15d81b3046d04560078adc812f03940618fc500ca025c86840e58f9a00aa060c17704f902d6090841c80f7067c01a4023822a01ec276815507a216d428a80ff00461d141b881670ae61314105407b80461d1407285c109da05543ca83d080471abc27683cb00f603fc2ce84c9031e16d401180e50a39008e2a8802280f701ec05a8115005502d6036831c80f700740c9807b022a030428a8f6480f713b4060846f02ca0fdc03d840b0a9602d4151813d1e09059603692ec8183028c0fc80c081cb138c0724161888e112401587850f0e05d2081c48522ad000e0018102814f000c053415d80061eea0adc0030a89056600183bc82af000c41e415180060a3a0a7c00309650416001810481c7000c071414980060fca0a3c003100d04fe00183cc827b000c37a413b8006092a099c00305cd04c60018164825f000c1644073800601ca096c0031d7d04ae0018bc68253000c64d4125800605ea091c0031a490476001836a8237000c1b341138006328a088c00305ed043e00182088217000c34c40fb800610ca04ac0030eb9013e001875a809b000c34e40478c0a00ca021c04722a6010c40e802a808f010c01586cb01ee457a021c043008d012600181a8808f0124235804722bd01268a982650452450a023c1fd1f9a019402191530e8a156427a85cb22ba037412c404383fa3f341d284d7051a424a01cc1250036011a015c04f228e03fc04a913f007244240218113229600ac0874043809e451c01c91090092025489f914907fa03fc0268400807300e404a8043227d00e604a8039227d0256027914701c2043a027c095227e013c001908d229613741b3850921a502560018381007209940264071800604ca031c00301f50126215913f04ae012401c404f8006042c10d91470516133c1f683f7071a02548a640438222010c8a3404d80ca01a402740438072000c02180ff001a042a021d0d300e2013423b80430686167c08d9148808701340318fc701fe003402686cb229e434c07f80710d5e010c39491490a1e046e0b8914c80e3000c8a5908d0d42452c84684e100e20f3c0018241088e138437d9149077a1dd4308868080e3000c0384039823600e48a3411b80063d34089914b0d5e03fc2cb403980723d3208cc00305f5044e0018f4d0b124232088c265021e033600680cc821f000c085c6751f8d013e0278fc6812b006c093809481d7000c17c40cd809a0296034802880b70194014404f809a00360068cb08073000c027908c801b181c418800c8027000c260400d801a016c00982db01d608fc755823b06e61c82009c05b0c1a003c160838f00260cb401c405b801a042c02d82cf006a0294066410b801a003c30682bd05b60974084c23b01d709a4069c003199903361e183c1244200a2052c003077e0f04252814e80af000c5d64039814a0362006c00d006a03ac026800317e9003601c800d0756093c0768013160d0036007860d001a0af40668311061e015a066c3730026353406c834d17290036076800d0696016c180837701b1016e18b831500ad00e61e180eb001e183400982c1057e0c3408480b10216013407680cd007203641a98355172900e61e180eb02160134306800f058203b406683c1228e01b41df9141057e0c34006864701a600e402d410b878603ac1e09147000611c4036800f0c1a0afc16183c301d60f0400983e708aa1084451854b036e0904966832f088e09ea066c00d01990426007860d057e0b04075830d05b600343258509090601340768109019b0dec1be80cc82130614323410185da036207cd14107fa4542075c6070c161da4057408380060bc2028c00303b901368008083206a013481b8051072240ca028c051207a03ac30f8083206a013481b80f9003611a421883e881f33dfc00180830bb240d2028c0eb0106013481b8331099e01440bf901281d703e403b40838106000c02680eb206d03f608880288107020c81940f9a002000c026903705ee47ec608901281eb4764073c003054d037e00181de8107013481b900109b6000c0268083206d027600187e8810f000c0954009813a18ec004404b8d7a03fc1c540098006129407f8009013a037c026808701ce012c35e82ff0871012e025905320a206ec80b40e78006039c33a8f8281cf027404380090c221af41e1860f01fe10e41d2807d0eca1a94229803c81bf11e401140a5849e03d2049c0d90dbe1242043c09d0c26) (ReplayFast.packedGroup 6 0x17425e84ff01ee1ca41fa90a71c36385c00484750c76036c855802b0f1a1464191804f05c2329a020c00b003a00d435e80bd07f204c40fb81f501ce4714040810f24a600441d284d70a960c8c0208d37012a04bc09687770ef21e443c783df1c462d2c71840418016007401a805d039a030c0438fa080031af4005801d006a00440008017013a01d4793400181c2002c1e1801d006a000405780370596111c022863b00ba043c44f8d2900823de40769004808320548568041215502be07080010016007401a809d80a2468407391d90016017404e87571e59027630a80512342044448780e723b2002c0d587571e56053478d40018016004400e803501ce01448ec91a1000202843ab8f268003004406f8f9b00024022049c00b003a00d404e800a81131af403a40258162402200cc0491e3500460aa800b8052024c05780930016004441186570fa10046049857b011205b401282550032341495d819b019200443f581db01b20cb412440258126002c01287d08113022404940ed80ce169a072c6b101b60e841d883a900560b3c062800306460c4c3ba86e3099e04a2071c0f50f39024e00580e48007000c04940db800605a2023c003008d035e00180ee814f000c05340d580061fba019c0030065033e00180d6819b000c0b740cb80060412064c003265903160018490817b000c0a440b58006033a058c003093502b600185768157000c32f40a18006208204bc0030c79023e001841c805f000c0174075800604ca037c00304a5018e001843880c3000c485400d8006003201bc003237100460018010802b000c15e400b80c6005400580c300dd002e00a800b0186016407e400b811e018401b803501220b0c00581ab0d6a075c03d825104b6010e26b832d02020a0a005c003011e00540ce800b008601d401b803501220444495809708821414223854b00e61b1c2c98094812f000c0ce808f002a002c0218119242a00dc01a879d012e110c2a584d7064602b204bc43d0749023e0018015008601d40ce800b022224ac120823d064600c4223845300e60544267841d0d7a132426584ff0a960282018c031088501ee001823d03a200c43b281fe80631104018823a80c3000c00a8045006e067400580750c0a02ac26484cf00e6111c308813f0bf6023c03d80970be6018408c92151a96135c2a5804306461d9433f82410f3a02b61af90948157000c00a80450c0a023c03d80970a9601840218075033a002c088892b006e13fc01a80ab09ae111c191812302a2028604a86c1014102ae0018015011e01ec27f80450c0a025c2a585f300c21844021819d001604444958119242a00dc01a8d4b09ae0c8c3b280950cfe0904048879d0d8602861b19094812f000c2f5881e811f15940da850480f700540fe80d101f9018600186110c0a180c00a804503fa067401780610abe47e403c80f301f901e6001855f0c0a180c2f980b480eb005402281fd00b63f1201bc00f00ea095c11e823b0c3a050401b407580c6005405e806f80b63f22031c063002b0054057406381ce471403180df116a45d4024906a80c7025c3cb80de80ab000c358846b08b24b0c0ba85ed0b1a1e1c0bc8e0f02d1002e072800b00b63f42005c00b228a053c02a8f528017002c09c915680ab000c066403980f21102015c0031c15002e86e861b00163d4c00b80628017142401584bb0a964b0c005402b915e46ac48d915b01ca18540159157023200e42908fd0805718541df862d0856444c84b810d02c61d548b0400f800611aa005cb130055001e3a780e68007023c001807b001601740078265000e41b48748559103a049486f90e50d6205740eb90e30c4a045c8734007801e002c001808f000e05940508055010e133c1458fa880ab003c03d800b00ba000c0478007023a0284645400f800603fc03d800b00ba43ec24291cd027a021c0648cc9018643aa005c003027a03fc86a826521a2023c003800b0142434a005c13d000603fc86a826521a2035402d8fa4800702c400e8035000602c406280ff0016003c0ae916c801f002c0588055018a03fc06a80ca8017023c02a87d9001e015400180b1003a02ac06280ff001601bc8b886d722e6036c05680b91eae01940b3406f80aa02c400e80ab018a03fc06a8087007b3fb40dd8fee801f015405880c501fe003c06a81430025003e00180c501fe02948204003818a0154058800f088e110423680ff011e00a404e811901be04ac0328ba7248a01bc01e80df248a111c220846d07ae1d641e38fed00064162037cf670eb21f647b5400f8162007402a80ab018a03fc007806f00ea1afc04e805102ba3db498e8f67029a1ef203ac0c5016201bc07f809d1e4a05447b4406f80aa03fc058801d015603e40ba87e7088616442f684410b6e023c01e80ed00de01d435886e51c1e038c243403d80aa110c07f80b1003a02ac0ba85910bda023c007924b143a00f2076c5eb08da02c406280ff0016001c06f8083025649141fb875906063fb4076905881f302c400e80550156107c06280ff011e001c230802900a204ac0658065263a06443ec814d1fd9032e014815d00ca3fa203ac0ff0052048c03280748163015409e80c3027a03fc062908f033e02c402a808f001e3f2403282292282032c5e1844722a611043588b4702c21a0433c824104a2))) (q (ReplayFast.packedGroup 6 0x1e35e800b078607ec0038017006e002403480d4800f002c00c81fb0046001c84c40278016046490a80a6804b001c79140038046000c005805d21be01fc0438fa88047008c00c84e100161af406f8131017a038c0ac807303ea0fe41a3858709860682011c0330031007e044800a8033002c00186bd003201d47b040198006037c20384c3001200347f140038016017435e80df00ea000c7b2801902f9000e00586bd02324854053807501be000c00f80218256002200fc3c3098602b2001c00b0046008400191690376437a001c6bd0c26002c09880bd03e60fdc0958009004a0ca4196801f07621cdc00180c50cba0b6c3368108803f002c095801e804b1af41cd802b05860b4c0a98d190121008605a800b0042035c034801e8043002c1e181fb03f20084032806910e20332010c00b03f607cc02e80210e5618c40674021816a002c87681e1003f196400440198016007401a84b10256003402e800920b50056051800a800b002c00e80350016000400c8015039a030c1e0801b002201641d284d70a960c8c08f8025048208d4010846d000a007a012c00b047600c41348447004d00860718021004a037c9228758804f034c013873d05ca12547ed40278246014427091a100422884012c4951f5d008624a8ff6803f00dc01c40118036002c00a81cd0186004200dc01901160ea40058001039a030c06380452586305422c861b00aa152c0a5846d06ae00c409b869f0482038c00d83e107ee19041f88107111a34a400f8323092a493c9128fea803f08fc134810a80374b0c00580c7058d005600c800b018e00542c191f90036037200ac019002a02d4045401580322d2c00f8119242a002c063808b0d6e018c1768021002a352c161831903620de412086031bb1007e00580c7078200bc35a856523f203442f9851100f2023c307853f00f61c6c128825b0182010a00dcc1508f6186c22c83c124e214f42ca8a1d07c20cec33e85370a8609442b380c10e35006600c8619003e015400d40218bda114c0ba401f80160734061801d0046007c00581cd018600fc03e401b8016073400080c301ce037c01491c5116a03a200cc02500160734061803f00a600ec2828021001607341cf80c7004a00fc0bc8dd5088e030c029866b004e000400c85e3003601041fb8029010605aa01dc00b039a0e7c0638025007e05e46ea80c300a619ac0138001090e178c2d0801b00820fdc014814300e205aa00dc00b039a006c11d803b0479006e005801b0001010602f81350f6a19ec00dc241003500fe00580c70bda17942f9924308a615c4220814102be128c05b4027804e114c3df4027801607340bc8d4b0cde1a9c8e9823a804b002c063866b039a030c00e801f803e009c030401b81ce47643ce812b00ed006600580c7090e0232008c00b022247ec07391c50002031c0098065002245d401e8faa80233f540248fa68003002c00d8001007e007401a805d215a021483740018016007401a803f0022000400c811123f64ae404286328033002c02e80df217e13ec83c40118d6e018c19183c1007e0044005801d006a017400c90b90ab2044c08c8075103241cc05485210049006600586b700c60ca419683c1007e007401a805d10e2049c088805100ea47ec8d0804105b201bc16d91eb008e03c400c4047813e403c80184d92535010631282ed0e6a025a01fc01b0002004485790a51696000485880010016007401a800b00ba42cc0dd907080370004005801d006a017401f801b216642c423780b920e1006e0058011007e007401a8041008e060400d90a0808f002c02e80468083002c02e8041008f17e485f4041801601448d080e723b2044c44f8555095202cc0c0900d1f3e00343ab8f2a807f00fc00880470082006e2aa846f0462043c0288067113e46ac25780fb07e2133c22383f707c6173400d8f9a808300fc023855508de002c00e80350096043c028889f235612bc07d83f1078e0104790404b807e011c2aa846f04621534087805100ce227c8d584af01f60fc41e39003001a3e52023c0010016007401a8011215e189400580e700a247648d08047213618540a3900701421d5c792404780a246ac2378b6d104e3c947cc800d017e401a020c6b700e900fe005801d006a017400090b3162641e2000c0110016007401a805d0066000401f90b9217a05c485f403f800200fc00880f7214e18ec8554001807e000400581bb01ee41ba000c03f0066024c000800b003a00d402e90a3217a42b4357882700d900fe019800b003a00d402e803f0bc242f4005907901760164807403f80660104005801d006a01741d2856523f2157c20f80930002011c79490bb0d6a1f643128121028241d403c808f03c2057c2088145007d011e1e1800b10e241dc0f0805920190106019800b0126004485a8f27216e0a2426b832d065241cc07881e1201100ce005801d006a024c00083c300220174020909d2146011c84c8033200602ac033804a808f0004005801d006a01748518011213a043c92983a509ae152c1918e031a6e1d1a019c46f00a209ac01980470c1204ea020c00b003a00d435e80bd07f204c40fb81f501ce47140408041009d01b679690ad1f42032c006900e809f002c00e803500ba013c856806d0095013e35e800b003a00d402891ab021e494c35f80010022) (q (ReplayFast.packedGroup 4 0x28400482850025001e0018015001e002400280071eae3d6c7aa80191df5001e002800700061adc005801d18ae00d40138f5f103a3d9a00ac099000a003c0048f5b01ee3d52004c093002a005c0028021001a0024007802308be03dc5898fb28047003c02d8fa9010a3f9a004c003002e0014010800d0012005c002802101ee000c006800f2306209c7f74021801e0084001922100ad008608c83e70f9a007e8298085202d005e0018017023200141cc8f5c8023002c00e80110069005e002800f002e3d945898f38802f037c45a80011072136c92b8f30800f002c00380050006005c00e802d0006003c0ab853b003e00f4287800d1ed5007e0018f33000600347d5401780063d74001800d0013016c7ef4007803a00140048017003e008488a8e9f1d36001a010c01d0142362c6c38f3f000f037c0ae8006803f17e400440178012056c0004009800a002400680a1001e005c8b48fdb22f600660338230802f1f3485584db086a046a004c0051ec6003c7bb85551e5620e40928f591ee6187c07240078a0e491445a8c0d07ea378425d8529091a16942bc88968007037c3d780050016007401a800b00ba006400f8003000e3d9401281fb1ebe06ec41240078046002c02e800922d6001c8b28003037618ec8b4400980160f0c00b80370041) (ReplayFast.packedGroup 3 0x30016003c00e8007006a000435f8009077e00140069221258223c400980110dee45f407b91928027000c1f7904a8023000c15b883f08ee09ac0f091eb0bfe013437887c2801b029440e800f003d0026002800d000e003c0048011209240fc3e090148023000c004800d000a003c04d8b630b76437a006c003001200340089162801b000c00380092082107c007809b06d90006007800d000e0004001800b001204ac820904901d601da006c0070f9a0004001800b003a00d400682c50026037c08c812b258201ac82540138016007400d8034801b029403b40078126001c0058005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43257 : (runProg 6 (evenMask 217) (s43257,get4 s43257 0) p43257).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h35 h50 h51 h55 h57 h69 h74 h75 h85 h89 h99 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u77 := (R u13 Z618 13)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s43257 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3424,(R Z7040 u74 74),(R u1 Z13 1)⟩,⟨Z1005,Z4649,Z1005,Z1005⟩,⟨(R u35 Z1824 35),Z5317,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6166,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨(R Z269 u2 2),Z3635,(R Z7208 u74 74),(R Z269 u2 2)⟩,⟨(R u32 Z1209 32),Z4854,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2025 u99 99),Z5583,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6410,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z471,Z3842,(R Z7387 u75 75),Z471⟩,⟨(R u32 Z1424 32),Z5056,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2193,Z5774,Z2193,Z2193⟩,⟨Z3030,Z6725,Z3030,Z3030⟩⟩,⟨⟨Z742,Z4177,Z7801,Z742⟩,⟨(R u96 Z1606 96),Z5174,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2359 48),Z5980,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3182 u54 54),Z6891,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3454,(R Z7067 u75 75),(R u65 Z115 65)⟩,⟨Z1029,Z4720,Z1029,Z1029⟩,⟨Z1873,Z5368,Z1873,Z1873⟩,⟨(R u113 Z2557 113),(R Z6208 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z303,Z3668,(R Z7255 u74 74),Z303⟩,⟨(R u96 Z1245 96),Z4907,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2064 112),Z5642,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u55 Z2847 55),Z6541,(R u55 Z2847 55),(R u55 Z2847 55)⟩⟩,⟨⟨Z565,Z3864,Z7539,Z565⟩,⟨Z1463,Z5072,Z1463,Z1463⟩,⟨Z2242,Z5825,Z2242,Z2242⟩,⟨Z3051,(R Z6754 u74 74),Z3051,Z3051⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4236,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1644 96),Z5211,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2401,Z6032,Z2401,Z2401⟩,⟨(R Z3262 u119 119),(R Z6916 u74 74),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨Z177,Z3506,Z7130,Z177⟩,⟨Z1095,Z4747,Z1095,Z1095⟩,⟨(R (R Z1920 u69 69) u117 117),Z5406,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2660,(R Z6242 u75 75),Z2660,Z2660⟩⟩,⟨⟨Z335,Z3739,(R Z7307 u75 75),Z335⟩,⟨(R u89 (R Z1306 u81 81) 89),Z4932,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2116,Z5702,Z2116,Z2116⟩,⟨Z2958,Z6617,Z2958,Z2958⟩⟩,⟨⟨(R u13 Z627 13),Z3885,Z7590,(R u13 Z627 13)⟩,⟨(R u32 Z1531 32),Z5120,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2281 112),Z5856,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3103,Z6799,Z3103,Z3103⟩⟩,⟨⟨Z928,Z4405,Z928,Z928⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5260,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2434 112),Z6089,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3323,Z6957,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z193,Z3572,Z7162,Z193⟩,⟨(R u118 Z1134 118),Z4776,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1960 118),Z5537,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u55 (R u49 Z2692 49) 55),Z6350,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩⟩,⟨⟨Z372,Z3794,(R Z7355 u75 75),Z372⟩,⟨Z1378,Z5014,Z1378,Z1378⟩,⟨Z2156,Z5738,Z2156,Z2156⟩,⟨Z2995,Z6662,Z2995,Z2995⟩⟩,⟨⟨Z689,Z4089,Z7632,Z689⟩,⟨(R u32 Z1574 32),Z5145,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2327,Z5879,Z2327,Z2327⟩,⟨Z3132,Z6860,Z3132,Z3132⟩⟩,⟨⟨Z972,Z4525,Z972,Z972⟩,⟨Z1759,Z5289,Z1759,Z1759⟩,⟨(R u112 Z2472 112),Z6116,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3372,Z7010,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3432,(R Z7047 u74 74),(R u65 Z23 65)⟩,⟨Z1014,Z4669,Z1014,Z1014⟩,⟨Z1856,Z5335,Z1856,Z1856⟩,⟨(R u113 Z2512 113),(R Z6178 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z287,Z3642,(R Z7214 u74 74),Z287⟩,⟨(R u32 Z1216 32),Z4862,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2029 u99 99) u119 119),Z5597,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨(R u55 Z2795 55),Z6422,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3850,Z7493,(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1431 32),Z5060,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u35 Z2204 35),Z5778,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3035,(R Z6732 u75 75),Z3035,Z3035⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z4193,Z7815,(R (R Z773 u75 75) u77 77)⟩,⟨(R u32 Z1628 32),Z5178,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2363 48),Z5998,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3207,Z6898,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z141,Z3463,Z7088,Z141⟩,⟨Z1036,Z4732,Z1036,Z1036⟩,⟨Z1880,Z5376,Z1880,Z1880⟩,⟨(R u113 Z2616 113),(R Z6212 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z310,Z3677,(R Z7269 u74 74),Z310⟩,⟨(R u89 Z1284 89),Z4913,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u112 Z2071 112),Z5652,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2891 u119 119),Z6546,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z588,Z3869,Z7545,Z588⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5083,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u48 Z2253 48),Z5830,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3075,(R Z6761 u74 74),Z3075,Z3075⟩⟩,⟨⟨(R Z904 u2 2),Z4249,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u96 Z1648 96),Z5225,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2405 48),(R Z6040 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6924 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z181,Z3514,Z7136,Z181⟩,⟨(R (R Z1120 u21 21) u54 54),Z4752,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨Z1931,Z5412,Z1931,Z1931⟩,⟨Z2669,(R Z6264 u75 75),Z2669,Z2669⟩⟩,⟨⟨Z345,Z3760,(R Z7314 u75 75),Z345⟩,⟨(R Z1329 u25 25),Z4936,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2133,Z5712,Z2133,Z2133⟩,⟨(R (R Z2970 u50 50) u57 57),Z6626,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u13 Z634 13),Z3973,Z7606,(R u13 Z634 13)⟩,⟨(R u32 Z1535 32),Z5127,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2292,Z5861,Z2292,Z2292⟩,⟨Z3108,Z6805,Z3108,Z3108⟩⟩,⟨⟨(R Z933 u81 81),Z4449,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5264,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2456 48),Z6094,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3327,Z6964,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),Z3589,(R (R Z7174 u74 74) u75 75),(R u13 (R u1 Z205 1) 13)⟩,⟨Z1148,Z4781,Z1148,Z1148⟩,⟨(R u118 Z1969 118),Z5550,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2773 118),Z6370,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z378,Z3821,(R Z7361 u75 75),Z378⟩,⟨(R Z1382 u25 25),Z5020,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2165,Z5743,Z2165,Z2165⟩,⟨Z2999,Z6704,Z2999,Z2999⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4113,Z7746,(R (R Z719 u74 74) u77 77)⟩,⟨(R u32 Z1578 32),Z5150,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2335,Z5951,Z2335,Z2335⟩,⟨Z3147,Z6866,Z3147,Z3147⟩⟩,⟨⟨(R Z983 u81 81),Z4545,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1763,Z5293,Z1763,Z1763⟩,⟨(R u112 Z2476 112),Z6130,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3392,Z7016,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3437,(R Z7054 u75 75),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1018,Z4681,Z1018,Z1018⟩,⟨Z1863,Z5339,Z1863,Z1863⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6193 u74 74),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R Z294 u69 69),Z3649,(R Z7221 u74 74),(R Z294 u69 69)⟩,⟨(R u96 Z1229 96),Z4878,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),Z5624,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u55 Z2802 55),Z6440,(R u55 Z2802 55),(R u55 Z2802 55)⟩⟩,⟨⟨Z518,Z3856,Z7499,Z518⟩,⟨(R u96 Z1445 96),Z5064,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2218,Z5785,Z2218,Z2218⟩,⟨Z3043,Z6741,Z3043,Z3043⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4212,Z7821,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1634 32),Z5186,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2377 112),Z6006,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u55 Z3226 55),(R Z6903 u74 74),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩⟩,⟨⟨⟨Z161,Z3493,Z7094,Z161⟩,⟨Z1040,Z4736,Z1040,Z1040⟩,⟨Z1891,Z5381,Z1891,Z1891⟩,⟨Z2646,(R Z6225 u74 74),Z2646,Z2646⟩⟩,⟨⟨(R Z321 u3 3),Z3701,(R Z7276 u74 74),(R Z321 u3 3)⟩,⟨(R u89 Z1292 89),Z4921,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2083,Z5671,Z2083,Z2083⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6562,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z3874,Z7551,(R (R Z612 u74 74) u75 75)⟩,⟨(R u85 Z1507 85),Z5100,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2260 48),Z5836,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3081,(R Z6771 u75 75),Z3081,Z3081⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4309,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1652 96),Z5237,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2409 48),Z6062,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6930 u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z185,Z3531,Z7150,Z185⟩,⟨(R u118 (R u85 Z1125 85) 118),Z4763,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1951,Z5417,Z1951,Z1951⟩,⟨Z2673,(R Z6272 u75 75),Z2673,Z2673⟩⟩,⟨⟨(R Z349 u69 69),Z3764,(R Z7322 u75 75),(R Z349 u69 69)⟩,⟨(R u89 Z1338 89),Z4981,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2138,Z5726,Z2138,Z2138⟩,⟨Z2984,Z6632,Z2984,Z2984⟩⟩,⟨⟨(R u13 (R Z643 u9 9) 13),Z3993,Z7612,(R u13 (R Z643 u9 9) 13)⟩,⟨(R u96 Z1549 96),Z5133,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u13 Z2308 13),Z5865,(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨Z3115,Z6815,Z3115,Z3115⟩⟩,⟨⟨(R Z958 u51 51),Z4477,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1749,Z5269,Z1749,Z1749⟩,⟨(R u48 Z2462 48),Z6100,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3335,Z6970,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z249,Z3615,(R (R Z7181 u74 74) u75 75),Z249⟩,⟨(R u85 Z1177 85),Z4818,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u35 Z1990 35),Z5563,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨(R u118 Z2777 118),Z6378,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z385,Z3825,(R Z7375 u75 75),Z385⟩,⟨(R u89 Z1399 89),Z5036,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2179,Z5747,Z2179,Z2179⟩,⟨Z3018,Z6710,Z3018,Z3018⟩⟩,⟨⟨Z724,Z4141,Z7752,Z724⟩,⟨(R u32 Z1582 32),Z5156,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2344 u77 77),Z5958,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R Z3156 u117 117),Z6873,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z988 u81 81),Z4601,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),Z5302,(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2480 112),Z6142,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3397,Z7024,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3445,(R Z7061 u75 75),(R u65 Z67 65)⟩,⟨Z1023,Z4701,Z1023,Z1023⟩,⟨(R Z1868 u99 99),Z5359,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6202 u74 74),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R Z298 u69 69),Z3658,(R Z7249 u74 74),(R Z298 u69 69)⟩,⟨(R u96 Z1238 96),Z4900,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2048 48),Z5635,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u55 (R Z2810 u51 51) 55),Z6448,(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3860,Z7525,(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1452 96),Z5068,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2238 u75 75),Z5815,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3047,Z6747,Z3047,Z3047⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4224,Z7852,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1639 32),Z5192,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2387 112),Z6022,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R Z3258 u119 119),(R Z6910 u74 74),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨Z173,Z3500,Z7101,Z173⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4743,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R Z1896 u33 33),Z5396,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6232 u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z331,Z3708,(R Z7282 u74 74),Z331⟩,⟨(R u89 (R Z1301 u81 81) 89),Z4927,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5692,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2936 113),Z6602,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z617 u74 74),Z3878,Z7564,(R Z617 u74 74)⟩,⟨(R u32 Z1521 32),Z5107,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2274 112),Z5852,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3094,(R Z6778 u75 75),Z3094,Z3094⟩⟩,⟨⟨Z923,Z4349,Z923,Z923⟩,⟨(R u96 Z1656 96),Z5252,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2430 112),Z6075,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3319,Z6951,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z189,Z3539,Z7156,Z189⟩,⟨(R u85 Z1129 85),Z4771,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u118 Z1956 118),Z5513,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2677,(R Z6288 u75 75),Z2677,Z2677⟩⟩,⟨⟨Z354,Z3771,(R Z7329 u75 75),Z354⟩,⟨(R Z1359 u74 74),Z4992,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2144,Z5732,Z2144,Z2144⟩,⟨Z2991,Z6646,Z2991,Z2991⟩⟩,⟨⟨(R u13 Z677 13),Z4045,Z7620,(R u13 Z677 13)⟩,⟨(R u96 Z1559 96),Z5140,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u13 Z2314 13),Z5870,(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3125,Z6846,Z3125,Z3125⟩⟩,⟨⟨Z967,Z4501,Z967,Z967⟩,⟨Z1754,Z5280,Z1754,Z1754⟩,⟨(R u48 Z2467 48),(R Z6108 u75 75),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3351,Z6998,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z262,Z3619,(R (R Z7187 u74 74) u75 75),Z262⟩,⟨(R Z1199 u119 119),Z4839,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u55 Z1997 55),Z5573,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6394,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z403,Z3829,(R Z7381 u75 75),Z403⟩,⟨(R u32 Z1414 32),Z5042,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2186 u74 74),Z5764,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6717,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u13 Z738 13),Z4161,Z7767,(R u13 Z738 13)⟩,⟨(R u96 Z1602 96),Z5165,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2349 48),(R Z5966 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3165,(R Z6884 u74 74),Z3165,Z3165⟩⟩,⟨⟨Z992,Z4629,Z992,Z992⟩,⟨(R u35 Z1819 35),Z5306,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u112 Z2484 112),Z6158,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3415,Z7035,Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3427,(R Z7043 u74 74),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z1010,Z4653,Z1010,Z1010⟩,⟨(R u35 Z1828 35),Z5330,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u113 Z2506 113),Z6168,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z270 u2 2),Z3637,(R Z7209 u74 74),(R Z270 u2 2)⟩,⟨(R u32 Z1210 32),Z4859,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2026 u99 99) u119 119),Z5585,(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨(R u55 Z2789 55),Z6412,(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨Z472,Z3847,(R Z7395 u75 75),Z472⟩,⟨(R u32 Z1425 32),Z5057,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u35 Z2200 35),Z5775,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3031,Z6728,Z3031,Z3031⟩⟩,⟨⟨Z749,Z4181,Z7802,Z749⟩,⟨(R u96 Z1607 96),Z5175,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2360 48),Z5990,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3184 u54 54),Z6893,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3455,Z7082,(R u65 Z117 65)⟩,⟨Z1030,Z4721,Z1030,Z1030⟩,⟨Z1874,Z5369,Z1874,Z1874⟩,⟨(R u113 Z2558 113),(R Z6209 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z304,Z3670,(R Z7256 u74 74),Z304⟩,⟨(R u96 Z1247 96),Z4910,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2065 112),Z5643,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2866 u54 54),Z6542,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z567,Z3866,Z7540,Z567⟩,⟨Z1466,Z5075,Z1466,Z1466⟩,⟨(R u48 Z2243 48),Z5826,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3052,(R Z6756 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4237,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1645 96),Z5213,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2402 48),(R Z6034 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3264,(R Z6918 u75 75),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z178,Z3508,Z7131,Z178⟩,⟨(R Z1116 u21 21),Z4748,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5407,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2661,(R Z6244 u75 75),Z2661,Z2661⟩⟩,⟨⟨Z336,Z3756,(R Z7310 u75 75),Z336⟩,⟨Z1307,Z4933,Z1307,Z1307⟩,⟨Z2121,Z5704,Z2121,Z2121⟩,⟨Z2959,Z6618,Z2959,Z2959⟩⟩,⟨⟨(R u13 Z628 13),Z3886,Z7594,(R u13 Z628 13)⟩,⟨(R u32 Z1532 32),Z5122,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2285 112),Z5857,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3104,Z6800,Z3104,Z3104⟩⟩,⟨⟨(R Z930 u81 81),Z4417,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5261,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2435 112),Z6090,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3324,Z6958,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3574,Z7170,(R u1 Z195 1)⟩,⟨Z1138,Z4777,Z1138,Z1138⟩,⟨(R u118 Z1962 118),Z5543,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u55 (R u49 Z2693 49) 55),Z6351,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩⟩,⟨⟨Z374,Z3799,(R Z7356 u75 75),Z374⟩,⟨Z1379,Z5015,Z1379,Z1379⟩,⟨Z2159,Z5739,Z2159,Z2159⟩,⟨Z2996,Z6664,Z2996,Z2996⟩⟩,⟨⟨Z690,Z4093,Z7741,Z690⟩,⟨(R u32 Z1575 32),Z5146,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2329,(R Z5887 u74 74),Z2329,Z2329⟩,⟨Z3134,Z6861,Z3134,Z3134⟩⟩,⟨⟨Z979,Z4533,Z979,Z979⟩,⟨Z1760,Z5290,Z1760,Z1760⟩,⟨(R u112 Z2473 112),Z6118,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3375,Z7013,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3433,(R Z7050 u74 74),(R u65 Z25 65)⟩,⟨Z1015,Z4673,Z1015,Z1015⟩,⟨Z1857,Z5336,Z1857,Z1857⟩,⟨(R u113 Z2513 113),(R Z6180 u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z288,Z3644,(R Z7217 u74 74),Z288⟩,⟨(R u32 Z1218 32),Z4863,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2032 48),Z5603,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u55 Z2796 55),Z6424,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3852,Z7494,(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1432 32),Z5061,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2205,Z5779,Z2205,Z2205⟩,⟨Z3037,Z6734,Z3037,Z3037⟩⟩,⟨⟨(R Z774 u77 77),Z4197,Z7816,(R Z774 u77 77)⟩,⟨(R u32 Z1629 32),Z5183,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2364 48),Z5999,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3211,Z6899,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z158,Z3465,Z7089,Z158⟩,⟨Z1037,Z4733,Z1037,Z1037⟩,⟨Z1881,Z5377,Z1881,Z1881⟩,⟨(R (R Z2626 u99 99) u119 119),(R Z6221 u74 74),(R (R Z2626 u99 99) u119 119),(R (R Z2626 u99 99) u119 119)⟩⟩,⟨⟨Z314,Z3679,(R Z7270 u74 74),Z314⟩,⟨(R u89 Z1286 89),Z4915,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u112 Z2073 112),Z5658,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2921 113),Z6548,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z590,Z3870,Z7546,Z590⟩,⟨(R u85 Z1501 85),Z5091,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2254 48),Z5831,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3077,(R Z6762 u74 74),Z3077,Z3077⟩⟩,⟨⟨(R Z905 u50 50),Z4281,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1649 96),Z5227,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2406 48),Z6046,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6925 u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z182,Z3515,Z7145,Z182⟩,⟨(R Z1121 u54 54),Z4757,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1946,Z5413,Z1946,Z1946⟩,⟨Z2670,(R Z6266 u75 75),Z2670,Z2670⟩⟩,⟨⟨Z346,Z3761,(R Z7317 u75 75),Z346⟩,⟨Z1333,Z4939,Z1333,Z1333⟩,⟨Z2134,Z5713,Z2134,Z2134⟩,⟨(R (R Z2971 u50 50) u57 57),Z6628,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u13 Z638 13),Z3977,Z7609,(R u13 Z638 13)⟩,⟨(R u96 Z1546 96),Z5128,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2295,Z5862,Z2295,Z2295⟩,⟨Z3109,Z6808,Z3109,Z3109⟩⟩,⟨⟨(R Z934 u81 81),Z4457,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5265,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2457 48),Z6095,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3328,Z6965,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3591,(R (R Z7175 u74 74) u75 75),(R u1 Z207 1)⟩,⟨(R u55 Z1167 55),Z4789,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z1972,Z5560,Z1972,Z1972⟩,⟨(R u118 Z2774 118),Z6372,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z379,Z3822,(R Z7370 u75 75),Z379⟩,⟨(R u89 Z1388 89),Z5022,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2167,Z5744,Z2167,Z2167⟩,⟨Z3005,Z6705,Z3005,Z3005⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4117,Z7747,(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1579 32),Z5151,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2338,Z5953,Z2338,Z2338⟩,⟨(R Z3152 u117 117),Z6867,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z984 u81 81),Z4549,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u35 Z1770 35),Z5294,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2477 112),Z6132,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3393,Z7019,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3439,(R Z7055 u75 75),(R u65 Z62 65)⟩,⟨Z1019,Z4689,Z1019,Z1019⟩,⟨(R Z1865 u99 99),Z5342,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u113 Z2550 113),(R Z6194 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z295 u69 69),Z3651,(R Z7224 u74 74),(R Z295 u69 69)⟩,⟨(R u96 Z1232 96),Z4879,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2044 48),Z5625,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u55 Z2803 55),Z6442,(R u55 Z2803 55),(R u55 Z2803 55)⟩⟩,⟨⟨Z519,Z3857,Z7500,Z519⟩,⟨(R u96 Z1446 96),Z5065,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2227,Z5787,Z2227,Z2227⟩,⟨Z3044,Z6742,Z3044,Z3044⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4213,Z7822,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1636 32),Z5188,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2378 112),Z6008,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u55 Z3228 55),(R Z6904 u74 74),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3495,Z7097,(R (R Z164 u2 2) u3 3)⟩,⟨Z1041,Z4738,Z1041,Z1041⟩,⟨(R Z1892 u33 33),Z5391,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2647,(R Z6226 u74 74),Z2647,Z2647⟩⟩,⟨⟨(R Z322 u3 3),Z3703,(R Z7277 u74 74),(R Z322 u3 3)⟩,⟨(R u89 Z1293 89),Z4922,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2084,Z5681,Z2084,Z2084⟩,⟨(R u113 Z2930 113),Z6564,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z3875,Z7554,(R (R Z613 u74 74) u75 75)⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5101,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u48 Z2261 48),Z5837,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3082,(R Z6772 u75 75),Z3082,Z3082⟩⟩,⟨⟨Z920,Z4337,Z920,Z920⟩,⟨(R u96 Z1653 96),Z5240,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2411 48),Z6070,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6931 u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z186,Z3533,Z7151,Z186⟩,⟨(R u85 Z1126 85),Z4767,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u118 Z1953 118),Z5459,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2674,(R Z6282 u75 75),Z2674,Z2674⟩⟩,⟨⟨(R Z350 u69 69),Z3765,(R Z7324 u75 75),(R Z350 u69 69)⟩,⟨(R u89 Z1340 89),Z4984,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2139,Z5727,Z2139,Z2139⟩,⟨Z2985,Z6641,Z2985,Z2985⟩⟩,⟨⟨(R u13 (R Z644 u9 9) 13),Z4017,Z7615,(R u13 (R Z644 u9 9) 13)⟩,⟨(R u96 Z1556 96),Z5137,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u13 Z2311 13),Z5867,(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨Z3119,Z6817,Z3119,Z3119⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4485,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1750,Z5272,Z1750,Z1750⟩,⟨(R u48 Z2464 48),(R Z6102 u74 74),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3337,Z6993,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z251,Z3616,(R (R Z7182 u74 74) u75 75),Z251⟩,⟨(R u85 Z1185 85),Z4821,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u55 Z1993 55),Z5564,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u118 Z2778 118),Z6380,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z386,Z3826,(R Z7376 u75 75),Z386⟩,⟨(R u89 Z1401 89),Z5037,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2183,Z5749,Z2183,Z2183⟩,⟨(R (R Z3020 u51 51) u57 57),Z6712,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u13 Z735 13),Z4148,Z7753,(R u13 Z735 13)⟩,⟨(R u96 Z1599 96),Z5158,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2345 u77 77),Z5960,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R Z3157 u117 117),Z6881,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z989,Z4617,Z989,Z989⟩,⟨(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),Z5303,(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2481 112),Z6144,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3399,Z7025,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3446,(R Z7062 u75 75),(R u65 Z68 65)⟩,⟨Z1025,Z4705,Z1025,Z1025⟩,⟨(R Z1869 u99 99),Z5360,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6203 u74 74),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z299,Z3660,(R Z7250 u74 74),Z299⟩,⟨(R u96 Z1241 96),Z4903,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2050 48),Z5636,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u55 (R Z2812 u51 51) 55),Z6537,(R u55 (R Z2812 u51 51) 55),(R u55 (R Z2812 u51 51) 55)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3861,Z7528,(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1456 96),Z5069,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2239 u75 75) u99 99),Z5816,(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,⟨Z3048,(R (R Z6748 u74 74) u75 75),Z3048,Z3048⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4225,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1640 32),Z5197,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2388 112),Z6026,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R Z3259 u119 119),(R Z6911 u74 74),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨Z174,Z3501,Z7104,Z174⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4744,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1897 u33 33),Z5403,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6238 u75 75),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z332,Z3710,(R Z7290 u74 74),Z332⟩,⟨(R u89 (R Z1302 u81 81) 89),Z4928,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5693,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6604,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R u13 Z620 13),Z3879,Z7565,(R u13 Z620 13)⟩,⟨(R u32 Z1522 32),Z5110,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2275 112),Z5853,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3099,Z6793,Z3099,Z3099⟩⟩,⟨⟨Z924,Z4389,Z924,Z924⟩,⟨(R u96 Z1657 96),Z5253,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2431 112),Z6076,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3320,Z6952,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z190,Z3540,Z7157,Z190⟩,⟨(R u118 (R u85 Z1130 85) 118),Z4773,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1957,Z5524,Z1957,Z1957⟩,⟨Z2678,(R Z6290 u75 75),Z2678,Z2678⟩⟩,⟨⟨Z356,Z3773,(R Z7330 u75 75),Z356⟩,⟨Z1360,Z5001,Z1360,Z1360⟩,⟨Z2145,Z5733,Z2145,Z2145⟩,⟨Z2992,Z6648,Z2992,Z2992⟩⟩,⟨⟨(R u13 Z678 13),Z4049,Z7622,(R u13 Z678 13)⟩,⟨(R u96 Z1560 96),Z5141,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u13 Z2315 13),Z5871,(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨(R Z3127 u57 57),Z6847,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z968,Z4505,Z968,Z968⟩,⟨Z1755,Z5286,Z1755,Z1755⟩,⟨(R u48 Z2468 48),Z6113,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3352,Z6999,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z263,Z3620,(R Z7202 u74 74),Z263⟩,⟨Z1201,Z4843,Z1201,Z1201⟩,⟨Z2007,Z5574,Z2007,Z2007⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6396,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z404,Z3830,(R Z7382 u75 75),Z404⟩,⟨(R u32 Z1418 32),Z5046,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2187 u74 74),Z5765,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3026,Z6721,Z3026,Z3026⟩⟩,⟨⟨(R u13 Z739 13),Z4165,Z7768,(R u13 Z739 13)⟩,⟨(R u96 Z1603 96),Z5167,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2350 48),(R Z5968 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3179 u54 54),(R Z6885 u75 75),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z993,Z4632,Z993,Z993⟩,⟨(R u35 Z1820 35),Z5308,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u112 Z2485 112),Z6160,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3417,Z7036,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3428,(R Z7045 u74 74),(R u65 Z19 65)⟩,⟨Z1011,Z4661,Z1011,Z1011⟩,⟨Z1834,Z5332,Z1834,Z1834⟩,⟨(R u113 Z2508 113),(R (R Z6170 u74 74) u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z272 u2 2),Z3639,(R Z7212 u74 74),(R Z272 u2 2)⟩,⟨(R u32 Z1212 32),Z4860,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2027 u119 119),Z5586,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u55 Z2790 55),Z6418,(R u55 Z2790 55),(R u55 Z2790 55)⟩⟩,⟨⟨Z475,Z3848,(R Z7397 u75 75),Z475⟩,⟨(R u32 Z1426 32),Z5058,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2202,Z5776,Z2202,Z2202⟩,⟨Z3032,Z6730,Z3032,Z3032⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z4185,Z7805,(R (R Z771 u75 75) u77 77)⟩,⟨(R u96 Z1608 96),Z5176,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2361 48),Z5992,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u118 Z3189 118),Z6894,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3456,Z7085,(R u65 Z126 65)⟩,⟨Z1031,Z4725,Z1031,Z1031⟩,⟨Z1875,Z5370,Z1875,Z1875⟩,⟨(R u113 Z2603 113),(R Z6210 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z308,Z3672,(R Z7265 u74 74),Z308⟩,⟨(R u89 Z1281 89),Z4911,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2067 112),Z5646,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u118 Z2878 118),Z6544,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z569,Z3867,Z7543,Z569⟩,⟨(R u13 Z1482 13),Z5077,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨(R u48 Z2248 48),Z5827,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3054,(R Z6757 u74 74),Z3054,Z3054⟩⟩,⟨⟨Z883,Z4241,Z883,Z883⟩,⟨(R u96 Z1646 96),Z5217,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2403 48),(R Z6036 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6919 u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z179,Z3510,Z7134,Z179⟩,⟨(R (R Z1117 u21 21) u54 54),Z4749,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5408,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2663,(R Z6254 u75 75),Z2663,Z2663⟩⟩,⟨⟨Z343,Z3758,(R Z7312 u75 75),Z343⟩,⟨Z1327,Z4934,Z1327,Z1327⟩,⟨Z2130,Z5706,Z2130,Z2130⟩,⟨Z2962,Z6622,Z2962,Z2962⟩⟩,⟨⟨(R u13 Z632 13),Z3902,Z7596,(R u13 Z632 13)⟩,⟨(R u32 Z1533 32),Z5124,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2286 112),Z5859,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3105,Z6803,Z3105,Z3105⟩⟩,⟨⟨(R Z931 u81 81),Z4441,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1712,Z5262,Z1712,Z1712⟩,⟨(R u112 Z2436 112),Z6092,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3325,Z6961,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),Z3575,Z7171,(R u13 (R u1 Z199 1) 13)⟩,⟨(R u118 Z1139 118),Z4778,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1967 118),Z5547,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u49 Z2698 49),Z6352,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z375,Z3800,(R Z7359 u75 75),Z375⟩,⟨Z1380,Z5016,Z1380,Z1380⟩,⟨Z2162,Z5741,Z2162,Z2162⟩,⟨Z2997,Z6668,Z2997,Z2997⟩⟩,⟨⟨Z697,Z4097,Z7742,Z697⟩,⟨(R u32 Z1576 32),Z5147,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2332,(R Z5891 u75 75),Z2332,Z2332⟩,⟨Z3138,Z6862,Z3138,Z3138⟩⟩,⟨⟨Z980,Z4536,Z980,Z980⟩,⟨Z1761,Z5291,Z1761,Z1761⟩,⟨(R u112 Z2474 112),Z6119,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3384,Z7014,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,(R Z7051 u74 74),(R u65 Z27 65)⟩,⟨Z1016,Z4676,Z1016,Z1016⟩,⟨Z1858,Z5337,Z1858,Z1858⟩,⟨(R u113 Z2518 113),(R Z6182 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z289,Z3645,(R Z7219 u74 74),Z289⟩,⟨(R u32 Z1219 32),Z4867,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2035 48),Z5610,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u55 Z2797 55),Z6426,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3854,Z7495,(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1440 96),Z5062,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2208,Z5782,Z2208,Z2208⟩,⟨Z3041,Z6738,Z3041,Z3041⟩⟩,⟨⟨(R Z775 u75 75),Z4205,Z7817,(R Z775 u75 75)⟩,⟨(R u32 Z1632 32),Z5184,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2375 112),Z6000,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u55 Z3222 55),Z6900,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩⟩,⟨⟨⟨Z159,Z3488,Z7092,Z159⟩,⟨Z1038,Z4734,Z1038,Z1038⟩,⟨Z1886,Z5378,Z1886,Z1886⟩,⟨Z2628,(R Z6222 u74 74),Z2628,Z2628⟩⟩,⟨⟨Z316,Z3697,(R Z7271 u74 74),Z316⟩,⟨(R u89 Z1287 89),Z4916,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u112 Z2074 112),Z5668,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2924 113),Z6557,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z591,Z3871,Z7549,Z591⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5095,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u48 Z2255 48),Z5832,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3078,(R Z6763 u74 74),Z3078,Z3078⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4289,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1650 96),Z5230,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2407 48),Z6048,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6926 u75 75),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z183,Z3528,Z7146,Z183⟩,⟨(R u85 Z1122 85),Z4758,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1948 u54 54),Z5414,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2671,(R Z6268 u75 75),Z2671,Z2671⟩⟩,⟨⟨(R Z347 u69 69),Z3762,(R Z7318 u75 75),(R Z347 u69 69)⟩,⟨(R u89 Z1335 89),Z4942,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2135,Z5714,Z2135,Z2135⟩,⟨Z2975,Z6629,Z2975,Z2975⟩⟩,⟨⟨(R u13 (R Z639 u9 9) 13),Z3981,Z7610,(R u13 (R Z639 u9 9) 13)⟩,⟨(R u96 Z1547 96),Z5129,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u13 Z2302 13),Z5863,(R u13 Z2302 13),(R u13 Z2302 13)⟩,⟨Z3113,Z6810,Z3113,Z3113⟩⟩,⟨⟨Z936,Z4461,Z936,Z936⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5266,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2458 48),Z6096,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3331,Z6968,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z212 1) 13),Z3613,(R (R Z7178 u74 74) u75 75),(R u13 (R u1 Z212 1) 13)⟩,⟨(R Z1169 u21 21),Z4812,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1977,Z5561,Z1977,Z1977⟩,⟨(R u118 Z2775 118),Z6374,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z380,Z3823,(R Z7371 u75 75),Z380⟩,⟨(R u89 Z1390 89),Z5024,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2170,Z5745,Z2170,Z2170⟩,⟨Z3006,Z6706,Z3006,Z3006⟩⟩,⟨⟨(R Z721 u77 77),Z4121,Z7748,(R Z721 u77 77)⟩,⟨(R u32 Z1580 32),Z5152,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2342,Z5954,Z2342,Z2342⟩,⟨(R Z3153 u117 117),Z6868,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z985 u81 81),Z4569,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u51 51),Z5297,(R (R u35 (R Z1786 u33 33) 35) u51 51),(R (R u35 (R Z1786 u33 33) 35) u51 51)⟩,⟨(R u112 Z2478 112),Z6138,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3394,Z7020,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3441,(R Z7058 u75 75),(R u65 Z64 65)⟩,⟨Z1021,Z4693,Z1021,Z1021⟩,⟨(R Z1866 u99 99),Z5345,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u113 Z2551 113),(R Z6196 u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z296 u69 69),Z3654,(R Z7225 u74 74),(R Z296 u69 69)⟩,⟨(R u96 Z1235 96),Z4880,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2045 48),Z5632,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u55 Z2807 55),Z6444,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z522,Z3858,Z7523,Z522⟩,⟨(R u96 Z1450 96),Z5066,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2236 u99 99),Z5788,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3045,Z6745,Z3045,Z3045⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4217,Z7832,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1637 32),Z5189,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2385 112),Z6018,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3234,(R Z6907 u74 74),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3496,Z7099,(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1070 85),Z4741,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1893 u33 33),Z5393,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2648,(R Z6228 u74 74),Z2648,Z2648⟩⟩,⟨⟨(R Z323 u3 3),Z3704,(R Z7280 u74 74),(R Z323 u3 3)⟩,⟨(R u89 Z1296 89),Z4924,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5684,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u113 Z2933 113),Z6566,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z3876,Z7555,(R (R Z614 u74 74) u75 75)⟩,⟨Z1519,Z5104,Z1519,Z1519⟩,⟨(R u112 Z2269 112),Z5842,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3087,(R Z6776 u75 75),Z3087,Z3087⟩⟩,⟨⟨Z921,Z4341,Z921,Z921⟩,⟨(R u96 Z1654 96),Z5242,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2428 112),Z6073,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3317,Z6946,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z187,Z3534,Z7152,Z187⟩,⟨(R u85 Z1127 85),Z4768,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1954,Z5505,Z1954,Z1954⟩,⟨Z2675,(R Z6284 u75 75),Z2675,Z2675⟩⟩,⟨⟨(R Z352 u69 69),Z3767,(R Z7325 u75 75),(R Z352 u69 69)⟩,⟨(R u89 Z1342 89),Z4988,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2141,Z5730,Z2141,Z2141⟩,⟨Z2987,Z6642,Z2987,Z2987⟩⟩,⟨⟨Z671,Z4021,Z7616,Z671⟩,⟨(R u96 Z1557 96),Z5138,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2312,Z5868,Z2312,Z2312⟩,⟨Z3120,Z6840,Z3120,Z3120⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4489,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1752,Z5274,Z1752,Z1752⟩,⟨(R u48 Z2465 48),(R Z6104 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3339,Z6994,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z256,Z3617,(R (R Z7185 u74 74) u75 75),Z256⟩,⟨(R u85 Z1186 85),Z4828,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u55 (R u35 Z1994 35) 55),Z5565,(R u55 (R u35 Z1994 35) 55),(R u55 (R u35 Z1994 35) 55)⟩,⟨(R u118 Z2779 118),Z6390,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z391,Z3827,(R Z7377 u75 75),Z391⟩,⟨(R Z1411 u75 75),Z5039,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2184 u74 74),Z5752,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6714 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u13 Z736 13),Z4149,Z7756,(R u13 Z736 13)⟩,⟨(R u96 Z1600 96),Z5159,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2346 u77 77),(R Z5962 u74 74),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3158,Z6882,Z3158,Z3158⟩⟩,⟨⟨Z990,Z4621,Z990,Z990⟩,⟨(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),Z5304,(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2482 112),Z6146,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3412,Z7026,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3447,(R Z7065 u75 75),(R u65 Z71 65)⟩,⟨Z1027,Z4713,Z1027,Z1027⟩,⟨Z1870,Z5362,Z1870,Z1870⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6205 u74 74),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z300,Z3663,(R Z7251 u74 74),Z300⟩,⟨(R u96 Z1242 96),Z4904,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2058 112),Z5637,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u55 (R Z2813 u51 51) 55),Z6538,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3862,Z7529,(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1457 96),Z5070,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2240 u75 75) u99 99),Z5823,(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,⟨Z3049,(R Z6750 u74 74),Z3049,Z3049⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4229,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1642 32),Z5198,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2389 112),Z6028,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3260,(R Z6914 u74 74),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z175,Z3503,Z7106,Z175⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4745,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1899,Z5404,Z1899,Z1899⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6239 u75 75),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z333,Z3715,(R Z7291 u74 74),Z333⟩,⟨(R u89 (R Z1304 u81 81) 89),Z4930,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2110,Z5694,Z2110,Z2110⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6606,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R u13 Z621 13),Z3880,Z7566,(R u13 Z621 13)⟩,⟨(R u32 Z1523 32),Z5116,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2279 112),Z5854,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3100,Z6796,Z3100,Z3100⟩⟩,⟨⟨Z926,Z4397,Z926,Z926⟩,⟨(R u96 Z1658 96),Z5258,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2432 112),Z6078,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3321,Z6953,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z191,Z3542,Z7160,Z191⟩,⟨(R u118 (R u85 Z1131 85) 118),Z4774,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u118 Z1958 118),Z5526,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2679,(R Z6292 u75 75),Z2679,Z2679⟩⟩,⟨⟨Z365,Z3774,(R Z7331 u75 75),Z365⟩,⟨Z1370,Z5002,Z1370,Z1370⟩,⟨Z2146,Z5734,Z2146,Z2146⟩,⟨Z2993,Z6650,Z2993,Z2993⟩⟩,⟨⟨(R u13 Z679 13),Z4053,Z7630,(R u13 Z679 13)⟩,⟨(R u96 Z1561 96),Z5143,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2316,Z5872,Z2316,Z2316⟩,⟨(R Z3130 u57 57),Z6856,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z969,Z4509,Z969,Z969⟩,⟨Z1756,Z5287,Z1756,Z1756⟩,⟨(R u48 Z2469 48),Z6114,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3357,Z7000,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z267,Z3632,(R Z7205 u74 74),Z267⟩,⟨(R u32 Z1203 32),Z4848,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2018,Z5576,Z2018,Z2018⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6398,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z405,Z3831,(R Z7385 u75 75),Z405⟩,⟨(R u32 Z1419 32),Z5053,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2188 u74 74),Z5766,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3028,Z6723,Z3028,Z3028⟩⟩,⟨⟨(R u13 Z740 13),Z4169,Z7797,(R u13 Z740 13)⟩,⟨(R u96 Z1604 96),Z5172,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2351 48),Z5974,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3180 u54 54),Z6887,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z999,Z4633,Z999,Z999⟩,⟨(R u35 Z1821 35),Z5309,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u112 Z2487 112),Z6162,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3418,(R (R Z7037 u74 74) u75 75),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3430,(R Z7046 u74 74),(R u65 Z21 65)⟩,⟨Z1012,Z4665,Z1012,Z1012⟩,⟨Z1844,Z5334,Z1844,Z1844⟩,⟨(R u113 Z2509 113),(R (R Z6172 u74 74) u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z285,Z3641,(R Z7213 u74 74),Z285⟩,⟨(R u32 Z1215 32),Z4861,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2028 u99 99) u119 119),Z5591,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨(R u55 Z2791 55),Z6420,(R u55 Z2791 55),(R u55 Z2791 55)⟩⟩,⟨⟨Z478,Z3849,Z7491,Z478⟩,⟨(R u32 Z1430 32),Z5059,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u35 Z2203 35),Z5777,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z3034,(R Z6731 u74 74),Z3034,Z3034⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z4189,Z7807,(R (R Z772 u75 75) u77 77)⟩,⟨(R u32 Z1627 32),Z5177,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2362 48),Z5997,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u118 Z3201 118),Z6895,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),Z3460,Z7087,(R (R Z139 u75 75) u99 99)⟩,⟨Z1035,Z4729,Z1035,Z1035⟩,⟨Z1879,Z5374,Z1879,Z1879⟩,⟨(R u113 Z2605 113),(R Z6211 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z309,Z3675,(R Z7266 u74 74),Z309⟩,⟨(R u89 Z1283 89),Z4912,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u112 Z2070 112),Z5649,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u118 Z2879 118),Z6545,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z573,Z3868,Z7544,Z573⟩,⟨(R (R Z1488 u21 21) u25 25),Z5078,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u48 Z2249 48),Z5828,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3074,(R Z6758 u74 74),Z3074,Z3074⟩⟩,⟨⟨Z894,Z4245,Z894,Z894⟩,⟨(R u96 Z1647 96),Z5224,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2404 48),(R Z6038 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6922 u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z180,Z3512,Z7135,Z180⟩,⟨(R (R Z1119 u21 21) u54 54),Z4751,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1924,Z5409,Z1924,Z1924⟩,⟨Z2664,(R Z6262 u75 75),Z2664,Z2664⟩⟩,⟨⟨Z344,Z3759,(R Z7313 u75 75),Z344⟩,⟨(R Z1328 u25 25),Z4935,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2131,Z5707,Z2131,Z2131⟩,⟨Z2965,Z6624,Z2965,Z2965⟩⟩,⟨⟨(R u13 Z633 13),Z3906,Z7605,(R u13 Z633 13)⟩,⟨(R u32 Z1534 32),Z5125,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2287 112),Z5860,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3107,Z6804,Z3107,Z3107⟩⟩,⟨⟨(R Z932 u81 81),Z4445,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1723,Z5263,Z1723,Z1723⟩,⟨(R u112 Z2437 112),Z6093,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3326,Z6963,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3577,Z7172,(R u1 Z201 1)⟩,⟨(R u118 Z1140 118),Z4779,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1968,Z5548,Z1968,Z1968⟩,⟨(R u118 Z2771 118),Z6362,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z377,Z3820,(R Z7360 u75 75),Z377⟩,⟨(R Z1381 u25 25),Z5018,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2164,Z5742,Z2164,Z2164⟩,⟨Z2998,Z6672,Z2998,Z2998⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4101,Z7745,(R (R Z718 u74 74) u77 77)⟩,⟨(R u32 Z1577 32),Z5148,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2333,Z5943,Z2333,Z2333⟩,⟨Z3141,Z6863,Z3141,Z3141⟩⟩,⟨⟨Z982,Z4537,Z982,Z982⟩,⟨Z1762,Z5292,Z1762,Z1762⟩,⟨(R u112 Z2475 112),Z6120,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3385,Z7015,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3436,(R Z7052 u74 74),(R u65 Z32 65)⟩,⟨Z1017,Z4677,Z1017,Z1017⟩,⟨Z1860,Z5338,Z1860,Z1860⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R Z6184 u74 74),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩⟩,⟨⟨Z293,Z3647,(R Z7220 u74 74),Z293⟩,⟨(R u32 Z1221 32),Z4877,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),Z5618,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u55 Z2801 55),Z6428,(R u55 Z2801 55),(R u55 Z2801 55)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3855,Z7498,(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1444 96),Z5063,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u35 Z2209 35),Z5784,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3042,Z6740,Z3042,Z3042⟩⟩,⟨⟨Z777,Z4209,Z7820,Z777⟩,⟨(R u32 Z1633 32),Z5185,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2376 112),Z6002,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u55 Z3225 55),(R (R Z6901 u74 74) u75 75),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩⟩,⟨⟨⟨Z160,Z3489,Z7093,Z160⟩,⟨Z1039,Z4735,Z1039,Z1039⟩,⟨Z1887,Z5379,Z1887,Z1887⟩,⟨Z2645,(R Z6224 u74 74),Z2645,Z2645⟩⟩,⟨⟨Z320,Z3699,(R Z7272 u74 74),Z320⟩,⟨(R u89 Z1290 89),Z4920,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨(R u112 Z2076 112),Z5669,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2927 113),Z6560,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z611,Z3873,Z7550,Z611⟩,⟨(R u89 Z1505 89),Z5097,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2259 48),Z5834,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3080,(R Z6765 u75 75),Z3080,Z3080⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4293,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1651 96),Z5236,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2408 48),Z6050,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6929 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z184,Z3530,Z7149,Z184⟩,⟨(R u85 Z1124 85),Z4761,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1950 u54 54),Z5416,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2672,(R Z6270 u75 75),Z2672,Z2672⟩⟩,⟨⟨(R Z348 u69 69),Z3763,(R Z7319 u75 75),(R Z348 u69 69)⟩,⟨(R u89 Z1337 89),Z4969,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2136,Z5720,Z2136,Z2136⟩,⟨Z2979,Z6630,Z2979,Z2979⟩⟩,⟨⟨(R u13 (R Z640 u9 9) 13),Z3984,Z7611,(R u13 (R Z640 u9 9) 13)⟩,⟨(R u96 Z1548 96),Z5132,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u13 Z2305 13),Z5864,(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨Z3114,Z6811,Z3114,Z3114⟩⟩,⟨⟨Z941,Z4465,Z941,Z941⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5267,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2461 48),Z6098,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3333,Z6969,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z247,Z3614,(R (R Z7180 u74 74) u75 75),Z247⟩,⟨(R u85 Z1175 85),Z4816,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u55 (R u35 Z1989 35) 55),Z5562,(R u55 (R u35 Z1989 35) 55),(R u55 (R u35 Z1989 35) 55)⟩,⟨(R u118 Z2776 118),Z6376,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z383,Z3824,(R Z7374 u75 75),Z383⟩,⟨(R u89 Z1397 89),Z5029,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2176,Z5746,Z2176,Z2176⟩,⟨Z3009,Z6708,Z3009,Z3009⟩⟩,⟨⟨(R Z723 u74 74),Z4124,Z7751,(R Z723 u74 74)⟩,⟨(R u32 Z1581 32),Z5154,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2343 u77 77),Z5956,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨(R Z3155 u117 117),Z6871,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z986 u81 81),Z4572,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u35 (R (R Z1787 u3 3) u33 33) 35),Z5298,(R u35 (R (R Z1787 u3 3) u33 33) 35),(R u35 (R (R Z1787 u3 3) u33 33) 35)⟩,⟨(R u112 Z2479 112),Z6140,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3395,Z7021,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3443,(R Z7060 u75 75),(R u65 Z65 65)⟩,⟨Z1022,Z4697,Z1022,Z1022⟩,⟨(R Z1867 u99 99),Z5353,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u113 Z2552 113),(R Z6201 u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z297 u69 69),Z3656,(R Z7226 u74 74),(R Z297 u69 69)⟩,⟨(R u96 Z1236 96),Z4889,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2047 48),Z5634,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u55 (R Z2809 u51 51) 55),Z6446,(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩⟩,⟨⟨Z531,Z3859,Z7524,Z531⟩,⟨(R u96 Z1451 96),Z5067,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2237 u75 75) u99 99),Z5813,(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,⟨Z3046,Z6746,Z3046,Z3046⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4221,Z7840,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1638 32),Z5190,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2386 112),Z6020,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3250,(R Z6909 u74 74),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z172,Z3498,Z7100,Z172⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4742,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1894 u33 33),Z5394,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6230 u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R Z326 u3 3),Z3706,(R Z7281 u74 74),(R Z326 u3 3)⟩,⟨(R u89 Z1299 89),Z4926,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5687,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6568,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R Z616 u75 75),Z3877,Z7556,(R Z616 u75 75)⟩,⟨(R u32 Z1520 32),Z5105,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2273 112),Z5849,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3093,(R Z6777 u75 75),Z3093,Z3093⟩⟩,⟨⟨Z922,Z4345,Z922,Z922⟩,⟨(R u96 Z1655 96),Z5247,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2429 112),Z6074,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3318,Z6949,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z188,Z3536,Z7155,Z188⟩,⟨(R u118 (R u85 Z1128 85) 118),Z4769,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1955,Z5508,Z1955,Z1955⟩,⟨Z2676,(R Z6286 u75 75),Z2676,Z2676⟩⟩,⟨⟨Z353,Z3769,(R Z7326 u75 75),Z353⟩,⟨Z1348,Z4989,Z1348,Z1348⟩,⟨Z2142,Z5731,Z2142,Z2142⟩,⟨Z2988,Z6644,Z2988,Z2988⟩⟩,⟨⟨(R u13 Z676 13),Z4029,Z7617,(R u13 Z676 13)⟩,⟨(R u96 Z1558 96),Z5139,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u13 Z2313 13),Z5869,(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨Z3121,Z6841,Z3121,Z3121⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4493,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1753,Z5276,Z1753,Z1753⟩,⟨(R u48 Z2466 48),(R Z6106 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3341,Z6995,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z261,Z3618,(R (R Z7186 u74 74) u75 75),Z261⟩,⟨(R u85 Z1188 85),Z4831,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u55 (R u35 Z1996 35) 55),Z5572,(R u55 (R u35 Z1996 35) 55),(R u55 (R u35 Z1996 35) 55)⟩,⟨(R u118 Z2780 118),Z6392,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z400,Z3828,(R Z7380 u75 75),Z400⟩,⟨Z1413,Z5040,Z1413,Z1413⟩,⟨(R Z2185 u74 74),Z5760,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6715 u75 75),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u13 Z737 13),Z4156,Z7758,(R u13 Z737 13)⟩,⟨(R u96 Z1601 96),Z5160,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2347 u77 77),(R Z5964 u74 74),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3164,Z6883,Z3164,Z3164⟩⟩,⟨⟨Z991,Z4625,Z991,Z991⟩,⟨Z1818,Z5305,Z1818,Z1818⟩,⟨(R u112 Z2483 112),Z6148,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3413,Z7034,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3452,(R Z7066 u75 75),(R Z87 u74 74)⟩,⟨Z1028,Z4717,Z1028,Z1028⟩,⟨Z1871,Z5363,Z1871,Z1871⟩,⟨(R u113 Z2556 113),(R Z6206 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z302,Z3665,(R Z7254 u74 74),Z302⟩,⟨(R u96 Z1244 96),Z4905,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2061 112),Z5638,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2840,Z6539,Z2840,Z2840⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3863,Z7530,(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),Z5071,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2241 u75 75) u99 99),Z5824,(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,⟨Z3050,(R Z6751 u74 74),Z3050,Z3050⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4233,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1643 96),Z5203,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2390 112),Z6030,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R Z3261 u119 119),(R Z6915 u74 74),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨Z176,Z3505,Z7129,Z176⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4746,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1919 u69 69),Z5405,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2659,(R Z6240 u75 75),Z2659,Z2659⟩⟩,⟨⟨Z334,Z3733,(R Z7292 u74 74),Z334⟩,⟨(R u89 (R Z1305 u81 81) 89),Z4931,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2113,Z5697,Z2113,Z2113⟩,⟨Z2946,Z6608,Z2946,Z2946⟩⟩,⟨⟨(R u13 Z622 13),Z3881,Z7589,(R u13 Z622 13)⟩,⟨(R u32 Z1530 32),Z5117,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2280 112),Z5855,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3101,Z6798,Z3101,Z3101⟩⟩,⟨⟨Z927,Z4401,Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5259,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2433 112),Z6080,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3322,Z6956,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z192,Z3564,Z7161,Z192⟩,⟨Z1133,Z4775,Z1133,Z1133⟩,⟨Z1959,Z5529,Z1959,Z1959⟩,⟨Z2680,Z6349,Z2680,Z2680⟩⟩,⟨⟨Z366,Z3793,(R Z7354 u75 75),Z366⟩,⟨Z1377,Z5007,Z1377,Z1377⟩,⟨Z2150,Z5737,Z2150,Z2150⟩,⟨Z2994,Z6652,Z2994,Z2994⟩⟩,⟨⟨(R u13 Z680 13),Z4085,Z7631,(R u13 Z680 13)⟩,⟨(R u32 Z1573 32),Z5144,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2326,Z5875,Z2326,Z2326⟩,⟨(R Z3131 u57 57),Z6857,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z971,Z4512,Z971,Z971⟩,⟨Z1757,Z5288,Z1757,Z1757⟩,⟨(R u48 Z2471 48),Z6115,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3359,Z7009,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3633,(R Z7207 u74 74),(R Z268 u2 2)⟩,⟨(R u32 Z1206 32),Z4849,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2024 u99 99) u119 119),Z5581,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6400,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3832,(R Z7386 u75 75),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u32 Z1420 32),Z5055,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2189,Z5767,Z2189,Z2189⟩,⟨Z3029,Z6724,Z3029,Z3029⟩⟩,⟨⟨Z741,Z4172,Z7800,Z741⟩,⟨(R u96 Z1605 96),Z5173,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2352 48),Z5978,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3181,Z6888,Z3181,Z3181⟩⟩,⟨⟨Z1001,Z4645,Z1001,Z1001⟩,⟨(R u35 Z1822 35),Z5312,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u49 Z2501 49),Z6164,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3420,(R Z7039 u74 74),Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43257 ok43257)
