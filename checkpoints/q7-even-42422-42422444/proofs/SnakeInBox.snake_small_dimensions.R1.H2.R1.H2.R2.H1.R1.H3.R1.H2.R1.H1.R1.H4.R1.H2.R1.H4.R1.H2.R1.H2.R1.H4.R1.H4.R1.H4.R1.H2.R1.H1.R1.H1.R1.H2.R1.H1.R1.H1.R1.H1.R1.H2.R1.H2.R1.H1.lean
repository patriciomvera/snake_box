import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s32594 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506487) (lf 1125984577426128922) (lf 286725)) (node (lf 8560118009301034107016) (lf 7822203197156533583896) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729259986953) (lf 9372080992216517935150) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638012073) (lf 141303216980076) (lf 15638012073) (lf 15638012073))) (node (node (lf 9961593105864873607183) (lf 3211625) (lf 130855172161606) (lf 9961593105864873607183)) (node (lf 31339638579237) (lf 9150296715071022415900) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965261) (lf 8855392030659290234956) (lf 7583965261) (lf 7583965261)) (node (lf 69827109511255) (lf 1098953083654275080) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12416393367) (lf 810734797835231262) (lf 12416393367) (lf 12416393367)) (node (lf 3825639449) (lf 7379508364282998194206) (lf 3825639449) (lf 3825639449)) (node (lf 122609976533143) (lf 141296640294924) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153060609606779068) (lf 8781596011980690964492) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8191210140627843072142) (lf 6862900443329807499280) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228309023) (lf 8043618178033072422952) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 11140382753) (lf 14832738461) (lf 14832738461)) (node (lf 3162391) (lf 97866601611286) (lf 3162391) (lf 3162391)))) (node (node (node (lf 40134926016521) (lf 3293509) (lf 891802890871013412) (lf 40134926016521)) (node (lf 11142328850567662002214) (lf 7896026202248525037592) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6107553869) (lf 8043618185729653817398) (lf 6107553869) (lf 6107553869)) (node (lf 69826572574767) (lf 7305541231908302716936) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 26939175854089) (lf 3506545) (lf 16375513196) (lf 26939175854089)) (node (lf 134702322573477) (lf 8043591149838238384156) (lf 134702322573477) (lf 134702322573477)) (node (lf 185823505580115) (lf 9372081009808703979598) (lf 185823505580115) (lf 185823505580115)) (node (lf 139654554370230) (lf 7305586270103599759372) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 102815008792731) (lf 927837185984806947) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 9150422816960100646942) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 141296774512654) (lf 8120901657) (lf 8120901657)) (node (lf 9445881521099733975230) (lf 9002704740385986658318) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 29139809902597) (lf 6420169582758764707864) (lf 29139809902597) (lf 29139809902597)) (node (lf 516157) (lf 8855419032465845207080) (lf 516157) (lf 516157)) (node (lf 14967038159) (lf 2105412) (lf 14967038159) (lf 14967038159)) (node (lf 3293467) (lf 1071939182068793366) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1171597) (lf 3342667) (lf 130853024677926) (lf 1171597)) (node (lf 1450033) (lf 9298059816646293913624) (lf 1450033) (lf 1450033)) (node (lf 120960239378572) (lf 8043681238323460374586) (lf 120960239378572) (lf 120960239378572)) (node (lf 62129856946281) (lf 9076473698983914684424) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295670937) (lf 3506553) (lf 8560181060790966075442) (lf 14295670937)) (node (lf 65424633258007) (lf 9150485866255372320796) (lf 65424633258007) (lf 65424633258007)) (node (lf 134705007206611) (lf 17247862817) (lf 134705007206611) (lf 134705007206611)) (node (lf 9445854496202495295672) (lf 7748380185467472363532) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85837127663781805736280076) (lf 963880277192015907) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1126004373065261234) (lf 8043744273325080887326) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8255135827) (lf 1157552657650221078) (lf 8255135827) (lf 8255135827)) (node (lf 3227907) (lf 137448483930126) (lf 3227907) (lf 3227907))) (node (node (lf 1324087980348203042) (lf 7600770210677578252312) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 2105533) (lf 7600977387255553949740) (lf 2105533) (lf 2105533)) (node (lf 1827037) (lf 17248977012) (lf 1827037) (lf 1827037)) (node (lf 3162407) (lf 91269800181786) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13758505101) (lf 3359067) (lf 11946262578) (lf 13758505101)) (node (lf 16174686381) (lf 9372026936926361485336) (lf 16174686381) (lf 16174686381)) (node (lf 131405666967751) (lf 7600977402648716738632) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727329169461) (lf 9127362568) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1252047979033116695) (lf 3359103) (lf 1099009158747635780) (lf 1252047979033116695)) (node (lf 135801968418983) (lf 6715371534432717832222) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 1157559253780561928) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144052860663316666) (lf 8560090967907697573900) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 34636696838159) (lf 1144046255204073507) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685107373) (lf 7600869298665473605672) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 1157555956453589018) (lf 6241869909) (lf 6241869909)) (node (lf 3211529) (lf 945833994321805326) (lf 3211529) (lf 3211529))) (node (node (lf 97318121824421) (lf 7895963151853741735960) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630279) (lf 8043618181331607306286) (lf 1630279) (lf 1630279)) (node (lf 2007273) (lf 141303216980036) (lf 2007273) (lf 2007273)) (node (lf 3359023) (lf 801725400631099418) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 4630585349) (lf 3350935) (lf 747687705345048612) (lf 4630585349)) (node (lf 59927477723149) (lf 9150368770466037219352) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107132035271) (lf 7527172400960118521908) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835670185) (lf 141304022384748) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13892722831) (lf 3178861) (lf 127557442535506) (lf 13892722831)) (node (lf 64325524299813) (lf 6862945485923151052828) (lf 64325524299813) (lf 64325524299813)) (node (lf 7583965201) (lf 8855419052257054507084) (lf 7583965201) (lf 7583965201)) (node (lf 1684415537923154006) (lf 5534662810227242549260) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 7969822190145161576584) (lf 927828389891694622) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8120639513) (lf 7527091324072197799966) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571222) (lf 1157562552583929868) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975227999) (lf 9076897039547911536652) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 270361) (lf 6715398548333900709904) (lf 270361) (lf 270361)) (node (lf 8523341855) (lf 7896107275837910876200) (lf 8523341855) (lf 8523341855)) (node (lf 6376087631) (lf 1157552658723962918) (lf 6376087631) (lf 6376087631)) (node (lf 3293463) (lf 127553416003606) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9740205152083120300036) (lf 3227975) (lf 1107975676206022692) (lf 9740205152083120300036)) (node (lf 97318524477583) (lf 9371765728147973521432) (lf 97318524477583) (lf 97318524477583)) (node (lf 22146662478) (lf 8043681236124437119030) (lf 22146662478) (lf 22146662478)) (node (lf 1648379043718479918) (lf 6124958618387998687240) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 82209907429036952849072136) (lf 3162487) (lf 135255903092846) (lf 82209907429036952849072136)) (node (lf 12685058213) (lf 9371765730346996776988) (lf 12685058213) (lf 12685058213)) (node (lf 14363033811) (lf 9298239994716249522262) (lf 14363033811) (lf 14363033811)) (node (lf 66528440393785) (lf 84671790792716) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 120409073885339) (lf 1144009971319816227) (lf 120409073885339) (lf 120409073885339)) (node (lf 67624193450011) (lf 7600959365160463040542) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384921) (lf 1107974028549603342) (lf 14564384921) (lf 14564384921)) (node (lf 1056895) (lf 9076536752677232869390) (lf 1056895) (lf 1056895))) (node (node (lf 10773132750418740527108) (lf 7895909108658213191704) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 499769) (lf 9372080988917983051816) (lf 499769) (lf 499769)) (node (lf 14966972575) (lf 14093533217) (lf 14966972575) (lf 14966972575)) (node (lf 3440925) (lf 8781541974282720559126) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1155085) (lf 3162451) (lf 801731997700866086) (lf 1155085)) (node (lf 3288703017) (lf 7822347312344609701912) (lf 3288703017) (lf 3288703017)) (node (lf 7449747535) (lf 9298077849736501100602) (lf 7449747535) (lf 7449747535)) (node (lf 111225898279995991730552880) (lf 6125057697579801018376) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 116560313417880) (lf 3219847) (lf 9224263847445717893170) (lf 116560313417880)) (node (lf 93694038668630720082395158) (lf 8043708243428550230044) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443482325) (lf 725157614459142152) (lf 16443482325) (lf 16443482325)) (node (lf 68727731871803) (lf 97865930522636) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14832345243) (lf 1080976068271767587) (lf 14832345243) (lf 14832345243)) (node (lf 1548349) (lf 9371927861033094037534) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961242) (lf 1098966829831716886) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293443) (lf 8781451897892126474254) (lf 3293443) (lf 3293443))) (node (node (lf 12215189671) (lf 8855148807692109463576) (lf 12215189671) (lf 12215189671)) (node (lf 1450145) (lf 9298077842039919706156) (lf 1450145) (lf 1450145)) (node (lf 1826977) (lf 16778535034) (lf 1826977) (lf 1826977)) (node (lf 3309863) (lf 9002758790178584969242) (lf 3309863) (lf 3309863)))) (node (node (node (lf 95118293082253) (lf 3440993) (lf 137450899849266) (lf 95118293082253)) (node (lf 1466419) (lf 6346391615862070296604) (lf 1466419) (lf 1466419)) (node (lf 131405532684431) (lf 9371864833728054919240) (lf 131405532684431) (lf 131405532684431)) (node (lf 1675407238955171892) (lf 9127690248) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 118209782210711) (lf 3473791) (lf 1126035154961088580) (lf 118209782210711)) (node (lf 135801968320663) (lf 7822176178857304195102) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415315) (lf 1157507577001721868) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732084845) (lf 1044912086343778316) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86441664234464075638292494) (lf 5756068777307456864272) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12685058205) (lf 9371756729744811786280) (lf 12685058205) (lf 12685058205)) (node (lf 8389369941) (lf 11007172644) (lf 8389369941) (lf 8389369941)) (node (lf 3244301) (lf 8781695092272004923406) (lf 3244301) (lf 3244301))) (node (node (lf 97318121824393) (lf 9297915701458217795608) (lf 97318121824393) (lf 97318121824393)) (node (lf 179225630408775) (lf 9371783754641110941742) (lf 179225630408775) (lf 179225630408775)) (node (lf 1908841) (lf 1044943976006484038) (lf 1908841) (lf 1908841)) (node (lf 3195187) (lf 84669643653146) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 9592613182895642705925) (lf 3473729) (lf 115459727441956) (lf 9592613182895642705925)) (node (lf 103915460010125) (lf 7379508360984463310872) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595147913) (lf 8855337974269622157364) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722466349) (lf 1157560360539963508) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13892837519) (lf 3244399) (lf 135254024044626) (lf 13892837519)) (node (lf 11363716799950966136868) (lf 6862963500321660567580) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027448465) (lf 9372026965513663807564) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672215) (lf 7305550241306580729868) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 50031738724379) (lf 1144001175226703902) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622839) (lf 9371765731446508404766) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 17248141326) (lf 1777753) (lf 1777753)) (node (lf 115457138711704186097745982) (lf 8559964868217642598414) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1319065) (lf 8043618164838932889616) (lf 1319065) (lf 1319065)) (node (lf 17114325179) (lf 8855355982071061905448) (lf 17114325179) (lf 17114325179)) (node (lf 6376054815) (lf 1125991177113255974) (lf 6376054815) (lf 6376054815)) (node (lf 3424537) (lf 135249997512726) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110511187435657) (lf 3424585) (lf 9224317882944665042980) (lf 110511187435657)) (node (lf 131404458746023) (lf 8043618169236979400728) (lf 131404458746023) (lf 131404458746023)) (node (lf 5167947789) (lf 9371873831031705026614) (lf 5167947789) (lf 5167947789)) (node (lf 132507191861423) (lf 8559928836122088685576) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 97316510998665) (lf 3277175) (lf 137455463252086) (lf 97316510998665)) (node (lf 1499191) (lf 7896044218846057807900) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 9372026973210245202010) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445950812216) (lf 90169349013516) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698373275) (lf 1116991671687872547) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550665754) (lf 9150485867354883948574) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885001) (lf 1157515274254319638) (lf 16711885001) (lf 16711885001)) (node (lf 2105599) (lf 9530015758) (lf 2105599) (lf 2105599))) (node (node (lf 12148121765) (lf 6198817661073102192664) (lf 12148121765) (lf 12148121765)) (node (lf 1564861) (lf 9371765739143089799212) (lf 1564861) (lf 1564861)) (node (lf 1056863) (lf 15570575464) (lf 1056863) (lf 1056863)) (node (lf 3408159) (lf 9076743922658138800150) (lf 3408159) (lf 3408159)))) (node (node (node (lf 42334217707533) (lf 3293523) (lf 945847188461338662) (lf 42334217707533)) (node (lf 7583703081) (lf 9150512885654113337368) (lf 7583703081) (lf 7583703081)) (node (lf 5302181903) (lf 8043735281518988918842) (lf 5302181903) (lf 5302181903)) (node (lf 1153054011731804336) (lf 8781388844198808289288) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 30238650343447) (lf 3342715) (lf 9076870038840868192306) (lf 30238650343447)) (node (lf 101717107957911) (lf 9150566931048665137180) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 88519813398536) (lf 48934106488855) (lf 48934106488855)) (node (lf 1702428837122097210) (lf 127552744914956) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 8117414157133615939724) (lf 1144027563506122787) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8389107771) (lf 7600833269868454576168) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855771) (lf 1157562553255018518) (lf 138003407855771) (lf 138003407855771)) (node (lf 3391749) (lf 1071934784022282254) (lf 3391749) (lf 3391749))) (node (node (lf 57727112241189) (lf 6420223625954293252120) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 9371873825534146887724) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810593) (lf 141299190431794) (lf 1810593) (lf 1810593)) (node (lf 3457321) (lf 108861986488346) (lf 3457321) (lf 3457321)))) (node (node (node (lf 918828892453732493) (lf 3539297) (lf 884804) (lf 918828892453732493)) (node (lf 1378133375302656034) (lf 6862900449926877265948) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 1071978771065200782) (lf 9371909869724328706120) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 16712114357) (lf 137448081276936) (lf 16712114357) (lf 16712114357))) (node (node (lf 963870386419859607) (lf 1116971880478433296) (lf 1108000964973789266) (lf 963870386419859607)) (node (lf 9076626847213796245654) (lf 7379472335485979164702) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 9395511308) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329366109) (lf 7748524300655548481548) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 105014032031895) (lf 7600743184681767469072) (lf 105014032031895) (lf 105014032031895)) (node (lf 16980091037) (lf 7896026211044618059816) (lf 16980091037) (lf 16980091037)) (node (lf 8389369885) (lf 90170758561828) (lf 8389369885) (lf 8389369885)) (node (lf 3244303) (lf 84672461881366) (lf 3244303) (lf 3244303))) (node (node (lf 97318121808009) (lf 7600833261072361553944) (lf 97318121808009) (lf 97318121808009)) (node (lf 117661570236615) (lf 7896107279136445759534) (lf 117661570236615) (lf 117661570236615)) (node (lf 66527500509225) (lf 1157552661676752978) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326259) (lf 7748524308352129875994) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 40133315338245) (lf 3178821) (lf 134151425392676) (lf 40133315338245)) (node (lf 846773498580074636) (lf 7379517368183718068248) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1044949476249747592) (lf 9298239976024551850036) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1639371844329504812) (lf 6124949611188743929864) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 1187857) (lf 3408241) (lf 134155988795496) (lf 1187857)) (node (lf 103915996995749) (lf 6715398554930970476572) (lf 103915996995749) (lf 103915996995749)) (node (lf 16174948497) (lf 8855392031758801862734) (lf 16174948497) (lf 16174948497)) (node (lf 139654621749462) (lf 6051207673089068548108) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 10404369013426501156891) (lf 918828887084204067) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12416524441) (lf 7822257243650597011486) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 1157533965415399438) (lf 8120901717) (lf 8120901717)) (node (lf 140204310388959) (lf 84671925010446) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 417827) (lf 9372026932528314974224) (lf 417827) (lf 417827)) (node (lf 12819226783) (lf 9150512894450206359592) (lf 12819226783) (lf 12819226783)) (node (lf 14967070935) (lf 11946434610) (lf 14967070935) (lf 14967070935)) (node (lf 3162395) (lf 801723204292198422) (lf 3162395) (lf 3162395)))) (node (node (node (lf 109961364504713) (lf 3195211) (lf 108862791794726) (lf 109961364504713)) (node (lf 1071953480082833550) (lf 7896107267041817853976) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 100344827939109294114897932) (lf 9372062982216054931510) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131957436039342) (lf 6051207670890045292552) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 7674638256168252850312) (lf 3408249) (lf 1071954575231582258) (lf 7674638256168252850312)) (node (lf 34638307680295) (lf 9297996768450533867548) (lf 34638307680295) (lf 34638307680295)) (node (lf 12544308438262711230546) (lf 9372081028500401651824) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9445854497302812360920) (lf 9076536751577721241612) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 51129237069837) (lf 1116992771199516707) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001528610995) (lf 9371864810638310735902) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626206978075) (lf 17248206870) (lf 67626206978075) (lf 67626206978075)) (node (lf 3162371) (lf 9530343438) (lf 3162371) (lf 3162371))) (node (node (lf 10846928735012546469922) (lf 6715326495137909162008) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 2105535) (lf 7822320301741961707564) (lf 2105535) (lf 2105535)) (node (lf 729169) (lf 2105452) (lf 729169) (lf 729169)) (node (lf 3227941) (lf 738675005847797786) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9887797112474236461060) (lf 3490133) (lf 11945934898) (lf 9887797112474236461060)) (node (lf 11879702673) (lf 9150539907251877609496) (lf 11879702673) (lf 11879702673)) (node (lf 52232104501263) (lf 9298140900131284402234) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007157) (lf 747672309497905160) (lf 2007157) (lf 2007157))) (node (node (lf 1252030385236410391) (lf 3441021) (lf 1126015363751493700) (lf 1252030385236410391)) (node (lf 135802102669463) (lf 9372080982320913285148) (lf 135802102669463) (lf 135802102669463)) (node (lf 47834326425623) (lf 1157540562082611208) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067032763) (lf 135249326424076) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 52228882915351) (lf 1135024762163740707) (lf 52228882915351) (lf 52228882915351)) (node (lf 4094009373) (lf 7379481348182792060968) (lf 4094009373) (lf 4094009373)) (node (lf 1126021967399051418) (lf 88521021358106) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3514795) (lf 8560181040999756775438) (lf 3514795) (lf 3514795))) (node (node (lf 57728185999369) (lf 7379454317788934766616) (lf 57728185999369) (lf 57728185999369)) (node (lf 1459212463857270853) (lf 7379508373079091216430) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105553) (lf 141300532297796) (lf 2105553) (lf 2105553)) (node (lf 3391789) (lf 130852219371546) (lf 3391789) (lf 3391789)))) (node (node (node (lf 43433863553039) (lf 3260771) (lf 16778215492) (lf 43433863553039)) (node (lf 12215287987) (lf 7822131141761518780444) (lf 12215287987) (lf 12215287987)) (node (lf 5436465225) (lf 9372062992111659581512) (lf 5436465225) (lf 5436465225)) (node (lf 139104664330421) (lf 801715507710803976) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10330573028833030774806) (lf 1116976278524944408) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 3825655861) (lf 7379481342685233922078) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 88520081833996) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792886373586534460) (lf 9002902897670079692812) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7010483411371519295630) (lf 6862891436130552741904) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228341807) (lf 7379535391378320605224) (lf 4228341807) (lf 4228341807)) (node (lf 14832853149) (lf 1157559255659610148) (lf 14832853149) (lf 14832853149)) (node (lf 3440913) (lf 7305649325995941199894) (lf 3440913) (lf 3440913))) (node (node (lf 128105521160329) (lf 6862972505321892069400) (lf 128105521160329) (lf 128105521160329)) (node (lf 1646665) (lf 9298077843139431333934) (lf 1646665) (lf 1646665)) (node (lf 1621361843598065704) (lf 1157559260223012968) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3506485) (lf 8781596019677272358938) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 17314365444) (lf 3359035) (lf 9003083049351756234778) (lf 17314365444)) (node (lf 1417261) (lf 7895990173451506008088) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 7379517383576880857140) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803273) (lf 141303619682412) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1216014783430770703) (lf 3228009) (lf 134153707094086) (lf 1216014783430770703)) (node (lf 64325255864371) (lf 9297870667660967264284) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436448785) (lf 9371900864724097204300) (lf 5436448785) (lf 5436448785)) (node (lf 69827109511223) (lf 1107960283043233800) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 119307280507017) (lf 819741997224189982) (lf 119307280507017) (lf 119307280507017)) (node (lf 8120639541) (lf 8043591150937750011934) (lf 8120639541) (lf 8120639541)) (node (lf 135804116066455) (lf 1157555955514064908) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060609204125884) (lf 9002956940865608237068) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1318945) (lf 7379409277394614468624) (lf 1318945) (lf 1318945)) (node (lf 8523341879) (lf 7527172394363048755240) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 11141390374) (lf 16980353181) (lf 16980353181)) (node (lf 3211543) (lf 10066886678) (lf 3211543) (lf 3211543)))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 945846087204765732) (lf 40134926082057)) (node (lf 11142328850567662002190) (lf 8043600154838469885976) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 181425459019852) (lf 9371783759039157452854) (lf 181425459019852) (lf 181425459019852)) (node (lf 62129856700463) (lf 9076428662987640897544) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 44531361898505) (lf 3539313) (lf 16509747308) (lf 44531361898505)) (node (lf 16443154611) (lf 6863008536317934354460) (lf 16443154611) (lf 16443154611)) (node (lf 185823505596499) (lf 9298239993616737894484) (lf 185823505596499) (lf 185823505596499)) (node (lf 2039929) (lf 7748308127873434304524) (lf 2039929) (lf 2039929))) (node (node (lf 120407194837147) (lf 1080959575597105187) (lf 120407194837147) (lf 120407194837147)) (node (lf 33539064487963) (lf 9297996769550045495326) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384981) (lf 1157555955648282638) (lf 14564384981) (lf 14564384981)) (node (lf 9445881521099197104318) (lf 6125057700878335901710) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10773132750418941878306) (lf 6862891440528599253016) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 516153) (lf 9298239969427482083368) (lf 516153) (lf 516153)) (node (lf 17114587351) (lf 13288128545) (lf 17114587351) (lf 17114587351)) (node (lf 3326235) (lf 1098960780235669526) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1269901) (lf 3391821) (lf 134151559610406) (lf 1269901)) (node (lf 3288719405) (lf 9371846792941266337816) (lf 3288719405) (lf 3288719405)) (node (lf 14765629580) (lf 9150485882748046737466) (lf 14765629580) (lf 14765629580)) (node (lf 62129856946225) (lf 6125012661583527231496) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14295670941) (lf 3539321) (lf 891810590002561074) (lf 14295670941)) (node (lf 34638307581975) (lf 9371846795140289593372) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832804051) (lf 141303619682337) (lf 14832804051) (lf 14832804051)) (node (lf 2056315) (lf 9002758782482003574796) (lf 2056315) (lf 2056315))) (node (node (lf 10478164998020239958028) (lf 1080973869248479267) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1126004373065261210) (lf 8855419026968287068190) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6107586587) (lf 88520753250326) (lf 6107586587) (lf 6107586587)) (node (lf 3252619) (lf 801718803561332750) (lf 3252619) (lf 3252619))) (node (node (lf 100617059377319) (lf 7822131139562495524888) (lf 100617059377319) (lf 100617059377319)) (node (lf 1515697) (lf 8043699245025388494892) (lf 1515697) (lf 1515697)) (node (lf 1827033) (lf 16509747233) (lf 1827033) (lf 1827033)) (node (lf 3211559) (lf 747682205102555162) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11611119757) (lf 3318163) (lf 130853829984306) (lf 11611119757)) (node (lf 11879653521) (lf 9372062965723380514840) (lf 11879653521) (lf 11879653521)) (node (lf 114912858267791) (lf 8855355999663247949896) (lf 114912858267791) (lf 114912858267791)) (node (lf 1675407239156768852) (lf 108860778528776) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 100615985504407) (lf 3383707) (lf 1108016358136594500) (lf 100615985504407)) (node (lf 135801968418967) (lf 6862945487022662680606) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151174) (lf 1157560353292206088) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 138555311210682) (lf 8781451896792614846476) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 52228882882575) (lf 1135043453861691427) (lf 52228882882575) (lf 52228882882575)) (node (lf 12685107357) (lf 7822230227550390878248) (lf 12685107357) (lf 12685107357)) (node (lf 8389369947) (lf 1157559254988521498) (lf 8389369947) (lf 8389369947)) (node (lf 3227913) (lf 8781596013080202592270) (lf 3227913) (lf 3227913))) (node (node (lf 101716168335525) (lf 8043537104443686584344) (lf 101716168335525) (lf 101716168335525)) (node (lf 47834058006599) (lf 8855274920576303972398) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908901) (lf 141303619682372) (lf 1908901) (lf 1908901)) (node (lf 3457327) (lf 9076599809669085937690) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 2483134469) (lf 3375425) (lf 97867541135396) (lf 2483134469)) (node (lf 11068316686594672459788) (lf 9297942723055982067736) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912455614601) (lf 7822320306140008218676) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117024664621220008) (lf 1157560360137310318) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 113810124972175) (lf 3244397) (lf 14093746258) (lf 113810124972175)) (node (lf 11363464596172608782372) (lf 7379454319987958022172) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027448525) (lf 9298140910026889052236) (lf 14027448525) (lf 14027448525)) (node (lf 1684415537923153974) (lf 6124958620587021942796) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1269787) (lf 1080950779503992862) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 7600878300367170224158) (lf 12416639157) (lf 12416639157)) (node (lf 9076770979996205891734) (lf 1157515273717448718) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975227967) (lf 9224479999337111142412) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 270353) (lf 7379481334988652527632) (lf 270353) (lf 270353)) (node (lf 12819325111) (lf 9150485872852442087464) (lf 12819325111) (lf 12819325111)) (node (lf 8523604059) (lf 141298385125414) (lf 8523604059) (lf 8523604059)) (node (lf 3326231) (lf 10067214358) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9740205152083657170948) (lf 3260743) (lf 9224263839749136498724) (lf 9740205152083657170948)) (node (lf 131403519221927) (lf 7379535382582227583000) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679437) (lf 9150485880549023481910) (lf 1679437) (lf 1679437)) (node (lf 1648386740299874350) (lf 78074452492296) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 82209907429036952849055752) (lf 3211639) (lf 137454926381166) (lf 82209907429036952849055752)) (node (lf 16443220149) (lf 7379535384781250838556) (lf 16443220149) (lf 16443220149)) (node (lf 14631469267) (lf 9372026971011221946454) (lf 14631469267) (lf 14631469267)) (node (lf 66528440295481) (lf 693631312992616460) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12550660251) (lf 900818886352863267) (lf 12550660251) (lf 12550660251)) (node (lf 67623924949019) (lf 7822320294045380313118) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564368585) (lf 1157560353694859278) (lf 14564368585) (lf 14564368585)) (node (lf 1056893) (lf 91268994875406) (lf 1056893) (lf 1056893))) (node (node (lf 99517413531813) (lf 8043483061248158040088) (lf 99517413531813) (lf 99517413531813)) (node (lf 1056829) (lf 7600842279266732589100) (lf 1056829) (lf 1056829)) (node (lf 17114587295) (lf 14094180434) (lf 17114587295) (lf 17114587295)) (node (lf 3473693) (lf 9224263832052555104278) (lf 3473693) (lf 3473693)))) (node (node (node (lf 15944059559941) (lf 3195219) (lf 945847186716393510) (lf 15944059559941)) (node (lf 3288702993) (lf 7896134288639582126104) (lf 3288702993) (lf 3288702993)) (node (lf 44535523106831) (lf 8043708259921224646714) (lf 44535523106831) (lf 44535523106831)) (node (lf 111225898279994892218925104) (lf 90169080578056) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14228553880) (lf 3244411) (lf 9076843017243103920178) (lf 14228553880)) (node (lf 93696104730989123407855638) (lf 8043735265026314502172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269854716114) (lf 1157507576733286408) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827243499579) (lf 9395798028) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 12684861581) (lf 1117004865827602467) (lf 12684861581) (lf 12684861581)) (node (lf 4094124085) (lf 9372026940224896368670) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139091) (lf 1157559254720086038) (lf 138003542139091) (lf 138003542139091)) (node (lf 3318163) (lf 9224173755661961019406) (lf 3318163) (lf 3318163))) (node (node (lf 12215238823) (lf 9150296712871999160344) (lf 12215238823) (lf 12215238823)) (node (lf 2105521) (lf 9371864818334892130348) (lf 2105521) (lf 2105521)) (node (lf 1810649) (lf 17249026170) (lf 1810649) (lf 1810649)) (node (lf 3326247) (lf 9076545766473557393434) (lf 3326247) (lf 3326247)))) (node (node (node (lf 112710479126669) (lf 3473761) (lf 13288128580) (lf 112710479126669)) (node (lf 32439284441139) (lf 6420178592157042720796) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071978771065200838) (lf 9150539933640156676168) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 139104933028053) (lf 130851011411976) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 100066162573463) (lf 3506559) (lf 9224317901636362715206) (lf 100066162573463)) (node (lf 7010591510958326464662) (lf 8043537107742221467678) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 738678858970333196) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727732084797) (lf 1098955282677530636) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 86441664369572614550798350) (lf 5829855753602429288464) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16980091061) (lf 7379517376979811090472) (lf 16980091061) (lf 16980091061)) (node (lf 6241820701) (lf 11006910500) (lf 6241820701) (lf 6241820701)) (node (lf 3293453) (lf 1071934784022609934) (lf 3293453) (lf 3293453))) (node (node (lf 128104984289447) (lf 9371702677753190219800) (lf 128104984289447) (lf 128104984289447)) (node (lf 179226167279687) (lf 7527172397661583638574) (lf 179226167279687) (lf 179226167279687)) (node (lf 66528037642313) (lf 1157552660871446598) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227955) (lf 1071941381092048922) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1122313) (lf 3506497) (lf 127554355527716) (lf 1122313)) (node (lf 846773498580074636) (lf 7600869289869380583448) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 128107132035209) (lf 8855355988668131672116) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792233005) (lf 1157562559563251828) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13892968591) (lf 3285391) (lf 137453047332946) (lf 13892968591)) (node (lf 101716973740197) (lf 7379472334386467536924) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027432137) (lf 9298276018015710412876) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672183) (lf 7748272099076415275020) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 50031738740763) (lf 1080956277062172707) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416622761) (lf 7379535385880762466334) (lf 12416622761) (lf 12416622761)) (node (lf 5973401685) (lf 1157522970298957838) (lf 5973401685) (lf 5973401685)) (node (lf 115457138711701987074490430) (lf 675618016679084046) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1319057) (lf 7527172381168909221904) (lf 1319057) (lf 1319057)) (node (lf 12819292335) (lf 9298077839840896450600) (lf 12819292335) (lf 12819292335)) (node (lf 8523604047) (lf 1157562554328760358) (lf 8523604047) (lf 8523604047)) (node (lf 3473689) (lf 137449020801046) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110512261177481) (lf 3457353) (lf 9224480012531250675748) (lf 110512261177481)) (node (lf 131403384938639) (lf 7527172385566955733016) (lf 131403384938639) (lf 131403384938639)) (node (lf 7315496973) (lf 9371900852629469298742) (lf 7315496973) (lf 7315496973)) (node (lf 140203773255855) (lf 9002650693891923230728) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 114908697043081) (lf 3309943) (lf 891810587452407858) (lf 114908697043081)) (node (lf 31339772796951) (lf 8043618171436002656284) (lf 31339772796951) (lf 31339772796951)) (node (lf 64327403610181) (lf 9372081016405773746266) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955258445145505848) (lf 738667309266403340) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 981886983952629915) (lf 1144013269854748707) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916399648923) (lf 9298059819944828796958) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564270233) (lf 1157516373765963798) (lf 14564270233) (lf 14564270233)) (node (lf 2105597) (lf 108861181181966) (lf 2105597) (lf 2105597))) (node (node (lf 98967590600869) (lf 6346391613663047041048) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564857) (lf 7379535393577343860780) (lf 1564857) (lf 1564857)) (node (lf 761945) (lf 17248878696) (lf 761945) (lf 761945)) (node (lf 3490079) (lf 9003083047152732979222) (lf 3490079) (lf 3490079)))) (node (node (node (lf 24740957888517) (lf 3342675) (lf 8781596026274342125606) (lf 24740957888517)) (node (lf 7583703057) (lf 9298086838244058185752) (lf 7583703057) (lf 7583703057)) (node (lf 7449862223) (lf 8043744288718243676218) (lf 7449862223) (lf 7449862223)) (node (lf 1153054011731607728) (lf 9002749773083725561864) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 47830836387863) (lf 3375485) (lf 1071965570347876420) (lf 47830836387863)) (node (lf 135802102669491) (lf 9298140883638609985564) (lf 135802102669491) (lf 135802102669491)) (node (lf 52232641470535) (lf 141296371531784) (lf 52232641470535) (lf 52232641470535)) (node (lf 1702429936633724986) (lf 9396125708) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1302559) (lf 963886874261880867) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 9371720700947792756776) (lf 4094074925) (lf 4094074925)) (node (lf 1126021967399051474) (lf 10335035418) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3416479) (lf 1098956382189158414) (lf 3416479) (lf 3416479))) (node (node (lf 57727649128487) (lf 6641584554839210524696) (lf 57727649128487) (lf 57727649128487)) (node (lf 42336097181701) (lf 9298140892434703007788) (lf 42336097181701) (lf 42336097181701)) (node (lf 1777873) (lf 1157560356110778418) (lf 1777873) (lf 1777873)) (node (lf 3506473) (lf 115459056353306) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1171471) (lf 3162467) (lf 15972810820) (lf 1171471)) (node (lf 1378133375436873762) (lf 7379409283991684235292) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 8781650092566125265038) (lf 8855419050058031251528) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905641074869) (lf 801715505026449416) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117659959279767) (lf 1134986279256350736) (lf 9003083080138081812562) (lf 117659959279767)) (node (lf 9076653869361651826838) (lf 8043555122140730982430) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631495) (lf 10805673996) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727329366077) (lf 8560181039900245147660) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 122606218076311) (lf 7822104113566684741648) (lf 122606218076311) (lf 122606218076311)) (node (lf 9298010295745849426076) (lf 8043600163634562908200) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14832853205) (lf 141298250580004) (lf 14832853205) (lf 14832853205)) (node (lf 3260687) (lf 9076491721079005593622) (lf 3260687) (lf 3260687))) (node (node (lf 101716168319113) (lf 7895981166252251250712) (lf 101716168319113) (lf 101716168319113)) (node (lf 13826064583) (lf 8043681231726390607918) (lf 13826064583) (lf 13826064583)) (node (lf 1621361844068098120) (lf 141301337915474) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3391797) (lf 9224263834251578359834) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 40133852209157) (lf 3195205) (lf 135250937036836) (lf 40133852209157)) (node (lf 1433647) (lf 7527091320773662916632) (lf 1433647) (lf 1433647)) (node (lf 1044953874296258696) (lf 9372026952319524274228) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1639378441399271468) (lf 76974940848136) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 9346855575561) (lf 3441009) (lf 135255500439656) (lf 9346855575561)) (node (lf 12685058227) (lf 6862972507520915324956) (lf 12685058227) (lf 12685058227)) (node (lf 1728595) (lf 8855419053356566134862) (lf 1728595) (lf 1728595)) (node (lf 139654621749430) (lf 82472767504396) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 1270064576834273307) (lf 1080958476085461027) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 16711622825) (lf 7896044219945569435678) (lf 16711622825) (lf 16711622825)) (node (lf 5973385241) (lf 1044923633766301710) (lf 5973385241) (lf 5973385241)) (node (lf 140204310388927) (lf 6567734522651896659982) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1351717) (lf 9372080975723843518480) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 7896161319033439420456) (lf 17114325167) (lf 17114325167)) (node (lf 14967070927) (lf 17248436274) (lf 14967070927) (lf 14967070927)) (node (lf 3195163) (lf 8781451902290172985366) (lf 3195163) (lf 3195163)))) (node (node (node (lf 109962438246537) (lf 3244363) (lf 115459861659686) (lf 109962438246537)) (node (lf 1071961176731410574) (lf 8043681219631762702360) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14765654221) (lf 9372080996614564446262) (lf 14765654221) (lf 14765654221)) (node (lf 1144046262788145326) (lf 82472499068936) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 7674638256168252833928) (lf 3424633) (lf 1098976173398458418) (lf 7674638256168252833928)) (node (lf 34638307680279) (lf 9371783744745506291740) (lf 34638307680279) (lf 34638307680279)) (node (lf 12544308438262509879364) (lf 9372081032898448162936) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9445854497302812360888) (lf 91268860657676) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10478020867438799962124) (lf 1144014369366392867) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 138001528610971) (lf 8043708244528061857822) (lf 138001528610971) (lf 138001528610971)) (node (lf 6376087635) (lf 1157522970835828758) (lf 6376087635) (lf 6376087635)) (node (lf 3187075) (lf 130851414065166) (lf 3187075) (lf 3187075))) (node (node (lf 10846928735012546469922) (lf 6862900447727854010392) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1548473) (lf 7896107278036934131756) (lf 1548473) (lf 1548473)) (node (lf 1056857) (lf 15973228654) (lf 1056857) (lf 1056857)) (node (lf 3260709) (lf 7748371185964799000602) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9887797121271134789636) (lf 3359063) (lf 108863597101106) (lf 9887797121271134789636)) (node (lf 16174686383) (lf 8043744270026546003992) (lf 16174686383) (lf 16174686383)) (node (lf 61028197523471) (lf 9371927876426256826426) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727597867093) (lf 9076545756577952743432) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1252047977422454807) (lf 3473789) (lf 1071984262045827140) (lf 1252047977422454807)) (node (lf 105015642841255) (lf 6346436652957855711262) (lf 105015642841255) (lf 105015642841255)) (node (lf 65426781003799) (lf 1044923633363648520) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204578660539) (lf 137448349712396) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 34636696870927) (lf 1144031961552699427) (lf 34636696870927) (lf 34636696870927)) (node (lf 8389107757) (lf 9150368779262130241576) (lf 8389107757) (lf 8389107757)) (node (lf 1126020867820241050) (lf 141297579491354) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3547567) (lf 891790798793261070) (lf 3547567) (lf 3547567))) (node (node (lf 89462576903014139050622984) (lf 7527028270378879615000) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1459208065542299652) (lf 6863008546213539004462) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1712289) (lf 127554154201156) (lf 1712289) (lf 1712289)) (node (lf 3440941) (lf 134150754304026) (lf 3440941) (lf 3440941)))) (node (node (node (lf 43433863667727) (lf 3309923) (lf 115462009143366) (lf 43433863667727)) (node (lf 12483723443) (lf 7895918118056491204636) (lf 12483723443) (lf 12483723443)) (node (lf 7583965263) (lf 9372081006510169096264) (lf 7583965263) (lf 7583965263)) (node (lf 16443416757) (lf 9076599799773481287688) (lf 16443416757) (lf 16443416757))) (node (node (lf 84628054252200188107210760) (lf 1143997876691820568) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3825655833) (lf 7600842271570151194654) (lf 3825655833) (lf 3825655833)) (node (lf 118211661586583) (lf 141296639967244) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606975708) (lf 9076689873965052117004) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8191075032088930599054) (lf 7379400270195359711248) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228341791) (lf 7600896320263237877800) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 1157560355171254308) (lf 14832804045) (lf 14832804045)) (node (lf 3457297) (lf 9076536757075279380502) (lf 3457297) (lf 3457297))) (node (node (lf 6789194545579406164104) (lf 7379481339386699038744) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 48933166964805) (lf 9298086850338686091310) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175145129) (lf 1157560359734657128) (lf 16175145129) (lf 16175145129)) (node (lf 3522869) (lf 9002956948562189631514) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 872488965) (lf 3391803) (lf 91270471270436) (lf 872488965)) (node (lf 59927477723173) (lf 8043564126041450856472) (lf 59927477723173) (lf 59927477723173)) (node (lf 99135754527527676485877828) (lf 9371765743541136310324) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803241) (lf 141303753916524) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10671497359) (lf 3309929) (lf 135253218738246) (lf 10671497359)) (node (lf 64325524299827) (lf 9371657643955939688476) (lf 64325524299827) (lf 64325524299827)) (node (lf 7583965257) (lf 8855401037858544992332) (lf 7583965257) (lf 7583965257)) (node (lf 66528440148023) (lf 9076689871766028861448) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12416393353) (lf 900806791724818462) (lf 12416393353) (lf 12416393353)) (node (lf 3825541145) (lf 6863008537417445982238) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061571270) (lf 1157559254048997388) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089087) (lf 9076743917160580661260) (lf 2089087) (lf 2089087))) (node (node (lf 270367) (lf 8043492064049366286352) (lf 270367) (lf 270367)) (node (lf 4228243487) (lf 7600959370658021179432) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 17248337958) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 108861718052886) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9740061028098951421956) (lf 3162439) (lf 90167201792036) (lf 9740061028098951421956)) (node (lf 91277957943850287122137102) (lf 9150404799263056248856) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 22146564172) (lf 7822320307239519846454) (lf 22146564172) (lf 22146564172)) (node (lf 69826438094895) (lf 5682236760618164142088) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 44533509398537) (lf 3178869) (lf 16778215532) (lf 44533509398537)) (node (lf 12416622757) (lf 7379517370382741323804) (lf 12416622757) (lf 12416622757)) (node (lf 120410953392339) (lf 9372026969911710318676) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440393833) (lf 9002686724887965515788) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12550643867) (lf 1116988373152940067) (lf 12550643867) (lf 12550643867)) (node (lf 67624059232283) (lf 9371783745845017919518) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384969) (lf 1098966829294845966) (lf 14564384969) (lf 14564384969)) (node (lf 9445881518900173848766) (lf 90169483231246) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10773096719422698307588) (lf 7379400274593406222360) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 516145) (lf 9372026945722454507560) (lf 516145) (lf 516145)) (node (lf 14967038111) (lf 13288874054) (lf 14967038111) (lf 14967038111)) (node (lf 3375389) (lf 1107967979624628246) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1269903) (lf 3490125) (lf 135251071254566) (lf 1269903)) (node (lf 3288719401) (lf 7600977376260437671960) (lf 3288719401) (lf 3288719401)) (node (lf 120960239378572) (lf 9298059835337991585850) (lf 120960239378572) (lf 120960239378572)) (node (lf 111225898279995991999184944) (lf 84671522357256) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 12080873624) (lf 3187075) (lf 9002902918560800620594) (lf 12080873624)) (node (lf 65425170161687) (lf 8043699236229295472668) (lf 65425170161687) (lf 65425170161687)) (node (lf 16443416787) (lf 725156514947497992) (lf 16443416787) (lf 16443416787)) (node (lf 69827377979483) (lf 9076545758776975998988) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10537361549) (lf 1117002666804314147) (lf 10537361549) (lf 10537361549)) (node (lf 1126003273486450842) (lf 9150566932148176764958) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 67626072694811) (lf 141297311383574) (lf 67626072694811) (lf 67626072694811)) (node (lf 3260675) (lf 8560090969007209201678) (lf 3260675) (lf 3260675))) (node (node (lf 100067236446375) (lf 7895918115857467949080) (lf 100067236446375) (lf 100067236446375)) (node (lf 1515681) (lf 8855355984270085161004) (lf 1515681) (lf 1515681)) (node (lf 1827025) (lf 17248993398) (lf 1827025) (lf 1827025)) (node (lf 3227943) (lf 7748380193164053757978) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13758603405) (lf 3375457) (lf 134152364916786) (lf 13758603405)) (node (lf 16174686377) (lf 9372080980121890029592) (lf 16174686377) (lf 16174686377)) (node (lf 131406606491847) (lf 9150503904843137646664) (lf 131406606491847) (lf 131406606491847)) (node (lf 1675407239156768820) (lf 115457848393736) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 118208171548823) (lf 3408255) (lf 1108019656671526980) (lf 118208171548823)) (node (lf 105015642742935) (lf 7379454321087469649950) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151126) (lf 1125988426656464904) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139654822838458) (lf 9076599801972504543244) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 52231030431767) (lf 1144050653250650147) (lf 52231030431767) (lf 52231030431767)) (node (lf 16980091067) (lf 7896017203845363302440) (lf 16980091067) (lf 16980091067)) (node (lf 6241869853) (lf 1157560354500165658) (lf 6241869853) (lf 6241869853)) (node (lf 3293449) (lf 9076743918260092289038) (lf 3293449) (lf 3293449))) (node (node (lf 92919941079177) (lf 8855193843688383250456) (lf 92919941079177) (lf 92919941079177)) (node (lf 1468220762757857351) (lf 9150422825756193669166) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2007205) (lf 141303753916484) (lf 2007205) (lf 2007205)) (node (lf 3506479) (lf 945840589646626842) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 4630618117) (lf 3408193) (lf 11006410788) (lf 4630618117)) (node (lf 90673421238059478307602444) (lf 9371729699350954491928) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107668906183) (lf 7896107282434980642868) (lf 128107668906183) (lf 128107668906183)) (node (lf 68727060930637) (lf 1126030759531855982) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113811198713999) (lf 3309933) (lf 130855977467986) (lf 113811198713999)) (node (lf 11363716799950966136882) (lf 7600815248872875294748) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027448521) (lf 9150666036628746534988) (lf 14027448521) (lf 14027448521)) (node (lf 1684412239320891446) (lf 78074720927756) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 32437673631771) (lf 1116979577059827742) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416639145) (lf 8043600158137004769310) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061472918) (lf 1157516373229092878) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 115457138711704186634747966) (lf 82472901722126) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1319071) (lf 7600878292670588829712) (lf 1319071) (lf 1319071)) (node (lf 12819325103) (lf 9298059825442386935848) (lf 12819325103) (lf 12819325103)) (node (lf 6376087583) (lf 1157559255793827878) (lf 6376087583) (lf 6376087583)) (node (lf 3375385) (lf 130851950936086) (lf 3375385) (lf 3375385)))) (node (node (node (lf 79791760605869320014209028) (lf 3293511) (lf 945846088949710884) (lf 79791760605869320014209028)) (node (lf 131403519221903) (lf 7600896311467144855576) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436448781) (lf 9371846809433940754486) (lf 5436448781) (lf 5436448781)) (node (lf 140203907735759) (lf 6567680476157833232392) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 79724190736521) (lf 3228023) (lf 135256305746036) (lf 79724190736521)) (node (lf 16443154597) (lf 7600896313666168111132) (lf 16443154597) (lf 16443154597)) (node (lf 14631485651) (lf 9372081014206750490710) (lf 14631485651) (lf 14631485651)) (node (lf 66528306077785) (lf 7748326142271943819276) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698143899) (lf 963869282075574307) (lf 14698143899) (lf 14698143899)) (node (lf 11584834534455804051482) (lf 7896107270340352737310) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16711885013) (lf 1125988427059118094) (lf 16711885013) (lf 16711885013)) (node (lf 1056889) (lf 747675608032788494) (lf 1056889) (lf 1056889))) (node (node (lf 11611218085) (lf 9150287705672744402968) (lf 11611218085) (lf 11611218085)) (node (lf 466993) (lf 8855220876281263800364) (lf 466993) (lf 466993)) (node (lf 778329) (lf 17248698450) (lf 778329) (lf 778329)) (node (lf 3490077) (lf 945838392368316438) (lf 3490077) (lf 3490077)))) (node (node (node (lf 24740957921293) (lf 3227987) (lf 91266713419814) (lf 24740957921293)) (node (lf 7583703085) (lf 8043708241229526974488) (lf 7583703085) (lf 7583703085)) (node (lf 6375989319) (lf 8855364999165921312826) (lf 6375989319) (lf 6375989319)) (node (lf 132507191877809) (lf 738665110243147784) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14228553884) (lf 3277179) (lf 1107983372787744818) (lf 14228553884)) (node (lf 93696104730989123407757334) (lf 8043744272225569259548) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 9127075848) (lf 1761367) (lf 1761367)) (node (lf 1702429936701104218) (lf 108861046964236) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 14832345229) (lf 1135019264605519907) (lf 14832345229) (lf 14832345229)) (node (lf 4094124077) (lf 9372080983420424912926) (lf 4094124077) (lf 4094124077)) (node (lf 121510733439131) (lf 1157560354231730198) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326211) (lf 1044913185855406094) (lf 3326211) (lf 3326211))) (node (node (lf 1384489) (lf 9297870665461944008728) (lf 1384489) (lf 1384489)) (node (lf 2105505) (lf 8855364991469339918380) (lf 2105505) (lf 2105505)) (node (lf 1810641) (lf 1044932980890206258) (lf 1810641) (lf 1810641)) (node (lf 3408169) (lf 97866870046746) (lf 3408169) (lf 3408169)))) (node (node (node (lf 112711552868493) (lf 3490145) (lf 14093533252) (lf 112711552868493)) (node (lf 11289668611578937106466) (lf 6641539521041959993372) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 999913480378695822) (lf 9371900862525073948744) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104933028021) (lf 134149546344456) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117658348617879) (lf 3539327) (lf 9076870049835984470086) (lf 117658348617879)) (node (lf 9076653869361651925158) (lf 9150341752166807830558) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 1157515273583230988) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732019293) (lf 1107962482066489356) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 86441664369572614550765582) (lf 6420151563962208682000) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12684992669) (lf 7600878305864728363048) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 17248321572) (lf 8389369933) (lf 8389369933)) (node (lf 3162383) (lf 9224443971639603740686) (lf 3162383) (lf 3162383))) (node (node (lf 101716168335497) (lf 6420241640352802766872) (lf 101716168335497) (lf 101716168335497)) (node (lf 179226167328839) (lf 7600959373956556062766) (lf 179226167328839) (lf 179226167328839)) (node (lf 66528037642281) (lf 108862456561734) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277107) (lf 1107970178647883802) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 13745036271621) (lf 3522881) (lf 11006738468) (lf 13745036271621)) (node (lf 103365905588388) (lf 7896017195049270280216) (lf 103365905588388) (lf 103365905588388)) (node (lf 1044953874766045382) (lf 9371864822732938641460) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1639378441600868428) (lf 1126035157578367094) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 113811198828687) (lf 3309935) (lf 15570141288) (lf 113811198828687)) (node (lf 12416622771) (lf 8043555121041219354652) (lf 12416622771) (lf 12416622771)) (node (lf 16174948553) (lf 9372062994310682837068) (lf 16174948553) (lf 16174948553)) (node (lf 136905775308983) (lf 639588120148426764) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1270046982769180699) (lf 1116985074618007587) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12416622745) (lf 7527109338470707314718) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 88520216051726) (lf 8120901719) (lf 8120901719)) (node (lf 140204578889967) (lf 9002686725987477143566) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 303139) (lf 7600959357463881646096) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 9371864816135868874792) (lf 12819292319) (lf 12819292319)) (node (lf 6375989279) (lf 11945787425) (lf 6375989279) (lf 6375989279)) (node (lf 3490073) (lf 801723201607843862) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110512261243017) (lf 3490121) (lf 97867675353126) (lf 110512261243017)) (node (lf 855780697969049742) (lf 7600959361861928157208) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 59929625468997) (lf 9371909859828724056118) (lf 59929625468997) (lf 59929625468997)) (node (lf 139654084813006) (lf 9076437670186895654920) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 114910844559497) (lf 3342711) (lf 1044932977064706098) (lf 114910844559497)) (node (lf 31339772698647) (lf 8855274910680699322396) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327672045637) (lf 9298276037806919712880) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955257345633878072) (lf 7305649320498383061004) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1286173) (lf 963870381587218467) (lf 1286173) (lf 1286173)) (node (lf 138001394393267) (lf 8043699237328807100446) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711884953) (lf 10066599958) (lf 16711884953) (lf 16711884953)) (node (lf 2105593) (lf 115458251046926) (lf 2105593) (lf 2105593))) (node (node (lf 1368103) (lf 6420178589958019465240) (lf 1368103) (lf 1368103)) (node (lf 1564849) (lf 8043618180232095678508) (lf 1564849) (lf 1564849)) (node (lf 761937) (lf 884769) (lf 761937) (lf 761937)) (node (lf 3178789) (lf 9224480004834669281302) (lf 3178789) (lf 3178789)))) (node (node (node (lf 42334217805837) (lf 3391829) (lf 9076743931454231822374) (lf 42334217805837)) (node (lf 11879702701) (lf 9371873814539030609944) (lf 11879702701) (lf 11879702701)) (node (lf 7449731087) (lf 8855419042361449857082) (lf 7449731087) (lf 7449731087)) (node (lf 9445818464106941382832) (lf 9076536749378697986056) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 47832447000599) (lf 3391869) (lf 1098987168514752580) (lf 47832447000599)) (node (lf 101717107859607) (lf 9371927859933582409756) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641470487) (lf 891801246032773128) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204713140443) (lf 130851279847436) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 17044242358287) (lf 1117009263874179107) (lf 17044242358287) (lf 17044242358287)) (node (lf 4094074909) (lf 6641611585233067819048) (lf 4094074909) (lf 4094074909)) (node (lf 999920078253867162) (lf 10805788698) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3449251) (lf 1107963581578117134) (lf 3449251) (lf 3449251))) (node (node (lf 57727112241161) (lf 6715371531134182948888) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734143692805) (lf 9372026947921477763116) (lf 46734143692805) (lf 46734143692805)) (node (lf 2105561) (lf 1157562555134066738) (lf 2105561) (lf 2105561)) (node (lf 3522857) (lf 127553684439066) (lf 3522857) (lf 3522857)))) (node (node (node (lf 25840603766799) (lf 3195235) (lf 16375513156) (lf 25840603766799)) (node (lf 102816619602099) (lf 7526983236581629083676) (lf 102816619602099) (lf 102816619602099)) (node (lf 1071978770998018190) (lf 9298239987019668127816) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980549845) (lf 7305712368694143107080) (lf 16980549845) (lf 16980549845))) (node (node (lf 1253401) (lf 819738698689306648) (lf 9076870056433054236754) (lf 1253401)) (node (lf 9076653868811560468630) (lf 6715398556030482104350) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068499) (lf 17248124940) (lf 135804653068499) (lf 135804653068499)) (node (lf 114852675792889672658288700) (lf 891789699281633292) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122608365592731) (lf 8043465042451602014224) (lf 122608365592731) (lf 122608365592731)) (node (lf 1564735) (lf 9150404808059149271080) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 1157552658589745188) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 90170020102166) (lf 3293455) (lf 3293455))) (node (node (lf 128104447385737) (lf 6641611576436974796824) (lf 128104447385737) (lf 128104447385737)) (node (lf 14362935495) (lf 9150485876150976970798) (lf 14362935495) (lf 14362935495)) (node (lf 1621361844068098088) (lf 141302814310504) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3424565) (lf 8560235090792355086362) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 22541666230281) (lf 3227973) (lf 137449960325156) (lf 22541666230281)) (node (lf 34637770711055) (lf 7600878297068635340824) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262142083443769480) (lf 9372080995515052818484) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1957999) (lf 6567671468958578475016) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854093) (lf 3457393) (lf 137454523727976) (lf 26939175854093)) (node (lf 134702859460787) (lf 8043564128240474112028) (lf 134702859460787) (lf 134702859460787)) (node (lf 50033618231379) (lf 9150666037728258162766) (lf 50033618231379) (lf 50033618231379)) (node (lf 136356019486902) (lf 6567716507153875517452) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 1270064576834289691) (lf 1116987273641295907) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16711622809) (lf 8043618172535514284062) (lf 16711622809) (lf 16711622809)) (node (lf 8120901705) (lf 1157552657113350158) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099734106334) (lf 693632412504244238) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 29140078370853) (lf 5829873772398985314328) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325151) (lf 8043744278822639026216) (lf 17114325151) (lf 17114325151)) (node (lf 17114587355) (lf 557089) (lf 17114587355) (lf 17114587355)) (node (lf 3244315) (lf 891795194289618966) (lf 3244315) (lf 3244315)))) (node (node (node (lf 109962438312073) (lf 3260747) (lf 127554489745446) (lf 109962438312073)) (node (lf 8781505959783715618958) (lf 8855337958876459368472) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 120960239378572) (lf 7822320309438543102010) (lf 120960239378572) (lf 120960239378572)) (node (lf 139654017433774) (lf 675614715459846152) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 12147990681) (lf 3449251) (lf 1107983372787417138) (lf 12147990681)) (node (lf 30239992635415) (lf 7896107269240841109532) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308438262711230532) (lf 88520216551438) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9445854497302812229816) (lf 6567788564747913576460) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10478164982626875817996) (lf 1080966172666970147) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 138001260109979) (lf 8855364983772758523934) (lf 138001260109979) (lf 138001260109979)) (node (lf 6376087579) (lf 141297311055894) (lf 6376087579) (lf 6376087579)) (node (lf 3195139) (lf 134149948997646) (lf 3195139) (lf 3195139))) (node (node (lf 1324083581899038754) (lf 7379409281792660979736) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1548465) (lf 9150485875051465343020) (lf 1548465) (lf 1548465)) (node (lf 729121) (lf 17248927854) (lf 729121) (lf 729121)) (node (lf 3309861) (lf 9076536759274302636058) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10537279629) (lf 3424599) (lf 115460666966066) (lf 10537279629)) (node (lf 11879686313) (lf 9150548914451132366872) (lf 11879686313) (lf 11879686313)) (node (lf 61029271330831) (lf 9372026955618059157562) (lf 61029271330831) (lf 61029271330831)) (node (lf 68727597867061) (lf 9224119709167897591816) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10256777044239291973655) (lf 3506557) (lf 1108013059601662020) (lf 10256777044239291973655)) (node (lf 105015642841239) (lf 6420223629252828135454) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641372183) (lf 1157552656710696968) (lf 52232641372183) (lf 52232641372183)) (node (lf 139654890217690) (lf 801717704049704972) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 52228882915343) (lf 1117024657037197347) (lf 52228882915343) (lf 52228882915343)) (node (lf 8389107741) (lf 6715425583125804515368) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967331868826) (lf 1157552657918656538) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3383707) (lf 9076689875064563744782) (lf 3383707) (lf 3383707))) (node (node (lf 89464347826477860678582280) (lf 7600815246673852039192) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1459212463588810756) (lf 7600878309163263246382) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 9445732885817342951584) (lf 141302814277700) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3457325) (lf 135250265948186) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1215997190170869775) (lf 3342691) (lf 127556637229126) (lf 1215997190170869775)) (node (lf 12483739827) (lf 8043492070646436053020) (lf 12483739827) (lf 12483739827)) (node (lf 5436465169) (lf 8855365009061525962828) (lf 5436465169) (lf 5436465169)) (node (lf 1135043461982617780) (lf 1044909887320522760) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10330573028833030774792) (lf 711654505380560924) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8120639543) (lf 8043564129339985739806) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164759) (lf 1157540562351046668) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153060609606975676) (lf 8560235083095773691916) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8191210140627843104918) (lf 8043483056850111528976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341883) (lf 7822257249148155150376) (lf 8523341883) (lf 8523341883)) (node (lf 16980353237) (lf 1125990077601628196) (lf 16980353237) (lf 16980353237)) (node (lf 3490065) (lf 91269531746326) (lf 3490065) (lf 3490065))) (node (node (lf 8560118009301034123428) (lf 7527055291976643887128) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729259987013) (lf 9371873826633658515502) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016073) (lf 1126027460996972648) (lf 16712016073) (lf 16712016073)) (node (lf 3359031) (lf 9076743924857162055706) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 2483101701) (lf 3506491) (lf 747687702660694052) (lf 2483101701)) (node (lf 59926403915789) (lf 8855220865286147522584) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485877768) (lf 8043618184630142189620) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789159081) (lf 137449758998636) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11745239183) (lf 3342697) (lf 137452242026566) (lf 11745239183)) (node (lf 64324987412517) (lf 6420223628153316507676) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436416017) (lf 9298122895628379537484) (lf 5436416017) (lf 5436416017)) (node (lf 69826975031351) (lf 9224263824355973709832) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14563877001) (lf 918821190502735902) (lf 14563877001) (lf 14563877001)) (node (lf 8120639529) (lf 7379517371482252951582) (lf 8120639529) (lf 8120639529)) (node (lf 8191327264458147414166) (lf 1157560353560641548) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827243729007) (lf 9003083041655174840332) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 270365) (lf 7379472327789397770256) (lf 270365) (lf 270365)) (node (lf 8523341871) (lf 7822320299542938452008) (lf 8523341871) (lf 8523341871)) (node (lf 6376087639) (lf 1157522971909570598) (lf 6376087639) (lf 6376087639)) (node (lf 3277079) (lf 115458787917846) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9740205143287027277828) (lf 3211591) (lf 1071946878650187812) (lf 9740205143287027277828)) (node (lf 11142328850567594819598) (lf 9297978751853001097240) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 22146662476) (lf 7896107283534492270646) (lf 22146662476) (lf 22146662476)) (node (lf 1648386740367253550) (lf 6051171642093026263048) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 82209907429036952849072140) (lf 3277173) (lf 134156391448686) (lf 82209907429036952849072140)) (node (lf 16443187381) (lf 8043600157037493141532) (lf 16443187381) (lf 16443187381)) (node (lf 119861130461395) (lf 9372081013107238862932) (lf 119861130461395) (lf 119861130461395)) (node (lf 66528440393817) (lf 9076473701182937939980) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14698127515) (lf 1135002771930857507) (lf 14698127515) (lf 14698127515)) (node (lf 34638576115739) (lf 7527172388865490616350) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711885015) (lf 1157559254183215118) (lf 16711885015) (lf 16711885015)) (node (lf 2105473) (lf 738668408778031118) (lf 2105473) (lf 2105473))) (node (node (lf 10773132748219717271556) (lf 7600761203478323494936) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1056831) (lf 9372062974519473537064) (lf 1056831) (lf 1056831)) (node (lf 17114587343) (lf 17248600134) (lf 17114587343) (lf 17114587343)) (node (lf 3391773) (lf 1125982378402545686) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10335928460) (lf 3359055) (lf 137450094542886) (lf 10335928460)) (node (lf 3288719377) (lf 9371864807339775852568) (lf 3288719377) (lf 3288719377)) (node (lf 1695823) (lf 8043699252721969889338) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991998988336) (lf 693629113969360904) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14228357272) (lf 3195259) (lf 9076689894855773044786) (lf 14228357272)) (node (lf 65424633159703) (lf 9371864809538799108124) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443449557) (lf 1157502079175065608) (lf 16443449557) (lf 16443449557)) (node (lf 69827377979451) (lf 9224119711366920847372) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 12684861595) (lf 1135017065582231587) (lf 12684861595) (lf 12684861595)) (node (lf 1126004372998078618) (lf 9298140884738121613342) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8255135771) (lf 1071945232067444758) (lf 8255135771) (lf 8255135771)) (node (lf 3285391) (lf 801718806245687310) (lf 3285391) (lf 3285391))) (node (node (lf 11678318759) (lf 8043492068447412797464) (lf 11678318759) (lf 11678318759)) (node (lf 2105529) (lf 9150503889449974857772) (lf 2105529) (lf 2105529)) (node (lf 2105567) (lf 16778215457) (lf 2105567) (lf 2105567)) (node (lf 3260711) (lf 747682207786909722) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13758734477) (lf 3408225) (lf 135251876560946) (lf 13758734477)) (node (lf 16174686353) (lf 6198817663272125448220) (lf 16174686353) (lf 16174686353)) (node (lf 122609439662223) (lf 9298077857433082495048) (lf 122609439662223) (lf 122609439662223)) (node (lf 1675405039931916340) (lf 127552476479496) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 118209782161559) (lf 3441023) (lf 1126034055449444420) (lf 118209782161559)) (node (lf 135802505322663) (lf 7527028273677414498334) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748167) (lf 725157614727577612) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 891789696731480076) (lf 2072701) (lf 2072701))) (node (node (lf 52231030431759) (lf 1144052852273938467) (lf 52231030431759) (lf 52231030431759)) (node (lf 12685058221) (lf 8043591156435308150824) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 11006148641) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 9224317870850037137422) (lf 3178765) (lf 3178765))) (node (node (lf 128104447402149) (lf 9150341748868272947224) (lf 128104447402149) (lf 128104447402149)) (node (lf 1468220762757857351) (lf 9297996778346138517550) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16376463524) (lf 141304022384708) (lf 16376463524) (lf 16376463524)) (node (lf 3162419) (lf 1044919782925172762) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 4630814725) (lf 3440961) (lf 108862657576996) (lf 4630814725)) (node (lf 97318390243469) (lf 6715425574329711493144) (lf 97318390243469) (lf 97318390243469)) (node (lf 119310502125705) (lf 8043681235024925491252) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930605) (lf 1157562559160598638) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745353871) (lf 3211631) (lf 134154512400466) (lf 11745353871)) (node (lf 11363716797751741530148) (lf 8043537106642709839900) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16174948559) (lf 9298239989218691383372) (lf 16174948559) (lf 16174948559)) (node (lf 1684415537855774774) (lf 6567680478356856487948) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 50029859676187) (lf 1134993975837745182) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416639129) (lf 9150404802561591132190) (lf 12416639129) (lf 12416639129)) (node (lf 9076798001593970114710) (lf 9529729038) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138711704186634616894) (lf 675618013994729486) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1319069) (lf 9371765723749927010320) (lf 1319069) (lf 1319069)) (node (lf 12819325087) (lf 9371846801737359360040) (lf 12819325087) (lf 12819325087)) (node (lf 8523604055) (lf 1157560355305472038) (lf 8523604055) (lf 8523604055)) (node (lf 3408153) (lf 134150485868566) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92919001391241) (lf 3342663) (lf 8781596025174830497828) (lf 92919001391241)) (node (lf 105015105872015) (lf 7896044216647034552344) (lf 105015105872015) (lf 105015105872015)) (node (lf 7315497029) (lf 9371864823832450269238) (lf 7315497029) (lf 7315497029)) (node (lf 140203907735727) (lf 639585918440816648) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 97316511015049) (lf 3252619) (lf 137455329034356) (lf 97316511015049)) (node (lf 9002857885867424759972) (lf 7822257242551085383708) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 9150666044325327929434) (lf 1744981) (lf 1744981)) (node (lf 66528306077753) (lf 6125057699778824273932) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 120409073901723) (lf 1080962874132037667) (lf 120409073901723) (lf 120409073901723)) (node (lf 11585104751533025091634) (lf 8043681222930297585694) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14564368537) (lf 1157562552718147598) (lf 14564368537) (lf 14564368537)) (node (lf 1056881) (lf 97866064740366) (lf 1056881) (lf 1056881))) (node (node (lf 12148088997) (lf 9297861658262689251352) (lf 12148088997) (lf 12148088997)) (node (lf 96718788214909369626001440) (lf 9371729710346070769708) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778321) (lf 15570108449) (lf 778321) (lf 778321)) (node (lf 3359007) (lf 8781596017478249103382) (lf 3359007) (lf 3359007)))) (node (node (node (lf 42333143965709) (lf 3277139) (lf 1107976775717650470) (lf 42333143965709)) (node (lf 3288670225) (lf 8855364980474223640600) (lf 3288670225) (lf 3288670225)) (node (lf 7449731143) (lf 9371873833230728282170) (lf 7449731143) (lf 7449731143)) (node (lf 1153054011731804368) (lf 7748371176069194350600) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1237015) (lf 3309947) (lf 9003083062545895768114) (lf 1237015)) (node (lf 101717107957927) (lf 8855419025868775440412) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106587159) (lf 17248092168) (lf 48934106587159) (lf 48934106587159)) (node (lf 1702429936701104186) (lf 115458116829196) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 14832607389) (lf 1080977167783411747) (lf 14832607389) (lf 14832607389)) (node (lf 4094124061) (lf 7379472340983537303592) (lf 4094124061) (lf 4094124061)) (node (lf 138003676356819) (lf 1125988427595989014) (lf 138003676356819) (lf 138003676356819)) (node (lf 3350935) (lf 78072573886478) (lf 3350935) (lf 3350935))) (node (node (lf 22542605918217) (lf 9371657641756916432920) (lf 22542605918217) (lf 22542605918217)) (node (lf 9445588753034933305504) (lf 9298086849239174463532) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105565) (lf 1157552659529269298) (lf 2105565) (lf 2105565)) (node (lf 3424553) (lf 10335322138) (lf 3424553) (lf 3424553)))) (node (node (node (lf 112711552966797) (lf 3514795) (lf 15570108484) (lf 112711552966797)) (node (lf 1378131176279400482) (lf 6715326497336932417564) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1071971074416623758) (lf 9150548940839411433544) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16712114389) (lf 135249057988616) (lf 16712114389) (lf 16712114389))) (node (node (lf 117659959230615) (lf 1080943082922598416) (lf 9224480031222948347974) (lf 117659959230615)) (node (lf 9076653869361651925142) (lf 6862963501421172195358) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 747686058225090572) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732019261) (lf 1125976880844406796) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 87421577519247) (lf 7526956208386795044880) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980091053) (lf 7822239234749645635624) (lf 16980091053) (lf 16980091053)) (node (lf 6241755165) (lf 1157522971775352868) (lf 6241755165) (lf 6241755165)) (node (lf 3211535) (lf 6125012669280108625942) (lf 3211535) (lf 3211535))) (node (node (lf 128104447402121) (lf 7379472332187444281368) (lf 128104447402121) (lf 128104447402121)) (node (lf 118211393167559) (lf 7822320302841473335342) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129453998121) (lf 141300532609094) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309875) (lf 1125984577425801242) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 22541129293829) (lf 3547567) (lf 130852890460196) (lf 22541129293829)) (node (lf 103365905588364) (lf 6863008534118911098904) (lf 103365905588364) (lf 103365905588364)) (node (lf 972891882211819656) (lf 8855392017465150701620) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1639378441600868396) (lf 6051162634893771505672) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 927837191354318991) (lf 3375473) (lf 130857453863016) (lf 927837191354318991)) (node (lf 134702591025331) (lf 9297933718055750565916) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027399313) (lf 9372081008709192351820) (lf 14027399313) (lf 14027399313)) (node (lf 140204310192311) (lf 9002650696090946486284) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1270064574955225115) (lf 900814488306286627) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 16711622837) (lf 7600896314765679738910) (lf 16711622837) (lf 16711622837)) (node (lf 5973401625) (lf 141296774184974) (lf 5973401625) (lf 5973401625)) (node (lf 140204578824415) (lf 9076473702282449567758) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 319523) (lf 9371864802941729341456) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 7822347321140702724136) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 11946696754) (lf 8523603999) (lf 8523603999)) (node (lf 3522841) (lf 7748434234160559046678) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92369178460297) (lf 3162443) (lf 11140628518) (lf 92369178460297)) (node (lf 1071961176731410598) (lf 7822320290746845429784) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 59928551661581) (lf 9372026953419035902006) (lf 59928551661581) (lf 59928551661581)) (node (lf 139654084812974) (lf 9224011622776840503304) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 7674638256168252850316) (lf 3375481) (lf 97863783186482) (lf 7674638256168252850316)) (node (lf 65424767508503) (lf 9150422815860589019164) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544200349672429731908) (lf 9372063014101892137072) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905775554793) (lf 7748371178268217606156) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 33537051025421) (lf 1080963973643681827) (lf 33537051025421) (lf 33537051025421)) (node (lf 138001394393243) (lf 9298077834343338311710) (lf 138001394393243) (lf 138001394393243)) (node (lf 1794139) (lf 10805755926) (lf 1794139) (lf 1794139)) (node (lf 2105585) (lf 127552879132686) (lf 2105585) (lf 2105585))) (node (node (lf 30239724216359) (lf 6641539518842936737816) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564833) (lf 7527172396562072010796) (lf 1564833) (lf 1564833)) (node (lf 1056861) (lf 1319020) (lf 1056861) (lf 1056861)) (node (lf 3195173) (lf 90170288537626) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9887652997286160605188) (lf 3424597) (lf 1098969576329019430) (lf 9887652997286160605188)) (node (lf 11879702697) (lf 7896161310237346398232) (lf 11879702697) (lf 11879702697)) (node (lf 61029271330887) (lf 9150566947541339553850) (lf 61029271330887) (lf 61029271330887)) (node (lf 1153054011328954544) (lf 91268592222216) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 47832447049751) (lf 3416479) (lf 1107994367903711300) (lf 47832447049751)) (node (lf 135802102669479) (lf 9372026939125384740892) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003847) (lf 1157533965012746248) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204713140411) (lf 134149814779916) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 34636696870935) (lf 1117010363385823267) (lf 34636696870935) (lf 34636696870935)) (node (lf 8389107765) (lf 6715398561528040243240) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675162) (lf 17248239642) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3482023) (lf 1125977980356034574) (lf 3482023) (lf 3482023))) (node (node (lf 57727112224777) (lf 6862945483724127797272) (lf 57727112224777) (lf 57727112224777)) (node (lf 46734412128261) (lf 9372080991117006307372) (lf 46734412128261) (lf 46734412128261)) (node (lf 1777825) (lf 108862456250436) (lf 1777825) (lf 1777825)) (node (lf 3375405) (lf 10335649818) (lf 3375405) (lf 3375405)))) (node (node (node (lf 43432789811215) (lf 3228003) (lf 16509747268) (lf 43432789811215)) (node (lf 102266796671155) (lf 7600770212876601507868) (lf 102266796671155) (lf 102266796671155)) (node (lf 1712209) (lf 9372026963314640552008) (lf 1712209) (lf 1712209)) (node (lf 16980549813) (lf 8560090965708674318344) (lf 16980549813) (lf 16980549813))) (node (node (lf 31337759301641) (lf 1080947480969109528) (lf 9224480053213180903534) (lf 31337759301641)) (node (lf 1515577) (lf 6862972508620426952734) (lf 1515577) (lf 1515577)) (node (lf 122609976631447) (lf 801729253753634828) (lf 122609976631447) (lf 122609976631447)) (node (lf 114852675792889672121417788) (lf 8781541968785162420236) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 122606218043535) (lf 5829873768000938803216) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341815) (lf 9371765736944066543656) (lf 4228341815) (lf 4228341815)) (node (lf 16980353243) (lf 141298250907684) (lf 16980353243) (lf 16980353243)) (node (lf 3408145) (lf 738672806824542230) (lf 3408145) (lf 3408145))) (node (node (lf 128104984289417) (lf 6715398552731947221016) (lf 128104984289417) (lf 128104984289417)) (node (lf 14362984647) (lf 8855355985369596788782) (lf 14362984647) (lf 14362984647)) (node (lf 1621357445551554600) (lf 1157555961688080488) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3473717) (lf 945840591391571994) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 40133852274697) (lf 3260741) (lf 801730898189238308) (lf 40133852274697)) (node (lf 61026049777679) (lf 7822239225953552613400) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044953874766045320) (lf 7379535399074901999670) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 69826572574799) (lf 630578719186059272) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 44531361898509) (lf 3482023) (lf 15972810860) (lf 44531361898509)) (node (lf 12148170917) (lf 6862999529118679597084) (lf 12148170917) (lf 12148170917)) (node (lf 185823237144659) (lf 9298239990318203011150) (lf 185823237144659) (lf 185823237144659)) (node (lf 1144050661371592886) (lf 675616914483101708) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 10671595675) (lf 1135001672419213347) (lf 10671595675) (lf 10671595675)) (node (lf 9150418326558640242840) (lf 8855274911780210950174) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973286937) (lf 88520216379406) (lf 5973286937) (lf 5973286937)) (node (lf 9445881521099734106302) (lf 7748326143371455447054) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 24741763391493) (lf 6198808653873847435288) (lf 24741763391493) (lf 24741763391493)) (node (lf 9371806279240076607646) (lf 9150548923247225389096) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967070879) (lf 1318980) (lf 14967070879) (lf 14967070879)) (node (lf 3277083) (lf 1044917583901917206) (lf 3277083) (lf 3277083)))) (node (node (node (lf 900812294652559497) (lf 3293515) (lf 11140956198) (lf 900812294652559497)) (node (lf 1071961176664227982) (lf 9150485864056349065240) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13960323212) (lf 7896107285733515526202) (lf 13960323212) (lf 13960323212)) (node (lf 1974385) (lf 7305586267904576503816) (lf 1974385) (lf 1974385))) (node (node (lf 14295474329) (lf 3473785) (lf 1125997771565334578) (lf 14295474329)) (node (lf 65424633258023) (lf 8043681221830785957916) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564368595) (lf 141302814277665) (lf 14564368595) (lf 14564368595)) (node (lf 9445854497302006923448) (lf 747674508521160716) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10478164998020239958042) (lf 1116994970222805027) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 855787295844221082) (lf 8043735266125826129950) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 67626341195803) (lf 1044923634303172630) (lf 67626341195803) (lf 67626341195803)) (node (lf 3219847) (lf 135249460641806) (lf 3219847) (lf 3219847))) (node (node (lf 1324087979945549858) (lf 7526983234382605828120) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1548449) (lf 9371846803936382615596) (lf 1548449) (lf 1548449)) (node (lf 106390194915959185433296928) (lf 16375513121) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326245) (lf 9224110711864247484442) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11611021453) (lf 3539287) (lf 127555295051826) (lf 11611021453)) (node (lf 11879686289) (lf 9371909843336049639448) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644900102929432590) (lf 9372080998813587701818) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528305913909) (lf 97865662087176) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1252047979033067543) (lf 3539325) (lf 1126027458379579460) (lf 1252047979033067543)) (node (lf 100617327796375) (lf 6641584558137745408030) (lf 100617327796375) (lf 100617327796375)) (node (lf 65427317907479) (lf 141296371859464) (lf 65427317907479) (lf 65427317907479)) (node (lf 139654890217658) (lf 7305712370893166362636) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 52231030431771) (lf 1135039055815114787) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685107381) (lf 7379508369780556333096) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 141297579819034) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 9224263827654508593166) (lf 3178761) (lf 3178761))) (node (node (lf 89464347826477860678565896) (lf 7822176175558769311768) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1459212463857246212) (lf 7600896323561772761134) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 2900002) (lf 17247862852) (lf 2900002) (lf 2900002)) (node (lf 3506477) (lf 137449289236506) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1216014782356914191) (lf 3178857) (lf 13288439878) (lf 1216014782356914191)) (node (lf 1482805) (lf 8855148809891132719132) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 9298086866831360507980) (lf 5436448841) (lf 5436448841)) (node (lf 2023543) (lf 1071931485487398920) (lf 2023543) (lf 2023543))) (node (node (lf 10268893321) (lf 1116978477548199964) (lf 10268893321) (lf 10268893321)) (node (lf 3825639465) (lf 6862999530218191224862) (lf 3825639465) (lf 3825639465)) (node (lf 135804653068487) (lf 1157552656979132428) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513900345000124) (lf 945832894810177548) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8191210140627843104910) (lf 6715326490739862650896) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228309039) (lf 7896044225443127574568) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 1157562554194542628) (lf 14832803997) (lf 14832803997)) (node (lf 3522833) (lf 7748380190965030502422) (lf 3522833) (lf 3522833))) (node (node (lf 8560118009301034123400) (lf 7600842268271616311320) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 40136939708425) (lf 9372026949020989390894) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712016041) (lf 1157562558757945448) (lf 16712016041) (lf 16712016041)) (node (lf 3408183) (lf 9003056027753991962650) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p32594 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b028d9c9cd0cba272a8b8c13522e226c406291b305523ac28d9ccf51d7633cc1e781e11d6146c66768ceb079d46be12e8367235b06ac1095171826a033c3a391710a2214bc29985350a522bc45968b2b16620d642b5872d2357050c3d387a90ea61d544338857099e12da6becd7d1afe0f3a8d4c1910e8e17541e751a782860a443d488bd0fe946660858073031a05e4085918d022246628d2c1ab06ce0aba8d1c9b123430c4c062432f865e00248cfc0072019466e2f08200a2f7097410a517183221d1c2ea852f0a660334572888986ce09741e7432f865e06e409a81550216033c00c8015002e02640398009002645ec0389171026a0264038813502aa042c06780730f82466c08888892332467c06389bd0a56124c81b841f03ce26c28cfc0c10e8e14a425485c30b9614cc2aa8b2ea3330edc039817b0732170c2cf85a90e8e281403c8a4c9113042c8ce9199111146760c68178a337033c3e082a902aa042c039917d231a22240679199835e1f028c6c3b700e605ec1c783990b8616a43a3918b945a01e44fc517d867e45f40bc89bb0ede2c4a8c4cae3063226ea8c2c7ad075e1d64409517d831a06444dd517b837204d4004801322f60a940628319061e072481b517b819e04d40d887c0a2e30ecc1e282a502f2031406683190af62b948b7c493087544764f4876f1719360e6cd8d97079d231e6c18d85079d2226572876f1361216e18780c48f8f0e2c19f47c1818a1f0406647c595f21dbc4da47c3853e09ea3e0c52f0e8d1e1e14f80c4865f06e409a80cf0012001c009832e8edf064429981088e8f064408444d5831a0e3c0bc44218ede232441c432f9b3e40dc806829f04f2033406282cf065d06e60aa8015002e00140dc842109aa3b22389c83b109916de04184e3843a20a226ac001231510860dc8017002a05541618135019e0014003801319e63b64758829f04f2033406282d3065f14bc08442b581061f1410ec8af0ee106e600b801502aa0b0c09a80a1031646240dc821f043a01e4210832f000a461c214834f107220f439f87470f06233406d80d9056a16dc8c9875d0d9a2384394858f0e250cbe134801503160cbc21444cf89aa133c2df432f800a20e441e873f0e8e1e0c3cf832e8843005c00a82c30132002400385370a86151c210807120f241cc83b8da1201a41b438a82110956130c26287030db9117614f8278884310ac003842510721cfc3c180db01b2133415884ad04f20a7c808432f823a03641a7832f0b6e238c40142c380020b1c8c241b9802e0554000845d002e00540aa8001088e06e422881bd0f8e1d1c3c380db099a0fdc83f41b9802e00040dc88890e761f020dcc4e306ba0b0c00380050316028400b801502aa06e48c684210c3516c638a86a089c70b0c2b280050316028400b801502aa06e42db81430eba1e9c42d8753101a45ec00b8155000211742dd85b1002e00540aa81b9058e0004271916f01b5138e228854309c51f063e081bc8587005c0aa80010586117604187710e861f140de42c3802e055400082c3069e45f2161c01702aa4624000917d000a062c0508017002a06e42db875d11c2216c40182b50586464c163826900020cbc88e845d08b606f43e187c70e7e1d1c42588c70f0e1b3406d8729075e20343a987a7028616cc2b59170a23b06e416182c70002465c366911d118d465e39485930e2545f68be811ca32b1ca438945b78f4a202c2db51938e5615c41d78143101a464646b87a6a31f1cbc32483af113a227c408518d86b2082c3ec87dd0ea61d5c40687ab0b6f16dc8bd518982aa005400b80012312462e15e91848c2f1cac3978616a313002482c5187823a1e7c3a3883d0851461606c87870e8e1f1c0df518391ae22628c0c84d22ff22bc465517da23a1e6a8bdc2b505860eba8bcc8e310b5211e4718846a2ef231444451758e76222430a5173a29206f243ac8750bbd45c625084e2a2df1e1c3a387c7037916de2db8142837300040dc80d90f8e45b64498786905b218c41647418e82000a8b5c0030e931d2c3a4474f8e9e1f2a8b4c7cb07da459e3a7882ea2cb055408e80830f36458e464876ea2c317642e3846d22bf13ec079515d88a2449a8adc4d722b30fb48abc4a322ab209c464884a907722bc41d51238e661cc489186dca2a70f7c40c873b0e731ce40015137832e44da3dfc74f0f7d454688a8848a21f000c88781a8a287065c8a1514f90c6214243cc8790bbd45362ef84a110f321e48a5c893109d45262ef87c3119221d28a3c4a304e6451642888630fdd450e10f81c0a28323243f4513f83a206fa89ec197057e44b62ef912d04e544ee88187e8a2730af46a65137857e09ca89ac8790bbd44ce46287b4a26344c489685dea2630a1c1384767918a1d9a897d105107544b643c87ed91261fb2895c427000620ec894c8af0e81449e88d8428907f218c41f51238a6e065c8915125885e109a891cdb91b424486217911fa236109a88ec73f0f8606f288dd109107544668858838a22f20dc88ac8c51031444e39a873109f21a62888c1a70006443e3da88c50e71443643a910b9192209a6d3c44f1b4d44263a1887790ee177a883c4fb095944164578876a20723243e15101832e361287fc197038109b60cc826ca1fb066413750fb87960f1c0e181fca1f317642ea83ef0829) (ReplayFast.packedGroup 6 0x270c0dcc58723e105e60c580a30142005c00a8155037205e403980cf02160ecc8ce839f13620c6c4e58007062626dc18689b90e5a0eac8c483bb0daf09e419f43ab86ee09aa1cfc3bb05ee042c0048007062a0c64187831d14ce2b8456f8aed017e2ba432f8519058a0d4c1a58adb022a12ec3cd8ae70e7e159c3c191bf01b50b1639682910fe61d4c40688b9075e0b143584179873e1b5c1dc83b50762055400a8013000e0014004818b0146028400b8019021606e45788179133a063c4de89b10186270c3eb89b322e226fc8be835b075627342c18150a2fb1f7c8cc43aba2e2004c00380050012005400c818b0146028400b810b02aa06e45788179133a26c436b83b5073e1f5c0a680c3138626fc2b389b3019e0eac1a6835b137604544e68391071a1e6c4e787c50e7e01e43c189c101b6163c8f889c70b361b642ac517182aa00540098007000a00240c580a30142005c00c810b03722bc40bc899d0dae0ec40c7917c8faf05548ea89bc8977063c2c0806f02a10e7e0098007000a00240c580a30142005c00a8019021605540dc8af102f226f406786d7136e478c3e28079138212341dc83b5076226740c789b1073e26cc1a9917113921f5c8ec81510afe16044e187df137d0e7e36b83b102aa00540098007000a00240c580a30142005c00c810b03722bc40bc899d031e47944e1839f02a2157c2bc85810b06271c4df89cd23ce1cac33091e90d921bd446c875510ae150c25d439f82aa00540bc8013000e0014004818b0146028400b8019021606e457891e5138626f406786d723c61f1403c89c1091a0ee44ce818f029a01bc4df856723ce47a419091eb139e0e7c39482b101b21e0c39f879b022e162c8f889c50a4a16842ee51f18a2612742df84b723df219c8f6c8d710a947ae24683b906ea0e5c2d389b90bba09ac298872d139547a61ba89bb022a0e2c1c8879b1372273c39f82f90e521e0c1d780db1026144c2c7886d8eb221b42df51e3871a478c4dd51e78ace1b5c1ba81790026001c00280090316028c0508017002a0064085815503722bc406783ab069626ec08a838b07220e343cd89b9139e1f1439f80790f06036c289858f0d0e16fc432875d11c21c3c2a39186a3cb1b5c1d88155002a004c00380050012062c05180a1002e006408581b915e205e44ce818f0afe018c0a851e386ea0e4c1cd89b9139e2116394826a8daf055400a8013000e0014004818b0146028400b8019021606e45788179133a21141b4818f137a26c403980c3138647844d987db079e09944e486d70fbe26fc8bec58100ca05423efc5670c221f7a817c5c308d91b5e00980150032033c00b89b1133a0da40c783cf04ae1f1413289c9000e26f406191e11366270c085834d06b626ec08a89cd0f36160c39f878301b613348be82a3053e1bfc25486d90dae271c4e7849d0c4218dc81747db8e661cd439b89cd139627242b4835b0cb6146430784bd041a215c45e87daa3c309748eac1ab0c020802422c155002a004c00380050012062c05180a1002e006408581b915e205e44db89bd136226748ea834906da0dc44d989cd108a26fc24991e10c02107a8f0c5110a4a14c429589c51396270c181865f0ad246fa422c56d0c261f7e10684390fbe21bc42251d58316028400a81550372004c00380050012028c00b801902162bc40bc89b723aa26740c789bd1362033c1e7825d04ca095c4d989c90f8a0d4c397807913821f5c8ec81510abe15fc2c08583138626fc4e686610c26083437c87dd113e236a8ecc18f029a47623ebc72f06a6001400385850b36169c2d089c7139e27141c3862123c203643c1873f0f360454365820b0e22476c3eb51e185f21a1c8efc3af232a477640591db91c623828ecc48d0bba475e29580caa3ab001c39387310e661cd44e789cd13960d5c32e830305221fcc3a9880d075e0df41c1811501b2474e3cd91d191921e0a8e7c7270e621ccc39a89cf139a272c1c391cb86ae0c0c8c6c65d238905e60098007000a00240c580a30142005c00a8019021605540dc8af1019e01cc0c6817902f60e541cc839d231a0dd42d285a91666471c394826b134e47348e589d100f227728e6c9fb00f228d28e5c3b5002a001c00981af0402182434f901b23831a0c3438a5ca063150c818426b86960be413583af23820a2a8e4c8d70fe5471e506807914a92cce4fb80791439269e4fa8079142526864d08079134d2bc6067807303221d1c28885c30b96175429785330a6a14a40bd8ae5165a2cac5988a730e5a02f4580865f060646f48df85670ad22c9c5998371079e05441ba806f15e20d4c8e2c29123870ebc8e0c7f311ae20328dfc72d097a21543a98867117216fc26f86b0a37b0974578835305221fd43aa87db041546ae29886bea3470e2c1c681ca9ae70474426879d915e1e726b8cd731ae20f3a197c32b20b106e60aa810b019e005400b807300120014003832f03720ecc8ce813523460f0c1dd83150632085c0d98eb2a333272424a91718c0e195a0dcc013000e0014004818b0146005c00a801903720cbc067919922e205548d589b1026a03148ddc1af1d6546e609a80c4a36f0ce416d827ca35704d406787470a2214bc29985350a5203345728b2d16562cc42b5872d235a2bc41ac91aaa35b0ed41d891aca2e305548b851b58c12)) (q (ReplayFast.packedGroup 6 0x197c181872d237e1f5c2b38bf317d60ea40a28440875312a42aa437f819e1d1c2948535017e02f43b78135165a2cac5788b011662197c0a383030e5a46f43eb91a9165e0dd40948b13069647120bac12302f2006400a80170142062c002817505ee0dfc1d489d915ca2a2c18a831d02c22d7c4da8b8a87530bdc1898319063628444de89a516fa28fa1bfc17507860ecc17b812302f2005400b80a1031601cc00283a906fe26c44cf807502c201dc4e889dd15ba12dc1aa89d306162b0256ec48d078e0f0c394872d0e5e27ac4f389e50c662a1e301865486ff0bdc0398315061e0c741bf83c307662b0236bc3bb07661b5a1bfc18b06fe01d40b08b55150e26d45ad437f94ce2b7c5768ae115ba0d54396837f096d2df60b089b586aa1cb425b454980f201dc4da43a982ea0c648d04175824605e40678019002a005c051818b000a004c0ba854913b22b94545874702c614442978535170e2e2c2b5872d075115260ba812302f2033c00a8017013201cc0048005000e004c3b789b100ea01dc4e8854913b92dc61c683ce8a931234067876f13621524063852b1d662d9e2f1841e96af095410b4549819e1dbc5ab80430a912d5e246839313aa035c4f08ac38b420fbc2364549819e1dbc24680c7158609542a44ac380e215ec21d49e98b361772267cac313fd05d60ba89e90012001400384ce966716642ee46578e6e125432b4b2999f233ec1e74af98b3612341dc83b70aea1774238846d081a08c40ff4ae78e6e195a561c07900ee1f12444c39b071a0e4c44449ff938201d44ff49f7901a0eba2a4cd5b1f723aac6ac854893d305e40048fce934f13cc1fb417582ea0312430c6410c511f7606b8a1c8f4b26e403a89f68a9308441e7417582f2033c0048005000e004c3a3852f02ea0334267c043237505d67dc81af019904f609e807900ee2be209ecb2900ea2fb2091c179019e005400b80a300e60024002812302ea0ecc8ce811f02790ace387820ba3ba0eba09ec0cf00e606341d981810b5616942cf85c10b0a0f1c1dd818b2342267c4f589e313c21ca42b287d7027a277c3d287a70eba1d4c43088670b7e133c28a854913ce1b0c3628ae713d105d6091818d019e005400b807304160e64159817513a201e43ee89dc82eb0acc0c680cf00e605d43eec5a90fb9200e0d5820082eb082c1ce8399072a0e3c1dc812302f2006400a80a10316001c59991cd238e462c39483ab134e200c2e185a502ea1eac8e0869f134306bc7de48038566063406780730fbb047c0bd42c3828a06bc75c42b384160e741cc8395071e0ee41ba8123031a05e400c8015002e02840c58005058627644cf89eb13ae27544e88729069e01e409d89dd0f4a1e9c2d4848d0eba1d4c401880d075e0bf415989e7066214c436586c70bba278c2bb89e88587082c1ce8399072a0e3c1dc83b507620dd4091818d02a605e40678019002a02840c58073000a004c5ab87dd134216a4161817a93430e741cc8395071e0ee41da837513411f764d28a4314562864394834f02761e943d3875d0ea6200c40683af05fa0acc51f83310d861b2c3638a3b148219b42bb86fe8587004c161848d0fba11b430483ef0d3d0b0e00a80170012001402181cb1dda0b0c75f49a183162ccc8e691c723162684394834f02761e9c3a9880d075e0bf45618609040214c415691b49587294403c8a0891132b0c52147dd839607fa105c0cf00e6467408f80cf00e606340c085ab0b4a167c2e385c10b0a048c0bc8015002e028c0c58009000a2d5c105899f13d6278c4f087290aca1f5c09e89df0f4a1e9c3ae875310c2219c2df84cf0a2a15244f386c30d961b1433989d713d20d7c37f420b800e00140508015019e05e40918b5700e646740c681810b8e16a400488890316082c02183cf05523aca3d5c6090d421afa105c25713422d9c1ac813b0f561d5c3ee820a96cf27b403c89f094c71ca43968a6296c71d6c4384b5782460312573c66b0dfd2b0e39481b8954b070c17541b9943228441d58a2a824706340bc80cf0032005c05080a3031601cc0048005000e004c09182f707660f0c18a8319061e0c748ce81810b3e16942d485ab154a06e409080bf15862b9c1d58b7316e21f5c5b74ae796fe2e043eb8b7c95872d9c5b187d716c906e600b8aa502f202840398005000e06e4560c1c904692a96394872d174d1e0e8a08782951b1d5445d43a9827a0aee2df87a711ae219a0dcc18b03720ea41aa813b0f4e1ea43a98755101a1fd41d7828b05762ddc1c38b5687532a3403c8a8683732d5403c8b608247063406787470a22170c2e585d50a5e14cc29a852902f606041ba838f072a0e641ce83a9024602f45528abd03721ca43968c7883732b042b081b9181a09ac6134ac1981e09ac6144abd98d6302c612872d04d52a96621872d187a30fc62087d78ac206e21d4c37507522de45c58b6b15160d3c39682fd096f461409d43a9819a0dd41d48aa515862af45608aab0d0a1ca417e84b703562a4c1a683af0416203446b87d8896f1a7c81443a9876a0ea409d87a70f521eac3a987550eae219c42b87dd0e7e06ac3eb856b096e082c5dd8bbd0e5a133a3ebc20b17711cfe0e581fa87530ed41d883a9069e0d741ac8c3d187e310c6228bb30ad646fc0d5865903f60abc8db86fe873f157c2bc857f138e) (ReplayFast.packedGroup 6 0x28ec093837e88731c9c3998735148228fc06187dd146d0e7e1b48257031e0f3c1c683931432035c51c85a114560da40c783cf018628dc1bf81490bba123c2458a3d14660e7c4f7814523590e7e1a687de86ff06bc7dc437584ae063c508888906ea0f3c39387330e6a29048e58a3e86eb222412b836306e229043958a8b03710b0e0098007000a002405180a1002e005400c812302ea09ac0c78179019e062c1bf836906ea05840b1839f0a22170c2e585d50a4a14c4295843904ae0f3c1cd838d07261a7c25d84cf1442297c51791c115e20b0c52d44cf87360e4c34f8a6301ae133c5148a250d020b0e16183a8887301d40c58a031412280439687d713fa28121cfc07702c605840c58073073e10e439387330e6a030c3d589b514a2294c52487dd8a32225a3d5c9f90e6a1cc434f87ab1442297c8e08ac28f571cd439880d7145228943408ac1134112ee50f80d714ad10e612b8369031e0f3c1cd838d072612ec53187ab136a29545168a1d14a21a0c17e80c3149214645788a4d0af216642ee8493092a291452785670b7e219443388690eba1d4c3aa88e1108622ec8ca89a508711eae1b4818f04ae0f3c1cd838d072612ec53187dd091a1f1406184cf1442297452f8a2f14ae296c28c91c115e1133e06b8a1f0fae288a25dc609236a19cc3d586bf0cb219b44da867f14a629545168a490e5612ea1cfc16300ea033c0c58073099e1d0c50180c31402144c1cf87270e661cd45058a09112f196c2b487db8b7e47bc25e439f891a1f1450287d70e561cb45058a090cda46d21bac18b00e61f6c50689f913720dd44e089b5138a0e7c4e5868513ea27a44e2437593f226e412b83750e4e1cc439987350e6e273c4e689cb1392164c1c182fd0d06187c8ca88e10eba202c44b83af0c920d6c2f4880313650dd64fc89b904ae0da40c783cf06ea0e6c1c689cf1376164c5258abd13961a0c06189c30a3226fc57889c70af22cca578c7290ac21b2c513c5bf144e1c3a55ec7290c1246d433986bf0cb219b44e1867f139a12ee1a886c70ad212ea525c369031e095c1e7839b139e1ca44fc89b9138a1a1c3d5869f0186270c3eb89c7024e26824dfc5930e52124c24a89bf1392159c30f85bf232a289e8ed88648fb7062c03984cf0fb628362e185cb0a4a14c429589c51396270c39687d7138e27f609383a88fb712343a189c513fa272c39680c313861f5c4e387c50fb647844d949fd891a1cd48da86730f8a19b44e189c7139a1cac3eb49f58e621a7c56149e993961cb424687c5138e1f5c06189c28f8b063c4f4439f8e6a19c48da437f8026001c00280090146028400b80150032048c0ba826b02f2062c039839f02c2058c03b837f0f8a14442ea85250a6214ac4fe87dd13f2095c0c789f51442297452b82f90e5a197c1d582c5145e0d245b849f584ae063c06b8a25143e1cb41818a270cbe1f5c1e791bf1446159c57c8a1a8fbb292c4fc87dc8f8b095c50687c5091a27d44da89f9031e2af45108a5d0e5a0eac5178363071a0f3c398869f14be1a0c5614abd81ae28945138abd0e6228a434f868115873594560c1451a0d2af60c783cf07360e345148a170d020acc51189e98af227a2513c3030e5a0d241b883af144e203432e8a078ea621163f982908f8b095c0c789f9143a0be442287c514a21cb41d58a2d06c60f3c3998a0714a521161cd838d14aa21145164a0d942626d44feca1501ae283c4fcc393157927d612b87c486ff01d4067818b099e27d4246837f0a22172c29285310a56280c5048a010606197c8df856713fa27b6032843c86ff123403a816302c2062c039837f14121cb418187431406035c3d289f913da1ccc5058a0786ae46324f6c18f13da17724fcc5790afe28143eb8a0093db1454181872d0b36169c5028a0d0d020acc4fc8aa504ba09944f68a0706a60ebc405880d101e1d743a9875511c21f6445d9195041a269632086b285670c0c39682b28e871234561437f891a0dfa1cfc013000e001400480a30142005c00a8019024605d41358179031601cc4db839f0436095c8f18abd13721d0c4e585310f891d0e0ba818f02460054050818b000e1cb418183ab134a26ec04183630ee20f3c3a187330f0a273406d83570cba14541624abd84ae2a2e0e18234934b0c0c396818f075626ec1b183cf0e621ccc39b89cf139a27241c1868306ae187c10591968f8b1cd430491b50b0b1794100439f819e062c267839f0f8912ee38786f511c2238c469439fa3ae0e7a25bc4bb137d0e7e0c789b7239e12dc4e5872d091a26d44e289a50b0a0e7c2ee458586061cb42c2859b0b4e271c4e78681070e2a2c55289bb05670d2c36582b2954b063c1b1838b079d2a2e1c383030e5a097413289b313920d4c31091de936b12341f78601083926964db818f239e12dc4e5872d13720eac4dd8303091a271428a89a51386197c8df87d70abe27a44e349a5939626e44e28685091a063c2bf85dd0b4e1a7c4cfc1251fd912de246853106ff182420f426b819e062c3a3876f017a02fc28885c30b96174c29a852906fe01d40b084b704ae26d44d2899f04d60be41818c2a934b0e4c13d8aa484d7267c4d2826b0e5a31bc06b8c2a936b0d8c1c691a884d709ac55e834b1856197c8e249a5983e035c61f499f9806035c60644b783162fbc5f88bd917ea))) (q (q (ReplayFast.packedGroup 6 0x173c21d41418e661cc461d835d0ae21cdc61b848904a6062c39a8c390e4e0f3435a88b911761d4c3aa87a70ef221a40a080a70b7e042c0ae807300322c42229c5d90baa11ec2f4841f0e621cdc61b8735187211ec2f68b770bd21ccc61d87270f8a1a1c01a80331452263c0c4852109121e94617856d0c1a1f6c02480ab0ef21dec3be87550eae1d643c8886b114203ec2df864708a630c487c8c350d3e137c70247db8e621cdc61b8733187618341e583c11a02014410b8bb08f4b1cc439b8c370e6a30e423d85ed16ee00cc4c7803514521a1c3e285d90b9e11043988737186e122439a8c390a420624024864581561de43aa879101f9059606787330e6230ec39385c7079a0ee42b8835d0b7e05041d78165021605f4588447b8e621cdc61b8733187617642e7847b0c1e18345d88c2f088a0124036806f131e2aa40c582530ae20d7432287770ea61e9c0a14645809201b44c7818b0f4911ee398873518721cdc61b873318761c9c66f8df508221f1423d889b0eaa22ec34386451866196c28c86b48c8b1cc439a8c3919be1a1c6fa84110e6e30dc3e2847b11361d543e78ddf1bde0fe425786450a2a1484514803516ee077c00787d787d61f2e1ee87aba22a2092343c30706122ddc01a8a288c8b337c6fa84110e621cdc61b87c508f6226c3aa88bb0f22330439a8c390e6630ec39386b50d6619743d58c0501f61a1a23dc7310e6e30dc39385d90b9e171c3258645090211ec244861d185e30c44c78445015a11ca3e2c25104a62ddc019898e8f57033c33f87310baa171c6fa84111bde14342708c348f4b1224055479786ba15c435a86f90ebf22e436bc8d711a91a1e0608a288abf17641e683cb00da02ea299c65b0a3215a435a84b923da22e2267c7bd0977218c41044b78fea22f446c44398eb61e5a1d5c819118a22a21cfc57102850dfe1ed83758bbe20644628872858b0cf413e42c389460aee001884f11261d12159c8c50ebd09ae3e5916707d506e627d83f682f315e4093815082eb05d41a8834d152d05d6548835b1571051e15d814282472c2c03c8af480330ee42e3817e802f006400a80170142028c0c580730012001c0098179024605d40a382f7078e09ac0dc89b113b201d40b0816300ee27444ee8add091a0acc4ef839f0a22172c292853113c2279c06b89d50616274c32f91bf0ace27b44ed42b3891a0f1c0c7857f0a5617743e285a70b42278c4f589e101ae2754188830b13ce274c34082b313ae04941e183bb076608d416787c6837309ac0c5807306260c3418d82c3087205840b18077058a28fc39681b9024a1b5a162c31b061a0c4c17b837507560dfc25b84bb1442285452e85190cbe0b141a989f307860eec1d9823503c6085225bc52513690dfe18d830d06260f0c1dd83b305ee284c50e8a511492146432f82c506a60dfc4f843ab899a035c25d8a1d141e289428c865f237e12342af856713da286a1bac31b061a0c4c29584b7099e26d45108a1514ba1cb41d58375145d133e18d830d0626284c50e8a510e5a0eac1ba8a2c896f14ac2bf831b061a0c4c1e3818f01ae28745078a25091a1f142ee8a230b4e28a434082b306ea285a21cc31b061a0c4c0c589b71372272c39683ab06ea46221bfc23503c6018c1094375824a0c3418986d685870c3413580730a921e944ff82c300ea035c4fd874314050b0e135854913fe0c343d2831b06260f1c1dd82f7031626f44db89cb0e5a0eac8c482c31386146432f82c506a626cc1ba8525138a1f5c8df89c70ace04a425b4375891a26d43e289c50fae271a161c54913fe123418687a506360f1c0c7857f0a5617744da85a7138a273c34f8687133d09ae1e183bb05ee062c18a8319061e0c74161816300ee0dd45af8b6b17161cb41d58b79017e2e1c28c865f058a0d4c1358b4e86eb0c741878319062a0f1c17b8533017e0dd424687c508720dfc5b28b9f17362e7439685190cbe15843ed443981ae2dcc5ae8b6f16ea158428c865f237d0dd61e183bb05ee2e645b08b6d172e1cb428c865f07560b145bd835304d62d42161c31d061e0c6418a83c307760bdc56f8ae115da1cb41d580bf23122ba428c865f058a0d4c56d826b8dae051410b414782ea048c0bc80cf0032005400b80a10146062c0048005000e004c13582c31362276403a816102c601dc4e889dd028e0dd439387330e6a44744f380c30fba277a1bac3750186277c1cf85c30b9614944f087d713fa278a0a3c0cf13a6051c39387330e6a44748e589e6828f274c4ec848d06ea051c4ef839f0a22172c292853113c2279c181865f237e159c21d89da873f277c24687c506fe278c3eb89e0828f2764295814686eb1cb41ba89e686ff12341f7841686eb1234394872f13d62794319825b150d051e4ec848d031e15fc2ee85a113c2035c4ea8393028e0f3c12a81b31f720514759414786da06cc0a38fb88587063c067818b00e61d1c3b780bd017e14442e185d30baa14d42948ae516be2e1c5c58b8900ea01dc32f830301ae2d645c291bf16d615a41c98b8d06e20f3c238863304561a64179426b82ea063c09181790032005400b80a10146062c0398009000a001c009826b058626f403a816102c601dc4fd8a3504ae0dd41b48439079e0e7c1cd838d072614445218a2b1432035c51c85230a4e28dc51f868315e2) (ReplayFast.packedGroup 6 0xe402e8089016d270639a8731138127266e881990e6a1cc41d58699138b13343a2c2bb093d12de3a28002875735146e883c707720bbc70282c100dd0a36283828d098a12bc42285d50b8e1794151827905be157c15882e10a121dfc70283f51bbe37cc6bb8d4507f2003c26d868f07560f72146c659108a1cd439987310e4e0f2c1e389c504d21794151855f0bc21dfc0fe8df51b1635dc0e88ba717522da45a9856d06a60c0c37c84b70519271628389c50bca272439a87310d352726422898f1031271639a8731078e0ee417582ed1383140c34c45078bb2175428385e1082926fe07f80ee8a0f179442284c50e6e1cd439885d50b8e0f2c1e385e10abe1dfc6ef8def1bea0ff463b8c79137e17b434c869b171e141c17481fc9177059420188ba937f171c2ea85050e6226fc6388def1be6135c70249bf8e6e1ccc3988c7b0c1a31da2c2c5e10b09263e2af877f8e6e1ccc398877f131e32e24d2c195222120666e88e05078e0ee440c4585908a16144d289b98e661cc42f289b90c1a18444dec55f17ad26e639b87330e6232e42af877e934b17642ea841f0e6e1cd439889a51bea32dc63b85f1174916161e583c70b0926962ec85d5083e1cd43988df51bbe337c20189a518f126d62178de4934b17b45c749a18e6a1ccc05f80bd0cf9267e3428caa932f1cd4399873119761a14656498f8c222f5a470c7330e621cdc65c85d9079a0f2c1e080bb0432266c5eb80510c2234023bfc7370e621dfa45dc3ff1bd5008e39b87350c161cc465b8a61174a31dc2f8802319b9226e6e991391b1d1dfe306861317a91d6e1ef84cf034d114e3ad877e873f0f2c1cf87310e66325c39b8c91078208642294897839e3622444c01d19b9213e0aa8d1c908b0e7c2af87310e66325c39b8c9108a72f2c3078db8873f1cc439a8c950e66325c39b8c91073e2e542f684531796183c2f18df490870f943eed10d0bbd114e0d887350e62325439b8c91073e2e542f68733192e305432e85e50bc637e21cfc4530092066c3988735192a1ccc64b873719221c9c1cf8c690a3a12142f587dd179606ac60a865d06ae0c0c35a8a0711711f76126860f06b6083432591830fb10e7e229804903361cc43998c970e6e32441cf80130066265c0c58253091202ac3bb87530fb21f7460a81ab1796183c1ad820c8fbb1cc41cf8035148e00cc4cb8735192a1ccc64b865d0fb90e7e22987310e6a32543998c97073e197432d8c15190606ac06184df8bb20f341e584df00e10e7e22987310bb20f341e5839f09be265a3f9c187234d0e7e3988733192e1cdc648839f03562f2c30782ad1c050e7e39b873119221224129818b08a601240cd8735192a1ccc64b8727182a0d5c18187dd148e0a443f987f50ea61d543bb880d0f52029c1d78843073e2b1a421c0730e6a1ccc39883cd028a02fc00c867d1672056c6b147dd8e6a1cc464a852106061ccc64b83570e6e324424482530316114c024819b0e4e171c1e683b905221fcc3a987770f1e203405380f9075e01cc067816103022ce2229c3cb0782085c22947a58a4203f2229c4530e621cdc6488733192e2f2c30785e51c05114e3988735192a1cdc64887dd0bd631a42f68b951086265c3998c970cba196c60a8c8303562f2c22987a4908717641e683cb006602ea3eec5e30fb920666c582ed0fbf0afc03747dd87820f2c398873719221ccc64b8df50c1e085c5e547db90e6177a3e2c5df225e10923d2c0c3158d1e5e3d388d70f1d1a1e3ab889c8abf0f2c1e0821488a704d4101860f009a01c4680416599ae334c1fe8cdc8283227c419406f8e6e1cd439987310e4e30ec61b8c3908a630b4242851d0bd6050451481890612157c5d8824d0c1e192c44d87550f2203f403780490e6205045148453185a17641e683cb0026007c05d898e80df1cc439b8c3708a630b42428735187217ac3998c3b0abe2ec43078727049a192c44e875710d6204444d87550f2222643a987a700de380c32e8c05028228a418481890d0e147406180f902ca2aa22afc7310e6a30e43998c3b07960f042af865d180a06c410a455f8e620504514806f0e6e30dc3998c3b0bb2173c701860d185e157c3cb84448abf1cc40a08a2908a630b4009801f0abe263a0a0c6870e621cdc61b87351872114c61685eb0a3a1ccc61d872707960f043e287a5018202fc6028aa906ae0c0c35a8141117208643a9819b10891e9634387310e6a30e439987a518751f1603786870e621cdc61b873518721ccc61d8bb10c1e380c3d2c65d0f4901be2f0806e8f2f01243988737186e1cd461c8453185a17ac28e84850e4e0c2435a88bb0eaa05040c48779155201a44c782530155050602487310e6e30dc39a8c3908a630b42f5851d0e6630ec3938797028218344c7806d185d01be32c86870e621cdc61b87351872114c61685eb0a3a1ccc61d85d90b9e37d4307860d176230bc222804900da01bc4c78aa902820c241818a290f4b030460246878e6230cc2e785d90e621ccc61d8737186e114c6168687087630ba343c60d07a2377a26fc0410171114e398847b185e114c00985d9079a0f2c26f80bb0fb6263a26fc453002617542ec84170e621cdc61b8733187611ec617860d08a6004c2ec83cd0796010c02080191abe02e46908b11131e055403b8d4518620fbc079447b8bb2)) (q (ReplayFast.packedGroup 6 0x1ad43c7806714c2059c39987310e6e32e439a8cb70cba0064137839f9a96141c047426f8e621cdc00c85d9079a0f2c07f80bb1332013c283839e82cf17a439887350e6e32dc1818733197219741ae857100320f2c1e38ce90fe603fc0cd8cc70402075c5d240678606061c29080f880331cdc39880670e6632e439a8cb70032306c32e91b915ae018c0328bd50eee059c42242438e6a1cc4170869a8033090c00c87310e6a1cdc65b806714c20c24290818900921ccc65c829f04de010426f80fd0f1e1e443a987550f4e1de440c8ad700c601740328bd51332211412584830155137e39b87310bb20f341e583c70026080405c8ba5003a2662121c7310e6a1cdc65b806714c20c2429080490e6632e42ec85cf0bd2178c121826f008614cc65280c315ae0d742af843b0b0a004c26f45338e661cc439b8cb90e6a32dc39385cf0b8e196c2998d630936150c2aa8cb084870a8c00cc3c7078200642f185e1055d08363c98023913e1f4200cc20d00461cc439b8ba5003217642ea841f0026072439d8659048516160c4858484871cc439a8737196e019c530852103121c9c1e383b9048622ac33f82ee8e771cc439b820d174a00640da8735196e019c53083090a4206241e383c1055e066c07e879303621d5c5ea87d10492076a011c067007a008a137c7330e621cdc65c85710ad22b5c0618ca484871cc439b83e516961cd465b806714c20c2429081890e6632e439383c10772033c07c879100861d5419f880f18ba0d441bd83af049e09244cc805f17a908361e38243234a00641e082af03ca178c0cd820c8487073413f87310e6e0f945a58735196e019c530852103121c9c1e583c707721964156808f08561f6412180d100de0bbc33f88ab0026466a121c7310e6a1cdc65b83090a4206244b0873319721c9c07c8d3b1a6234f43c78795001e1d6c3a98759034e15a442a88c10f6a12e4358873b093619fc3f3824304dd1f6604787310e6a1cdc65b806714c20c2429081890e6632e406780f90f1e01943a98ad70ae222ea121c7310e6a1cdc65b85d50b8e3534284899e841b1ccc398873719722f541ad83e51696006439a8cb700ce2984184818900921c9c2ec85d5083e31dc0b283f31392070c5ff838504860ebc40687530fb208343bf847b1089272639987310e6e32e41ad83e51696006439a8cb700ce2984184852103121c9c03781cb01a20e044e489990496007c1d780fb101e274e45e8790939317641e683cb011a02e24d0c80f075d0f961e683e480331cdc39883cd07960ee40208043134208d400c8bff169601d44cc806100be21144dcc77f1b71268639987310e6e32e42e785c707820ee402080431a1a448c1a185591a5e31743648cb08c8b062432248d58f2222f43bc4859994a030c60d47778bb2173c46a475d8eb22162033c0670e6e1cc42ec85cf0082010c3bb8ad711a61d7446ac43b011d234e39987310e6e32e439a8cb70cb6197465280c118351f1e47187fc8ebb1ccc398873719720d742b883cd00322d2c0678735196e1c9c2e785c707820ee46b18d27021e04340ad8cb118ba156419f86c3224609a437a8d8d11a60b7c3ae806f0ffa0bf4164406787960f1c1e083b900ce46a23bbc7330e621cdc65c87350eee32da033c3cd0e661cc439b8cb90e6a32dc2e383b9008206045a5806715ae1dde05f89a100ca018c652884517aa196c0b3c6131c05019e0c280430082004c02487330e621cdc65c8735196e1c9c1e583c1077215c41ae88190f4e1d4c3e6880d00ce2f540b38ba5060e09241d7838507020dec5ff806f18ba08d43e381b504ea076c0ce8c1a82cf1cc439a8737196e00d40178c771332092c0b340678e661cc439b8cb90ae2061402488190f4e1d4c3bb804100260f2c1e083b900be019c4cc8845090602ac123824f17fe2e9411a81e50429059e39b87310e6632e42b884870e4e14740c388670b7e1644655880d0eee0d742ea83c70156029c009801f02ce29841d7874705fa039c03748bb8bb2173c3d3881900921112455c3090d6203f4460889990de1e52444c7370e6208cc31b485181ce1d1a40cc35d0285059645d81651bb210046ee48038e6e1cd40e685ed0c1637e23d7c75903121e5407e477b87960f1c401474b8bda22222b3c28d10c9141e2ec84d38b9e10f222bc791117a21a21f2c043008200621d5c7570ef50a3647187ae811f211439b87350e661cc439385d90baa1964146867d04fe0ab415189c90bc2141c6ef8cc11aee37d4007808f1bde10541fe8c6d18f231dc63d85670a3212042f681a70f6a1cec41283ab0abe2efa1d5c24d06b61be446a88d90ea61d54433889910ae16fc32384b908ae134c1f2408f8a0e0a3439987350cfa0a8c04784a9222613ec1d54507851a1ccc39a85068b0b03f43cb8142811f0a3439987350cfa0a8c15689c904fe16143988df31ba2023c34c869b099a0ac413787ef0e96214425185370dba1504704408f9ba2206470283ab01fe031c4c784cd011e0ac4137868f0fd219ee46488aa811f0f340e580eb011e19ea4c7c3cd07ee03b4048867b823e0062283c67d055a263c422428d851a141c2c28845137219ea4e8c32b225927260ca81991add19ee6ef84c5095e179433d8d77001e37cc6e88199139203fc0628089139f0fe41ba83dc811317641e683cb07e6) (ReplayFast.packedGroup 6 0xfd2030c0190e661cc439a8cbb0bd61ddc2ea85cf1bba132c0308ca687a305942f180190e661cc439a8cbb18f617ac27d85571a810186399873107a2018464b416587ca1cc439985d908e6175420b848118f6178c0b244818bb21ccc39885cf088a238464b43e58e661cc424083e51699120639987310bb20f2c1e684730172266c39b85c708da328403b8d19089e18d4691447380321cc43998735197611cc2f58c7b0bb217542f4841488e71ccc3988735197612e426f84b904a201ac39887330902266c0c580130b0a21bc3be80a9015611cc45188170faa1e5439a8cbb0b6a2ea401a87a514c911ce02480190e661cc439385d90b9e192432584730a6637622dac0490e661cc42ec85cf07960f040ef819b088a086464b805117ad161639887330902266c25c875500d6094400987351976006439387d31142192430e8759036a07bc5d4830703b9120625c80130e661cc439a8cbb079a17641e580b7006600c45d48a65060e1cc43998061192e1cd465d85210092017402f8ad917ae15bc3af406d8ad61612035c0130e661cc439a8cbb00320f342ec83cb0b7216d424484811336325c05b8033006201b40358049175229945eb8ad9060e1d7e1ac858484a30064399873104a2094c5d48033133512e639987310ebe1dec25c44738e661cc42ec85c70c3a116c2398ca08eb317642e383cb07721d623bdc0f50ef51d7e3af877b807217641e583cd016e1ccc398806100be26e464b475f8e661cc42e383b9079a06045a687370e6a1d5430581ef005e266c68887330e620f2c1dc8075046a30023aac7330e62171c2ec8d1d0eaa37aa3acc473047a1d4a3abc23d18011d56236845119411d4e39987311942006460086230e661cc46508737180218ec03c8d228e9721bc3be40a784a61224053473b8e6a1cc434c468593361d2c5d445578e661cc41f2804300822d344278d5c8a6710dc2228c968a0f15546ae85431965137e18383091752134e01a8a64897303fc532448398761a7c051439f89f603b20b3c1671089028e3998731132e028c656426f90de1eb2051c0d51a99019e0338ad51576044c542406780ce2c940878c5a811f355c6e5832b1b35019e088810d1691006600c85cf00ce09bc0474067878200642e783cd0e621cdc0338ad7014605443998cb9024a05e462e8cb10d921b84709426f8bb2110209fc04502a1028e398873700ce2b5c3998cb90e6a32dc32d865d10b1019e00c87330e621cdc65c8735196e17641e683cb078e0f041dc8067019e028c05d91a91332298409f8845009e331c00e8ba5011e341432e8c1b235e059e3bf8d00827f176400c84d281471ccc398873719720d742b88735196e004c1cf8ca504de028c53085210905028e13787330e621cdc65c835d0ae2061c00c8735196e1c9c2ec85cf07960f0446980c1183604fc3d487ad0eaa1d643fa88dd01461be40cd821902cd09be03380cf00321cdc39885d90b9e171c1e683b9021605f45a5810f196209bc53088d30eee34146f1843d086221121cfc067019e1ccc398873719720d742b88735196e1c9c2e785c7079a0ee432d85190972042c0be8b4b021e32c42ac85550d86126c37a88d90eaa0e7a25cc7310e6a1cdc65b85190e6632e432d835d0ae2061c00c87270bb2173c09f87a90f5a1d543ac885711ba12f437c843d108a023c21b8d048907061c18480fd0f2e04fa1cfc857097109be39887370772171c03380cf079a05f45a5873319721cd465b87270baa173c290830901a632ac25285090aae19fc361826f0cb2132a137c35d0ae21bd43af86b080cf00642ec85cf088a1cc439b87331972019c3a988450f4e15c40c3801907960f0440c8055042e2f520b4c5d90b9e0f2c1e0821702cf11043bf8844814719741818290814317545b3409d86ba01be2b881870285019e3988737030e1cd465b878f00ce2984290830901f1019e03388d30eee352a033c0190e621cdc2ec83cd0796019c4cc80ff0175019e39887350e6e32dc0508cab0a2a219c3d88733197215c40c380190e4e019c1d182fd00de038c07f8b4b0b2216fc0b680a3013e331a033c8b90e621cdc0338c1b0e6a32dc0508cab0a2a0274433880d0f621ccc65c835d0ae2061c00c872707820ee41d788d301fe1ac4342806f01c62d2c2c8837b0b7e317413a833f021609bc0b480a3198d027639b8731075a093c1258ba517aa1cc439a8737196e1c9c46980ff013a1ad2050c7310e6e019c60d88b9101a1ccc65c835d030e006439a8cb70e4e17641e683cb01ca039c5a5806f05fa0e041d788d301fe030405d8ca513321464127824b0d6a2e945ea809d8bd21dea033c80d0f621e3c39987310e6e32e41ae818700321cd465b87270bb20f341e5865d0606019c53081670b5a145428e8cab18ee0e7c07280e7169601bc1c083af02da01cc05b8999013a02821cfc019073d027639b87310baa0f1c1d2824f013a2e940b68035169603943a340a18e621cdc39a8cb702ce147463b8515195616b43c7806714c20c0c40687b10e6632e41ae818700321c9c67480e501ce2d2c0378381075e05b412780a1174a00d4663426f90ce1ec439987310e6e32e42b8818700321cd465b87270bb20f341e5868500de038c5a585910b7e05a4039809f016e26620b3c7310e6a1cdc65b83030e6632e432e87271172)))) (q (q (q (ReplayFast.packedGroup 6 0x12aa044c3090a4216fc22b80f880d702bc0f8803a80c301ac020806080d7173c2ec843d00c21ccc39883cd0b9e0f2c1e08c97042e2f5c0b38055027e2b62032c26b037d018668881650e661cc439a83cd0bb217542e383cb078e0ee4032806b082202e44cd8089021201840bf80e501c630ec34f899719c6026c0218d0680c30594032806b08220f3439887330bb20f2c05c899b07722d3403a8c01046a1ccc3988b4d00ca05942ec83cb079a01ac20880b9133601dc65083ef195a164439a8cbb0a2a01841e385d501120424079807518020064244818b0eee1c9c2e783c105be070c1578ba9183a028405f855f15b22f5c1aa804d028e10ec2b78c968143018439887330eee1cd465d8ca70cbe35e40ce89bc81131cc439985d907960f340b2806500d6104405c899b00c21ddc2ea85cf0b8e0f1c1e083b914ca022411e84cb003a032c5d482af03f6090c05081810a122d3405180751876070c60040a180c20f1c1e5816500ca01ac20887310e6629942ec83cd0172266c044823d003a2ea40fd81b50eee0f042e785d50996032c157826901361cd465d85210612062c2e383b9019e0b7c07c8c3b01d61e343c8817f11c622f408587fd0f520b241d083770276317c0908ad881131ccc398873519762994290830902ca01940358411003217641e583cd0172266c2448253031617a439385c70112033c0dc80f90f2a21bc450820c81131cc439985d907960f340b2806500d6104405c899b0b8e0f1c1dc8181169a01d403b8c0119420fbc656873b01a6028c6658c3b003a0bcc0e18ba880d7019403081650e661cc439a8cbb00320f342e383cb078e0ee404485ed175208040198035133629940358181169a01d403b8c01194243ec1f7848280d7006403083cb078e08040b287310e6600cc4cd825100d6004c39a8cbb006a299429083090c8a137c393818b01fa1e5443788a10c8e18740fe877707820ee405090fb05be1d4c15783ef131e0312050c23b0395022603280610e661cc41e685d507960f1c6ba808914ca028466e81090402058c44b8ba881131ccc398873519761484044416380c2058c3bb8df90e661cc439a8cbb07960f1c12182df1bf6072435382010112134a0b1c7771bf235d43998731078e0f041578dcf050e3072050c0ff1a82155c0b48df481130284009806b0111028603087330e621cd465d8019079a17641e583c70172080434240898e661cc439a8cbb061201846ba8cbf07f2259c00c872719ba03f412887951bba21bc00787d31142192c324861d07ca177c0da887b10e6077443188c510421ed41ed8611034901960b283e10e661cc439a8cbb003231ec24285eb0a3a02842038833113e1e4c0328cbf0112299418480fc81131cc43998089183a006439a8cbb18f617ac0508065197e3374242851d02ca0f842038831117a21a439383cd0b8e0ee407f80c1017a06046a08ca715b22d340b1856b0b7d022605080190e661cc439a8cbb18f617ac0328cdd00c232fc3bb8df91aea121428e816507c2101c419889f0f2620d443788130e4e0f342ec85c707960ee4181828901fa299407f81811a82155c5a68161016e0ebc129899a80cb1cd439b81650e661cc41f983f50c16006463d8485197614741f085eb080e20cc44f8793106a21bc450881311821ddc1e685d50b8e0f1c1dc808903022d340c283d109f20194670810919c6299435480fc80cb1ccc39885c707720f340c08b4d030a018439a8cbb00321c9c1e381ef0abe0bcc5eb8c3b049a0bf41c0864b075e1dfc1048359040a325c56c806519d90f4639987310e6a32ec00c87270bb217542e385090cfe1acc1d6820d8c921874238408982ca0fd43bb85d50b9e13ec11e84cb01fe022406340a18e661cc463d81650eee1cd465d8019079a17642ea85cf07960f1c00980b91336062c129809b003e299408483f507e613ec07280e7169a30ec26582fd0702329c0508cfb1a0a12c467e40a180321ccc3988735197617ac24280610bb2173c2e383c10772010c2af8bd708e2155430e86dd231e0d0c1a68c5e80c31ccc3988735197600641e685d90b9e171c1e580610172266c10680a118f6178c2f58d1d013633fc1e880430a0e37c2050c5d900c2028211eccd30eee338439987310baa173c66c84cb0962329a106cccf00c3066c39987310e6a32ec00c801300c2094411e803300622ea453285ed060e12e40c48521041a03f211ec06100d6094400987770e661cc439a8cbb00321c9c1e583b91336062c24085ed175200d40f28a65047a3634184852101fa1914693879509be21bc45084730c8d08f6398873300c21cd465d8019090217b45d4803514ca07944cd818b00d60944009872707960ee435786ad01fa19143ca879110de22f445087790152137c323861d047a300410f8d8489bf01240b444818e621ccc4cd818b00c201ac128801303361cd465d80190e4e120430e8649113a228c44f88170f261f5425c8ba9006a299418487a489730c1c0ef448182ca018420883cb07720f940f2823b038d0f966fb8d1d0e661cc41e583b907ca3622030c01302ca0f8439987310e6a32ec00c872707960ee463d84850bd61474203883510de22842f18d1d00c2266c01d825303ca19246c484738c3a0f9610f875680c3178c399873118f60f342ec83cb016e01841e8c16507a2) (ReplayFast.packedGroup 6 0x13341fa4a09899a0fb2503c0091c91281641f88b2940714dc25684cd11c527fe27d81b907ea12344ff4a01885e0f7a4ffc3f5095a10344f049fd8e820dfc41d881693f712ac25484e713c127d637286dd13e30d9438149ef86d61c0a17ac3110d790bc617a83b305e127b6089808293d7102420689e1095a12ac27984c10bb927a60ea81be93cf12bc25549e5898612aa40bc3f9102d278e29b84cd095927862a5854f0bb9277e163847493bb45dc3ed485d893e2134424883b222a109442e83d893b70fe41f949d988a2275e41683ec93a310a44e4c713094126f641683ea937319042fb499f8456266e0f581c690cf150c43349998c0207224cbc2c111792656212898fa22e0f6a438c1cf10e1238e22783ec91c3113c1f348d9858e43fa46bc7b3075d234e88c84288fbb1f741f548cd885e1f12465c5270d79232688b8424918b003c0038e58917b0a1c87e48bb8d1a17c40df48b987fa0faa458c0ff007922be15881cd039122ae0f281b2914f1a9433348139026177a452c451084a44641f6489fa2aa127a44ed16d096d226e004916a912f45ac3f790fc91270cd413d433b861a0bba19bc33706760f3a448c5350195223e11581e1038d222e87e86670f5a1f9a440c27f036521fe0a780cc90fb10bc00483da90f70ffc1f548799c7200247bb4873891e21ca40bc81707e521ce1328ae690e3001c0d2486f885221ae266844707ed21a62a183f307ea111c266886788521c4c3fe48658466071a431c49f228a43f242ec3f910b3111c1f9485785be072a42ac21b038d213e00581a4906b21d4419c67b0d1920c6258849e904f03fc063482190da23aa40cc7df0e99205e2238424902b0cf413d4813a29e127a408c73d22160faa407c713084d203624f915107bd202e21984249013109488b83d8900b1f8442047fd8a86128a3fdc45107d91fd634784a30e0a14dc3724089831202223f9c187232501b628d806c8a9315244ff42098a360822090c72b02411fc639a91b48d6b1cb435a46b38e5a1aca387c7290e1d1c4639487108e1b1ca438646b18e5a1ac20d2c195034906a60ca81a8834f06540d340ab831602aa07ec18901f903e60c480f881f7062407d46f58e561bd237bc72b0ded191e39786468fc7205c3fd47b390de1eca001c80900051f8640487f08f4720243d1478b90121e2a3d0c8630f411e2643187888ed7218c3b5476590c61d923efc89f0fc51f6645e885c8023235c00847d591ae20123e8c893114d1e7e449879e8f9f22bc4454769915e1da23dac8c911011d8646487608f5b231445247a9918a21fa2efc87b0bbd16fe43885be8f4f21ac2df47a590d216fa3cbc8670b7d1d4643285be875f204c1d7474d90220eba008c7510021000e3a680028e7b1cf4001416b830a05aa054c18b015109c60cc8270837f065c0df41bb832e06ea0dec197037905b60c2816c81cb169407241678e62059a09fc733027d1e5639a91aa83f7064c0fd41438326050a3c8c36116ad028e1ab80a2814f062c0534179831e05e23c6c313234902ee0c980ba8173064c05c40b7832602da0a8c18f02a106060c6818082fb06340be46558e6e1952329c7370ca5194639b86508c9f1cdc32747038e661c0a360c7350d811c9639887248d7f1cd435f46bd8e6a1af235dc7350d751ae639a86b882f706340bd417f831a05fa391c7310e451c8639887208e3f1cc438f471d8e621c72380c7330e011bfe39986fe8dfb1ccc37e46fb8e661bea3bfc3af101e1df645e87ce8ef718fc22386388eef0ebc2df8b6310291dd640583ae8ee30ebc40b88148ebf11a41fb4475832e44fa237c5df220a224211fc4750b8a11ba11cc239076a08fa3adc8e30fc101960cb80648eb306648a346858e0e1a120d1c199050e068a3abc8630ee91616399873117be2ff45fd8bdd0d8e16146c947558d4a1a323a9c3ed0d1a20ac3a4c89311611cee44988cc8df3361410f8dbc8d5f1ba40304273833209ca356c1950eb514ce2998d2e8d3f22bc44843d1a206206a17ec60d108909462e785c70ab21cdc3998e0105fa0f4412846858da6192e88488ca8c93066489645b98e6e1cd46398caf0be22e820e0c1c10b6b000c3a487c88b0b375415e8d508adf06644e845678bbe000c3a4887a8907120c699889b0582361a20cc7370e6a1ccc20c45578da64604251453387720f1c1768d231a1a34ac68987070fbd141e1d087370e6231343108c4e89bf0fb4001882711921cf2269c7370e6a1cc45ef8be917ca2f8c5ed86830c3e382a242c8790945120e44d82bf058e34ea240d149037d11ce383862a88af2324447441b90fa177a20cccb5174617c463a44078e66211462486c5188d0f965d6861f17550f4668184331c010f365da86c717a50e86312862300310bf66b085471c1d0b260cb917280f301dc03c8afc85131ccc39886df02621b72135c29f019909466458c890c1e2f0a126c8450e6e1ccc63e861f1782183c63f423d827a2652106c1550106000c89487708413061c18280fc83f7097c05b41698c52109441f889482cf16743924105820a032a0b2c2dd04fa0e3c07541638832174c20d41478e5e1922072c19101ca06020a1c497016d04fe33c857d0dfd04ee39983170cda1af2090c35d0ded04262df856702d9038e0c5804f0ade050a051c72b0ad2198437c40a1898a)) (q (ReplayFast.packedGroup 6 0x2d6c2fa424985fa377c39b85d50b9e1a9432d865d1c0a304460b83fd04910bf66ef87370e6a1ccc2ea85cf183232d463a865f0d4a0ff46518e05049337bc88984ca840b370400c85e7035e17642e7843b0c822d340a0c7370e6a1ccc6478c8d0cba304a030c543094100666dc8b4d1b7a006403081410c4236e4320864305fa11cc12487350e661cc439385d90b8e101423d8c7f17f22e4c649894d08e20fbc04a83070d32321c59b86810a2a163c0c283891af61acc45b88c323b61dc4387820516dd101639b87350c1636f46dc8b610283006417e847307c236e439b87350e661cc465a8c9f17460c1c2dc867f0d320fbc63a84190a3a1acc45f8141080a11ec647440588fe10bc20245b98bb21ccc39b801905fa327c39a8cb500c211cc6dc82490b9e16e42f0843b191e26d43408ca921f210bc20c8ddc8b731cdc399847b191e1ccc39a8737196a01842f389b50c161a041f78ca880330bf42398db9049236f439b87350bb2173c21d85b90bce182c4c6801914a62d346468c7d07de32143408dc494a71cdc39a87310baa173c34c911307de132c64e8c7d193210bc32d8de2931b0fe42ec85cf08761cd439883cb078218344c6869907de0854126498d8c1e18342ec85cf087621145bd898d1c26379c5bb8d7e931b1ccc39886dd0a6e108c41b91151b422df46b645b99b7a36e45b185b90e621ccc36e85370bb2173c21d82fd1b722d3439b894914a516e600c85e10bb2173c21d82fd08e636e41248dbd0e6e1cd42dc898d169e2dee38386c51af626d40ca8a528b7300642f085d90b9e10ec39b85c72226154c2dc8ddd1bfe10bc3628c888b73173c2e391130aa61cc439a86990032176421d87370b721b145a7cde7169e35fc0078c8d17222dec2f883da8b731cdc64d83ef0b712c2e29b8a53a236108a17ecdbd0e6e1ccc2ec85cf0876294c42282fd0c3e323a529c5d90b9e36f422a8db90baa171c1e583c707820ee4217843314a6010459442fd9b7a36e42ec85cf08760bf41248455088e11cc39b83cb078e0f041dc894907e60fe45bf8d0b1ae20dfc0208b0a96ff17642e7843b0e6e2dec6d08b7d801e0f6a5bdc94906e92de654687a485fb187c17e4b77801e065420d87db0f7e44540d4866107b911ce6de8da704920f041e582150bb2171c2358db90e6e1ccc2e78473179e327c308843b18fd11ce12483c1079608542ec85c708d636e46de85cf16ee184c2394b7784920f041e582150bb2171c2358db91b7a1cdc2e78bcd0c1a11ce21d824c88df11bc2394b7589620f72224d13506b71fb487e42499b7236f45b38b4d0c8200642ec85cf0876178c2f287370e6a1cc439385d516e632345c88949060e17c4631841516ea330c5bb8c810a3215a41248e110d621a6446090f918fa164c224886c84930c1c383870b14aa0d6c1248a4696ef378c257837507b12dd639b89490e6a32342ea85cf0d4a2dd432d84cb0fb6444c88a83d91bc92dd639b8735191a196c6404b738e6e1cd43998c8f172617b46494b5996b22eda5b8c65d226606a25b7c7db14aa45dc6fd861b0bc21ba47084b6d82aa04745b5d1d301c12da60cb91492285155e3838556890b136c2424b678bc636ca5b2c75701052b0e58d8b0501aa26ea357cdb91b7a2b0c357801916c717845b0c6411b651abe6e58ac30d5e3702560cdbd0a0f141c5604b5f898a12a25aec6f30eed2d5639b87350e660f2c1e08c6318ce31945ac865d0bda2edc5aa8c0896b71ed443a4b598e6e1ccc631860f18cd2d565a58b8290871a044214b2b8e661cc42e785c7165520d6160883496a736e46b6820719e92d460f2803c969f10bc6f34b4d885e36824eec9dd0c352d2e0d58214969307440de4b39a246231a443c74f110d2cce69c82df22c12cc61588b2d84fe09e2595c6df0dba0cf42aa4ac3958636f2344c6a50d112c460aa808296170f2c1e383c10772003c00691b0960320b41f44af98962204a578c73b0da52bb62ea85cf094a132a574c21f03792b9636b879695c306642ef4adf9b96440489a914b1b5a2b762a084a295b71a943454ad9832e21da560cbdf0e6e1cc45608be895af0af43244ad589760f6a563c00f03492b0e6e587071b892b0630f8be2931b37fc3838dfa931326244c6807b12fd2af63db9103037d2aee2e383b9012e0114074817c955316d40df43e58e6e1cc41f24a9783ca071a548c9d301f91ebe3d783ae87cb2a441f28bae95230e8439b8731179a18845e84a8b87b61eac1f44a878c661c921d6c18b0f4e1e941d589d301520eb407e4a6582a20da40654a638afe0d8c0a84a618ae6156252fc2390476095c0e44a5d873205fa52dc52b0a460fc252ac64113ba1862529cd151a2e1772528c5510955293e2278424949b0c2c1774a4b87260bba524cd411a7e0f3a523c6f50dae27da522c42f07be109c521c4af0a6e12aa520c2b1039128fe15f81be947b0b1c0df4a3b899a28e625784a8946f15442564a35856243fa517c2c104e528b625b879f022d0d9e1b38255079d27be37286df0aee27ba515c2bf21f928a63528664944b10cc2178edc944710cc2178ebe94430a644494a1f84c2194a50ec1cd056206fa50dc6f30ac61dda50cc0ff0071285e26b83ea942b123c1f94a1383ce071a105c20b0e212846201887c941f20ec2134a0d90d61ff2505c49f07f2) (ReplayFast.packedGroup 6 0x1ec60f781c68f0f1154214473788521c4e38984a28e6b21f421788c88e67007447b4731872a03a42d2818088430e542d4823f08e2060424680e907e9020e214842101051c9e0c9819103ca00da37cc1951ad206646cb86af831e06443c346ada2a21282321c3f9007d180626c91588beb063c0c880c68bbb123c318825b0ca917661f4882d1109175624a864e8b9f16940bd45c781c20fb42dec78b105d16e638a86988b0b18dc31e8873038d04be1c7859f025e05f22bac5470851157e34a82f48a6b149c35f45338b6616ec2de86c706fa291a28ec4fd0951145618d87f08a0f0c0c32e86b080ab168c02a44d3812e16940748395008a05f202ac3970d2e1c82028c051009e01544c34051952601444bd44cf83aa17e444381be89072b9c198c5e10e0505ae1bd872b030a163408985630d9205ac3d8828d0dae1f543ba86f505060cc2240c14b018911fe28183f6813f1ecc436809f02d511ee29a86c088e715d42bd84aa88d7172c0a684c3019a031c18a87468847458c8e8808310d603821b3c2d70391006600c8366883300644f54407803227fa202c01913f50f9600c89e0866f006419b43cf80322a921e5c0190bb90d1e00c83ce868b0d141d88346878f023c5a343c1821e2ae21dccbe717d21b145f04341801e0f7426781a6860f07940e442fd8b2e0e245134205840a0f7a175d1db0e210a265628b35021a311a128ca6915e60444577424d894a1552124c7b50cf617e4457868c840b06541ba4141832e1202091c2bd21f9023e62c810d15a5006600c8043011e17642e785c707820ee40918d571b9615641a1854708761ccc4228c8b0d8e101a047cb4d1b7100666dc8cf508660ee43988737003218d4223808f07820f1c1e587330dbe048c19e8d830dba066458541238e621ccc36f83210dba14dc39b80190c6e086c31a84470b9e171c1e583c707820ee489185551aae0cfc463888902fe34448b28b32811f023c1e083cb024608642ec85cf08821cc439b80190c6a111c39a8733078e0ee40a082051c1235f4684800b040e10945e48bc716e220da102c3c1079608645a985d90b9e110439982051791050609187370e62006431a8447028209246ba81950f8909261e083cb043217642e784410e621cdc00c8635088e1cd42f08e031af2378c682800b040e10945e28bc7106e44cc88a81a516fa0fe44014141824617642e78441049205046e5424987820f2c10c873316a62f220a0c5d90b9e110442287370e62006431a84470d8a108c41b913319ea0f041e582190bb2173c22087370e6a35b45a98bc5178e17b442741238bca37040918140848745dc41b4123824617642e78441011e2dcc6e582058dd236e20a0c08f0bc617642e784410e621cdc00c8635088e1ccc6fa8dff0dd225343e241238bc636cc0d781ad011e178c2ec85cf08821754091820503ca107c1248140811f0f2c1e383c10772023c2198243165109266dc8b550bd60922121c42f011d081639b8731003218dc31a809307961cdc39880190c6e0ee411a4123839a179439b8731003218dc10d8635088e380c6f1842f084a20e441b9103222a284467081e5037a3632047cddf0862340200cc2430032175410286010bb2107c0f283cb078e0f041dc8b390e621cd410285d50bb200643008415011e0fbc34c86ae811f093412180190baa081430085d9083e07941e583b9046e00cc20a81af035a11ec399873107820fdc0918abb008a09e419f86df04a2023c28341238baa176410280190c02090c20a841f03ca0f2c1dc8237006606bc2e383c707820bf41758289060e06e40c082f304f2120c299834113121be409180770b090c1e10280190baa18042ec8243083e173c01a81af0bca132c06542eb840a00642ea86010bb2090c20f81e5082a0fdc4e083c707721cd4398869b05d6444c59584cd15bd0bf6023824d848600642ea82050c02176420f81e507960ee411b8035082a06bc2f287330e62173c2e383c707820104021847107ee032c2658aed222606e436e82f3068609e4299808f0df2134a121c205003218042ec85d5082a0f041e582151b7a090c0218b53008a0932121c7310e66090c36e85371b7236846b6842f032a447a121c3c10796081400c83c70c0207f439a873107720d0c35786990d36090c1f790fb011e2b02126c5d90b8e0f2c1dc847104760f92102cdbd040a178c1e083cb042a36e42ec85cf087617846d0842f049a0fcc6e0842f0bc60f041e582150bb2173c21d8019039a1cd4399830717922f1c17e8d6c860f17642e384710bc601045a9424d8bb2171c2358da704990bf6007865d0cb61ab2102cdb9040a0c1c6f0420585fa190410242fd860e3772102c2050bca17642e7843b0abe2d3417e43a1832a003c88843079b7a08142f2855f085e17642e7843b16c20bf61e587370bb2171c1dc8bc516a60104238823b049a0e845fb42058bce2d9c00c85e7035e17642e7843b035a37041028e011bc210bc0a082490bd62d62124c7350e66324c3078bc6840b370400c85e7035e17642e7843b039a1cd41028ddf04920c1c1fe85eb05fa37bc68088590862252c3e243078e6a1ccc39883070d4a381434c84cd080a177c41688e11bde444c57c8df2880b24ac32e8946860f17e44a28b5a85fb17642e383fd1bde0fcc020847084931cdc39a824912ba))) (q (q (ReplayFast.packedGroup 6 0x2aee25780cc8b5716ac39048a78962229a552c8770d3e2182427c207109d2a2e26d855694a71c5431a4a478326064401c4a15899a03b21cfc18d03220e7a4e9c6e913b9269e07c89d3134126261ae86f4930f12bc064494f88060ff466a4949866a1b7a4a1c1ed13f600fa490c491124106b618981ac86a7100c35283dd06a617e2126c5730b3209324a0c5450945245e1a3833305dd241e20883f283f700dc01e849703f524161af827c91ab114426f485987860eec1858217036520c601e80370a4a125c1e5481f87fa0fa23f1c2530912051a287c3090a4203ec46a80a88a17143c2e1850a8a0b1494282477b80ea0e140b641ff861a095c0e181fe8e6b0c2435847198b56060226ac73504fa13541c7817f09ee1c6239ac3950e6205fc38cc59f095919562a284a08c3714ac29183f48bbb156c2ac859b134d12ce2e085cd08e1034e1078211068d00a60cc906120b210bc0cc885920b2178c82f85e520ca253c0698029038e07241c980010bba0fe420183f51cbe12cc5a883df061e039c25882ef09f241722eec19920b2034c00083db09660fdc25ac447120d12ce40f914b103619ec0cc885920b2178c82f85e520ca253c069802903920ac4266875520ce13e4418905c893312c422cc49f22a20f72215c4d307ed04fe1b5813e86a712ec4424163a3860a3a014c1990052418c42c894f03ca397c0f3905f039a418482c84031372221425d8a108053066442c894f03ca397c0f3905f02c600a431c844720c21cd482c4029929e08c40144163929e034c42c816303c2079c1a4c657142a2b9a0b1c94f01a6071c12d81630c620fcc32b85e310b1058e4a780d3038e21642f1825b0bba0d241f940d3929e2164069816303ca178c1a9886509660d2432a849900750d4e0cc9061033221644a781630bc6417c0f280d320b600041a985e50856071c8329059043608cc1fe906307b6190440d910b0f6a115c1f585f30c4e133435186a50e0a1a648334353833221644a781630bc6417c0f280d3038e416411990630c8210bc4a441ad86160722014c94f06a6070c01441638332397c22c81ad20c6253c42c85e3148e058c4a1865103c212ce12d81c688b3066482d898710b10d4e4a78859033207840f18d82835b066482c81991cbe416c42c894f01a608cc509905f080200040d6881b07b601040ecc4311d9106b60cc905b10b2253c06982331426417c20081c7039a442c3da83e90ef617da069c19920b636646ca8859032a3cbc52985e50bc64194830905f20b20ff40d6861b1cbe058c48b87191036207c88587b50fa20fa422c844b01a617e42f981d90c1e198c33284b3096a0d4c14587e30b7d034e0cc86a30d4a034c83347198332284472f40d3929e0664797800122161d841f483eb099a1a6434e871b0e320ba47c08181120a01dc06980268c37253c42c86f9152e22ac4c6888f04620aa41a341ad833221642f1905f20b641641fe90610bca41944a78a530002080c0d689411d9210dc1ed892310362074223867b0f9e186c30c86e90c7e41a431a87050e2a072483382b115b5250642c81ad0bc6253c529819920b608441078a8b02c626246c18231144e07147c082e7128126260cc88590bc6417c82c83fd035a1794832894f131207224a0c19910b2178c82f905907fa1794832906709c21a944a089451527149c35c4989929e066416b83111312419a545c859041e08440d681990bc6417c2f29065129e294c82d86f9152e07241188347061e0b5c16a8311006e2d448338f810166138435284150a4a255a543c4d9093d294e0cc8f2f20b6418c22d88590bc6418482f905907fa10bc4914a4790b206642f190610c82417a513c2e50395193e247864e930f10042f1905e912b2d9444a4901921a261c48049ff93d627ee18781c893d700dc0a18b5093c30fcc1fb85250a11274637e87030b8215dc39286e4883f107c1fa49c1873a16ac0bf49b5895e032a4cac5770e012636455830b060d23be15281b28e6723bc399891293131a944a249878cba243a4a7c199032e40d2491c0011515248612c808d016d18961fe83da8c47188c49089230c4a253a490c6210c3e2482494c59d0db61c82311c95112c2188c494497b8b4e0e5c390495f8c6a253631e894784b62b9a49bc6410c3124be21883da9257169452e46698dd219a248fc54113a1246657286f4920f00044ca48f78ec2206c1ee48af88060f6a441c5230a190d2624a865485f314c4360409b8466072a014c8af06920ef442c81990002065c2f285e3206a36546cc906520c2417c82c81cb0392086c0e681af035a079472f8403013608cc83186510c8226e449b891b125e221444182f90eca12ec34f802907b60f74313847d049610d4259859307061dda04dc3bd076208ec0cc8f2f20be416472f840320c2111c0008451085e284482d881b07e60fdc3b086570a4a00a431a841f013601dc2d184931d92241c0218a5c919343041ff90b4915f066442c90590bc6417c8308197206a07240f28e5f0e6b100c39a488985521202443c50301dd110e2458470887f110c2e6843e90e7184c4a489190c1e2532309c6130c22183448f46139236184c4af4859832a066480548458d361a8429386c08edb0acc3b6483787fe0f6a401c5a7150d1fc62a087368fab13d425645bd8b7a037a3bfc77f03b5) (ReplayFast.packedGroup 6 0x82a1d3c18d031e29f42cb872b032625f40c183a7159e094c24487710eee230c37886b4874f06340c78a7d0b2e1cac0c9897d0306176c1e486530c3a1c4447388eb11da2a343b886b5048e1bc454e886d0c6211f456443258e56063c0c9897d014a06340c185db0cfe0c942f486b3116e230c8ed87710496091c1298a95153a2b3c50f862f0c3a1c3403343258cfe0294703872b031e064c4be85d7031a060c2ed85d107922b9c6fe8acf0c82094c2f6860f0ee22a3c54a88ed11861c3435885190a0e019c32c8acb15421e34265827d0d2e12b206ac3510e561b9c0c6818f14fa0dec0c9897d079a02942eb83c50306176c1e480d50dc2019c703832515ce1afc3608dfd159e19fc32c864104a61c3447288ed0dae1dc437a83010ad22a843398aca864b02940c7819312fa0b2c672801f003a2afc3048a8e8597064c0c88a470c1200da07dc03f003a339206ac6e70b920edc06a80d78dc61c8206ac18d031e29f41e681910d261a4455380f101a234da052c5c9031a063c1db81910d860eb439082cb0d261a4407880a501f60f3406a810d159a2a9c06b8d3681ab06340c880f1161a2d0406a8d3681f706340c880f10ba20efc36187010326060c0c785db07922c744c88c59156628c46298c210e5615c41ae80d70a2e164417d83811a861ba46a486b715ce315412984890eed029636185c9076e1c8433f87230ba20efc380818d0306064429c85450a7e0c9419483c10e56029408783a715862c6c28b87a50fb21392052c72b031a064407881930306063c538897915462ac406882fb0702145c2728d4310be45e437784390eea1d4405280fa864b06340c786c485970eb42e883bf0d861c040c6818f05960c94362c11302221b2454143258d8617241db87210cfe1c8c0c9818f0c8e0c9436283a7021e25e4244847d156a18b455646c58652148418485d1077e1b0c38083c10e5614fc29c81930306063c2ed83c9078e21b42f488c115ce1ac437587770772043c4bc825315690ee60c9818d1302094c58f43258ba20efc361870107820ca42e483b70e461874390867f07720c92323c18d031e2c840878ab6878306340c783c08773064c0c783a7021e0e144bc8a9b091218bc55a43a7832606344c0848908fa2c7c3168b16865306340c781911346043c4dd4325874a0e8c1d3853f0a7206340c1818f0bb60f2429083c710da17a446088a115ce1ac43748647163e043c55a42cb8d8617241db83ad0e461874390867f0ba20efc3808193031a060c2ed83c903220b2c57387c7064a2c744c88c591462315c62a872b06ba0c24290825309120ee421c877102ae03e2192c193031a060c1928329079a04345a28b47130a1b145a147c78326060c0c7819115662b4c568897d13562b3c19283290d8b1cac184852104a612243b883b99186228c35886e90c8d0b2e36185c9076e0eb4390867f0e4617441df8701031a063c2f483b906560c9419486c505962b440868b4485970f3433f81930306063c39683090a421acc45b88bf11861f1c343877110860f1c59b810d0b2a16440ac897d15922b3416582470c661a5c54c4b378c3a064c0c689850fc6091c5a1862f15f9210e30e8193031a1bb408689850fc611f45a1862d16751bb630e8193031e25f43f1847d159e18b456446c58ba20efc3618701031a063c3028ad30dda36da302c10d0ae22d1a1e6c18d031e06444e3810d13550f1e39683090a422de435943b98c3a064c0c68183031e064458e899118b22acc5188c570e5615c418485210d6622fc46086870fc631543168c4b0b2a11f443643ad8ba20efc3618701032606340c785db079206440338729078e1b1458e899118b22acc51885970ae22cdc421824b04a6093c12383cd18aa2e041dc8a1f15ce1814303863118ae31046258521003e121c03b83ac9087063c55985d1077e1b0c3808c590ae20d740c68b1d0b2e0e240c88a310326264439481830bb60f245a683af0ee223b446191950cfe2d3c62a8ae70bd2210c62b86031882121c28f87769087063c55985d1077e1b0c3808c590ae2063458e8597032228c40c989910e521be40c186810a42314c43686b5090e11f43748c411086312c1f78dec969f060c3b888a3032228c40c989910bae0f1424487e30eee17a429086bf18ad2d360c68b1d0b2e0e240c88a310326264439485d7078a060c18282fb06120c045c08c2118ae301c59c8c5509122d3435f8adf0cfe1a54628919518a6144c4104b4d8bd218240a38c411142147c4364b398bb60f243028ae6966f17441df86c30e0206340c78067078e1b145598c5906ba2c742cb83890326264439485db079218743298c550c42094c24483b9032228c40c98991031a2c740c183c9076e08dc11d80730d9630840e18b81003a0c1459ac0a911af0eac3a646cb81a20bec46b816c878f06340c786cb0d8e0f1a362c18d031e1b141e0c3c116452cce170827905c21c5434d8317039219c417087150d3616c429385ff0d812cae18582f29617186c1e54af9866609ea20fcac5083d2bce0c4818509b2036a516c187030a28b2577c79d022d1f761fe87dc8a33146432d86b095db15e40a84ae581d216940be4adf862e19cc3604adb85d2026a041c455043e020a562c3f5091a0fda3e5c15501b10f9e3e583e695831e7408e4299853209ea41bc009106d)) (q (ReplayFast.packedGroup 6 0x1e60c9818f009a043c4bc8329014a1be40c683a50712056c0ab83850702019c54d8aa30a7e15b455a86470912143c00e801522d62a243e48519038606ec2b48d910e2a035a026c18d031e013458e808918aa01e41c4838500ce14fc5f04079831e0134559818d163a176c1e4808918aa194c573824b011e0d742b8861d032228c403c8c570a420c2406a8193132202940c180a700ce165c38888eb11da21b43b8847d048e312c3188be0814f176c1e48653032626440c68b1d030614fc3168be11896091c2ca847d0eed02260c8804d146201e462b8521061203540c78ab3032626440c68b1d03060efc2e883c904a61224044808f0e060434053835506b204dc6038bb50c8a00745a58b80821b064451881931322063458e815b02ae0e141c0850f17c230842f08013003a07fc5c040a7821a12241298777075e04e43a58899014e055407c410d84a60432044c2530a420c241ae8089021b057c0ac89a681130d742b8848904a61484184877702ae022203cc0d5009a0644518818f1566064c4c8818d163a02942eb83c503060efc2e882a100f20c1417d8301170230846038b390ada315403384890b2e043438186bd0a2a023c33f8c410ae2147c17e410d832228c40c78ab3031a2c740c186590ce619b4628808f0ad6146c48c40d5809a063458e818f077e176c2e883c90e5e1cac62a8483011d01e602683a3054201e40c88a31031e2acc0c98991031a2c7405285d7078a060c1df85d107920ebc4fb89a10e96226408686d70efa31041378b81003a082462880d50e061b0404785e90c0615c409081df18aa066c244860f01562ed4024821884df01341d182a100f2064c4c880a5167209bc2448c548747063458e818f07120e04033856d18410a860c7804d1566063458e83bf0ba20d541ae8c070b26023a137c1911462063c55981931322063458e85d703060ebc4fb88990dae0434620851501aa31442b5851b075a1dda086c8990a3e0a2206ac6590cd6023c2b886f480f3064c4c8824f04a62e0459c8c54809b02940c9818d0306063c1e680d5021a0d3c4c2804d0b5a16ec2d9851b0a2e147c2908b3f16822cbc5a2807902ba019c13782a10ee2093c1298aeb09ca2d0a150c5d7031a0c141808aeb160619cc28a426f8bae0f140c688ed11be1c3c33f86bd0cb219ac29c415d8bae0f14348813b8d7e178435e4079831a063c1bb837d161a15b4033404d831a03540868193130a0d3c1e68183031e04ec575801d049e0c140ae806700f22d0c397848904de0ddc586856d168a17b43228305049e00740c6818f077e0f24024804d04a203f410c87930336008c25c426f860a0a8203cc193031a26140c185db0792194c316853f1676025c57e847d00f20de465e8b3482bb0f341828193031a04344c2834f03061ca41be82a08277063406a810d032626141e680a50306063c1df85d104de05741d182fb06120c045868b4516062ce45a184890ada019c09d867f0d2a2d042c7870f11d621b430285938cda1c0a09dc18d031e04342b6806703262614244834f0bae0f140c1813b0d7e0bd43028b470dc217a432c8e150dea236c46e868710da1c243f1456d8bae0f1434986bf0bc20bd20aec0d5021a0634052818f02ba0de41bb837d15fa2c3403381c30a3215a42b680d78b920edc06b456d8e2a37222b4c3c9076e08da28cc1c3078a0efc2e883c90e06178428c453f8bb60f24317865282bb0354086826f032606344c280a50306063c1df85db0ba20f240ae824704a62bf45a1865309ca1874318862f165e2cec03386e5090e164c38087110c0a208229cc6f5168d038e07e80e3097a00541bf44e58bb60f243038ae68513007c07e426f831a1cbc3968b4316722d120aec18d01aa04341df85db0ba20f240ae872f0e562d0c2418b4682bb03540c6810d032626141a78183031e176c2e883af04de038c14440d5831e0efc2e8819101aa2b4c381815d0cda19ac06442a1803a093c3d7415d8ba20efc0c780d515a61c0c32c818d14fa0dec0c9897d079a176c1e48ad1061214841258ae7159e094c24484e502ba0d341a58323152a2a8429c8a8f003a17b435a8dcd117e0a841d58219009202aa29cc3bf07922d2a0aec18f032625f424482530a420c243968659031a29f42e48183076e1dc43ba83af11861d6c3a586b50e6a17ac2f6867f157e2a3c392815d0a7201d403b8a9d10062b2229cc61d031a063c53e81830d96088c5538539153905760c7819312fa063453e85d70bb616542c8815d15922b3405483ef0026107229cc3c50792070c28cc5e503f913960c780d515a617441df83318dca1c02192cdbb1b6219046db424b8ba20efc19840d5831a063c53e837b032625f41e685db0dce0d4406a8ad10612148419286e109ca17a428c824b048e094c54a8a9d159e18bc50f45198dce1b8429083090e56063c0c9897d031a29f42e48183076e1dc43ba88c311461d6c359867f0e4a1874376918f159e18b43178ac9153a01dc11144e586121cac0c7819312fa060c2ed83c915ce2b3c129877111be063c2ed80a5031a174427286f70ada0a2621d828889cb063c1e485db15ce2b3c0c6860d074e0a221d6c15901f10e9e2ed85d108750c96395818f032625f40c68a7d014a17240c185db07920edc70383250e42019c2cb83a70bd22b9c56782530c82) (q (ReplayFast.packedGroup 6 0x560c78193031a25dc0c8899d0df20052037c18f009a013c089818d022200fc53f80a5077e176c2e8806f0e062a0c03c86e11c0e183421d8a7480f3063c026804f02260634088807914da17441df870315060d442b180a7032625dc01f8a7f0912094c3978191133a02940c185db079202243cb87a70dae0eac37b860d0c1e29d41288441042a01240d580ab003a299a03cc04f031a01340898111031e17441df870315060d442b180a7032625dc01f8a7f0912094c3978191133a17240c183b7060201e4392867f01121e943bb8a8d06ee141c537856d150102260c7818d0322267428b852114f605745404079809a013c089818d031e04442e883bf0e062a0c01f8a7f014a1be403386e11c0e3834306861f0f8901be053818f009a013c0898193031a04444bb803f14fe1224129872f0322267405281830cb201bc541856306a21bd446e886d0a36145c2908a7914f62a04339815d14da019c180853280df1964053818f009a013c0898193031a04444bb803f14fe12243978191133a060c037866d0cf22a0453c83090a4215843d28a8d0d6a17a4192406f831e064433a80c8807f01340278111022606340c785db0792194c01f858b0b12019c3168a76807f01340278113022201e4037818d031e176c1e4865315ce092c54183510ac61cac0c989770322267405285d7078a060c43685bf11ba10e437a8659011229cc00f80a915022ce435e803f19ca1c5437040a9831a06440c7899d061203f2044c079031a063c0c989770322267404484e51502299c184801d01f901e60c68191031e267428f852114e60224540406f809e063402681130222063c2ed83c90ca62b9c1258a8306a21cac30e819312ee06444ce80a5030616bc23e848714ee29cc03786310112019c5358a8106fa091c184820a809f01340528193031a060c0c783bf0bb617441e4832900f229c44c080a9009e191c18480d50b5e122423e8b1f162e194c0378631090618740338af707820e1c123835d041503560c6807901520134194804f0c8e14840c78a710aca060c05385bf0612064c4c086f901aa005600a856681ab10e407e40a78a7a0132037c5db079218b4329404f8152063403c804d031e029c027806f0b0e162c58d815d00cd02a60c68079077e176c2e883c90e5e1cac58f84831645013e0c68079031e29c402683290bae0f1428d85170a3e2c6458d8b1302ba019c04483b9009e02a435f86c115be1a543358aff160a0f041ab830107061fca054c0890772063458f80a7032626041e483b70bd21824571801d060a02ac3bc874b0efa22840ee8147036a1874310823715ed013e0c681931302063c53885db0ba201240278445162902262ed83c90111029e0c681931302176c1e48489090e2c7c58980898c062b9a037c04d031a063c03c8a710aca064c4c083290306176c1e4886d0f2e16fc46e919123da10e40378b1f15ce2ce43018ae316260c14144406f809a06340c7807914e2159419480a50bae0f141df85d10112196438186c1078204843078251031a063c538835d014e012403740a7877e0f242f18218811306340c98981031e29c437c83bf0ba2262459187030cd619b458c8aff06020d5414480e280f302242e883bf066202a40c9818f009a043c4bc80a7156a1224129818d0112019c39480790b1a0ca4052818307821b842b18e071c1a19046fe80d50c8e0c24290877710da1bcc46086b481ab064c0c789790596339400f801d1556182454440a98326063c026810f12f2029c55a848904a6063404480670e5201e42c68329014a175c1e28183077e174430e871111d223ac34381470bd21b9438083c10ac621b429086470d82196447286d711d6060c0c785630dea21b41ab851b153e19cc55740a7831a063c04480670e5201e40c9804d021e25e42c68329014a176c1e481910ca62b9c30e85e904961c441e086e111ce23ac47685631c0e2a3405386471672180c07d8a88814f064c0c7897903060c2429086b510da1bcc23e8771155a091c3188a9a811301e40c9818f009a043c4bc858d014a175c1e2818d0306176c1e48089156a194c573853f0c5a092c54d8aad012e029c1e0824700ea11f468f8d2d0e561c542f08d290d7a349432386a70d522d72044c079031e01340878329014a175c1e2818d0322022406a80a90c8e15b40ae8aa301e203446a78715027502a630e8193031e043c4bc8a9b00ea1224129872f0b1a0ca437c81830a42029c43687510b7e1f94450828d08a608940a3877b015217b406881bf002a16d206ac04d021e01e42e483b701a9022603c804d021e17241db808901ab1c9433f80d50c8e029c02683290a420c240c9818f021e25e424482530e5e01e42c68183077e17441e483c70eee21b42f688c115121ac432c8703078205d41ab8b4b153d03562e483b70e4a064c0c7810f12f21224129872f0b1a0ca41e2818d03060efc2e883c9032215b40ae8aa301e22ac406882fb1a86145c6a3864114921adc3818d4914360f02044c193031e043c4bc84890e5e163419481830c3a18cc5568077014e0224323856d02ba2a8c55880d10a2e0422044c5210111029e0c783bf0ba2158c2b08ab9155e023e33a87028113064c0c789790912094c39785d70306176c43687510b7e22844238453028e117c05485e90bd60f84009841d1555) (ReplayFast.packedGroup 6 0x1c8e2d187228f8f0afc87a4779904621043bc477185821dc23ddc2bd058241523d7c1550f5e12da35ac1550d6a12da3dcc00d22d51ebe8b680e08f5744d43a4804e8f53002473547a7865609ca302c00d0c091e962a384268f2f11a44834779885e1de23c9c1ad00311e361c887248efb11a411986388ef7065c2b34779902e0f6a3b8cf73057a3f2a3adc32b2039070615e81c08eb3140c34e475185aa11022b1c437040e158a3a5c00d1d6d1bb60aa84550dd91cd605883468e570024395472f8772179a395c40306fd1c664af853f0b461422389c54716391c460a5834688cf119c23183ca8e1f13fc23383f68dd710bc0ca86ea8e1b12ec41f881716f91c262bb85548b6f16dc13945398a720f7a37bc455224d1bd627f846507ed1bce007900e8cef19dc36f46f186de1b7a377c42f0d651bb610f86ca82d311540b446cb912a21822b2c00f20150ee61dc82a089a71d7c234823301362194365856509a51bae00789fc8d971d7c234823301362194269803307e51b162a191208d6b1e7c08e46b390ba13341fa83f707f2111c40446b1a29e22ca354c4ed081e0fd2353c393046905ae35284db02d51a4e6b984a08d2317942f190988d0f214c411867994160f7233ac4db102519ce15e91428cdb0cac843466b80d200da333d03d0bc2410a32bc6a30e0a1a62328c5432249099e32885d504ce099401d4625885e1892329c3110d8119361c7817c8c97114446987fa8c8f294c29f864d0cad191626c87fc8c671144433463187fa1482317d0150bca4282316d0130bc24062312c543101e018625880608c4340442f2908e8c33111c50446119e06178477e460f8e2a1b92306c4b1150d181621b91528c073ac4006900c8bef1364258889f0a4117be0cc85450656192c24445ed806e050c01e45eb84c22b9a2dfc4370c49161e091913b0b0d16ee8b1807e8b6f04743d087ee8b6b16dc1f445b38562026a2d7c4e10582171a2d6c3750c4916ae0aa8b3c8b2b2af40d34099813200ea2c3c1d10b0d164e39085848acb098c2b2458b81c201ec87f458983ca21920f9c1f311dd161e15e81be8ae313648ab85208adb0ffc1fe8e668ad300247254565838e072c18682008ac7177c43b87db09761f3c8998b7d0c3217bc5634487890e18622afc2e90391056e195815a8abb1f84468432589b20c92299c4b10a6507fe258854303fd156e12c83468a7f1c544a68a528a7b13641f64539941e2072299c3dd0f56148206bc3fd226644543d48ac701ae18442fb452189b20faa28cc507018d145e2cd8a608a2b03fc4df892b01d50ee648381ef038e072407d83b887570eac424450f862e1b02283c3150a521d1a272c13502350eb61fe83ac8757003c1d544b9871a07ac1a344898dd21b42243c7cf0f71120e1738231039511f60f780b3082600ea23dc38b068d0cee0e5833b038d117e0f781c888a71a940b5444989ce186c254410181fe040407381c90396095c10044458e2a1b72220c1ed039110ee41183dc8873167c0bd440d80aa0cd41a343d18986053406643c78322063c06243b987de0ee41e343cd84b202e21e3c3ef0c16123c31886528783139c20683f486b7069c1ad87ba8773096c30543af8aee1bea1d6c3ff1c610eae89991150f5a069c1ee85f10ccd0e9638a869a8747150c21343878f7a1fbc0d381cd148243f21c0c07905d226621bbc2df04f10d76170827886b3102c1f94353864209ea198c4d710250ca620684ef07e90c9600188530ff90c16254857316150bf627584bf09510bee25484ab0b321432165c2b3104a0faa015c0f500550b0e22389068577003c0ca8566854310441fa428da3a2037a144c5432255048e143812284df033413c827b05a60f3a129c9c9084d09461e883dc849710bc0a34249885e3d1a11bc1d107fa0d02112c2730da60ac438286a084331364104c32b0a8a1d62102ca5b099507fe15d84a0813f062c04f41dd80120d4a0ddc1e513d505d60cc844882d7066441a415f83320b0a0aec38b122d056e0ca913082b30664001415783ca27fa0a3c00f040904ee1ab816a8273065489a4137861a2162090c39515c9043e1ce85aa821b0e7438c4109863a11ea07dc5270abd03c61c8892881c7124405b40d787fa2df206ac55d0b82156a054c4e107d5029e17481ca814b0b8c13c408f8aee1bfa044c255046901e628183f480df1a941244067888e449a027c7070d1d00560c6818f026600546aa404d88ae189a01fc713084d00562eb83c5032606340c1818f077e17440c880a5009a013c0898111133a25dc01f8a7f0e5e094c24480a700de187400a80670dca0df438087111506239447491db0ac60d4436b86870ea21bd40a385210cb217a43608a80802b01bc30e80a7031e01340278113032606340888977007e29fc244872f03060efc2e88089002a1f8c450808f10d90056026804f02260444044806f014e063c0c9818d12ee00fc53f848904a61cbc0c8899d014a175c1e28183077e17441e485e9002a19fc38a87011c0e2a0c2b183510c1e1e5c3d2886d04a21b5c54686f50cb21b0454083090bda141c1d78a6714da0ddc0d5878d14de0b840fe40158bd2063c0c68191133a175c1e283bf0ba21afc5408309002a01e4047c5630ac22a0c0478a7880f302240c78193031a25dc244872f032226740c18a910f49)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x365487e87e922c606240c3818b030a04944b480851a1e01fc22383f708a2368a092c11f0a86354a057c08f1a6a00bc6d482b105be0b5417482e51b8636546df8189030e060c07f8125015e133426b80ed1b460a841fa83f7158a36bc3ca840f0b52024435283cb02fe05244d640af815e127a092cdbf023312c46ce40dd84be00da057c84b10a619ec3f0875521fa36bc14385e31acd023e0178da905623674047800f001a359c67885e5008636fc6da86251aa5023e43091d110961e0488a808f1b4602bc33c81951b7e17946b340af913a2182047caf322da4744415884b0c6218346d785e11b7d00be017808f1a6a00a4158886122da44d2047c08f005e00a407f80cb018a13146ce8dbf015e037407484ad1b6a14dc89040dd818a032c0c4818b030a25ac076805d01f626241b889b6815f0514022811f19e2343c076800d099a13ec46a8da2811f09fc0178d950312061c0c282b1011e02bc08c80c3133a037469a80e9025604b451b89a31356371c09f86c9135d0466158802f1b2a023c0578a51018e371c1b480c714a205140a48189030a049408f81791376271c05086c90dfe273206ec189030a1e0a057c27f0312061407f87831a69023e13f802f1b2a061c0c282b11aa6023c06084ab0a6e045c3ce87eb21f9023e0178d951aa609fc0c48187030a0ac4047899d024243f43f787a1022e14dc256408f81860da4255857915da023c090859f0751023e0c4818b030a1e62017c2b1011e354c08c8295053600bc06e80af01862bb425540af8312061c0c1818b030a26744b4839509aa02bc1a340dd8312061c0c280c101fe12a42558d35099a14dc06e91d3022d00be14f8d67032a354c0c48187031606140208d0f09aa23f44ce8977018203fc01784a91a6a299c26687af00be067c53448fd8312062c0c280bd0f311f2e0078d9c8233023c6a982b104f60c8408c84a90956033406584cd0a6e0d8c57680ff008234d45b68d0e8233023c4e4827b07160ac426184c51b7e046425680fb13e226da3ccc05d12d504666ce827b0642354c0c48187030a14dc08c879b0f3247443b389a71a1e23f44e580c501fe1f2c69a49cb897e06240c1818b030a0d8c05f834312d602cc1f248fd9aa636740c2818704f60c8408c87990ece269c6878cf114c6003406288fd01fe1ad469a49a7830e062c0208cf1001a269c02c49c984f6048426a84ad095201040978a6301fe0312047c08f04f62be440a8131014212b425589e51b7e03ec37f812b136f061c0c2865b017e29b4541865d1501196e0c48185236626da047c189030a0a6c15182751b7e26d42a8808f1b8e04b44e480c3017a12a44e189cd01f6196c4e549c98312061c0c2899d14e22a0c06086c70952015454249b584ea12b425580c30266011439844c1898212aa4c0c30f130121461878850934f10cc6da49a18a8628b223dc30b08f522ee33d91032216135c15f88bb142d0b4e1698920933308c4513499181fe07ea3c1d0fd0f0603624c4c0c5019615fc0a8498585be07224c0c52910a1222e15e888a92fb3c7c2a38f6692f325e42a1854721b125e67f785411fc925364a68fbf0a823eea4a6c5472061240e481890d0d062442495c2db038924a614982d304f1248614a82788c3f2444484861f1215246613e8b2b04f5245e330865b1261149614f80288a13142c284852507e523be13281c68eeb0d2c3ba4163832a06641ab865d02c523b614d83468eeb0bfc3ba48eb85be07123bfc195032e1dfa474c5a9011605ea473c0ff01d907d620881f51161237e43e903e91bb102c01d849107e5236e218842691a3166c1e548c38b520f2a1d5c4b10756127a1bac37510f92306839821f206d22fe2a286b48c8b087c83145bf801a16fa0abc3c302ad15c60a280c483ff03d44da40ad83fe15c40ff80ad0c8a213441d8651212915c61fe85430ae122de2f28e968fa7003c75841ff8fa607fa44ac0610c5d1f4e0cc80668e13003476646e58e2a1bd437287090dbd1f363be88650bef09941a4428d86c20cfa0ffc199112907060cc81c0815b22fc0078009116e22fc007800d051a07fc26c85e303de117c15886451096474407080df01ea00dc75880ad07f705547924291801238aa146c1ff117e178c2f4828d001e4012146c009001e136415e885f0f921fbc87f81bf04e643f4122832305fe077c3e987cd11324724148860d0bee212c1fd828c917f07fc0cc8324877317841dc48b78bc6392a451c5e3200921a62f1901a83ff17840ff88a30012003c2f188690c4a4052434c5e310d2394a451d0830c4a41fa0ffc5e1033207fc0cc8003108219448504869882221a242cc907082207bc42c48a189ae11660078458851b03f4146489f800245341eb911e912b1b1483f486f85ce08bc0e54861830a062406c46ad8a821ab4500485f905a453c29083d5150d1f8e2a1914d0fc6447a42ec543085121660e38847924200ea421c5a30e3920d62a18853108228342144821832e3df22aec55d0da5205e18682ec901f002472a4809857e450a401c0091cad108e0aa84228fe700340048e1a80cf177c8a780668fc70f5c2b340678ffa150c033411d82aa04723ecc32b2149057e2a1815e8d0f12c4343415f8332000c0af884110dd19e6258867880cf133403383f68877056421d4487896245320d2c4870349) (ReplayFast.packedGroup 6 0x18bc522900c8753065422384b9075200a413c827b07160b7437c823310ca18f431c80f104ca103425644b9832a114479243a9889e405a0b3c72502ce168c256437181a224ea18ac6a50546406216ec029059e248205ac029016a0b3c080c31504f102d601482f50df202d416e82df06ee09f41af81010972072a0f9c38d068d040601482f505ba0ddc14f810100520bd416e81f306ed0bd6294852f09510b7605a80f500521be40ca874703ca07a401a81ef1eea404c16e84cd05ea09e41b6c27d05360d6e8d1834685eb00a437c819505620b6c17080df068e406c3c4829b116609ec3aa83cf2032131406642dd805212a41fa80c1098a0d7413c82f5075102d607a80290df2072416d82df05c20b741ad852f0e8e131426182f506da12b405a83f7158a234205ac0b5005209ec25681310df20dc41a3834307ca104c1d481b3087709540e343a9832a403c80d8f752032404c27086a512ad02d6014827b095a04c437c803b07ea0dc41a38343016a0f921b8c19506ca0d84455900f20363dd480c84e112b2255c32e892c86db00a4170827b05be0ac437c84cd06da14342e283a900760dc40e343a9832a0fe420a85e3201e3dd42de83ea86e30c8401482df05621be40ca808f010e0cd41b0833311563dd47db8f25203a151c5b6436d89e623741e5435b80520b7413d81c905c20b7c37c84ab0952166429488510a1a03340e383630af2023c1e582e3881600ea16ec02903920b8416f82b101ea1be40ca80c1095612a42cc84cd0a52143414f829b0546406c7ba901901be1e244598755202621440e38411011e00ea109c27d071a24aa0f9c0c10951060e014819520220a7c0c141dd8a4e143a0c1c1972076065480881f303ce42240f18183005217941ae81dd211d07ce0cb903b005207cc16781c883e706548088183032e40ec01485e5211e178c13c908905c2077684886bb0d4a24c20c1c1952022065c81d80290df209fc0c181b304f209ec16782db033b034c3c881c6830700a40cb903b04fe0d7484881952022178c844819d211e060c0e681e51cca0774836419d832a17948084183832a40442f28195202209fc2f184af0196033484781790212197c330896282f3160c0bc417784c602ea0b9c5230afa0f2a08fc39501de05ea08cc2751499037606e90eb0a8e3fc206ec5430a823fca061c17f0b820542057c11f02fd023e1c9855a80af008c3fb402f811e34d407f80af005e12bc0c481870316061415880cb04fe0ab41518d671b2a43f43f7876b018625ac0bb8cf1001605cc02b40c3856202bc01784af01960a8c6ca827f21fa1fbc25d82ad1ace0c2c0c183951b3a003c1ad81cd007a00dc1fc813f07b610c4678402f811e34d407f81191b86023c69a80c305be36040f98cf105ba359c0058195005e36a415880dd01d21d1426b8da3054236bc0e88aa881bb271407640c38306023c69a80dd05aa00bc6d481191b860b746b380ff05c6031417280c3015e032c263857f03e633c40ce80e90426135c6d183f507ee102c4614213831205cc4f9419d831206144d98173840e36d206ec2b1005e36a408c8d9505ba359c0478d3501fe0b8c6ce836d0fde43f43e481f319e2002c0ca8d8102e603740ce82ed07760c344c4803d07f2050c22c816f142906766b38189030a0ac41d88395042626cc0ce81be86db359c0178da90232370c0f98cf1001612ec8a783dd093e0fe426684d706830fd46d142e3856236540178da90232370c16e8d6703e633c4005827f21fa1fbc25d914f093e133426b8da307ea0fe41ee8d9c85bb179405741f3811e34d40f98d9505ba0b44057802f1b5203fc0c1813f0312062c0c2896b008601046a9817f0b3e150c4ba41f3815e023c69a8189030e060c0c581f305aa0b9407f813f006e25a40f4871083e7023c69a80ff023209a40b980af02ee0e54176830d0bca00f46b383f91b3a003c21d41778312061c0c2805d133905ce0c4818b030a25ac01b8125872a205a08cc0af011e34d40178da905620b8c17482d9005236542f28d6702321f2c092413f816204fc1558346824b010c4d08d52823317946b38cf10016046413f88968233060c07f85e51ace33c40058d810312061406584c9098e367406e85e11b5e07f40e8803d006e26c424b814302ee0f2a06ec0ff018a06240c58185077a262406e8263023e25aa06ec9cf0079030e1b6834704ba0372057cdbf005e36a408c80af1b02023c69a802f1b5206240c38183030a049417182d105ba370c1b8817303e60a7c14d8d67068e098c01e83f9068203a44e180c313390d0613f8189030e0d046d184d71352030c52b4341854236bc6ce81d106810dc60478d3501fe00bc0c48187031600e44b489730a56097e2bf84ca82e7023c69a812505c60b741688dbf030607cc06580c5027e15fc12f834702a202d41318815007a1bfc29582f5079605cc32d425f877a04aa0f9c08f01fe34d2095c3cf04f504966df808f1a6a03fc092827f019603142bf812b01da03ec4db817986e21c0a095c08f1a6a36fc6ca802f01fe049413f80c5050e359c09580cb0afe02bc6c0839502f200e40cfc52b099505e60cb8183027e33c46ce86051b69051612f8263036504fe240873482570c3409b866b03e504960478d35056236540178da901fe43f43f7914f093e128426680ed0562)) (q (ReplayFast.packedGroup 6 0x65c00c9005019240f403a82f7052624a413c904506220c3c18680e520861a94498891501e2258c1ab813703660a2c06287f700d2008c1d488f1049e076a078c075030603941dd834c81cb065c00c81950bca401203ac1970032065480280750bca410a03ac197003206548028029053e01d40cb8019019240f40148279014a0ac482290370d4a04a403a8029014a060c13d84ad01e2065c00c9037019240f407283f907fa0fd481c40e58032065c0ca90050df200a481f903704f603942578213019240f400083dd10361ed42fc85f3039a18fc32081b32082034c3c886368253065c00c80c9207a060c26684fb0eaa40e445983fd1379039603a81970032032481e8195200a00a40c184a90a3a133427d9045206e40e41fe83eb10561d242f290430eaa0ac422e4075832e065400c90050052117400c821305e601d410980c9032e065400c90050052060c14f87c30bca03140658363095e12fc81b86c101ca12b409483430db61a62072c1970032032481e81830002133427c903907fa1f5a03ac21300320bcc41080c9032e0654802802903060bd43a3829f0f86179408482211e5601d4072812f095901d600c81972086084c0ca9005030600a413788c703e205140d98255207e0d3448081551f820cf482386e9124e01d4479426f832e065400c9005005228841b28333208e3f040aa903f0dd2243a110c029032e065400c9005053e084c0c186f90002010475d80451f822724110834704de28842579047206e151c21885388443065c0ca900503e2051403581b307f240dc12a903f086e12d404b4213832e065400c9005005211740cb8019032a4014014838b0f8503de47a88f90d0623ea064c019032e065445140b58dd240fa00cc02903061be416e8019019207ac05a834705b60db413c40b5819207ac01482dd016a0a6c13d8279079e0312064c2dd00521be40ca82130bc608841a384c708420f040e381c901ee3c94119901702ce065401484c720360b7405a829b04f6224c1e78365203a032438384c512ce24cc80c86bd0cba259207bc421038e086c0e480290df2084c16e8221068e06542f180f7202a0a6c03982b1032a3dd437c8347005209ec4498af906420d9480e8fb7233a0554211890f0f361ba408e9019087714dc05044218bc60654807843b0842071a21dc1950bc6403c01486f904260b741108347098e03dc7ba88651e4a10ec25c44c785c224141ae40f7805203dc1bb44b9832a406c80e8f25202a403c2708195114a192c21985471d62010c7db443b805206544498335166603dc1b586e320363dd429b84e10c95108610d86f90052084c16e8221068e178c0ca901703920ac416f82e11eea406c0b384e108424074449836b12911086383804f12b622cc456882d0d3e0fac31383f90c7e182c2f088ca84430c242f18195038e08a4792822b202e096412d8255077a00a416e80b505be0b847ba901b0bc20d34806901510e6184c2398421201e088422d8e4b0c86248a210c5e107821af48b7860a844313840ca900d202a0ffc43d8825222a21f2109c2db042500660c1822100310c562ce84ac844308840f0843b0629103625684ab0a46168428643fb92ae24d4341895a862b00a414f8314875323e4478801d12290d3637e87030a96097218ac22103c206ca12ec57d09550886292802904f209ec16e83cf016a031200cc18305ba00a400c825705c20d74110836c84af1afc29a852d09510886014812185c20c2200cc2dd00521be400c82e106ba1a6c13e835f07220ea208cc45b0c5500660c182dd00521be4090801907f60db207bc02905be0db200cc19503064054090901304820ed40ca901b1ad6359c16e80b500521be418482df02323dd407b81c70456006412d8259202e059c320893d12c2257448d89130e661c2c355834d0efd03de12081951ad6359c014825704ca09740f48e4b062a065c47c893f124a257448e80f706f219041a6881904410fee16d88ec86db0b7401486f906d90ea61a383098392095c0e5416383d2058611481c68243065416e80290df209ec13c837707163dd41d4900f02c2111c1f983f702c620544498fb702420d1c18483498456071c13286388613065480b81670baa188c30f822907f5058e0ca83a9201e058422383f707e600a413c901b2026407402a8163202e1c1c4b286a50c5e19042ea896082c700a413c81950752403c0b0844707ee015431e863504560d220b0c1950752403c014827904f60e2c1bb901b20260b7437c844902c22054449834702c6134c114901702ce071c132862308ce118c2a584050afa1b720b1c1951f6e11247ba86f91e4a46740aa8909121a1a9480c862f02c6405c3658641043623bc485416388c211941f284c1079505860ca83a9201e00a41bb8f7504f209ec1c5832120360b7437c901d081a3edc57c815d048212e40b0822b038e099431c863708ca1c820b0c1951e4a407401483771eea09e413d838b203635ac6b380b5202e059c3838965126623ec4a88309084212cc48881610e02058c4b344b9832a0ea4807802904f209ec1c5901b2026134c114901702ce071c383826512ca258435286410c5d10360ca85750a8e20f43cf873b023a1b4c792870709a6405a1d4c19500520ddc7ba82790562406c809800109c20ea41f68753104a20a435291151076) (ReplayFast.packedGroup 6 0x33241f584010bc6346a23cc6a5099d11be0148ddb08023342216c75508431d240b2441b87d2000c417407580ea0efc1e4821487f711441f443a981da129406341ef806e07bc20a439b82521ef2000c00122410dd6000837486630004198437f80021eaa1b8c0010f71019e000806686db00043f1435b80021caa1abc0010d890d56000860486a3000433a43338002121a196c00109090c9600087ae863f000437b43178002158a17bc0010b590b76000910e85130004144429380020c92147c00110210a2e00087dc84ef00044e9426f80022772132c0010acd093e00088d4848300048a6423d80022a92110c001224d084e0008812841b000423741ff800229520f9c0010d09076e00089fc836300043e2419f800223320cec0010e7906660008738832f00043a04195800212da0c1c001083505960009134828b00043ed413d800221da097c0010bbd04ae0008874825300048b540038002000a07cc001041903de00084de81e300048ae40e58002447a068c0011135032600086b481770abc1e340b5800222fa010c193031a0082052c00106fd027e000915280eb06c41e34029929e336c1ff8de8804304f4010898b00f6260a010c193031a08f200fc1e3039100660379076800300a4000801f00320a7c2f280750bc61ae200cc001005206540cb900500320b3c18d81c88033000400f81952036065c80280190052027c8078021099a136c1fa8f750f2a18244c24021832e065480280010042007c80d86a30052006413c8377056203447ba409f8002008400f8195203635ac6b38197200a1a8c0148019093606641f084d7013e196413c837705623dd4285868d0ea624b4459882d0f12453c29080e101be128c24f851f08f21634180856110da1fe4147409f8042007c35e80758a5a2242010c01f032a406c00c8029062e0a8c80c88cb0d7a14b429883f5201e135c4a984b12019007e01486f9032a065c169801f200a0b841ae827d053601d400f81950052065c0909004803f00a4169829f0bca178c08486c10a5a032a000c197003e40dc0cb8195200a00a414f827b0bca410c00c8001067a3f04312903e8003065c00c8195200a179482184b10002411c356903e803f007c014829f01921be413c827b05b600840ce81b2804307940f08029053e032416f80bb0f81007e0ca8029003e00841ae901b00321be404f901904f609e41bb838b059e3dd426d900d0c5a18bc05284af0cfa1b9c1b2834705620654000842f016a07340e181e904ca392c20183db10361ed433d89b90d1e405c3828636816b065400081c70456096c80b8641122618542f88ad51119029600c8001085e203204fc029004209e40ca802900420d7480d86a520260654014835d2036006416f8f7509b60b6c16782b10df2027c1a3900d032a006426d80010962203424f884b23a2037c07a84811d6210dc80a409f8032065400081eb038e096c30583f909324032010c01900521be40ca8001052a0a6c151901900420b6c16f82e104ea0d1c7ba901b09b61a9480981eb133e071c12a825b201a40544e884b10c262032010c19500520a8c80c829b052a1be4010809f04fa1a6c1c88121068d027e0ca901b0d4a404c22f81951eea006426d80290df2015c18481cb068e0e6c11891b707f6240c80b901d0a0e1c1c1b880f6804300a414d82950df20c240528346803f00a400f8931052a0a7c14d8021013d029613e83b5071a059447580ff0e7d027e0cb8195200a00a437c830903960d1c1c6827c80af0c240e58399068d00860148931053e065415190191ad6359c0cb90050032066400082b105be0b8413a8f75203624fc26d868d116622a43b58789229e1eb406f80e10946127c33280f506f6044c2c684af0a3615841a88fb7065a031c0218807026a3ac4436809f085a016200fc029003206540cb827f003e015c80285e5019a03142978021016a029407f80e7208a255c26b90390bc6107a05ac30f0a5e065c8218195200a006424d80290df21d1c13d838b016a06cc81b84cb01a615ec81f8ebb086e252a05ac197032a401401481f1118e28841b29047016a258a02bc01f11fe0d5413f802901ca032406680c50a5e09e413f80290df20b6c16f8747002622ac02b80d3042e0d8413d40e5805209fc1ae801f0032065480d802105620b7c7ba84db0d1a22cc3c4914f01be127c07a898680432cb4014401f84fe00a413c802904fe007c1ae81950042406c00c82b105be3dd426d80d18d1a22cc3c4914f01be07fc24f407583e6072a010c02904fe007c2f2817912c60d5c064802101a2015e0ca8199032e09040f0891505fe0a2c02b81da804300a413f801f0192004c03a80d103c2051448a88f100420ddc3b7894481a300a437c80bb04ee0d8c1ad40c9859e09e203ac02904fe17940bc896306ae007c0ca819911f2032c180828b0ff2226403a80c901a20b3c0f1831e81a300a437c80bb04ee24e41b180d1068e0e3c48640c983c205141d440bb825600a203ac57f0bca006424d807501f1007e13f81950332065c80285e5208605e44b1891706ae255405f857f11f20c0414587f9113203240cb9043032a40140bc8963122e25542bf80190936007c0cf8944803f004c2bf80190936007c47881450996174c05d8041017103264aa8019093603f403ac5110995006601481950332))) (q (q (ReplayFast.packedGroup 6 0x10c6a98543022e1e742f2884d00c236fa0f7c187030a107c6a9854303dd0d06151827881b30d0406c8ccc875709e46ca4341801e06740078189031606143b091d1004e036c1fc83ff099a0d0206cc00f0312061401783ab033a000c8e888531046036406d82bd09b236546d1867904f20a8c6df43ab801e0eac6ca80ad1aa6107e0c3818b008633c402cc43100b10eae0178d8108be36bc0908dc309b609e413f82a3075636fa1e7c189030a036415e845d1b29096e0c5818500fd0936529863d04b61a9a031c063079e00240068e1b0086399472286251cd1018e2eb85e30012399c2eb85e30012003412680631cde12e473185531cd1018e0068009049a018c0e683cf0d4a107c73183fd08a217642fc441f8fe6010c0048e450bae0d7472f800d049a0f3c2f1841f099a13ec71d82c102aa1d54070878b11690d8e38d82e710890d761ae836280c71fcc2eb85db00c61fcc2eb85e30012177c1ae84b90ba639e42a98e748bbf0d8c73d45db8fe6175c004867f06c6397c031c1c9038e0ac41c9817504fe06cc031885b01a50f3e1e780091cd90f3e2f285d686c7007c14f837704f609e43e0838b06c60f3c2dd81b3038e083c5ab44b989f2107e1fa84b9083d175e004800f1c950d7614f835c86ef0a7c1bb45d3808238b22e8c155164517261188585072e072a1f4c3fd07d116f617485b08aa710bc2a943d787fa285a120c3d7048116ee17981e1068d14c622a823c8a1f41fc83d8fd121061894835401f859e007a244c5d3205d0b4e2dd819c82430b4c1ae82e1024209f428781ca88330d7c20c44878a621af21e6c487093d0ef61d883bd04690c2e0b2873b0911023604683cc855f0c2c17683b1055d16b62a380e48b1b0b5c17380d28b070afc4f44399944e0b941cc80ea8aff03fc24bc03d006e125c20a457b88060afc23c4567899a28e41ee42f7885e0bda2b1c44f07d11586227819e8ab7140c17480ef02121a7218dc4fd063614722aac4fb0609154e22881b08a7b15344f24539898a294229aca65018d14be21880e4860b0c14256450781fe141c1bb427584ea19da293c7150c6d1496021804102fd08ee1d883bd047509565ab8255076208ea28dc365068d145e807907f040e3b32288d07d20fe1904840450f86be0e341a3450b8a8203920d2c00b040e10cc32081a4802b0e4c00a4507835a0b7c14d84df80ae03aa269c077142d133e004800d1c2d132e578816482df05bc07544c7898e39cc73a83fd1ced131e4648401080642ca1f4c07707d112e629584a888c311841e4411f823e05fa25bc43120e112d62a882c5136a2052252c59b07ed11ee02f803687cf236415ac155056906e60dc910709f60f9c194859b04962b142a683c88743167c2d284ac809b1904026812a871f07a40f68346849b38ac0208e1a849712a428b84ac82e7104401d40b987760c4c4c440b7888e16a4045849111d227040bf83b5072a0e3c05c80b7137e03fc266805d018a031c126846d04fe12bc0b984fb07de1b8401e81cd08f6092c1d08ff7200212062a0822087430e844bc822087431bbc1d0819f2059092e433901120da092c845447b835e0312233c3fd07b110f68b481bc802b00543c9408f802a023a0b9c01502e5106600a847a80af005402b413f802a04fa20bc01508cd034e00a80d282bb00540ae4407802a20c2202c01508310f9e00a840687cb005420243cb802a0f9219bc015066d0f2600a83ca868f00541a342538962094a1e3c4f9095a13e4182c01507ee166c5628304878b1ba40b287d10e76198c32b86cc86370ba40e4869d0bfe0c6c337852d0d8100fe2a0803e877f44540a243a780520092159c4510849064e03b853c8043113c2ba4015874e367c1df800f001a002401082b319d6331467b80150e4e33bc15e83c7031f09fc0ba40218326063c01043bf8bea0efc2578431013d0ace00782b2877f064c0c7802119e50ede26c80508753111c04b439f89b60142159c6af19d507be5778196834f1074213405980b21da40cb4015802a34da0c8d1030255063621781da80530acc0cc401d88aa217200ac18d032203ac0148015034e00720f3d1030339069e13a83c6805300742e485d1005215542a988150bea175c2e882a3099502ee8a5816480ef442c0954075801e069a00ec01d1b2d014624384a2803b12941cf8da5003a1294014c18d031e06441d4402180ea01c200ec269077e0edc00a833f031a12940c98191073e09a41e280eb076e03b427e82ed03de00e415884cd095612bc03a8015077e010c0228321004200742f085e3017500762e885db087a1724236802903ce014468a8cc919ce10c400e40518ba2176c21e83c50326063c1df83c9076e01dc0288b292362003c22883e683cf06cc13f826d09021fa2010c18d094a064c0c8839f04d20f1407583b701da13f417681ef007213342e485db008a11b44fc8021031a12940c880eb04d20f141db80ed09fa0bb41df81e70bc202ea0f7c5d70326176c0c881ef082d12966d5818f0322031c1e384af04fe06340c880eb01da0ac426688628933001409444878006214a032c1cd07f20192242c43301c901de0c9818d13262c9c03b8c60803b064c0c88b83146600744c9446f8852107641d8196805311bc0148dd68043175c2ed841d08de008468d828b1a291206393910b0ff6) (ReplayFast.packedGroup 6 0x3a6474f8ea11d4e1744751435186a23ae47768efb1e0a003c2994351829e3bc477384b106a1176e3088ea51e123c1c74b8ef909b6022a2ecca97053e22ac3c8827a88eb11d4158827904fe26922eac0ff04b1174e00188228ba312c44504407856202da1a6c34d0db90dae0e685968627133451c840684bf04a43f740af81fe286401e8263010a07f41d98313015e031212cc0cb018a186c12f4257910e04243ac40eb8956178413d80eb04ad050e17489be810f00f401b808704b2050a1a6c34d06d6224a19ac60f088a0cd41a645cb89ae04bc8a789408b7701544bd83f68b470a6c57c42b5843e0ad4339459785fa15fa2cacb31037d095e25482790cfa0c4434a82568b0310bc09784bb07b115760078549832e000c41d88231489146e1c6851a8a330c3418982788a1b0e3c0e34101861e0402284c4c50bcd141635284210d15077638a85b103ba1a6a280c89304f20b3c1a344f181860d1c14a82d104f113be0fb834682f7173c0bd85a907ed0c6618c89fa89db175432783f289c7150c18f44df88ae18a2267c58d039112e633d914b0fe90f3e15e83ce894f001c730449f8a820f32247c8c11e6107fe0ff80cc88cb140c23f88e701fe16a408f4169843e05a2230cea91d920cac76d4059804e01641fb445f88620d6a153c2a702090e461fe846714760faa0eec67103b90b4e1c882d288b30c342dd4391819e1dc21c4c3890721107e00784ce880f003c1ee436588d20fca075c36501d500960128da8810302046664027804e368a1f3c2df01dd0f3e160904e879b02ec25143ab840e3ce21d3c44f1ed50e6e247863c87331c5442243918b2e05b21afcfb32006438405690f2867f13b41e4410d8b4a1424086869a86533d3c2188e9485d73ec415f8f9685a73dbc15f8f72859704a457042ad879612b214ec38d077a0cfa14bc5a30f1901ee2a4897112d601ec4b6425b889e234c47142538b3214342e58558847b153426184a684170b9c16b834683ff146425441f9852e0a741a341f5843e0f9a0f8c55d145d07be22a89ed0f0d075e21981fe83170514320917483130d1c06981f10365061e2178252830b0ab40664171886206c202dc767222a016c1ef81351575053e03b80a8829b1ca4105413f8e520df4175877481d71b644ca40e985be02da071c21f047902de13c80b704f9036634e869b07221c8a05bc35f23460c2405b40c38536224a05cc6e90ba102de0d68346811704bc22d89d68103009c6d18059004a36a4040840b081e12b42548573094a0f22040c0271b460fd402cc0271b4600946d484fb1a6a13340c48185005f036c014d16d02c9009e6ce818b030a01646788027199a00bc0208d0f08a201fc10e88290052360422f881f1b5d00a60c2805919e2009c6668d9d0052003c6b380411a1e062c228807f0ee645b4017808b079e13344df8d348053020405b80291a1d02de02c804119e1020602c808119e1009e6ce8189031600241ff8026811b03fc07540599b3a00340c3818b00b100a60c5818505a5009e014802681031144040408b8316061403f84e307d902060208d0e804b00946ce407588ca1182019c433036100b62288480804b00cc666800901b234d40c4818b004a01d46c0808b1b460fd41fb83f9088e02dc6df8081005a1d8c10e883b04b6343c42e80451aa502062238ccd0312062c0c281cd0392071c2f282d505ca086c0468d6703ae36bc19480b91a1e009c3b680808173061c0c58185012a08a420b8977029e0d1a05bc0090312062c25880b68117036469a80751b0200940198ccd001206240c583ff0116135c0138dc30ec21d94174855f103622140e680b916ea36fa05cc69d0d461adc2fc8dae80eb00cc66680090312062c03a8dbf0bca359c0e783a680eb00cc66680090312062c25880751b460ffc05bc8f7004d01d60198ccd0012000c34340258066333400480d91a6a13340458da30a06370c05b80251b7e12c41e64025999a00240c4818b0bca359c0e780250ec21d943db87c900ea06fc13f82b1057e0eaa05bc0d91a6a00cc266808b1b4636046668009005206240c58185004a009c0e683f90392071c1f9898101d225ac046c4910119022e0198ccd001206240c583ff0596009a019c0d91a6a126c0178033137e03fc07585a5011612bc25880cb1b7e09fc15182ad1b2a359c00780b71b0202e4278839b00ea07342f0857e8173370c28282bf007a07342ca40b781fe032c15582a709bd022e06c8d35005e26fc2668212806700bc06c8d35137e07bc0fa80d91a6a140c6e185011ace00bc0c480ff01d6022c6d780330392101c6c084c903a2032c4ea82a3057e3652019c02f01fe03ac28084ef016e00cc0428038806706240c3818b081600cc1e48969029a1604678843112dd02de01780ff01d614042778189030e062c05b840b00660f244b4814f029a052406180b9076a0e640fe40b781fe00e413183f3016e010c071408b81fe10444838039007a022c05b81f703f2038c0b8813e83df07d46b380d91a6a00bc6df84b1083e13342778503093e116442483f9226603fc0758039007a07bc0e681f7120e01d404580b704fe15c4071441f805e26fa0fac0d91a6a00bc0fa89bf01fe13bc28185e503df370c6d7849b0312061c6df86b909621a9452c825f135903660c3818501b2359c0f7800d19e2)) (q (ReplayFast.packedGroup 6 0x474486990d501c21c5414384cd0d320e5425441738bb619dc48382a103ce1684238849102e607340e742158596035a091cf9d0246178486a40f988aa0ad207bc5db036a0bf403280af0ba2270424684950b8a297431d40d781ae19f4126868701af035c12680f7001e03e40dcc0eb0bcd03e622880c3021613541f081b5082617847c1815501f206e483b83350aee14dc19091868373138416385c681f308fc11c848f15f503de126845101ed01961f081b511ce02342cb84cd015e0ac403240d781f2003c0dc9059049a176c0f3810b023e035c00781b5091e41bc5a487c90eae3e0c83984551621035e08580470bb6030c0f3867304ea035a0dcc67701f303e40dc824d042a042c08f819d2206417c7c081d1147a0f1c8334215821613542ca81f7078e3e2484d860b0cb5047e88384fb01fe07dc2a7811e83ef13ec47341e788920c142798358837303e4336905a81f3093408581b50d0a06e420889070542111c27384f909e6176c03a83c9008e19cc22180b3039a07dc10a864501f2079c7cd4687a0b2152483042158072030c0bf8215017a01c2342c68520d5104e2ed82fd008e174420980b314311a162a4907e83eb11540fa424d849a19d6132866b801e3cc22d7c1550b5d1806266864e849b09342d4c66b04c909361328675000e003c0da84510a86138c300915922b6133408590731cc23e0c83b80ff11ce26fc38a811f0b520932341c4510c0115de38a860f0dbe15dc381467d801e416233bc00f20d519d6132800f00ce41aa339c907054205cc2d080b308e1040e3e4810280b7016c0cc44e5801a09920c9c1931f05094626c85c6846f07441288b31046d129e257849d09c911d600784a685bb116c071410383a211d202dc05b05b903b608180ec8ce3003c0058ee88cdf002c766466da0fa16560e88129134a1f242ca466b801e41b20f3c1e715d11976007800b1d95196e16383248be317c478f4493892604aa1a9c3530351196629b9106882b1054038425b8142096c5af45f180823ab2281c44f025e08844168a02841b1154106449f89c210b223fc2c102e90e7626c849e84b7133429b825a812b029c174847f0a0617c4350839d0b52025232bc2c10c91014626b80508ca71384327c9d9025d193626d8adc8c97001c13246298c523f72321c00b04c918fe114899a8bff17fc237461b890204bc223914f0c360fda277c3650efa13bc43241db8862076a31bc48110d62b72318c9e3044103de07b89e308dd17ee2fd85268c5b0a6c0a583d106b21f02315c2b10c9103ae15180ea8c533f542168fda8c4f20cc0954409879210241874625889e0fa230cc44f090117f61588174837b440c8858715037e06f4158821b0b62186431e42c9843e0b222d2c2b102810b662ce85f284af14b425440d981b209f20fcc50300f2095c2dc82d903f10abe28180790bfa16e2057c2af011a26fc2d280ae8c4707540a0461f88621c3230dc4cd15b9185626b849e8c2710bc159414788620394521814686a709fc1a946119f9e0aec7db430f861e0fd20d0c2bf02ea05040d0877a8c1318240b2460d83a20b1c0a0460b899a0c12304c7ed1179073e15f814081df073c0a0402b81de073401545ed825e20b426b887a872b12bc351888a85db116c10f843c855f28644588263061a07f202ec8e701fe26fc1ca8037055e0bb404280c5078601742f6459f8b3e239a2e7c5790ab111965108346861f173c1f9417f84f209ec1c582f3061a0c3c01e4095812a05fa048c50308fe119404888e68c0f152c2604359879201d41ac460588aa067a296c7150b7214b42f945ff90d60142128c1bf07fa09420f5c34703d60bca058c0b103d200da201c40108063b9a2fcc59d0d41173e27384168b4f169c38e44398872173c25645238956148c25640ed823e03b202dc27f00b517de83087d91fad17d620583c88be71a6432986a0840308041d98a5e8be3140c07941ff8af207fa0f8c70703e1177e2ef905a8927440c46c4415892610522efc66d1fa109761d7825d0df513fe573894711dd0cfe27f833e89cb139406645db8a9627922e8c3c9079613dc2564533825e116c5804519864209f419744ef8c0e17da243c00f0e950eae1038ece872f003474d432fa0f20cbc7e7435f8cf61ed435286890be61c1431f863486a30d4400580051c990d4675980071c3d0c4600780091c9d0bee74683ab1e4907860f081e3068d03ee07d8311090e0fd213ac33904fa09ec1cb827513dd0be626b87fa83f317f417c41c386be433a083c3a10c9903ae26280ea81af146427740c988b206ca05acecb016a071c0f480b705b614343d885d905c203a42f381f904f6224c1908ed1038e07341588ed31d623b6c0648585028a16ec06b8ecc816b176405a87d31d9502d605b8107016a058c16d85011db603a405b82b105c2070c083827b064202d443280c99db23a6c76a837f05f607ca05ac107016e09ec19082e1056203a405a88151db23a6c7468ea901920c9417dc537099a136c1a840b586420b8416782b101d20bec0ae8ea91d363a3476d80c9064a02d429b84cd06a312b476742fb843608ac76a8ed91d1a3b6c106837f088e116c26683f71d99041e05b81c30bb20b8416782db01d2021c060810705460a6c0478347007608ac11483f90e5e0bec05b82e101d2179c2f485db06a2) (ReplayFast.packedGroup 6 0xf1c2aa80fa824b1a7c357405d89f607dc4df8b5f024a017232dc2650bae15968cf8e60827723142b240fb81f63c3436c80fb04ca196c3588f2b0de2010c09d8f431e963c6c2a380011e8d04ee13286f1057a010c0b2818302ea0504324830522da1d3c13f81cd065e17dc26690ff036610bc00080e1048a080c09d826e8de307ec370ce8f001a3d0a358c47b0d61196e36c80fb04ca1b8436e86e70cb607560ea8e2e8dcf3d0c0048e2c8cb7002432d8e368dc3099436fc0631e611b7671480091e591b6607d8f2501f619d2364cf23001e3cb228cc5191c4e003c7174519800e002479340fb8a3203ec7c043979d3a00347ca40fb8a3203ec364839708f63df4021869d8d3a3ed47d28f730d9b151c00090a28d3b3e4c34e8f70872f146413283971f051b2628c86c904c91b2e7d280091c811b267c186c5801238ea28cc5190d8a41a482c804303063f343d18547023a00042fb46c58a321af635e82648d7f42f40068ee48d7b41640068ec88d773af400690488d5700240068e1c8b1739cc0028edc8a3303ec35581b505e21aec0fd8043057a0c14266864902ca060c28c85f722da1d3c2c5819e83f70af4182814102ca05d426681cd22da09fc06f81b301ea07ea35dc6ab01f6099435d81d51ce11aee35580fb04ca075432dc5e5057a05040ba81cd04fe06cc7348e6d1cc2080c32d41d5857a00242f1814103aa41ba353c6a70d5d1ae635c8e83001a388a35cc00500123bb2357ce1b001a3982355c0fb0d561abc2f186b921d2437c2f2830521ce133422946b984ca003435c904708f7079454b81c907260bbc4c6831908f51ae63588ec68d5f099483c800900c63972355c0fb04ca1aac35786b9208a07940e482b108761ada35cc6b1209e003476246af84ca0b0421d86af0d6f010c2f185e50d6b0c1426686288d5f1ac435790368d6307940ab8a9714960722357c00d1d751aae13286ab0d5e3a0c0318e5a8d5f099400280091dda11ac021817b1fda17741a2832f02aa1c4a355c2c108761aac35786b10086391a358c26500c6010c72146af84ca398400680631c311aae13280090d561ab60218fce8d570994353c0090d3f001476540fb84ca03ec274469d865644f2274c4e91ee91a6640790288cfb19f4805468184ca001c7374565940e401a21dc15506561a6207dc26501f6159485f901f00163b740218611065e05542a38ac1027903ee132869d01f610ec1609076887715340218611065e055421d85b681f741dc13280fb0086153207dc2c10c220d140bd832f02aa28bc58287e90b7603ec8e88b2516421a04070469d84ca003c2a6901d2036010c160861102aa1d6c34cc5470b6d032614f80c904f119667ca90b90cb2020a346c29f0f8615543464695853e1f0c346c27907160bcc1dd8101068615c409b4083843e1e1c041883902a6440c51a915e8d1720247c643bf877e0f72343c0f9202d1a1617e8f248ce709141bc847186960bfc238466d885e16b2106c20d043e3e82335c4cd06fd196e21782768c073e4c1bf8f8c8ba30d7414f87c311560d841a145c78bb20d72232c88f08c916d67aa842d1ea516be316804685330d1c115850c82bb0b3c16d888f02ba0a641a3458f826e0bca2adc3f507e6139c03a430d843614c2157c0d1025d08962a38575065620f43f6873b0449079e2ed81e683f30abc0fc41eb861a07aa1c0c3810ab5153632e86028a0346dc28044a58b32129220fc5e51f6d0d4620f83508983002445742fd83360bf2086c73102190d8e1d9836283a7074c182840989ce10221c3d005132e1fbc25d88de86fb0a1c1c341f18a8e07c2142c2c10add08367d28fa1041a3e9a141c2bb20f1074e2a684c0829b0afc0ba8649085a14140a0828505060df42c781d30299165635887fc8b0f0bf480640e388aa038a2bec2fd2021152e0208eca81af003c06b452d80823b8227cc0411da10f3626b83cc89d3003c7c1448d86ea418223ac0450c2111c640c8222881313cc20442978f2e241c208829688c7010476744498bb61742202c607080a0c3a21ec7792115104e835855d20fd0a5e231830f09f20f942a5857d0dba0a5c371409f8006210421888db1486027a17ec77b05fa019205dc4d701761ff21cdc4d709b23e921cac0411d910cd60208e9a85fb010432e42f980024182126c4cd07f2093202dc207086e016a176c0411db100a601480de8597010c765406584ca019411b8610856b010c308424d916228744df42378086197210ac7150de215da0e7c07705f1048e2a1811f889e0882081c4550849035e081882d01ad03de12d8f5080cb019413240d7846e28ec45c406580ca19aa057cf111e2e10b478a406584ca11d4126810b01ae08540078123023e114403280af08a203dc0aa82bd01f2171c26684a916be073c29690db0b0e43820e7d0dd0b0e439207bc4510bb63e7c7d281d101ee133427a84e905da10f41e48fa1043605ce38a839b0a4d03de25484ad16be14b429b831f1f4102be22885af1f0501960da806501ee02bc0a983f9091e16d208fc24d01ae0854007811f001e176c33b81e71f0603e4839411f8216047c8354123801e042c091845108263e0c0aa82bd0b8e1334256853701e1048e00785db021605cc2098123120e0a840f3844709f2438c15a8fa48247048c7ce90d70fd2055415e80f90bc2)))) (q (q (q (ReplayFast.packedGroup 6 0x3442ba82c31cd507d6202802883a700a43e6808920c603ec01487cd01123e3401487cd0112074c0ea41f183ca11ec54b81c9026e08bc17741d59fb242ac14290a883a7074c01487cd2152425c032c065214d074e01487cd20e6427c0c683050c0e04d403141918082187c764418183a600a20bfc4cd07ee08f420b4167826a0c12059c5e30c210226059808901f63dc209ac4f309ce00a42fa830e8167022401480b3008a3f32059c089016603ec7ee41158bb6102207dc045005102ce04480b30bc60b042f28029008a1ad2059c4750051022604480291f063e2c0c6800d066902260448029016642c483b85470a5e0bb2059c089016603ec834854705f103ee0148041050a3b6c07cc00d03b5032e218898f11b50326160865702ea1d6c1958287215d030621885ac817f02cc08586570eb6051c23040b382160cbc83c81f120b102be54b81e5010d02661fc840b07ba12bc1f24089821600a42ed8041060a0c3c26684e709e610241e4840b011214d4262826500c61bc405f408986321d1a041c4af077d020600f846480f7097c139405d865607ca018c087038d00be1848201039100a60178031005201741e380758b8e1a3202ec031005e0f1c01485550073288414f827504f2032409b845916ae071c17940318cb600a6014802f04ca00e42aa846b00ba0f1c0758083053e1f0c34a85e304f20c8419c80c3096a0ac417980c909aa040404480cb018a12fc09a806900ea18f438286db095a133403d80af0062002471a8e330a0a38c203dc279056201ec04080b3013218a2059c6cb0d8a38f47d18f9f003611e2040cf7d010202660aa8b6b0229020e13280290bae0994014856480e315a42b2405d805200bc2aa846b060a02dc2ad84e709e60b6c16787430c5a0d241a34039805200bc01c805d053e0f441e3802f0f860a7c13c838b05620c842aa82650bca1a341798167096a27d40808537018a04d40388083023638940048f1c81071b743cd910321fe0a44247407180e21e7c08d8fcf1fb218147eb4071907a1e1c3d4907280bb00e401482650a3204ec1e380430c2201c427d9107095214dc2528a6101060bf402e4071827601c4007800705fa083474181f51cfd01c643c805d03ea1a6201cc029005e09941ae80630ac900c67aa8f2d1e9a0b1c2da4029808600bc1e3803900521a343e185d1071602da014c265008600bc01c84d503ee18440188071060a139c279835913ca130c2bc83d10a6e031c14a80f5005213a203fcfa5001e3dea014c02f060a13341e3826500fe1b2404c82c700510266794800f1ea901fe18284cd078e055406d8785043a1e7441d811d064209f448c85bb076a0e4c03f8907088e10a203fc1fd0c7a111c1f7809900fd01c6018802f008613540fb83c7060a139c2798071095627940c083c880e300bc18284f30072010c07585590966241c2f34031805e010c26a81f7060a02dc27384f305b60b3c01885af053100c6017830509e6139c01c80eb006227941e4847d0bcd00c601780b705b60c1427980430bba2984239857907a212cc063829b07e600c4286801500e100e6017804309aa07dc1e380c30bb603e40c884e709e60f24205817f053e00bc02184d503ee0f1c06185db01f2064427984e70792102c0bf80b30072030407d84aa83230f1c25484bf055a060620580b302fe030401c40fb8a9e00bc06185db01f2079c02184d503ee0f1c18284e70796102c059817f07e600e401d80bd088645ec03840f9860a02dc8db84e709e60b3c286838f0792023c17140bf8d56162a017c3c7005d02067e180091c85017681380091ca100be0ea80fb04ca079c01785550d62017404083970d7e1aec16386e1017e00345b48ee2817f2da485c408180ba075401785550d62178c07d81e700863cbc0408f7d0cb23e6c22a819f1f31020681a86450926432c8688fe30dda433202ec26503aa00bc2aa86b100ba020405f8f0f001a3a2205fc265017e00340fd8e8a817f07ec796408181f6075401785550d6201740f38047146e14e426680810bc60994055c6f1001a3b4476b84531db101760ea802f0aaa1ac417885e301f6179402e8f0d1e7e3cdc79e80658c16114a02ec0430872079c132823900ba019416986b680cb17942f181e700ca02067be8f9103221a2a032c15503ce004c0408065208a03e485440658bb60b0457a8065095a12a42a784bf0792102c1f88b0709160f4c58440658582012400984cd09ce13cc54980e107922c3c8e8847701661cb43f4897f145e43f412380ab06460c9c18188d680bb08e42478f831f9e0f3c0aa8af4805f099433e81d501f6176c132805d060a155427384f30792102c1f98491007200ec4a180f503d2019405f8611005e3cc40078f24805f0c142668181005e3e0a0c0c00f1eea00be0aa802e817f29442a88337017e04ca032c1810e620ec402b405d83aa03ec0f3826500ba019434286c880cb099432d80430c221a1c0078065206d1a1e7ba86872009196e2a6826483ab099432d86a70dce075436f86dc83ab09942aa829103aa3c3a353c5550d4e4164353865b0bc60c142f284cd1f061bc6837907508a641da353c6a70cb603ec13285550de2002472f46f180121b6471d80090d86391407c85e50bc639bc0408e67029a39b236cc06310051a9e13280430d4d1a7e0028e7c81f7) (ReplayFast.packedGroup 6 0x10440378043031e07040ead04b1d82032c82841c18d6203fc057406f80ba00a47f28fc51ffa107c7fa8ffb1fee04ac0cf886b00dd05e60b4802907e6111c0bc8043031e06e4825819f20a106e654b81e5108d063e014817fa0463adc24381da82f30fd402e80290c223f140f28b510d62039c0e4416980ba066c30880c9808600a40cd80c920d9059e0698161831e22aa0a3c0e707ed04fe26485c9019a0a9c1558298826b11540d84115801a24ba089c4311da50176033805c8223151c84940cb801a063202ec05d00b200a4845842f025e067c25d8447019600344ed83da819700a423140c98052121c014818d03b63bfa02ec06700b902fe0f2888f0392082c023858d02cd017602e80ca8157150c07282410ef5025605f82248123179438a853f0e8617ca02ec06700b90226320816880bb022402c809500ba032405580290bc61aa437a83590b9a042c0888135057a02440148f86822300a42f2853f03f21b942238321033e192415e8fac819300a40898f3480bb022404a805d0c3a00a40b287ed0bca04443248271027e0322088c5e303360cac055816100520094848814d0c4101760148059021604440898f6712fa3d9402e8f62822300a404a808900b204440a3811502f211540cf9051057e43c20bcc7c720a5051e0148f34827f09fc2ea411180520254044805902160bc4064817b0221044e014908b0c0a4232088c5e50c92051c190853702260444371817914dd0256033808903ca07241588029012a04d62b79092812b02242f181e500b2072415885e5026a1aa416b86c1027e14dc04a814682cf0aa445541478052059c0a340958216025401486e50b723e1c79a8321099a2db20b3c31f00023d8209fc10b012a00a454b81e503920ac410d813f1e6905860149088828f00a4846413f805204f40958649043a20ec211832103de183c7d741358d6207940e482b1022b063c2f280fb80521752065c02920b903263dd82eb1efd02fe26688668113019c014901101120162055c0292075022601486eb211501d6122813e80b300a4836404f8d720992014c555078e00a201cc20b071e0722014c07500520c1420480bf00ea00a418284090a7a00e43088041009e02ac822805920ed01d601c808880b3406c2a68ed900060bf421888410f4a42c201cc02900b2010401c8074809f00a402c804f008201d40148059009e010401c404f8112013c0148305081202fe26181ff13c9027e05b82cf03d605841a3404f8052010404f80bf0f2e0a8448384cd052e111c064900d1d623dd480b901d08620b1c2128a05009d03261508029052e13343cb80410196051c76d8e9b01923b52065d07320f23e0c064c2c706fd02fe04f8029008202fc06480991d610326014804103061d3c0a38e9b13be13e205fc09f20de3e0c306900c813f027c04440ab8052010442c409f920e111c014804107723aec0b89036811306e402c4065801a032a02cc09f20ce027c7c0809f00b200a403283650f2e0fe482c848d1cbd019604f9063013e416402c8089058e019483480ab026a0992055c66b054102260449035013f02ac02c8029013e0d941fc879720ee428c09a80a5885e0292055c0590052027c3cb836507f202ac71d8f8306ea3e2a055c0c9011241140448f7d00b2027c044802906ca0fe43cb90371cae17a42f183870ccd027e04f80bf00b200a4055804521623f74366907681570bf4434409f81f602fc15f805900520f0404482f11f1a045404f8f930e0e02ac0bf860281573e4c0558f70822b0bf42f18f7481f702fc064c05901f604542f085e30192184208ac1150306059c00181358052002409a416780520a5c150411585fa03462f1900c817f022482280891efa0b0402c808905e2410403290470e0e027c07d90471f8202ae1a2832b1845027e42185a707ed019601481150609016602c8f810052011402c8065011240d482f90671f9a0b1c04f90690a8e0be482c409fa0b202ac0f38e5e8133003404f405981f602240328099005211a402c875f099a187403980bf0d3a0af40688fdd0ade42c2068c2bd227a189c0a0812f02ea04ac39687892206038487f837b048a11c205fd0471efa3f041429044813300a43af84cd06ca0fe423480bf01a2059c7c18f8f1f223e242bd835f1c760cd440d800d0131059e01481d502ce41dc02090a303823b620eac02920de01040e9d0951da20706006854882cf00a4361846900b21d7c266861d00820534378812f06e23b5a068d0431efa40f42299044817f00a43af84f309ce0d9423485e50c0e059c1e48495008218e42a6821b017e0bf40e08f74817f40dc81f8e5703a640f2032c065005241640978371072902ae4f480d10f91019607d80651f2202247be80ab057e3e0c7c48f8f005204bc216883f099a12b419a853711b502ae15f8f710c920cac7c982fd0bca3dd2032c089015642a484b8065208200a402281d505fa179480b40ab817e02aa09ac0410d5d02ae01482650082182c05540bf81f602fc09a41d3885e0d6a09ac0290bca01041a88264817f022409a80bf208a3f748588181857a15ba05fc135005201042f280bf0c2104d62ed813516bd022601484ef0112418c0448f8d03a602240c083b920e6018c8538e6b01a20df42f190168303074c0449073215206047ec81f521560cac51787ef107e)) (q (ReplayFast.packedGroup 6 0x11404a86110146026c16f81210082029c2a280bb210a3e14766800b073d02ee2e582ed03723e42053d08701763c2c0dc8fb4814704840518545014e421419680e91f09029e2e586192151028e051854321de0cb40748faa8147150c05d819e812b01140298121129a02540e1809b05be403c1ce8f74812b40cc1e6902a80a701140598123008a076c06a8073036a0d1402080950c3a08cc04d88650c220ac40e6805320b63b2400582931f02029c05d906680a715141958273041216dc5f087ef0fce16441c282270f42453c89987e5023619543d9875d0ad6144c0b684bd09b2068c76680530251025602281db00820d140918611012a418c30c905a812b035408780950c863b3204ac67f0146025476a40a38656151403981b5001604a414987bd0fde233c13882730da61b4414082b10706072416681cd10021ffc42787b30dae0e240518692821f0cac2a281e7210242142ab87071516133462d810f1f09079e0f3800b01763b620f3c32b02521fbc138827f03ce02ec85441e78656151422780210e6e247c41e879f094d048e02281db0082421c7ef8edb0a86002c1498f9302462b6c028c0512161076e02281c10082184401a8eb11c9620d40028002838301140ed86110382403a0edc045203a402c80d900f1f6e135c0b485b30411043e087871f05ca03ca01fc4db086200fa0ebce63098241f202cc05920b904168598e751dbe117c860403d863206b40f6803d020a14ac24b4037871e00da0eac32d1f09070e0b4900e8247048c85541c182d24074805809b15b60ac410c8f748373002c149419f823e43da0ccc4df025500be16f802f10ad00de01b8319068d063e15e862282ff151c08f417989620d5204ac44f012905a680b844f201a067c80a416780823ac2065c00907fe032a0b0c4ab110612b20acc85f025d00ae26682e90056157a0abc4d90c65052627e84ac828f18442a1822081b309e406c827f0d46199209fc0411d6904ee097882d09760e4208ac3fd0195043622d841a819b001413240cb83320a3c88a85668193100429940bfa29e18da059c0670c210096325826500160164134802500ce024670d807980863912032c06705690176325805d04d20094730818d1cd1017613480250276018c730405984d200d402c8029062200a40ac843c806b019401a802500ba41642f28fcd20ca418402184b106aa3b22032c05d0c22010c012900b20b208dc0ed8ec8806b00a482e802580ca009401a804300f204bc094800d01223b6a03cc02900ca032401ac06500ba00d403c86108123150444f4079833602fa01ac02900ba3f4a012c065006a01740128079008602cc04885e31da2003400188531046179433c9098816700a405985e3211102ce014857c80f302cc7ea402580ca00d404880790086011401284e51d1900960959103025e00a401285e90d8604a400680cb1db23b4c217819f0112111c76a864707e5032e404814d0bca3b5a064c04301f23b3a03cc05d006a019403c82fd017f107c057cfd701923f6a048c03505fa01747db806f8086196a032c06500b2186c83c4065806a0bf4032806f201a178c837406f80861b0c01485e90b0e17940228f31004a41c47659075086606c40448447029a41cc1f9864720ed019602e8fce807310cc285403580ba019403780cb0d52017401a80410e1e058c43780390122024c21780450c2205fc359840b095e0aa443f83c8812701147e74091808204340228fe8806b1aa402e809301220334217803500861acc25784b1017e179454b81e502ae05fc0e483f905620b9c08a86f506b20a6415480ae822b0954455827f21fa1fbc25d883f022a109445b84551e0d02fe0218166806b10bc01a83b900ba00a4308841f152e02fc10d86b309623ffc0e185311e41033606680430219033630881e503920434158858d02c1024602e8093077241c409f900d0bca0b2c21981e503920b9c021817f08161aa40ab8a97043610fc798906f20ea14c483986f506b20a640488149055241e445580cd0a821ba41b78573191504fe1dc86111e3a3f9c54b80bf043614c47f540938336184404986eb001e010c0ed8ed2815f0524066409383361844838804303361cbc1dc86a91d9641bc10381d720e61bd41ac8149027d01be037809300ba01147e0409380ba11d40208a9703ca07c40578093028e0722086c0f91da501be032805d00de032e086804302d2288c81b86b3096205e40658eaf0bca3b0a0bcc6eb206d05a60218ed3209a10c435984b1031e40242f29056821b18447e185e51f923f1c064c4b10ddd01be0378043038201bc02180c9021a40340b3c0cb1d6104360218ed301f24092064c04301921bac3218eca81933b4c00581db20e101be02e86110d621d443088a9703ca07241c982b102ce011a032c05d00de05a4032407980523f4a032c02900f2032402181d5008617942f18029152e07941c080af03920424158817f07f2102c27f817900b204540328431103a208c29b883b0fc2109422383f7021a0cfc34b81490c6a04cc12a8321115609fc136417f83720fca064c5e300523f1478f8ff71fea02fc54b830d1ff101e60148611008603240bf4035806a01e20c7c00f03b500d62af82e9006a221a0bcc0291d9d01be02e806f02d3011403980291fca3fdc06585f080df05a4014817907f2) (ReplayFast.packedGroup 6 0x2ac01784cd00fa43fc15886a10e0a02fc08c8ed481c341bc798907105ba41ca06ec2610a4d036e799908101ab41fc302906a819f41b479a86132115033683f90811e66038c83e40bf9d1a3cec04d8f3881573c0477e8eff05ba3a4a005c00b0ef5027e27c8f3680fb3b5410f8e8c80ef03fc2c7406f80520582036c0290819015e0dd8016807f017400b40078336001a012c03f002d0076792802500ae007202cc41d0205015e32d80430c2202ac806404b80ee0fea017c12f105a0fac1ea8212804b40440b1809e803b401400bc0071e4a005c0039011003a001c04f401d800e0094066800700ae194c80d4017804a04840038f25000e406c0e7806f0936001c3088017201a00bc031801d00ce3de200ec01d004900be003849b005e25342ff900e802f001c308802f01aa253401280cf09b605541cf84a3109621348b191d10f3a038406d811d022e0ac415b834f201e05ec0e5821b162201f4223804b002e278403685c1167e0d04102402f817e001c0128059015a03a47ba900d00c60b14158833d005d016601280bf000e02b40748f7502460162066c0e91ee902fe05f80071e4902fe03780072022001c80b84e30c21016626d8611080e0c9200ec2df0039001e003805903223cc205ac0291e65028e01481610e2e0d3202cc00702c60aec02c407f80523e1202cc007006300a4835402f89b6067425c8194803b145442b4007857641b47988057003a02d40058007005e11440188059039e010c7764059804a25e4308915b10ce3a0c02c8fa48063114426c81570fe2184402180a2805f02d400e8025005e03a40e7807e805f009400e802f016a055c30882c5067a20548db82b1059e114434187fb04a214dc4158153026645b41b480df00860d1c07a835103d200c205ac01d004a03a41cd824e80cb100c774402f89ae41da00ec265005e007202cc4cd01fe0f9a00ec025024241ec8428025003a001c02c80650a0e02d402180dd03a902d600580b480cb3a14743812f229e03a43268e3e80b302b4731401d804a03343378f330a0e010c308812f00b220fc8a7801c805f41b40128265005e159403280ada36e02dc16780ac805f099401783b90ac900be0128121005e0994012906d022201960978065017e028a088d0770016019c3088815058a010c15886711d3e0a8c26d842d1dd5015e0908024805f0094017885705be110411d8057011900763fe801d09b643b2045c45107d100960458f25004a022c08885532029048e031900c82234034045c675004a058c04582650016009409181111d9d048e0458265004a050c22881228287114424080a282231144110804302221842091c043028d022e01282650a9a003c045819f20da003c15a845110ce055c266815e81170994007906d02460094132819f08a2003c839808b0286064a0cfc00f20da003c0e790768323157479c41719e76189479b4143899a050a0b6c4511015058e22886310c9d057e2de8f828253174c5ba412384ca003c2b2411f8a8603c204ec8e50da2464404e410f8cee0992066c0071cc50096012905b004a402c82c800f031a4182012c025201e00d4725810f0c22010c0668eb0821f00a4033901080b3138c7d44025816600940878059006a047c0218611057615940af411f85763b2a087c0b3004a41ac83d8ecd001e065c41d805b0ca241fa02dc0431fa10096012906b00b641fa059c0290825016e005805a8147003c0058eee813f00a4807405d8082196a029c5c9067500fe01f812100a602cc02c403f80ba422c02e809f007e014c2778059211a41b4020842f001e0eac767861f0f7a22340d4893704fe422431f8500813f404402ec05d00a6043c838812f0c3e02460208ed280bb043c02981b500ba00fc08f91b7016e0b3c048816301450246020805309de00fc08781b500ba047c05b82cf236e027c06183470452071c0e682630856111c091814506ae05c488a809114223b42091d07320de0694765409f813e00fa08fd059032204ba04fc0e9236e030c04f410fa02202ce0298045016502ee210868e815b030c14c40a381860d1a029c0a300a641ec808823320da003c845842f05ee04bc84484bb0f6220dc73240a7926e090c52740a380a641ec020908d21163b3c04dc44f006501ee227880a80a7014c02286110a86010483f84851d99014e029803f00f608cc432809b0e2a17ec2c2409b81360ac411980450c22150c05187b10b0a1c1405390a301ca10cc17640a789ae165434740a38a860f34340407b808a18442a1811f213e039421980411da9014e0b4809b056200fc11980530b0a1c1438a816520361d2426b868e80a705a401f886504661ec472580530bf6406a029c5ed2019014626b833102ea197c313403f80a200fc02086431d9d0146808803f808a02cc029804500a20484051809b0c220b7c03d8041014e421c7c29085007e3b32053c00f014e15141db86151f21029e00782931f2501ee308900f1eea05641494051808a014c051809b0562014406e85df0082416c7668273100a236a028c05303820114051861101360ac402880a715b6151400783b71f020cac03d40a7801e185409487ef0f4e419a028c05303820114051861100a22b6c05380ad1f25029e00782931f010146007854300a1028e02982bb0385025684281f32101014e02280b300a6))) (q (q (ReplayFast.packedGroup 6 0x178c081809902763b42045c1490a3a13f42cf8a608113050415882bf137e13f40454069886a1dda027c04f01124162027c069000601442f285e30112051c0208045065e44f402781490a3a0024530408980d201043f9877a80d3178c001802900d238ac79880cb1e6501a6014816320d604bc25d810880cf019c0508b5f024616642e740678142049c09140098b86166416c40038bca014403380030012424c836908b085e16b40218fd280130a7c13d832100a200240cd8165025e452c25d815300d2150419980010c5d01a614f827904f60e2c2f190a5213a3f7c50885a30ae239c40808188801341c483a90790a820c2a001c5e300ce000c836908b21122b64097883b0976033c50880351cc9000e00485e300a2066c09784bb00d242bc31786910a820384001406989620ccc2a090a5213a10bc50884671ce200d4843400980a241c483a907920b217bc356400380064284841842f006a39b400481a6800712c40c384a120fe214c01a8e690012000a033c0510bc6019c0348ecf2116422400682f701f241ea034c10300d23b4c76b8edb0a82061a034c50b215e05e48524067a0e241b4765803920f100160028e8080a3019c0578051053e09e415887c30672178c06180290256440c03480bf13d241ac13c85e5005241fc731842f0082062407280db12520b4429b80a280d3014405780670256440c024829f04f20ac43e183390bc612d487f81bf02c6086c0e681b3041e034c2788101020e0314034809f00d6045c1d483e880d7152c7984067815e01442ed84b50186054413584af0f860ce414f8279026e0d1c2f185e5005204ac097867b097620fc033906b0112040c1ec83df017e13041fc800d00d63882033c051015e04bc25d812b220647442ed84b50186054413584af053e262407a82790562178c87f81bf043607340d9850300ce040c1ec83df023a06c41f180de80cf0a7c13c82b10bc606d483790730c46019c7304089820600a42138537095612b44fa84af099a1c141ef800d1df23bd47798e910d12022477d87151ded02be05780510052416c02880af02aa01040664109a0fe10bc0eb40cd80a202bc0aa85e30052055c2f286c3036a033430e8109004e42140a6908282af00a42f1907c82ab00a4099d06b0052047e04c8ecc817f00a483e40af815e178c02880bf02c604cc024811f027610bc0208f468267040c09d905e817f02bc2f185e500a2066c05f813307fa158c01486c302c604ec1f4828b085e13340aa8257004e428c0a6862e82ab01041d3413382c6012404f40bf815e0144081813b00a2178c0e940afa0b202bc028816300823cc2057c0510a06178c2f280290d8602bc05f906f004e41dc0a69074824713140c2411f8a5a3d1208bcf391e6e03ee217813a815f01dc0578041022e00343bd40af815e03760b18f38815f02bc2b08076815f058c79d40778a0641ca033c7c306720a7c40a8279018601dc06e821680a3066c0338051053e179440a85e3015e09e4158811f20da04ac881908b211210bc4f481b11cca111c07d83f307ee103c2058718823f04bc41f84bb20da033e845908920f616fc23180ce815f09e415880af211a04ac881914320da3cd402084ed087e422c31090891d9e10bc32083550316198460940afa0da048c287405180ce014482e4067823e019c099829f102a1794057819b025e453c0a9c357112904ce08f806700a200d41578e5e823f047c14f8815026617942874133823e178c14f881500ce0db47eb80e11fa904764c487f301fe0472025c45104ca06c41e9804a823f014482d805100ce178c83080e120bd01e6797861320c1019e08f8079053e2054033411f80f20a7c40a811f20e23f3c2a184850a95047e8358f31023e3f3a03cc05120b101de03b898880a309a4028803500f2044c03c906c82270abc7324103885e044a03cc0510266040c1348035055e39a4000854300f1040e028813304d200d42728102828f3984837818f1f0504ce02881330287010c033c0671f9d04ce0288269006a0466092826482070abc70d40e187fa040c145407d8256440c097882d0c9e09341fd407b93f20e62028c5e500a2178c03d812b028a440c3d6906b20fa420c83d8111210a160c0b588a71cc63e1413f80ff0ae2143a028c5e300f6038403e861d0256442c36180508207160424e800080a3009c028909121120534847405180a2426c85690a307fa040a028c2bf07ae014484c408ba136022c79f407d80fa04aa070c5e300f604ac070807d0082046203ed07720da22ec837407b80f601f4022850e80f701f42f1807b008202fa03dc04100f5048e84686252111047674d8f890b7e3e2a03dc13d107604648398ecb00f641c208cc4e5022f3b543128ed082233b34841907f20f605e4835407d8bc606d403e871501560ef42bb8321071a08d41e1862b108901f603e80da821302ac1de857700860a72055c71502e618f4244846d0b4217ca03ec07d0bc609a4095818322061f840708715037a073405590ff056207741d28845036604241d982150ae20a32070c5e3027a20ec07180e0820712c42c040e382e2114430983e9212901f62f1807d017f1c540958183220606f43f081cd015643fc15881dd108a06cc1e183bb042d02ae0e6821b036e149c0b990fd0bd6220203ec12b2206115c13280e1001a) (ReplayFast.packedGroup 6 0x12027c1e5152e072409b8a4a800b001435c814f015e1a7c027404d84ca040400680a720de0994080800d004e02d401f81e503920b5c54b808705ea03d4158821b0bca029c01181830f1641c483a80df099a12b425485f30a6e12bc38283c5009a41e403990728203001c0808ecb020604ea080c0a71da102d613280b5004d029e01380598bc600fa01ec47f0045001e014906b000e029c0118029007a3b348408041047e3ccc22a80590bc6010c2888fd10872099c2d540598052009c0538ecd00823ccc0318059085e41fa01ec101004e001c0f281c9056216242f180a7004600a47668f3300863f4421d803d210d040605d8026800f029c0038027005204fc00b40a780920552003c02920d600a408f80270082001a02ec00100521bcc3378106804f01740149039026600a4013802304d22b5c02185de80bb0174053805d1d76099402e800d206d017601180eb057a01743048027215e00040c0812f0c2241d41b880431dad01fe0218fc080473e0c080807f0bc63e2409d804b0206010401141019f0600fc08040678bc60114021813d025e20ec416806700520fec22882b30ada013c40584b680cf019c79c41078052408203ece61008a01f479840a1898a0284093882681d7179407580a1008614dc2a68043005201140cb846f1076109c08384311e621144835410780523b342288e8c81d7179401f80eb02030aec02e900481d740340758611206e41647c182fd030241e2036c02904a601b207cc3a102f903de02f8f4281db0a1c33440e38082017a007c00f028a44cc103843706aa06a4330826e81b71f5427a85f881830304014825881af17f40e240d380ce3d1a060c0c10e8d01d62e18074819f00047db4099813200fa066c5e501d60092062c0290b2d02a6095910b01524242060c76f0a520fd200ac1ab039200540e340219e3a00847a740bf823202ee0318264816b018c0924005800a3baa057c4e108a5029e02080a382c63caa04fc1e5099e22aa04ec29f0117079400f81c91156176416d80d281030eb404f8e2e80cf02d40338e2b008604bc24c8e8c80cf3c64005c05f1e5e02042a3832b0016019c1858f3c8017020419585470042187400b801d1e56002c89e813d0ade0884265879d22fe0ae42269195013a046a010c03700423db42b08f56804300840338f3d0116151c195830a8117017c01b8f4b02fe3d22010c0370042096c07b866d1ed9008600e80371e7a04f441d802102b60aec7ab402180be00dc7a580211e91017e79c803701463cf402f808b1e5600047a080a70b5a09dc30880ab80860bea053c42f1e61017e0538f2b002e117402f80a71e56028c79e82b105be0b840558f4d1e1e127c7aa40ab9e6e029c79580370256442c02f801705b622e426684ad0f8604c42e8405f814e3cac0518f3d006e00a47af8f5901560ac41708f5d028a10b43d684cd00be12b429b830b1eb502ae22e8016814f00a40538f328147028c79580010cea0072053c001003a3cc406b8f368147179400b409f87fe10047a64067806e019a040c0371e81017e190827b04fa09fc1588a290d8e141201bc0291e66140c04f8017006e3dac2f18f5101f63da201bc037013e005c2f18f36806f3cc404f80170516060c09d8115099a1f840318a3703ca223c04481c9008e0204158824921fa09fc455821100be00da04fcf2b00020bf400e406580ca40e204cc88f13320d1c16a899903c20722046c045002d022e2f18016811308c450985c880f7005c2f185e5015608ac044801703c601ea044c5e3090617941b387150732034c0d9841913dd01d627580ec807b00f4039ca97046202042f281e50392162414c82a91156034c1b08991042a0bba038c02520090176000805d0039009e03882fd0002022480881691ad60f84013861d003a01cc361812b02ca442c8a5807520361c540de808b05620af42d8869b1eea13341f687fd0946111c30885370c7a05bc3078445045a0c7428d408b8256440c324808b02e901d60b287ed0256440c15f83cd09ae44f451f8a2b21fe14ec03a80ba811719cc87f408985fa000400e900d0132059a038c00105fa1b0c032901504d200d4806807103190216020854c80cb000480782fd210d00be26b802e80a3081c21980a6801300243ea404f80ca387a001c70920d5000600087c3053e09e41c580510006010c1a18211036607342d282788007000c014809f20d601440018001013e1f0c14f827907160ac40a081cd03660d841a1804501110006000804f0062000a027c00120b200040278051030604ac3f0910b011601141978ad704e60ac40428f8281170004001808982c63cc2034c02920b5000600080030052416c000806900f304bc41f804100f101a6034805100020222042c9bf011a133404283eb07f22862044d0691d9203047e640698002000c014905b008a0004797812f107e076415940239e2203ec7894013829213f4045812d11cd0006001802900a2027c009908720fe00042a3805a8027013c001809f008200a4013801300a2066c2f18183025e04f43a787e1107e1f3c071861d0112028c15e8ad7037e43f487f8379039a09fc1a582ff048a06cc10180430bee185c3a680230fbe077c111828b07d204ec26e84d1089601a2051c1631e190226014836b0111027e0018029013e1394766409f8006)) (q (ReplayFast.packedGroup 6 0x41b4008900d000240dc00985e920e2179483a813d025620ec00b8f3100363b2c0b68433007200cc007813520f2111c83983f707e613341fc86470031006e00b8f310286003c07885430d59005e0208ecb027a20ec83884330746024a009d06f01a20046001819b004a0044009800b04c9004e00185a90006066c012801105fa0a0c15d804902ca452c035802d15ba1204435800e802340fc81b800300223aec81d836d00fd0046001903b02f20c5c333400f801e043c807400f80061794287810b00b6000c088400b80021532003c003013a0092002c00320f640ec0668377053e007c04580c08007000c0b180128007004c00780110336001c0058f190156003c00880030026001c0c187bf00be3cbc002800b1e3221c40218e8d09ca01f2009c0b3001d0046014907f000e0372007c007003a0004001c003005240e405180078082001c000800f1d621394806400f8082001c32e877a800f010401e800380260104007800705ae0b9c00b80130006004404f82a905310046007801300060c6c00b800705ae0b9c00d8889111e0d1a003c00f06360014001801301d6001c00b830708d600a406d80210872178c03d84c7068a09742ac80110956018c04140218086004e007831b000a001c010806c802300147ca8fe1065e03dc85f90b7017242ea007c03f0bc6003c00980110046032c02c4023801e004408c4013802600460078007007e0794062804e801f001c0148011001e001426380232166430c03180a48047010400780050022009a007c03f00060264444800f0022004e05d8030801f003c0018041006e0bd44cc84490b8a1494009860101e5004e01f800301320844008800f055206cc02089f91302161425686db0daa008a008c007007e010401481e5008611ec03a857e801f001c01f80290022003c0f281c9095a148c24b80e708f6013a007c007007e1794001803b01322664007804d09ee1c840238043068a01442e686fb00250146001802908da257a023c03f001e011c0338154809b0044256400f802212b40018233007613dc007403b800e000c01d823300a500ee003803f0bca001400880290076432486390c52186430435286e9028a1eb44f3866280770014013c007004d004601d8003007e223c008804d0b1203fc02b404d807602fa008c04d007614dc003803f000600a4002804f067608cc08280e501e20042026c5c9000500ee0018007007e17941d78043068a008c23d846b0ab217142cd859d12bd008e01f80030132004e10882a902960dca008ca250651003e01f80030112164a003c003024203a405b800702ba0234003c0b705b6000c074812101f2013400b88650466001c011809704c6004c00887b115ce18ec02a83150e41001e001804d002e219405b82db01d20b3c09080ad0082176c061801b03d6054428480c68007000c007800700a241640288003001e001c03c803a80b3139470d4051801e01dc0078503213e13942a980e31da900f600490368077000c00780070d7900862728ec8802717342e2855900dd004604b804102ed003e00180590052420403290390d860004807800f210a0514008913300d20084158837f16d2133479984ad008214dc02e851706a6004a010c00f005240e403286c3210a0044034908115b245fc83f870704fa0c8400986cf0a6e1ba425584c52105003e00185e1004201a401490390002403c03286c3210241fc84181650dd204ac3e8910301b20ac48a18f3300823b34007906a804300a481c8001201e019483f80050a3a008409c84af21061f4407640218bc2000e0108029007604bc02084bb107e41fc835800314890046000826900524214008900e807700840149081004200a406a8f32804f058c0694021807a05a4000803b004e41c483990370c820144798845b004206640f2885480db048418d800520b1014683980411d96026c838403d8076009c0cd803d002e41c483980510a9500f6839803d014607441648f30807b41c481b81d1028a44cc427854a807741bc013c03b007a009c02085531e6d013614f808b06b900f601d84e51da100ee07d802789ca009c0b1809100bd009e84a803b09ca0ff40138ed320c2427c020803d021a3ce201ec0050076018c0f280c4807705a484f909507fa04bc41684bb06262382013c001207d008e036824a80370bd43a34015810a0072009c029012a421a008c1650fda001401482bf226e182407785df210602847314009825e0dc475d4007800e178c15d8168800f178c00480070aca1dea004c059206e178c0b481a1000a0bf40099076800f016481b4005804e00fc2f18027002200fc002802904ca001c03181e5013e2a5c0e481ad002a0aa40114007a0de0014008801b01d6009c003803f06c60104014807b001209fc0d782a505520d1c11580d6801300fc02180090082027c1e88559095a04bc266882d07d60fb422880808037009c008803f000a0104014801b03ca027c54b81c9035a005411d80238416023c058803b05ea02f420a401b804e001c13280050082018c00d8021a0e60324730401b80860082008c269004e00fc002847b04ca009c0318007007e0014024819b0046013427082c1007a04ac88591d107d6037c00d83010a3e00443c780fc809b009c0319076800b0994053802704d2001c01f804d0bca013c014802300c6) (q (ReplayFast.packedGroup 3 0x2c0258f2a80170104003800f000a004c2f181e50016157c84d80e12145002e003800f00263e2c2a98f0c801300040028013000e003c017800d1d763b640f2855f02b23a6a003c2650012004c031800700690026001800100260024009800300021794821812f229e001402180611f81000e001800500260044038801d008a0104067800b1d6210c414440058006004c0898005002e00d400740178006005c79a804b0025005e0018013008204bc1b88ece800b000c00890110002001400180112022000481d801706ee3e1a00bc0030026005c84483fd00224044000903b024202a200bc0030022178c80840138006) (ReplayFast.packedGroup 2 0x185e50016000c0048007001e001400980010252178c2b64001800e003c0048e6d00260ffc00180012086002c002812f09a620b43b290ad0a420fac0158f8e8017000c00080090db2004a004c2650012004400a40098012010400080050026001c007802f02b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32594 : (runProg 6 (evenMask 217) (s32594,get4 s32594 0) p32594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h53 h57 h66 h67 h73 h74 h85 h98 h101 h114 h115 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s32594 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3578,(R Z7482 u118 118),(R u1 Z6 1)⟩,⟨Z1041,Z4972,Z1041,Z1041⟩,⟨Z1828,Z5586,Z1828,Z1828⟩,⟨(R u114 Z2670 114),(R Z6676 u118 118),(R u114 Z2670 114),(R u114 Z2670 114)⟩⟩,⟨⟨(R Z325 u3 3),Z3794,(R (R Z7656 u21 21) u85 85),(R Z325 u3 3)⟩,⟨Z1309,Z5070,Z1309,Z1309⟩,⟨(R u48 Z2044 48),Z5798,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3005,(R Z6845 u98 98),Z3005,Z3005⟩⟩,⟨⟨(R u74 Z594 74),Z4201,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1425 32),Z5237,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2233,(R Z6084 u118 118),Z2233,Z2233⟩,⟨(R Z3208 u118 118),Z7018,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z775,Z4773,Z775,Z775⟩,⟨(R u32 Z1578 32),Z5368,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2389 112),(R (R Z6401 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3422,(R (R Z7332 u21 21) u85 85),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z160,Z3639,(R Z7522 u98 98),Z160⟩,⟨(R Z1170 u21 21),Z4996,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1873 37),Z5658,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2796,Z6722,Z2796,Z2796⟩⟩,⟨⟨Z359,Z3831,(R (R (R Z7679 u21 21) u85 85) u118 118),Z359⟩,⟨Z1342,Z5122,Z1342,Z1342⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5837,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3051 u115 115) u121 121),Z6923,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z647,Z4389,Z647,Z647⟩,⟨Z1466,Z5265,Z1466,Z1466⟩,⟨(R u48 Z2261 48),(R Z6152 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3260,Z7079,Z3260,Z3260⟩⟩,⟨⟨Z897,Z4907,Z897,Z897⟩,⟨(R u32 Z1627 32),Z5408,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2432 112),(R (R (R Z6456 u21 21) u85 85) u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3447,(R Z7358 u98 98),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z3670,(R (R Z7574 u21 21) u85 85),(R u69 (R u65 Z221 65) 69)⟩,⟨Z1201,Z5019,Z1201,Z1201⟩,⟨(R (R Z1974 u101 101) u118 118),Z5712,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨Z2841,Z6777,Z2841,Z2841⟩⟩,⟨⟨(R u74 Z501 74),Z3863,Z7699,(R u74 Z501 74)⟩,⟨Z1376,Z5154,Z1376,Z1376⟩,⟨Z2168,(R Z5934 u118 118),Z2168,Z2168⟩,⟨Z3104,Z6964,Z3104,Z3104⟩⟩,⟨⟨Z695,Z4565,Z695,Z695⟩,⟨(R Z1514 u85 85),Z5298,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u37 Z2312 37),Z6272,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3321,(R (R Z7117 u21 21) u85 85),Z3321,Z3321⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4929,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1651 96),Z5473,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2472 112),(R (R Z6484 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3498,(R (R Z7411 u21 21) u85 85),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u69 Z277 69),Z3733,(R (R (R Z7638 u21 21) u85 85) u118 118),(R u69 Z277 69)⟩,⟨(R u96 Z1242 96),Z5053,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2009,Z5753,Z2009,Z2009⟩,⟨Z2965,(R (R (R Z6819 u21 21) u85 85) u98 98),Z2965,Z2965⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3880,(R Z7763 u98 98),(R (R Z538 u3 3) u9 9)⟩,⟨Z1401,Z5196,Z1401,Z1401⟩,⟨Z2209,Z6020,Z2209,Z2209⟩,⟨(R Z3155 u117 117),Z6986,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z741,Z4717,Z741,Z741⟩,⟨(R u96 Z1547 96),Z5344,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2349 48),Z6336,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3352,(R Z7153 u118 118),Z3352,Z3352⟩⟩,⟨⟨Z1016,Z4946,Z1016,Z1016⟩,⟨Z1765,Z5537,Z1765,Z1765⟩,⟨(R u114 (R u113 Z2550 113) 114),(R Z6556 u98 98),(R u114 (R u113 Z2550 113) 114),(R u114 (R u113 Z2550 113) 114)⟩,⟨Z3536,(R Z7434 u98 98),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3613,(R Z7496 u118 118),(R u1 Z39 1)⟩,⟨Z1115,Z4976,Z1115,Z1115⟩,⟨Z1850,Z5608,Z1850,Z1850⟩,⟨Z2674,(R Z6688 u118 118),Z2674,Z2674⟩⟩,⟨⟨(R u69 Z330 69),Z3810,(R (R Z7667 u21 21) u85 85),(R u69 Z330 69)⟩,⟨Z1325,Z5077,Z1325,Z1325⟩,⟨(R u48 Z2050 48),Z5807,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6885,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z616,Z4221,Z616,Z616⟩,⟨(R u32 Z1432 32),Z5249,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2238,Z6100,Z2238,Z2238⟩,⟨Z3228,Z7034,Z3228,Z3228⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4814,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1582 32),Z5376,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2403 48),Z6428,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3428,(R (R Z7337 u21 21) u85 85),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3645,(R Z7529 u98 98),(R Z164 u3 3)⟩,⟨Z1180,Z5001,Z1180,Z1180⟩,⟨(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),Z5667,(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6735,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z378,Z3850,(R (R Z7683 u21 21) u85 85),Z378⟩,⟨(R u74 Z1350 74),Z5137,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5858,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3056,(R (R Z6934 u21 21) u85 85),Z3056,Z3056⟩⟩,⟨⟨Z654,Z4417,Z654,Z654⟩,⟨Z1482,Z5269,Z1482,Z1482⟩,⟨(R u112 Z2275 112),Z6162,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7093,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z908 u50 50),Z4915,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u32 Z1632 32),Z5417,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2436 112),(R (R Z6465 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3454,Z7366,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z247,Z3697,(R Z7578 u98 98),Z247⟩,⟨(R u32 Z1212 32),Z5029,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u37 Z1980 37),Z5723,(R u37 Z1980 37),(R u37 Z1980 37)⟩,⟨Z2865,Z6793,Z2865,Z2865⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3868,Z7704,(R u74 (R Z508 u73 73) 74)⟩,⟨Z1381,Z5167,Z1381,Z1381⟩,⟨(R u74 Z2181 74),Z5958,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3115,(R (R Z6971 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨(R u74 Z704 74),Z4605,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1519,Z5306,Z1519,Z1519⟩,⟨Z2318,Z6282,Z2318,Z2318⟩,⟨Z3325,Z7124,Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4933,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1655 96),Z5479,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2476 112),(R (R Z6490 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3505,Z7420,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z287,Z3760,(R (R Z7642 u21 21) u85 85),Z287⟩,⟨Z1254,Z5058,Z1254,Z1254⟩,⟨Z2022,Z5760,Z2022,Z2022⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z6824 u21 21) u85 85) u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z557,Z3884,(R Z7768 u98 98),Z557⟩,⟨Z1406,Z5201,Z1406,Z1406⟩,⟨Z2218,Z6040,Z2218,Z2218⟩,⟨Z3163,(R Z6995 u98 98),Z3163,Z3163⟩⟩,⟨⟨Z746,Z4733,Z746,Z746⟩,⟨(R u96 Z1557 96),Z5351,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2360 48),(R (R Z6354 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3375,Z7159,Z3375,Z3375⟩⟩,⟨⟨Z1021,Z4950,Z1021,Z1021⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5541,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2628,Z6578,Z2628,Z2628⟩,⟨Z3555,(R (R Z7448 u98 98) u118 118),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z3617,(R (R Z7505 u21 21) u85 85),(R Z61 u10 10)⟩,⟨Z1138,Z4981,Z1138,Z1138⟩,⟨Z1854,Z5613,Z1854,Z1854⟩,⟨Z2750,Z6704,Z2750,Z2750⟩⟩,⟨⟨(R u69 Z341 69),Z3821,(R (R Z7671 u21 21) u85 85),(R u69 Z341 69)⟩,⟨(R Z1333 u10 10),Z5091,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2065 112),Z5813,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3031,Z6892,Z3031,Z3031⟩⟩,⟨⟨Z628,Z4249,Z628,Z628⟩,⟨(R u96 Z1446 96),Z5257,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2242,(R (R Z6124 u21 21) u85 85),Z2242,Z2242⟩,⟨Z3235,Z7062,Z3235,Z3235⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4854,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1602 96),Z5386,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2408 48),Z6446,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3434,(R (R Z7341 u21 21) u85 85),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z185,Z3654,Z7551,Z185⟩,⟨Z1192,Z5007,Z1192,Z1192⟩,⟨(R u37 Z1931 37),Z5686,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2823,Z6742,Z2823,Z2823⟩⟩,⟨⟨Z391,Z3855,(R (R Z7687 u21 21) u85 85),Z391⟩,⟨Z1360,Z5142,Z1360,Z1360⟩,⟨Z2144,Z5865,Z2144,Z2144⟩,⟨Z3075,(R (R Z6947 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨(R u69 Z664 69),Z4457,(R u69 Z664 69),(R u69 Z664 69)⟩,⟨Z1489,Z5274,Z1489,Z1489⟩,⟨(R u112 Z2285 112),Z6240,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7108 u21 21) u85 85) u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u114 Z927 114),Z4921,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R u96 Z1643 96),Z5453,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2459 48),(R (R Z6470 u21 21) u85 85),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3462,Z7381,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z263,Z3704,(R Z7613 u118 118),Z263⟩,⟨(R u32 Z1219 32),Z5033,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u37 Z1990 37),Z5733,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R Z2888 u118 118),Z6802,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z518,Z3872,Z7728,Z518⟩,⟨Z1389,Z5184,Z1389,Z1389⟩,⟨Z2198,(R Z5990 u98 98),Z2198,Z2198⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z6976 u21 21) u85 85),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z721,Z4645,Z721,Z721⟩,⟨(R u32 Z1523 32),Z5319,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2340,Z6292,Z2340,Z2340⟩,⟨Z3330,(R Z7133 u98 98),Z3330,Z3330⟩⟩,⟨⟨Z993,Z4938,Z993,Z993⟩,⟨Z1723,Z5487,Z1723,Z1723⟩,⟨(R u112 Z2480 112),(R Z6516 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3512,(R (R Z7425 u21 21) u85 85),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3764,(R (R (R (R Z7647 u21 21) u85 85) u98 98) u118 118),(R Z299 u66 66)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5062,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R Z2027 u101 101),Z5778,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R u114 Z2987 114),(R (R Z6828 u21 21) u85 85),(R u114 Z2987 114),(R u114 Z2987 114)⟩⟩,⟨⟨(R Z563 u67 67),Z4037,(R Z7825 u118 118),(R Z563 u67 67)⟩,⟨Z1410,Z5212,Z1410,Z1410⟩,⟨Z2225,(R (R Z6053 u21 21) u85 85),Z2225,Z2225⟩,⟨Z3175,Z7002,Z3175,Z3175⟩⟩,⟨⟨Z762,Z4743,Z762,Z762⟩,⟨(R u96 Z1561 96),Z5357,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2364 48),(R Z6362 u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3385,(R (R Z7295 u21 21) u85 85),Z3385,Z3385⟩⟩,⟨⟨Z1027,Z4958,Z1027,Z1027⟩,⟨(R (R Z1812 u97 97) u115 115),Z5545,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2648,Z6632,Z2648,Z2648⟩,⟨Z3561,Z7454,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z3632,(R (R Z7509 u21 21) u85 85),Z154⟩,⟨(R Z1147 u118 118),Z4992,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1867 u98 98),Z5648,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2757 u50 50) u53 53),Z6718,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z353,Z3827,(R (R Z7675 u21 21) u85 85),Z353⟩,⟨Z1338,Z5103,Z1338,Z1338⟩,⟨(R u112 Z2076 112),Z5819,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3046 u115 115) u121 121),Z6918,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4333,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u96 Z1456 96),Z5261,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2254 48),Z6136,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3254,(R (R Z7070 u21 21) u85 85),Z3254,Z3254⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4900,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1606 96),Z5394,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2428 112),(R (R Z6451 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3441,(R Z7348 u118 118),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3663,(R (R Z7569 u21 21) u85 85),(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1197 u85 85),Z5015,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1950,Z5706,Z1950,Z1950⟩,⟨(R (R Z2836 u115 115) u117 117),Z6765,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z404,Z3859,(R Z7693 u98 98),Z404⟩,⟨Z1371,Z5146,Z1371,Z1371⟩,⟨(R Z2159 u10 10),Z5871,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3099,Z6957,Z3099,Z3099⟩⟩,⟨⟨Z680,Z4501,Z680,Z680⟩,⟨Z1505,Z5284,Z1505,Z1505⟩,⟨Z2305,(R (R Z6248 u21 21) u85 85),Z2305,Z2305⟩,⟨Z3317,(R (R (R Z7113 u21 21) u85 85) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R Z957 u3 3),Z4925,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨(R u96 Z1647 96),Z5466,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2465 48),(R (R (R Z6476 u21 21) u85 85) u118 118),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3491,(R Z7401 u98 98),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3713,(R (R (R Z7633 u21 21) u85 85) u98 98),(R Z269 u5 5)⟩,⟨(R u96 Z1235 96),Z5039,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1995,Z5745,Z1995,Z1995⟩,⟨Z2946,(R Z6808 u98 98),Z2946,Z2946⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3876,(R Z7753 u98 98),(R (R Z533 u3 3) u9 9)⟩,⟨Z1396,Z5192,Z1396,Z1396⟩,⟨Z2204,Z6004,Z2204,Z2204⟩,⟨Z3141,(R (R Z6980 u21 21) u85 85),Z3141,Z3141⟩⟩,⟨⟨Z737,Z4685,Z737,Z737⟩,⟨(R u32 Z1533 32),Z5330,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2345 u101 101),(R Z6310 u98 98),(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3337,Z7139,Z3337,Z3337⟩⟩,⟨⟨Z1009,Z4942,Z1009,Z1009⟩,⟨(R (R Z1733 u33 33) u50 50),Z5511,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2484 112),(R Z6536 u98 98),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3528,(R (R Z7430 u21 21) u85 85),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z310,Z3771,(R (R (R Z7651 u21 21) u85 85) u98 98),Z310⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5066,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u48 Z2035 48),Z5787,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2991,(R Z6834 u118 118),Z2991,Z2991⟩⟩,⟨⟨(R Z588 u10 10),Z4109,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1414 32),Z5225,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2229,(R Z6062 u98 98),Z2229,Z2229⟩,⟨Z3184,Z7006,Z3184,Z3184⟩⟩,⟨⟨Z771,Z4757,Z771,Z771⟩,⟨(R u32 Z1574 32),Z5363,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2378 112),Z6392,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3394,Z7311,Z3394,Z3394⟩⟩,⟨⟨Z1035,Z4968,Z1035,Z1035⟩,⟨Z1818,Z5557,Z1818,Z1818⟩,⟨(R (R Z2652 u50 50) u51 51),Z6664,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3569,Z7470,Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z3589,Z7483,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,⟨Z1095,Z4973,Z1095,Z1095⟩,⟨Z1834,Z5588,Z1834,Z1834⟩,⟨Z2671,(R Z6680 u118 118),Z2671,Z2671⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3795,(R (R Z7657 u21 21) u85 85),(R (R Z326 u3 3) u5 5)⟩,⟨Z1311,Z5071,Z1311,Z1311⟩,⟨(R u48 Z2045 48),Z5801,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3006,(R Z6846 u98 98),Z3006,Z3006⟩⟩,⟨⟨Z600,Z4205,Z600,Z600⟩,⟨(R u32 Z1426 32),Z5242,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2235,Z6088,Z2235,Z2235⟩,⟨(R Z3210 u118 118),Z7019,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z777,Z4774,Z777,Z777⟩,⟨(R u32 Z1579 32),Z5373,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2390 112),(R (R Z6402 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3424,(R (R (R Z7333 u21 21) u85 85) u98 98),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z161,Z3641,(R Z7524 u98 98),Z161⟩,⟨(R Z1172 u21 21),Z4997,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),Z5662,(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨Z2797,Z6729,Z2797,Z2797⟩⟩,⟨⟨Z360,Z3832,(R (R (R Z7680 u21 21) u85 85) u118 118),Z360⟩,⟨(R u74 Z1343 74),Z5127,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5848,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3052,Z6925,Z3052,Z3052⟩⟩,⟨⟨Z648,Z4405,Z648,Z648⟩,⟨Z1472,Z5266,Z1472,Z1472⟩,⟨(R u112 Z2269 112),Z6156,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3261,Z7082,Z3261,Z3261⟩⟩,⟨⟨(R Z905 u50 50),Z4910,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u32 Z1628 32),Z5413,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2433 112),(R (R Z6457 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3449,(R Z7359 u98 98),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z3672,(R (R Z7575 u21 21) u85 85),(R u69 (R u65 Z225 65) 69)⟩,⟨(R u32 Z1203 32),Z5020,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z1975 u98 98) u101 101) u118 118),Z5714,(R (R (R Z1975 u98 98) u101 101) u118 118),(R (R (R Z1975 u98 98) u101 101) u118 118)⟩,⟨Z2844,Z6780,Z2844,Z2844⟩⟩,⟨⟨(R u74 Z504 74),Z3864,(R Z7700 u118 118),(R u74 Z504 74)⟩,⟨Z1377,Z5156,Z1377,Z1377⟩,⟨(R u74 Z2169 74),Z5942,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3105,Z6968,Z3105,Z3105⟩⟩,⟨⟨(R Z697 u10 10),Z4573,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1516 u85 85),Z5303,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u37 Z2313 37),(R Z6274 u118 118),(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3322,(R Z7118 u98 98),Z3322,Z3322⟩⟩,⟨⟨Z967,Z4930,Z967,Z967⟩,⟨(R u96 Z1652 96),Z5476,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2473 112),(R (R Z6485 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3500,(R Z7413 u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u69 Z281 69),Z3756,(R (R Z7639 u21 21) u85 85),(R u69 Z281 69)⟩,⟨(R u96 Z1244 96),Z5055,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2010,Z5757,Z2010,Z2010⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6820 u21 21) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z544,Z3881,(R Z7764 u98 98),Z544⟩,⟨Z1402,Z5197,Z1402,Z1402⟩,⟨Z2210,Z6024,Z2210,Z2210⟩,⟨(R (R Z3156 u117 117) u121 121),Z6988,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z742,Z4721,Z742,Z742⟩,⟨(R u96 Z1548 96),Z5345,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2351 48),Z6340,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3353,Z7154,Z3353,Z3353⟩⟩,⟨⟨Z1017,Z4947,Z1017,Z1017⟩,⟨Z1770,Z5538,Z1770,Z1770⟩,⟨(R u114 (R u113 Z2552 113) 114),(R Z6560 u98 98),(R u114 (R u113 Z2552 113) 114),(R u114 (R u113 Z2552 113) 114)⟩,⟨Z3540,Z7442,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3614,(R (R Z7501 u21 21) u85 85),(R u1 Z41 1)⟩,⟨(R Z1116 u21 21),Z4977,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1851,Z5610,Z1851,Z1851⟩,⟨(R Z2679 u115 115),Z6696,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z335,Z3813,(R (R (R Z7668 u21 21) u85 85) u118 118),Z335⟩,⟨(R Z1328 u10 10),Z5078,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2058 112),Z5809,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6888,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z618,Z4237,Z618,Z618⟩,⟨(R u96 Z1440 96),Z5250,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2239,Z6116,Z2239,Z2239⟩,⟨Z3229,Z7036,Z3229,Z3229⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4816,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1599 96),Z5379,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2404 48),(R Z6432 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3430,(R (R (R Z7338 u21 21) u85 85) u118 118),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3647,Z7538,(R Z165 u3 3)⟩,⟨Z1181,Z5002,Z1181,Z1181⟩,⟨Z1924,Z5669,Z1924,Z1924⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z6736 u21 21) u85 85),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z379,Z3852,(R (R Z7684 u21 21) u85 85),Z379⟩,⟨(R u74 Z1352 74),Z5138,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5859,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3061,(R Z6936 u98 98),Z3061,Z3061⟩⟩,⟨⟨(R u69 Z658 69),Z4429,(R u69 Z658 69),(R u69 Z658 69)⟩,⟨Z1485,Z5270,Z1485,Z1485⟩,⟨(R u112 Z2279 112),Z6164,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7095 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z920,Z4916,Z920,Z920⟩,⟨(R u32 Z1635 32),Z5423,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2437 112),(R (R Z6466 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3455,Z7369,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z258,Z3699,(R Z7590 u98 98),Z258⟩,⟨(R u32 Z1215 32),Z5030,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1984,Z5727,Z1984,Z1984⟩,⟨Z2866,(R (R Z6794 u21 21) u85 85),Z2866,Z2866⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3869,Z7721,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1383,Z5173,Z1383,Z1383⟩,⟨(R Z2183 u98 98),Z5968,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3121,(R (R (R Z6972 u21 21) u85 85) u98 98),Z3121,Z3121⟩⟩,⟨⟨(R u74 Z714 74),Z4609,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1520 32),Z5309,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2327,Z6284,Z2327,Z2327⟩,⟨Z3326,Z7127,Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4934,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1656 96),Z5480,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2477 112),(R (R Z6492 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3506,Z7421,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z288,Z3761,(R (R (R Z7643 u21 21) u85 85) u98 98),Z288⟩,⟨Z1255,Z5059,Z1255,Z1255⟩,⟨(R Z2024 u101 101),Z5771,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2984,(R (R Z6825 u21 21) u85 85),Z2984,Z2984⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3885,Z7781,(R (R Z559 u67 67) u73 73)⟩,⟨Z1407,Z5203,Z1407,Z1407⟩,⟨Z2219,Z6046,Z2219,Z2219⟩,⟨Z3165,(R Z6998 u98 98),Z3165,Z3165⟩⟩,⟨⟨Z748,Z4734,Z748,Z748⟩,⟨(R u96 Z1558 96),Z5353,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2361 48),(R (R Z6355 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3378,(R Z7163 u118 118),Z3378,Z3378⟩⟩,⟨⟨Z1022,Z4951,Z1022,Z1022⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5542,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2645,Z6580,Z2645,Z2645⟩,⟨Z3557,(R Z7449 u98 98),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3618,(R (R Z7506 u21 21) u85 85),Z141⟩,⟨(R Z1142 u85 85),Z4983,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1863,Z5621,Z1863,Z1863⟩,⟨Z2754,Z6708,Z2754,Z2754⟩⟩,⟨⟨(R u69 Z342 69),Z3823,(R (R Z7672 u21 21) u85 85),(R u69 Z342 69)⟩,⟨Z1335,Z5092,Z1335,Z1335⟩,⟨(R u112 Z2067 112),Z5814,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3032,Z6894,Z3032,Z3032⟩⟩,⟨⟨Z634,Z4297,Z634,Z634⟩,⟨(R u96 Z1450 96),Z5258,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2243 48),Z6128,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3236,(R Z7063 u118 118),Z3236,Z3236⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4859,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1603 96),Z5388,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2409 48),Z6448,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3436,(R (R Z7342 u21 21) u85 85),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z186,Z3656,Z7566,Z186⟩,⟨Z1193,Z5012,Z1193,Z1193⟩,⟨(R u37 Z1934 37),Z5692,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨Z2833,Z6745,Z2833,Z2833⟩⟩,⟨⟨Z392,Z3856,(R Z7688 u98 98),Z392⟩,⟨Z1363,Z5143,Z1363,Z1363⟩,⟨Z2150,Z5868,Z2150,Z2150⟩,⟨Z3077,(R Z6949 u98 98),Z3077,Z3077⟩⟩,⟨⟨(R Z667 u73 73),Z4465,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1498,Z5275,Z1498,Z1498⟩,⟨(R u112 Z2286 112),Z6244,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7109 u21 21) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4922,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1644 96),Z5454,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2461 48),(R (R Z6472 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3465,Z7392,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z264,Z3706,Z7614,Z264⟩,⟨(R u32 Z1221 32),Z5034,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u37 Z1991 37),Z5738,(R u37 Z1991 37),(R u37 Z1991 37)⟩,⟨(R Z2890 u118 118),Z6803,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z519,Z3873,(R Z7737 u98 98),Z519⟩,⟨Z1390,Z5185,Z1390,Z1390⟩,⟨Z2200,(R Z5992 u98 98),Z2200,Z2200⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R (R Z6977 u21 21) u85 85) u118 118),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z724,Z4649,Z724,Z724⟩,⟨(R u32 Z1530 32),Z5326,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2342 u101 101),(R (R Z6301 u21 21) u85 85),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3331,(R Z7134 u98 98),Z3331,Z3331⟩⟩,⟨⟨Z996,Z4939,Z996,Z996⟩,⟨Z1725,Z5501,Z1725,Z1725⟩,⟨(R u112 Z2481 112),Z6528,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3514,(R (R Z7427 u21 21) u85 85),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z300,Z3765,(R (R (R Z7648 u21 21) u85 85) u98 98),Z300⟩,⟨(R (R Z1280 u9 9) u57 57),Z5063,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2028,Z5779,Z2028,Z2028⟩,⟨Z2988,(R Z6829 u98 98),Z2988,Z2988⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4041,Z7827,(R (R Z564 u67 67) u73 73)⟩,⟨Z1411,Z5217,Z1411,Z1411⟩,⟨Z2226,(R (R Z6054 u21 21) u85 85),Z2226,Z2226⟩,⟨Z3176,Z7003,Z3176,Z3176⟩⟩,⟨⟨Z763,Z4744,Z763,Z763⟩,⟨Z1570,Z5358,Z1570,Z1570⟩,⟨(R u112 Z2375 112),(R Z6364 u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3386,Z7305,Z3386,Z3386⟩⟩,⟨⟨Z1029,Z4960,Z1029,Z1029⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5546,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6636 u118 118),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3564,Z7460,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨Z156,Z3633,(R (R Z7510 u21 21) u85 85),Z156⟩,⟨Z1148,Z4993,Z1148,Z1148⟩,⟨(R Z1868 u98 98),Z5649,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z6719 u21 21) u85 85),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z354,Z3828,(R (R Z7676 u21 21) u85 85),Z354⟩,⟨(R u74 Z1339 74),Z5104,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2083,Z5828,Z2083,Z2083⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z6920 u21 21) u85 85),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4353,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1457 96),Z5262,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2255 48),Z6146,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3255,Z7071,Z3255,Z3255⟩⟩,⟨⟨Z883,Z4903,Z883,Z883⟩,⟨(R u96 Z1607 96),Z5397,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2429 112),(R (R Z6452 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3443,Z7349,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3665,(R (R Z7571 u21 21) u85 85),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1198 u85 85),Z5016,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R Z1971 u98 98) u101 101) u118 118),Z5707,(R (R (R Z1971 u98 98) u101 101) u118 118),(R (R (R Z1971 u98 98) u101 101) u118 118)⟩,⟨(R Z2838 u115 115),(R (R Z6767 u21 21) u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z405,Z3860,(R Z7694 u98 98),Z405⟩,⟨Z1372,Z5147,Z1372,Z1372⟩,⟨(R Z2161 u10 10),Z5872,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3100,(R (R Z6959 u21 21) u85 85),Z3100,Z3100⟩⟩,⟨⟨(R Z692 u10 10),Z4509,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1508,Z5287,Z1508,Z1508⟩,⟨(R u37 Z2306 37),Z6252,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3318,(R (R Z7114 u21 21) u85 85),Z3318,Z3318⟩⟩,⟨⟨(R Z958 u51 51),Z4926,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u96 Z1648 96),Z5467,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2466 48),(R (R Z6478 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3493,Z7404,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3716,(R (R Z7634 u21 21) u85 85),(R Z272 u5 5)⟩,⟨(R u96 Z1236 96),Z5042,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1996,Z5746,Z1996,Z1996⟩,⟨Z2958,Z6816,Z2958,Z2958⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3877,(R Z7755 u98 98),(R (R Z534 u3 3) u9 9)⟩,⟨Z1397,Z5193,Z1397,Z1397⟩,⟨Z2205,Z6006,Z2205,Z2205⟩,⟨Z3147,(R (R Z6981 u21 21) u85 85),Z3147,Z3147⟩⟩,⟨⟨Z738,Z4689,Z738,Z738⟩,⟨(R u32 Z1534 32),Z5337,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2346 u101 101),(R Z6312 u98 98),(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3339,(R Z7140 u118 118),Z3339,Z3339⟩⟩,⟨⟨Z1010,Z4943,Z1010,Z1010⟩,⟨(R (R Z1735 u33 33) u50 50),Z5521,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2485 112),(R Z6546 u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3530,(R (R Z7431 u21 21) u85 85),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z320,Z3773,(R (R Z7653 u21 21) u85 85),Z320⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5067,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u48 Z2038 48),Z5788,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u114 Z2992 114),Z6837,(R u114 Z2992 114),(R u114 Z2992 114)⟩⟩,⟨⟨Z590,Z4117,Z590,Z590⟩,⟨(R u32 Z1419 32),Z5227,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2230,(R Z6064 u98 98),Z2230,Z2230⟩,⟨(R Z3205 u118 118),Z7007,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z772,Z4758,Z772,Z772⟩,⟨(R u32 Z1575 32),Z5365,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2385 112),Z6396,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3395,Z7318,Z3395,Z3395⟩⟩,⟨⟨Z1036,Z4969,Z1036,Z1036⟩,⟨Z1820,Z5564,Z1820,Z1820⟩,⟨(R u114 Z2667 114),Z6668,(R u114 Z2667 114),(R u114 Z2667 114)⟩,⟨Z3570,Z7471,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3591,(R (R Z7489 u21 21) u85 85),(R u1 Z36 1)⟩,⟨Z1113,Z4974,Z1113,Z1113⟩,⟨Z1839,Z5597,Z1839,Z1839⟩,⟨Z2672,(R Z6684 u118 118),Z2672,Z2672⟩⟩,⟨⟨(R u69 Z328 69),Z3799,(R (R Z7658 u21 21) u85 85),(R u69 Z328 69)⟩,⟨Z1314,Z5072,Z1314,Z1314⟩,⟨(R u48 Z2047 48),Z5803,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3009,Z6854,Z3009,Z3009⟩⟩,⟨⟨(R u74 Z605 74),Z4213,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1430 32),Z5247,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2236,Z6092,Z2236,Z2236⟩,⟨Z3211,Z7020,Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4779,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1580 32),Z5374,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2401,(R (R Z6404 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3425,(R (R Z7334 u21 21) u85 85),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3642,(R (R Z7526 u98 98) u118 118),(R Z162 u3 3)⟩,⟨Z1173,Z4999,Z1173,Z1173⟩,⟨(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),Z5665,(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53)⟩,⟨Z2807,Z6733,Z2807,Z2807⟩⟩,⟨⟨Z372,Z3842,(R (R (R Z7681 u21 21) u85 85) u118 118),Z372⟩,⟨(R u74 Z1347 74),Z5128,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2110,Z5849,Z2110,Z2110⟩,⟨Z3054,Z6929,Z3054,Z3054⟩⟩,⟨⟨(R u69 Z652 69),Z4409,(R u69 Z652 69),(R u69 Z652 69)⟩,⟨Z1476,Z5267,Z1476,Z1476⟩,⟨(R u112 Z2273 112),Z6158,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3262,(R (R Z7083 u21 21) u85 85),Z3262,Z3262⟩⟩,⟨⟨(R Z906 u50 50),Z4911,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u32 Z1629 32),Z5414,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2434 112),(R (R Z6458 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3451,(R Z7360 u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z3677,(R (R Z7576 u21 21) u85 85),(R u69 (R u65 Z231 65) 69)⟩,⟨(R u32 Z1206 32),Z5021,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z1976 u98 98) u118 118),Z5715,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z2862,(R (R Z6781 u21 21) u85 85),Z2862,Z2862⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3866,Z7702,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1379,Z5160,Z1379,Z1379⟩,⟨(R u74 Z2172 74),Z5954,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3108,Z6969,Z3108,Z3108⟩⟩,⟨⟨(R u74 Z702 74),Z4577,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1517 u85 85),Z5304,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2314,(R Z6276 u118 118),Z2314,Z2314⟩,⟨Z3323,Z7122,Z3323,Z3323⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4931,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1653 96),Z5477,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2474 112),(R (R Z6488 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3501,Z7416,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u69 Z282 69),Z3758,(R (R Z7640 u21 21) u85 85),(R u69 Z282 69)⟩,⟨(R u96 Z1245 96),Z5056,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2020,Z5758,Z2020,Z2020⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6822 u21 21) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z545,Z3882,(R Z7766 u98 98),Z545⟩,⟨Z1403,Z5198,Z1403,Z1403⟩,⟨Z2212,Z6026,Z2212,Z2212⟩,⟨(R (R Z3157 u117 117) u121 121),Z6990,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z743,Z4725,Z743,Z743⟩,⟨(R u96 Z1549 96),Z5346,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2352 48),Z6344,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3357,Z7156,Z3357,Z3357⟩⟩,⟨⟨Z1018,Z4948,Z1018,Z1018⟩,⟨(R (R Z1786 u33 33) u51 51),Z5539,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u114 (R u113 Z2557 113) 114),(R Z6564 u98 98),(R u114 (R u113 Z2557 113) 114),(R u114 (R u113 Z2557 113) 114)⟩,⟨Z3542,(R Z7446 u98 98),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3615,(R (R (R Z7502 u21 21) u85 85) u98 98),(R u1 Z42 1)⟩,⟨Z1121,Z4978,Z1121,Z1121⟩,⟨Z1852,Z5611,Z1852,Z1852⟩,⟨Z2748,Z6698,Z2748,Z2748⟩⟩,⟨⟨Z336,Z3816,(R (R Z7669 u21 21) u85 85),Z336⟩,⟨(R Z1330 u10 10),Z5080,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2061 112),Z5811,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6889 u21 21) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z621,Z4241,Z621,Z621⟩,⟨(R u96 Z1444 96),Z5253,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2240,Z6120,Z2240,Z2240⟩,⟨Z3233,(R (R Z7056 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4841,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1600 96),Z5380,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2405 48),Z6440,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3432,(R (R Z7339 u21 21) u85 85),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z167,Z3649,(R Z7547 u118 118),Z167⟩,⟨Z1184,Z5004,Z1184,Z1184⟩,⟨(R u37 Z1928 37),Z5671,(R u37 Z1928 37),(R u37 Z1928 37)⟩,⟨Z2821,Z6737,Z2821,Z2821⟩⟩,⟨⟨Z380,Z3853,(R (R Z7685 u21 21) u85 85),Z380⟩,⟨(R u74 Z1353 74),Z5140,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5862,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3066,Z6939,Z3066,Z3066⟩⟩,⟨⟨(R u69 Z659 69),Z4445,(R u69 Z659 69),(R u69 Z659 69)⟩,⟨(R Z1487 u21 21),Z5271,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u112 Z2280 112),Z6166,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7097 u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u114 Z922 114),Z4918,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R u32 Z1636 32),Z5427,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2457 48),(R (R Z6468 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3456,(R Z7378 u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z261,Z3701,(R (R Z7592 u98 98) u118 118),Z261⟩,⟨(R u32 Z1216 32),Z5031,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u37 Z1988 37),Z5728,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨Z2876,(R Z6796 u98 98),Z2876,Z2876⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3870,(R Z7725 u118 118),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1385,Z5178,Z1385,Z1385⟩,⟨Z2189,(R (R Z5981 u21 21) u85 85),Z2189,Z2189⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z6973 u21 21) u85 85),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z715 74),Z4613,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1521 32),Z5312,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2328,Z6288,Z2328,Z2328⟩,⟨Z3327,(R Z7131 u98 98),Z3327,Z3327⟩⟩,⟨⟨Z989,Z4935,Z989,Z989⟩,⟨(R u96 Z1657 96),Z5484,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2478 112),Z6510,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3509,(R (R Z7423 u21 21) u85 85),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z289,Z3762,(R (R (R Z7645 u21 21) u85 85) u98 98),Z289⟩,⟨(R Z1275 u9 9),Z5060,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R Z2025 u101 101),Z5773,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2985,(R (R Z6826 u21 21) u85 85),Z2985,Z2985⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3886,Z7792,(R (R Z560 u67 67) u73 73)⟩,⟨Z1408,Z5205,Z1408,Z1408⟩,⟨Z2223,Z6048,Z2223,Z2223⟩,⟨Z3166,(R Z6999 u98 98),Z3166,Z3166⟩⟩,⟨⟨Z749,Z4737,Z749,Z749⟩,⟨(R u96 Z1559 96),Z5355,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2362 48),(R (R Z6356 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3382,Z7169,Z3382,Z3382⟩⟩,⟨⟨Z1023,Z4952,Z1023,Z1023⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5543,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2646,(R Z6582 u118 118),Z2646,Z2646⟩,⟨Z3559,(R Z7451 u98 98),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3619,(R (R (R Z7507 u21 21) u85 85) u118 118),Z152⟩,⟨(R (R Z1143 u85 85) u118 118),Z4985,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R Z1865 u98 98),Z5624,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R (R Z2755 u50 50) u53 53),Z6710,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z346,Z3824,(R (R (R Z7673 u21 21) u85 85) u118 118),Z346⟩,⟨(R u74 Z1336 74),Z5097,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2073 112),Z5815,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3035,(R Z6896 u118 118),Z3035,Z3035⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4301,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1451 96),Z5259,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),(R Z6130 u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3248,Z7065,Z3248,Z3248⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4860,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1604 96),Z5389,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2410 48),(R (R Z6449 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3437,(R Z7343 u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z187,Z3658,(R (R Z7567 u21 21) u85 85),Z187⟩,⟨(R Z1195 u85 85),Z5013,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1941,Z5697,Z1941,Z1941⟩,⟨(R (R Z2834 u115 115) u117 117),Z6746,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z398,Z3857,(R Z7691 u98 98),Z398⟩,⟨Z1368,Z5144,Z1368,Z1368⟩,⟨Z2153,Z5869,Z2153,Z2153⟩,⟨Z3078,Z6950,Z3078,Z3078⟩⟩,⟨⟨Z671,Z4489,Z671,Z671⟩,⟨Z1499,Z5280,Z1499,Z1499⟩,⟨(R u112 Z2287 112),(R (R Z6245 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7111 u21 21) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z936,Z4923,Z936,Z936⟩,⟨(R u96 Z1645 96),Z5459,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2462 48),(R (R (R Z6473 u21 21) u85 85) u118 118),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3488,Z7397,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z267,Z3708,Z7616,Z267⟩,⟨(R u96 Z1229 96),Z5035,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u37 Z1993 37),Z5743,(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨Z2891,Z6804,Z2891,Z2891⟩⟩,⟨⟨Z522,Z3874,(R Z7738 u98 98),Z522⟩,⟨Z1394,Z5186,Z1394,Z1394⟩,⟨Z2202,Z5994,Z2202,Z2202⟩,⟨Z3134,(R (R Z6978 u21 21) u85 85),Z3134,Z3134⟩⟩,⟨⟨Z735,Z4661,Z735,Z735⟩,⟨(R u32 Z1531 32),Z5327,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2343 u101 101),(R (R Z6302 u21 21) u85 85),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3333,(R Z7135 u98 98),Z3333,Z3333⟩⟩,⟨⟨Z999,Z4940,Z999,Z999⟩,⟨Z1727,Z5505,Z1727,Z1727⟩,⟨(R u112 Z2482 112),Z6532,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3515,(R (R Z7428 u21 21) u85 85),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z308,Z3767,(R (R (R Z7649 u21 21) u85 85) u98 98),Z308⟩,⟨Z1281,Z5064,Z1281,Z1281⟩,⟨(R Z2029 u101 101),Z5784,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R u114 Z2989 114),Z6830,(R u114 Z2989 114),(R u114 Z2989 114)⟩⟩,⟨⟨Z565,Z4073,Z7828,Z565⟩,⟨Z1412,Z5223,Z1412,Z1412⟩,⟨Z2227,(R (R Z6056 u21 21) u85 85),Z2227,Z2227⟩,⟨Z3181,(R Z7004 u118 118),Z3181,Z3181⟩⟩,⟨⟨Z766,Z4746,Z766,Z766⟩,⟨Z1572,Z5360,Z1572,Z1572⟩,⟨(R u112 Z2376 112),Z6380,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3388,(R (R Z7308 u21 21) u85 85),Z3388,Z3388⟩⟩,⟨⟨Z1031,Z4966,Z1031,Z1031⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5548,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6656 u118 118),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3566,Z7468,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3635,(R (R Z7511 u21 21) u85 85),Z158⟩,⟨Z1165,Z4994,Z1165,Z1165⟩,⟨Z1869,Z5652,Z1869,Z1869⟩,⟨Z2787,Z6720,Z2787,Z2787⟩⟩,⟨⟨Z356,Z3829,(R (R Z7677 u21 21) u85 85),Z356⟩,⟨Z1340,Z5110,Z1340,Z1340⟩,⟨Z2084,Z5832,Z2084,Z2084⟩,⟨(R (R Z3049 u115 115) u121 121),Z6921,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4357,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1458 96),Z5263,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2259 48),Z6148,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3258,(R Z7072 u98 98),Z3258,Z3258⟩⟩,⟨⟨Z894,Z4904,Z894,Z894⟩,⟨(R u96 Z1608 96),Z5403,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2430 112),(R (R (R Z6453 u21 21) u85 85) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3445,(R Z7353 u98 98),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3666,(R (R Z7572 u21 21) u85 85),(R (R Z191 u66 66) u67 67)⟩,⟨Z1199,Z5017,Z1199,Z1199⟩,⟨(R (R Z1972 u98 98) u101 101),Z5710,(R (R Z1972 u98 98) u101 101),(R (R Z1972 u98 98) u101 101)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z6769 u98 98),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R u74 Z497 74),Z3861,(R Z7695 u98 98),(R u74 Z497 74)⟩,⟨Z1374,Z5151,Z1374,Z1374⟩,⟨(R Z2162 u10 10),Z5883,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3101,Z6960,Z3101,Z3101⟩⟩,⟨⟨(R Z693 u10 10),Z4537,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1511,Z5288,Z1511,Z1511⟩,⟨(R u37 Z2310 37),(R Z6256 u98 98),(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3319,(R (R Z7115 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4927,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1649 96),Z5470,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2467 48),(R (R Z6480 u21 21) u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3495,Z7409,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u69 Z275 69),Z3719,(R (R Z7636 u21 21) u85 85),(R u69 Z275 69)⟩,⟨(R u96 Z1238 96),Z5044,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1997,Z5749,Z1997,Z1997⟩,⟨Z2959,Z6817,Z2959,Z2959⟩⟩,⟨⟨(R Z535 u9 9),Z3878,(R Z7757 u98 98),(R Z535 u9 9)⟩,⟨Z1398,Z5194,Z1398,Z1398⟩,⟨Z2207,Z6008,Z2207,Z2207⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z6982 u98 98),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z739,Z4709,Z739,Z739⟩,⟨(R u32 Z1535 32),Z5340,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2347 u101 101),Z6328,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3341,Z7143,Z3341,Z3341⟩⟩,⟨⟨Z1014,Z4944,Z1014,Z1014⟩,⟨(R (R Z1736 u33 33) u50 50),Z5524,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2487 112),(R Z6548 u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3531,(R (R Z7432 u21 21) u85 85),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3774,(R (R Z7654 u21 21) u85 85),(R (R Z321 u3 3) u5 5)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5068,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u48 Z2039 48),Z5792,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2995 u121 121),(R Z6842 u98 98),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R Z591 u10 10),Z4121,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1420 32),Z5230,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2231,Z6076,Z2231,Z2231⟩,⟨(R Z3206 u118 118),Z7016,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z773,Z4763,Z773,Z773⟩,⟨(R u32 Z1576 32),Z5366,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2386 112),Z6398,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3397,(R (R Z7320 u21 21) u85 85),Z3397,Z3397⟩⟩,⟨⟨Z1037,Z4970,Z1037,Z1037⟩,⟨Z1821,Z5565,Z1821,Z1821⟩,⟨(R u114 Z2668 114),Z6670,(R u114 Z2668 114),(R u114 Z2668 114)⟩,⟨Z3572,Z7472,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3595,(R Z7491 u98 98),(R u1 Z38 1)⟩,⟨Z1114,Z4975,Z1114,Z1114⟩,⟨Z1843,Z5603,Z1843,Z1843⟩,⟨Z2673,(R Z6686 u118 118),Z2673,Z2673⟩⟩,⟨⟨(R u69 Z329 69),Z3800,(R (R Z7659 u21 21) u85 85),(R u69 Z329 69)⟩,⟨Z1316,Z5074,Z1316,Z1316⟩,⟨(R u48 Z2048 48),Z5805,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3018,Z6855,Z3018,Z3018⟩⟩,⟨⟨(R u74 Z606 74),Z4217,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1431 32),Z5248,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2237,Z6096,Z2237,Z2237⟩,⟨Z3222,Z7031,Z3222,Z3222⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4803,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1581 32),Z5375,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2402 48),Z6408,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3427,(R (R Z7336 u21 21) u85 85),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3644,(R Z7527 u98 98),(R Z163 u3 3)⟩,⟨(R Z1174 u21 21),Z5000,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),Z5666,(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6734,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z377,Z3847,(R (R Z7682 u21 21) u85 85),Z377⟩,⟨(R u74 Z1349 74),Z5133,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5852,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3055,Z6930,Z3055,Z3055⟩⟩,⟨⟨(R u69 Z653 69),Z4413,(R u69 Z653 69),(R u69 Z653 69)⟩,⟨Z1478,Z5268,Z1478,Z1478⟩,⟨(R u112 Z2274 112),Z6160,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3264,(R Z7085 u98 98),Z3264,Z3264⟩⟩,⟨⟨(R Z907 u50 50),Z4913,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u32 Z1631 32),Z5416,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2435 112),(R (R Z6460 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3452,(R Z7361 u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R (R u69 Z244 69) u85 85) u101 101),Z3680,(R (R Z7577 u21 21) u85 85),(R (R (R u69 Z244 69) u85 85) u101 101)⟩,⟨(R u32 Z1209 32),Z5028,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1977,Z5720,Z1977,Z1977⟩,⟨Z2864,(R Z6783 u98 98),Z2864,Z2864⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3867,Z7703,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1380,Z5164,Z1380,Z1380⟩,⟨(R u74 Z2178 74),Z5956,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3109,Z6970,Z3109,Z3109⟩⟩,⟨⟨(R u74 Z703 74),Z4581,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1518 u85 85),Z5305,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u37 Z2315 37),Z6278,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3324,(R Z7123 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4932,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1654 96),Z5478,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2475 112),(R (R Z6489 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3503,(R Z7418 u118 118),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u69 Z283 69),Z3759,(R (R Z7641 u21 21) u85 85),(R u69 Z283 69)⟩,⟨(R u96 Z1247 96),Z5057,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2021,Z5759,Z2021,Z2021⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6823 u21 21) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z548,Z3883,(R Z7767 u98 98),Z548⟩,⟨Z1404,Z5199,Z1404,Z1404⟩,⟨Z2217,Z6030,Z2217,Z2217⟩,⟨Z3158,(R Z6992 u98 98),Z3158,Z3158⟩⟩,⟨⟨Z744,Z4729,Z744,Z744⟩,⟨(R u96 Z1556 96),Z5347,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2359 48),(R (R Z6353 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3372,Z7157,Z3372,Z3372⟩⟩,⟨⟨Z1019,Z4949,Z1019,Z1019⟩,⟨(R (R Z1787 u3 3) u33 33),Z5540,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R u114 (R Z2574 u98 98) 114) u118 118),(R Z6568 u98 98),(R (R u114 (R Z2574 u98 98) 114) u118 118),(R (R u114 (R Z2574 u98 98) 114) u118 118)⟩,⟨Z3553,(R Z7447 u98 98),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3616,(R (R Z7503 u21 21) u85 85),(R u1 Z45 1)⟩,⟨Z1133,Z4979,Z1133,Z1133⟩,⟨Z1853,Z5612,Z1853,Z1853⟩,⟨Z2749,Z6700,Z2749,Z2749⟩⟩,⟨⟨(R u69 Z340 69),Z3820,(R (R Z7670 u21 21) u85 85),(R u69 Z340 69)⟩,⟨(R Z1331 u10 10),Z5083,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u112 Z2064 112),Z5812,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6890,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z622,Z4245,Z622,Z622⟩,⟨(R u96 Z1445 96),Z5255,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2241,(R (R Z6121 u21 21) u85 85),Z2241,Z2241⟩,⟨Z3234,(R Z7058 u98 98),Z3234,Z3234⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4848,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1601 96),Z5381,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2407 48),Z6444,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3433,(R (R Z7340 u21 21) u85 85),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z184,Z3651,Z7548,Z184⟩,⟨Z1191,Z5006,Z1191,Z1191⟩,⟨(R u37 Z1930 37),Z5679,(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨Z2822,(R Z6738 u98 98),Z2822,Z2822⟩⟩,⟨⟨Z385,Z3854,(R (R Z7686 u21 21) u85 85),Z385⟩,⟨Z1355,Z5141,Z1355,Z1355⟩,⟨Z2136,Z5863,Z2136,Z2136⟩,⟨Z3067,Z6946,Z3067,Z3067⟩⟩,⟨⟨Z660,Z4453,Z660,Z660⟩,⟨(R Z1488 u21 21),Z5272,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2281 112),Z6168,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7107 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u114 Z924 114),Z4919,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R u32 Z1642 32),Z5430,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2458 48),(R (R Z6469 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3460,Z7379,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z262,Z3703,(R Z7595 u98 98),Z262⟩,⟨(R u32 Z1218 32),Z5032,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u37 Z1989 37),Z5731,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨(R Z2887 u118 118),Z6799,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z512,Z3871,Z7727,Z512⟩,⟨Z1388,Z5183,Z1388,Z1388⟩,⟨Z2193,(R (R Z5984 u21 21) u85 85),Z2193,Z2193⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z6975 u21 21) u85 85),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z716 74),Z4633,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u32 Z1522 32),Z5317,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2333,Z6290,Z2333,Z2333⟩,⟨Z3328,(R (R Z7132 u98 98) u118 118),Z3328,Z3328⟩⟩,⟨⟨Z992,Z4936,Z992,Z992⟩,⟨(R u96 Z1658 96),Z5486,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2479 112),Z6512,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3510,(R (R (R Z7424 u21 21) u85 85) u98 98),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z293,Z3763,(R (R (R Z7646 u21 21) u85 85) u98 98),Z293⟩,⟨(R (R Z1278 u9 9) u57 57),Z5061,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R Z2026 u101 101),Z5776,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R u114 Z2986 114),(R (R Z6827 u21 21) u85 85),(R u114 Z2986 114),(R u114 Z2986 114)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4033,Z7796,(R (R Z562 u67 67) u73 73)⟩,⟨Z1409,Z5211,Z1409,Z1409⟩,⟨Z2224,Z6050,Z2224,Z2224⟩,⟨Z3167,(R Z7000 u98 98),Z3167,Z3167⟩⟩,⟨⟨Z761,Z4742,Z761,Z761⟩,⟨(R u96 Z1560 96),Z5356,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2363 48),Z6360,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3384,Z7294,Z3384,Z3384⟩⟩,⟨⟨Z1025,Z4956,Z1025,Z1025⟩,⟨Z1796,Z5544,Z1796,Z1796⟩,⟨Z2647,(R Z6584 u118 118),Z2647,Z2647⟩,⟨Z3560,(R Z7452 u98 98),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3620,(R (R Z7508 u21 21) u85 85),Z153⟩,⟨(R (R Z1145 u85 85) u118 118),Z4991,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z1866 u98 98),Z5634,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6717,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R Z351 u67 67),Z3826,(R (R Z7674 u21 21) u85 85),(R Z351 u67 67)⟩,⟨Z1337,Z5100,Z1337,Z1337⟩,⟨(R u112 Z2074 112),Z5816,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3044,Z6898,Z3044,Z3044⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4329,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1452 96),Z5260,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2249 48),(R Z6132 u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3251,Z7066,Z3251,Z3251⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4875,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1605 96),Z5390,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2411 48),(R (R Z6450 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3439,Z7346,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3661,(R (R (R Z7568 u21 21) u85 85) u98 98),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1196 u85 85),Z5014,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1943,Z5704,Z1943,Z1943⟩,⟨(R (R Z2835 u115 115) u117 117),Z6747,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z403,Z3858,(R (R Z7692 u98 98) u118 118),Z403⟩,⟨Z1370,Z5145,Z1370,Z1370⟩,⟨(R Z2158 u10 10),Z5870,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3080,Z6952,Z3080,Z3080⟩⟩,⟨⟨Z679,Z4497,Z679,Z679⟩,⟨Z1502,Z5283,Z1502,Z1502⟩,⟨Z2295,(R (R Z6246 u21 21) u85 85),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7112 u21 21) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z941,Z4924,Z941,Z941⟩,⟨(R u96 Z1646 96),Z5464,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2463 48),(R (R (R Z6474 u21 21) u85 85) u118 118),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3489,(R (R Z7399 u21 21) u85 85),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3710,(R Z7624 u118 118),(R Z268 u5 5)⟩,⟨(R u96 Z1232 96),Z5036,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1994,Z5744,Z1994,Z1994⟩,⟨(R Z2892 u118 118),(R (R Z6806 u21 21) u85 85),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z531,Z3875,(R Z7739 u98 98),Z531⟩,⟨Z1395,Z5189,Z1395,Z1395⟩,⟨Z2203,Z5996,Z2203,Z2203⟩,⟨Z3135,(R (R Z6979 u21 21) u85 85),Z3135,Z3135⟩⟩,⟨⟨Z736,Z4681,Z736,Z736⟩,⟨(R u32 Z1532 32),Z5328,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2344,(R (R Z6304 u21 21) u85 85),Z2344,Z2344⟩,⟨Z3335,(R Z7136 u98 98),Z3335,Z3335⟩⟩,⟨⟨Z1005,Z4941,Z1005,Z1005⟩,⟨Z1730,Z5508,Z1730,Z1730⟩,⟨(R u112 Z2483 112),(R Z6534 u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3527,(R (R (R Z7429 u21 21) u85 85) u118 118),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z309,Z3769,(R (R (R Z7650 u21 21) u85 85) u98 98),Z309⟩,⟨(R (R Z1301 u73 73) u81 81),Z5065,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2030,Z5785,Z2030,Z2030⟩,⟨(R u114 Z2990 114),Z6833,(R u114 Z2990 114),(R u114 Z2990 114)⟩⟩,⟨⟨Z573,Z4105,Z7851,Z573⟩,⟨Z1413,Z5224,Z1413,Z1413⟩,⟨Z2228,Z6058,Z2228,Z2228⟩,⟨Z3182,Z7005,Z3182,Z3182⟩⟩,⟨⟨Z768,Z4751,Z768,Z768⟩,⟨(R u32 Z1573 32),Z5362,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2377 112),(R Z6384 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3393,(R Z7310 u98 98),Z3393,Z3393⟩⟩,⟨⟨Z1034,Z4967,Z1034,Z1034⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5555,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6660,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3568,(R Z7469 u118 118),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3637,(R Z7512 u98 98),Z159⟩,⟨Z1167,Z4995,Z1167,Z1167⟩,⟨(R Z1870 u98 98),Z5653,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2795,(R Z6721 u98 98),Z2795,Z2795⟩⟩,⟨⟨Z357,Z3830,(R (R (R Z7678 u21 21) u85 85) u118 118),Z357⟩,⟨(R u74 Z1341 74),Z5116,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5833,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3050 u115 115),(R Z6922 u98 98),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u69 Z646 69),Z4361,(R u69 Z646 69),(R u69 Z646 69)⟩,⟨Z1463,Z5264,Z1463,Z1463⟩,⟨(R u48 Z2260 48),(R Z6150 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3259,Z7075,Z3259,Z3259⟩⟩,⟨⟨Z895,Z4905,Z895,Z895⟩,⟨Z1624,Z5405,Z1624,Z1624⟩,⟨(R u112 Z2431 112),(R (R (R Z6454 u21 21) u85 85) u98 98),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3446,(R Z7356 u98 98),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3668,(R (R (R Z7573 u21 21) u85 85) u118 118),(R Z192 u67 67)⟩,⟨(R Z1200 u85 85),Z5018,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R (R Z1973 u98 98) u101 101) u118 118),Z5711,(R (R (R Z1973 u98 98) u101 101) u118 118),(R (R (R Z1973 u98 98) u101 101) u118 118)⟩,⟨Z2840,Z6770,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z498 74),Z3862,(R Z7696 u98 98),(R u74 Z498 74)⟩,⟨Z1375,Z5152,Z1375,Z1375⟩,⟨(R u74 Z2166 74),Z5930,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3103,(R Z6961 u98 98),Z3103,Z3103⟩⟩,⟨⟨(R Z694 u10 10),Z4541,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1513 u85 85),Z5293,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2311,Z6270,Z2311,Z2311⟩,⟨Z3320,(R (R Z7116 u21 21) u85 85),Z3320,Z3320⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4928,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1650 96),Z5472,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2471 48),(R (R Z6481 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3496,Z7410,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u69 Z276 69),Z3724,(R (R Z7637 u21 21) u85 85),(R u69 Z276 69)⟩,⟨(R u96 Z1241 96),Z5046,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2002,Z5752,Z2002,Z2002⟩,⟨Z2962,(R (R Z6818 u21 21) u85 85),Z2962,Z2962⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3879,(R Z7758 u98 98),(R (R Z536 u3 3) u9 9)⟩,⟨Z1400,Z5195,Z1400,Z1400⟩,⟨Z2208,(R Z6012 u118 118),Z2208,Z2208⟩,⟨(R (R Z3153 u117 117) u121 121),Z6983,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z740,Z4713,Z740,Z740⟩,⟨(R u96 Z1546 96),Z5342,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2348,(R Z6332 u118 118),Z2348,Z2348⟩,⟨Z3351,Z7144,Z3351,Z3351⟩⟩,⟨⟨Z1015,Z4945,Z1015,Z1015⟩,⟨(R (R Z1737 u33 33) u50 50),Z5534,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R Z6552 u98 98) u118 118),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3533,(R (R Z7433 u21 21) u85 85),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3793,(R (R (R Z7655 u21 21) u85 85) u118 118),(R (R Z322 u3 3) u5 5)⟩,⟨Z1307,Z5069,Z1307,Z1307⟩,⟨(R u48 Z2041 48),Z5794,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2999,(R Z6844 u98 98),Z2999,Z2999⟩⟩,⟨⟨(R u74 Z593 74),Z4177,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1424 32),Z5236,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2232,Z6080,Z2232,Z2232⟩,⟨Z3207,(R Z7017 u118 118),Z3207,Z3207⟩⟩,⟨⟨Z774,Z4772,Z774,Z774⟩,⟨(R u32 Z1577 32),Z5367,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2387 112),Z6400,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3399,Z7325,Z3399,Z3399⟩⟩,⟨⟨Z1040,Z4971,Z1040,Z1040⟩,⟨Z1822,Z5583,Z1822,Z1822⟩,⟨(R u114 Z2669 114),Z6672,(R u114 Z2669 114),(R u114 Z2669 114)⟩,⟨Z3574,Z7476,Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32594 ok32594)
