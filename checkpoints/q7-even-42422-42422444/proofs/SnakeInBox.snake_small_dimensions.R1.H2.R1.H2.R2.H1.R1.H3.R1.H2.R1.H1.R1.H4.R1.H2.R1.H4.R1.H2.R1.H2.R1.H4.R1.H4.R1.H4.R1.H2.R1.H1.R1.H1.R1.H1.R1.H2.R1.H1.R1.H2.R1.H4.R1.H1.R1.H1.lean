import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s37387 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3211529) (lf 9076743918260092289038) (lf 286731)) (node (lf 810742502202318980) (lf 837755296490479644) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 565315) (lf 8043564128240474112028) (lf 565315) (lf 565315)) (node (lf 761945) (lf 747686058225090572) (lf 761945) (lf 761945))) (node (node (lf 95117487743109) (lf 3522857) (lf 7748371185964799000602) (lf 95117487743109)) (node (lf 1351112876781576204) (lf 927837185984806947) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 112713566560397) (lf 8043699237328807100446) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855486620552901755048) (lf 1125988427595989014) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1243022086335823893) (lf 3359067) (lf 9002920926362240368678) (lf 1243022086335823893)) (node (lf 16443220149) (lf 1144031961552699459) (lf 16443220149) (lf 16443220149)) (node (lf 121510330785989) (lf 8043618181331607306286) (lf 121510330785989) (lf 121510330785989)) (node (lf 134705544077493) (lf 17248878696) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 33537051025429) (lf 3506557) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094124061) (lf 6346382606463792283672) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825608357357961290) (lf 9372062992111659581512) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 13946306041455445885018) (lf 1044912086343385100) (lf 13946306041455445885018) (lf 13946306041455445885018)))) (node (node (node (lf 11208302727) (lf 3195157) (lf 11006148628) (lf 11208302727)) (node (lf 127005875364007) (lf 1134992876326117404) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172896167502018) (lf 9297996768450533867548) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2105561) (lf 88520215658510) (lf 2105561) (lf 2105561))) (node (node (lf 17043571204107) (lf 3359035) (lf 111061009776666) (lf 17043571204107)) (node (lf 1433647) (lf 1144013269854748707) (lf 1433647) (lf 1433647)) (node (lf 122059751022794) (lf 7379481348182792060968) (lf 122059751022794) (lf 122059751022794)) (node (lf 138554573095116) (lf 1157560354500165658) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 118207768879239) (lf 3211625) (lf 9224471022924181962820) (lf 118207768879239)) (node (lf 12819292311) (lf 1144052852273938467) (lf 12819292311) (lf 12819292311)) (node (lf 65427317907479) (lf 9150666020136072118318) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204444672243) (lf 1099005863232700520) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 8117414157133615939724) (lf 783705503086960656) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091053) (lf 7379481339386699038744) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029675162) (lf 9371927891819419615318) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 107761535320076) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 92918464454789) (lf 3162395) (lf 16375513108) (lf 92918464454789)) (node (lf 89464347790445215167578120) (lf 963857187447791646) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 128106595131529) (lf 7379454321087469649950) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241477) (lf 1044923633766301710) (lf 15638241477) (lf 15638241477))) (node (node (lf 113811198713999) (lf 3342661) (lf 9224480007033692536858) (lf 113811198713999)) (node (lf 3288702993) (lf 981891933633462330) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 8043618178033072422952) (lf 14027448525) (lf 14027448525)) (node (lf 1974385) (lf 1125990077601628196) (lf 1974385) (lf 1974385))) (node (node (lf 101715094462601) (lf 3539313) (lf 9224317903835385970762) (lf 101715094462601)) (node (lf 3825541145) (lf 7895918111459421437968) (lf 3825541145) (lf 3825541145)) (node (lf 5973401685) (lf 9371846809433940754486) (lf 5973401685) (lf 5973401685)) (node (lf 9372063017957968232630) (lf 1107960283042840584) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 122606218076311) (lf 702645107102547992) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819292335) (lf 8043735262827291246616) (lf 12819292335) (lf 12819292335)) (node (lf 16980353243) (lf 725156514947497992) (lf 16980353243) (lf 16980353243)) (node (lf 1153061709118619838) (lf 1044913185855012878) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1812045835) (lf 3178789) (lf 9002749780780306956310) (lf 1812045835)) (node (lf 128105521160329) (lf 963862685005930536) (lf 128105521160329) (lf 128105521160329)) (node (lf 99740291233317385788735498) (lf 8043591150937750011934) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500509225) (lf 115459526115348) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 44533509398537) (lf 3490125) (lf 9224281854147646013476) (lf 44533509398537)) (node (lf 16308953269) (lf 981897974504865827) (lf 16308953269) (lf 16308953269)) (node (lf 133605361377491) (lf 9372026945722454507560) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867093) (lf 17248583748) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50031738740763) (lf 3473785) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414197357364871227) (lf 7896026197850478526480) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 16711885013) (lf 8855419042361449857082) (lf 16711885013) (lf 16711885013)) (node (lf 136905641238713) (lf 9002956938666584981512) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 303139) (lf 981868287690563608) (lf 303139) (lf 303139)) (node (lf 1564857) (lf 8855148809891132719132) (lf 1564857) (lf 1564857)) (node (lf 8523604047) (lf 1157540562082611208) (lf 8523604047) (lf 8523604047)) (node (lf 3219847) (lf 7748371179367729233934) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 10066509844) (lf 1597573)) (node (lf 1026919682631049348) (lf 900805692213452828) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1663171) (lf 7379517370382741323804) (lf 1663171) (lf 1663171)) (node (lf 1056849) (lf 10805673996) (lf 1056849) (lf 1056849))) (node (node (lf 112711552868493) (lf 3506477) (lf 91269800181786) (lf 112711552868493)) (node (lf 1450157) (lf 981880382318559267) (lf 1450157) (lf 1450157)) (node (lf 114912724033677) (lf 9371873817837565493278) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007723) (lf 747686059164614682) (lf 1007723) (lf 1007723))) (node (node (lf 1237015) (lf 3440993) (lf 9224471006431507546150) (lf 1237015)) (node (lf 1098981675520925860) (lf 1117012562409111619) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9003002018649834406084) (lf 7822347324439237607470) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9150688575524852891828) (lf 17248993398) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 33537050976269) (lf 3539327) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389107765) (lf 8043483061248158040088) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139091) (lf 9372081008709192351820) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204713140467) (lf 7231799293808627335180) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 747680011046158471) (lf 3162391) (lf 11140382740) (lf 747680011046158471)) (node (lf 1035923583082487942) (lf 774706000279396382) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8412670172895966150788) (lf 8043699236229295472668) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445732885817342951584) (lf 725164211931660302) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 43432789811215) (lf 3375425) (lf 135250265948186) (lf 43432789811215)) (node (lf 11879702695) (lf 981884780365135907) (lf 11879702695) (lf 11879702695)) (node (lf 122059751022734) (lf 8855220874082240544808) (lf 122059751022734) (lf 122059751022734)) (node (lf 138553767592108) (lf 747687708901818404) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 819742003801809030) (lf 3211631) (lf 134153975529546) (lf 819742003801809030)) (node (lf 16577388695) (lf 8043465042451602014224) (lf 16577388695) (lf 16577388695)) (node (lf 119311441748119) (lf 7822239241346715402292) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204444672215) (lf 1126034058066739316) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 34636696870935) (lf 918813493921603600) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341791) (lf 9371765728147973521432) (lf 4228341791) (lf 4228341791)) (node (lf 6241869909) (lf 9150666044325327929434) (lf 6241869909) (lf 6241869909)) (node (lf 14020102025499227422780) (lf 111060070252556) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 110512261111941) (lf 3293467) (lf 1108019656671526932) (lf 110512261111941)) (node (lf 101716168335525) (lf 1080950779503992862) (lf 101716168335525) (lf 101716168335525)) (node (lf 972891882211803272) (lf 7527046288075924013086) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1876133) (lf 88520752545812) (lf 1876133) (lf 1876133))) (node (node (lf 113811198828687) (lf 3457353) (lf 9002758795676143108132) (lf 113811198828687)) (node (lf 7583703057) (lf 927851479636181059) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 7822320299542938452008) (lf 14027432137) (lf 14027432137)) (node (lf 1153054011328954544) (lf 11141390374) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 972865490711134344) (lf 3342709) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12416639145) (lf 6862945479326081286160) (lf 12416639145) (lf 12416639145)) (node (lf 5973385289) (lf 9150548930943806783542) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 9076491713382424199176) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843104918) (lf 756688304778575896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 6198817663272125448220) (lf 17114325167) (lf 17114325167)) (node (lf 14832803997) (lf 88519813005320) (lf 14832803997) (lf 14832803997)) (node (lf 2105473) (lf 6051207674188580175886) (lf 2105473) (lf 2105473)))) (node (node (node (lf 5033385995) (lf 3309861) (lf 9224119716864478986262) (lf 5033385995)) (node (lf 8560118005452542083208) (lf 1116985074618228776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119860459299010) (lf 7379535385880762466334) (lf 119860459299010) (lf 119860459299010)) (node (lf 132506789404873) (lf 137449758998548) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 82209907429036952849055752) (lf 3195219) (lf 9224480012531250675748) (lf 82209907429036952849055752)) (node (lf 133053390700724) (lf 1144027563506122787) (lf 133053390700724) (lf 133053390700724)) (node (lf 1089990970819895490) (lf 7822230229749414133804) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1675407239156768852) (lf 1157559257807093828) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 10404369013426366930954) (lf 3187075) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12685107355) (lf 7822320286348798918672) (lf 12685107355) (lf 12685107355)) (node (lf 16711884953) (lf 9150666026733141884986) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302812360888) (lf 5682236762817187397644) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10773132750418941878306) (lf 1116976278525206552) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1548473) (lf 6641584557038233780252) (lf 1548473) (lf 1548473)) (node (lf 14967070927) (lf 1107974028146950152) (lf 14967070927) (lf 14967070927)) (node (lf 3285391) (lf 91268994875406) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 11074084997) (lf 3244303) (lf 882790193923571732) (lf 11074084997)) (node (lf 1324087979945549858) (lf 954848888546943004) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1459208065542299714) (lf 9371765730346996776988) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1827025) (lf 945844441829752844) (lf 1827025) (lf 1827025))) (node (node (lf 112711552966797) (lf 3440943) (lf 9076545766473557393434) (lf 112711552966797)) (node (lf 12684992653) (lf 1116988373153112110) (lf 12684992653) (lf 12684992653)) (node (lf 13758931085) (lf 8043744273325080887326) (lf 13758931085) (lf 13758931085)) (node (lf 16175112365) (lf 909815645750247450) (lf 16175112365) (lf 16175112365))) (node (node (lf 47832447049751) (lf 3539297) (lf 134153572876356) (lf 47832447049751)) (node (lf 11437512784544570728486) (lf 1117024657037197379) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1098999269653364932) (lf 9150512897748741242926) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69827109511255) (lf 1157540566511796298) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 85837127663781805736280084) (lf 684626310546522128) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107381) (lf 8043492068447412797464) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066907) (lf 9150666037728258162766) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204578660539) (lf 7231817308207136849932) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 40134926016521) (lf 3293463) (lf 1125991174495322132) (lf 40134926016521)) (node (lf 26940786663461) (lf 837756396002107422) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101532535098593321028) (lf 8043744272225569259548) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1990885) (lf 747686058359308302) (lf 1990885) (lf 1990885))) (node (node (lf 9961448981879765196810) (lf 3506497) (lf 9002956948562189631514) (lf 9961448981879765196810)) (node (lf 12819226767) (lf 1135007169977434147) (lf 12819226767) (lf 12819226767)) (node (lf 5436465225) (lf 7379508369780556333096) (lf 5436465225) (lf 5436465225)) (node (lf 8523751471) (lf 11007172644) (lf 8523751471) (lf 8523751471))) (node (node (lf 963870386419851398) (lf 3309935) (lf 134154512400466) (lf 963870386419851398)) (node (lf 1515577) (lf 6862891436130552741904) (lf 1515577) (lf 1515577)) (node (lf 135804653068439) (lf 9150539922645040398388) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204310421719) (lf 76974940848136) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 52231030431771) (lf 954842291477438480) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341879) (lf 7600959361861928157208) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 9372063014101892137072) (lf 6241820749) (lf 6241820749)) (node (lf 16980549853) (lf 135249326424076) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 110512261243017) (lf 3440925) (lf 7231817313704694988822) (lf 110512261243017)) (node (lf 101716168335497) (lf 1134993975837745182) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443753096) (lf 7379481342685233922078) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577798375) (lf 90170758299668) (lf 16577798375) (lf 16577798375))) (node (node (lf 927837191354318991) (lf 3195211) (lf 111061680865316) (lf 927837191354318991)) (node (lf 16174686383) (lf 1144024264971190339) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 8855364989270316662824) (lf 14027399313) (lf 14027399313)) (node (lf 2007283) (lf 1157552658723962918) (lf 2007283) (lf 2007283))) (node (node (lf 1269787) (lf 3252619) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 9371702673355143708688) (lf 12416622745) (lf 12416622745)) (node (lf 5973286937) (lf 9372080996614564446262) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955258445950943320) (lf 91268592222216) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 270367) (lf 837753098071392280) (lf 270367) (lf 270367)) (node (lf 516145) (lf 6715326497336932417564) (lf 516145) (lf 516145)) (node (lf 1826911) (lf 738678858701897736) (lf 1826911) (lf 1826911)) (node (lf 1056881) (lf 7231817309306648477710) (lf 1056881) (lf 1056881)))) (node (node (node (lf 42333143965709) (lf 3227943) (lf 115458787917846) (lf 42333143965709)) (node (lf 12483674284) (lf 927836086473162787) (lf 12483674284) (lf 12483674284)) (node (lf 12249052440094493458500) (lf 7896044219945569435678) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 136904835899561) (lf 747686058896179222) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 6493974569610265067656) (lf 3342675) (lf 9002893904764476096550) (lf 6493974569610265067656)) (node (lf 1482805) (lf 1135023662652096547) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 7379508373079091216430) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641320629) (lf 13557309514) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 120409073901723) (lf 3277179) (lf 120409073901723) (lf 120409073901723)) (node (lf 16845889723) (lf 9298059812248247402512) (lf 16845889723) (lf 16845889723)) (node (lf 51133398278171) (lf 8855365006862502707272) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056315) (lf 78074720927756) (lf 2056315) (lf 2056315))) (node (node (lf 1315079681447600162) (lf 1143997876692082712) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1515697) (lf 6641602571436743295004) (lf 1515697) (lf 1515697)) (node (lf 17114587351) (lf 88520081440780) (lf 17114587351) (lf 17114587351)) (node (lf 3350935) (lf 111060204470286) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 13221798021) (lf 3457297) (lf 1098962979258581012) (lf 13221798021)) (node (lf 127005338443943) (lf 981870486714081308) (lf 127005338443943) (lf 127005338443943)) (node (lf 112713432342661) (lf 7822257242551085383708) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810641) (lf 1157559254048997388) (lf 1810641) (lf 1810641))) (node (node (lf 918828892453732493) (lf 3359031) (lf 7748515301152875118618) (lf 918828892453732493)) (node (lf 11879686309) (lf 981891933230809140) (lf 11879686309) (lf 11879686309)) (node (lf 6375989263) (lf 9371927861033094037534) (lf 6375989263) (lf 6375989263)) (node (lf 16980418765) (lf 1157552657918656538) (lf 16980418765) (lf 16980418765))) (node (node (lf 1252047979033116695) (lf 3260771) (lf 9002920942854914785348) (lf 1252047979033116695)) (node (lf 16577405111) (lf 1144046259834699888) (lf 16577405111) (lf 16577405111)) (node (lf 65426915254295) (lf 8855401021365870575662) (lf 65426915254295) (lf 65426915254295)) (node (lf 1684415537923154006) (lf 1157552661676752978) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 121506572230797) (lf 711647908310794256) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685058221) (lf 8043537104443686584344) (lf 12685058221) (lf 12685058221)) (node (lf 138003407855771) (lf 9371909876321398472788) (lf 138003407855771) (lf 138003407855771)) (node (lf 1135045111048782010) (lf 6125057699778824273932) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 92918464454791) (lf 3424537) (lf 1126007667169984532) (lf 92918464454791)) (node (lf 26940786647049) (lf 927828389891694622) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035269) (lf 9371927859933582409756) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990851) (lf 10805690382) (lf 1990851) (lf 1990851))) (node (node (lf 96216999387271) (lf 3195205) (lf 9076843004048964386842) (lf 96216999387271)) (node (lf 3288719401) (lf 918836583665786938) (lf 3288719401) (lf 3288719401)) (node (lf 5436448785) (lf 8855256902879259574312) (lf 5436448785) (lf 5436448785)) (node (lf 1648386740367212622) (lf 1098968479837356068) (lf 1648386740367212622) (lf 1648386740367212622))) (node (node (lf 48929945329673) (lf 3441009) (lf 137454523727976) (lf 48929945329673)) (node (lf 8120639543) (lf 6346391609265000529936) (lf 8120639543) (lf 8120639543)) (node (lf 1108004270019068054) (lf 9372080995515052818484) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 140204310192311) (lf 693629111150739464) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 86441664369572614550798358) (lf 1080943082922860560) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325111) (lf 9298059816646293913624) (lf 12819325111) (lf 12819325111)) (node (lf 6241755165) (lf 88520082333708) (lf 6241755165) (lf 6241755165)) (node (lf 8523833439) (lf 693632409685622798) (lf 8523833439) (lf 8523833439)))) (node (node (node (lf 7379454317793297612932) (lf 3408159) (lf 6125057705276382412822) (lf 7379454317793297612932)) (node (lf 128104984289445) (lf 918826688061136936) (lf 128104984289445) (lf 128104984289445)) (node (lf 58829040082955) (lf 9371729702649489375262) (lf 58829040082955) (lf 58829040082955)) (node (lf 1908841) (lf 107762944606228) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854093) (lf 3375437) (lf 135250937036836) (lf 26939175854093)) (node (lf 11879653521) (lf 1144026463994478659) (lf 11879653521) (lf 11879653521)) (node (lf 1522266157712302146) (lf 8855401018067335692328) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 16846315731) (lf 1157562554328760358) (lf 16846315731) (lf 16846315731))) (node (node (lf 50029725442059) (lf 3375481) (lf 50029725442059) (lf 50029725442059)) (node (lf 16711622809) (lf 9371729694952907980816) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 8043699252721969889338) (lf 14564384969) (lf 14564384969)) (node (lf 136905775554793) (lf 115457848393736) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1319071) (lf 927825091357073432) (lf 1319071) (lf 1319071)) (node (lf 1056825) (lf 7600770212876601507868) (lf 1056825) (lf 1056825)) (node (lf 6376087583) (lf 10805641224) (lf 6376087583) (lf 6376087583)) (node (lf 2105585) (lf 9224065669270903930894) (lf 2105585) (lf 2105585)))) (node (node (node (lf 9887797112474236461066) (lf 3375401) (lf 6125057707475405668378) (lf 9887797112474236461066)) (node (lf 1523886) (lf 981891932693938220) (lf 1523886) (lf 1523886)) (node (lf 114912724082885) (lf 9297996769550045495326) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789159081) (lf 1044923634303172630) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 29139004497941) (lf 3359063) (lf 134151559610406) (lf 29139004497941)) (node (lf 93091568025198314593222676) (lf 1080981565829988419) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632852) (lf 7896026214343152943150) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028021) (lf 14094180434) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 119859250954395) (lf 3391869) (lf 119859250954395) (lf 119859250954395)) (node (lf 16845856923) (lf 9372062961325334003728) (lf 16845856923) (lf 16845856923)) (node (lf 67626072694859) (lf 8855401035659521736776) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727731871803) (lf 9224011624975863758860) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 99517145063557) (lf 756690503801831452) (lf 99517145063557) (lf 99517145063557)) (node (lf 2105521) (lf 9297933718055750565916) (lf 2105521) (lf 2105521)) (node (lf 17114587295) (lf 725164211797442572) (lf 17114587295) (lf 17114587295)) (node (lf 3514795) (lf 135249460641806) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548875) (lf 3293449) (lf 9224317870850037137422) (lf 548875)) (node (lf 1026919682631073957) (lf 837755297094647836) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 614467) (lf 6862999529118679597084) (lf 614467) (lf 614467)) (node (lf 761937) (lf 882794047046451212) (lf 761937) (lf 761937))) (node (node (lf 112709673787525) (lf 3375405) (lf 9002749782979330211866) (lf 112709673787525)) (node (lf 11068316686594672459788) (lf 927837185984978990) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14832738507) (lf 7896134291938117009438) (lf 14832738507) (lf 14832738507)) (node (lf 9150634525732254580904) (lf 1157562553255018518) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1243039678521868309) (lf 3318163) (lf 9224281855247157641254) (lf 1243039678521868309)) (node (lf 16443154597) (lf 1144031966183538774) (lf 16443154597) (lf 16443154597)) (node (lf 134704470319301) (lf 7600959373956556062766) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040563618513108) (lf 16375881844) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 51129237069845) (lf 3539325) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107771) (lf 6862891440528599253016) (lf 8389107771) (lf 8389107771)) (node (lf 104575551798932480008470554) (lf 9372081006510169096264) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 13946306041455445884986) (lf 1098955282677137420) (lf 13946306041455445884986) (lf 13946306041455445884986)))) (node (node (node (lf 10134610055) (lf 3277077) (lf 1107975676205760532) (lf 10134610055)) (node (lf 127005875298439) (lf 1144000075715076124) (lf 127005875298439) (lf 127005875298439)) (node (lf 7822338331541218279556) (lf 9371783744745506291740) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1777825) (lf 141296773791758) (lf 1777825) (lf 1777825))) (node (node (lf 25839664226315) (lf 3391803) (lf 115459056353306) (lf 25839664226315)) (node (lf 3288719399) (lf 1144013269854871604) (lf 3288719399) (lf 3288719399)) (node (lf 999913480378728590) (lf 7600842277067709333544) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 138554573095084) (lf 1125988427864424474) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 118209782161559) (lf 3309929) (lf 9224480030123436720196) (lf 118209782161559)) (node (lf 16577454263) (lf 1144052856904466556) (lf 16577454263) (lf 16577454263)) (node (lf 12618104422856315822162) (lf 9372026949020989390894) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 136905775538391) (lf 1157559260223012968) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 990895282853224588) (lf 783705504496336912) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16980091037) (lf 7600842268271616311320) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029609626) (lf 9150666042126304673878) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227619420) (lf 7453367388276404027404) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 110510650499205) (lf 3195163) (lf 16509747220) (lf 110510650499205)) (node (lf 89464347826477860678582280) (lf 981871586225446942) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107132035209) (lf 8043537107742221467678) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241445) (lf 1157552657113350158) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911367) (lf 3375433) (lf 91270471270436) (lf 96217938911367)) (node (lf 7583703085) (lf 1080966172666970147) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 8855274917277769089064) (lf 14027448521) (lf 14027448521)) (node (lf 13577380161131920359472) (lf 1157562554194542628) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 119307280507017) (lf 3178869) (lf 119307280507017) (lf 119307280507017)) (node (lf 8120639529) (lf 8043492064049366286352) (lf 8120639529) (lf 8120639529)) (node (lf 5973401673) (lf 9150512902146787754038) (lf 5973401673) (lf 5973401673)) (node (lf 9150697582724241866934) (lf 84671522357256) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 122606218043535) (lf 702645109250031640) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819292319) (lf 9371927857734559154200) (lf 12819292319) (lf 12819292319)) (node (lf 14832853149) (lf 1157502079175065608) (lf 14832853149) (lf 14832853149)) (node (lf 9445881521099733975230) (lf 1098956382188765198) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 5033271307) (lf 3195173) (lf 9076536757075279380502) (lf 5033271307)) (node (lf 6789194545579406164104) (lf 981877083783626787) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 120410416455883) (lf 9371756724247253647390) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361844068098088) (lf 141302814277652) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 82208726765350394861289480) (lf 3539277) (lf 9076743930354720194596) (lf 82208726765350394861289480)) (node (lf 16308986037) (lf 1080977167783411747) (lf 16308986037) (lf 16308986037)) (node (lf 8929206034056162730178) (lf 9372062974519473537064) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867061) (lf 909834887673495620) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50031738707979) (lf 3506553) (lf 50031738707979) (lf 50031738707979)) (node (lf 11585104751533025091610) (lf 9371765723749927010320) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564368537) (lf 9150566947541339553850) (lf 14564368537) (lf 14564368537)) (node (lf 136905641107641) (lf 9076897037348888281096) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 319523) (lf 981868287690825752) (lf 319523) (lf 319523)) (node (lf 1564849) (lf 9150296715071022415900) (lf 1564849) (lf 1564849)) (node (lf 6375989279) (lf 1157552656710696968) (lf 6375989279) (lf 6375989279)) (node (lf 3227907) (lf 9002749776382260445198) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 1125982378402168852) (lf 1597575)) (node (lf 1368103) (lf 918820090991370268) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 7527091322972686172188) (lf 1728707) (lf 1728707)) (node (lf 106390194915959185433296928) (lf 9396297740) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 95118293049477) (lf 3522861) (lf 7453232287984164061210) (lf 95118293049477)) (node (lf 12684992677) (lf 981880382318731310) (lf 12684992677) (lf 12684992677)) (node (lf 14027432077) (lf 7896161313535881281566) (lf 14027432077) (lf 14027432077)) (node (lf 876619) (lf 882794047985975322) (lf 876619) (lf 876619))) (node (node (lf 30238650343447) (lf 3473761) (lf 111063828348996) (lf 30238650343447)) (node (lf 1499191) (lf 1135026961187029027) (lf 1499191) (lf 1499191)) (node (lf 990910679573217476) (lf 7896134300734210031662) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9298262528114529304756) (lf 16778535034) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 51129237020685) (lf 107212852977692) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094009373) (lf 6862900447727854010392) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439131) (lf 8855419053356566134862) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204713140443) (lf 82472767504396) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 1122313) (lf 3211543) (lf 945847186716147732) (lf 1122313)) (node (lf 1035927981128999046) (lf 783713199668355102) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1646665) (lf 8043708243428550230044) (lf 1646665) (lf 1646665)) (node (lf 876611) (lf 738668406630522894) (lf 876611) (lf 876611))) (node (node (lf 43433863553039) (lf 3408193) (lf 137449289236506) (lf 43433863553039)) (node (lf 11879702671) (lf 981891933365026870) (lf 11879702671) (lf 11879702671)) (node (lf 122059683872910) (lf 9150368779262130241576) (lf 122059683872910) (lf 122059683872910)) (node (lf 8523751531) (lf 747687706754334756) (lf 8523751531) (lf 8523751531))) (node (node (lf 963857191877664902) (lf 3244399) (lf 135253487173706) (lf 963857191877664902)) (node (lf 105015642742935) (lf 5829873768000938803216) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068499) (lf 9371765743541136310324) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204444672183) (lf 1157562559563251828) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 52228882915351) (lf 927820693310300176) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341883) (lf 7379535382582227583000) (lf 8523341883) (lf 8523341883)) (node (lf 6241869901) (lf 9372026973210245202010) (lf 6241869901) (lf 6241869901)) (node (lf 14020102025498824769596) (lf 115458116829196) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 92919001391241) (lf 3326235) (lf 1126034055449444372) (lf 92919001391241)) (node (lf 92919941079177) (lf 1080950779504255006) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044949476249731208) (lf 8043555122140730982430) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16443547845) (lf 141297310679060) (lf 16443547845) (lf 16443547845))) (node (node (lf 783713206245908614) (lf 3490121) (lf 9076545771971115532324) (lf 783713206245908614)) (node (lf 11879702701) (lf 981894675969933347) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 8043681228427855724584) (lf 16174948557) (lf 16174948557)) (node (lf 16577896691) (lf 17248337958) (lf 16577896691) (lf 16577896691))) (node (node (lf 972878685320454294) (lf 3162487) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12416639129) (lf 7379454313390888255504) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 9150666024534118629430) (lf 8120901717) (lf 8120901717)) (node (lf 66528440393833) (lf 6125057697579801018376) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8191210140627843104910) (lf 774702703288090648) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 6346391615862070296604) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 141296371138568) (lf 16980353229) (lf 16980353229)) (node (lf 1056895) (lf 82472901722126) (lf 1056895) (lf 1056895)))) (node (node (node (lf 1155085) (lf 3326245) (lf 107762206408726) (lf 1155085)) (node (lf 8560118009301034123400) (lf 1144006672784883747) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119860593516738) (lf 7527109338470707314718) (lf 119860593516738) (lf 119860593516738)) (node (lf 132506789404841) (lf 725164212468531222) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 79724190736521) (lf 3227987) (lf 107763280150566) (lf 79724190736521)) (node (lf 16241836212) (lf 1144027563506122819) (lf 16241836212) (lf 16241836212)) (node (lf 1089990970954113218) (lf 8043618180232095678508) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1675407239156768820) (lf 1126007669787672644) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10404369013426501148682) (lf 3195259) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1564859) (lf 7896107262643771342864) (lf 1564859) (lf 1564859)) (node (lf 9150562459341049888920) (lf 9372026955618059157562) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9445854497302812229816) (lf 6051171644292049518604) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10773132750418941878306) (lf 1134990677302861848) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1548465) (lf 6862945485923151052828) (lf 1548465) (lf 1548465)) (node (lf 17114587355) (lf 1125988426656464904) (lf 17114587355) (lf 17114587355)) (node (lf 3293443) (lf 107761669537806) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 13221568645) (lf 3375377) (lf 10334978068) (lf 13221568645)) (node (lf 1324087980348203042) (lf 954848888547205148) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1459212463588810818) (lf 7379535384781250838556) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 2105567) (lf 1157540562351046668) (lf 2105567) (lf 2105567))) (node (node (lf 774704907479523460) (lf 3457327) (lf 9224119719063502241818) (lf 774704907479523460)) (node (lf 1548461) (lf 1144009971319816227) (lf 1548461) (lf 1548461)) (node (lf 8117504253868195217548) (lf 8855419026968287068190) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980517069) (lf 1157536165243994138) (lf 16980517069) (lf 16980517069))) (node (node (lf 1252030385236410391) (lf 3162467) (lf 135253084520516) (lf 1252030385236410391)) (node (lf 11437512784544503480342) (lf 1135039055815114787) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1098999269854716100) (lf 9298086850338686091310) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 69827109511223) (lf 1098989370558283850) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 85837127663781805736280076) (lf 684626312694005776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107373) (lf 6641584554839210524696) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 9372026966613175435342) (lf 122610245001371) (lf 122610245001371)) (node (lf 1144052860663513306) (lf 84671790792716) (lf 1144052860663513306) (lf 1144052860663513306)))) (node (node (node (lf 40134926082057) (lf 3326231) (lf 13153894420) (lf 40134926082057)) (node (lf 22542605918217) (lf 837756396606275614) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101460473106039078920) (lf 8855419025868775440412) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1876163) (lf 747675612126429198) (lf 1876163) (lf 1876163))) (node (node (lf 9961593105863934074890) (lf 3522881) (lf 9076743924857162055706) (lf 9961593105863934074890)) (node (lf 855780697969049742) (lf 1144014369366392867) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465169) (lf 7822230227550390878248) (lf 5436465169) (lf 5436465169)) (node (lf 7583948847) (lf 17248321572) (lf 7583948847) (lf 7583948847))) (node (node (lf 1253401) (lf 3342703) (lf 135254024044626) (lf 1253401)) (node (lf 3825655861) (lf 7379400270195359711248) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568621101266) (lf 9371900851529957670964) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 135805995245751) (lf 6051171642093026263048) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 34636696838159) (lf 963849490866397200) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228243487) (lf 7822320290746845429784) (lf 4228243487) (lf 4228243487)) (node (lf 8389369941) (lf 9372081028500401651824) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345000124) (lf 137448349712396) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 6198790635083801870468) (lf 3473693) (lf 84672461881366) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 1144001175226703902) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663051) (lf 7600842271570151194654) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 141298250317844) (lf 15638257831) (lf 15638257831))) (node (node (lf 927837191354310790) (lf 3244363) (lf 115459727441956) (lf 927837191354310790)) (node (lf 11879686313) (lf 981896874993221667) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 9150512894450206359592) (lf 16174948497) (lf 16174948497)) (node (lf 16846348531) (lf 1157559255793827878) (lf 16846348531) (lf 16846348531))) (node (node (lf 17044376608779) (lf 3277175) (lf 17044376608779) (lf 17044376608779)) (node (lf 16711622837) (lf 9371720687753653223440) (lf 16711622837) (lf 16711622837)) (node (lf 8120901657) (lf 8043681238323460374586) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955258445950812216) (lf 107761266884616) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 270365) (lf 900803493190197272) (lf 270365) (lf 270365)) (node (lf 499769) (lf 6862900449926877265948) (lf 499769) (lf 499769)) (node (lf 6376087639) (lf 747686057956655112) (lf 6376087639) (lf 6376087639)) (node (lf 2105599) (lf 84671925010446) (lf 2105599) (lf 2105599)))) (node (node (node (lf 42334217707533) (lf 3260711) (lf 134150485868566) (lf 42334217707533)) (node (lf 12483674284) (lf 927836086473351212) (lf 12483674284) (lf 12483674284)) (node (lf 100344237589254090412032012) (lf 8043618172535514284062) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108474212521) (lf 882794047717539862) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7674638256168252850316) (lf 3391829) (lf 9224254833649393369126) (lf 7674638256168252850316)) (node (lf 64324987297813) (lf 1144030862041055267) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158293) (lf 7600869301964008489006) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576181) (lf 13557047370) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 102265185861787) (lf 3309947) (lf 102265185861787) (lf 102265185861787)) (node (lf 1532059) (lf 9371846788543219826704) (lf 1532059) (lf 1532059)) (node (lf 67626206978075) (lf 9150512912042392404040) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827377979499) (lf 7453124193896525578252) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 99517413531813) (lf 711654505380560924) (lf 99517413531813) (lf 99517413531813)) (node (lf 1515681) (lf 6862963500321660567580) (lf 1515681) (lf 1515681)) (node (lf 14967038111) (lf 141296639574028) (lf 14967038111) (lf 14967038111)) (node (lf 3416479) (lf 115458251046926) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 882795696314450053) (lf 3490065) (lf 1107970178647539732) (lf 882795696314450053)) (node (lf 127005875314855) (lf 981891931620196380) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377215173) (lf 8043618171436002656284) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105565) (lf 1107974028415385612) (lf 2105565) (lf 2105565))) (node (node (lf 918828892453707908) (lf 3408183) (lf 8560172040397571784730) (lf 918828892453707908)) (node (lf 103915460010125) (lf 1080962874132160564) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322848423588720623630) (lf 9372026940224896368670) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16980418733) (lf 1098966830100152346) (lf 16980418733) (lf 16980418733))) (node (node (lf 87421443301511) (lf 3309923) (lf 9224281871739832057924) (lf 87421443301511)) (node (lf 101717107859607) (lf 1135043453861691427) (lf 101717107859607) (lf 101717107859607)) (node (lf 65427317907539) (lf 9150548926545760272430) (lf 65427317907539) (lf 65427317907539)) (node (lf 1684415537923153974) (lf 1098993768604794962) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 846764701413228684) (lf 711647910458277904) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685058205) (lf 6641602569237720039448) (lf 12685058205) (lf 12685058205)) (node (lf 138003407790235) (lf 9372026969911710318676) (lf 138003407790235) (lf 138003407790235)) (node (lf 1144052310303523002) (lf 90169349013516) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 110510650499207) (lf 3473689) (lf 13556596756) (lf 110510650499207)) (node (lf 57727112224777) (lf 927828389891956766) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 9372026939125384740892) (lf 114912455598217) (lf 114912455598217)) (node (lf 133056343867586) (lf 17248141326) (lf 133056343867586) (lf 133056343867586))) (node (node (lf 113809185431687) (lf 3227973) (lf 9224416956638909235226) (lf 113809185431687)) (node (lf 3288719377) (lf 954865381221548067) (lf 3288719377) (lf 3288719377)) (node (lf 7583965257) (lf 9150404808059149271080) (lf 7583965257) (lf 7583965257)) (node (lf 1648386740367212590) (lf 1157559255659610148) (lf 1648386740367212590) (lf 1648386740367212590))) (node (node (lf 84628054252200188107210772) (lf 3457393) (lf 135256305746036) (lf 84628054252200188107210772)) (node (lf 3825639465) (lf 6862900443329807499280) (lf 3825639465) (lf 3825639465)) (node (lf 1108007568621101206) (lf 8043618185729653817398) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 135805189939383) (lf 9126969352) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 86441664369572614550798350) (lf 1116971880478695440) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819325103) (lf 9371846792941266337816) (lf 12819325103) (lf 12819325103)) (node (lf 8389369885) (lf 10805583892) (lf 8389369885) (lf 8389369885)) (node (lf 8523800671) (lf 738668406630416398) (lf 8523800671) (lf 8523800671)))) (node (node (node (lf 7379454317793767399558) (lf 3440927) (lf 90170020102166) (lf 7379454317793767399558)) (node (lf 101716168319113) (lf 927833887449874467) (lf 101716168319113) (lf 101716168319113)) (node (lf 58829979607051) (lf 6862999530218191224862) (lf 58829979607051) (lf 58829979607051)) (node (lf 66528037642313) (lf 1318932) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 26939175854089) (lf 3391821) (lf 137449960325156) (lf 26939175854089)) (node (lf 16174686377) (lf 954876376337989667) (lf 16174686377) (lf 16174686377)) (node (lf 1522266157846519874) (lf 8855419032465845207080) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 2056435) (lf 13153894433) (lf 2056435) (lf 2056435))) (node (node (lf 50031738724379) (lf 3408249) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 7379508356586416799760) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 8043708259921224646714) (lf 16711885015) (lf 16711885015)) (node (lf 136905775456473) (lf 134149546344456) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1319069) (lf 954846689523687448) (lf 1319069) (lf 1319069)) (node (lf 1056817) (lf 7822131141761518780444) (lf 1056817) (lf 1056817)) (node (lf 6376054863) (lf 17248092168) (lf 6376054863) (lf 6376054863)) (node (lf 3162371) (lf 6125057700878335901710) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9887797121270329483274) (lf 3424553) (lf 7231862351899992031258) (lf 9887797121270329483274)) (node (lf 1417261) (lf 1144008871808172067) (lf 1417261) (lf 1417261)) (node (lf 14027432139) (lf 9371783745845017919518) (lf 14027432139) (lf 14027432139)) (node (lf 136904835670185) (lf 1157552657650221078) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 46731190542357) (lf 3473751) (lf 135251071254566) (lf 46731190542357)) (node (lf 12416622757) (lf 1117010363385823267) (lf 12416622757) (lf 12416622757)) (node (lf 102762974726248130400518164) (lf 9150404811357684154414) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905641205941) (lf 14093918290) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 119859250970779) (lf 3416479) (lf 119859250970779) (lf 119859250970779)) (node (lf 1548349) (lf 9372080975723843518480) (lf 1548349) (lf 1548349)) (node (lf 50033349713947) (lf 8855419050058031251528) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827243630683) (lf 693631310173995020) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 99517413499013) (lf 774704902311346204) (lf 99517413499013) (lf 99517413499013)) (node (lf 2105505) (lf 6862972507520915324956) (lf 2105505) (lf 2105505)) (node (lf 778333) (lf 1157509776025010188) (lf 778333) (lf 778333)) (node (lf 3547567) (lf 137448483930126) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 141841429446666) (lf 3326217) (lf 693636807732150292) (lf 141841429446666)) (node (lf 1026915284316102788) (lf 878304192388087836) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 680003) (lf 8043591149838238384156) (lf 680003) (lf 680003)) (node (lf 729169) (lf 1157532865769537548) (lf 729169) (lf 729169))) (node (node (lf 95118293082253) (lf 3391789) (lf 9076536759274302636058) (lf 95118293082253)) (node (lf 11879686309) (lf 963865983540641827) (lf 11879686309) (lf 11879686309)) (node (lf 13758980237) (lf 8043708244528061857822) (lf 13758980237) (lf 13758980237)) (node (lf 9150666052579047833768) (lf 738678859909857306) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1243039680132481045) (lf 3375457) (lf 9002956955159259398182) (lf 1243039680132481045)) (node (lf 134702591025317) (lf 1080983764853276707) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 8855337970971087274030) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298276040563618513076) (lf 17248977012) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 33537051025421) (lf 3359103) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094074925) (lf 7379400274593406222360) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608357357961242) (lf 9372026965513663807564) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13946297033705294348346) (lf 1107962482066096140) (lf 13946297033705294348346) (lf 13946297033705294348346)))) (node (node (node (lf 11208351879) (lf 3293461) (lf 1125990074983677972) (lf 11208351879)) (node (lf 819750800968704134) (lf 1144000075715338268) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8412634141899923931268) (lf 8043681221830785957916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2105553) (lf 725162012908371982) (lf 2105553) (lf 2105553))) (node (node (lf 43431850270731) (lf 3473723) (lf 127553684439066) (lf 43431850270731)) (node (lf 3154436111) (lf 954863182198259747) (lf 3154436111) (lf 3154436111)) (node (lf 114363102478478) (lf 7895990182247599030312) (lf 114363102478478) (lf 114363102478478)) (node (lf 131956697825452) (lf 1157562553523453978) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 118209782210711) (lf 3342697) (lf 115462277578826) (lf 118209782210711)) (node (lf 12282290327) (lf 5756068777307456864272) (lf 12282290327) (lf 12282290327)) (node (lf 12617996333166656897046) (lf 9372062977818008420398) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 136905775538359) (lf 1157560359734657128) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1302559) (lf 837748700024881168) (lf 1302559) (lf 1302559)) (node (lf 4228341815) (lf 7379508360984463310872) (lf 4228341815) (lf 4228341815)) (node (lf 9224362949183415074970) (lf 9372026971011221946454) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14020102025499227619388) (lf 7748515293456293724172) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 92919001325701) (lf 3244315) (lf 16778215444) (lf 92919001325701)) (node (lf 89464347826477860678565896) (lf 981871586225709086) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107668906121) (lf 9371702681051725103134) (lf 128107668906121) (lf 128107668906121)) (node (lf 2007269) (lf 1098966829294845966) (lf 2007269) (lf 2007269))) (node (node (lf 113810124955783) (lf 3408201) (lf 7453232293481722200100) (lf 113810124955783)) (node (lf 3288670225) (lf 1135009369000722467) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 9150422822457658785832) (lf 16174948559) (lf 16174948559)) (node (lf 16175145169) (lf 882796797234806822) (lf 16175145169) (lf 16175145169))) (node (node (lf 119309428007049) (lf 3277173) (lf 119309428007049) (lf 119309428007049)) (node (lf 8120639513) (lf 8855148803294062952464) (lf 8120639513) (lf 8120639513)) (node (lf 8120901719) (lf 9371900852629469298742) (lf 8120901719) (lf 8120901719)) (node (lf 9372063017957162926262) (lf 8559982879317617229832) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 7010483411371519295630) (lf 711652306357305368) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325175) (lf 9372026936926361485336) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 725157614459142152) (lf 14832804045) (lf 14832804045)) (node (lf 1153061709118423230) (lf 1107963581577723918) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 1812062219) (lf 3227941) (lf 9224110709665224228886) (lf 1812062219)) (node (lf 8560118009301034123428) (lf 981891932425502760) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 981897982156300482) (lf 6863008537417445982238) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1621357445551554600) (lf 141303619682324) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 82209907429036952849072140) (lf 3359055) (lf 9224317882944665042980) (lf 82209907429036952849072140)) (node (lf 16308986039) (lf 1080977167783411779) (lf 16308986039) (lf 16308986039)) (node (lf 981902380739748034) (lf 9372080988917983051816) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 66528305913909) (lf 945863684692525124) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10404224882845128286218) (lf 3539321) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1548475) (lf 8043618164838932889616) (lf 1548475) (lf 1548475)) (node (lf 16711885001) (lf 9298140900131284402234) (lf 16711885001) (lf 16711885001)) (node (lf 136904835801273) (lf 9224470989938833129480) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1351717) (lf 981891931351760920) (lf 1351717) (lf 1351717)) (node (lf 1564833) (lf 9297870667660967264284) (lf 1564833) (lf 1564833)) (node (lf 8523603999) (lf 1098966828892192776) (lf 8523603999) (lf 8523603999)) (node (lf 3252619) (lf 9076536752677232869390) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 13020217476) (lf 3162383) (lf 738675003700232212) (lf 13020217476)) (node (lf 30239724216359) (lf 918841536836894748) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 7896026204447548293148) (lf 1613893) (lf 1613893)) (node (lf 1827037) (lf 17248124940) (lf 1827037) (lf 1827037))) (node (node (lf 112710479093893) (lf 3359023) (lf 7748380193164053757978) (lf 112710479093893)) (node (lf 11611185293) (lf 1080959575597105187) (lf 11611185293) (lf 11611185293)) (node (lf 14832738501) (lf 8043735266125826129950) (lf 14832738501) (lf 14832738501)) (node (lf 8255266891) (lf 10805788698) (lf 8255266891) (lf 8255266891))) (node (node (lf 47830836387863) (lf 3490145) (lf 115461874925636) (lf 47830836387863)) (node (lf 65424633159703) (lf 1144034160575987747) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269854716114) (lf 8043708253324154880046) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9298276040562678857908) (lf 17249026170) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 85835946946058649289785356) (lf 107212987195422) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107757) (lf 7379409281792660979736) (lf 8389107757) (lf 8389107757)) (node (lf 121510733373595) (lf 9150566958536455831630) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067229371) (lf 9224047653772882788364) (lf 139105067229371) (lf 139105067229371)))) (node (node (node (lf 22541666230281) (lf 3227927) (lf 1098969576328445972) (lf 22541666230281)) (node (lf 1035927981531652230) (lf 783713201077731358) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874309) (lf 7896161312436369653788) (lf 57729796874309) (lf 57729796874309)) (node (lf 194620672196642) (lf 738678859104550926) (lf 194620672196642) (lf 194620672196642))) (node (node (lf 25840603750411) (lf 3440961) (lf 9224281848650087874586) (lf 25840603750411)) (node (lf 12819226791) (lf 1116992771199516707) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 9297942731852075089960) (lf 1712209) (lf 1712209)) (node (lf 7584178223) (lf 1157516374705487908) (lf 7584178223) (lf 7584178223))) (node (node (lf 963870386419859607) (lf 3260783) (lf 137452510462026) (lf 963870386419859607)) (node (lf 135801968320663) (lf 6198808649475800924176) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631447) (lf 8043618184630142189620) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775440055) (lf 1126035157578367094) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 34636696870927) (lf 927820693310562320) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228309039) (lf 8043618169236979400728) (lf 4228309039) (lf 4228309039)) (node (lf 8389369947) (lf 9372063002007264231514) (lf 8389369947) (lf 8389369947)) (node (lf 16980599029) (lf 127552744914956) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 110511187435657) (lf 3375389) (lf 1126035154961088532) (lf 110511187435657)) (node (lf 128104447402149) (lf 1116979577059827742) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044953874296242312) (lf 9371720695450234617886) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16443547813) (lf 88521021014036) (lf 16443547813) (lf 16443547813))) (node (node (lf 927828394321764486) (lf 3539273) (lf 9224119724561060380708) (lf 927828394321764486)) (node (lf 11879702697) (lf 1080973869248479299) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 9150485872852442087464) (lf 14027432081) (lf 14027432081)) (node (lf 16846332147) (lf 945847192018108454) (lf 16846332147) (lf 16846332147))) (node (node (lf 7969822190145161576584) (lf 3211639) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16711622839) (lf 7822176171160722800656) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 9372026953419035902006) (lf 5973385241) (lf 5973385241)) (node (lf 66528440393817) (lf 90169080578056) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8191210140627843072142) (lf 783709902542848024) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 516157) (lf 6420178592157042720796) (lf 516157) (lf 516157)) (node (lf 14832738461) (lf 725162012505718792) (lf 14832738461) (lf 14832738461)) (node (lf 1056893) (lf 6051225688587089690638) (lf 1056893) (lf 1056893)))) (node (node (node (lf 15944059559947) (lf 3162407) (lf 9224254824853300346902) (lf 15944059559947)) (node (lf 8560118009301034107016) (lf 783720897659125804) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1679437) (lf 7600896314765679738910) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 738678859641421846) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 97316511015049) (lf 3277139) (lf 7453367402570055188518) (lf 97316511015049)) (node (lf 16241868980) (lf 981901280086278228) (lf 16241868980) (lf 16241868980)) (node (lf 1744981) (lf 9372026947921477763116) (lf 1744981) (lf 1744981)) (node (lf 1675405039931916340) (lf 1157562556342026308) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 102815008792731) (lf 3219847) (lf 102815008792731) (lf 102815008792731)) (node (lf 16845889723) (lf 8043681215233716191248) (lf 16845889723) (lf 16845889723)) (node (lf 1794139) (lf 9371864833728054919240) (lf 1794139) (lf 1794139)) (node (lf 9445854497302006923448) (lf 6124958620587021942796) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1315075283132653602) (lf 1134990677303123992) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1548449) (lf 7379454319987958022172) (lf 1548449) (lf 1548449)) (node (lf 14967070879) (lf 725157614727577612) (lf 14967070879) (lf 14967070879)) (node (lf 3318163) (lf 7453367389375915655182) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 11074117765) (lf 3408145) (lf 945840589646282772) (lf 11074117765)) (node (lf 100617059377319) (lf 963856087936163868) (lf 100617059377319) (lf 100617059377319)) (node (lf 1459212463857246274) (lf 7527109337371195686940) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1826977) (lf 1044923633632083980) (lf 1826977) (lf 1826977))) (node (node (lf 918820095555379332) (lf 3506479) (lf 107762474844186) (lf 918820095555379332)) (node (lf 1417357) (lf 954862082686615587) (lf 1417357) (lf 1417357)) (node (lf 1695823) (lf 9150566932148176764958) (lf 1695823) (lf 1695823)) (node (lf 16980517037) (lf 945844442769276954) (lf 16980517037) (lf 16980517037))) (node (node (lf 1252047977422454807) (lf 3195235) (lf 137452107808836) (lf 1252047977422454807)) (node (lf 12416639143) (lf 1144046255204073507) (lf 12416639143) (lf 12416639143)) (node (lf 1761367) (lf 9371873826633658515502) (lf 1761367) (lf 1761367)) (node (lf 66528440148023) (lf 1126010968322555978) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 85837127663781805736230924) (lf 702640709056036880) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107357) (lf 7379454317788934766616) (lf 12685107357) (lf 12685107357)) (node (lf 138003407855819) (lf 9372062995410194464846) (lf 138003407855819) (lf 138003407855819)) (node (lf 1144052860663513274) (lf 7748326142271943819276) (lf 1144052860663513274) (lf 1144052860663513274)))) (node (node (node (lf 1188989886728896521) (lf 3375385) (lf 909834881834975252) (lf 1188989886728896521)) (node (lf 57727112241189) (lf 878304192522305566) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532535098593320968) (lf 9150566931048665137180) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1990887) (lf 882794047180668942) (lf 1990887) (lf 1990887))) (node (node (lf 9961593105864873598986) (lf 3547567) (lf 9224317877447106904090) (lf 9961593105864873598986)) (node (lf 1450033) (lf 1144014369366499382) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 7379517376979811090472) (lf 5436448841) (lf 5436448841)) (node (lf 8523702319) (lf 1044925284308811812) (lf 8523702319) (lf 8523702319))) (node (node (lf 13745439023113) (lf 3375473) (lf 137453047332946) (lf 13745439023113)) (node (lf 3825655849) (lf 8043483056850111528976) (lf 3825655849) (lf 3825655849)) (node (lf 999917878962176150) (lf 9372026952319524274228) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 140204310323415) (lf 78074452492296) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 52228882882575) (lf 981863889644052496) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341871) (lf 7896107267041817853976) (lf 8523341871) (lf 8523341871)) (node (lf 6241820701) (lf 9372081032898448162936) (lf 6241820701) (lf 6241820701)) (node (lf 2089087) (lf 9224281840953506480140) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7379382255801213173892) (lf 3490077) (lf 8559982887014198624278) (lf 7379382255801213173892)) (node (lf 128104447402121) (lf 1144001175226966046) (lf 128104447402121) (lf 128104447402121)) (node (lf 58829979623499) (lf 8043564129339985739806) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781927) (lf 91270269943828) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 3293515) (lf 127554355527716) (lf 1187857)) (node (lf 11879686289) (lf 1117004865827602499) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 9298086847040151207976) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 1157560355305472038) (lf 16577880275) (lf 16577880275))) (node (node (lf 32437673631771) (lf 3309943) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416524441) (lf 7379481334988652527632) (lf 12416524441) (lf 12416524441)) (node (lf 103972048106303450790821912) (lf 8855337977568157040698) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 113643749955258445145505848) (lf 9076680864566774104072) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270361) (lf 918817891968114712) (lf 270361) (lf 270361)) (node (lf 499761) (lf 7379409283991684235292) (lf 499761) (lf 499761)) (node (lf 6376087631) (lf 882794046778015752) (lf 6376087631) (lf 6376087631)) (node (lf 2105597) (lf 7748326143371455447054) (lf 2105597) (lf 2105597)))) (node (node (node (lf 42334217805837) (lf 3309863) (lf 135249997512726) (lf 42334217805837)) (node (lf 1425580) (lf 954857684640038947) (lf 1425580) (lf 1425580)) (node (lf 12249052440094493458444) (lf 8855274911780210950174) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136905372803273) (lf 10805755926) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7674638256168252850312) (lf 3424597) (lf 111061815083046) (lf 7674638256168252850312)) (node (lf 11363464596172608667668) (lf 1144030862041055299) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 64327135043605) (lf 9371756733043346669614) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706483601589) (lf 17248632906) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 119857371906203) (lf 3342715) (lf 119857371906203) (lf 119857371906203)) (node (lf 2056379) (lf 7896134284241535614992) (lf 2056379) (lf 2056379)) (node (lf 67626341195859) (lf 9298086864632337252424) (lf 67626341195859) (lf 67626341195859)) (node (lf 69827377979483) (lf 7748272099076415275020) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 95119098552453) (lf 711654507528044572) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105529) (lf 7822194192156302082076) (lf 2105529) (lf 2105529)) (node (lf 17114587343) (lf 725162012774154252) (lf 17114587343) (lf 17114587343)) (node (lf 3449251) (lf 127552879132686) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 9597689991) (lf 3522833) (lf 1125984577425457172) (lf 9597689991)) (node (lf 127004935774343) (lf 1080949679992627228) (lf 127004935774343) (lf 127004935774343)) (node (lf 117111478853765) (lf 8855274910680699322396) (lf 117111478853765) (lf 117111478853765)) (node (lf 1810593) (lf 1125988426924900364) (lf 1810593) (lf 1810593))) (node (node (lf 7527046286980976582788) (lf 3424567) (lf 9002893898167406329882) (lf 7527046286980976582788)) (node (lf 12684992677) (lf 1116991671687995444) (lf 12684992677) (lf 12684992677)) (node (lf 114912858300559) (lf 9372062969021915398174) (lf 114912858300559) (lf 114912858300559)) (node (lf 15369609389) (lf 1157559254988521498) (lf 15369609389) (lf 15369609389))) (node (node (lf 100615985504407) (lf 3342691) (lf 9002956971651933814852) (lf 100615985504407)) (node (lf 135802102669479) (lf 1144050653250650147) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232641470487) (lf 9371909855430677545006) (lf 52232641470487) (lf 52232641470487)) (node (lf 1684412239320891446) (lf 1157559258746617938) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 990879889489084556) (lf 756683906732064784) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16980091061) (lf 7379472332187444281368) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029675210) (lf 9372062998708729348180) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 91268860657676) (lf 2072701) (lf 2072701)))) (node (node (node (lf 110512261111943) (lf 3490073) (lf 14093533204) (lf 110512261111943)) (node (lf 89462576903014139050622984) (lf 954849988058570782) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128107668906181) (lf 9372080982320913285148) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908965) (lf 909815644944941070) (lf 1908965) (lf 1908965))) (node (node (lf 96217938927759) (lf 3260741) (lf 9076897047244492931098) (lf 96217938927759)) (node (lf 7583703087) (lf 981886979388424227) (lf 7583703087) (lf 7583703087)) (node (lf 5436416017) (lf 9371765736944066543656) (lf 5436416017) (lf 5436416017)) (node (lf 1648379043382935598) (lf 1107975679092113444) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 84628054252200188107210760) (lf 3482023) (lf 137455329034356) (lf 84628054252200188107210760)) (node (lf 3825639449) (lf 7379409277394614468624) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568553951382) (lf 8855337975369133785142) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372063017957968363734) (lf 945830694041583624) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 86441664369572614550765582) (lf 1143993478645309456) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325087) (lf 8043699234030272217112) (lf 12819325087) (lf 12819325087)) (node (lf 14832853205) (lf 134151224172660) (lf 14832853205) (lf 14832853205)) (node (lf 115457138711704186634616894) (lf 882783596853755918) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 7379454317793767399556) (lf 3490079) (lf 7453223278585886048278) (lf 7379454317793767399556)) (node (lf 128105521160357) (lf 927833887450095656) (lf 128105521160357) (lf 128105521160357)) (node (lf 99740291179273090748661770) (lf 7379508364282998194206) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642281) (lf 2105364) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 26939175837705) (lf 3440973) (lf 7748542328248197529636) (lf 26939175837705)) (node (lf 16174686353) (lf 963883575726948387) (lf 16174686353) (lf 16174686353)) (node (lf 120410953392339) (lf 9150566937645734903848) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990867) (lf 13154656324) (lf 1990867) (lf 1990867))) (node (node (lf 32437673615371) (lf 3424633) (lf 32437673615371) (lf 32437673615371)) (node (lf 67624193450011) (lf 9371756716550672252944) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384921) (lf 7896161328929044070458) (lf 14564384921) (lf 14564384921)) (node (lf 136905775456441) (lf 137448081276936) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1319065) (lf 954846689523949592) (lf 1319065) (lf 1319065)) (node (lf 96718788214909369626001440) (lf 7895918118056491204636) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604055) (lf 909815644542287880) (lf 8523604055) (lf 8523604055)) (node (lf 3187075) (lf 90169483231246) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9887797121271134789642) (lf 3457321) (lf 90170288537626) (lf 9887797121271134789642)) (node (lf 11068316686594672459788) (lf 900815587818102830) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 121509793849541) (lf 7600959365160463040542) (lf 121509793849541) (lf 121509793849541)) (node (lf 9150666052579048063176) (lf 1157559254720086038) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 46732801155093) (lf 3539287) (lf 137450094542886) (lf 46732801155093)) (node (lf 16443187381) (lf 1117010363385823299) (lf 16443187381) (lf 16443187381)) (node (lf 119311307530437) (lf 9371765740242601426990) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905641074869) (lf 17248698450) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1286173) (lf 3441021) (lf 1286173) (lf 1286173)) (node (lf 4094124085) (lf 5829873772398985314328) (lf 4094124085) (lf 4094124085)) (node (lf 67626072694811) (lf 9298239987019668127816) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243630651) (lf 747674506507747340) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 125906229502117) (lf 783712101566103580) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445588753034933305504) (lf 7379481341585722294300) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778329) (lf 738678858970333196) (lf 778329) (lf 778329)) (node (lf 3383707) (lf 7748542316153569624078) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 1106053) (lf 3178765) (lf 738672804676943892) (lf 1106053)) (node (lf 1026919682362613892) (lf 900805692213190684) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1614019) (lf 6863008536317934354460) (lf 1614019) (lf 1614019)) (node (lf 1056857) (lf 9395511308) (lf 1056857) (lf 1056857))) (node (node (lf 112710479126669) (lf 3457325) (lf 9224110711864247484442) (lf 112710479126669)) (node (lf 11879686285) (lf 963865983540813870) (lf 11879686285) (lf 11879686285)) (node (lf 14027432133) (lf 8855364983772758523934) (lf 14027432133) (lf 14027432133)) (node (lf 9150666052578913616040) (lf 738675009941438490) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1243039680132513813) (lf 3408225) (lf 9224317884044176670758) (lf 1243039680132513813)) (node (lf 134702859460773) (lf 1117012562409111587) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206597) (lf 9150485876150976970798) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618382004) (lf 16510099574) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 51129237069837) (lf 3383707) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094074909) (lf 7526974227183351070744) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439179) (lf 9372062994310682837068) (lf 121510733439179) (lf 121510733439179)) (node (lf 13946306040904549089338) (lf 6051207673089068548108) (lf 13946306040904549089338) (lf 13946306040904549089338)))) (node (node (node (lf 11208417415) (lf 3326229) (lf 882796790993436692) (lf 11208417415)) (node (lf 1035927981531660455) (lf 756691601501478942) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8412670170696942895236) (lf 7896125283639350624284) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1712289) (lf 1157507577135939598) (lf 1712289) (lf 1712289))) (node (node (lf 25840603766799) (lf 3350935) (lf 134150754304026) (lf 25840603766799)) (node (lf 11142112670088899641358) (lf 963870381587218467) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 999913480378728590) (lf 8043564134837543878696) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 138554572898476) (lf 747687700647411745) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 118209782145159) (lf 3162479) (lf 127556905664586) (lf 118209782145159)) (node (lf 16577388711) (lf 7379382255796850196496) (lf 16577388711) (lf 16577388711)) (node (lf 135804250415315) (lf 9372080992216517935150) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204444672231) (lf 1157562558757945448) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 17044242358287) (lf 900799095143686160) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341807) (lf 7379517368183718068248) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956382669815962) (lf 9372081014206750490710) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 9224254819355742208012) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 110511187370117) (lf 3277083) (lf 1098989367538040852) (lf 110511187370117)) (node (lf 97318121824421) (lf 981891931754414110) (lf 97318121824421) (lf 97318121824421)) (node (lf 1044953874766045380) (lf 6862963501421172195358) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1876165) (lf 1125988427059118094) (lf 1876165) (lf 1876165))) (node (node (lf 113811198697607) (lf 3424585) (lf 7748380198661611896868) (lf 113811198697607)) (node (lf 7583703081) (lf 1144016568389681187) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 7600959370658021179432) (lf 14027448465) (lf 14027448465)) (node (lf 16175145137) (lf 1157532867514368038) (lf 16175145137) (lf 16175145137))) (node (node (lf 828750302635278472) (lf 3309941) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416639157) (lf 9371657637358869921808) (lf 12416639157) (lf 12416639157)) (node (lf 5973401625) (lf 8855401025763917086774) (lf 5973401625) (lf 5973401625)) (node (lf 9372058511608756486326) (lf 9002704737087451774984) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8191075032088930599054) (lf 711652308504789016) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819226783) (lf 9372080980121890029592) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 1157503178686709768) (lf 16980353237) (lf 16980353237)) (node (lf 1153061708849987774) (lf 1125977980355641358) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 5033287691) (lf 3260709) (lf 91269531746326) (lf 5033287691)) (node (lf 8560081976655523119240) (lf 1080956277062393896) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 113263389532354) (lf 8043600158137004769310) (lf 113263389532354) (lf 113263389532354)) (node (lf 1621361843598065704) (lf 141303753916436) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 82209907429036952849072136) (lf 3162451) (lf 9224471005331995918372) (lf 82209907429036952849072136)) (node (lf 12483739828) (lf 1117005965339246659) (lf 12483739828) (lf 12483739828)) (node (lf 1089988771796639938) (lf 9371729710346070769708) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 68727329169461) (lf 1157552660737228868) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10404368998033204142090) (lf 3162491) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 16845873339) (lf 7600959357463881646096) (lf 16845873339) (lf 16845873339)) (node (lf 14564270233) (lf 9371927876426256826426) (lf 14564270233) (lf 14564270233)) (node (lf 9445854497302812360920) (lf 9224479997138087886856) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 29140078370853) (lf 1080947480969371672) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105535) (lf 9371657643955939688476) (lf 2105535) (lf 2105535)) (node (lf 14967070935) (lf 1157559253780561928) (lf 14967070935) (lf 14967070935)) (node (lf 3260675) (lf 9224110705267177717774) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 9463472261) (lf 3211535) (lf 747682203089190932) (lf 9463472261)) (node (lf 1324083581899038754) (lf 927827290380328988) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 46734412161093) (lf 8043600157037493141532) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827033) (lf 909815644810723340) (lf 1827033) (lf 1827033))) (node (node (lf 112711552835717) (lf 3408175) (lf 9002758790178584969242) (lf 112711552835717)) (node (lf 1417381) (lf 1080959575597277230) (lf 1417381) (lf 1417381)) (node (lf 121509793800333) (lf 9371900839435329765406) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980517093) (lf 17248239642) (lf 16980517093) (lf 16980517093))) (node (node (lf 47832447000599) (lf 3514795) (lf 127556503011396) (lf 47832447000599)) (node (lf 11437260579666835849238) (lf 1144034165206794330) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1098997070630109380) (lf 8855364992568851546158) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2023543) (lf 945866983227408458) (lf 2023543) (lf 2023543))) (node (node (lf 85837127537679366701088780) (lf 119859854393379) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389107741) (lf 7822131139562495524888) (lf 8389107741) (lf 8389107741)) (node (lf 122610245066955) (lf 9371927887421373104206) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105067032763) (lf 6125012663782550487052) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 40133852274697) (lf 3277079) (lf 1107976775717404692) (lf 40133852274697)) (node (lf 1384489) (lf 819741997224189982) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 8043735265026314502172) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892581) (lf 738668412871671822) (lf 1892581) (lf 1892581))) (node (node (lf 43433863667727) (lf 3473729) (lf 8560235090792355086362) (lf 43433863667727)) (node (lf 11745419407) (lf 1116992771199623222) (lf 11745419407) (lf 11745419407)) (node (lf 5436465229) (lf 9371729708147047514152) (lf 5436465229) (lf 5436465229)) (node (lf 8523751503) (lf 882795697723179044) (lf 8523751503) (lf 8523751503))) (node (node (lf 963870386017198214) (lf 3285391) (lf 127557442535506) (lf 963870386017198214)) (node (lf 9076653869361651826838) (lf 6420169578360718196752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 9371864822732938641460) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775308983) (lf 1157562559697469558) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 52228882915343) (lf 954842291477176336) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228309023) (lf 7527172385566955733016) (lf 4228309023) (lf 4228309023)) (node (lf 6241869853) (lf 9298276037806919712880) (lf 6241869853) (lf 6241869853)) (node (lf 16980598973) (lf 134149814779916) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 110512261177481) (lf 3391773) (lf 6051225692985136201750) (lf 110512261177481)) (node (lf 128104984289447) (lf 1116979577060089886) (lf 128104984289447) (lf 128104984289447)) (node (lf 1044953874766045320) (lf 6862972508620426952734) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 15369543845) (lf 141297579147284) (lf 15369543845) (lf 15369543845))) (node (node (lf 927837190414786694) (lf 3162443) (lf 107763145932836) (lf 927837190414786694)) (node (lf 11879702673) (lf 1117002666804314179) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 9371846801737359360040) (lf 16174948553) (lf 16174948553)) (node (lf 16443662547) (lf 1044926383820439590) (lf 16443662547) (lf 16443662547))) (node (node (lf 972878685320454280) (lf 3228023) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12416622761) (lf 8043537100045640073232) (lf 12416622761) (lf 12416622761)) (node (lf 8120901705) (lf 9372062982216054931510) (lf 8120901705) (lf 8120901705)) (node (lf 66528306077785) (lf 9076536749378697986056) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1318945) (lf 810731500307120152) (lf 1318945) (lf 1318945)) (node (lf 516153) (lf 6641539521041959993372) (lf 516153) (lf 516153)) (node (lf 16980353181) (lf 725164211529007112) (lf 16980353181) (lf 16980353181)) (node (lf 1056889) (lf 6125012664882062114830) (lf 1056889) (lf 1056889)))) (node (node (node (lf 24740957921293) (lf 3211559) (lf 111060741341206) (lf 24740957921293)) (node (lf 12550791341) (lf 918828887084392492) (lf 12550791341) (lf 12550791341)) (node (lf 42336231399437) (lf 7822257243650597011486) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608430249) (lf 738672810918182934) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 97316510998665) (lf 3293523) (lf 7748515307749944885286) (lf 97316510998665)) (node (lf 16241868982) (lf 1117009263874179107) (lf 16241868982) (lf 16241868982)) (node (lf 64327135158341) (lf 9372080991117006307372) (lf 64327135158341) (lf 64327135158341)) (node (lf 1675407238955171892) (lf 13556596769) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 120409073885339) (lf 3244411) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325083) (lf 9150485859658302554128) (lf 12819325083) (lf 12819325083)) (node (lf 67626206978131) (lf 8043708267617806041160) (lf 67626206978131) (lf 67626206978131)) (node (lf 9445854496202495295672) (lf 7231763265011608305676) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1315079681179164706) (lf 1143997876691820568) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 2105533) (lf 8043537106642709839900) (lf 2105533) (lf 2105533)) (node (lf 14967038159) (lf 1157503178955145228) (lf 14967038159) (lf 14967038159)) (node (lf 3326211) (lf 7748515294555805351950) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 13221601413) (lf 3440913) (lf 1044919782924828692) (lf 13221601413)) (node (lf 96218610196615) (lf 981870486713819164) (lf 96218610196615) (lf 96218610196615)) (node (lf 117111747322053) (lf 7600896313666168111132) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810649) (lf 1157552656979132428) (lf 1810649) (lf 1810649))) (node (node (lf 918828891648401540) (lf 3391797) (lf 7453367395972985421850) (lf 918828891648401540)) (node (lf 97318390243469) (lf 981883680853491747) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214671) (lf 9298140884738121613342) (lf 5302214671) (lf 5302214671)) (node (lf 16174915757) (lf 1157540563290570778) (lf 16174915757) (lf 16174915757))) (node (node (lf 1252047979033067543) (lf 3228003) (lf 7748542345840383574084) (lf 1252047979033067543)) (node (lf 12416639127) (lf 1144046255204073539) (lf 12416639127) (lf 12416639127)) (node (lf 48934106587159) (lf 9371900848231422787630) (lf 48934106587159) (lf 48934106587159)) (node (lf 69826975031351) (lf 1044950573076250706) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 103914386186381) (lf 702640711203520528) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091067) (lf 7822176175558769311768) (lf 16980091067) (lf 16980091067)) (node (lf 120410684874907) (lf 9372081009808703979598) (lf 120410684874907) (lf 120410684874907)) (node (lf 1144052860663316666) (lf 9224065668171392303116) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 1188989886728962057) (lf 3408153) (lf 945863679390810132) (lf 1188989886728962057)) (node (lf 57727112241161) (lf 900806791724818462) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 9298140883638609985564) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892547) (lf 1157532865903755278) (lf 1892547) (lf 1892547))) (node (node (lf 87420906365063) (lf 3178821) (lf 9003056027753991962650) (lf 87420906365063)) (node (lf 3288719405) (lf 1144021519950659638) (lf 3288719405) (lf 3288719405)) (node (lf 7583965261) (lf 7896026211044618059816) (lf 7583965261) (lf 7583965261)) (node (lf 8523472943) (lf 1157552658589745188) (lf 8523472943) (lf 8523472943))) (node (node (lf 31337759301641) (lf 3408241) (lf 134155988795496) (lf 31337759301641)) (node (lf 3825655833) (lf 6198817656675055681552) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571222) (lf 9372062981116543303732) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310323383) (lf 8559928836122088685576) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 86440483642843358226989070) (lf 981863889644314640) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8523341855) (lf 8043681219631762702360) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 88519813898248) (lf 8389369933) (lf 8389369933)) (node (lf 8523833463) (lf 9002956940865608237068) (lf 8523833463) (lf 8523833463)))) (node (node (node (lf 7379454313395251101828) (lf 3359007) (lf 9002704744784033169430) (lf 7379454313395251101828)) (node (lf 97318121808009) (lf 900812289283219496) (lf 97318121808009) (lf 97318121808009)) (node (lf 50032947060747) (lf 8855220868584682405918) (lf 50032947060747) (lf 50032947060747)) (node (lf 135255501365414) (lf 141298384551956) (lf 135255501365414) (lf 135255501365414))) (node (node (lf 9346855575561) (lf 3342667) (lf 134151425392676) (lf 9346855575561)) (node (lf 16174686381) (lf 1144026463994478627) (lf 16174686381) (lf 16174686381)) (node (lf 1522263958689046594) (lf 8043744278822639026216) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 2023667) (lf 1125991177113255974) (lf 2023667) (lf 2023667))) (node (node (lf 50029859676187) (lf 3342711) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622825) (lf 8855220860888101011472) (lf 16711622825) (lf 16711622825)) (node (lf 14564384981) (lf 9150485882748046737466) (lf 14564384981) (lf 14564384981)) (node (lf 113643749955257345633878072) (lf 111059801817096) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270353) (lf 927825091356811288) (lf 270353) (lf 270353)) (node (lf 466993) (lf 7526983236581629083676) (lf 466993) (lf 466993)) (node (lf 8523604059) (lf 1157532865501102088) (lf 8523604059) (lf 8523604059)) (node (lf 2105593) (lf 8559982882616152113166) (lf 2105593) (lf 2105593)))) (node (node (node (lf 9887652997286160605194) (lf 3326247) (lf 137449020801046) (lf 9887652997286160605194)) (node (lf 1523884) (lf 981879282806915107) (lf 1523884) (lf 1523884)) (node (lf 12249052440094493409292) (lf 9150422816960100646942) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136905372803241) (lf 17248206870) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7674638256168252833928) (lf 3539285) (lf 115459861659686) (lf 7674638256168252833928)) (node (lf 11363716799950966136868) (lf 981902372551442467) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 102762089264516544363790356) (lf 7600878309163263246382) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104933028053) (lf 14093533217) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 981886983952629915) (lf 3375485) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16845856923) (lf 9372026932528314974224) (lf 16845856923) (lf 16845856923)) (node (lf 67626341195803) (lf 9371873840927309676616) (lf 67626341195803) (lf 67626341195803)) (node (lf 69827377979451) (lf 8559928838321111941132) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 125905692598437) (lf 878288799225069596) (lf 125905692598437) (lf 125905692598437)) (node (lf 1450145) (lf 8043555121041219354652) (lf 1450145) (lf 1450145)) (node (lf 14966972575) (lf 1157507577001721868) (lf 14966972575) (lf 14966972575)) (node (lf 3482023) (lf 134149948997646) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 10134560903) (lf 3178773) (lf 747687700647411732) (lf 10134560903)) (node (lf 100617059360903) (lf 1116978477548462108) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747289221) (lf 9150422815860589019164) (lf 117111747289221) (lf 117111747289221)) (node (lf 1777873) (lf 1157562552583929868) (lf 1777873) (lf 1777873))) (node (node (lf 1171471) (lf 3473719) (lf 9224254827052323602458) (lf 1171471)) (node (lf 11611185293) (lf 1135006070465789987) (lf 11611185293) (lf 11611185293)) (node (lf 122609439694991) (lf 9372080983420424912926) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980222125) (lf 1107974029354909722) (lf 16980222125) (lf 16980222125))) (node (node (lf 118208171548823) (lf 3178857) (lf 9224317900536851087428) (lf 118208171548823)) (node (lf 12819292327) (lf 1144050653250650179) (lf 12819292327) (lf 12819292327)) (node (lf 65426781003799) (lf 9371927869829187059758) (lf 65426781003799) (lf 65426781003799)) (node (lf 1684415537855774774) (lf 1126015366369067090) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 990895282853224602) (lf 774698305241579536) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12684992669) (lf 7822194189957278826520) (lf 12684992669) (lf 12684992669)) (node (lf 8191345281055680184474) (lf 9372081013107238862932) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084797) (lf 7748380185467472363532) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 84122371432581) (lf 3522841) (lf 15570108436) (lf 84122371432581)) (node (lf 89464347826477860678582308) (lf 963857187447529502) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 119310502109321) (lf 6862945487022662680606) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443580645) (lf 945844441963970574) (lf 16443580645) (lf 16443580645))) (node (node (lf 113810124972175) (lf 3293509) (lf 9224470999834437779482) (lf 113810124972175)) (node (lf 3288703017) (lf 981886979388497978) (lf 3288703017) (lf 3288703017)) (node (lf 7583965201) (lf 7379535391378320605224) (lf 7583965201) (lf 7583965201)) (node (lf 1648386739964330030) (lf 1157560355171254308) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 84628054252200188107194376) (lf 3506545) (lf 137455463252086) (lf 84628054252200188107194376)) (node (lf 8120639541) (lf 7526983229984559317008) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 9150485880549023481910) (lf 1777753) (lf 1777753)) (node (lf 9372063017957968363702) (lf 1044909887320129544) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 87421577519247) (lf 1143993478645571600) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325179) (lf 9371873814539030609944) (lf 17114325179) (lf 17114325179)) (node (lf 14832853197) (lf 137449759055994) (lf 14832853197) (lf 14832853197)) (node (lf 1153061709118619870) (lf 9529622542) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 1006739467) (lf 3522847) (lf 7748371183765775745046) (lf 1006739467)) (node (lf 128104447385737) (lf 954855485616750627) (lf 128104447385737) (lf 128104447385737)) (node (lf 99740291233316286277107722) (lf 7822230222052832739358) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129453998121) (lf 111061479538708) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 44531361882121) (lf 3457357) (lf 9076707901557701165092) (lf 44531361882121)) (node (lf 12550856885) (lf 963883575726948419) (lf 12550856885) (lf 12550856885)) (node (lf 133605092925651) (lf 9298239969427482083368) (lf 133605092925651) (lf 133605092925651)) (node (lf 2007157) (lf 13154394180) (lf 2007157) (lf 2007157))) (node (node (lf 50029859659787) (lf 3449251) (lf 50029859659787) (lf 50029859659787)) (node (lf 1414164371881811994) (lf 7379517363785671557136) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14564368585) (lf 8043735281518988918842) (lf 14564368585) (lf 14564368585)) (node (lf 136905641238745) (lf 9076707886164538376200) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1319057) (lf 963853888912646168) (lf 1319057) (lf 1319057)) (node (lf 1564861) (lf 8043492070646436053020) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 945844441561317384) (lf 6376054815) (lf 6376054815)) (node (lf 3195139) (lf 7453223274187839537166) (lf 3195139) (lf 3195139)))) (node (node (node (lf 86321394720901) (lf 3506473) (lf 7453223280784909303834) (lf 86321394720901)) (node (lf 1351112876781576228) (lf 918829986596020270) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 13758980293) (lf 8043681222930297585694) (lf 13758980293) (lf 13758980293)) (node (lf 9150666052579048063144) (lf 1157560354231730198) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 46732801187861) (lf 3211609) (lf 7748542329347709157414) (lf 46732801187861)) (node (lf 12685058213) (lf 1144031961552699427) (lf 12685058213) (lf 12685058213)) (node (lf 134704738771155) (lf 7600896323561772761134) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664330421) (lf 15570575464) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15944730714125) (lf 3473789) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124077) (lf 6198808653873847435288) (lf 4094124077) (lf 4094124077)) (node (lf 67626072629275) (lf 9372026963314640552008) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827243499579) (lf 9395404812) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 125905692565637) (lf 810733699330375708) (lf 125905692565637) (lf 125905692565637)) (node (lf 1597507) (lf 7600842270470639566876) (lf 1597507) (lf 1597507)) (node (lf 778321) (lf 1157515273583230988) (lf 778321) (lf 778321)) (node (lf 3178761) (lf 8560199055398266290190) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p37387 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10523f0c2110d1221bc43987e10fd225ac4a987870e3e15b428a84ea85471f4c3eb8d4f1a82153c3ec8d4d09761f5435086a31c3235443e483f907ce1b8c1c4833f1e461d5c33e865312b6257476987f30fea25e449c87ab0d8616ec15182c9182233f45b18091056602e48bc4f1d8fa62adc78e866f24b31b7431d4f1d8fa62adc3ec87d50d42496470c87d71a9e354479186e31e3a34aa92cc7d70faa189431086cf0e0618ec20b866f088d38663e987d71a9e1f646a687d50c4a188432c865b1a82386492c86450d9e1a84381925d882e111a92cce190fa61f646a687d71a9e196c6a0865d197a196455b83f507de1b741758f1d0c920c2278ec7d90faa0fe41fa86a303e609b401e80489c331f4c3ec8d4d0fae353c32d8d410faa496478e86a30d42497424884170faa1f4c6a887d71a9e35143708e18a4bb1f4c3ec8d4d0fae353c32e8cbd07ea0fbc92e925b83e60c2278ed2590fa61f5c6a787d51aa2188430d86470a1235143708f1d24b63ba241fc7fb107d49763e987d71a9e1f546a88d2b0dc63c74310861b0a123ba46a2925b89e2399292cc7d30fb235343eb8d4f0cb6350432c86250c42111c3ec87d50c8a1a843e98d4d0fae353c32d8d41082e495e3688702809301240064e679cce1d2c73152558c5a22dc929c969122549463ec87d51d3b19243514e198fa60fbc30d83fb0346304470c8e6502fe3a74310917924922ea407d8d450a1a0dcc927c6dd05dd492631083fb07ea052c00f814ea2f31f4c55b861b07f60fd41f79249001a39940d18c1122f20c24923524d8c360fec1f781a2a497068c60852499d3a38643e9861b07de0fec0d08c1102fe3992923c37305cd45e63e9862107f60fd48bc80111a8a053c07d8ba8a48b1b6c1bb82eea487100c033845ca2d31934476c6d122d11f9e00288ed125e1f9a920c37702e548fe3128621002e003c22847ff92d21ffa91ed18b042548ee03f81a2a4730bcc0f852378fb21f5435052358cee1dba919c2d303e6098a5fcd23307060dfc5fc523397e60e3461052238992488a918c613095148be1f38613039548b60ed819ea457182c3de8985120948a60ed839507720ff2913c3c1042a483a90ad2150b3d4896366863aa447105c2245217880e130c2f4921f242e18a4231855f085138167018e0507f9488620b85c50925487e2de85bf0851394e7298e5107f9487623184a2a43722ac1ee521985da1b74368850ca42f130c251521589ca139c36c85a2a427098c1368653045948462038426a3cf07cc13647458e82479c39f86d50a691d063a086350e89483e197920d8dae0bb2905c7fb122148263fa895ca40f25ec442520583b6173404881a091e725ec479490d8ff224343055203871a48062db828308ee2224470c90f11c126164c38984905725b441551ffa1ca15ec87051fd92f6225a8fdc5650ed923ae475884592a22112761c641084d37fe33d876e9bfb37fc6fe83fc9d833b0476183fca3f307748f5862107f947de369863aa3eb194c31d51f38c7a18ea8f8c39905a60ff20a3c1dd028d07160ec81c4a3df105c2284e579caa395c1fe51ed83ba159c0a651eb83ba05328f4c1d9077a0712407c80f12da23428f3c6370caa00a400651e591a623aa8f1c849120625ca8f0d14911a1477e4a88810a3bb1024235451d8a3a145c30551db930e22828ecc37504f1475e4bd884ea3ab0f7449d893d115d474e47591d192a225ba8e7c28d01254736326863aa3971b5c31d48f9930e23e28e4c6d70e85471e4c388e4a38b462c1074915922a18b28e1c873105f24bc4174cc58c4a0fec1fc808901e5330e3ec87d7198a32fc32d8cc2a383007406651bfa2e621b28dec7e31089368e3ec87d71b451fc63f888c0a3771fc443b4843834e05ac05a8843237325b440751b784261fa443951b58fce00128d5c0130019352e3ec87d70cbe19846a54da38cbe19846d148d392a2234a3c9c7d50fa646ac36d8792a36710548d8c8b70fba1f6e3ed8004a35f14346a251ab8faa1f4c8d58631230546b63f8886aa357468c30d8613230a167c8d4c409234f1b6c31d51a58db6460a8d1c7d50fa618d48c151a1880a13628cfd16311cd45660309158a3231f643ea9190a2b700148ad81f0903f25a440f519d80c205fc0b4518783c6461a8cdc01f001923be48188ee923324643165199880a1b9c8cbc62d09b2246648c9195925e23b28c9c26f0d45464614786a2a31f1f643ea84630d4146361598278a31718b4437896d1229462623f86a0a30f0a9410951858faa1f4c36c918386ea1e528c0c235042145fe00b800ca2fb03f4732517b8c5e1f643eb86250c42112434351798c42186c00c8512a2ef05fc0835175923218b28b9c96910c1201e4b488068fc725443f15171807603d28b7c0eb003a033a8b6c7171a4945ae38a8d94a2d31f5c3ea83030e0945968b2846091ab240c46a47e588be234c3f291678fc600128b2d15311a5233e467916392d222da8aad15510dd4586316891b0fd71fb43f58004a2bf008c006515d800a456e43089690fb545660bf807ca2af007400651558fc21f7e3ef8004a2a71f948a8c9170c59453e3eb87d519e634443718d129b17363c3588d8aa29b1cf41948534a297254448b514992da21ba8a3c1e3042545163eb87d50fa61d0439e82df0c5e1c128a1c6550e7d) (ReplayFast.packedGroup 6 0x2ea2788d1791dc1333e3ec87d3199e196c7884ccf8fb21f4c6678d7ea4cf1f643ea863d0d45499631283fb07f202ec07952638c16498641c895f1211497e3fb88188237188430983fb07ea0f9c08d91eb003a073292bc857037549464c38856a49704fc3d08194a35f25b44a6517d8c9a1c128bccddb085e3c0278ec0f716ed3c463308ce09dd319341034ccf8cba333a75fc7d50fa61f5c6da87d91b66189431084511b06196c0178de29d771f5c3ea87d31b6a1c546d34eb7817202ec6cecd270d66365a6ccc3f907ea0fbc1f38021004e47e26c3c7d90fae1a143e98db1178a33846bf86610066378a6c2c7d90fae189431083f907ea098c22486530cf935b6371917c912f1d5c44b897b12b534de22084249a5f105443581ee99eb1f643eb865304aa19fa673c04100861a1264ec7fb1039323e368863a98c7008c07a4c4d8c4a188401e844e988b1e541bc879295af495420a42a3922618b20fecb47189a0bc43ea87d90d4e09ec3e98ad715b21f5c6c38d891b0a189431081fd0dc2311491b863d0c8e0a8c32d84471ad90a8e75b82a31dcd31163ea87d9051e1a9a0fecc4d0faa1f6435387d315ae2b643eb8d871b0a31140fe86a0989b1f543ec86a70fa62b5c56c87d71b0e36246c28d2f168e1b8c1478c458faa1f64353827b1d7648dc31e86471e463ba432d865d082221ac0f64b478fb21f5432286a08f43213c4bd88368e1b1fdc49d46f587ea0fbc343c6df06111a16343862f0d09161608481e9021602fc19b87d90fae1f543e987c90c360fec1f785850dbe1bd464f8c9b193a196c55b875717ce25740d187f512721b0c16182c9189a02145a346f58b0a042430983fb07ce07243d0870d0dea2d4e1b982ee96071d5c21b8961119324f4464470d8fae1f5432286d10e091c1e38686310e0d1e863eb87d50da219143814585821207a408580bf021e184c1fd83e70b0a2c0c3d081cc960710ac3ec87d70faa1f4c1fa83ef193e326c64e8c8f0cb61b8407e8de71e46318c31e868704be0c223d0c10903d2043c58183f507de1e841848b53001a00746ed4b038fa61884309840b0a6a2c0a5a9c1fb24a11e860f481090216043c05f858516a60cdc3eb87d30f42367407e8d368f4310ac08487d30f921884309865b188a1e8436189390fea231c4ae84370eaa13d4387853b1b3131163ec87d71e4618f433e8b798c6a0baa5a9c7d90fae1f543e9861b07f60fd41f78b191b6636c46cd86e101fa03ec6f38d351876007418481a3002a003205fc7d90fa6184c1fd83e7097612f42588c9b16ee364c05f81cc8b0b188430d8513080e143419b87d90fa6189430983fb07f20f9c2c28b53039a326c16382c9188a2d1c07a80f3001e2d7601c800c96a7188430d8513080e1f643e9862507f60fe45a98c9b057a0b2462c8b47017200348bf801301ed2d4e310861b0a2610343ec87d70fa63b4c21b88c90fee25845a98db1057a0b2469280bd16f12d4e31086130fb21f4c3e487570eaa1c3c3d0853b1b491e863ea87d3057a0b0c16382c90f421b8c5bd80bd1a4d1e863e983f507de1e8405e8b5d16a6496c5a847a18fa60fd41f78cf519ce496c6574585881a184c1fd83e70f4216140e647a18fb21f5c3e987c91936327432d84370d861e7e463895f1271161604f84d5081a0cdc0ea87d90fae1f543e987c90c260fec1f381c902a23b4c21b88c3118e23243fe87f50fee240440b893912c2039c3618b771b6636c46d28ebf017e1d5c26e879f0f42364c6d585d50b093b4e20387d90fa60fe41fa86591e22196c3308ed319c13c4632c84070fb21f5c3e983f907ea36c432f8ce31da73b1c012800d0032004c1364ec787f20fd4132826b0022455a75fc09f066e07543ec87d30f92205c45680e707ba2ddc1d680bd1a45386670c84369d5b1f643eb81fd03e61a1a70cc40d0a25353e3fd88809a9b097c1024d45a49200326a0c7d70faa192c92b4d2b851a025a67ec4170a252d8e31083fb07ea053a0f4c7d30fae353c3ea8d510c42186c70c81e90c8e18f43228f230dc2144c6a241e98fa61f5c6a787d90faa188430d86a103d22d8c2a5854f1a8a350420b850a997b15fc7884c11859212fc3614ba987121eaa5b1c1e90fb21f5435086a30fa6186c1fd83ef16c62ea4608809103452ea670c87d30fae353c3ec8d4d0faa35443e4862107f60fd42dd838f0f562adc4bc83d706860d143f98cbd175224dc0a786c300a212ec6a04b638fa61f5c6a787d51aa2188430d86df0dc246ba55bc38f0b761d5c3d587ed92b61fa64bd897883d31f643ea86a10d4638643e987d71a9e35346a887c90c360fec1f781e9197a0d0c16387e90fda1d5c4ad895d0fe61fd44bc89390d86180c25f87ab16c60e3c044924a8fdb1f4c3eb8d4f156e18841fd83f50a9e154c6a08ba9029e4924023800c8fd31f543e987d71a9e35441fa83ef0dbe1b8c695919106111f8631283fb07f2022407b42a3882a23048d681f083d31f643ea86a108da1a8c13d8e190fa62acc55b8ab50fae08bc15186cf0e061c1431d84ed0a060bc40f982ef06b61fa4329865103d20fe41fa83ef07ce3ab475f91850fc23b020f4c1e910c221a43ee87ed10da22fc20a82111d8d1fa675b8ee70fd207a2435c8690fe3240c45f42a38fa63c743ec87d50d460fd41f782a324b634aa3f4c86b0fe2)) (q (ReplayFast.packedGroup 6 0x385c0bf81b6a4af1f643e98b19058a33848f5c04500190cfe3ec87d3009a01445bb82c519c1036e4558859106e1f543e987d91b660e3c0e980b70fae36c43e4862507f60fe419f9257178a49e42fe85450a9e36946bf9271023e048c64d81e9075e0f740de809f01e62ddc06d87d90fa618841fa83d1058a036467081bd00a2326c08f91ea81b71f4c3ec87d71b6249e42a78d7f0a8a36942fe883724ae2f1419f88ab10b21f546d9838f03a602dc3e48df7023e048c64d81e9075e0f740de82c501b633840288dc2a50f012c0268ccea4f31f4c3eb87d91b620cfc3ea8db30dc61f244ad8757106e495c5e2862107f60fd40a7927524ef011c0228ccea4eb492493a5257867e074c2a980f90275492e0ea85bb01f245e2733ce671cc936163eb87d30caa0c9c36b873e90fb24f443e4d6d83aa492a691c7d70faa140c367870292b30f7409e88ad033f257c41c40c58faa1f4c3ec8db30fae36c4310861b07ea0fbc06240b7816e1f4c3ec8b19001a005c00a9277178a1f546d987d71b62188430d83f507de03148b483f907ea003c00b819f04da18fc6c2419f802e003c93b86250c42067a450c8ad07b90be66f381351cc9067e2248d86818b144c1848d9b1ada34d205bc7d30fb249dc5e280c505f2008c73b87d30fb2031493b8bc505f202dc64d80bb1b26178c05c8d230766007401292810cb2008c04f87d71b620d142a981d500d61f546d987c90c360fec1f7927f02161c3c0f4875512b2256c3fe87f310ae213c0dd8151033e30ec2dd815522f235ac07c87f785be34d217cc7d30fae1f646d883450aa61f24312861307f60fe41f380f5003e008401d8039039a333c3428c9b1cf6390c93f81b3034e1c3c74c875512b21ff445087d50fa61f646d983731ad60e0c1af40c58fa61f641fc83e716ee0be4062802b003a007c010803d1afe12f43fb865924ae0acc69152578fa61f6430983e707f6073464d87d71b6249dc5e283450aa6075403587c90576029c0748e27102e49fc3fa870f12ba1d523fbc7d30fb22ddc17c80c5007a35fc25e802100560fe41fa826503ca1f4c3ec9277178a075403587d51b660a34676838d058209f4074888512f62052062c7d30fb22ddc93b8bc5018a05b66bf802f1bb5031617c816d0fa61f645bb87d71b6249dc5e283450aa607543ea8db30f92186c1fd83f507de313432c9279013e008c01280c51b2612cc9448d230186326c2f187f707a20b0467692331a6a1b8c07c8757187625640cf87fd02a2495a3fbc7d30fae1f646d89277178a0d142a981d500d61f241fa83e701ca205c3fb87f5075e4a1a944c7d30fae1f646d89277178a0d142a981d500d61f241fa83e70576039440b87f70fea0eb4943c95d03d21d54387832e818b49e4012809f05f2313432c87d30fb249dc5e28b7702da1f5c6d883450aa6075403587d51b661f2431080c5018e326c69183b305761fdc07280e30bfe12e409a81fd037a488c42b8d9b0ffa1b844ac87568fef1f4c3eb87d91b620d142a981d50faa36cc3e483f5102e20643fa87f712ba22bc3ab83dd0dc60e3469a923319d949e6312923105f21f4c3ec8b771b26225c69180ab1c75225e1fc83e7042e0aca17cc7d30fb22ddc93b8bc503aa01ac670802d058a0be46c384a30fea205c07480e3013e49e2251c2c5005a1f4c3eb87d91b620d142a981d50f921894310883910f6257409e8109089e1964121875504161c3c93f42f98fa61f645bb8ce1058a49dc5e2802d000e1f5c6d883450aa6075403587d51b661f2431286210c36184c1fd83ef07ce007400f802100ba073464d82f901d2205c3fa883912ba04f493f810d02161c3c6d281e90eaa1d4c29a86590dc21b8c2238d9b1a6a105c26e82df012a05ec0cf42f98fa61f643128613096612a46c9416d8fa61f645bb87d71b6249dc5e283450aa607543e486250c42184c0b682f9097212cc25e81fd1b2635fc9438ce1005a04fc6e5883d003a007c01087f90946392c4b1848124fe225c22352878c4a1884309803d08921204250416d8fa61f5c3ec8db124ee2f141a2855303aa1f241fc83f505760b141608d2319c233b410b816d027e372c41e801f0ff2392c4b1828d24fe099444bc70f0cb21d5217cc7d30fb22ddc00387d71b6249dc5e283450aa601ac3ea8db30c42186c1fc83f5250a00ac017802d1afe33846268659250e098c0b68ced012e0be436f86e119fa366a17cc7d50fa61f646d9838d03ca1f5c6d89277178a0d142a9806b0f921d5c4ad87f3110a09f20b6c02b07ea0fe43e987d9005a3384943826303ca00bc6bf8c4d0cb21f5c6d883450aa61f546d987c902da48cc69a86e3112e0be2943c7d90fa6184c1fd83e7004a009c10b8e23039a348c0538c9a82db1f543e987d91b66186c1fd83f507de0e3c1c48383187634d46b5819f246605b401282171936388c0538d22a50b075409f80e9250720e44af8816a503189431083f907ea09ac2278d86a4ff1f643e986210c260fd41f3853b065e49f66d2810f03d149ee2bf8daaa4f31f4c3ec862507f20fec07a8b770c42184c25984bd0972364c6bf81fd094612042245277a49249cc93ac7d90fa62c640064899930e2262939c62107f60fd4007814ea4e30fec1fa8621029549be4b1926d921e20f2935c025001949a609191eaa2f30e3c0ca4ba98dc6) (q (ReplayFast.packedGroup 6 0x196427d8d7f081a114206ec7d30fb20fe41f383ef07ea036c08491f9178a18941fd80b701ee2ddc062811b1b56165c58c86210c260484006816d094600b46708c4d0cde14d406e8da5021a326a251c7d30fb218941fc83fb016e03dc5bb86211b8601c491181fc82db1f4c3ec83f907ce0fbc1fa810923f22f1431283fb016e03dc0b68b76824313b43e987d907f20f9c1f783f501b604248fc8bc50c4a0fec05b80f716ee031408d8dab0b2e2c5c0908d7f005e370c6f0807109b207f447384a30fba375c45b84148243188430d841d0a15046e2b680c502fa05e41b980c481bb184c08483e707f607343ec87d70fa6188408d8025178a14d439e927e818b036c08480b70fb21f543e9861307f60f9c0e48c9b018a36ac0ab85d91bf61e4c5e2810b03d2037407c8d3502423a9416f879682431f543e987d91b661de416f8d6a81bb1f4c3eb87d91b620d142a987d51b660e3c2dd81d3016e1f2431283fb07f2064442787f3106e241c09f860b0056037c78e40c581b604243e987d90c420fec1fa8687018a1f4c3ec83e70c26036c08483fb0392326c3ea86210c3604340858da503d203740908d9b09ba168429b87330f2903763e987d9018a03746cd812181f6393a062c7d30fb22c6406281208f27036c08492708deb0374343c14b17890486090800c81bb1f4c3ec83e70c26036c08483fb0392326c3ea8db30fae36c43e486210c36154c1a2810d021636940f484dd0a6e1684387877101ba1b8c3fb40dd871e16ec3d387ed0ea503163e987d907ce184c06d810907f6072464d81551ad606a43ea87d70c420fd434386f51b36052c06e8bc50026042c06281e905be1c1a37ac7d30fb20f9c309810907f6072464d86210c360fd40a58bc5021a369426e83750b411a1e06d81090fb21f4c310861b07f60fd4008801902962f140868da501ba366c0dbc4dd0a1503763e987d70fb236c41fd83f501b60424310814b178a0d1431283f9016e03dc5bb87d51b660e3c0e987c90a8a06dc3f98df31b9622ac06e83dc89471f643e980130832107c6bf8d9b036e1e4a090c7d30fb20f9c30980db02120fec0e48c9b034e02dc58c83f907ea0fbc251812103fa119c9328b7700e237bc00e802523f2370c1318e1f1789048622987d90fa6118c0908d928947036c0d380b7094637bc0bf8e22894704243ec87d316320fe41fa83ef07ce007401291f9178a4a04086810b24fe190c6d281e90ca21ccc31d41218fa61f641f3861301b604241fd81c9193606ac0d380b70c4a0fe41fa83ef024225dc4be87fd0fea2394343801d004a03dc8fc826316ee2f1467084a31b0d1a1e3e987d9016e18941fd83f901e62ddc259849a82431f543e987d90de9036e3ea87d30fb236cc1c785bb0fae36c43e483f507de036c3f9897902422ea43d586871a691bd66d9838f0b761f5c6d887c917521eac37a8d3482431f543ec86490d421f643e987d51b661f5c6d8838f01b61fcc4bc85bb0f921eac3708d9b0dbe0484310861b19f911ce3ec87d3163201c45bb803b0019048606d87f312f21f543e987d91b660e3c2dd87d71b621f2409084731b350cfe32784268243048400887d30fb22c6419f8e17110a34d407c8d451789385e09080110fb21f4c58c87d71b62333c342919b1cf5221609081e501b61fcc44287d30fb207cc125825f19da385c3ec87d316323b1a70bc7d50fa61f646d9838f016e18941fd83f901e62ddc03782c104f90cfe09087d30fb21f5c6d891eb0dbe0cfc12f87d70fa6188430d8e4b0a1a399c29783290e810cfe3ec87d7199e1a1473140d58fb21f4c06a806f19da00440f9805724920172090c0db0fe61f4c3ec91eb0dbe0cfc70b87d30fb2036c3f985450242366a19fc7d90fa615146cd862507f20fec05b80f716ee236c3ea8db30b76188430d833f0a26103420b81fd00e212e423b51eb8fb21f4c06d87f312f245a63ea8db3071e16ec3e487aa9c3f00b4670433f8fa61f641fd83f50c42053c5e280f91a6a18941fc80b701ee2ddc6bf8d87067e07cc0378cec9c2f35fc3c9c7d30fb218941fc83fb016e03dc5bb862107ea053c6e5802f178915163e987d912f21f546d9838f0b761f5c6d887c908e71b843d541b78fb21f4c31083fb07ea03ec0db433f8fa61f6431283f907f602dc07b8b770c420fd46e1802f036f053c5e241218fa61f6431283f907f602dc07b8b7701b61fcc46d884f0faa36cc1c785bb03a6186c3098121081a105c0fe80710972064c23981510f26114c70f85a324f50486310861b22d2144a06dc7d50fa61f646d9838f03a602dc3eb8db10f921894310861b07f60fe441b895b01b634d40908bc50aa60d1409e813b005603ec07b8d9b16ee00b40178ce11afe0cfc0f281f319da01bc2a28451036e144a2a2c2c1081a105c0fe84b924010cfe3e483f907ea0fbc184826d036f1b7c32c8756824318841fd83f502961f4c3eb87d91b6204841a181b719c104863e987d901b634d40908da50fa61f643e4895b0fae36c42a2862107f60fd41f7814f24ea004493b83090dbe1d5a0dbc3fb07ea18840a792490fa61f6458c91ea82431f4c3ec88ab0faa36cc1c781d30fae36c43e4811f0246048464d81e906720ebc1ee87d30fb221640e980b70fae36c4312862107f60fe41fa814f067e495c5bb804b01e64a1c342809f1cc6) (ReplayFast.packedGroup 6 0x13641f7861b07f604740d187d50fa62c8c28d44d98faa1f4c3eb8db5016e13646c1865b1e01136626c87d50fa61f5c6da80b7007a152a26cc7d30faa1a1a08ec7330faa1f4c3eb8db5023a49245e38345187a1b7c05b87c907f6184c1f3802b003e00740e68c9f0a3a360c32d85451cc639ec721840d01f604340d384d91b3e369c74c84dd02e9147631286210a3a111a399c7d30faa0474343c6250c421a1c2278d828d0f1f4c3ea9249178e19bc20687d71b6a0d1436f80b70f920fec31283f90cb61514731802f026a2dec6318e7a8cdf1f543e986250c4211447888d82823b04743e987d50fae36d405b86250c423c0432d84471b05146e007800c89b31f543e986210c36142c26c8d9e823b1f4c3ea8c3d03a61b7c3eb8db5016e1f241fd862107ea10340fe866f1b0612ec32d854f1cc63c64343802b0a8a10dc1e783d706720d0c1a288c31196231c6a88ce5178e261c487895f0096052c42b8963102e2dec0848123023a1d440748da7193e05fc28d81b88d0f02dc3ea87d30fae36d432d8b2307f6189431083f907ea053c6f18bc7005e2dec8bf80f68cdf1f4c3ea8c3d0c4a1884227851d8faa1f4c3eb8db50a3a16161a1834519ca01445e3451d805607f436f87d50fa61f5c6da80b70f9218843098585178e154c28e865d19ca013c5bd82c9097e19bc3a9870f0a66369c3438d89082e367c37ac0fb1cb91a1e0e985b900e203a440e8819116a24f4488883b0c16148409e466f816e12fc16487d50fa61f5c6da855303a625744b1895f121e205c41e80e9027e01c407d8d89082e367a28ec7d50fa61f5c6da8585178e154c01581fd03a61b7c05b87c90c42184c7318f190eae03ec4ae89631b3e257c4878417121220f46c4813d096e16e4084851d0a6a369a2c2c7d50fa61f5c6da80b700a2152e672865d1e01151625d865b0a9e2c0a26cce631dce13c478c44a38d9618fc239c6510c750be6337863a82db16ec8bc816d0f5507f63258d2282371f543e98ebb0236369a0c8c1d5068a154c09d926f0ead05b64c08121921e215208dc10f1cfd037619781bf0565036e322863a817f02fc61c8c2302c22f9a05fc0bf18f6055c6b340d58ff6217a062d1d50d8502fe0ad8155193102de3ec87d30c360fec1f780b7017e068c61d40bf816e1f4c3ec862507f60fe41fa83ef07ce036c08480bf01ee47e45bb8bc5018a07f40388dc3026a37ca062c7d30fae1f646d883f907ce0fbc1fa80db021202fc8fc8bc50c4a0fec05b80f716ee03143ea8db301aa037437086e31b3634d49108d7f1b0e00bc6e1806f24b633b206ec0d50fa61f641fc83e707de0fd406d8109017e47e417c8bc481ab189405b80c50c36124c32387d30fae1f646d883f907ce0fbc1fa80db021202fc8fc8bc5068a154c1fd80f716ee1f546d9838f0b76074c3e486210c261b7c69187ab12f21fcc483895b0ea61c3c29b8da50a3e14847098de101be182a05fc0c501b604243ea87d30fb236cc1c785bb016e1f5c6d887c90c4a188430d8613005603746cd8793178a154c1a280bf0dbe03540fe84930a061eac4bc87f312b61d4c38785371b4a147c77e40d588da2d1c05fc1d30faa1f4c3ec8db30b760e3c01580dd1b36046c05f81930f262f143eb8db10aa60d1409080f91a6a2c64310861b07ea0fbc28983090026193c06a81fd08e6109206ac7d50fa61f646d985bb071e00ac06e8d9b02361e4c5e287d71b62154c1a281210c42186c07c8d3507ea0fbc28980130612074c05f8193016e2c6431283fb07f2105c06a8b7722ae03ca05fc7d30fb200ac06e8d9b0f262f143ea8db30b760e3c08d87d71b62154c1a2812101f234d406d81090f92188430d861307f60f9c42788550fe61fe4462898102da1b7c2868513081a06440fe84171afe16143d482df1ad61de46d584dd1b4a043464d80bf039a3b4c21b41918faa1f4c3ec8db30b760e3c01580dd1b36046c3c98bc50fae36c42a983450242188430d816d0dbe03e469a83f507de0c24289864f08da48da0b6c8550ff226043e987d922d104860e981208237036c08487d90fa6188430983fb07ea0f9c0a881c9193605540ab8d6b0dea36aa06ec0c501b604243ea87d30fb236cc1c785bb0fae36c43e486210c36184c1fd83f507ce1b842a580dd02a2072464d81571b56168c2cf877109aa1e9c4be87f511ea13e407d868681bb1f4c3eb87d91b621f546d980db02120e3c2dd862107f60fd40b640c581b604243ea87d30fb236cc1c785bb0fae36c431083fb07ea03140a880dd0056046c6cd816d8d0e152c0e9834501f6048609f87a10321046e06e80c50fb21f4c08d8dab0b2e036c310861b0a1604243ec87d31632188430983fb07ea0f9c009800d003a073429a8c9b1b4a043434340dd81b605b43ec87d3018a05440908d9b09461f643e980c502a204846cd80dd0fae36c41fc83e707de0fd406d810923f22f141a285530c4a0fec05b80f716ee046c6d585970faa36cc1c785bb03a62c643e486210c2604d4016819119c2213c3f9895b09b219643ab87550dc61c3c69a853705c249f226cc6250c421144626841d001904863e987d70fb236c41fc83e707de0fd406d810923f22f141a285530c4a0fec05b80f716ee1f546d9838f0b76074c3e486210dc203ec2a281910fe6214441b895b0fea04fc3ab88f5005e)))) (q (q (ReplayFast.packedGroup 6 0x17bc26186288a97008c06545458a92103c21944d983a60e2c0378194829b00148de8164811b0d142a9860b24c204ea026c55d029500ee1f783f50c3618841fd87d30faa2c8c01d8751029a13645e38513011a01346cf81a3187a03fc69c83090022351226cc4d9009b01340a6801d0ea200ec3ea87d31646399400680110d0d13663a8803b0faa1f4c1fd86210c360fbc289808d0a8905363a8803b0faa1f4c3eb8db507f61894310861b07f20fbc04680f716f6075c0a6810916c62f1c1a2855309b2257c41c813b0a2615160d18706829b1f4c3ea862507f20fec04680f716f6075c3a887d71b6a1f2431083f5029a2f1c1a285531d7e196426c895f12ba20e43ab85451b0600bc6eb8733027d151631086250ea2112226cc7d30faa18941fc83fb011a03dc5bd87511d7e196405b87c90a8902362c2804d0faa1f4c59191570faa1f4c01d86210ea2186c2898d9f07f60fd40a78bc7011a1bd461e408d80761f4c3ea86210ea2186c2898d9f0fae36d43a986e51a72136403586250cde11246c18ead011a33bc5bd80870a951d4e3e987d507f60fd4310814f178e00ec2c2804d1646379c732813522be39f23a8c75100761f543e987d71b6a0fec31286210c360fe41fa83ef0026005c00c81a301ee0c240a78c3d16f634e45e380f91cca372c372802f1b3e10746c147518faa1f4c591800d0fa61f541fd83f5009a008c310801d029a2f1c72e8e77026a376a213c647084d1d1615782788e0f367c07d8c3c89b300ec3ea87d307f6188430d83f507de0c240a786870a2634e45e38e6501fa367a08dc649232102363e987d507f60fd4310814f178e00ec3eb8db5016e00bc3a28de70e66372a026c11b0faa1f4c591800d011a1f4c3ea862507f20fec02680f516f6188430d83f507de053c0d18bc7187a1c1c00c84d91be6372c06b8e22813b120404a408d8faa1f4c0468c3d00d618941fc83fb009a03d45bd87d71b6a02dc31083f5029e2f1c2c28707081a1d146c18751005a339404e8e5c8ea301346ed47458aa612fc16481d70cb600bc0748437103a22d446647078fa61f541fd83f50c42053c5e3803b0c4a186c22485131b06367c01780fb1b95161601d8017002a1a1c782408d82361f543e98b23001a0234045854b19dd013608d87d50fa61f5c6da8b23016e013432d865d1b060124672409d80761f543e983f507de30f407d80f91b3e34e420b830903e6027226cc03b0faa1f4c1fd861b07ea0fbc0d18309187a03e469c404d8faa1f4c3eb8db50e0e161438387451e02110402687d30faa00ac3a88941116a220449d893d12c21f5c6da87c909b23394028825f178e154c34387568ea302dc3e486c289b3090c10584d88a971f543ec827b0d4d013e07d85b51ad90136015803b0faa1f4c3eb8db5016e0fec31286210c360fe43028603097e12dc5bd8d8901e6013c0268089010e01ac6728bc719de30f41a1838b1ada03ec2a54745816e1f543e982c7059233940278b7a8e0f1c1c780473380761f543e986210c36103427a854a8e0f1f5c3ec868504aa1366312861307f20f9c26c468780761f543e987d71b6a188430d83f507de0c242898d390dca367a2a5c5131b3d136625482b30faa1f4c6cb8687016d046e38387d30faa046c6cb418b921e206a08ec3fb0c4a0fe48b8411b800e1f543e980b70fae188430983f907ce1acc69382b31b32087c0138021178e35443a2811a80771f543e987d71b6a02dc3e486df023a196426c9249178e07541a285530eae25744af8817031601ac2a5803b16f60b2425f80e9005a33943838d97112e1a1a383c625246100ee3ec87d707f618941fc80f5007600e4342454b831601ac3ea87d30fae36d436f84d924922f1c1a2811d0cb21f242a9875712ba257c40b81d5016e027c0da8eb716f506d616484bf01c9062e3ea87d30fae36d436f84d924922f1c1a2811d0cb21f242a9875712ba257c40b81d5016e0fec310861b07ea0fbc0d18c3d0a3a2dec16484bf0a96062c04f802501ca039c0378071005e00b46778d891b06339491992230e0d062e05b87d30faa136428e8b7b24922f1c312861307f20f9c0c581b5004e12a41598d9c8d0f1acc69341b5836a035c71181351c4d06d66f981351bed062e3e987d509b214745bd854b016e12fc1f7861b07f6068c61e87d71b6a1b7c9248bc7068a047432c87c90aa61d5c4b1890f107a25744af890903aa184c1f38dc71b86372c09e818b0212182c0e681b5193d152e05b82c90f921f543e987d71b6a1b7c26c9249178e0d1408e86590aa61d5c4ae895f097e205c0ea83fb0c4a184c1fc83e70056008400f801d01ce073425482b3193e365c0578d268a3b0fec31283f901ee007407944d98faa1f4c28e84d9023a196436f87d50fa61f5c6da80b70fb21f243438d830d0a153c0228041178e2dec1a2854a8d0f1f543e9811d0cb21b7c3eb8db5016e1f240238043178e2dec1a285530a971d5c4ae895f0a8b24e460844d989b218943108545089210746a045458faa1f4c28ecb23001913663ea87d707ea047432287d90d0a19f431a86530e0a48cc933411b8a76046a08ec7d50fa61f5c6da8b23016e0fec310861b07ea0fbc08e81a309b214740a78bc70a8a360c32d8de3005e2dec03f800c8a8b1f543e983fb09b20fbc30d811d03462c8c91f800c8a3b) (ReplayFast.packedGroup 6 0x3c9a5bdcb7b178e32ac32d8ca09103220478449618c6e0fe41fa826512c209aa5e2c4971de92dde765830d1ced220601f809f07f20f9c15988809647003404581a296073b641868e82910309e48ec837311020b7c309861b0b42189401f809f0952477431a87d50c5e1f5c3828ecb1dea3c141528497229d220630986210a6600fc3fb8857854a3b2a01fc6350faa1f4c8c18e3b007e18bc3128613055e09e41b98c4d0942463c312803f0c260abc13c8373189a128431b8857004a003413a827b0caa18d431084eb09d211a429d84ed083e11b419282eb044a046c178822f15ae2c0c1fc83f507de0f9c76088811dd92c0e3448b0303c23aca581cad7112e3aca56bc4011dc1225e0f8862d24a62182440c1e11a5d215e71d803f0caa194c15780251846220410d8f0d10ae221661d8f2490af195431086130a66194c5918f008fc7464c17747518f6e07a44948ed1061a39ea28ec51d197a3a5a28ec57d0af23a4a106c7d70fa61edc38a8dac807f18d43ea87d3230618dc3ea86250c2638ec01f8651041a0dcc13c8ec711023c34780892918c622143bb86af0a3a1284064875102f5147666a865f1ae9083671d803f0ca218dc1fd861307ce225c76388811e1a3b2c78087e3041a1d4428e852f15ad14763eb87d307f6184c1f387410a3a0ca40e44751910218dc7638f0112523b2c31787d90faa318c44287770d5e1a8408d84631d6608d466a420d8ca23c0444086370c5e1f643ea87510e762c6410691930fae215a3f1c9291d1e3c343eb86250c36184c2d184a11dea15fc64486af0fc635ba56bc1c90a3922de00c82048a3b18bc3ec87d50d421a8c14a846304de034c28e80d0841b24a41068b02912f00fc328862f0fb21f547868ecb1e023bf434481e3080a18b4351811b122609ec7598969190d215e5e28bc716f51f864a8892a807f18bc32b803f06e6225c42b918f0fc100fe32b86210c2600fc29987d307f6186c1f785a11e1a3c2477e8e8f0f6e15f46d0851f1cee008c65281a11c1a30e40bf8e5c90830c2417547e18c6e18d431787d90fae1f54312861b07ea0fbc1f3827705de0bb41978023001a32940fd86a10926107c5f3403f8c5e1f643ea87e1232618dc31a8ad709d6195c2b684e709da18bc3ec87d50c4a186c1fa83ef07ce09dc17782ed065e008c0068ca503f60c2435081fd08da124c5bb8463007e06947478e0d1cba3b84030817f080210540b388b712d22102654d14911711f8631b863515ae13ac32b83f507ce09e41b987e100460cbc73b8f0d1e123b2c18687b703d11f8631b862f001a1f8491b4ca78f6e1e1a56bc62f0fb21f5431086130a76008c32b8f0d1e123b2c34487b703c62b5c150919303c6145431a82ef06161c7c8db895295af18dc00686350c5e1f643ea827906e61a8423687e109d213b420f8ee108022b5a3f0c61b0c26168c23187e0994b18dc00683f907ea45fc007801504c645ea3f0c2750c6e1f643eb8467019e339c3f04c9f8f0e454c4b74c9ba4e64932644c7d90fae35ec6d4866119b52dee3ec87d716f5321e430823503d9318e31b87d71d8e220466188850cbe19746ab4b6380462d8a61ecc3d1e112c8e611832504362c8c61ecefd0a3e39da591c92916461ac43ec8c3c984718dc00686350c5e1f5c3ea86210c360fe41fa83ef05d608940fc8c2298af0c940984c4d8c6e0094006863507f6184c1fc83f507ce034c06781c9064a0bac11281f90082484a442c9290fb21f5c4428777198635a43308d54910b1f643eb87d5110908363ec87d5041a1ac466f877519b530f666c8da31af130ee61d89298fae1f4c05b8ccf1252197c6c04c3b8f6e3c22611d2130026142c5f3c70306112c8e3ec87d716452f1e32e865f1a0d2f163ea87d3195e32b43ba8ca696f7348465486611a092dde31b86350b2e13aa5b1c1bf02612d5e0df817a9647346c652865d1a312c6631a82ee9233246426d403f8c6e0fec31283f9004604ac00680cd24e600fc07b4b038fb21f5c5818d4b1a7a197469f4b038fb21f5c65c8cbb0cb632d24bcd18b04212586008919a92bb351c65b865d1a9124e66688cd30cb6331a494c7d70fa6333c67148e58f6e1afa3fbc7d70fa61fda466c7d90fae3444687865b1a051fde3fb88cd0e261c4467c48cd8fa61f5c3fb81e90e2a3472462c96d1251225e31b863507f6186c1fa83ef07ce0bbc1978023037e003444b80cc915724743164897a47605ca442cdaf19be19846be48818c6e18943108447089e217e00e91aa90af18d41fa83e705de05ec0df832e90ab1abc5ab80a918ad213e35b86b3016d20f60f191c4907302dc3598d1e90231f643e98c89190e1ac462947e38cb6363202ec1a7016a00143f1881080b70174003805a903b074c07d8341027d206e01782c100de4a1240cc39f03451ff63e882c70cbe1b0a3fdc2d501e5117634586bd08ba235449847f98bd61f1a3fbccfb22da346a226c4d305ba03d2225c44b0c3e11323fac4c124391fce0dd8857130e204c42680e507aa064a3f6c4c90b7e18a23eec4d101e51e4e37f85c70f651d563ea83530df21daa0d1c1db034502e605c800c8ea704c4096801f06a2053a3a8c6d709d51cce1c787a88e0f18f42fc83cb0f8e1f14239c6d308e51bd600986411a6d0136091834b00991a1e32384248cdf191c21445858ab2)) (q (ReplayFast.packedGroup 6 0x1d2c0fe8446917f00f47658d85007a3b2c01d8025055e08a4117827504f61d441858f0d0d1207dc7808f090f6e046c75981e103da218c430896d12d22534489871b0c5a1d2c56b81fd83fa3c120fbcefd007e00f476586250c2601146c28f0d1e121a243db811b1d660784316891b120622fc0fb84a91c76225c204846708da11fc770841509e2397244bcf0d1dfa1f4c30d86131dea16745e285791b1d07de01e8ecb00760fec312861307ce07dc15780250e8a1d4425080d3110b0dcc19281c891030abc01280d28f930dcc13c419180761f5c3e986210c2606420fbc045081200ec15782790f9207dc31d48778026113a42bc02718ad02de3eb87d3016e365432d8d7683ef00ec157802504f208a41b981f690ab068c427c29504ed07de01d83fb0c260fe41fa83e7055e00943a88275001a0c940fb81c904da01040654811808203da3f1c02702611f2601d86250c36184c1b982e50b4247742548751855e00941164419881218ea109c3730b4107fe15780250c760b94116403d8faa1f4c01e863103fe311478641ff8fae00f4318803b0fa6106439f830b1e0207fc43b88a7123a1a240f1862d0c8e2b5a0ffc63303c6084c1089187054208d411b8e3b04ea3acc6ed81ff22ad147634487b7193d1066780803d0416189431083f907ea3c243db811b0c8e0994223892881bb213c91e403d807a00ec3eb87d30c42184c36b873f0e7a0ca429a840b0c7500f601e840b0076496201ec20b007a18e4204861b0c260fe41fa83e7008a167420c837302f609e406e82ee8833186c30984090b3a1f4c7848f0d0f6e1474587403d807618ec3eb87d30c36184c02286d1083201143e486210c2614cc10583f907ea0f9c13c82b31d8e1f8c1978c3d0ea200f23f1c1bf004605cc0958c9b00191d4630d8613008a082c3e4827704f20f9c1fc82b307de167476386210a662d8c8c784670fc61d4444247e38c4a18842278c2322ad0fbe30d83ef02f605e40618b228f9300ec31d87d70fa6186c309804506e61b4420cc5a11e123c047868e8f1dfa3c143db874b0afa36b2024c01f0091087620c844884330fd41f786310c8618fc18482ec83f3078444b41918dae453439f411d80761f643eb863d0cfd01163ea87d3234900fe2028efc807b3cbc7938b0312b900ee31a83f507de00ec31b803d043a003410d82eb03f20fe4329826d0612003c009804505de184c312803f013e12a410c865507f6188430d8373168e48bc24981290a7622045a083fb013e48bc40881911d42069c73f403d8c26189401f809f09520f9c1fc82b30c6e0fec13a827906e648bc61d803d178a119c662803f013e0f9c1fc82b30fb21f4c08e80a910aa2d6208ec7d90fa6215462c403d987600fc04f83e707f20acc13a86130c4a12a401d822f0fb21f4c5418d151a1e2a0408e803d0ca23b5435591c4807b00fc04f83e707f20acc01d86370c5e0fd4132826b11da07cc0fa914f001a3c8c01e88cc823b30ec8d1803f013e0f9c1fc82b30e1e047432c865680bb019402e41918fae1f4c0c8916b03d1064638887171a8504763098625007e027c25487d71a22215c31a862f0faa1f241fa83e70e1e31345ba832f023a342c08482df02461c144b0914f19e62e8c26e819101fa342208ec7d50fa634546898cff0eee3c3201dc03b0ca63c0401d8be70c6a18bc3ec87d5023a08843f1411d87f600fc04f863710ae184c31284a9023a2f143fb922f08ce1f6413a8b7b198a02ac0578b45167a197c59b4be78ca618dc3128621088e113c49cc021235500ee01f809f07f20f9c159803a90df1d2c38e411d8fb224e408e86610cba35c208ec7d90fae364432f8d72807730ec01d827906e604743288f08823b04745bd8f00823b184c312803f013e12a41fd922f0c6e1884223844f17ce004c006811d10de30e46298e99034e39ea437c3fb007e027c91787d90fa621547478e77034e316201dc03b1d951fde2cb846a8077078c61d827504f609e431a862f0fae1f5401d830b05be084c382886f12da218c08d8eb31e0a48e472e403b8c26189401f809f0952215c8c286370c6a18bc3eb87d50fa61fdc6268bc508d63c3426e87b70e0600ec6928d170dc23c12626ccf70fae1f4c68a87131a2130ee76582a5007d254e497895283e307840f84971925e25c261cc7d90fae328c688865d1a1d2dd63eb87d31a2a1c446884b41909e1fdc78448818c6e184c312803f013e12a4233862f0fb21f548c9803f013e09d44408cc51682320c0538b74984718943108419088d2d0605580af1681215e42b8635184609e411082ee9847468c3098625007e027c254862f0fb21f5430d83730b4247745e28c2323261f543e98d151a2634343ba8f0c9847184c30d85a10fb21f4c786851d1b152dee3eb8b7a92731f643eb893892bb1f643eb895c97cf18dc3128621088e113c5e3c013233525863098625007e027c25486370faa1f4c2358bc51a2a344c686914f0eea3caa440c7d90fa6342c68c86af1a39215e01f809f07ce0fe444082b30c26189425486510c42186c8d1827906e616848ee8bc517ce14d44b08857178d2f9e01f88810c26189404f84a90c36468c1f383f9056609e41b985a123ba2f1431a87d70fa61d048a282df10ae34348a7851d1e552f1e309861b0b421f643eb8d0f1a223434651851d0cba) (q (ReplayFast.packedGroup 6 0x72a644c05106aa053a643ce351c6e18a2641c6d90b3213a2331c74b0cc5318e43a820e98b339ec73c83fc98af15740a74c538fd2486a626c51f09ad3116276856d09d130f60bf807d1016459a61dc30d042130e62cc895c984717dc0e54c11881600325f3c39905960ff25e2ce131c220ff25d4ce971d2a0ff25d1c4ef20592dee4a9887296ef194c5bb49298a3e24a25bbc24d04512dd6469845e96b30d3c1354b4786060baa5a2c4f120512d061828ee8964715b48d04b0f899a1dba310c4410c412c0e3cc8795078a1efa56bc5a908292ade1a6846a930f10444bdc86b03d925be150914692db08dc1084969802e10924b0d173123d257e28184e692bb1b64275494d8ca625324a8d1b108212536129831b045525168f291a0928742742799010833305d40ed81990c5124f62358684927713cc26b492f8d9a24ae31f863a92530c3408c4921898e128248fc23303d918860098620923b0c348a3491b90ba0f7248bc46d09da10a2489c4070c8218ea488c22f0455243e2178f4292171d2c37648bf917e18b2484c135022e20bc8da49078fea232421a48b58c9e22d2482c7890c75240e2e783a30345123e247842892030f0c0e6407b81ae01ea47fc51f20b523d611d81ec91db08bc0f648e591de21a246fc0d722ce202c03d48db8db60c9417748cf919e1042466c64f08510dde18183769197193c00c8428918f101400243778db60ddc17648bf91de135a45ac019041122ce36691cc91631b6c17747f383a61fca40dc4bd10351176201845c884f101c213408d83aa02320b6c1d302d922be3e68ab68fa70d24913404f8a9a013a383c7d30e0d20762a6881c8a8b12d42a247338f9a1cca456c7cf17511f5e3eb923491530d3c8f848a78fae37fa20ac40108291d5e3e787568327074c0c9418d83a606320c7c1d3031d06560e981948f7b1f2c3de40e383ae038a209c4010825104620084108f4b1f343d241ed83c207b20f7c1e103dd07ae0f081ea81d3075c07440e583ae0392361c7d10d8504fe0ea813e8277075409d413d83aa04f23d3c7cd0f4d1eae3e687aa8f471f343d147a98f9a1ea222fc40308bd11862018460911722d444548a3921e232a42ec90f10b9001645380049097229c4254833914e20ca413c8a7104d201645388049093240c4244831920620c2412c9031049200e4818802913b24f446f4893927a224a443c93d110d225e4af88f4911b257c463488592be227243dc97b11b521864bd88a2908f261c4804839925e2512411c92f108d2046497882290172544405455592da1552400c96d12411ff64b688008ff725a44a147f992d2247a316c91b0c59182e488860a8feb242c30547ef9212182a3eec9070c151f66482860a8aab23fc2aa43dd91620f723eac8af07b900163f7800489af101426b44db880a136a3e3c40722fd06e60e881b8837707440dd40e783ae039a108c1e30421083e0f1820e837b07440de47c589761ff23e1c08b10311f062f487f48f7f1f4c3fc47938faa1e4a3d9c7d723f51dbe0ef87fa8edb077c3ee409d802e027219fc019067d1a1e20386868cdf101c33741b583ae06d23b5c7d118211da60f092388ecf101c90f46f58abe488a364c34f2465189600a91ce8c43101c76140f783be03da078c1df01e103d60ef80f4884b101c21240f383be03ca0cec1db0339066e0ed819a8343076c0d044678812119a0e6c1d9039907260ec81c88c371f643644423880e108a214c4070851139e20584e689cb102c27244e38816138a210c407084113a620584e889d7102c275414f83ba053a0a4c1dd0291052e0ee814a88cb10242324469881211a2309c7d70edd12ae3e987c6894b1f5c3b6446b8fae1daa226c7d70ed10fee3eb8766838f07640e341cb83b2072a1fcc7d30f890fd63e987c287df1f4c3e043e78fa61efa12ac7d50f6508760ef844c8427101c37a404d83ba0132106c39f240907f61ee88ad03d3257c43d419187ba182c90588b2823b22a41ee411b87ba22d445940dd83c6460205bc62d229624aa01fc4ab0c22129201ec68911c900ee01f840b007a00ec024c6dd23e501164c3888c807f01140c8803d0c4a184c01f8049081202dc2548212816f00ec1fd862507f202da024c03f1e1a3c243db8efd0fa6189430d861309423bd42ce88970af238ec6c782af107100fe312861b0c260fe41f3803f0812012425482b303f901267868f090f6e037401f84090c2600f401d87d90fae186c011821d001a046c2d084690092047206ecf0907ea0f9c1978b7703d100fe76581e31e1a3c243db86210c2614cc77e8689007e1f4c312861b09423bd42ce85791b42363c10680dc843b008c204803d07f6189430d861307f2119c23585a1037e003408e80cd0106204210cc4bf0c16242c49e893b1821084e233803b0fb21f5c31286210c7a11fc33e8cf5089107f623581f7842609e205bc2af004a1d443a28275045202dc12a800d0196020407b411b881200f41b9827904ee08648c783ee8093012431e867c809318943108049043902de1fd861307ce221201ec045007a3b2c6c288bf1c76184c31284a91e1a1a240fb840b1e02188478487b702363acc0f080b7178a119c235847f0ada111c56b89290c5a08bc48b891312a225a44b788610f0e07b41ad827b04ed02de78087d70fa618943108d95016e) (ReplayFast.packedGroup 6 0x326a515c0ab015228aa763c28f04e93b0e6aa82b29d4300541468cfb1cfe3a841044ebf87220ff275dc57923413ade0038ea584ee09d410282091d2e0e447524eb38d46364413a4ea187223a82756c27704ea3a961dd8ea1859a0ff274cc5cd03453a5e104834f04093a4e403880c9d1f004412d82069d0710bc2084e7f851a005467d834f041139f62f981ca9097212c46b403581ae00d273dc4cf0c3539de008824b1ced39e62e286289cef08141cc82069cd709343298205000e08aa145c28b04ed22961c8827684ff09fc44388a49ccf33b41258e658c5e08aa731c39504ed397640288c095f717d42554aad955a2bec38b8b1c9cab029c4de4e4f86aa04a2725c02104a20892721c135006d37ee2bc8dfa9913159c6444e3b8bd217bc2754e37843609d47188da505aa0ff2718c279072609d2713c5f507f1388e1b481731c3f0e7c13b4e1783c2078c016834103fb07f411e4e1389a60b74416ccd501e502d60d38119016a477c4164e118e721efa706c7b70e3d1fb62ac87ec9bff125c2304dfb88c2479426d4df78f6e2c326f9c34d1946184c39280da9bdf29443bb8a529bcf0a54427809902df0e540b7922c9bc709d41dc8de18692370a6e3cdc704f1376e1e181250be607326ebc29307f9203e230880f0169374e15682789b9747f417b4dc784ea370e169839307f936d627a84129b67194c3414dada342209c4784dab8c5e08a26d2c2251b3f0ee413c4a07850a09d24e0c0251b3926360ef81dd004236924c5c1df03b6078c6d4898d0c4a36ac6cf89c11b6236b46d98dd3140e00444c5800c9b67077c0ee8d131b4a37326d8ce011a2637d26d6c1df03b6078c06b8995140e344c724817f1cd5281e744817f1ca927066d4898d03b6077c3128dab1b3e188c31381dd03c636c47448e551c0236b40bf802b138226544c5802f001a281c00c84489b63368c6d7cd131c49367e0ed81df0c4a07640ee81e31b3e3a2472a8e0102fe27044f98135034e36b26cfc1db03be18940ee8da31b3e36960088da49b5b076c0f18e891caa38c46e9817f0022262c8ab4dab83be07640ed81dd03c636ac7448e551c0205fc4e0899513e636b47388135034e374c00e8e309b5b002c0038023233638c406b8dd29b57077c0ed8025004e00846cf8e251c9239ac6fa8dcd02fe035c4ca4d9f83be07746cf8e4d1b9e38a46fc813501ae26426cfc1db03ba367c6f68dc51c4205fc09a89c09b3f07640ed81a713e6367c6e0817f1b91367e0ec81dd034e27146cf81351be126366d481d903ba07840f18ea91ca23a144c68025004e00847168e6d1ba2069c09a89c4931b36ac0f08da91d0a078c75481d9001a368c689898d1c5a069c7364dab83c236a47428e5103c63aa41f981d903b60fb41fb83e503ba001c6d18e2d1a2639b40d389f3138a05fc09a8dfd001e3742689c1d903ba344a6d4c1d903b6369e1b981729b4b092c0294da383be07646ce4d9f83be07640d380d71331366e6cd84149b3b0abc0654d9ba33e46826ccc42b00b52586119820f12c221b26cbc6dd09cd365635186a5073a364e2e582549b231314168861a9b1f18bc3548d8d8d46362e265861a9b13155c6c3c5ef0c51361636d82ec9b070ef42f681710391360620191649aff0c0c1744d7d873e48b26bdc0f71af30b3c13a4d77869a2adc30987250e5a47ca6bac55b094935ce29786d509cd229e1ab88a69ae3481c1404d6f8be20f1439c83f49ad711fc2334d698ad20d640a74cb385ba03da5f4c6d106020ba2339c56902950be633982f88f431e8409d4b93972632cc07d8be89acf190c1014d578b2a11a24b4c49112d1355613a83bb04ed2f9e2df85c509d100ee01d8be6833300ec0cc47ed80761fb22c2c03b0b09354601d9216915300ec4544d4b807648a2314c03b0c510ff601d83fc9a93186c1688d47851209d26a2c03b04ea08a4116828906920ff26a1d1b1082535061ad82789a7f15b48ee4c37986e325a610c157184134f602f87ea928f1fc44a34d398dde468447789469a6f23948d0486b882621ac0f74d3588024582697c27b04e9349e2f283b72455347e68f84149a4b30a464081551ab1312e2cc8174988f2f2c625815b188d348e1bc82769a43497c4294d1f83c249524bcc1e312f1347611b820e9a37100c8cb4d19801e304268bd15d123d30de6b28155186d34568dc80b29a270c940944d11a2e607ba65ec06908c102de05b803c8e3332f438c497b92f6104a687c2a104e9343601382289a171d2c54e4d0983c6462c8c34d0786e605ea48cc51f12313416010800c908701944214d038b2e11a267fcc7118ca043c5c54c7b8eea31ea67ec48108cd33ee1468015040933e638787bc99ef0084008824b00b133b60088cec99eb1b6431d4cf38026109238cc7b70e3133be11a820e99db092c1024ce785e607ba672c23503da46fc1074ce388061f92670c2f105d5334e0f08cd299bf25c43c34cdb8d12458266cc2a5041d335614a827499a749542094cd18c9218ea667c1fb05d933163f487dc80ff05cc03f80ca998715e426d4cbd92a645d265dc1e322a101ee02f807a91bf017c46f46ab8d5618b265cc8632292084265bc295092532d64008666995f45541084cad84963292655c48508cd3296010822899470d342524ca184f2119c0648c9a993f00642124c9b878e))))) (q (q (q (ReplayFast.packedGroup 6 0x38243ff8153002a023c6d38e84811f07740ec8c5d171a076c5c28caf1c121ffc0a9800f011e36a46e7408f83ba076462e8b8d03b62e146578e090ffe054c050836302ea05cc5ca85b501fe2e9416f8ba7075e023c1c582c103262134429925124be06ec2ff80e4811f07740ec8c5d171a2e94704801505be2e9c1d78007195e37140ed8b850ffe054c05083e5173a07c40478863175e1ff425c80370fe608bc11d82330bbe17945da8bbb23be3bd465f8ece972b104c45c88c10ffa209c01b8105058a0e1c0f38b9d011e2ebc2dc84b903263484072436383ba076462e8b8d03b62e146578e090ffe054c050800703be38a41b18b95082622e43fe8037046636747444b95800e077c0ec81dd18ba2e340ed8b85195e38243ff8153014238a406580cd09da16d427a80ff09e23a6c5d28e950d9e13a416f8ba7075e24ac0c9838b04de2e72495c1dd03b22e341f2884d24a206ec2f28bbb0f22389a1b1c1dd03b22e340ed8b8517560ea41c0892b09da16d427a84f103263a6c74a884d0d9e365c92891db05de06ec1b185e50ee235bc5dd492b8c4618740ee8bb308262304413810505e248623ffc1dd03b22e340ed8b8513a6005476e87ff02e62eac0aa892a8fff001c00a800f1dba07740ec8b8d03b62e144e980090ffe05d45db815712573a144c5892b23a91ffe76e81dd03b62e144e9898b1b8a1ffc495c0ff1a851ffe1f983ed07ee07745d283090da20b7c3ff8e6d1b9a2e54131826d0ca624aa5cac3f307da0fdc1f281dd172a08ec1198c59228a39c23ffc1dd174e07645c689d3131604445da87db0ffe45cc702822f23aa37448ef8ea9046e0c3475a8cbf1d79477e700822aa3ab262c3ed917303be076c4a881f108da389613d80989c0b00dc0f78dd09c03188c30a86550a7537160ee81db170a07640958129036e2ecc07f82df174931766578c5d1db936be0658dc4997f0fcc1f686d70ca20bac184863f0eb21a0a62ec0071c1200540078c5d005a376262ec40118ba262c1f981d903b60fdc0ee8db11c022f545f6826304da194c65f82150252302408587db01421d447124cf18da20baa65fc1db03b22f540ef80cb17fa029c6e281351b5d31761f981df03b2076c1fb81dd1ba204d40168e6d025231745ea8bed04c608540658e0517f931760ee81d91ba204d47368129005a0fcc0ef83f701f232fc6588c5d04c608540658cf11c0b029c7164cbf83ba076409483f303b60fdc68982df04c605cc65f8c4102aa3a12700d16322e6104c07e81ee9b83077c0ee822f005a016c6e04df5876e2eea6d8c0fb01f221aa0dbc6230c3a06da657c013002e37041f283f707e60fb400c8dfd195e08bc1198e051c0132be00980171b8237c48ea8135000e07740ec80171bea04a41858013003210344c583f307ee344c6d88cc904c6295c65751d58026005c6e08019000e262c1f981df03b20fdc0ee89d3164e2e545c68263006e1ff43ef80a11b3a37b2702c01707ca0fdc1f983ed003237f41058009000e188c702823b1c2a194c320868304560c9c6478ab69c0b37c40ee8b95026a36c2664c00707e607640ed83ed07ee0f940ee8cc90032005c6fe82631be23704700823317da31045ca8153026a03e46fc8df5196205cc16f81289993001c31183f303b2076c1f6861d07ee0f940ee8e051d8a375400a8eaf04c639641198bed18822e540a9813501f63a2c7398cc902ea06dc09551cf885e37628e6c34b04552c4e2638b12a38b09440a2805aa37b0d3c1a3822aa37310043f55171885e1d2c20991710ccd46de00a829f041146ae2be84daa34b06fc5ab91a382e6467e2e181a28de319fc340856506a61bc436b846aa3273eec0d3900c8a7b0d142a9813d2506039a29cc53d0c1e14e28c8c5590a651fbe25c85b10fdd463e1a482cd042a09aa8c5c5f90399461600f8130a30710048c0c403221545fe36e917f05de45ee8f483bd039614b48bd517f8dba0f0c6ed81cb22f717b427551798afa468214ec22d04560bac17783bb059a0d3c18083fc85370a7414c83fc852f0a5c14d83fc8f270e743c951718fe2248a8b6ce7b0c36134c02b516b8ca61a028b4c2cb07f9457632a91f6a2ab156c1fd432b804e0cac1165153904e23028a7c4d101e94536263914b8bd212a28a2c653045540b62e7922c9a5700542428d2a9e5f092c00880210c86194c5bb820719da3cae11583c11e4f0d1c01d4e658c9e081a67bc021002233dc1a8834b1cca081a792c28d04ed33de029876d19ed3c8e1e585f903953c7632482029503192467d4a2b8c923ada4d0c9a1147228ac4cc49a19502268405789aa9503029c5158a809d7f0aa41378ebe9e330ab41fe4ebf849a190c13a82771cd6359c15683471d7d3c061468f009e2313146a44f0d851e19243524f098c8611ca782ceed07f13c0613a82771aaa3a8258ac6511a912c4e16780c101e52b0e5618b150eee2c4a77ec4ef1b353b9e3bb877f16152b8e1478276951b3b9c77e8a8d0d6e2b8a77ec6b10d5e2a0277ac5eb0f220fd2776c3c9077e09e2773cae9162a1acc5494ee195d2294c05489bc9b3f0f046cf4ea58032193c75248cd919a119a76cc5e70c5215642ab833e9dab16142f7833f0aae18a2466c0190c9e23342348c9f0abe17a42de84c30c511fb62f387ec9da70d241014ed1851e19243544ecb8be6) (ReplayFast.packedGroup 6 0x167c2ced2410b3906360f891bf228d01b60c6806d0f42077c0ec89c080db0634036846303be076c04a80071b46189c30a84a900d906360368463014a216c76484d50c460fcc0ef81db0c4e18741fb81dd00d6027404a8edd002a003c1318eb11cb6142c6ec8449046613c40478b4d005e2e5a050c0a100be01946fc40a19bda0184714406d80da02840ef81d9019a00942ff846708da3b240c6885b837621666d48e8c831b37640ef81db013a18940c68edd1d6209ec8e78192909b0c0c774406d80da3bfa050c46708fe02820c7c2a11a810286052856d1956063c233846d09aa188c30a86270c3a321c42680a10829213626a88bd232a4684050c0a11c4101b63028cab00d91ffe15991d88fe714cc096406d814a077c0ec806d0f431e840c7c05f00ca063a3d0cded00c236a4714406d9382033401183e507e60cbc26a86230c2a14cc0ef81db1c123c1c73a8ec90a3e0c34036460588121812380c4f11b351bfe11786828c0b194436b91f28bff077c0ec91c08b331b548f942398c46077c31381dd00a6016c0098446814b08e405281bb80c23822052c0a5037636a474a406d96c201b460643639c7e165c71442398b3202920ddc5971d1906de6ea8eaf12c23b120c9c233130d06360ef81d903b6024c04c800708c60332052c0a5032638f4032818c814b077c0ec80a5019a06ce30a86270941064e0c986150c3a213c6d483750b45064e0348063031f36a46fc418d9b523a42052c0071b52077c0ed8ef100c601a40528df8826f1b5431d40ad83b6077c052c2950125028e0ef81d903b6032c068800708c60252050c6230c2a189c30e8c8709e238fa047c62303be07640ed861d03ba001c6578e09002a003c0478b33164e2cf405080fb01f22da45ad85130dfa1bfc38086df16de2dc41a28553071e16ec05181b702ea2db40ab81931d16373c74288511b62482411d87568147077c0ec8b3d03ba2c9c0ed8b3307e60fb41fb83e502562dac0868e6d1b9a39cc6d8822f047608cc62c8db31ce102860ef81d9011e2cf40ee8b2703b62ccc704800f002a32bc00383f307da0fdc1f28dc91b76396472980a1014a06dc0518b691c9216d42a68129015a06340c781b91c9a17940b9813716e5063e0ef89a703b22cf40ee8b2703b62ccc0e781530c0a47541a08239070e04ec0cf88a0831b216442d91d7033e06541e9813a826f1ce477a40ad879a0f3c3d08194814b077c0ec8b3d03b62ccc0ba8b6d02ae3932051c00707e638241f683e507ee0054729800f1b92023c6578e59014608cc72b823903be076459e81dd164e04dc0508dbb134e076c59981cf036e2da42da80a523aa0e1c0ca812107ba06cc3f940a583b6077c0478b33195e001c05081b716d216d41f281d9167a0774593810b16be054c0c7884d24a202947088b730bca0edc0dd40a59c12019c2cc8e5e8147077c0ec8b3d03ba2c9c0858b5f07da0fcc1fb83e51ca62d2c3028263042a032c5aa80ad1c4102860ef81d9167a0774593812b16d60434724408f9c12003c00a8caf000e0fcc1f683f707ca023c6e48e591ca60d8c01685ff014a180c2d785b510d625ec1c382c101461814050815301ca34840c640a39b9200b41f683f307ee0f947298e5903b231040518c7e814b001c7048015001e023c1b185ff1b9200b41f683f307ee0f947298caf1cb207640ed87ff014a05d463f8e4d02b218123ffc0071c120054007808f06c617fc6e4802d195e39641f683f307ee0f9472981d903b602940ba860502a639322ffcdc9005a0fcc0ec81db07ee07745ea8bed04c617fc10a81291812042c72445ff83b607645ea81df019617fc5fe40a59c12003c0478dc906c600b41f683f3002a0fdc1f28e53195e396400381d90ffe3104051c2630c0a077c0ec80a3014a1fce6ce8e20814b077c0ec81db00ca019c0528e4d1cbe31f43f981728147077c0ec80cb18a2028c71047ff9cb20fb41f983f707ca394c0ef81d903b6181405081531c4239340c780cb02e6214c44387ff130e0e2c16082808fff077c0ed846d04de0262302c4011316077c0ed87db12a245cc2368e2503d90d8e704808f195e39640ee81db170a07645c6836302a605545d580070c0a10044c581df04de026423689508c0b07740ec8b8d03be032c5d085ff814e38822ccc1df0c3a12146f3436383ba076c5c283ed1c120fcc00a83f707ca023c729800f1b9232bc00385990b6a0d8a2ccc1dd03b22e3472c840113160fcc1f683f707ca104c45c91630ffa1f6c01b80a1046638846d18e5686c707640ed8e09011e39340ba83630b3200541f983ed0c3a07742ff86df061209545d286e7177117fe04781dd03b62e140c7885324be214444b884d24a20d8c26a8e4d03b22e346578e59080213e42fe86050bfe06ec1e880e48bff07640ed81750b3239a42cb8e5f0d1a15b40ee8b8d13160284054916486c7076c0ec8e09011e39340b9817503ba2e345c28caf1cb2188c30a81df0c3a39842858bb30b6a13bc0c78121130217fc2ce8363014e02a45d08bb10fe709bc23180988bff1dc43c78bb9071e1e9a1b1c1d903b6023c72681750b3605cc0ee8b8d000e18540ef83e51c42033449583f91be9023e704800f195e001c311861503be0764313861d03ba31745c687ff0142023c6648d9d190d023e0ee81d918ba2e340ed8b85195e)) (q (ReplayFast.packedGroup 6 0x1b7c0ef8b65032a33ac1608abf1ac201bc0ee8bad0c460fcc0ed8d59013211d461a86130fae19d46e08cc088eb077c5b284b9032a33ac03782c10dbe188c1f983ed0c3a1b8c3708d2d1abe0c2428981e5081a480a0cac6df03be2d9431183f307da065461b8475058a0b246608d610fae30d4371925b1a5911d60ca8c370b76077c5b281d918e618543138abf1ac21a5c6ac84b900e2214c92f889d01ca11d404f80a90de5214e0ef8b65032a30dc55f8d610d2e356403881dd175a0fcc1f68853249637d46964abf8b761f340c081df16ca07745d681d918e605dc31183f3039e076c04684bf186a184c6d886590ed624fc4a0870d0316046c72b83371982301c453872b1aa602fc2a885e50fe906560c081df16ca07745d686950d3e35846ac80710b722afc42981951ab603e46964d5b87e60fb46fa4abf83be2d9425f86150c4e497c44e81b508ea027c24b86f388a6129c6ad418182ee0764639815303be2d940ee8bad15820fcc1f6861d07ee0f4c1ea838b030a0e1c0c0838f19d634b46b286951ac22afc015802d005e1bcc6608d530dbe07cc12a826d0db60be255fc1df16ca12fc0ee8bad0c4603a4942818b0a9a154c49f8d5f186a1b0c32c8bb28de733ac69681df16ca07745d68ac1157e262c1f983f7005600b40178cc11aa61fac0f9886904da07ac17c86f31d7133163d584b91989031616484bf0189358e0ed81df166a306c0bb82c105922fdc34a8c3291ef1a4c63c47a3897201c43ee887b08e9037e0ec81db02ee2e5471284f902ae28d46b180bf0bae1f2c0ef8b3b0b5e2e0c36f81cf0dee1be46378c5b0a9a03ec19e80de89f305dc7128b83172a1b7c0ef81d9039e076c5028b3117a6358c2ec80bf0f961e8c37b86f91832300c2d4854d067a03f406fce690afe15f472f84f91b9a23dc4798df1107e1f7406f813e8f4707640ed8bd3076e17640ef8b311706188c1f981dd184231e42d687a312ee25fc4c2870d0f7a1c3c25286590ed6307433b86751c922faa712cb950dbe05dc31183f303be07640ed81dd02b6058459589f716fa358c05f877f0bae0eac7128be507061e944bb897f130a1c343de870f094a19643b58be10cee19d47248bc89c4b07640ee81db16fa1bdc37c8bdb179e324e07e8e68986707640ed8c3302aa324a5b6c1d903b605dc30a83e507ea02fc31183f3094a321c0ef81dd0cee19d402d8e591c4a00b40198b6c9cb307640ed8bef02aa310a729ce111ca5395e016834101d2061408d4e538c460fcc25281df16ca07745d686770cea3304724c05b005a38966f587b71bd1384631383f70eb2186a6b1c61507ca0fd43938ba4986b05dc61a8d62986f05dc0ec81db186d38161d587bc9a770a3c1394c65a2ee207c3ed4c3583b2076c61a4c0782ee07640ed8d3b18ca055c603490583b20774003812a8d331a644824afb8f321e5c3698afa9beb0a3c1844de187ca0fdc8c6417783b2076c0bb8e8c9bab102c177863b09d60c947004dcd890a11a26e2c449011d36ee25f80e6993318541f283f88cff18fc3ac867e98f70fe43bccc7b0ef21ddc64c4c7b98f631ca6d9c1db03b207745be85470aa62f743948be29a831fac3554c95907e32746a041b1836212fc164819107ba060c0c3818b24da06d40d3813a83630b240d8408d8592154c1a2838f011a06c60d881af03560f740c5926d192902361c785bb097e0b242a983450322182c0d681a9193a06d40bf808c9b63076463981db076e0ebc05f872b1a75350e936818b0aa2350a6bec62303b20d0419e8c4318c21bf445349898c460fcc0ec898913061ef4387846b0dbe1bdc6be47298c2a0f9439484aa9b4f07640ed83a50756319c3ddc72b017d1e9e0ec81db02aa1cac05f81df168612fc1c08623039e1d5455b8caf192e1e5c36f8f2d0f4e26043dd890c8e5718541f2872b0955367630a83e51b1312ac69083f89afb1e9c64b4d43805e12f46a0c13f02fe03a2690c6d30f31347e37e8c2e9993077c0ec8b3b059231d265fc1d903b631dc0ab8c1e984307640ed8c20970707640ed81dd1706055c5c54c95836a05fc09d4c35986a055464a4caf82aa16ec64b4c8783b2076c0ee8b9102aa2e2248dc10b066e246c0de4c7d83b2076c3bf8777186d31e60ec81db0eea30866108c7898bb0d1c1974c5987920acc32a84aa98a3170c9164c0da326401a604c5c31af91f9e3f391a097fb0d9413b4167908a059a5ddc3510ac6053a5dcc2af04512ede2e181a0976b024474c4bb386a61bf43094baf85aa03da283c0650009141628285070c512eae23f8468974f078c0024b718d16019c5b8480f892e0a944074ba58d96036a5d0c6d30f352e7623484c123b92e5e23d8d02972b1b343d68798971b20044314b73898a186a5b8c403092e459245ec4f1082622f48ca80b296df0dcc13b4b6b8bf20fd23fbc4090fed2da615882ab07f9123e00b848e96c31c0c1a9870a96bf0bb41a382ee96b7120423240b9852a33542038491002e02e404b4b5586b609da5a6c3b9041237847744b3d89821b645f386d912ba362427440b389e2468203bc05f01ae02cc7498076867f101c19f4b27801e455a4bdd1a123a61e12495c4011a3d216e6b585e908d11efe32889128f431b343d687990f2a0f243df45ff85fa0ba2052c405232d01b630e81db03b2185405284d500da) (q (ReplayFast.packedGroup 6 0x6040ed805d183607645ef83a91436073c0ca83d907ba0dfc1be8bf7180a1a6c090872103610f660ed805d1836286c0bb81d90fa21f2c6df8c33017e1e2434781b18e4e18ea0cac1dd03b601745c48337067a303c602872b0241060607281db00ba306c0bb81d917be05741d481df166a30dc0c085fb0b6e16cc6928c2f01c6367405f8797032a0f6407388130362261467c43d983ba076c5c481df166a28644c5802f184a25441aec4171dd506c607181db00ba306c61b83830f9a07645ef83a903ba2e2431183f3039e20540c587e907ba1e941a286df08d630d20cac1d903b601745ef81df166a1854313809f015212a46154181986e0604071c7710c2a0f940ec81db02ee30dc02e80e3183506060ed805d18360e0c3e680e503b22f7c1d481dd171205dc31183f3039e1ea44bb89811306261408d8337068a0cf46078c35180a1cac05f85e50f7a2434387854d1a3e11aa072c1db00ba306c0ec8bdf075207745c481df166a05dc0e783f70c12180c25c84bf096634946198c2b0d2e1a4c61b8bf901ca1ea44c1811b06820d145f78c350cee2dca072c1770c2a07640ed83e50ee2038e3bb808d87f202fa02ec1771316077c0ec808d190e05545a18a450302065407283cf06ba0e9c6d38c350aa606c461b8caf0e6625f44bf8983033e497c1ec813f192a04f40bf84b300ba038a1ecc177011a05540ec81df1686321c0c0819501ca0f3c1ae81b1195e30dc39989811a8631fc4bf870d074e31541d28c67005600b4621918f0cb219e43b58c32836305dc0468c8702aa06040ca80e503b2076c1d580bf074e31541d28c6703be2d0c1c081b118660f64623869b03b2291c30a83e508e70fe4255873723ed0f6625f806f05022224903818b126e03a4361802b005a19648c78c428363076452386150c4e0fdc1f2868f0c360fe423984aa832b077c0ec8177011a05545a181db0fa21f346198c970d261a54640809900e236e20c0c1df03b205dc0468155168618540ed83e505820b246238c330d2a36240ef81d902ee02340aa8b43059230cc0ed82c1188e1a5c64080710d2a30dc3cb8779109e387209dc6d1061103960ec8177011a05541c08c87039e076c1f6861d01ca17f430085470a9a154c2a88c91191a30d463f87291afa02fc08d89890ee231f437b825481cb07640bb808d02aa321c0ed80e5066e0d1419e8c67186a318439580bf024230dc657879718fa1ccc4c08977130a04ec2ee8c910e5e2db43d38c328277077c0ec8177011a05545a181cf121a12fc3de8c330e1e2db2090c62307da18743aa86f917420952072c1df03b205dc046815516860e046438623039e076c313921b07ba49b46a18c7f0242039409d8191195e16e40c185b51a4a04fc64686930056105c61984510cb203120b6c6790c3504ee04f81d902ee02340aa86150c4e12642548c8481cb073c04683812436048408d89830faa497c0ef81d902ee05545a1861503b60f941ec80e50bf601bc0388c471a4a1a7c61b87a90ee231ea090c1df03b205dc046815516860e040ed84b9097e34946198697188e01bc6b8408d82ee077c0ec81cf03b6189c1fb81dd18e62eb45b28181024204ec0b68c350f9e154c0468b95193202fc1db81b1032a35821ecc7d50322497c0c380e4811b07745d6816d186a154c3e7813b0302077c5b281d918e62b040bb81cf03b60fb430e83d91ac2023416484bf036235941db81ad03520ecc1d78255017e14f46808c070f1200ac016802f1982354c17c918e87b307646398ac102ee18540ed862707ee0f941ec83b7017e186c1fc84ab0ca211d636991f287b307745d6816d186a154c09d81210302077c5b281cf0c4e0fdc0cac1950507196430d41958f9e22bc3ab8d6512ca1a5408d82c119d505b609d81210302077c5b281dd175a05dc31183f3039e36c40b68dbd0c2619640628d610fae19d4660805b005a37920b6c1771b6204ec090818103be2d940ee8bad03b231cc0e781db172a326405f87cb02da358416481b1023618042a689831abe1eac37b8d6482db07640ed8177172a326472980be827704840c081df16ca07745d681d918e605dc0e781db07b20cdc1a2833d180e30d4696872b017e179409d86f90dfa30dc6af85bb0a9a03ec3d5816d130201bc038890d19d6349425f86971ac104ee0ee8bad068a30d419b8c071582188c6bb412183ba2eb456086230dbe048419b8345180e35dc61a412187da187436f82831aca09540ee8bad1582188c30a83e5024203ec6af85130a1a191c36c82ef12ba18ec3cd873b095504860ef8b65032a33ac160818103ba2eb40bb81cf0276181c300855309b230d40908db107b904ee1f6861d0dbe0a0c6b2825503be2d940ca8ceb00de0b040ee8bad158205dc31181d903b6189c40d8d530276180c2dc85b5250a34946af802b005a105c66084510a121b6417c413b83be2d940ee8bad032a33ac40d8d5300de0b0436f818103b231cc0bb8623039e13646b68851024200b40cf8cc10276229c0d48c350f9e0f72141c6f3186a1b846af86e31a5a07745d6834508ea077c5b2819519d601bc16086df030205dc31183f307da1874184851303ca105c1418d531a862222379c6df03be2d940ca8ceb05822afc6b087cd030207745d681770c460fcc0e786131b621f5c33a8cc11aa60d046a183dc88eb) (ReplayFast.packedGroup 6 0x1c344bb898503b62e5464c80bf18f2175c09081df1676188c1f9813f079e1ef438784a50cb219dc07286c318e904fe36f80e302ee01740ad815703b231dc06f8c21071e16bc3d589831302076c5ca8c99017e1f2c09081cf023604fc1d88c06827f076451a81dd1716077c59d862307e6350c634867b094a1cb46f9412180ba05dc071815703b2056c63b81dd1716077c59d85af03b630fc01681210dbe2e5464c80df017e308463c838f0f5625f40cf881d18de1bf462d80f91cd104860bb805d01c6056c0ee81d902ae2e2c0ef8b3b005a0b1463b8a350c460fcc0ed846b0c261944072812101d201bc0388c4718d61a7c8f98c210e421c9439186d30ef233fc0968e80824307640ef8b3b07e6188c30980e50cb207745c5802d058a187440b818b033e223449f881d0d8631bc63a867518d2154470c40e5897e12f463a867518d1038e02e81770c460fcc0ef81db024213e430980e301ca2e0c5988181027e12fc25e8c1d0cea304a09fc1df03b62cc45f5802d058a04fc073418183be076c59881d917a6027c0548c1702db185431384a8827f077c0ed8b3117d600b416281d917a617641f986230c2619640e7861d03ba205c0c58c9d111a24fc3618c1d0cea016c6098db70aa210dc305840d0b52144c60c40e587e6188c02e84f90c261964072870f02ee077c0ec81db07da07740b08b2b16fa05b45e48341058a00b40c08be10cea016c5ea8de50aa212f40ca887f048a090c0f281ab01ce205c0cf813f05e60c245e741ab841607640ed83f707ca027c15282b3179906560ed81df03b22cac25e81dd16fa15444518434830307640ee81db02ee01740b08b7d03be2cac01682c5068227d40b1898b039e1f4425f876b126a24fc4a089850316353c0748245236a459c408880b030236cc05f877f1c0906069368341121a04fc2d585a922ee079c03e40e382ee017409083f30c4613e4309865901c6229c0c0898b03be07640e781db17062cc45018bd3183a304c0af85d90fa212fc3b58551005e24fc451890d086e16ac2d491b283030fcc311805d09f2184c32c81771316077c0ec81cf03b607740b18161165627d45be8be117aa1f4425f876b0aa200bc49f870d114610dc00288c102da1fd42d58ad682db01740bb81d903b6175c2e980bf0e522f72090c1d903b632fc0b08be281cb017431183f309f211aa071c05d0c460fcc0ed80e3183e13e43eb40e380ba05dc31183f303b2076c0b08be31c4a1f5a02ec1770c460fcc0ef81db00ba306c59a80e5058a0b245f78c3301c630d43eb86771c221292071c05d01ca05dc0ed8c1b03be2cd41648c330242358c61b82c117ee1a5c61485b709721a441628bef057630041eb83db03b22f7c0ee8b8914360fcc0e783e50aa6038c09e8109021604340d58c0f1862243410a8981065e22b460282e10e7618ea071c05d01ca358c61b81db03be2cd41608bf702ee306c1648c330d2e30a42db83d5106e1fa407187a882bb069c0d79263027904860ed81df166a0b145f781dd1712189c1fb802f02da3092072c1d903b601745ef81dd1712077c59a8c1b143605dc1f983ed07ee06040d8809f034e029c0548c01185612640ae83d306fe0df45fb8c05024230d42a980e5027a00ac016802f17de30940f9826d06121b4417c40e583b6017450d81810362027c0ec8bdf03be2cd40538c01015230ac24c8c1b02ba0df46028121186a05dc1bf8bf70d2a30cc05f8509035e03941d4883510762614386853d0d86197472c415d83b2076c0bb805d143606040d8809f17be077c59a80a7180202a46158499017e1f2c28481af034e306c1d481dd1712188c1f981cf02ba129c61a8195023a22844c2819f0f7a04f4387854d08d61bdc61744a78aa60d144ac44998c2a189c1fb83e518b20fe425383d98d3211a20aec50903b601740ec8bdf03be2cd40d880a7180205dc0d7809f0302306c0ae83a903ba2e2450c8a1b131618541f981cf07ee00ac016802f17de30943f583d9186a1f3c1a2811d1142261490484990a7a02fc3c48c5905f23344136453d83b60fdc1f287bd0e26303c10a82b28a13076c02e81d917be05dc60d815d1432262c28441b183b6017460d817703b22f7c0ae8a19131606c4284c771193202fc3be91608363076c02e8c1b02ee07645ef815d03ba2e240ef8b351432262c0d8802b005a2fbc3f588690a120dfc1be8bf703da301436481f30e8a38b2284c1dd03b601745c4818103be2cd40d8802d17de00bc61283d9186a0d143e78c1b02ee07645ef898b02ba28643f5802b0752286c31181cf0c4e2284904849909b21e2417c844e89b31b6c3cd449983ba076c02e8b8917de30941ec8c35068a154c49181d9143205dc4c583ed0c3a095436f8c990eae02fc1eec6ab0cc90f660ee81db00ba2e2431188a7172a1be437b8c05192630ba0d8c18101ca076c02e8c1b03b22f7c1d481df166a188c1f981cf01ce062c0d883d9186a11ac0ca8755172a30146df837d07b90f660ed81df00ba2cd407280e70316060460d81d917be0ea40ee8b890c4618541f981cf07ca1f3c1a2853d07ba0424085810d06fe0df46078c3117ee301419785370d360b846ea41b183b6077c02e8b3501ca039c40989850316306c0ec8bdf075207745c481770e1e06c461a853d021604340d58c0f18621ef439c80be8363)))) (q (q (ReplayFast.packedGroup 6 0x56c0b080e10756175c3bf80df03b207740ed8b7d0aa627d40b187cf1316073c3ec8985108e1ef4387871117ba038c26a85810d164582071c6230c2a14ca070c1db03be076459584b9097e2f5c3498be0809f037c3e7805d02ee077c0ec81cf03b62e0c2a98345009e1b7c5ca80e102ae16bc59d8c99017e175c071802f097a0654072890d07aa0b044c087ab188e1a5461040e380ba07640ed8177009e2e540708157193202fc2eb81df167616bc06f8b830aa61f3c0e780e30f4615fc78540e380ba05dc070815703b2076c0278b95193202fc2eb81590b5e1b7c06f8b83068a154c3e7862707ee31ac07180e50d26308414188ae81cb07640ef8b3b039e31d466484bf0241038e0ec8c6b18d228cc0ef8b3b0aa61f3c4c586230c4e00ac0168c3f0fd625440c080e508a2256c20b88f318de03ec27d40e1809e2e540bb805d1706262c0ef81d903b62cc45018bd302be038c0178c1301c216ac2d48573182a25441ae8c1881c301740bb81d903b62f4c4c581df16622e0c071815f14061fac017802d009e2e5464c80bf076e176436f80df068a154c3e781cf01c203944b18965121a046c25c84bf182a307434b869317f1039649183450aa6262c1ee875681c3076c0ef8b3102ee01745c180e3005e304c0168beb03b22f4c0278b95193202fc1db85d901be154c3e781cf05920aec0708c1d17f61f6433c8899033d038e0ec81db02ee013c5ca8c99017e01745e985d903be2cc436f80df17060d142a987cf039e038c0ae8c1d01ca0f541608bf30d2e1a5460a8cc5184103960ed81cf1706077c59881d917a617640ae8c1d076e06c425c80e511ee30520aec2c9097e06c2071c1db02ee01742d685ab18423054046c69f04ed013e0ef81db00ba05dc02781571662057c5c183ed0c3a038c2d685ab0b5215c46108c1904aa0234016815d17d502360bb805d01c616b4610804f02ae076c2d58c150b5230640ef8b31011a30745028a0302be037c4c581d9035a027c05380a917f6305c24c8d41017d05760ed8c15140a280c0ef8b31131600bc0ae8c1312a20be420b86d91dc906b60ef81db166212fc16486230c3a039c0c5893f0ed6196c2898417182505760ef81db1662188c313802b005e47bc60940e383be076c02e8177009e055c598808d183a12fc1648a030bb2057c06f8b83068a154c3e7898b039e06cc10c87d90c162fac32c8899193a038c0ae819f17f61ab48b0415d82ba039a0cfc05d02ee037c5c1834507e60fdc015826b231e082c603810b061d038e06f817700ba2e0c2a981df03b6013c0ab8b31011a307425f87cf0bb2073c3058c9d043219641a281b317d60b240d683b3075e039c5fd8c070056463a046c1db00ba05dc02781570bb2037c5c185530f9e18540ec81cf07ca090c0cf8beb01c6182c3fa890d193a22744c083cf17e60e3c60a8693048a023461043cf8486076c1f983ed0d2a3084456925b18050e3e0ef81db1662188c31382c100e603a423b802b005e1034609867908a1091612181db0d2e1a4c5fc87a91841038e02e8177009e055c0ed819f17d6077c59884bd182619e4071419f82ee01740ab824303be076c59885d901be2e0c1a285530f9e18540ec81cf07ca06cc25c8c150d2630840cf808d8ee21dd4046419f82ae076c0ef8b31039e2e0c2ec8243036612e460a869318421a5c5fc802d058a03943d481a912fa067c09e424383b616b42d58c210d2630520d9c02d058a06c60ae860b193a039a072c1df03b62cc40e786030972305434b869317f2308408d89830f51013e06f817700ba2e0c1a2862303be07640ed861d16762f4c0728c3f005a090c05f81b3036212e425f8c6b18ea1a5c3498c470f2e0e2c0378e1d009e12442898c6e848707640728c3f03be2cec06f805d02ee18541f28243097212fc6358c7509560fe43498d2084872e0c0ec81df167600b416281db17a616bc51a83450aa61f3c30a81cf07da18741f28c951306250430585770e66308412a8789027e31d407191f30ca212aa09fc65d0ed503960ec8a3503be2cec0bb81db0c4e0fdc0728cc90582311c34b8c6b097206cc09f861a81cb01740ec81db17a616bc0ef8b3b01be05dc5c183450aa61f3c0e780e5017e175c0ca8c69030206c40d984b9097e12cc6358c7518da1a5c3498d91188e3084627838b0f520ed462941b382ee01740ec81db017e06c42eb8bd30b5e037c5c185530f9e073c1f6861d121a26043998c2109b209520d8c3ed0c3a1dc412a8c78830307640ef8b3b039e196433c8180832b00bc25e8121992a182a072c05d03b2076c5e985af146a077c59d80df02ee2e0c1a285530f9e073c07281210cb204fc0c0c21918e904fe30a83e50cd612ac23a83f88243076451a81db17a6077c59d862707ee048430d8c74824318541f981cf07ee0f9425f860b192a12ac1fc802b0da609ac136865519a103960ec8a3500ba18541f285d50ba631b463884ab07f206cc398873507b21e62071c62707ee186a06fc05d02ee188c1f981df03b2073c0ed81dd01c6055c2d7815b16762e2c63b812101be229c30987d718d219640728c75199215443e8876b127e350c48683370bae1eec60340df824201740bb80e302ae07640ad8c770c4e0fdc06f8cc90cee186a06fc6df01c605dc02e815b02ae076463b80df18420e3c2d787ab12fe) (ReplayFast.packedGroup 6 0x13bc7c14977a366001423688f1164611a24b4c0610fd525962ca91dc92c721d48a3495f8466257665c81ee92b701948b049598e92199a4a8c23503dd253611a886910ea25060f6866519dd24de0758092863b0c74116493585e207ba492cda30c5e0abc3a883d71bc61d12491c23519cd180e11d860292370abc13a470d830212a224cc4990e19244631e9136921b0dd413b48f78c1a186425048f385e613d40829153082922fe2f680cc915f0c9c3a848ad89e208ec09a842f0362397401b48a789de13c482048a5a36206c22dac4f10b69228e5ba88ba9117155c285486b85222ff242dc093012e17349164853850e09da428c68b115520ee11a82331e6d20de318883586d60bbc1e08278903b477423385e70b7e168240dc3530c25205e217823b10d520560ed81df0125204e1c8924e8f770e6c1cc87bb1025203e274880f09d5204e1f5839b073203d4049480f8aae144a402c4670bd216823f7c327044d1f9e11781ee8fcb09dc1cc83088faf0e6445247c386120dd41a3924e8f7b0f0401d47bb8136133404947ab87720ff23d3c39524591e8e3c787a28f4b0e5c81647a3872e09523ccd1dd173a361a18dc0270636393c11547978c1a183c28947918c32187c289478d8bda071a3c4c0211a311dfe7fc874b1fe91df61a5814a8eaf139c3ab84ea8ef30f1c0e6476b859e03d23abc5bd0a251d561e483f88e7320e437647358d1618b2399c4150b524682398c57b08bd1cae48881ee8e530c9c175472786ae184a392c32505d51c8e20081e100d24582390c1e1115646b4119891f0cca20f238cc35b0431115e31688ab0fe2346c20a8457118d1c3643481ee8df312146558dcd0bd212a430c84c71bcd1bce2de85c508d11bc62b083fa8da701a400246ad86ea213a355ce4509ea388234dc80512491a661ba82188d1f0a84107467f8c6619de007919a8ce708cc48f820f0ccb09ec687460b8b2a355c59e91dc8c1315ec03487e48c0f235c22f451186e60bb2287c5110c2e143a301c1ef0dca199a300c36507f917f62fe86ee88b3115422c87e68bfb20e443345fb83c6174e2bc868d014916ee30785a08b6b119c8ee846d0ada366a2d6c8f122f116a62b6846d08d1169e27784f11f8516960ea891a8b03077c71b4577880a22fa2b8c6890e31154e200895082c70d240b145518d16203a2a6c6350de1151e0eb8e168a7b0744693407f800e01fa0d9c649036514261258cf689f7075c3f744f98c9a2d3226cc4071db112ce1dd8ea0894f101c76a449983c21faa23bc55110350606260818088e71b3c4af443788fe216a21ac2ad1b490f765d78d7a87b70aa450343d98ca219fa1ebc025177109a636e84ea84cf09a41f8826687ab0a3c51543d38042399a1e8c6431cd50f3e3688d7e827f009c09f408d877e02321e6c39f17690e3e2b08bb286bb19248db433d87962daa196c3cb23150b264c68f2e8507134c65942818c8e25a2123c3590ce509163278c9e8487009c4a642198dba0bb20e7c5c90f8506ce14782030412004413a918f05d506c62178412835b08ac1168249048e3c620cfc4c701e506461c883088303186430f84c3084a108c325850c82ef0d945b441638c6a0f0416683fd06ca0bb4454827682c3169c30685a482bb13cc052413f8caa0cb411641218dae0ca417540e58b820952071c3970f1a0952070c1d5067a486a06fc2db0cd62dca062c4c308cd02363c8805d8bd60fe2027c61503b2076c1f2817701c602fc6c481d903b605dc07180bf00ba013c0b0815b018a02342e98bdd01be27dc64c87890c761a6c13b40df8c2a0f9439a84aa818b1dc464c408d83b2076c0bb80e3017e037c02e804f02b607740b08b7d0aa6077c59587cf0c2a073c1f280c5079a0e945e880e5011a2f943d48981121a12cc5ec8afb07f1023606f87cf02ee0174027815b02c207640ee81db16fa154c06283cd01c602fc1d28bd101ca038444583d103be2cac4fb861507ca02345eb8121188e1a6c239412180e60a02072c1d903b627dc2d685ab17ca2f5c30a83e507f212ac39b8698818b07640ed817701be0174027815b03ba05845be83450aa6077c59587cf0c46073c31380e50242311c1bf80e10b5a16ac2d48be517ae2f6c34980c517c103864c181d9039e076c30587a901c22f92090c1db03be076459581cf0242182c25c84bf17ae1a5c5f0412183b2076c09f40e581be05dc02e804f02b607640ee81db02c22df41a281df16561f3c0e78121188e039409fc5ad0b562f9434f8bd681cb05dc0ed81d900ba013c0b081cf01be1f3c0ad81df165607745be83450242311c07180bf0aa627dc30a83f307ee0f940728be501c21fd438686950d362f841648219027e064432c8bc906fa0fe42558bcf0f1207cc31d865504c904861bf82c10235039606f817700ba013c0ad81d903ba076c0b08b7d068a154c0ef8b2b0f9e073c1c187a90236260416482c1121a2f8462384b90d2e2f5a071c0df02ee0174027815b03b207740ed816116fa0d142a981df16561f3c0e7877f0bae0eac0718be50b5a0e0c3d489811306243408d84b9097e0b045eb8be10d2e311a071c04f0756017406f817702b607640ee81db02c22df41a281df16561f3c31181cf0c4e038c2d585a917ae2f6c349869f17c2311c1bf80c5818a196432d925d17a9038e0bb805d009e)) (q (ReplayFast.packedGroup 6 0x24c54482b503c2078c52180a707660a9c44a8891031607a44298fdb1e66039c120823d194a12f432c83430caa2b2c3d98b0690f300b444189e090a7024c54481e3056a290c05383b3054e011468381d707d60a1453b83db1c6621e4554833510a6047243cca7701262a240f182b51486029c1d982a7008a075c719887905be2a5c1c288898676047243cc09304e1048e117809315120fac15a81e103c6217443c8fdb050a29dc64c81b9148638cc091487981262a240538a430f9206e242ec027064a0892091c853024506e60498a8907c63c8c0e58b0d0bee1adc57041238212075c0f180a707660a9c0748895008a278442e811d037a0cd42ef8aa902462bda049c3e30596024c0dc8b0d121a0fe21bfd0cb0f6e43320fec19b142d06e61f1809305960b3c4da82cd14c60b4458287d116de072c52183b714ee06e408481fd13c2042c2a38aa9070a0dfc43c8a9683fb0b2c16789b5059a298c1688b050fa22dbc0eb8a7707e20fac15a8853110607f41a18247160d07f60f081e303f9220e015803123da2b2a0dcc5e5076e26d40eb8a7707d60ad40f081e310a606e454b833b023a1f54928887d110e06f411e80d704f906e61f58a77056a26d41db80e913c2214c1f881b9142e48b40cd861710b6003c0a741b98bca0edc0eb81e100de09f4441920724a2486c0dc833502aa2aa443cc2df1579214e1c6838b06832c2c8168a1681d307840f1802d0682151c11e838506fe21e454b8abd11320b7c1878aa881271834429860f0c1a0b3c4da82d1160a12fc1668a6305960aa41f883eb01d248b44da81e103c61894049800f193a3d2a074c60f0c1a29dc53183f107d60ad40f081a1142e01bc1c5827d1112062c074802b193b00b40a789e090a70dcc4298c9c994f17dc57086b715120b4464fc6af160932761f58373034605e264cc37304e1325e16e80f2992b277c553810b147d13e627c82ec99271b3c27380070c9631e2648c6cf09d132361e082d107f9322e35286a10742171c12a4c878c6a321623484e909d6171463fc5570f31222e2de84dd111531e663c921098fb018c237845e8f0315e4346878098f70d1c1a6870498f310a43f684e898ef484421285571cf131d62be882e98e71b4406d4c7185421f22637c875230d31b631f8c8e97b309ec5b745a58c8a2f622c0c3af0b49088e1118580886b008421a48518806214257dc15115f51cd620187348da7100c369455180ce15422a6c6310a99151e16285468a7b1f2c29e4be388a62f8a5d9c021176514261f88508918f078c4634b778c862dda610c63f184131ae2058cf4863b195418e47298daa1ca2634c0271a2506560eb819498cf15b40bd4c6588120032630c96d195206c262dc645244900d6217823b0069316681080111e7522be32a88ae971700545c54925804a249262ac25f18a700441034b778012002c5bb4c4f914e45e2623c28f04ee1a94351848301c5310e27884ef208d30fe204926a986f1eb43544c35852a1aa2619c28f121930b66ae8c2d02aa322a5ecc6cd17b130c63ce8c308e6723c446084ef0e6530c613d86a8931b08d449a44359cee26341258ced050a10d222bc40108ad1f9e17887e6985f1da487c41d383a607540814435886a0ff2615c2f1020d30a646088f10e65260e2008982984b185c2dd4b778ca62dda610c6cb0eb21c0a60fc6d121ad307636b86510831306e2be857b225925de2788976983315f48964c178d1243f24aac9550e3d30563d686a0928345248b98940906320c43f54c138f6e1e025fbc51f17ed1156278840111e2230445580b308aa1052607c1e303c241e24bbc40112ed301e149836904ed30162bd8cbc980717c41f34bf7861a2fda1aec30306b92f663d68bd892d310044b448318a3e20c2494c3cb095520c641888ef12512f6638587050de62f62600c295090a1a925fdc689194d2f463448bd091d723ac8ce4bf98f5a1c2a5fbc5791c1a2afc26d4bf3826a045a5f7c06900ca3ff25f5c1a702d51cc62bd89450e612f963448fd897c71a2c34490ac92b30bc44ac870897c321140b44bdf89de02925eec57b22052d561478b5497b71fc40d84bd98ac2142a5ead1bb235a25025e9c5f107f128d62788732925328d44944ac180ca069c08c91b4905f01940d38ac123690466417811897a345d44a98e0c976726345d94bcf826a0bc40824bcd885e08dc0d88e5d1c852f263ac873c977315fc22f4bb5834e1edc5294bb39cee32b41258ced0456081c16583c1237a0ff25bbcb77049a081c7958204975b46f401d4ba1877e12aa5c5cf01051a2052183c30704112e26385870306a635d24adc1e312b52e0e1e48e2696fb10040f191b296eb10bc2a94b6d8c7a3eb25b5c4f522ed2d9609a81049223191448848a3914610525a6c1e11a69166e2cd8468928308d44a040b78d1202da5a1c68921b52cf60308f72967724348ec827b0542339259ac87504212bee084809f034e2bec51e4b31834e28f2591c1e303c2430a57dc5f7038d117624b845c95af10048d94ac1904605aa55fc8ef12a9291628f8576946b057c26d473180d21cc2519c4f3234128ae1a6861294370ef40e4489d913a1fd250cc4ef0aed28160328f9493ef17dc0e44989901601f24c2c06103c20bcc632498380c200124c0c19b12ff0e5470f476d80a61db402c497d89e2) (q (ReplayFast.packedGroup 6 0x27841b5827d13160ff4142825104ae051a078caa905ce024c1b58a97066609f401c809f1316078c0ea80f116d20ff454482b5050a0a9c53b8251008a0e1416d811d0fa22c12078caa905ce024c1b98a97066600e404f81e10096227c44d889323fa0384544826f14ee09441c2835705ea0bdc58380f90dc6285c3d28b0a81c30fc40f182a705720af415d8a63160a26d412e84d30c35024e1ba836b07620ebc5868a430bf20fe2025c36b06e6078c416830f1486042408781c90be62bda01cc04b01c200e417f827c80730384554804b007206e4049898b03c603c455e83cf074a066c17d83fd078e0f246838a43161a07443e5833913c20cdc0858123061d0ce63e581d115522af41d281e306c22c1c19c87130622048e44d889910c20474091838306810d862b4846b06871b5c177419b81c20b9c078c0e1009606e4049898b06d609bc1fe82fb04a209241aa89e10126262c1b583fd009603840dc826f05f6094412d8a9714ee0dcc0f18649096603c44da819b142e01bc07c8f7c84a3080c0d4c63105d5038602581b90126262c1e082c307fa0bec1a480e104a22af2070c09303720f044c5804b05860ff41a68b070f9e0c5c0748a4305f60d2c4f08a9700720df41d480e1035221841af42c386ca0a2a13ec36505cd06a652181d103720f0402580390126262c1fe833105f60d341a48a97160e07f458581a904a309bc17281f59ace06ca0d4ca431a0e2af47928155142e173c0d040e9878207340e2860d06e605e413b8f251031012e0f081e301d23f6c02582511bb60c94193826915ee3f247f2851f1fc1012e0f081e301d23f6c02580931316341c52181a91f920c9401382c302520d941fe831b06a22de20d4c0e903c2341c7e68a431c5e078c7ed8e2b009600e40dc8093131606a40fa83fd06620c54554810b13c20d641a88355160e2a5c531827d06fa0e1455e826f14ed09f60f081e30faa486c450887d23fa221411f82f70e960c420fec1e107121b8c6e5921a83eb03a40f08d071f9a290c1b28abd02aa25fc50b40e98096024c4c581f501d20c541fe87d70126012c4c581f501d20c541fe8365037208545318327064a00e454b833b03fa071470f817883fb0d9455e837b03c2341c52181d1075207f490d886102460d8450b877107460fbc7738b0c83fb3a1c0d38e6e81d307d402580390372024c4c581e1155209446838a4303a20ebc1a1836504de0ff453b8331105a227c44d889910fa221c8fe80e9152e0e1408e827d05ea3a1c035817f03f903a619883af03c2078c1a88353069e27845838a6302161f3c11e823f01d200ac32e89b5043a2c121a1c1f504a2290c683804b01260b0a196c6d70db60fba161cabd1552262c0f082ef05ce18d436b86db07de2c3416183fd07360e7450b8ee702aa421a128caa90096024c4c5825105de0b9c31a86d70db60cf458682c3058b1f5c1fe42c383c20d441a991bd13c22c1c01380210e263d3c83181352045094602581b90126262c1b9836523d2326c79183fd048618442fb8b0d0c36327c57041f5809606e404982b283af1f5c17340d98b9e0952025c1b903c2078c1ef836b078e0f0415683c9157a341c5218c0f161a055450b88b110a63b9c8664039837207840f18039136a0b0453b804b03ae0ab47ed80d9052a3e620ebc039136a0b1453181b9058229dc137804b03ae024c4c581e103c622a41fe829105ce08547ed80d91f31075e1a7834905cd02162e4922c809700e44da82c1051e29da01cc093131e012c58282c3058e29dc531803903ea0a345ae80f0807306e4137898b0072085415688a905cd00e604981e103c600e407882630d9202141aa8a97142e278407c901e8073263c01c80410019012e04984d301e6213c10e898f0126134c079800f233606e44c581e103c60dcc1b2836b04de47a41fe8a7714860afc531804b0692094412d89e11552042c82c41b9951206e415e82bb160a0cb44da41b995120d0c049898b03c2078c0dc89b50b9a290c05382a7112207a444281d706ca0dac1fe8331105a2aa41a4834b14c62784016823c905b0cc40f1830f06220444085870f15ee27841ac8b070e262c342f88ba08627173c66a81a083af2a240f18343037226d42e68a43014e0a9c4478861008a341c0eb809313162af40918a1704e6214c58587cd07060474198831307f909ce1cf827286272a241a185cd1486078c0dc89b5014e0a9c4478861157a048c50b8891110a011468381d707be20b45548313157a214c58587cd0706047419c8337160e091c4f048538b9e213c0d0482d951206e44da85cd1486029c0f081e3063e34ec7ed45cd951206e44da85cd04f10c4e55481e302120c3c18982ef06720cdc38786d1160e27842b4846a8b9b0d0c049898b03c60dcc1b2836b23d20ff40e5810906620c5c2fb8aa915c20c3c055889f11260a9a1a1c3b5074e0ecc5868abd14860dcc791432d81260cb20dcc09323b22a240dc8b05065b134c41641b98d621acc5868ae11dda389a0dac37302f1048e0aa838106bd024e09189b505ba2c140498a8907c61ac43598b0d15c24764713412381262a241f582b503c6048c53182d305b629dc64c8b050372290c05383b3054e22540c581b500d601bc0398a1715a609062e681a082470f8c0918241039a0cb46538b0c84830fc40918879045e) (ReplayFast.packedGroup 6 0x1f8c47f8a3f15fe2a9c3898aad06b2277c085905a8317493c62e821880bb170421b85a0809709e402e8ae30096062c09dc2b307be0f841e082ef02760b9a0c5c18b04f10c3e46888c50079024e01d890c809700e415c809304ee012c0b985c3057f0a540d1427383c22c8455889eb1636042c187409384f20ab4154898b05720ff418a8311249e00e4025805d15c6078417782e70c6a1b5c36d832d06a60c6c139809301ca0bdc60683130a7208f462882be847b493c0f0823d09e61b8455690e2857f078415f43139fc641840d3908286231b442ff430f8e26418a162ca3114a627cc51389c513320eac3e583810a8d024e0f08fe7210e4394873906504e6024c81242bf858a288213fc1e1061e288c5358a7b158e055415f83a904fe0d7a187c1e10eee280415d817f1f0e05fc0d38f6a85ef37bc51842c596422b140aa82bb8f6e421215cc29304ed0a9e0f08a5114422bc454f827d81fe3032139c5bd0b76143211ecabb0eee2bca0f4c2fb062a0b9a0ebc1d721de43c4279902683af075c5d1902a83af13d42789104812713cc598405d807209e402582af1316024c0eb823d00ba066c36b82ef068e07a211ec2b113161b6c4868f2705dd0176158805d01b1075e4c5828b05f62da206cca53055e262c0f081e30fae2da41a38351156627bc08590590046030e18b83510251024e15582b1055e262c17382ed1b0a48341968277018607cc18b819b16d2294c563839f02e6024c51140c385620bb419686d10c6248346c282e7055e07840f187d3065e0fa4198834d069603940618a5316422b1c5508a6b163a27bc0e883a90f9a0e0c0fe86e30a8e0b1c8649109137a2b0c7928e8f0505030e17686d10c6248346c2821903c6066c79282070032467c287817301b2030a0cdc1e103c60dfa06cc2190a72078c06c87b720d240c488491070a3e13cc61640d983c643ea061d0910f6e424a025c2790072066c57180c901860abc1e3898b03c2078c0eb8b6900962d7c0df86d70db61b74196905921964334863851f0f6e14e457f404b8bda072406c831706a2493c02588b1103a04ba0ebc1d707d20abc06483c7047a0cbc3eb920c847b17b40df87d701b308646c280d903eb16842df846683e7262c14583fd05f60c5c173419b84f20f1c01c85ed039a066c0eac98b064a009c15482ef05ce18d48de82c4833709e41e382b303170b2c13b41238f6e2a4c72a8a5281c317a42f58a8c81b308646c281608097493c17786db02c101161e182ee8073036457180d9009600e40708044823b0f6c1fe40e186d60d944c5831901c1039e06589f7019d01161b5836501b200e44c5804501c32da450383fc808b0dd40708a89008a0ed41d9819a808b012c1a48a6301c22a2415c834b13c207541a68b070f9e0cc416f8a9706ca0dcc01c809f03c60a9c0fe8045161604741898387142d0386025834905be0b9406c826f03e903660258039131607840f180e101b20dac1ba80e702ee0aec18c90ca81cf012c06c82df152e0dac1b28039013e262c091832906320ff413a82b5131607840f18dc305aa0b5c53189b5160a0cec43c84bf047a039c0c5887e824703641ba836b01c207840f182bb21950366070804b03c2078c09183c1078a0c8c8ec80d88247038409182ed03e6012c4c58347007609da0f9cabd007207840f180e11d563a9c025809f13162a248ec8271074e0aec8658329063207cc53182b9054e2254022818b04e62a5c1cc83fd05aa0b5c4da8b0510f236ea139c37d111107ce02580e103c607848ec82bb21960c641388123131622a4169851107fa303c80f82730522285c0bf8f9881c300e4157827900960c7c18a898b06ca0ff41b98039115e0abc8ec83ef161a2a2419286b70d622b8458282dd13ee2702025c039009603845bc875081c307cc8ec80e103c2078c13e86d704f2432c1b582ba84fb038402581f323b20ba41b582bb04f90bd636e82ea85771c3c0f181e1219a0fbc6fb427d809603840f081e3219608fe36b82ea83e7012c0708039055e0ac4175812383c2078c36b86db065a03668658df72199012e0708aa9007207840f18123055e3a9c755804b157a493c1d290c703e60d3c06c8a6283e7048c01c898b03d31f5c5b440d983c2078c01c82af1d560bc41a882fd13c2432480f84f31a7246841c188e70a8e207c4da8107017a341c521809382aa303a025c03913160d941ba809302ee09bc198835105fa0d3c53b89e114c6012c15f8899023a0e341c58b0b01b2285a0dcc36b04f1048e070803902460d3c4c5827906d6371a091caa915120eb404f81e103c6298c15c8335054e22440f48885047a0c3c07881b906a2048a0dcc109005607840f181470247407c09a89e081e3009411240e1955200e404f898b03c2078c07082ff05f60c0c5b48a8923b20eb407882a7112207a4442812314c60cd411e823f061e0c44015865902121c3c0a3844d13c22c1c08581b88337066c52141238072262c17f82fb16d207cc13a40f185720adc53181f314ed03865548039013e262c13e82e706d6024c07889e1024622440708a8916d209bc1aa825081c3262c0f182a701c20ad41fe412381e2278455482e701260dd454b833303c62214188870f02460d644168b070373290c389819b867a2c32091caa905ce024c0f18a9706662214187810901e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x431c2bc90c523ba17dc06481cc817b00e42b681e306be0f841f882fb023a03841b98d0716be0a2c10c81f305ce4834368834b06920cf43e481e901d2075c28780bd15e22a544d789db1576297c57987cd06fa0eac2a340e186be0bec1bf80e10da245f41a682ea81c30dfc1af811d05f600e42b680e106820a3c1c18349040607a431882770f4e203c1c04383851e0d7c08e834101c20dfc17d803913160bd413b8ea50f4e0e06287838083d30064732411d823a07a21c0c1e303ae2bc45088a950dc62bbc1ac89db01f2403c818857d20550d061bf835f05f600e42b681e3051e192476882030b8a120c124834086ff0d7c17d83e907020954147864906fe0924101438186be1b4417d828f0366097419a435f93160d7c1458ae306ca0dac1fe828507b60dfc12a86d106060cd412c81b286ff00e42b681e30b96171c2348341866e0d02145c0390ada0dcc0bc828b0b9e21521b0c0390ada341c1b9898b05ce1f2413b83c700750d7e14782c313163a7413a82d11aaa0ff21a0c341220e42342bf90fe86830d042be857921150d065ee9092866f1b7427440e1807215b44c581e32212423c2be857f220a440406cc6dd1909012e3798c7e807300e4025837306ea0364070833706823b44070804b06d60d944c5835f07fa0a141ba803901ca3ab419a435f81c20364025837506ca0dcc01c82fb06be170407285a10c9a0a3c76982f486bf038401c804b06e60dd406c83371da20d062df84630b450cde07080d900960dd41b5836506e600e44c581ad066e0ff417d82f506920d041378f1c86833b1c07043378682012c070828500720dd41b283368683281c07043398b7e168a19bc2cd05a20cd40728e9c866b0c0c326820286370ca43a342c19ae614bc1948121230a0ad65dd812c83fb26f426384a883eb1e1c4b8892c835b07d40b040e181c22c8a0c1c36b13160d3c0bb8dc681c30364025836b06e600e44c580e11b06072c19282af01e21d4431a827511521c92070c1ad00960dac1b2898b03060abc4e080e1062a088c1fe82d907ad03860d681831382220426382af00960dac1b2898b01e20b641fe82751c9603820d6c04b011a00e20c1c04b06d60d944c581ad05520ff4061831504de03641ba8373007207f40c185a10b46102c17a82fd01ca0cd423384cd01e603d40cac00f1a09030e18a80270636030c5bc418380960dac1b2898b035a0aa41fe8315066209bc06c837506e600e40f081fd0b42168c36e82f506a20d3c1a982fd01ca48b48a182b509ce0cd423383370c5214fc2af91c504a23b8486d87cb03c20aec19c8a391452266451b89c513e617841608195030611da19cc1a70f6e418a19bc4790f210cd625487c10623131435342b581b200e426e853b0c3e12a4025837506e600e44c584670fda016c1288ee10f960c4413983b7056a29c44d58a5b13ae0e342a34311947a28a44cc8a37138a27cc07d8476856b078460680a91322265407d89ae84a307847f38fc91fca3ccc7dd87b7026a27ba0fec3150c2e18642de85bf0952119c0b086dd09ce0bd429d8353228506b60d6804b06d60d944c58325004e04a442e8355066906b60fe81ad01b2012c1b58365131614d429d86dd064e1ca432a873f044e0d4c4548eac83fb0364025837506e600e430b861f0b4612a423382750d2e2a320d6c0d900960dd41b9835b03c2215c19981ad092a12a426284c702463f9483190851086069c52986b11491048e0f081fd1f92048c83241fd83c241f486d8bb51fb906b60f082b481b3012c1b583650072262c0f085e90bd617b42f381ad03fa036417a825111020c541fe82a9056b2a3470989a11fb9094602580390bd217ac2f381ad03fa2c8a070ccd5175d036602580390bd217ac2f381ad03fa18441b5898b05be036413788a91646089c3298d4901c1036613a860f0072179c025825105fa06b436e87570bda17ac1f884e706ea1e4c2f481fd081603640cdc6470c76194c6c740d985be0d4c3a083f106ea0dac159819b01b1094602580390bd217ac2f381ad03fa0dac1b2898b07fa09d41548b2283fb1b74307836b06ca262c0fe82fb06060ff43ab82850032193c128820483fb1b74307836b06ca262c17a828f03fa0d241fe8251859a0b6c54641fd840619343278756835b0c44147831104a20bec0d6825d0366183c188860d1316012c1ba80391d4a142c12882fb035a0d5c12d8331023a17b42f5861106ca078c31886d11e0203941ee81d714ea28f45788a9515e626bc57781d10f9a0edc16081fc84a3012c1ba8373007217a41888337023a179c2f6860f0ba218341b583651316078c1fe82b5050a09d47528ead0a160b3c1288303245a1d4c0eb80e5029629d451e8a1115e2276c4d78aa515b60e2c3e680a90b010cde1b5836513160b7c0d68349066b370c75641ad8c920a3c101411d86d60d944c583db07fa0c541b5836513160f6c1fe82fb16f20dac1b2898b035a001c08e863105c63adc103826f0492371a08ec98b06ca0dac17582fb02390c4601c85e70bd62c8c18883338dae0c9c32a8746862300e42f685e71646215c2f485eb00960dd41b9888103c20c447f0908121c643945da905e8623078486c80390bda179c42b85e90bd6078418888ff15ba2bfc35b8a84862300e42f385ed0bd6012c1b583651316078415483fd062a) (ReplayFast.packedGroup 6 0x156c40d42dd800e2de411542c585b203da15fc6431a990aee2ab85c70c510ae61e083bb07c20f7c18486d105dd0a9e1e1812f038d0a761ce8254851707240e5827f804604ba13ec01f025109ce12890a118324492128c241226a15fc85142418af615e4855423d8c920812113c62f0d41088e3278204810f021c120421f86e61d1210ac4d3192d044e089882083fb0a3413841f5850a095c10241e19a7a2cd20ebc6d1060613e2089c82b0225068e1cd81a283ab0d2c93441b9868e1eaa0cdc4050fd503d6368863700160a72078c4f31b5a45da074c347121a1ef48ec40e38f5a2e543ca85eb0b7a167a070c03d0f6e07d206cc6d105d902f636e8909236a0c2c4088bcf05d502d62de85eb0c51024e0328bea807300e4049857b0afa446a049d11f0afe445a01cd09f213215e484b40019316000436d837501ea00e48ec8b5f16d100e607a8001007215b41ba86db0f36262c05a809305d20f1413b916904f1024e00091d9016a000401c856d06ea1b6c3cd898b0792024a05ac0b500020f841f887fe816b03d400086db06ea262c05a82ad05520ff418a82ee816b4764000c0391316078405e80e101b2038c091800105ea493c1b580b503ae00040f08039017a03840718123249e0dac1b2856d066e0bd43c986dd09d6102c07480d913160aa413783fd01860d4c17e8bd30aae450c29d819b0f2d02d600081e1007202f407080e30246493c2b6833705ea1e4c06c8653016a0aa41378d8e816b02f407080e303c200e409180b501b203c401f8001249e0dac32a83ef01d22a3470989a081e307847ee40b58002078401c80bd01c2038c091924f05ea03c406c400183c200e405e80e101c6048c36e856d09d603a406c8001055e009406989c10bde2482000c1e101c2038c05e80b520fe3f3484380010072048c36e856d09d635bc06c832701d20aec24b8a5315262ba405385ef03f902d60f08039017a038407181230dba15b42758d6f01b20c9c19280e9016a15fc82e8fdf034e075452940b583c202f486d400181b20c9c192831f062a0c2c0f08039017a038407181230dba15b4275851501d2262c00082a105520ff41f7836504320e6c0dc80bf03aa43848328fe7092e02d20eac57f0f6e437a0dcc0d9063e0c544c582a907fa0d940f08039017a0384071812304320e6c110821f175a15b419b879306f60c9c1f78215064a03a4843900d05760bdc427827f1641048e0919087210215e483f4123a3fe15fc2be90dc81d3036407080e902460c7c19281c48247038406c80e9024617cc4c581b9055a0aa40e28027025e088c31a822b06aa0ff41b281d48447262c39282ef06a218020dcc0e101b203a4091861101c600fc7918a8d03720714013885d045a0b6c329861a8247072c64d8123038e0dac58c832a81d3036407088af067a03a42fb81230ea218d43a280f105d5048e18f8325039103a601282af13162a3406784d305ba186c32987451c620dac6a240e381b2038401c856d23ba11a45ce818301c618d407482af0e8a127c7188275024627040e4832501e21c92091c98b01120b545d783fd023b0c5472540e9807215b48ee80d90306038c71386550ca603a41348b9d01c202f40f084a90c1e17dc42b8123023a12941ac90d303c2088c832857d209d088e0f08c9503ff23fc86c412381d2036401c856d23ba038c5ce84a90bee215c0c18e270caa038405e81e1062a0884111812321b1038e07480d9030600e42b691dd01c207cc0718c2310ad038e06c80e303e710243a2892503fd038e01c856d23ba2e7407184a881eb0d9415c40e3807215b407480d90306477407080bd1316183430785f70bea127c07a836501c60ff40f1c2a91a8d038e199856d04d20c5408e835306b20bac36880e303c6008428681e1245a094415381f30eea421c872906521ce40942798afa83e707845298af3154209f4511411d8ada09a40f081f281eb03a406c80390ada47742fa8333093e17dc307860d04d2060c5ce846901c202f44c581e104f209dc154820d0d3e089c10f8021042e0bbc17380f50da200ec1a98351023a0b142868c0d062608f4139422784ee036413c82a90306262c5d682e7062a375a0f9c11d20fa15f486941e386ae08aa074c0390ada47742f780d9030603a431a81e305ca1d445ce84a8823b0784874908720ca3f9c0d3811c83c7036401c856d23ba17bc5ce87450951060e1b58dd281d3262c01c856d08d203a48ee85ef01b203840f981e306a60d1c1a882ef0306389c078914303961fcc29b41e381b207cc0f1898b007215b423480e923ba17bc1fe82a904f2371c16f885d030614d20f9c98b007215b423480e905d61c94193853883c70d943eb82ec830715742ad898b007215b423480e923ba17bc06c80e105d60bbc1b58e27228603c40e581cd0a7103c6157818301e1075e11388a904e907360138128823b28bc526871314a503a636e80e881b3038405e80390ada262c0f081e3181e43342bf857d218a036486340e9866e2f9c63f40e1807215b44c58d0701c203a41b083c30f9200ec5b740e986e600e42b6817901c20e6c68380bd03c2078c1f08b5f0dba1f2413b83cd08d203a43a281d5039a183415f40e9a19a431c2bc90c481c30dcc01c856d02f2341c05e898b03c2078c10c82e707861f2413b82cb073e0ff418a8317219a)) (q (ReplayFast.packedGroup 6 0x3b24758823303262144205888f001a008c71c8065024e2222447c06b0c46189c00b8dc4824f102c0ef81db0c4a3ac40068095102a049c13d803505ea3b74178809d07b21eaa444c09f0002077c0ed86251d6231a4764823307ee0fcc0158263120a09a46cb80950f821bd4447888890a331a47648da91d1a188c30a81d903ba3be429987f302560c2c01182111c7221d43bdc0650335064e6d48e8d03b2077419482c110a21b5c09682ef1df2008c28a83751c723c2c056c0651229000600080ad001e3762000cc690c4618540ef81d903ba38247648dd9003e09f4428812b061614cc2058193002631948ab805307b238e41178000832738240c983751e1607740ec827d06b63b7420086230c2a007c428812b0a661b747838515061636a47468e5b123213a42768401082622e445d87f1235e21142f0871f0ef6467248ccda91d1a01842b6889083273b74200801f10a207740ec812b0a2a3c1c13e830b1c12013c0c987eb1e15064e76e84010c46185400f885103ba076409585331b523a3403085951de211bc4868e5b04f6064a3d0c7a1061124562be84da9213077c0ed8df10c4a394247fc4ed1b2d23b611981ee91bf077c0ed800f0129234624b868b180922ae0d588a59d1a228672d817f1c11227e23b88749137066c43a44db880a136a44cc47712c5225632386a889b7219426d489397e22e0407e8bf491234674422869c911f077c0ec8b4b01523102444c1df03ba2d9c5d8802d198d20b60ef81dd1059221e0118c64910b11fc3434883883e13a243fc653122521f634587748a7b1c4429e41ab9d9218540ef81db0c4e0fdc1f28e3909520acc15281ab165e02a45ff487988ee31ba37fc6410dfd219600288f090c310042018ee28c0f0014303485588de204a428c1d903ba2142417c82f08c1214e6ee81351cbd214619481289087188c1f981df03b6189c1fb81dd04d6113c6ec8b33170a00b45f6483192a617fa417c8d30d3920b600f8054903b0fcc1f6830903b607742178dd11bca372440e82f31a6219845c9481d89ea372411d842f19621b94666459d8c2a07640ed861d0b3a05d240cc40508063c3a1ecc4031de10d8e72f80691c9900d61ec84090c4e0a3c13d846d0c2a077c0ec81db006a0d8c02791dd02ea09bc40c854b095120661ad840103be076440c8007001e032c05081e101420fcc1f683f707ca38b47428e6d1ca237f40d3817f0299206630a862722ae12a2409c40109ea1e921b1c03504f611b4036836303c310040ef81dd09f21b24215917311da016a000c00103c120260008d3c833700040cd40bd800202f23ffc0011431115e00084568fdf00044bb47ed8002260a3f5c00117a11f8e00088308fbf00044b44455800211522e9c0010ba51f6e0008b748fab000452247d3800221423e8c00117bd1f3600089188f7b0004560473580021cd2283c0010a0d1eae000915a8f4b00048d9479b80022292304c0010c111b4e00086d282bb00040ae4459800211623c8c00122c11dde0008b70814b00040524775800236022bbc0010aed02de00080b68ae300042b847578002338a28ec0010a391cde00087de8d9300043ed469d8002459a316c0012369180600088aa8bff00048ba42a380020a8a2fac00122a11786000862c8aa7000448a4005800200120a6c001029914d6000919886c70a3c7584193800230f20b6c1df03b227040b6407b98d21b741348e010c7500d61ec8409051e100413d846d03be07640c98463052a1a7434f8697006a05446ec8553138214d403d861506c61b740d6407b83be07644e0863b0ca60f744c38411047622ec405807a8a6b00041f983ed07ee0f9429a8dfc8aa73ac401a84090aa6054430a861d06c616822a9c06d080216542a98ed70b9f000466d45538002100413d8d1680f7385403d8e40806b0004200827b07e6077c0ec81db07da0fdc1f28553006a37f4742817304de034429ac8df1c5900d62a980351d190d8e30a83e506ea469c36d87950a6a0bba01ac27b03be07640ed87f702e609bc06885cf07e60fb41fb83e5178a0d8c03d880910161ff443288bb006a247c0f684111e2e3b34117842b22d5173e00084010b6a388446f8df08b9b00048dc45539b9e1fdc6ef85b51b91151e71c8e75097f000441743d9881a189c30e8cb683270a540ec81db02ea0a3c13d846d03be1a7434b85470aa627040118dd900020fdc1f982630c4e1034311844908020f940c98681097e0f6431a832f05d60bc4758915b03763a320c9c3f707e6098c313840d0c4611240ec81db07ba064c2e6898718822fb466581571d09064e75a81931d9d173611d82371d5116ee00088de8aa705b48ee4547881a006c6324537800231d229ac737095512fe31183f30c4e12fa27cc0010aa512fe3288449127912ce204915688ef00043f5444d80022b5a1eed1cf1dfd0f5e25080cc879f15b41ad804e878b128406843b58362251c48543b18c8631521d7c6d1168d0eb62b181488753171428642dd98ae07320d4c24905f60b740d48206874f1864227421b8c6a086c17543a58caa47221c6c5c90f4d011636e83bd00890e1e1a0814a870b00640f48dc304110e0e19388130e510e062f5826886ff19543f7437d84d20cdc2ab85ef0a750d8611582cd04590d7e1a882f4868315742b184e686271b5c8a1833305ef) (q (ReplayFast.packedGroup 6 0x5b60ef81d903b601d40398b2a8133191461b404f814600cc027854b080221646f684bf0ada00b2027c0a300660d6c027856d03be076c04c86251c1e1ddc6f6409986b6185430e8151009e167c036840103be076c10c82f11c12026413d87ab1d61028e0ef81db01461f8c704414d8fc637e2051c1ab1b52028c03180611d21028e30a861d035636a42d180a3080205b40ef81d9029a27040db8e911d463a24237868d0c0e15e474a833709da2df20dbc1ab1b5205b4051814d03be07644e082f90c2a18742d184010a960774482889f036e218478f857b122921863468860913f05b405181ab1b52185430e85a3029a0be40ef81d9138224142008f151232227c78749198a9607640ee857d122b136c640810d177924162a5840103be07742378f150d3a211444f8f0f0afa136c0b4816b00e20434594489f8d92207c000862307e618741f286dd09d60cdc2768e5f0a2645dc32282f10c760bac197c73b065d0536200854b113e11bc7488e3d034e05340bf8e5e913f10041f983ed07ee0f9444f89051d223a8c5d4868d0af2181a482c90508eb152c48a8f0f08ea3c7a48ac54b097e14dc2bd8f14920b38f47238e3f11bf1a34304489f8c2a18742d181b690c315fc30344758afe12fa0dbc33709da11320d5cda91d1a028c20080610d3a2114234806b02da15b4450816881473bac0518e03113e36a474580610b9d028e6d48e8b1dd605b430a81df03b2076c30e8099012a001c05188611dc6168c2bf804f08ea09bc06540a383be076c46f809904f618940ec84690ada06ac23a89c101460a840db48bb8a3e136a458c1df03b2076c6248bcb00e22ce244fc4011db905b60b68edc84731edc52a416d8c2a18741ad804f03b2076c44c81730b46086436e840b00020fcc1f683f707ca119c13b827902da062c15980c7001a333c18484a304ca08e444f801a82cf069c0b3869c913f0f744474899809e18540ec81db0c3a05cc2d0488988022194059487383b2076c0ba485983be076c3f148518d1a37ea417c495105d210e31384a91ad51e8600787a111bd210621584f8905b002440a47f3800e20523f1c29501311e8601a88148d1f076c0ef86248a97000473a447580023a2c71a84bf1ce50f5e019854a847b191c31d418d851e08f2019c3d70c5e077c0ec8033003a189c1fb818d0c36270431183f303ba08e4018826500220154223828f08fe1a92227c47f1aad0f5e0c68033003a077c0ec89c10c460fcc31383f703ba08e4018826500220154223864f2351063617c818d08ea0be40c6800107e60f940ef81d913820cbc36d892f0c76190c1eb418d83be07644e0800107e60f9431a8651065e06321ebc3f307da210217cc409001600c213ec6230c4e113c3df844883cb1b6c0c6c37505dd05661ba924e806700cc6ec4079880a1f8a019c0011cea077c0ec89c11d9236a41ba91d9009e0a84036818d0066165477c840508ee21d4107891d046e08cc7838eff1e123ac2019c04f00da185430e859f07b2493c1858898806318540ef81d90c4e0f5a000c03103b20774000832904fa3762000c1591b5201e41ba804f000200cc0c6c6150c3a1024205859e806731a48ec83f707ca003401182b2800300cc018815900f200041ba88b106163614178890d23b209ec0fd82a1031a3742000c3751b0a000421583f307da20b400887a123b10566000842b0802056441680131db901e603c80010856241441681598062376203cc03100f2007c6ec40798a2a00cc0188001085636a40ef81d903ba04a418581591d3e37a4416805b001e08bc03c8e1a832745cc673415983b20774094830b006200042158da9032621cc4a98e0d1bd620b400781591c39064e0ec81dd02520c2c0198031000210ac0ef8211230e451c11782a100b636ba0acc87510e6254c7068ea302ab018423b40798422018444f403398d23b22018cc691d92216400081df03b607740ac8079006200cc17c8b2480f300ac63483f303be076c1fb815504c61894450800100f200bc0ed81dd138601e41fb8c6907e600ac0aa826303be076c31281d91c12018406b84771c7221d4011868f019501e61fb8c6907e600ac0aa826303be076c3128001085607944cb8e5b1c12018423b86c9032621d4403881f10a201e42368211048a0c2c76e82f5081e30aa0f2c3f718d20fcc015815504c6077c0ed81e48a970dd46f0415582b236a430a83f303be07640ed83ed0c3a0fdc1f2854b165a2cdc0aa815716922d3c1ba85a105822e845a887f31d7a1edc76047f383be076c0f28b2c8a9700040ef81db03ba00bc5bf82f99d62079631288a082b300ac0008c6907e6076c1fb81dd03ca08cc13182f900da152c0178b7f02b22e622a5c06d03be076c5968159169d0be6000823307ee31a41f9802b03ca098c0ef854b005e267417c454b83ba272417cc4770c4618540ec81dd10d221d4108820f06160a8413a827b03d60bc409082f50fe506ae0ef81db08020f6404e8edc824f0c2c59a402d86ea013a000c1271b52188c30a81d903ba38247468e5b02fe064c00085330256008c0d58e38800331a4000802b1b523a340bf88431d9201840ef81d903b6077420586dd035638e4011854b02520a84185914710ea11dc50489c3132e0be401689f8835731a404f81aa824f00040158c691b52077c0ed86251d1a) (ReplayFast.packedGroup 6 0x2eac0ed888489b313f40dd44ab88ce076c23443d58a060f52253ccdf0bfd11d626e870a88c31244214445f88061e42153c2a7039511561e0803a88a318d42734131825604c401ac5630069044e5b281350225111e160852f033205c4134406d804601b220ac5ed0be609a21fec5f9079622bc25543f78d123422187c689092e0c3c23043f38d9e140c1f6c3ed09cd075e11b9170800300040eb40f5800203d21f6c00118f10f960008bac87bb000463b42bb80020aea1ecc0011919012e000804a87af00043cc43d58002324a1e7c001190d03a600080e8816b000405a41b9800206e21c2c00107090f160008b7686c7000430541638002058a1a1c0010a0905de0008176852f000414b429b80020a6a197c00107a90be60008b68857f000475f42998002371a13ec0011d5909ae0008dc284cb000426c423d8002129a111c001119907860008d448077000401d41df800216120eec0010ea5076e0008d5083b3000445441bb800218a20dbc00107f906ae033800483330ca41a1416581122eba0a6c019044607a4321824524221a5c34086850ca2158437e835308d5028e14c82db044502862008415013b458c151408f81e61dbc6bc406d837e2d8c09580358696053a019c26f0d4900c632788b6800336a4000402d880620ba000c54b0002188c30a861d006214ec01680330b4609a47838e8d1de209cc77c8069117500ce01a81db03be027401980310c46000430a853b0a9607640ed81dd114a270c4fa810d142900ce746803503b6077c04e8e0900c211dc019802d0062188c00086150a7600d430e8bab08e61682019c869005a00d41f6861d04aa3c0c323847f0d5209ec7688eb10ed2396a016ce8d006600b202ac013096500b601a81db03be00b404e854b03b238e40d38055114227d202ac02d006a076c0ef809d00aa023a016c035005a005c24880a2805b00b41ec806d0066023e74688a5029a38e2035c4070479015601980a0806300c41eb8035009f101c323915c8063015444c8e8d006a077c0ed808f00d20184018809d1c1100c61ad806b009e00c4707826f0fe5023e77c8f0b080a173a02ac0550dae00d420383f303be076c1f6808f066e09a428181650332194439d82eb0612189400c81ab22ae22aa0d5c03500320fcc1fb826b0319066601a8167880e472a0b2c03502bf101c080c6552395023e01a86150c3a168c23f80550c2a18742d1808f0dae09f401a862707ee307430d83ed0842140c12a9188811f00d400986150c3a168c259884280f715e422f406b903201ac23a80691c7901ae74880671c5101563238034809f18540ef81d90c4e0f1201acda90a963a3403d806b009e3b7401a8401090a05943248055040a080c00882f11bb2396c45081350c5a2044080405582ca01ac02784851c123a3403d8edd08da08bc02a8dd90fb63bfc047824d02be3c1a02acedd009e00d4200862303be189c0ee80bd0022111c02a801d1c7222840a641659d1a01ec1f983f71d62059c0cc808f02ca09920ccc19900f63a340b38edd009e11b40ef81dd00b637643ed808f1dfd066603d8edd009e11b442041679dba01ac027848508da077c0ee8f0702ce08bc0b28ec909f208cc6cc8dd882cf3b74704815f02cb01ac0278edd006a1004000861503be0764313827713820d6c2a384a91a7d057e2a58ec90fbe0c3459a40bd80220afa047c60500d501ee746806b02ca06ea035c07b00da059c1b1819900f601b40b3808f1dba1874313804f09261a3c311806b0dbe144c236854b03b2077427a813511e62f045c7815f1d09023e6e780691bb901ee0358edd009e11b44098e5a80d736a40cc804f1dba00d430e8627092620b4035862307e6077c0ed83f70c4a20540d5807b017a47cc62d845104da184c7908513103a023a05ec03319aa0fdc1f2888f07ba194c159407b8c3a189c027849303be076c31281991dba00d4416806b0802152c31186150b4606dc19b826909da144c28a864500f63bc40f08dd11d0a01a405e890883c306640278edd080211b420a87a5117223040349149235a373c3398e88836f185430e85a303323b742a5862303ba142c0db8f151cbe3a4478788530afa13c45e041b79dba013c23683f307da0fdc1f281b71d4639345d485790e0106de027846d00d21b4c46b81b71e3e1a345dc41b79dba1b4c200804f08da182434684551cd106ae313861d009e124c4278edd080211b41ba86d10dba3ca47898e9b11be3c6a0ccc6270c3a013c24987a11db9059e02786230c2a0764313861d0332124a0b2c485009f013c76e414d8a9618b441181648147077c0ed8094809f028c02786150c4e119c01984a8809f077c0ed804f02ce05340db80a282cf013c0d580a302ce11bc74881b783b2076c625859c835701b403188731d21059e051804f0802001446b8167005a3a442b6816d8d16117a0b3c1d903b64902027c4010146152c00083f303b2076c1f281dd009e018434e88450066059c23781ab02da38840bf8813141a2f5c5c38e45021a042c4598c2718163804197416d8a96069c0b6828f1161059e030854b1cbe38f40bf8165834e05941e781668357100403086c9100e1fb446081ab1c4210540bf86ab00fa09ec04c41ab80c2152c20081d903b6069c0b68bd70b7605fc6e481e11ca105b60ef81d903b605b45eb806f167d)))) (q (q (ReplayFast.packedGroup 6 0x23ce544863d0c6213a4322863111e52a267ce8b6d15122a3406e4a9386ca351c0db4a8d8c8a3ebc11a886d22e6339c7bf4a8995122db2545c35306112a267ce830b046a2a14200863105de0bac1ba82f11f6607bc8b9868905452a163238fa0941b100c5064a7b80ce01947d487011f25288631980111a091ea62008a2087131bb437483890f5129de3458c7c94eb0c2c67081ee94e30d6c4164a6b90d221d43394a63801e319252fc027064a296a312c631106e189252dc6310c5e243e48782ea94a715743e6459f8776167a044c089161d29461a8814e911f176c2a1888e949b0d241a782f482cb09d40b280d0949318c41a5835105d5258e4b182ea948b192431e90d494870d6c2b6809290631d2c418871a947f2e7451f8468893f127c0dd44e389fe149c2714a3f890606ea51ec57d014928e60348a2291cb1a343c847d399ce239449d435586aa47320d5c1ab0fa528de2628466946323e42914a2f8a8e09da514c48307ad289e02f862c88bf01a422f4a238806288623b8734943315ec51943bd877a032a50bc62d10222d92508c40300d211da506c06708ed281e8ee88811b061d12500c58703751c16382870b0ac2328a4fbc30b047d117603382a508b9243e48782ee82df170c0b742cf85960b3c42d49f3847607ba449c6fb05ed038e0718370856b0ad417a480780d2201a421c6dd108503e607c8892861f019c18745058d1a1412189c327062507fe08481fe8a6f101429b479b88021e6a4efc9df116927be3448c12876f01a45dc431b8dae0c6a1c2c64f070906f61db81bc92c70d3c4b148618d9621823f1c6490fc527ae1978c6493c3191c8c440a38032028a0fac01103e924a60088bb28993157c26447a38b821e8a2fcc5f912511166201845893bf0064327866f0f261aa215ac01f0046365c8bf82b493b7009c192812e85230064148824489af101426b49d78ab606ea3e2c2cf1d851e7e25d865f0f8a1e7c21841bd8bca06f24e2c9030d511e562ac84d1037513ee2a484fa87930f241dd8794839717b41de817103951b0e16386c293830eec01d496385a6479a1b8c963121a1b3432287ad0e060d4c1b844938c2e187c249439985ae186a1b8c399051206dc1b8879504f20f2401d47cd8b7e179c0dd4479a0a222447c44265880a1f3211ec22308f211f4132823d23b926f619481990a5e26de04689b492431ca41938655124126d617a86dd04d2365c49e87470ca20e3a34cc5e70a76185c2d140e982b203a434c462586e61f243128276935f15ec3bb49ab85fa0c040db49a1951626dc2668608933311fc32388850abe10a2070c68901c1265636a84ea91d715f44759178921324246188d370ed10a5e0db829704ae08024c8c6491715263e2378efc93171b5c4c3c373105922ce18588b28523063407f8f0c84bf0fa41488368829b097c220814c87e7192c1f9440f8b6212d420784709307100486746f18dee1bc24bfc0270dba0c9449082ea8eaf018c3ab497783be10924a4d1770dde209c4a4496988f206ea4b1c6cd0c8a2fe24a9c23512b9251e2b0838f19460baa49ed24f011a1d02497c0070bd217b4069492d880a0a8a490c90f249d24662c7868e922b140c648473f886e0d0c24e8d6a877f1d0c39f83bf17a5243e1b0822d237a151a3b7c76f1215242627982f31a7122460308890812b0254604809689170a7c245809888eb1b3c3c78474920b18bc31a870891e71ca419382ef011a0c4a46fc49d08cd23362fb80c90ef1220e32585030d9e10844419210917316442a548b780461f1a060c4c7018122ce1788cf0916313bc2e948339066255a455c5e70b450e9619383a49153096410241a9862a06a2452c2fb00752286033868b1bfd227e36d882e91331a242f045638ace158c30f8617084e124a1fec3fd1e4506e61c881b8911f1f6447c852490ef0f9c2f585f109c921ce2f783dc90cb190c1e291f4840f0ee41048207069209aa430c6511791135e43284d690b315ec8d08069080a2192429c4071271210e1c385630efa0d7a420c491042520be1ba882d85da1154177481d8daa13a427385870a4e06ea3d9c597090211e423e84fd037605d4396c5f70fed05d60bd8175072a3a62336c34d0e5a19b43d940c181821daa40ccdcd195617a40c0c485002e221432381810cde157c3b381ba902b1d2c65a85529027125c345846f248511561a3827908aa09da170c2df05c22c0a403c68d0afe1d5a3f9c32106d60b9a3d5c6330f551f8e147818d0f5709dc13a82091d2e0b342a347a5921e42923d0c42f047607bc1b7cb8d0ccd0da613b827506de0da43d047018c62165c38084ea8f430aa40db47998dda1dbe3fd82a28ea744ac39dc52f20dd1c063188597009613a237ec40500c218b2355c4e70b0e077a347c26900960cda314c44722fe0b02313c2e703b209da312c2ed16be00ea311c6db248a03a4288461d859e453a2c2c3cb0b0918561a481b68c170d541314609859e03ca303c46911ed173e21488770841167e1cb81b6800300041d7459d80c61e922a2c357036d03fe16d86791cf503e607c8b9b01f633a207cc0ff01f22e7a27dc4fb111a15122c2c5f9039113262e284c903750596266816486b315a41ac846a8a971b5429584ea8a8f0e441dd81b681eb194c192863f0da203d431d45058af21d5a27ccd6b0c8e) (ReplayFast.packedGroup 6 0x1ec47d485cf122a30842e1858b225621dc85087b702fe289208bc05902061004201910b0c8e08e48948117027206ec2478589091a173c21488cb0c42001c8688f5705e604d43a9906f0e760534185895f064a43d20a6c4030802442c3108f57026a41bc8968129067a1edc57a80fb144a1b7419b8a89233d04e620084032216191c24381150842232c7ab842b0872434409a912704760bcc4f987530e960dba08bc4032252016408184012216191c11c84ed0a02137426f81bb095a121c08a8f57026a04e43a9873b022e10e4362824521a221fc35286a105e643d413d879d0bfa247a08bc40322523bbc77982390802449c3a583fb16122b542d5847110f61f742eb85d9163e17e45274115890e10ec009868680b3040c2008403221608e428a860d0c2214ac2f385f3225614b483783370a06137c894903b026a3d5c02c830d10a643d202cc4010806442c009903b09da191c02c9127128e1d2c4378aaf12961fec37682f105e6486410390d080b31004201910b002640ec22082131082214c0a68fa921ea4344179895d045e016c02c801d02ea3fc430490a1033a0a940bf89fc8207100c81d84010806442c11c8515022a1d24081848d090e06ec3e6852b225614b48378117061a43d436e833710fe251a08bc11710661c72081c1150e921004201910b0c8e275408189dd084210a446585b10856004c8688f5702ae2764257847111c224fc0ad91270476199c34d803682b7196433d867513921b0c4f3415791ee077a081c9d5022a1d242018eef1de6100488582390a02040c4ec81df0bde0f74343828103760c444e14103895e100c20084050a2a13b428084dd09be278c2d585d508e2236443d91c7108e1f7424d8583013e05440ab8103138620840ce855508560a020abc15102ae056c4e3917b13a104562018eef1de61004885840513d20cfc894837d0a0213744f1839d13aa16ac08a83dd13b21754257847111b2471c423849b0b06027c0a8815722fe271a1eec4010806442c11c81df0bde0a040dd8fa9098e01c44c9411593aa13744f1850109da08e408189c3104220ac08a89d903be17bc343828103760c460e78903062104562d584030802101428a85d5095e11c446c887b238e211c3ee849b0b061d343a981a702290e764f4833f06fa13744f184ed080644a4200910b0c8e3bbc7798515083e121c20b83dd10e6274c2e8852b0be244ac29689d90a9e27c43a5906f09621c4c2188117119220a43fa881f0b5e040a1bec4032252100488589dd0dc21b944f689cf06fa172c248829d1f52240c64189c302fe42821bec39d11960c2436e8337068e1e8c177433f8802100c88586470d9e0f5428187030f620cfc21084e913aa179c3e387951f52240c4c9807113850cfe2008403221608e424387cd122908e62018401080a187c29f85590ab6155c2ae82390c8e109c140833f0842004c23f8fa91eae40ec89285290a4e41bc895813513ba274c1be86cf0e061a4c34f890313ce272c4e1879f00de2724162899286fb27a42018405224a44a43a586e10dca449c4f689cf0d260e743428a4d061108e6200840523064434552837d23ba15b42ca8239013e100488a8405221a149c889852920d63b7c76d855d0aae156429f860f0a2a300c3db8aeb15ea2b444f884b109ee29542d9c045039113de20185e30216126c70691c7129e1f648e885b313dd08e62009183080a44341be91dd0b2a445455290950a4e444c294906b0f1a3fac0d38c0304710df68c1837d0802460c202910d0aae355c88a8527222614a4835855d0ab214fc2018c030f6e2b6457a8ad113e212d420785b111ba223444b8433026a13da552c401080a44348c18aa18b2e1a3a1bec401080a4434294852708c60df254fc0190fc52a5e2038bc6916b0a3c45a46d98a060dc22c4c6d90a02162427442e18f8605641ce82e0952b17142854a8985de0e441754091812209da542d1dd1403163c5004a7b890611ec0dd471f861a24745bd871e8823017c0328f7a813b100404e8410933313d405048a9915206da3b3c47f13322eac21487670e7e14322a2d07309de41c21d4d21107521092169c2d30a89296e1b581b6945f06841d182930d4d1aae3188957094223cc35584e892af18c471d48f38de6157c0dd42b185560ac401d8a2e882b105450d48e980ca3db2473c06900ce3da2076c1b705f203b240bc2350d9103b600e80ed01cd1fa61548365036d10b62168f9a8ee710b4319862f0c6233447cd471b8542351a374c7f922e610bc11d860322e11b2620082a30c0245cc8dd81ef04220bc418582f48b6f1a3430045218b1e161c26c8d968a3313bc28f84d6885b2db42168389151218c47d88fab0c8a191c1938faf1f42296c17584ef00420bc440b8f30885b0e245448fab0c8a191c52f8faf1f423e2c3a584ef0a3e313447488e7235e45cc38e830b15290e263228faf11e63ec4544838914be3e2a1c4c63d1f5a1d2c54284011512382c7038a7b169a001423b89570d9221a454a830b10de1c6c28a85210a32365c276844d22c61fec37484130b6e1dcc21687dd0fd20e2253dca7b124a3dc254ac63114b60bac01082f113e63cc2479ca890c620c9c394838305de23cc54a854b02b22a243228631064e0bbc317883707f20efc18983530ce206dc154837e952b1374546c08d0665)) (q (ReplayFast.packedGroup 6 0x42543db8ad90f0e25ac4b98967118a21248b986b902d605a415e84b7076616e41478cd508e2260c7d088e303da07c40c2833b023506762af85591b2d061e01a80cd08e6077c233414b806a355a09ec4ab084903362c3860708c902be14789de8153100c202912509fa00d42108631009a139a020c467006b100c2028041224a01341348035027a16fc026848701a100d60268269027a01340a5804107fe061c2f680350f8216fc09e84910082100c81d90a1006a3fc47d4819d019a05fc50780a9015e265c30489fc830f16fc04392148297100c020813d09123ea426684c10c22186485080351fe240ec0ce817f141e265c05480ab019a326c4fe413d880201048c040878b8a1362022c403080a449201ac041080610148928041080610048858035090e1b745f3804d01a100d61ff8087001a457c00e804d006a0112068c2691b2e164426c4087883e020e0268d96808b100c0208f5720de42848c186dd17ce40ec24881351f5206740bf89c28083013413e837d0fee061c1348d970b1e021c06884cd14021584026827d06fa09a42c78d970992021c23f87f7030e03442668045011201042598cab0589010616c84cd0106010407b404584fa0df402687f7030e09a42c7808701a211fc20090950dba2f9c4b283ff099628041a09033027a034c0068045010607241458fa1033a0ca40bf911307ea075209ec01d19560a0a068c0cf01a2008c2d940a78dba052a044c401039d021e23f84011fd604f4026827d06fa1fdc8bf82690b1e365c26486dd080a085456f8a3b1592177c0e883b3014e150c4d684cd0112280453983410ac20adc4ec8ae7021a1f3c1a2852511fa046c1bd838b010e283a10ac13d04fa0df43fb917f067e02bc3598a4b1956085209ec04d04fa0df43fb917f04d2163c6cb84c90dba061c23f8401080a2a0c5438a2d14fa177c2a184b1073a02a44d184cd14020d042b089cd152204341a2852511fa23ec41f88c9027a10c4015865b043a2a3a1cec4011fd50cfe05780ab133508f635b86b3162d061e0c3847f080209f4026837d12ca445436e82690ada163c11e882d06b60c2c15084010c560abc0bb90eb0632451c88988710f6e47443c3423d8802445492782f502ee1d541a989b50472444a01ac6dd1b2e2eec01a82ea841b1b744164187809a0df411e81870dea365a0c3c27d06fa061c2c791dc830f09f41be87f7193608f40c384cd0ed5061e13e8cab009a09f423f84011fd60cfc11e8f5306fa259488a87f7212a3b7c76d82a1080a3e8406b89a7135a266c25881a7111e15cc0c389a1132e2edc1068e62847b00ac1ce847b04790f7620285db0a4508f623f827d009a0df44b287f7090a120c1ee860f0eaa365c29f84011f4242542028561206606740bf8a0f142a28240ea85db096208f421943dd84fa2a141be439d84fa4774026837d0b1e13246cb437d88fe1004202910c86df157c285435f89fa280219fc9b315be02a4520433da0061edc800431189d61394367879684fb118c0268401080a11fc134910c84d7279c4f886b11399051e2028f59207a3eac20090a3033a05fc50a8a25141217740a3852511f623241358430828f042409a81c913860f840a3426b897612f450e8283132d08e63db823916021c5455a423d9462230a11ccb1f15fa1c5c55741d5942a28943888a1e839f040c342910e835f1edc38f4175890205d20adc01518c9055e2008405221a052e0a5882c829b06ec379881c829729341b2836b04d609f209cc183036d047e32586cf1712170448a41178a02123a081c10316222b3c32f8a688207040c52b865b14cd040e330865d1599037e21d81ba819b100c850903b1f5206740bf89f4818b11f44b440738efa0d7c0a5406f839e271202cc05900de01c45374059941601cc4fd404d8472100c20083ff080a013488691250c8e11fc066853310323eac06290a3175635ac2c681bb03be045402c88df098a131c7ac850d1fe6278406b84a30dee26e44d389bb0cb644ba066c5e70bde1192062c1510806101402691250802443423f823908ce08f421b8533103240f44c08fab02fe1b5c11c804d0a6610148698403224a1004886847f0c8e0ffc31d87bf0caa44bc87b823513f2037c13389e10026045415d8428809b100c200804d018a3b6c76f80cd0c3212b45cb847b212a237c7f5846708d2130c26284c709c213746f38fa1145e29c407e917b020626a44cd89b1134e265c2dc81af0a922274207410388023b7c06b81031416284c4fa8a09035e13ea081c40101f503f655c89a500e2280a066c04d0472280451480cc81f705fc81940cd809a08e45008468818b08e423f80c5140211942f786070375031623f864700b213740254059818a1082026c23908061004885864700b2013424381151eae075407d84210852232c0a484c3087213446448007002e434408f9127019a3ea411d8ff101ae267207dcbbb05e9013602c84010806442c11c804d0a0206ec2968842809b016402684030802442c323823901f6173c3108a5105e903ee02c8a53066d0166201903b00b2040c20084032216045c1ea86d90a0644b409c81151eae04d43a9906f0e7603ec6b7833d025103ee20184012216191c2438429002e18643db8af501fa03ec55181a3144904e6201840122161b6489685030c8e08e40dd848f091a) (q (ReplayFast.packedGroup 6 0x10453f814b1f56055c4d1807113fa0e7c8cf8baa82af05645d740f3806a010453f80cf080a052c7d58401221a191c0ab89e10d4a119c48189fd00e2268c16a84c7175e03cc009876682af34bc0678405080244340708041073229b20a5c0cf0802101440c910c81f71aa407d86a682631b5440e858f09d1025600b809481c313146b540cf829600d42338469009a033c0708075098a1482070c0cf006a11a42c38d0308ce0104200820d0f463b444c180e10d4e1a8413d829305120a54137863d1f42068453f89fd221e01c467289a321d624940cf40e1806a11a4067820d0f46119c07086a904ea03ee31e8d9081c300d41068d0308024254234858700820a4c14a826f1f42068407d89fc819f013401a84690b0e163c2b68467092a052c02084010d9e191405484191e0a445406784c5162a28046a4911309fe1d7c07082390e120d6c22a40cf880200d423384690b0e02a48198d03212a19140208c010d4a3e844c0817f13fa09bc10640a98c96140c23981df0841022600b809a808300d40448041019e02a40a5813100eb191c4f08bab00ea1a920a3c501028e055c1af809502b3131c233415789fa14041eb8268828f165c380826912ee2d6a09fc4230852130c35541318152033c04480350c96140c0c38420821b10e421040a988060224026810d022a033c36e8d97015243d409883ad17761c92098c403015243d402680cf04d204c43598089021a04547ab903b00820a844ed906f026a09ac4ec808d0e8a00fa054c403009a033c6cb8089021a04547ab80a921a200d4239912920760bcc323804112be0c2c0ac8c8a8263100c044804d021a04547ab80a921a200d40678473225240ec179864700822a6c1348d971776279c09a906f137a0b84645410d8112033c020810d04d2365c28084fd037602d42f4823d15c9043604480cf0d661ac40868aeb04d2365c27e80b4821b033c25085e904d103fe24e849e819f10142019125008202244f08403080a449401a8089054211a413c84370f1e17040fb40ab8d4a1a8403ac3a101c9016602c89a9132e01d44cf40a9811200d41484041811200d402080ff048a02a41508403015643d41528ff1021a131426980cf000e0074212864104cd043605580a900820b6c07f8089006a186c140868704260a0c0038130815700d4044804101fe091416d804d0152101406a846708d2190410984c50bd21094210860b04c6001c1a1835f06920d3c8988f5921a640f409782f320e204d44e740418152022401a80ab000e005c009801905060434267841d026201040a380cd027e077c2c784e4828f10147ac90d321ee10147d582a1006a08cc2348a59133a38c4038919f13f104fe05480ab000e02240098017050604342678131054200d406681bb087a351c73d41318542100c87a82a51fe2033c09880ca821b02240558013002e0a0c00380a90542100c08690f5054a3fc406780cb098a04c62fb84a0821b02240558013002e0a0c00382a1006a0ffc08686590c82108402084c5009a10dc5d586f309520d7c0dd80cb0a7e1c1c0a3817104f10436044871b01ab2dcc6b540ab811200d43438035011219bc2af84cf01520a8420184050156449487a8501054a06ec7f880d5042600746a3916c81ab100c1528ff101121014892903b006a3d5c06a906f075a04d414889c90466434206ac52d0046070c09840ab806a022433784cf086e23ca054c04d054200d406a80a90156001c11486531e22119a055c0a9054203540448035110a133c337841b0abe02ac114865307321aa42e38437037502ae044803501522214337841b004a12aa054c2a101aa022401a8403080a44942399129021a091405490d1027e108c21280ab1b5504fe15080890806001c0098229044a3d5c3298655224e328c895823b0e9629a2086c03501120a8406a8403080a4494239810d0cde001c2288228821b133c20182a12252022481d80ab0452089432986550cda449c30d912b07d60fc4051874b061243441798a9c8157100c81d80250042009c7f8803f1eae087483783ad026a2764055899281ab0224201840501aa449423984032252022401a80ff048a4344117903b19ce218c400810d011200d407f824505b608bc36082a10806045434386c5000e449c1368663063a44aa086c403080a449404482db0c361b7443f40d581fe022401a824505b60a841ff840508ce13145b986470502221432c821304a610841418007242613b43798469086e0c2c0dd84a906be0d0c29f80cb1eb2434c81e9131034a1c1c1798147022606fc8384089a3060a8401a840107fe000c202862b08ce11a413c82750ada0d6c04681850e1e3b6c76f910d0296340c36a9115212a04fc46f8a010a7e149c0e480d501122c0456c878714aa2c5c4b985df096e2124291816911f216e43ec40d58d222c5431d40898802460c202910d029644543dc86b1006a119c23482a104f20614681813f0392237c50085270a7e027c36a870f011a2be4525852311fa03540de8157021a09ac2b38569011107262f489bd143504fe2009183006a10148868d03212a061423482a104f2023423385e903963fac25482a5098a43ac09f906b034e29543588a4a830b460c150827504f600d42348279011a0d6c2b68467092a100c2008003080a18ac76d8edf221a444c0a58d03222a) (ReplayFast.packedGroup 6 0x1260249094854f05ec8d6830b126a0bd2024c003113e012485082a705210af627685d2856f000c153c5790d1a17fc8ca80b320250a4680e821d89e20872141c7130e2e33748aa8cd684fb135485081230006421c34685ff232a02cc80642118d1a1f42024c89f0422421485990a121821a348488049102e42e2108d0890422428c44f907d21422f8c850830b0006154c8a4840b0dba08f431d877312de3352135c3370d32365a108c003113e42841298211210242bc85a85b7235a25441788cf121620bcc80a4211a0fa42845f180030c0246b42a9914908160bd436e82f10c7608f44a888ed07123d1466a867f054208448a3426381ba3d12129d0a30093102c0244245800611da108c30d0422415211ec46f0eae311449542399fa63d0c5938f92845313bc10ec45708b2113422d8d9a842b08d40bd4211931a0bd2103c951202d07de237844c83bf08cc0bd41d58db621920e8c1291d9604ba0e7c64b080e323a0e5c6d7064e243a0e4c0030c020a8c02e91ad0ff213b44ac81ee83871b4406c82eb0e0a0d6c3ce8782838326ac06c41bd916a063414786791b29050e0a183a882cf190432881668363101c2514189800606220d0c4f305e6339c3e9895d10ce1c5439c419f8a3e0c345f991c3187506260bd8601061646b449a8cf0830f0ac413c418582ee0dac549417b800625e20b4c0030466154c151914922e6084445988ec82b307d40db41578dba052e18181b2829309a44db924e826726f4134412d8ca631b2095c01307e5046e125802107a6270411241038dba244a07ec0030f3103ce001887881bf06c46548d1c81b71b7420580da81a3192c281891508e61c2c2f384750b82168a067c2f5040e086205ac409094502c600188e4810710fc06f40778bce275a038c003107901be8d1817a80bb000c6694059854e04aa026c4ed10b1011636a84e900962652020c6711125008e3c88003880610040018023221500d65108928805f0d040a440238082100c0018045005e140c894903b09fa14042768023225600d4026864700e20914212828121a2001c009806f1f523d5c02c827b03e221a4433805d104a20e4850810516ca242c61c813320de449c645812b0d8a07040dd4059806a1a94141805880e3000c201864700820114017903b0a06140401a807100ee1aa412a83a30f260e5c60389ff109e42840bf8fa880ef000c201803500e202bc8688045005e140432385031916133c026804104f607c402e80d1214101c601a82910806000c022804d1872428402e864718d6010401785032252008c895803521a207c413d86a50d5219a43d786f1224e1f0c685405d8006100c3238041008a00bc2819129207613b401a886910ce209441c91770dde3ea43ce8c348083100c0018045005e140c894903b05e20bcc86886dd05ea0bb400c864f040d00be04180448047013401180450daa265427384fd016a26d40018403008a1b5423984e709fa265401180b5005e015c32a90f50c5e449c28081bb0b2242842f684ed207644a418582c106460c6402082f105e6483c1c290d0808301048a38875104a000c201895322ee43445c58fa880af1cf45158746805f100c0018045132a008c36a84e709fa14040dd85e9016a00d481d82130ca21cf46b4802f0cea0c6c20180031eae41bc09a89e713b21abc4f8402f808a1b542738995004613f405a86510e8e0c2c2018003006a084c7ab8641207611cc8948245084a434400382f312be248487a4023808a1b54273802309da100c0018035008a40ec23991290082190421c8651048a4344179802f045e339c4318867229220e410786ed21ea1d241d2402f8d8a1a02011c4ed0c3e12b402284730006100c893802f098610ec7ab802300ba100c0018035008a40ec23991290e1e3bcc7778041074a43d411b8d1d14b229a45308a5d10ea21b43a785db07ba20948b988f919ce1f6486885b9185607a2011c42b0006100c893861f0c2240ec0228041045e1c9c64483a521ea347443a88031c8641bc1948741025e04b401183cb1e4630e41fc402f8006100c89384ed0c3e00d4022903b08e644a4020824521a20bcc02e802f045e339c431914919de0e9487a402f8006100c01a824521a2010408184d3005e04cc0828821102245244338cef13e643d47ab80130042015a017c0030806016c7ab823b133a295c01789c880bb184c1c7834d047d01160228003808200d420084050c56033c88680710006278436080e108ce088c21b84951b22434c25482130d7a0abc7ac8927126643dc8b991bb0ce5000e06784050006428c01a8401221a052c07989030f3a09ec0388fab009a01743b887ad2262119c234822304de10dc589878b21a6328481e817f0ed20bcc5128a0b132e27d450a8867129212e441c85b10a8214f4375405d819e1004202910d000600d402e8468800700d40678401080a44340a580f30742240c03882cb04f63eac77d8ef70082100c001859b1ad61a54111903d092a2c4c5c190d304de03f40ab8ff309f2004c0b98f59034a0f1c06b8077016206dc4d489b9137e16e40c4880d066212dc1d5847122e6238c0f682c70235055e6b580c902e503ce067840502963eac07980591206033c2028401221a00d444a4059806a0162079c071029600d4589846680e309d40678401080a443401a80f30426))))) (q (q (q (ReplayFast.packedGroup 6 0xe83e82b701d200f401586370c6a4284153811f046a000c860901b217a1a340c48ce6800742ac3468003021e46b48dd801306be0372087c28305b2043a153c0e921422f8c15b907d046a0b0484f82a700050b0607482b720fa08d48508be30d910ade01e90a484db06547a141c985e20c2c4a9405d8caa4222028c1c9214d00f60158653211200ac01e90a120fa0174028403b84ee00ec13c405197c618d485590a3056e014484a405d8c6a20ba01ec02b0ca6422483e802b01d200f4850865117c618dc31a90a905b23d0c00991571fa60a9402e403da1422f8c32886370c6a42a48559095047a07e416c82390fc2125c152803c830f06140c382188483018c7c84051857a0b647a1402b80560144160815f864e1b5c11f82ef028704441a9836b0fd20a641bf41038c82057a02ed0ab1fa6125c05b405182060b0402e802b21420bdc0f090a900a22f8c8298241214501460138a5f064a08b41158361055a07441aa87e904da06dc5f4801300a2050a17bc31b00b9040e17b802b058242840818344883f009c1218325045a08ac20dc2ad08031fa43134345a15242ac12890a31fa6019c45d9053004e0c9411682a1061d040e081805c864711ac55b835305d50bde0f0802a85830b0402e4291804e072a120c24104c909f617983f484c713cc1ff405d84c6017401586d7064e040411f8a890222191454541018396002c080426380ba091c0154253a32a0a8a0f0c025055e1d447188d9f03c1017602e90a120fa425412982b72155094e854802b21421a2c129820720a607ac7e942538a3e1f543ff84ed06e2429a0a4c5790eed0176851826300ba094c205802b064e1ca40a4811118e60bda127c3270706493c088836b0eba06dc3f4824f06fd09ae3ac830884c700ac123805c84a7103c02e4247864e079202ed0a300ba42520f5c027055e0cac71881e080bb4284015825301d241f420586dd12fe09ac2768c730c7642ac346823d00ba07ac216851b0f4908460338022840f019c5a641eb80421e940e782c500ba20048d690a5214e180c7a1402b805642220c4d1ad058905ee36a86170c1e168c2714123846a0a0c038817b22e60a8418582f505e234bc0f540578bd6015a087d173068900ae015810f0dae01aa088c6d7077e0bba087c291113e106c26a816100564284091907b0072427c84d868d046a24b48b9810f126a0482087c68d054646540e791490dae414406e8cc30616043c08885150e8e1d0c2c282471721048e01582910836227c85081890246107c34684008247135485090870246084484141898522106c01586d7113e428413e90ab0d1a15e416c892d039e0a8c0f79173229246540598207024208fc906830b06320c8c0c48a0d04c608d47eb836501d9081e17882068523227c20d84d5005642841488039213e1a3421384232139109e213909e884705748084291913e106c01590a10522107c85085790d1a07bc47780b308450a4614884278d1a07bc0fc88ef23a2174c66184ed0a2a3084430879d0f6a1e0220bc6d7082d108e3e89018883f08a485f441b883600ac44f907b083e426c11a90a1213e1a34162817b235a0c2c49a823e883f103c84c441da2c60a0a20dc02b0836428c44f907d214242ac34686c9046a429220dc40f2145105e0cc8329077d103e2058598880b091443a4403839e25041414401850645cc852823512a205ec17889f68007000c2db43ff80061dba1fdc003144d0fe6001849887ef000c41843f58006285a0d5c00303550f76001889087af000c23c43d3800622621e5c00310290ece001859c875b000c1fb4155800605521d5c00310110e9600184be8747000c3f543a180061ef21cfc00312b50e760018506872f000c4c240b7800602da1c4c00319750df600185708687000c28e433b80062e9a198c0030e6d0c76001869c85b7000c31642c580061802151c0030bfd0a0e00182a283f3000c2fa41ef800617820e7c0030aa5001600180048343000c2dd4133800607e2024c52f026500ae844800321420b1401590c10d1a421402481cf217a068485c823505b50686850868d050642cc0d080030af21a3411986010bfe077c8d68971061607bc17882e706b614d43c242838006406c17982831e92110431084ed0c0203f48d687490dfe07ba141c6dd05b106867a4862109da17ea015c003058a0cc426a8161063a012420390a10676073c01581a10b6e46b48dd8f430026429411a8c3b23360d0a0d0d0bb046a0682015c003005608cc13390ab0d1a16dc2bc81df235a0c2c0f782f10506129c1ad82e6867f141448b85d286770cc418e82c50092428419f833b21561a342bc82bd06fa3d1a15ec2bd0c410cee0018233067616dc8d6837a86fb057479c433b8466068685f81a120390cc6001831d00920b1419d833f21420c6c85a90af216216dc11a833086f7404c67390a686bf1b74185830d05ea2a241a1830907e229341a8801f22ae19dc3b643459e8a3d1c4918f388687415482b892320090cfe0e780488673140c44184730842179c19c433b8206428a198d1ad19ce405218ec2c500924284843831d0af21a340e7908302ba403218ec04921020c6e36e806a823f140c2398915023e22aa170c87512390b6e30091ad19ce406a16cc0030c0246b41198a7503bd0b1e0018720858b0124160c6db00d5) (ReplayFast.packedGroup 6 0x165c3fb8d03173a12a439685ef02ea0c4208ec49f0f9103de1f88317082d02060c181f3004a30fc1578a0704ea1f2471880e7093a0b5404080f7023a06da261cdcd052a121466a87c51bcd0cae121865306560a6468643fd8986016a0d6c1ad23b9086e24a8da107fa2202045c40922be0dcc0458b6e83e7060c0f982af064a18d413a885d03b20baa0f5c745055e07ac0c2885d069e086a228c37308a11526368882c87cb060c19289870f922dbc01392470c6a0f92140c6d1130d025e00b849105020a5404b8cd48a8735ac21b80e180ea0384254454187be0fac1598e3088a322dc228453f80c2001229ec75f0ad513ae012892088f31254003404b809613aa0e5c0210395105e4d58cf0800f001c49785b301a50cc6297899485bb248439483830caa0c9c1ea8a8b02210b5e19281bf16c6030c16e40d781ae345419841998eb60ea20c8c759077d03963288417024206643ae87590321035606a82d707d6039423c409388fe03340494037806e227c5a1453586e6213a299c6dd0c8a13fc17e87630e1114b6232884e8a570c2c923450580c20b6a07dccab19aa121414a80fa89f311fc5d584370b42185c30c86f30b9d134603a80e11a9112f6151919509e202cc247c5a901411196655848519aa373414a844b8f4603ea209c05f0335054e2be83dc81530c642824093815235aa01bd0d121aa054c8618037113e436c83e857d081213542258f4d0826433c3e88389014a435c42284f10da23164416919b22ae0d6c82d80931fb9112e83e84d5046e112c86781ef00e21f7c1508cd51f35112e44f846508fe10dc5d588df0b4235242254465913e436c25d8fdc889717044f04153a186054c01b44138026123c27c4153a1aa227c20490db02a6433c1c482c50fc246ec4c590d90f921edc15086bf1a3a247424a8f4d20b616d462c919a875b13c4209426796de1f2416582b31b3e0ae49234153913e2dbc3e4898705961b4406a8074806f00dc23890d2828f1ecc2324037a1a2430c869907d006e3f7444f90db09924364314905b07120eb4422830b249e290c3474037a0fa43542048147219e132486c804920b613445938f4d04ce112c11b842f041a1a3c1b284150b0e31040a9842f046e0cc425e87fd021600da268c4d11f35132644f84c921b51346268907c828f04fc2688f9a827f120400b8147027e33f20bfc06102fe0834347831d06b615b45f0452581fe29ec233415382a648b45f6452386320bf417a446581fe1192129c2531d75148627885d28a3b0bc445a450d8afa0d0a120c68b0482008a283c06108b112ae1818219075e0ee4255411982320b6a120c0690481141617e82ea89f7055400144f78d161a2488144bd897a25b2272cd930d45138e63e87ed11ad138603487a889bf11bc4678c7c89bb11bc40344d99f8e0f747bc44d386061c62268c061004500be36e802e899f017c22c44cd80be008a265c011000112ae0d484aa8993083425f868e89830d6c106438198060e041f344bf86b615b41a144bd8b9a21d225dc2a50d1201c225cc30d075912de0d3857f0aa112ce52684b1851e0cd2209c41d082512be2388002895b2f6c0f744ab87b606dc17f83650431129e1b98d070586468a250c6dd0861127e15080b687ef1edc1fb449b85423b1a068c6cf01a1093e329824e8673192c19c4147802e051a03ac47f00e90b3e1f582ce893318c462342bb8c1a0aea247c6470ecd040632a8100855b0ab43f441758b2e05d223ec93d04d110d65108434839719540e5447988fe2252066c47d019911de03188e6876f1a341db400980121eaa148c655052111d6279890888e701a422c44718dba261a235c57f11420e7446b445b91aa0f4a15dc5c105760cda22cc24507a5115e3bb8fdc88a306fc71191a4889b2c9c79d408b837e388c0b9808b234910fe0318a22887715ec03487748863018c2184439848a318a207c651081d10ce1228a6a8863001446b846f18fa3114226442d880e217a1afc06906bd109e0308fa2884b017c7d4442389da0dc42d34405834a319a037c2cb05660f1c03743c98d9a1eb41e443ff8c460142170c07905c10ece24b868b248508f6345823c872f0d6c2b683a4812f187404b437b8c8e1082077c0ef10b5013600b8491009a19ba071c6cd01c50d8617980f086bf1a2c5a6434580d2019459e431b88de13c41d9430f93120c7217bc4ef07fd0ba636284a8812b120467e8469012a1f1a160c4f3072d09460328250812b02ec04a41db802e120467e84690c82076c21242b7802613e2153c2d91e6903ce03280f284db01942264251880a336211cc01f14c508868508051000600f4015822100ba1c3c85582510cae0d0c3bb835b0e8a3f4a110d0a100060144015907d04a21a2c1419173039e452439a88d50eee3f4c31b86731e8608e48ab801318fa4252091c2a5061d017602e90a8821f09144a6405180564284028907d0c6a1a2c1ba890d23b209ec844822105d20bc40994051856e2cec83e4003800603a4850802b17c6195415b907d02464222001d0a101d22f8c8548003056e41f4074803d00564284141917300a2425408f837b01d200f408f907d056e00ac11d86350c5e3d0c00983ed09da404c85382f307fd037639287e710b9014614186350c5e422406e842f04761ba402840dd8c6a08f47c9863704d9)) (q (ReplayFast.packedGroup 6 0xc94013818301220a6411241d9a0ee261c416905306b614320d7c89f006e04f408ec037023a0c940a881af0c6a194c17582f107ca42ac85390a50d120bda0d7c3e5035d0546192802702a207460c181af0c6a20b4175809104ea076411241af864a009c116822b03a20d5420d411d881a41dc09183d30d1224ac477846d22f2119c8298495023904f609e913f035e42a45b7898704f61b4489d8733235a1da482141af835e13c4821413d8486099c02f82a5027a09942b691dd173a12a42fb8d0720250a9634486f91f65099e28c824507a642ac140913c8487147c03284db09ae15f42789044831301847e8410387ca088206bc72505de02440c480dc81230c9401382ad06a20742027cf351eae05247ae403781223fac01b804f01ad00de44f8ffb0d123fe47f980371fe215e44968265068645cc7e5835b004e0c9417782e70c6a0bc4395403782063f2c1f28243006d040e7fc8ffb080e3fcc04b8ff50ca6101204bc51f0d1209941be857d0e963f4c1408ff681230c44048821f054902461888097113e024436b832716a600f4195810304cd0cae4d7912c8123070404882678292442a048c6530c82024420f81e281231a240a4912b07a61f54132826709da15b4139801706e610a404881788623025c188889f05221b5c4c5887f212a4454886906b14e214da188c409012e194c44f8c6d0622150c8864311812e090c44f8653081231b41fc841322264444188906b232a1072121c1830ca6009c192832b04861004115441d8a3e24ec81944138ca61024202cc6d0a850fe6329840918da150c88a41e3829241ba04bc09702bf227c06bc65502bd025e44f80d7012e445488581492219025e06b889f012e44d48929133092e1ddc05b8c7104e5025e429889f01ae070434481ef0292025c2098fa8838306ac89640d7913e0704887910d222a1a24496917307a6078c7a980d7099a3e820f1c8f504f62dbc3bd90948383060c2a1803703c60dcc0e043ef935e00f21bac2a104f63262028c1a106ea014446d8387935e41ba1c0c06500be3e42174c63d05d21a9216ac57f23390abe7ea80611ee9012e2cb804a854b08448924097812e442a133c245141a1092025c6cf00963242129c0170c8e1182128c01707e5087e34591248437283489441ff80be01947c941eb80be28120f0c41d1d05076e2b68474826b2c0c11241238a8a41aa061c3431f610256034842681031a2c3449140804b0abc012821f03d6078431a86530e8a09d4718836b01ce0b540db83151c96258c112405380d20fe201fc0eb001e014a01bc64709f100be04a80e9012a436c0178fdd007e430c040907d006e15fc25b812320b618a486c4037a1a200dc26490d8810300bc133803f812a00bc7ee90db007e41f48bf846b0dba20b4053868f06b6030c2b683a520b500fe04a802f1fba436c81086dd02ea0dcc0d08b5321a200fc5af897f063e0c9c24b838720b60fbc86c87b708b62efc09a8f4c805f025486d86892042102c017801d0a3610b47cd90cf010211c483e81db0dba434401b882d0d1e43641ad856d0979020621690cf0816007428d8f9b0d121b74040898721a2000c0edc57f09c500be04a90db0d1200bc0ed907d03fe436422f8037a1a200dc32c8a45183907fe34484c909a1076e2388094805f02547a690db0d12408436e840b03d602049358987115e0abc82d802f21a2000c86c8381026a15fc03487b70eea11e45e141198a3e046420288ba835f0e742d640f3861a147c07991aa834318d44c3413d89e21f52079cabf1c19025644f809481af00845314095a1a6436c06b809501e611cc83e40f38af21a2409e90cf01e6115a09ec7d10502435a079c98b218643642288bf720b5025606b90c321a6436c81090d1006e02547ee813d20fa01942be80f31112433a079cfdd00ca0a9434490210c82076c60e8f9b21b20944079800507ba1edc117830b12660d6c17386bb105a1b042a6413d812a035c1334095a1a6436c3449021012a433c278813d147a41f204ad0d121b6434c810813d20fa15f404a8f9b0dfa0f748ca835b1466307c416413da1a2035c86190d321b6022c1b9898b04f2416c86c82a103fe06ba06bd0d321b61a2481080d7219e13c409e825321a104f681090d301ae433c0d090da81af434c86d80d721a215e422b90d321b643442bc88af21b21edc10f907d02c201a409e810903fe14e410d8850827b07ac82d40d7a1b6020415b80811fba434c7a680d70ada04f42c985e70bd617b483e88570666019482d88bb21b104f6040813c88d711ac86844cf8afe133a22dc40b0f1224e47cd90cf08b6204a268c45f21a1133e63e884b233912f68ce91e317f50e6e8e88bfa83431a2425e413d834204f47cd41a1802e1c3467e413d899e3f7206bc46923ba11b424084951f36017c0d0866501ad0316347858f018a04f203fc40b22be1b741b98511037e2d7c5ab81730b16068c1cd82f900fd03de1f080f6893f158439e41878d1e163c2c385250a66061a189c1110df60c4a127c655049e0c9c39483330203040444981108187217406182ac887b0dcc2888b5f0fc9073636e8725064a493c5a98a8922f6215c06181cd0a520c24095814e86f7261c11043118d120a8a08bc11709220a5442787a7011107ce0498bab086e11fc26885870a4a13f421e837a82eb) (q (ReplayFast.packedGroup 6 0x50c0618127208a3efc26e903b041a1a3c8cd835b0ada0e948044127824e05fc36e8ff107f620445b582f10365049e27a846f04da201c7fd40c39f663dc40ff80230d1a27ac7d4400580224454096800502a20b1202ec6dd00ba072c061812702964102093c163038605fc7ab9129224e0ebc0aa8237024d070e030846f038600143ed88d7076e44e20e1cf5d1eb61a340e6416382861b740a58fae8187030c82080a70961030e061817f0186058c89483af02aa0c2c43a81c282c7030c030840b08de001418e88d710160edc8ac913d04f60ebc639833502c609d20e6c4d3099d030e32181431f5e3ecc181821906b607347d4868f183a15b406141cd80d215fc19d8975081e07320e5c05d02863e848199111222a0c0c282821910460d6c8ce82d50ada1a3c885405d82861b7436f81cb03a201747bf8f3b208a40fc21781d72076083434787a3051e06cc7638e9d05f60766168854683af1a342bf84de80bb050c27a805d00c2075c0bf8f570f36449a0ebc14300ba018442a405d89ea3cc47d68c6103ae2f341858fb11f1614bc02e41d19f423d4c887815510ea126c68e41cb8286190c0e581d11efe141c82241d189ea07440bf806103ee116489641d19f661a2401182a300d225c47d4820d0d1e30741ad856d039b2fec7d841cb9f42141c88a41c38936451a0e0c6dd0c860ec40fa82ff05f620d40db41bd8d4611ec6a441438dba050c0a4c0150c4a0dcc1618e7f16a607f40a483c1036d050e00a820b0286083414682750fae0bec1b582f9059e0aca0d7c88b093e144a0d5cfeb1fea12b479a40fd8efe03f20cac5791465062636687ad06e2056c04c8c1503f645f42b0850b0c320e620c1c47f0445057e00c83f282b7124c54a41518d1a27ac8854149850a08141668270828746dc146886b0c62190c1008d5504ea0bac1a48297231d04f61a28477214104666ca861b1b16186414e8ed080af183c2f38056817704640ad8cab017634aa096c38103123dba08cccab1a5645346e64117853622a2084c64f0379040e0f582ae82031a0c1ac805a81bb018c7d540d78f920dcc150827704f62582056c647022d017602e82f4807f007401f40a98d9602a204bc619057502462848026811b431c035c025004d014e8c391e111a1014646388f11465010624780a4806f191c00b8491109e0a5421480890d5217241ca8254804f00bc01b86dd00d60c9c5a9806b0caa0c9c01b86dd249e025c1df872900a20d4c156837f008208bc01382f10832000c0298ff080d700dc238803700d6000c0138ff101d211cc7fd406b804e023401b806b1ff102361b1803680d71a3c10684bf1ff501766cb838f08f90146193924f151a09a2027c1a100d500f634783970419009e0d580370dba025c01e8027225a41bc34483250e4a0b1492791ad130e0242013c0ad0d1e0834013808d049e41d201ec097009e00dc01e805122561ca41c18655064e072c08882f11eae1d241a987a104d6449a028c03d012e00dc105868f041a15b42cb835b074a01748548729064e050a01ec097006e00f48968689058a0e74257404f806e014404b80d7009e1b74347820d004e02348359075066621fc3948655064e040206bc09700a200dc06b910b039a41ba06bc037015b1a3c10680270ada0d6c1a19076812f03a401b4051806e03a4028809722160b748954097806e1a3c106856d06b60e94106868f011a165c36e820b212a0174854887f08321ca4193831280a300dc074803d221644b434486dd07a60b14412839d000614445a9885305e20c2c7ab83a32076145447f8b64807b1b74347820d130e15b41ad83a5068642aa01bc037007a3fca01bc097007a449410f8207006d00f601e8037012e227c7f88ffb0a423efa01ec051007a025c0e5912b092e1a2c0a4843b07fe44fa01ec051012e00f402780ad0dae0c9c4d78b53044102b60279075135e040a027d06f052244aa01ec051012e013c056803d2256052489f403d8dae0c9c1778b5306b600f413983a4815b091c31183ef2255013e01b8097113e013c0968211224e22b481d4051815a042431b8635012e06840ca822103fe03740288387025a0c9406b40dd81ba22ec0f28c1a821302b40108037012e042444f81c1027a04b419283e50546243c11091950da2313a084c51f113e04b4011857700ce0422056c0ad0232025c02881a1025a08843bd81ee823302b408c8097113e107c09ec1e320ed0466056870f006e025c44f804f025a070416282a3029246b44b8912720de10bc11d89f307961edc52f82f1038644a206ec51f06160c7c18a83a104420dcc3e481190552019c02f81b704be3ea2056c0dd012e00dc056812d8d120702084c4f1207502b628f81c103de1ffc056821b0502088206ec51f012e079436d830b07420dea04bc09701ba3fca013c3e5004d0376084809701ba0f9483840dd812e227c09e409181220372084c097113e042489a81830d120b148d6839d214604743e48b6f0b260aa43bc827b1c4604b209ec13d00ca428a09ec4592269009e013832503a104b60db81f1062a0bc4923411d8f92341c46691dc812f057c09e80371ff2227c7fd8409012e076408e40978d12147c04b87ff1fea04b47fb413d806e227c09e81af20ea0f940a890a8835f227c01b813d035e076636881d9064a1c9417782fd07ca) (ReplayFast.packedGroup 6 0xf8400f8317028204bc73e8128807b045401e889f00f213da02cd14705e214aa01ec15700b200f208ac89f020f01ac047c3db051e192413a8277057e023c2cf824904060c1408c408f8c920a3c6c68ed08073080c19a803880f3001401e40558d1e023c02a8a0080bf112c13b40558dba029c0ce834100b500f644f8689007a44d4344889f1eba0564344805f00aa019403c87ef031101e60ac868902a2051a02ac68900aa227c7fd403d8d12017c0ac805500d6227c01e80c1041a1a3c1ad856d09b100f602f8159007a1a2403c868902b201ac0838115113e03047c641158d12056444f82391f65041e344889f00be0564106868f06b615b41ee904480bf1a24083805500d6227c08a817500be04147cb4175913e0154035810517c904560ac806b0181041e0ac889f020e05447ae410782b2015444f810702ea42aa083c05502b201ac44f8105203a427c3f790b4810f045400983ed010e1a1a082c7c906e62dbc603884f00dd015644f868b0d1244b402a8689113e063403c91350d1e15b4106835b08122c9c5508689113e42ac34483dd1f6501e644f8f5c80ab0634082898702b21a24035802f00aa03042788c29113e01e43f690aa80f3227c7d940558d12227c03c80551eb901e64c380c102c6227c34490f31f4e427c08382eb06320c5c891807920d9041e17e82c1020d04160ac8689113e18c4368818d020a00bc17882e304ee09ec0f888690fe223bc51a817e831b1a240c4c89f208904160ac868900d6227c01790fd02c60f8419686d10c621a2444f810502ff041c88a8bab08fe076a083cf6500aa4482082c6d109aa027c44f840d02fe13c42da850f04f630a413a8277104e46b406482e5227a0bcc6738d33020e041462f8d2904621f2c1c585e50b0105fe2788c29235a1da489e4163830a09dc13c829305f1056e0c2827905620bb203cc30d0a3e0b8403c86b512a9056644f868b0d1244b20abc89f0d123d720a8c055056d04de2058651026d05360dc811a829714440e48b52828f227c88a41439eae19dc8374127969a43b208bc4692296119a086c80508d1042636a84e881c335ac21b844f012607cc07040fb9f3a017c7f440c199aa03ec2428dcd195617046f384c301d60302071d02908ea43e206fc0df1f9e017c7c740df80c223a206cc13109fe053206ad173017d034e11a8906819b11347df40bf846a29d410a40bd890e0432058c651032102be52481b6814b2eac03a860501a9028e1a78684813314942c38a3e80e303342cb84e909fa051a02ec005005d0046008805d0c9a01c204ac2f901a501ee346807a810319343d68a81053e122c35182570c3501c614d8307015d017612d8b4080b300444f540518c622e2a002cc3300090006181805100021692028c6db06061eb48be837106ba0ddc32480e306da0d9c028815b01320a6c169876103122132028c1e906ae0e12018cd9f0c290016002830300620174147833517fa036412e8a5a80630014368814a800b082c1478649000a09d413b836b006200e410182cd056500e632482fb03b23652018c2c3051e09d432482ab05f20bec101825d036612646a48d8b11bd001601c828f16de26440028071027a00c402880590102310c16d919522f244b2040c57b063a216446984ef09e225f4825868d18f90166850821d203a40647bd8579131d014609e8081004500e6324828f002207d405e8119041100c6002828f16de2644038813d00b2014404a8039051e2dbc4c88071027a192400c88b500623a5c17f822f022e0dac69d82a11136083a04ac991027a082c051803980720b6c8ca80a502a21a348908a19207101460388059051e2dbc4c8813d0c9200141058051003222d401880a31d2e0bfc117811706d634ec150843880a300e4808805121390166002828f16de264409e80950162016401c8fef0eee445a02cc005051e2dbc0b0864913220cbc00c89df116a059c74b810908da123417f8d9501be0ea490881a3022e1b04307855706d60f9c02c81c7017e0cf422e91248163082c05191170162447a051c649051e22d40188d9501462d6204ac649051e42847ea909913be22d42368d950d821172038c28f16de19244c8800515c61f8c13a835b030a006415082fb040608bc04a812700e2083c43a88ef0fbe066c4be806922f23ed2038d0a117c601c2093c08100e1025601c812702860254052868b02a340d402891188287090485041279f4a42641ee9036823b0b0c2538b6f0f920a141e381b7114a491c18b89010b260472074c2c500461fb403190a0814b07bc12280a5012a250a06fcbbb029e158c21440dd81ba4492000c0190001030e0598a332221001636e8987000902be324815880af015c2a5400581d2001400c864f019e000436e840b051e3344057818d1b2a028c3358d8a800b227c0029013212a050c7c990ab01863d0c00884cb214e27ac850846f0d1a2662061c0052156425406190a1024e429406f8157214d037e80984f50936037a093c68f0ada08341ad8643183a0d0c85440c3800a42ac84a81431f2611bc34680c303c24292061c00521561a3484a81431f2611bc8098999214e0c0c10c82c306d6017425981b680bb0a1412c8334800b03a40a186dd0816017400891570996070400280c3227a41047d7812702fe44a2093c68d0861030e205801122ae)))) (q (q (ReplayFast.packedGroup 6 0x62c0b9800f034a43ac27a8112802f06bc098400f8daa003c1f68109002e165c0b48f9c801f40a436a84ed09fa013c7ce80771ea2003c833801901f6018c03890f48033000c87c827d07ea430c1788019019d003e297806d01f60cc42cb90f50ada14bc0368fe9001e21f2027c8b90a0213f40278447002e304405c802880ef22e428086d50106021a027c083037612246794027822a43e2001c093009e000c28183371b2e179c09580270ee2047c19c85a302f60e9a001c0270ee21b3c06a81b100ee0bf428183370ada365c2f3815f04a204ac1ea853b029e024c04a924f02520d6c0d28171000601840b588450639025603b83d50a06365c0d883370bce14ec17e80270ee2024c1288301233e057c16f812502e6000c2d188f7012a0d140a0406180d201847d440778a060cdc6cb86cf0c961c2c38482f5012e156c03b834d0e5e02f425240278d9e140c36c80bf01ea2454273815f0bce009c0b7853a804f13ac01340f5817e1b642818d73152e057c09780f50126047a05fc0bf0db243f205fc89f000a1b3c281904521b6024c0958337017e09447ae856d05e23ecc1198177061605d20bbd24f16a60d6c1ee800282eb00144ae90da82df1b3c06ac19d130e03520b4c43f21e900f601e8402808300f40204161807a133a0aec03d1331056601e84a082af00f40ef414d807a05a209fc03d05b104d601e892c824f00f43ab40a1807a0282091c03d0e61045601e87d0821700f41cf40fd807a25ea077c03d02b903ae01e892a813b00f42bb409b807a0e22048c03d054501ee01e81f880f300f43c24065807a1ae2029c579128a01ea01fc03d075900ee01e82c4806b4284016c061028100ae593800b8c662e2c005400f892e43d2005c00b00f200b401d803f001e00ac075809101ce18e4158817705d900ae2048637005600bc6cf840b113e102413981610616101c0e28a4700a6069c01a8fea80a7102c2048fcb20e2014c8374035807a10240d387231fe1003e01f80790c720bbc544800f06d600d201fc03b00f2102c203840907c200fc07e82fd06a20d1c44f81c50a1e05841398a4713ca2aac576810b024500fe1f884090c6e01e4015840b0c720bac1768349007e00bc44f8161052a019460d8a9914ca079c53c4065881610245f78140807701e431c803b003e0c5c07e82ea807718e403282ef05da0c8401d406580f20192042c03d16990196007836b06ca00d607781b6805b00f4204863700f200ac01a8407022a00bc7f48065024e102431b8079005600b408a80351fd2101c875809d0af6019401a800f026a11b481484f1010a0a5404d4085872a05bc0428aec826b00f42bd8035168a228a08ac02d022a01e41f5828701d6003c42d41158c720454175803f826a0d2c1a4803e826b0ee40078d4b036e0e4c49b411581d6002c1c880fd0a8e0ef40db40fd86a20d3c01f402d805a0276205803521ed02460058090805b102431b8079005602742bd8035005a1ddc7f4402d807a18e4177857b00d20bb41a382b1005a45ba04ec035081243d2048c3c10786032a040c319036d01e631c8986806b18cc31b892900d5000603c8001011e009a010c03d0139004601e81ce8003009c3248ff30002457432a8407078a00d47f5842302b100060138ff300223fac28e803d1fe63fe4013813f1fea3efc00082631fed0046013840d084600440ea81588023009c324811502ae004417880fd1fed004601386cd10ca1eb4324808100220084125815701220f8c1e4814d026904fe013864902e9037e06f814081d345cc06bc03d0505034601e81ee818b00f41634023807a0314229802301a204547f48005058a1b7420591f303421b4c00140c581ae03147f886dd08ca20b2062c03d01ae008c06881151fd200140f786dd018a3dcc21e84fa818b034401180e90c4213f40098641018903a601e80230dba102c09f8fed1ee647cc0d080e8827f008c06b80d1023718f436e840b0c7620b434780550f461b1423d8226822b0b2401340ef850e03ba06dc1b718f6105a06bc0230c7e1b740c880d101ae20b405385410182015422186c508f61a14352876104de041a06bc0db034206440688141027a003c66a884f059e035a068c07901a23fa206ac093067101e601186dd00f1034636e803d000a0a9c01740bf8dba1444068821880471b7408a8fe9004600f4002802f05b20a0c06a8f36804700f401181151fd20014017811b0dba04ac7fb828322e6339c05f8fc0804700f408a8fe9000a00bc08d86dd046a20ec095843d03de3f5c0aa80231eee01a409f8ffe81fb00f407e4115822a009a08dc03d031a3fa40c88ff7113e3fac7fd8ff502360c2c19383f71ff1046e0c88ff7004e06a417a924f02360bc479a8fbf085e13d46da83b511823fe4413829116ca3f2a0c8c4ab004d063601e8005005e3fac40b8ff4809f1b3c027417f898a045a0bac24d07b60a3c13b83d10372080a099c03d0265056601e81aa82af092c6294141804600f644f814100d600f20a0c115113e00f601e8c1681af0eec159403d800a00bc44f815901ae001401e4103820628d4096410784f2351c52d403d820e305c01e8689215500f65a1803d020e030403086891f6500f6219803c82730eac7d0412f85ae009a08cc28f06d104561ed82c3035204e206bc0d7007901e64328026803f) (q (ReplayFast.packedGroup 6 0x40048015000a00bc0168189001e012e819903f057a3cea016c89f208a0004008914901ae45cc04d88d30af2228453b802d1f8a3e1401586731e8100b6000809b11a615e453b91d117f60d6c4278f7e802b003481e8001000a00bc00a81890022452403d88d301ae45cc0048579114240fc7df804b057a00b2025c5792066263c0258f7f00563cea025c6d7027d005600a8027801a40f200ac009207e06240008011229204d48b98005005e227c00a82bd20823cec119891f02ae083c13d830b054202c41384015a06606242bc800100f6234c4508011229204d48b98005005e29dc7df8f7f005600b2006c015001a00040048005005e40fc81980272076227c822807b23a21a3c106856d06b62fec3029042804f034420586dd047a3dfc50680cc804b00ac0858022801b0004002802f001a004c025400d804a102c013800d22ae084c23680e100f6234c7df83b3207500360008005005e00040068f3a809700448a480d722e60004016c6731e75009e0008009000a00bc06b801122e64524013842d0ce63cfa013c00901a23e041d58fc0804b000c01b401580020014017800f818a0002006c6dd027d002604180018282003c035800f0002009c0048925132204f2004c00f07b600b421a8025051a005467d91b7001249ac00687bb042e06dc1b581fc804b003c0138001004a04f2016c1a9001d009e00781a90232003a00cc6d102b60f841f883e916be0bf420b80db06b60d343ce870909da03f2007c00121ea003c87b802d211215ec814802721d601347ce801907ba01061ad8548805b0a0400c4027a052006400790f7000243d403b831b1f39006600790f7000243d487c822921d600642368647004e2a7c31180712185009e00090f5001e43dc87c80271f3a08a487580190c8e11b4844857b2052038c078851d2185006600790f721f2006400090f5004e3e74031800f21ee00b402990fc805b003c87b800121ea048c84480271f3a018c6918379005a05e42b691a123ca05b2016c27b02fa0c3a013c00f21ee000487a80272112013c311806c804f43d42bd8026803313cc814400f800243d400c8003005a003c7ce4019a1d6000487a801902b23e7200cc00121ea003c1ae90c300823fa403380188083227c875804104ee2b8c13d90c3007646b40f882f10431010687e835b000243d436e8987030a42242bf834321f6148c007902902c23e7201cc0e90ed100b60b480018082000402580c11f3e00e4016908c807300ec8d680410072012c0468001019e40aa025c00100a20304025818701bd014605d8057000200e4861813305e2014409b86d50832023c144829300f308341b5808105e9014605d800106c643f487c80510072430c099809112e2035423391dd08da15b405086e7098201e206ac3630176000487e90f9007646b401c90c30ed20354234856d041a0d6c07d40d588c61a3a055c0ab08d102fe23d86c501562e7205dc00121f201441b190fd012225c413d827706b6017c236847b0142057427681310dba139c27485150ada035202fc05f08d1023e13b83cf00be1e8c0de405f88ce017c13a40578002038401c836321fa014431880f509ce13b4050846d0c7a430c05d808f017e187c02b803b235a3524106856d21f20d6c3d186a704f61da407dc343205d03d600080e10c6202ec04780bf0ada015c87c805106c643f404889710072145486180f5041a11b41ad80eb02ba035603c86e101a903d600080bb011e14540708631017e15b430f80570c7a43e41b190fd012225c401d91ad0072430c6a4820d06b61e8c03c86a704f604cc3b486e301ab0df481740bf8c2e203a05dc58f12ae4772047c701000214b404c80de80af1c0431e86310c5e0004070852d06c6011402b85871e0a005c29280de802f161c318862f0c3e005a028c00101c243aa01cc89f00a20a3c13b82750c92029c01c40518082000414782770176060c8778f9f06e600ec02080010fda4232020c051000301ac0008623011d000603580410001014609a916300a203444778a3520510146875889f21fa02fc7ce902900a21b5c4c5882d21120d6c0a940519f3a43ec44f90fd00a200bc01d91ad019e42242be84bd06c20d6c2a490f8819f2dbc140827b185d032614086d1113e11fc5d5810d0c3216f43d8811716c2056a028c18321d6264481485b5019e42243e480510192129a067d02909e226447ce889f21fa2d5447540bf99fa120423485e909aa060205ec16508cd02c636580b080a304740288148817302dc0c78342815f452400840ada1a6001487b409f8326035a04bcd1101ad0256031833e81273cf40ae8f608113094c248884f052a0e340444087807a426a01bc6ad006d020e01e805c80030a3c48d80008083023c1b186491716060c041814103d610442788040810b06e422a40838c922e2c04f812d028101fe41b80ae809f0134875802720524224311852121f9009e02690eb004e0d7402790c280ef0d748618535009e4222026c07f0c4601dc844804d21ed01fe12984ed21fa01fc87b88190ba643d203fc003006d01de31180ac80e3038c036c57921f9013626a8819009a43d2027c0c121ea0d7c02690ea801f2644007814080330214875400f8dba43e4034806721123fa4312851106e62d4c03f802b20520bc45af830b20ce3d4418483df032e) (ReplayFast.packedGroup 6 0x3d6a00fcf5d0a423cea00ec003003a007c10e8008803f227c06888ef003e00241b984f1016631342b68b5720dd007e00680d111de09cc059903a803b000c00e842d113e444c895801f043a413200fc4e1116214848248281203500760018f5f113e3d9c2bc8f410a4203bc7aa8f630037192c00c400d8dba0004003800d00362d4c178830b007646b48dd801c801b03440068001000a114c5088220803b07c41ba914680371b7428840178002114c002801b00d2005a00dc10f0001005e0a58220801b000400286dd0006261c110800d002301840a0400d8006000400290d10dba003409f8f56801b000c00080050dba261c0128220800f017400040038002001401780010012000c006820b018210240b18017002a061c347820d154224642b6835b013200b420a801104f609bc00d8495000e0072008c00104ea017c150846d0021006e01c913b113e02e489e401180d600441eb830d22250046075801109ea452489d891d20e5005600b800302c60fa41f883e10002003444f84090416005432286d1050231cc17e841701b6007c32b834d0f622414086850b06de1a4c0204015802e000c0b183e907e20004004820b0182006c318863d0c4a1dcc03f882d027e00ec1ad91ad003e005413d803903da08d448840158002002401d820b018209d402f846d009a008c589805b0856008429f8014804747742b68022803f0fa41f88031069e0baa00dc0170006058c1f480010012082c060889f003611a48ee846d0906364c74c80ff003e0514013827b04ea3acc589844504c2016a013c039028a143c01d91ad03e207b4178822f046a03e434b9137088a010200fc001018a013200ed1570179006e00d87c904ea09ec2b680170002002410580c10072034401d88ef018644747db87ed2161006e004800104160304001800d002e00742b68163113e0014013882d003e18d423388df0156031c5898d4918ca015c00d4027802e0d6c011c89f0012003401180ef00f644cc1cd91348047002406888ef018644c200fc00104ee20b413d86970c6a00e400f803b235a07b411a9136803f0fa41f0868105a619f200ec01d04ee09ec01c842b0ada444445e9130803b058c1f483e1113e10241b9801f184a112400e91570086011c011860d0906464402f826f0196039c037828a804730942d080ff117d005e00180010012003410580c1113e03840a88d6b08fe191c064849500ea017c360827b0072000444f913b227a3ebc8988f5b0f6e08cc0cf806520e624c40458155214d0036001889f002e10dc782800d0149005e00180170152058a00bc0030c0a005c01d91ad113e058c36b898b105a0c6400f82eb1a920bc41a981f1077e09ec3178d94802f227c20480450daa163c78280990c3e149c00b81310c761584047874105120a4c0428078801b35ac24e864708fe10245d280b50e7e2c5421085cf0d4a15642b28289120a02143a04003801a191400180c9009d007e30c847b0219000e368882d081231cc32280270002082c2a080c1000a000c48c80230cae007c00d8c65005203dc083826f0d4a29ec1a0819d0a5213fc29e401f8002082c060805500a20004105854108f6012423382e9003e014c08340238da220b432280a901b2041c23d8032801b000410580c100a2003403380230236000401d810b17aa4292033c89f0a86013e000820b00a2002406080d701a205048b188ef0205012644f86190c22187c5ce847b0b42119c0538073098e0ff2013c02708f628da013c0010416045c6a486970d8e3b0c13a400d8002227c2a1820b01820014006801b00523192006c06d009e0dac0388275001a1a5c0bf8466801b01b4027836b00e209d413d800104161504083806f00a2012444f8009000a01d4055847b001a183c013844900ce01dc31a867d06ae1a0203bc2eb0646028a038c0010416150444f826f0566017c16884e480df227c18b8107036e0f6416584e501550126000820b0182227c00286dd014e1a3c07080490832006c32b8c65017e28040ce85291b2e0ad42b083170d0a0f64083406d8002082c00280c10c8e006c63280290a8201b4000820b0c7a20dc31880510a82002400282eb06120fc41598d2f00cd01b6000830b062e01ac150810680d702bc8a3406781ae45cc3b481ed1fee08d408590b680af0984080405385120004002820b04de04ea028c001041615040608b6f06e601bc3e4404d8122465406b91631ea628d404940418eca1a12016c6dd06820c5c294827e804f183c090832901ca14c440d81dd1e461d0200ac0870001003644f84a903590026006903b0002001401780270012026c06891d1002a06240168041009e0d6c809857d17f60132027c001000a082c13b827905960acc15c87f2809b1dec7e24041800200448a480d722e619cc0c4802d012246544438f3b0026404c82191790afa0d0c8198041114d00b6809900901e6410a00ac001113e00448a4820b16de1f241b982a1009a24740168015201501360049042805b0b2c15080010022452410580b7123a125423383cd02e60f1c15981bf2011005604581048013002481f80010dae20b41b2836b131610240138005005e227c25180e502ce0244008813f232a452400a8309047e0c2c8c3802d01da3cea016cff71f8e3ef427791791f71005632883190eba0442006c00d207a))) (q (ReplayFast.packedGroup 4 0x3fcc0a6801880130034000820b015a000c89280090d96002c00b912e801700240d8800680130034000820b015a40f489882f3012e00340038001207a44c400486410ca2082c056822f04663d64009844103321a0a004c00d041602b48978235013d001e00680090002082c0568007002a4492003c00d0002082c00480ad000e03440078f59005628347f94009800e000400180d100360084012801f0016008c44f88ef104a002410e803f09e202cc0e9912d1de6050c7f880eb013a15bc2ba8517097612d40694025800e00ac00fc01b0006227c011801f1ead008e000801b0006003c010c00521a208748104007803600840038f7f000e227c7d980d111de04d48b18521146a3ea2003c023000e00045b787c904f60a8401d813323760162011c00d0006227c139807b11a629dc01a4021804200340019124804300347d5801b001a018c23784530002227c89a800509ba01ec0938221101615b40da817d17b201f200ecfa907563fc200dc01d01a204e47f58003221628e484a801b1316006200ec01d0056006c7a9401d81a23fac50680032215006e0008005001e433a00cc019000600347ac802b01ba050200cc003003a0064885842d1ead006600e801b085a051c2bc903301de444432280188037007444f8f531e763d742bc80ef0036) (q (ReplayFast.packedGroup 2 0x224008400b800e191c0018009113e101c01b800b0026455c068801d141a3dc404a8ffa8017000c44f80090002034406288ef1eae3d740ca8f5a801300340008007080e082c056889f226a0024899800b04663d6400991571fe62a5c25c9070801700340048001207a003410580ad113e44d404f84bb2262) (ReplayFast.packedGroup 1 0x2001401780010016000c01e903e80070024000889f000e002c822840d0cb2000c81d80c50095002e0018001000e001400582810442)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37387 : (runProg 6 (evenMask 217) (s37387,get4 s37387 0) p37387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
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
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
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
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h35 h50 h51 h55 h57 h69 h73 h74 h85 h89 h99 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have good : Claims4 f s37387 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3352,Z7156,(R u1 Z13 1)⟩,⟨(R Z930 u81 81),Z4145,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5110,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2461 48),Z6050,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z285,Z3515,Z7404,Z285⟩,⟨(R (R Z1119 u21 21) u54 54),Z4389,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1957,Z5280,Z1957,Z1957⟩,⟨Z2677,Z6290,Z2677,Z2677⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3733,Z7609,(R (R Z480 u2 2) u9 9)⟩,⟨(R u89 Z1340 89),Z4691,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2167,Z5537,Z2167,Z2167⟩,⟨Z2992,(R (R Z6580 u35 35) u99 99),Z2992,Z2992⟩⟩,⟨⟨Z677,Z3878,Z677,Z677⟩,⟨(R u32 Z1522 32),Z4906,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2316,Z5787,Z2316,Z2316⟩,⟨(R Z3126 u57 57),(R Z6911 u74 74),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3413,(R (R (R Z7206 u35 35) u74 74) u99 99),(R u65 Z117 65)⟩,⟨Z980,Z4181,Z980,Z980⟩,⟨Z1759,Z5146,Z1759,Z1759⟩,⟨(R u112 Z2482 112),(R Z6102 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z302,Z3589,(R (R Z7453 u35 35) u99 99),Z302⟩,⟨Z1148,Z4465,Z1148,Z1148⟩,⟨(R (R Z2024 u99 99) u119 119),Z5330,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6344,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z547,Z3794,Z7767,Z547⟩,⟨(R u89 Z1398 89),Z4729,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2208,Z5581,Z2208,Z2208⟩,⟨Z3026,Z6662,Z3026,Z3026⟩⟩,⟨⟨Z721,Z3993,Z721,Z721⟩,⟨(R u96 Z1560 96),Z4969,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2344,Z5856,Z2344,Z2344⟩,⟨Z3177,(R (R Z6992 u35 35) u99 99),Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z179,Z3441,(R (R (R Z7262 u35 35) u74 74) u99 99),Z179⟩,⟨Z1012,Z4231,Z1012,Z1012⟩,⟨Z1860,Z5198,Z1860,Z1860⟩,⟨(R u113 Z2551 113),Z6146,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z336,Z3641,Z7488,Z336⟩,⟨(R u32 Z1215 32),Z4536,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),Z5368,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2840,Z6398,Z2840,Z2840⟩⟩,⟨⟨Z599,Z3832,Z7802,Z599⟩,⟨(R u32 Z1430 32),Z4778,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2243 48),Z5671,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3048,(R Z6762 u74 74),Z3048,Z3048⟩⟩,⟨⟨Z763,Z4049,Z763,Z763⟩,⟨(R u96 Z1603 96),Z5037,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2377 112),Z5954,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3259 u119 119),(R Z7047 u74 74),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3488,Z7317,(R u1 Z199 1)⟩,⟨Z1035,Z4291,Z1035,Z1035⟩,⟨Z1897,Z5242,Z1897,Z1897⟩,⟨Z2648,(R Z6206 u74 74),Z2648,Z2648⟩⟩,⟨⟨Z372,Z3677,Z7545,Z372⟩,⟨(R u89 Z1284 89),Z4629,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2121,Z5414,Z2121,Z2121⟩,⟨Z2958,(R (R Z6536 u35 35) u99 99),Z2958,Z2958⟩⟩,⟨⟨Z634,Z3862,Z634,Z634⟩,⟨(R (R Z1488 u21 21) u25 25),Z4843,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u112 Z2280 112),Z5743,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3093,Z6866,Z3093,Z3093⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4101,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1644 96),Z5069,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2409 48),Z6004,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3320,Z7088,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R (R (R Z7179 u35 35) u74 74) u99 99),(R u65 Z23 65)⟩,⟨(R Z934 u81 81),Z4151,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5128,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2468 48),(R (R Z6066 u35 35) u99 99),(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z289,Z3533,(R (R Z7414 u35 35) u99 99),Z289⟩,⟨(R u118 (R u85 Z1125 85) 118),Z4401,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1963,Z5291,Z1963,Z1963⟩,⟨(R u55 (R u49 Z2692 49) 55),Z6298,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩⟩,⟨⟨Z512,Z3760,Z7631,Z512⟩,⟨(R Z1359 u74 74),Z4699,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2183,Z5559,Z2183,Z2183⟩,⟨Z2996,(R (R Z6596 u35 35) u99 99),Z2996,Z2996⟩⟩,⟨⟨Z688,Z3886,Z688,Z688⟩,⟨(R u32 Z1532 32),Z4916,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2327,Z5816,Z2327,Z2327⟩,⟨Z3132,Z6922,Z3132,Z3132⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3422,(R (R (R Z7218 u35 35) u74 74) u99 99),(R Z139 u99 99)⟩,⟨(R Z985 u81 81),Z4193,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1763,Z5160,Z1763,Z1763⟩,⟨(R u112 Z2487 112),Z6110,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z309,Z3614,(R (R Z7459 u35 35) u99 99),Z309⟩,⟨(R u85 Z1175 85),Z4493,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z2028 u99 99) u119 119),Z5336,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6350,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R Z559 u73 73),Z3820,(R (R Z7773 u35 35) u99 99),(R Z559 u73 73)⟩,⟨(R u89 Z1402 89),Z4746,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2219,Z5591,Z2219,Z2219⟩,⟨Z3031,Z6706,Z3031,Z3031⟩⟩,⟨⟨Z736,Z4015,Z736,Z736⟩,⟨(R u32 Z1575 32),Z5001,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2349 48),Z5863,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3182 u54 54),(R (R Z7001 u35 35) u99 99),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨Z183,Z3447,(R Z7290 u74 74),Z183⟩,⟨Z1017,Z4237,Z1017,Z1017⟩,⟨(R Z1866 u99 99),Z5213,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6170 u74 74),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z346,Z3656,Z7498,Z346⟩,⟨(R u32 Z1221 32),Z4559,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),Z5375,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2891 u119 119),(R (R Z6414 u35 35) u99 99),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R Z613 u74 74),Z3849,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1444 96),Z4788,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2253 48),Z5695,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3052,Z6791,Z3052,Z3052⟩⟩,⟨⟨Z773,Z4059,Z773,Z773⟩,⟨(R u96 Z1607 96),Z5057,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2387 112),(R Z5962 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3264,Z7054,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3495,Z7331,(R u1 Z212 1)⟩,⟨Z1039,Z4303,Z1039,Z1039⟩,⟨(R (R Z1922 u69 69) u117 117),Z5258,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2660,(R Z6230 u74 74),Z2660,Z2660⟩⟩,⟨⟨Z379,Z3699,Z7566,Z379⟩,⟨(R u89 (R Z1302 u81 81) 89),Z4645,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R Z2134 u73 73),Z5436,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6560,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z643 u9 9),Z3866,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u85 Z1500 85),Z4861,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2287 112),Z5747,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3100,Z6886,Z3100,Z3100⟩⟩,⟨⟨(R Z904 u2 2),Z4111,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u96 Z1648 96),Z5075,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2429 112),Z6022,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3324,(R (R Z7098 u35 35) u99 99),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3385,(R Z7192 u74 74),(R u65 Z64 65)⟩,⟨(R (R Z960 u3 3) u51 51),Z4161,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5137,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2474 112),Z6074,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z293,Z3539,Z7421,Z293⟩,⟨(R u85 Z1129 85),Z4411,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u118 Z1969 118),Z5298,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2773 118),Z6318,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z531,Z3764,(R (R Z7738 u35 35) u99 99),Z531⟩,⟨(R Z1382 u25 25),Z4711,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R Z2187 u74 74),Z5563,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3005,Z6604,Z3005,Z3005⟩⟩,⟨⟨Z694,Z3973,Z694,Z694⟩,⟨(R u96 Z1546 96),Z4932,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2334,Z5832,Z2334,Z2334⟩,⟨Z3147,Z6936,Z3147,Z3147⟩⟩⟩,⟨⟨⟨Z160,Z3428,(R Z7226 u74 74),Z160⟩,⟨Z990,Z4209,Z990,Z990⟩,⟨(R Z1839 u35 35),Z5178,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u113 Z2508 113),Z6118,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z321 u3 3),Z3618,Z7471,(R Z321 u3 3)⟩,⟨(R u85 Z1188 85),Z4505,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2035 48),Z5342,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u55 Z2796 55),(R (R Z6366 u35 35) u99 99),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R Z564 u73 73),Z3824,(R (R Z7779 u35 35) u99 99),(R Z564 u73 73)⟩,⟨Z1413,Z4757,Z1413,Z1413⟩,⟨Z2234,Z5635,Z2234,Z2234⟩,⟨Z3037,(R (R Z6722 u35 35) u99 99),Z3037,Z3037⟩⟩,⟨⟨Z740,Z4023,Z740,Z740⟩,⟨(R u32 Z1579 32),Z5013,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2359 48),Z5870,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u118 Z3201 118),(R (R Z7007 u35 35) u99 99),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨Z187,Z3454,Z7297,Z187⟩,⟨Z1023,Z4245,Z1023,Z1023⟩,⟨Z1870,Z5225,Z1870,Z1870⟩,⟨(R u113 Z2603 113),(R Z6178 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z350 u69 69),Z3663,(R (R Z7531 u35 35) u99 99),(R Z350 u69 69)⟩,⟨(R u96 Z1236 96),Z4587,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),Z5393,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6428,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z618,Z3854,Z618,Z618⟩,⟨(R u96 Z1451 96),Z4798,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2260 48),Z5707,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3073,(R (R Z6809 u35 35) u99 99),Z3073,Z3073⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4079,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1629 32),Z5061,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2401,Z5974,Z2401,Z2401⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7072,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z262,Z3501,(R (R Z7363 u35 35) u99 99),Z262⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4337,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1945 u54 54),Z5262,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2669,Z6242,Z2669,Z2669⟩⟩,⟨⟨Z400,Z3706,Z7594,Z400⟩,⟨Z1307,Z4665,Z1307,Z1307⟩,⟨Z2145,Z5511,Z2145,Z2145⟩,⟨Z2976,(R (R Z6570 u35 35) u99 99),Z2976,Z2976⟩⟩,⟨⟨Z660,Z3870,Z660,Z660⟩,⟨(R u85 Z1507 85),Z4866,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2302,Z5764,Z2302,Z2302⟩,⟨Z3105,(R (R Z6892 u35 35) u99 99),Z3105,Z3105⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4119,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1652 96),Z5089,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2433 112),(R Z6034 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3328,(R (R Z7137 u35 35) u99 99),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3395,(R Z7199 u74 74),(R u65 Z71 65)⟩,⟨Z969,Z4171,Z969,Z969⟩,⟨Z1751,Z5141,Z1751,Z1751⟩,⟨(R u112 Z2478 112),Z6092,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3572,Z7446,(R Z297 u69 69)⟩,⟨(R u118 Z1134 118),Z4452,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u55 Z1997 55),Z5306,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u118 Z2777 118),Z6328,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3771,Z7745,(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1390 89),Z4720,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2199,Z5573,Z2199,Z2199⟩,⟨(R (R Z3020 u51 51) u57 57),Z6632,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z706,Z3981,Z706,Z706⟩,⟨(R u96 Z1556 96),Z4947,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2340,Z5842,Z2340,Z2340⟩,⟨(R Z3156 u117 117),Z6946,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨Z173,Z3434,(R Z7256 u74 74),Z173⟩,⟨Z1001,Z4221,Z1001,Z1001⟩,⟨Z1856,Z5186,Z1856,Z1856⟩,⟨(R u113 Z2518 113),(R (R Z6134 u35 35) u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z332,Z3633,Z7477,Z332⟩,⟨(R u32 Z1206 32),Z4519,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2045 48),Z5359,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u55 (R Z2808 u51 51) 55),Z6390,(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩⟩,⟨⟨Z580,Z3828,(R (R Z7786 u35 35) u99 99),Z580⟩,⟨(R u32 Z1420 32),Z4769,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2239 u99 99),Z5652,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3044,(R Z6749 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z747,Z4035,Z747,Z747⟩,⟨(R u96 Z1599 96),Z5019,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2363 48),Z5879,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u55 Z3225 55),(R Z7038 u74 74),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩⟩,⟨⟨⟨Z191,Z3462,Z7307,Z191⟩,⟨Z1028,Z4279,Z1028,Z1028⟩,⟨Z1881,Z5234,Z1881,Z1881⟩,⟨Z2628,(R Z6194 u74 74),Z2628,Z2628⟩⟩,⟨⟨Z356,Z3671,(R (R Z7537 u35 35) u99 99),Z356⟩,⟨(R u96 Z1244 96),Z4619,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5404,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u113 Z2936 113),Z6448,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z627,Z3858,Z627,Z627⟩,⟨(R u96 Z1458 96),Z4825,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2273 112),Z5720,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3080,(R (R Z6849 u35 35) u99 99),Z3080,Z3080⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4091,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1638 32),Z5065,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2405 48),(R (R Z5994 u35 35) u99 99),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7081,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3508,Z7398,(R Z269 u2 2)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4352,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1951,Z5266,Z1951,Z1951⟩,⟨Z2673,Z6270,Z2673,Z2673⟩⟩,⟨⟨Z471,Z3716,(R (R Z7602 u35 35) u99 99),Z471⟩,⟨Z1333,Z4679,Z1333,Z1333⟩,⟨Z2159,Z5526,Z2159,Z2159⟩,⟨Z2985,(R (R Z6574 u35 35) u99 99),Z2985,Z2985⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3874,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u85 Z1512 85),Z4902,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2312,Z5775,Z2312,Z2312⟩,⟨Z3115,Z6900,Z3115,Z3115⟩⟩,⟨⟨Z923,Z4127,Z923,Z923⟩,⟨(R u96 Z1656 96),Z5100,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2437 112),Z6042,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3337,(R (R Z7143 u35 35) u99 99),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3357,Z7157,(R u1 Z14 1)⟩,⟨(R Z931 u81 81),Z4147,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5116,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2462 48),Z6062,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z286,Z3527,Z7408,Z286⟩,⟨(R Z1121 u54 54),Z4391,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u118 Z1958 118),Z5286,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2678,Z6292,Z2678,Z2678⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3756,Z7611,(R (R Z481 u2 2) u9 9)⟩,⟨(R u89 Z1342 89),Z4692,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2170,Z5543,Z2170,Z2170⟩,⟨Z2993,(R (R Z6590 u35 35) u99 99),Z2993,Z2993⟩⟩,⟨⟨Z678,Z3879,Z678,Z678⟩,⟨(R u32 Z1523 32),Z4910,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2317,Z5788,Z2317,Z2317⟩,⟨(R Z3127 u57 57),(R Z6914 u74 74),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3417,(R Z7213 u74 74),(R u65 Z125 65)⟩,⟨Z982,Z4185,Z982,Z982⟩,⟨Z1760,Z5147,Z1760,Z1760⟩,⟨(R u112 Z2483 112),(R Z6104 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z303,Z3591,(R (R Z7454 u35 35) u99 99),Z303⟩,⟨(R u55 Z1155 55),Z4467,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R Z2025 u99 99),Z5332,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6346,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z548,Z3799,Z7768,Z548⟩,⟨(R u89 Z1399 89),Z4732,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R Z2210 u35 35),Z5583,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3028,Z6664,Z3028,Z3028⟩⟩,⟨⟨(R Z723 u74 74),Z3995,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1561 96),Z4971,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2345,Z5857,Z2345,Z2345⟩,⟨(R Z3179 u54 54),Z6993,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨Z180,Z3443,(R (R (R Z7263 u35 35) u74 74) u99 99),Z180⟩,⟨Z1014,Z4233,Z1014,Z1014⟩,⟨Z1863,Z5203,Z1863,Z1863⟩,⟨(R u113 Z2552 113),Z6148,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z343,Z3652,(R (R Z7492 u35 35) u99 99),Z343⟩,⟨(R u32 Z1216 32),Z4537,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2061 112),Z5369,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2866 u54 54),Z6400,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z600,Z3842,Z600,Z600⟩,⟨(R u32 Z1431 32),Z4779,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2247 48),Z5684,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3049,(R (R Z6784 u35 35) u99 99),Z3049,Z3049⟩⟩,⟨⟨Z768,Z4051,Z768,Z768⟩,⟨(R u96 Z1604 96),Z5050,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2378 112),Z5956,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3260,(R Z7050 u74 74),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3489,Z7318,(R u1 Z201 1)⟩,⟨Z1036,Z4293,Z1036,Z1036⟩,⟨Z1899,Z5246,Z1899,Z1899⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6212 u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z374,Z3679,Z7550,Z374⟩,⟨(R u89 Z1287 89),Z4633,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2130,Z5416,Z2130,Z2130⟩,⟨Z2959,Z6538,Z2959,Z2959⟩⟩,⟨⟨Z638,Z3863,Z638,Z638⟩,⟨(R Z1489 u25 25),Z4848,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2281 112),Z5744,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3094,Z6881,Z3094,Z3094⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4103,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1645 96),Z5070,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2410 48),Z6008,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3321,Z7092,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,(R Z7187 u74 74),(R u65 Z27 65)⟩,⟨Z936,Z4155,Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5129,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2471 48),(R (R Z6067 u35 35) u99 99),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z290,Z3534,Z7415,Z290⟩,⟨(R u85 Z1126 85),Z4403,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u118 Z1966 118),Z5292,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u55 (R u49 Z2693 49) 55),Z6310,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩⟩,⟨⟨Z518,Z3761,(R (R Z7733 u35 35) u99 99),Z518⟩,⟨Z1360,Z4701,Z1360,Z1360⟩,⟨(R Z2184 u74 74),Z5560,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z2997,(R (R Z6598 u35 35) u99 99),Z2997,Z2997⟩⟩,⟨⟨Z689,Z3902,Z689,Z689⟩,⟨(R u32 Z1533 32),Z4926,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2328,Z5828,Z2328,Z2328⟩,⟨Z3134,(R (R Z6923 u35 35) u99 99),Z3134,Z3134⟩⟩⟩,⟨⟨⟨Z141,Z3424,(R Z7220 u74 74),Z141⟩,⟨(R Z986 u81 81),Z4197,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1818,Z5167,Z1818,Z1818⟩,⟨(R u49 Z2500 49),Z6113,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z310,Z3615,(R (R Z7460 u35 35) u99 99),Z310⟩,⟨(R u85 Z1177 85),Z4496,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2029 u99 99) u119 119),Z5337,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨(R u55 Z2789 55),Z6351,(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨(R Z560 u73 73),Z3821,(R (R Z7774 u35 35) u99 99),(R Z560 u73 73)⟩,⟨Z1403,Z4751,Z1403,Z1403⟩,⟨Z2227,Z5597,Z2227,Z2227⟩,⟨Z3032,Z6708,Z3032,Z3032⟩⟩,⟨⟨Z737,Z4017,Z737,Z737⟩,⟨(R u32 Z1576 32),Z5002,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2350 48),Z5865,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3184 u54 54),(R (R Z7002 u35 35) u99 99),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨Z184,Z3449,(R Z7291 u74 74),Z184⟩,⟨Z1018,Z4239,Z1018,Z1018⟩,⟨(R Z1867 u99 99),Z5217,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u113 Z2556 113),(R Z6172 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z347 u69 69),Z3658,Z7499,(R Z347 u69 69)⟩,⟨(R u96 Z1229 96),Z4569,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2070 112),Z5377,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2921 113),(R (R Z6416 u35 35) u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z614 u74 74),Z3850,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1445 96),Z4789,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2254 48),Z5702,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3054,Z6793,Z3054,Z3054⟩⟩,⟨⟨Z774,Z4063,Z774,Z774⟩,⟨(R u96 Z1608 96),Z5058,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2388 112),(R Z5964 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7059 u35 35) u99 99),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z247,Z3496,(R (R Z7353 u35 35) u99 99),Z247⟩,⟨Z1040,Z4309,Z1040,Z1040⟩,⟨(R (R Z1923 u69 69) u117 117),Z5259,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2661,Z6234,Z2661,Z2661⟩⟩,⟨⟨Z380,Z3701,(R (R Z7588 u35 35) u99 99),Z380⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z4647,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R Z2135 u73 73),Z5459,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6566,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z644 u9 9),Z3867,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z4862,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨Z2292,Z5749,Z2292,Z2292⟩,⟨Z3101,Z6887,Z3101,Z3101⟩⟩,⟨⟨(R Z905 u50 50),Z4113,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1649 96),Z5077,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2430 112),Z6026,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3325,(R (R Z7128 u35 35) u99 99),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3392,(R (R (R Z7193 u35 35) u74 74) u99 99),(R u65 Z65 65)⟩,⟨(R (R Z962 u3 3) u51 51),Z4163,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5138,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2475 112),Z6076,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3540,Z7422,(R Z294 u69 69)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z4417,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1972,Z5303,Z1972,Z1972⟩,⟨(R u118 Z2774 118),Z6320,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3765,(R (R Z7739 u35 35) u99 99),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1386 u25 25),Z4713,(R Z1386 u25 25),(R Z1386 u25 25)⟩,⟨(R Z2188 u74 74),Z5564,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3006,Z6618,Z3006,Z3006⟩⟩,⟨⟨Z695,Z3975,Z695,Z695⟩,⟨(R u96 Z1547 96),Z4939,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2336,Z5834,Z2336,Z2336⟩,⟨(R Z3152 u117 117),(R (R Z6937 u35 35) u99 99),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩⟩,⟨⟨⟨Z161,Z3430,(R (R (R Z7248 u35 35) u74 74) u99 99),Z161⟩,⟨Z992,Z4211,Z992,Z992⟩,⟨(R Z1840 u35 35),Z5183,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u113 Z2509 113),Z6119,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z323 u3 3),Z3619,Z7472,(R Z323 u3 3)⟩,⟨(R Z1199 u119 119),Z4509,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2039 48),Z5345,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u55 Z2797 55),(R (R Z6368 u35 35) u99 99),(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z565,Z3825,(R (R Z7780 u35 35) u99 99),Z565⟩,⟨(R u32 Z1414 32),Z4758,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2236 u99 99),Z5637,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3041,Z6734,Z3041,Z3041⟩⟩,⟨⟨Z741,Z4027,Z741,Z741⟩,⟨(R u32 Z1580 32),Z5014,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2360 48),Z5871,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3207,(R (R Z7008 u35 35) u99 99),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z188,Z3455,(R (R Z7298 u35 35) u99 99),Z188⟩,⟨Z1024,Z4249,Z1024,Z1024⟩,⟨Z1871,Z5227,Z1871,Z1871⟩,⟨(R u113 Z2605 113),(R Z6180 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z352 u69 69),Z3665,(R (R Z7532 u35 35) u99 99),(R Z352 u69 69)⟩,⟨(R u96 Z1238 96),Z4601,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),Z5394,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2930 113),Z6440,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z620,Z3855,Z620,Z620⟩,⟨(R u96 Z1452 96),Z4812,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2261 48),Z5712,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3075,(R (R Z6839 u35 35) u99 99),Z3075,Z3075⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4083,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1632 32),Z5062,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2402 48),Z5978,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7073 u35 35) u99 99),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z263,Z3503,(R (R Z7367 u35 35) u99 99),Z263⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4339,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1946,Z5263,Z1946,Z1946⟩,⟨Z2670,Z6254,Z2670,Z2670⟩⟩,⟨⟨Z403,Z3708,Z7596,Z403⟩,⟨Z1327,Z4669,Z1327,Z1327⟩,⟨Z2146,Z5513,Z2146,Z2146⟩,⟨Z2979,(R (R Z6571 u35 35) u99 99),Z2979,Z2979⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3871,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u89 (R u85 Z1509 85) 89),Z4867,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨Z2305,Z5765,Z2305,Z2305⟩,⟨Z3107,Z6893,Z3107,Z3107⟩⟩,⟨⟨Z920,Z4121,Z920,Z920⟩,⟨(R u96 Z1653 96),Z5091,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2434 112),(R Z6036 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3331,(R (R Z7138 u35 35) u99 99),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3397,(R Z7200 u74 74),(R Z87 u74 74)⟩,⟨Z971,Z4172,Z971,Z971⟩,⟨Z1752,Z5143,Z1752,Z1752⟩,⟨(R u112 Z2479 112),Z6094,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3574,Z7447,(R Z298 u69 69)⟩,⟨Z1138,Z4455,Z1138,Z1138⟩,⟨(R Z1999 u35 35),Z5309,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u118 Z2778 118),Z6338,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z543,Z3773,Z7747,Z543⟩,⟨Z1394,Z4721,Z1394,Z1394⟩,⟨Z2201,Z5574,Z2201,Z2201⟩,⟨(R (R Z3021 u51 51) u57 57),Z6642,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z718 u74 74),Z3983,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1557 96),Z4953,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2341,Z5849,Z2341,Z2341⟩,⟨(R Z3157 u117 117),(R (R Z6950 u35 35) u99 99),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨Z174,Z3436,(R (R (R Z7257 u35 35) u74 74) u99 99),Z174⟩,⟨Z1005,Z4223,Z1005,Z1005⟩,⟨Z1857,Z5189,Z1857,Z1857⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R Z6136 u35 35) u99 99),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩⟩,⟨⟨Z333,Z3635,Z7478,Z333⟩,⟨(R u32 Z1209 32),Z4525,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2047 48),Z5360,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u55 (R Z2809 u51 51) 55),Z6392,(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩⟩,⟨⟨Z588,Z3829,(R (R Z7794 u35 35) u99 99),Z588⟩,⟨(R u32 Z1424 32),Z4773,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2240 u99 99),Z5658,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3045,(R (R (R Z6755 u35 35) u74 74) u99 99),Z3045,Z3045⟩⟩,⟨⟨Z748,Z4039,Z748,Z748⟩,⟨(R u96 Z1600 96),Z5020,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2364 48),(R Z5887 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u55 Z3228 55),(R Z7039 u74 74),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩⟩,⟨⟨⟨Z192,Z3463,(R (R Z7311 u35 35) u99 99),Z192⟩,⟨Z1029,Z4281,Z1029,Z1029⟩,⟨Z1891,Z5236,Z1891,Z1891⟩,⟨Z2645,(R (R (R Z6198 u35 35) u74 74) u99 99),Z2645,Z2645⟩⟩,⟨⟨Z359,Z3672,(R (R Z7538 u35 35) u99 99),Z359⟩,⟨(R u96 Z1245 96),Z4621,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5408,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R (R Z6533 u35 35) u99 99),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z628,Z3859,Z628,Z628⟩,⟨Z1466,Z4828,Z1466,Z1466⟩,⟨(R u112 Z2274 112),Z5727,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3086,(R (R Z6853 u35 35) u99 99),Z3086,Z3086⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4093,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1640 32),Z5066,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2406 48),(R (R Z5996 u35 35) u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3317,Z7082,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3510,Z7401,(R Z270 u2 2)⟩,⟨Z1095,Z4365,Z1095,Z1095⟩,⟨(R u118 Z1953 118),Z5267,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2674,Z6272,Z2674,Z2674⟩⟩,⟨⟨Z472,Z3721,(R (R Z7603 u35 35) u99 99),Z472⟩,⟨(R u89 Z1335 89),Z4681,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2162,Z5529,Z2162,Z2162⟩,⟨Z2987,(R (R Z6575 u35 35) u99 99),Z2987,Z2987⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3875,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1519,Z4903,Z1519,Z1519⟩,⟨Z2313,Z5779,Z2313,Z2313⟩,⟨Z3119,(R Z6902 u74 74),Z3119,Z3119⟩⟩,⟨⟨Z926,Z4131,Z926,Z926⟩,⟨(R u96 Z1657 96),Z5104,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2456 48),Z6044,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3339,(R (R Z7144 u35 35) u99 99),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3359,(R Z7173 u74 74),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R Z932 u81 81),Z4148,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5122,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2465 48),Z6064,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z287,Z3528,Z7409,Z287⟩,⟨(R u85 Z1122 85),Z4397,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u118 Z1960 118),Z5287,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2679,Z6294,Z2679,Z2679⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3758,Z7615,(R (R Z483 u2 2) u9 9)⟩,⟨Z1348,Z4693,Z1348,Z1348⟩,⟨Z2176,Z5547,Z2176,Z2176⟩,⟨Z2994,(R (R Z6592 u35 35) u99 99),Z2994,Z2994⟩⟩,⟨⟨Z679,Z3880,Z679,Z679⟩,⟨(R u32 Z1530 32),Z4911,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2318,Z5813,Z2318,Z2318⟩,⟨(R Z3130 u57 57),(R Z6915 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3418,(R Z7214 u74 74),(R u65 Z126 65)⟩,⟨(R Z983 u81 81),Z4187,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1761,Z5152,Z1761,Z1761⟩,⟨(R u112 Z2484 112),Z6106,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z304,Z3594,(R (R Z7455 u35 35) u99 99),Z304⟩,⟨(R u55 Z1167 55),Z4485,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R (R Z2026 u99 99) u119 119),Z5334,(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6348,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z557,Z3800,(R (R Z7769 u35 35) u99 99),Z557⟩,⟨(R u89 Z1400 89),Z4733,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R Z2211 u35 35),Z5585,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3029,Z6668,Z3029,Z3029⟩⟩,⟨⟨Z724,Z4007,Z724,Z724⟩,⟨(R u32 Z1573 32),Z4981,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2346,Z5859,Z2346,Z2346⟩,⟨(R Z3180 u54 54),Z6994,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨Z181,Z3445,(R (R (R Z7264 u35 35) u74 74) u99 99),Z181⟩,⟨Z1015,Z4235,Z1015,Z1015⟩,⟨Z1864,Z5207,Z1864,Z1864⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6158,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z344,Z3653,Z7493,Z344⟩,⟨(R u32 Z1218 32),Z4545,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),Z5370,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u118 Z2878 118),Z6410,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z611,Z3847,Z611,Z611⟩,⟨(R u32 Z1432 32),Z4780,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2248 48),Z5692,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3050,Z6787,Z3050,Z3050⟩⟩,⟨⟨Z771,Z4053,Z771,Z771⟩,⟨(R u96 Z1605 96),Z5053,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2385 112),Z5958,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R Z3261 u119 119),(R Z7051 u74 74),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3491,Z7319,(R u1 Z205 1)⟩,⟨Z1037,Z4296,Z1037,Z1037⟩,⟨(R Z1919 u69 69),Z5247,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6224 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z377,Z3680,Z7551,Z377⟩,⟨(R u89 Z1293 89),Z4635,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R Z2131 u73 73),Z5417,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2962,Z6542,Z2962,Z2962⟩⟩,⟨⟨(R Z639 u9 9),Z3864,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z4854,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u112 Z2285 112),Z5745,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3098,Z6882,Z3098,Z3098⟩⟩,⟨⟨Z883,Z4104,Z883,Z883⟩,⟨(R u96 Z1646 96),Z5071,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2411 48),Z6018,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3322,Z7093,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3382,(R Z7188 u74 74),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨Z941,Z4156,Z941,Z941⟩,⟨Z1712,Z5132,Z1712,Z1712⟩,⟨(R u112 Z2472 112),(R (R Z6068 u35 35) u99 99),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z291,Z3536,Z7416,Z291⟩,⟨(R u85 Z1127 85),Z4405,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u118 Z1967 118),Z5293,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u49 Z2698 49),(R (R Z6314 u35 35) u99 99),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z519,Z3762,(R (R Z7734 u35 35) u99 99),Z519⟩,⟨Z1380,Z4705,Z1380,Z1380⟩,⟨(R Z2185 u74 74),Z5561,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z2998,(R (R Z6600 u35 35) u99 99),Z2998,Z2998⟩⟩,⟨⟨Z692,Z3906,Z692,Z692⟩,⟨(R u32 Z1534 32),Z4927,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2330,Z5829,Z2330,Z2330⟩,⟨Z3138,Z6931,Z3138,Z3138⟩⟩⟩,⟨⟨⟨Z158,Z3425,(R Z7224 u74 74),Z158⟩,⟨(R Z988 u81 81),Z4199,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1830,Z5172,Z1830,Z1830⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6114,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z314,Z3616,Z7467,Z314⟩,⟨(R u85 Z1185 85),Z4501,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2030,Z5338,Z2030,Z2030⟩,⟨(R u55 Z2791 55),Z6352,(R u55 Z2791 55),(R u55 Z2791 55)⟩⟩,⟨⟨(R Z561 u73 73),Z3822,(R (R Z7775 u35 35) u99 99),(R Z561 u73 73)⟩,⟨Z1406,Z4752,Z1406,Z1406⟩,⟨Z2228,Z5603,Z2228,Z2228⟩,⟨Z3034,Z6710,Z3034,Z3034⟩⟩,⟨⟨Z738,Z4019,Z738,Z738⟩,⟨(R u32 Z1577 32),Z5007,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2351 48),Z5867,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u118 Z3189 118),(R (R Z7003 u35 35) u99 99),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨Z185,Z3451,(R Z7292 u74 74),Z185⟩,⟨Z1019,Z4241,Z1019,Z1019⟩,⟨(R Z1868 u99 99),Z5221,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u113 Z2557 113),(R Z6174 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z348 u69 69),Z3660,Z7500,(R Z348 u69 69)⟩,⟨(R u96 Z1232 96),Z4575,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2071 112),Z5379,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2924 113),Z6422,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z616,Z3852,Z616,Z616⟩,⟨(R u96 Z1446 96),Z4792,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2255 48),Z5704,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3055,(R (R Z6797 u35 35) u99 99),Z3055,Z3055⟩⟩,⟨⟨Z775,Z4067,Z775,Z775⟩,⟨(R u32 Z1627 32),Z5059,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2389 112),Z5966,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7068,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z249,Z3498,Z7361,Z249⟩,⟨Z1041,Z4315,Z1041,Z1041⟩,⟨Z1924,Z5260,Z1924,Z1924⟩,⟨Z2662,Z6238,Z2662,Z2662⟩⟩,⟨⟨Z385,Z3703,Z7589,Z385⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z4656,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨Z2136,Z5505,Z2136,Z2136⟩,⟨(R (R Z2970 u50 50) u57 57),Z6568,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z647,Z3868,Z647,Z647⟩,⟨(R u89 Z1505 89),Z4863,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2295,Z5760,Z2295,Z2295⟩,⟨Z3103,Z6888,Z3103,Z3103⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4115,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1650 96),Z5078,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2431 112),Z6030,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3326,Z7129,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3393,(R Z7195 u74 74),(R u65 Z67 65)⟩,⟨Z967,Z4167,Z967,Z967⟩,⟨(R (R Z1737 u2 2) u50 50),Z5139,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2476 112),Z6078,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3542,(R (R Z7444 u35 35) u99 99),(R Z295 u69 69)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z4441,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1977,Z5304,Z1977,Z1977⟩,⟨(R u118 Z2775 118),Z6322,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3767,(R (R Z7740 u35 35) u99 99),(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1388 89),Z4717,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2189,Z5565,Z2189,Z2189⟩,⟨Z3009,Z6626,Z3009,Z3009⟩⟩,⟨⟨Z697,Z3977,Z697,Z697⟩,⟨(R u96 Z1548 96),Z4942,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2338,Z5836,Z2338,Z2338⟩,⟨(R Z3153 u117 117),Z6939,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3432,(R Z7249 u74 74),(R (R Z164 u2 2) u3 3)⟩,⟨Z993,Z4212,Z993,Z993⟩,⟨(R Z1843 u35 35),Z5184,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u113 Z2512 113),Z6130,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z326 u3 3),Z3620,Z7473,(R Z326 u3 3)⟩,⟨Z1201,Z4511,Z1201,Z1201⟩,⟨(R u48 Z2041 48),Z5353,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u55 Z2802 55),Z6378,(R u55 Z2802 55),(R u55 Z2802 55)⟩⟩,⟨⟨Z567,Z3826,(R (R Z7781 u35 35) u99 99),Z567⟩,⟨(R u32 Z1418 32),Z4763,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2237 u99 99),Z5649,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3042,(R (R Z6739 u35 35) u99 99),Z3042,Z3042⟩⟩,⟨⟨Z742,Z4029,Z742,Z742⟩,⟨(R u32 Z1581 32),Z5015,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2361 48),Z5872,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3211,Z7015,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z189,Z3456,Z7301,Z189⟩,⟨Z1025,Z4251,Z1025,Z1025⟩,⟨Z1879,Z5230,Z1879,Z1879⟩,⟨(R u113 Z2616 113),(R Z6182 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z353,Z3668,(R (R Z7533 u35 35) u99 99),Z353⟩,⟨(R u96 Z1241 96),Z4611,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2083,Z5395,Z2083,Z2083⟩,⟨(R u113 Z2933 113),Z6444,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z621,Z3856,Z621,Z621⟩,⟨(R u96 Z1456 96),Z4816,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2266,Z5713,Z2266,Z2266⟩,⟨Z3077,Z6846,Z3077,Z3077⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4087,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1633 32),Z5063,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2403 48),Z5990,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7075,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z267,Z3505,(R (R Z7368 u35 35) u99 99),Z267⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4341,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1948 u54 54),Z5264,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2671,(R (R Z6258 u35 35) u99 99),Z2671,Z2671⟩⟩,⟨⟨Z404,Z3710,(R (R Z7597 u35 35) u99 99),Z404⟩,⟨(R Z1328 u25 25),Z4671,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2156,Z5520,Z2156,Z2156⟩,⟨Z2982,(R (R Z6572 u35 35) u99 99),Z2982,Z2982⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3872,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u89 (R u85 Z1510 85) 89),Z4877,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨Z2307,Z5766,Z2307,Z2307⟩,⟨Z3108,Z6894,Z3108,Z3108⟩⟩,⟨⟨Z921,Z4123,Z921,Z921⟩,⟨(R u96 Z1654 96),Z5095,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2435 112),Z6038,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3333,(R (R Z7139 u35 35) u99 99),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3399,(R Z7201 u74 74),(R u65 Z115 65)⟩,⟨Z972,Z4175,Z972,Z972⟩,⟨Z1753,Z5144,Z1753,Z1753⟩,⟨(R u112 Z2480 112),Z6098,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z299,Z3575,Z7450,Z299⟩,⟨(R u118 Z1139 118),Z4459,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2007,Z5311,Z2007,Z2007⟩,⟨(R u118 Z2779 118),Z6340,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z544,Z3774,Z7751,Z544⟩,⟨Z1395,Z4725,Z1395,Z1395⟩,⟨Z2202,Z5576,Z2202,Z2202⟩,⟨(R (R Z3023 u51 51) u57 57),Z6644,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z719 u74 74),Z3987,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1558 96),Z4956,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2342,Z5851,Z2342,Z2342⟩,⟨Z3158,(R (R Z6962 u35 35) u99 99),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z177,Z3437,(R (R (R Z7258 u35 35) u74 74) u99 99),Z177⟩,⟨Z1010,Z4225,Z1010,Z1010⟩,⟨Z1858,Z5192,Z1858,Z1858⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6138,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z334,Z3637,Z7486,Z334⟩,⟨(R u32 Z1210 32),Z4533,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2048 48),Z5362,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u55 (R Z2810 u51 51) 55),Z6394,(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨Z590,Z3830,(R (R Z7795 u35 35) u99 99),Z590⟩,⟨(R u32 Z1425 32),Z4774,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2241 u99 99),Z5668,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3046,(R Z6757 u74 74),Z3046,Z3046⟩⟩,⟨⟨Z749,Z4045,Z749,Z749⟩,⟨(R u96 Z1601 96),Z5024,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2375 112),Z5943,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3234,(R Z7043 u74 74),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z193,Z3465,Z7312,Z193⟩,⟨Z1030,Z4283,Z1030,Z1030⟩,⟨Z1894,Z5237,Z1894,Z1894⟩,⟨Z2646,(R (R (R Z6200 u35 35) u74 74) u99 99),Z2646,Z2646⟩⟩,⟨⟨Z365,Z3674,Z7539,Z365⟩,⟨(R u96 Z1247 96),Z4625,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2110,Z5409,Z2110,Z2110⟩,⟨(R u113 (R u89 Z2939 89) 113),(R (R Z6534 u35 35) u99 99),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z632,Z3860,Z632,Z632⟩,⟨Z1482,Z4837,Z1482,Z1482⟩,⟨(R u112 Z2275 112),Z5732,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3087,(R (R Z6855 u35 35) u99 99),Z3087,Z3087⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4095,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1642 32),Z5067,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2407 48),Z5998,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3318,(R (R Z7086 u35 35) u99 99),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3512,(R (R Z7402 u35 35) u99 99),(R Z272 u2 2)⟩,⟨(R Z1116 u21 21),Z4383,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1955,Z5269,Z1955,Z1955⟩,⟨Z2675,Z6284,Z2675,Z2675⟩⟩,⟨⟨Z475,Z3724,(R (R Z7604 u35 35) u99 99),Z475⟩,⟨(R u89 Z1337 89),Z4683,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2164,Z5531,Z2164,Z2164⟩,⟨Z2988,(R (R Z6576 u35 35) u99 99),Z2988,Z2988⟩⟩,⟨⟨Z671,Z3876,Z671,Z671⟩,⟨(R u32 Z1520 32),Z4904,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2314,Z5784,Z2314,Z2314⟩,⟨Z3120,(R Z6904 u74 74),Z3120,Z3120⟩⟩,⟨⟨Z927,Z4135,Z927,Z927⟩,⟨(R u96 Z1658 96),Z5105,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2457 48),Z6046,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3341,Z7145,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3372,(R Z7174 u74 74),(R u65 Z19 65)⟩,⟨(R Z933 u81 81),Z4149,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5127,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2466 48),(R (R Z6065 u35 35) u99 99),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z288,Z3531,Z7410,Z288⟩,⟨(R u85 Z1124 85),Z4399,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u118 Z1962 118),Z5288,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2680,Z6295,Z2680,Z2680⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3759,Z7617,(R (R Z484 u2 2) u9 9)⟩,⟨Z1351,Z4697,Z1351,Z1351⟩,⟨Z2179,Z5548,Z2179,Z2179⟩,⟨Z2995,(R (R Z6594 u35 35) u99 99),Z2995,Z2995⟩⟩,⟨⟨Z680,Z3881,Z680,Z680⟩,⟨(R u32 Z1531 32),Z4912,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2326,Z5815,Z2326,Z2326⟩,⟨(R Z3131 u57 57),Z6918,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3420,(R Z7217 u74 74),(R u65 Z128 65)⟩,⟨(R Z984 u81 81),Z4189,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1762,Z5159,Z1762,Z1762⟩,⟨(R u112 Z2485 112),Z6108,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z308,Z3613,(R (R Z7458 u35 35) u99 99),Z308⟩,⟨(R Z1169 u21 21),Z4489,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z2027 u119 119),Z5335,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6349,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z558,Z3818,(R (R Z7770 u35 35) u99 99),Z558⟩,⟨(R u89 Z1401 89),Z4741,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2218,Z5586,Z2218,Z2218⟩,⟨Z3030,Z6672,Z3030,Z3030⟩⟩,⟨⟨Z735,Z4011,Z735,Z735⟩,⟨(R u32 Z1574 32),Z4992,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2347,Z5862,Z2347,Z2347⟩,⟨Z3181,Z7000,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z182,Z3446,(R Z7269 u74 74),Z182⟩,⟨Z1016,Z4236,Z1016,Z1016⟩,⟨(R Z1865 u99 99),Z5211,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6166,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z345,Z3654,Z7494,Z345⟩,⟨(R u32 Z1219 32),Z4549,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),Z5374,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u118 Z2879 118),Z6412,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R Z612 u74 74),Z3848,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1440 96),Z4783,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2249 48),Z5694,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3051,Z6790,Z3051,Z3051⟩⟩,⟨⟨Z772,Z4055,Z772,Z772⟩,⟨(R u96 Z1606 96),Z5056,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2386 112),Z5960,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R Z3262 u119 119),(R Z7052 u74 74),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3493,(R (R Z7323 u35 35) u99 99),(R u1 Z207 1)⟩,⟨Z1038,Z4299,Z1038,Z1038⟩,⟨(R (R Z1920 u69 69) u117 117),Z5253,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6228 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z378,Z3697,Z7565,Z378⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z4639,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R Z2133 u73 73),Z5430,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2965,Z6548,Z2965,Z2965⟩⟩,⟨⟨(R Z640 u9 9),Z3865,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u89 Z1499 89),Z4860,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2286 112),Z5746,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3099,Z6883,Z3099,Z3099⟩⟩,⟨⟨Z894,Z4107,Z894,Z894⟩,⟨(R u96 Z1647 96),Z5072,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2428 112),Z6020,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3323,Z7094,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3384,(R Z7189 u74 74),(R u65 Z62 65)⟩,⟨(R (R Z959 u3 3) u51 51),Z4159,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1723,Z5133,Z1723,Z1723⟩,⟨(R u112 Z2473 112),Z6070,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z292,Z3538,Z7420,Z292⟩,⟨(R u118 (R u85 Z1128 85) 118),Z4407,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1968,Z5297,Z1968,Z1968⟩,⟨(R u118 Z2771 118),(R (R Z6316 u35 35) u99 99),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z522,Z3763,(R (R Z7735 u35 35) u99 99),Z522⟩,⟨(R Z1381 u25 25),Z4708,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R Z2186 u74 74),Z5562,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z2999,Z6602,Z2999,Z2999⟩⟩,⟨⟨Z693,Z3954,Z693,Z693⟩,⟨(R u32 Z1535 32),Z4930,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2332,Z5831,Z2332,Z2332⟩,⟨Z3141,Z6933,Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z159,Z3427,(R Z7225 u74 74),Z159⟩,⟨Z989,Z4205,Z989,Z989⟩,⟨Z1834,Z5173,Z1834,Z1834⟩,⟨(R u113 Z2506 113),Z6115,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z320,Z3617,Z7468,Z320⟩,⟨(R u85 Z1186 85),Z4503,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2032 48),Z5339,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u55 Z2795 55),Z6362,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R Z562 u73 73),Z3823,(R (R Z7776 u35 35) u99 99),(R Z562 u73 73)⟩,⟨Z1411,Z4754,Z1411,Z1411⟩,⟨Z2231,Z5624,Z2231,Z2231⟩,⟨Z3035,Z6712,Z3035,Z3035⟩⟩,⟨⟨Z739,Z4021,Z739,Z739⟩,⟨(R u32 Z1578 32),Z5012,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2352 48),Z5869,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u118 Z3193 118),(R (R Z7006 u35 35) u99 99),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨Z186,Z3452,Z7293,Z186⟩,⟨Z1022,Z4243,Z1022,Z1022⟩,⟨(R Z1869 u99 99),Z5224,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u113 Z2558 113),(R Z6176 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z349 u69 69),Z3661,(R (R Z7522 u35 35) u99 99),(R Z349 u69 69)⟩,⟨(R u96 Z1235 96),Z4579,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2073 112),Z5381,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2927 113),Z6426,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z617 u74 74),Z3853,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1450 96),Z4794,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2259 48),Z5706,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3066,Z6804,Z3066,Z3066⟩⟩,⟨⟨Z777,Z4071,Z777,Z777⟩,⟨(R u32 Z1628 32),Z5060,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2390 112),Z5970,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7069,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z261,Z3500,(R (R Z7362 u35 35) u99 99),Z261⟩,⟨(R u85 Z1070 85),Z4335,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1931,Z5261,Z1931,Z1931⟩,⟨Z2664,Z6239,Z2664,Z2664⟩⟩,⟨⟨Z391,Z3704,Z7590,Z391⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z4661,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨Z2144,Z5508,Z2144,Z2144⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6569 u35 35) u99 99),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z654,Z3869,Z654,Z654⟩,⟨(R u85 Z1506 85),Z4865,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2301,Z5763,Z2301,Z2301⟩,⟨Z3104,Z6891,Z3104,Z3104⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4117,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1651 96),Z5083,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2432 112),Z6032,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3327,Z7130,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3394,(R Z7196 u74 74),(R u65 Z68 65)⟩,⟨Z968,Z4169,Z968,Z968⟩,⟨Z1749,Z5140,Z1749,Z1749⟩,⟨(R u112 Z2477 112),Z6080,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3564,Z7445,(R Z296 u69 69)⟩,⟨Z1133,Z4449,Z1133,Z1133⟩,⟨(R u55 Z1993 55),Z5305,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u118 Z2776 118),Z6324,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3769,Z7741,(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1389 89),Z4719,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2193,Z5571,Z2193,Z2193⟩,⟨Z3018,Z6630,Z3018,Z3018⟩⟩,⟨⟨Z705,Z3979,Z705,Z705⟩,⟨(R u96 Z1549 96),Z4945,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2339,Z5837,Z2339,Z2339⟩,⟨(R Z3155 u117 117),Z6945,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3433,(R Z7250 u74 74),(R (R Z165 u2 2) u3 3)⟩,⟨Z999,Z4213,Z999,Z999⟩,⟨Z1844,Z5185,Z1844,Z1844⟩,⟨(R u113 Z2513 113),Z6132,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z331,Z3632,Z7476,Z331⟩,⟨(R u32 Z1203 32),Z4512,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2044 48),Z5357,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u55 Z2807 55),Z6380,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z573,Z3827,(R (R Z7784 u35 35) u99 99),Z573⟩,⟨(R u32 Z1419 32),Z4768,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2238,Z5651,Z2238,Z2238⟩,⟨Z3043,Z6742,Z3043,Z3043⟩⟩,⟨⟨Z745,Z4031,Z745,Z745⟩,⟨(R u32 Z1582 32),Z5016,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2362 48),Z5875,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u55 Z3222 55),Z7019,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩⟩,⟨⟨⟨Z190,Z3460,Z7304,Z190⟩,⟨Z1027,Z4275,Z1027,Z1027⟩,⟨Z1880,Z5231,Z1880,Z1880⟩,⟨(R (R Z2626 u99 99) u119 119),(R Z6184 u74 74),(R (R Z2626 u99 99) u119 119),(R (R Z2626 u99 99) u119 119)⟩⟩,⟨⟨Z354,Z3670,(R (R Z7536 u35 35) u99 99),Z354⟩,⟨(R u96 Z1242 96),Z4617,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5403,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6446,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z622,Z3857,Z622,Z622⟩,⟨(R u96 Z1457 96),Z4822,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2269 112),Z5714,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3078,(R (R Z6848 u35 35) u99 99),Z3078,Z3078⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4089,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1636 32),Z5064,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2404 48),Z5992,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7076,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3506,(R (R Z7369 u35 35) u99 99),(R Z268 u2 2)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4349,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1950 u54 54),Z5265,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2672,(R (R Z6260 u35 35) u99 99),Z2672,Z2672⟩⟩,⟨⟨Z405,Z3715,(R (R Z7598 u35 35) u99 99),Z405⟩,⟨(R Z1329 u25 25),Z4673,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2158,Z5524,Z2158,Z2158⟩,⟨Z2984,(R (R Z6573 u35 35) u99 99),Z2984,Z2984⟩⟩,⟨⟨(R Z668 u69 69),Z3873,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u89 Z1511 89),Z4900,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2311,Z5767,Z2311,Z2311⟩,⟨Z3109,Z6895,Z3109,Z3109⟩⟩,⟨⟨Z922,Z4124,Z922,Z922⟩,⟨(R u96 Z1655 96),Z5097,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2436 112),Z6040,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3335,(R (R Z7142 u35 35) u99 99),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3412,(R Z7202 u74 74),(R u65 Z116 65)⟩,⟨Z979,Z4179,Z979,Z979⟩,⟨Z1756,Z5145,Z1756,Z1756⟩,⟨(R u112 Z2481 112),Z6100,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z300,Z3577,Z7452,Z300⟩,⟨(R u118 Z1140 118),Z4461,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2018,Z5312,Z2018,Z2018⟩,⟨(R u118 Z2780 118),Z6342,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z545,Z3793,Z7753,Z545⟩,⟨(R u89 Z1397 89),Z4727,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2205,Z5580,Z2205,Z2205⟩,⟨(R (R Z3025 u51 51) u57 57),Z6650,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z720 u74 74),Z3991,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1559 96),Z4959,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2343,Z5852,Z2343,Z2343⟩,⟨Z3165,Z6964,Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z178,Z3439,(R (R (R Z7259 u35 35) u74 74) u99 99),Z178⟩,⟨Z1011,Z4229,Z1011,Z1011⟩,⟨Z1859,Z5197,Z1859,Z1859⟩,⟨(R u113 Z2550 113),Z6142,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z335,Z3639,Z7487,Z335⟩,⟨(R u32 Z1212 32),Z4535,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2050 48),Z5363,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u55 (R Z2813 u51 51) 55),Z6396,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨Z591,Z3831,(R (R Z7796 u35 35) u99 99),Z591⟩,⟨(R u32 Z1426 32),Z4775,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2242,Z5669,Z2242,Z2242⟩,⟨Z3047,(R Z6758 u74 74),Z3047,Z3047⟩⟩,⟨⟨Z761,Z4047,Z761,Z761⟩,⟨(R u96 Z1602 96),Z5035,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2376 112),Z5951,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3258 u119 119),(R (R (R Z7044 u35 35) u74 74) u99 99),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3467,Z7313,(R u1 Z195 1)⟩,⟨Z1031,Z4285,Z1031,Z1031⟩,⟨Z1896,Z5240,Z1896,Z1896⟩,⟨Z2647,(R Z6202 u74 74),Z2647,Z2647⟩⟩,⟨⟨Z366,Z3675,Z7544,Z366⟩,⟨(R u89 Z1281 89),Z4627,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2112,Z5413,Z2112,Z2112⟩,⟨Z2946,(R (R Z6535 u35 35) u99 99),Z2946,Z2946⟩⟩,⟨⟨Z633,Z3861,Z633,Z633⟩,⟨(R (R Z1487 u21 21) u25 25),Z4839,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u112 Z2279 112),Z5733,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3092,Z6861,Z3092,Z3092⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4097,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1643 96),Z5068,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2408 48),Z6002,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3319,Z7087,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z284,Z3514,Z7403,Z284⟩,⟨(R (R Z1117 u21 21) u54 54),Z4387,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R u118 Z1956 118),Z5272,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2676,Z6288,Z2676,Z2676⟩⟩,⟨⟨Z478,Z3726,Z7605,Z478⟩,⟨(R u89 Z1338 89),Z4689,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2165,Z5534,Z2165,Z2165⟩,⟨Z2991,(R (R Z6578 u35 35) u99 99),Z2991,Z2991⟩⟩,⟨⟨Z676,Z3877,Z676,Z676⟩,⟨(R u32 Z1521 32),Z4905,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2315,Z5785,Z2315,Z2315⟩,⟨Z3121,(R (R (R Z6908 u35 35) u74 74) u99 99),Z3121,Z3121⟩⟩,⟨⟨Z928,Z4139,Z928,Z928⟩,⟨Z1659,Z5107,Z1659,Z1659⟩,⟨(R u48 Z2458 48),Z6048,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3351,Z7146,Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37387 ok37387)
