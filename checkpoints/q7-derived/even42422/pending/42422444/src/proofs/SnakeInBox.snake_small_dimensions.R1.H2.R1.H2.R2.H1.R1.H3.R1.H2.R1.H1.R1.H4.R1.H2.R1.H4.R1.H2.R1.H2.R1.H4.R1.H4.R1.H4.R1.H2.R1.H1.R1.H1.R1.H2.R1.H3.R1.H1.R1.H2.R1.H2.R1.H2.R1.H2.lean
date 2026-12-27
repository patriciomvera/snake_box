import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s19886 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9298140890235679752232) (lf 90117) (lf 90117)) (node (lf 12416639145) (lf 9224479997138087886856) (lf 12416639145) (lf 12416639145)) (lf 1827037) (lf 3440961)) (node (node (lf 82209907429036952849055752) (lf 8043708269816829296716) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 2105533) (lf 16778215450) (lf 2105533) (lf 2105533)) (lf 17114734799) (lf 3211639)) (node (node (lf 303139) (lf 1157560353694859278) (lf 303139) (lf 303139)) (node (lf 5167947789) (lf 1098987168514752538) (lf 5167947789) (lf 5167947789)) (lf 113643749955258445950812216) (lf 8043708236831480463376)) (node (node (lf 11611185293) (lf 141303753916466) (lf 11611185293) (lf 11611185293)) (lf 5973385241) (lf 3350935) (lf 9371864809538799108124))) (node (node (node (lf 9740205152083120300036) (lf 9297996778346138517550) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 137451705696443) (lf 76971317280780) (lf 137451705696443) (lf 137451705696443)) (lf 1990887) (lf 3162443)) (node (node (lf 1253401) (lf 9372026973210245202010) (lf 1253401) (lf 1253401)) (node (lf 125907840344261) (lf 671794) (lf 125907840344261) (lf 125907840344261)) (lf 16174948529) (lf 3416479)) (node (node (lf 125356406571173) (lf 13288874054) (lf 125356406571173) (lf 125356406571173)) (node (lf 999913480378695822) (lf 9224480012531250675748) (lf 999913480378695822) (lf 999913480378695822)) (lf 1144052860663513306) (lf 7527109335172172431384)) (node (node (lf 3288719377) (lf 1157559260223012968) (lf 3288719377) (lf 3288719377)) (lf 67626072694811) (lf 3457297) (lf 7600842271570151194654))) (node (node (node (lf 15944059559941) (lf 9371846809433940754486) (lf 15944059559941) (lf 15944059559941)) (node (lf 16980091061) (lf 747675606019424270) (lf 16980091061) (lf 16980091061)) (lf 16577781959) (lf 3424599)) (node (node (lf 10404369013426501148682) (lf 882780298318979080) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1646665) (lf 15570108498) (lf 1646665) (lf 1646665)) (lf 139104933028021) (lf 1080958476085461027)) (node (node (lf 57727649128487) (lf 91270269943834) (lf 57727649128487) (lf 57727649128487)) (node (lf 16174948497) (lf 891820483862380612) (lf 16174948497) (lf 16174948497)) (lf 2089087) (lf 8043492070646436053020)) (node (node (lf 1378133375302656034) (lf 90169080578056) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 8389369885) (lf 3490077) (lf 7527109338470707314718))) (node (node (node (lf 25840603766799) (lf 9371864826031473524794) (lf 25840603766799) (lf 25840603766799)) (node (lf 17114325167) (lf 891790797048430606) (lf 17114325167) (lf 17114325167)) (lf 136904835670185) (lf 3178857)) (node (node (lf 86441664369572614550798350) (lf 1157559254048997388) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8560262142083443769540) (lf 91264968343578) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 140204444672243) (lf 6862900443329807499280)) (node (node (lf 128105521160329) (lf 1157559255659610148) (lf 128105521160329) (lf 128105521160329)) (lf 1761367) (lf 1056881) (lf 6863008536317934354460)) (node (node (lf 11437512784544570728498) (lf 1125974681820807176) (lf 11437512784544570728498) (lf 11437512784544570728498)) (lf 8523603999) (lf 3391789) (lf 8043735266125826129950)))) (node (node (node (node (lf 872488965) (lf 7896026213243641315372) (lf 872488965) (lf 872488965)) (node (lf 12416524441) (lf 91268860657676) (lf 12416524441) (lf 12416524441)) (lf 1810649) (lf 3547567)) (node (node (lf 7674638256168252850312) (lf 9371927886321861476428) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 2105521) (lf 108862657576996) (lf 2105521) (lf 2105521)) (lf 17114652847) (lf 3375481)) (node (node (lf 29139809902597) (lf 2105370) (lf 29139809902597) (lf 29139809902597)) (node (lf 120960239378572) (lf 135247849734170) (lf 120960239378572) (lf 120960239378572)) (lf 9445854497302812229816) (lf 6862891440528599253016)) (node (node (lf 1360121175547961358) (lf 1157552660737228868) (lf 1360121175547961358) (lf 1360121175547961358)) (lf 14564384981) (lf 3514795) (lf 9150566931048665137180))) (node (node (node (lf 110512261243017) (lf 9372026949020989390894) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094124061) (lf 9076689873965052117004) (lf 4094124061) (lf 4094124061)) (lf 15638241445) (lf 3293515)) (node (node (lf 12416393353) (lf 9372063014101892137072) (lf 12416393353) (lf 12416393353)) (node (lf 125358554284229) (lf 16778215474) (lf 125358554284229) (lf 125358554284229)) (lf 16846348531) (lf 3359103)) (node (node (lf 1324087979945549858) (lf 15570575464) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 7583965261) (lf 1098969576328544294) (lf 7583965261) (lf 7583965261)) (lf 1144052310303523002) (lf 9371864807339775852568)) (node (node (lf 7583703081) (lf 1157560360539963508) (lf 7583703081) (lf 7583703081)) (lf 137453853442267) (lf 3408153) (lf 9297942726354516951070))) (node (node (node (lf 24740957888517) (lf 9371900852629469298742) (lf 24740957888517) (lf 24740957888517)) (node (lf 4228341807) (lf 1107963581577773070) (lf 4228341807) (lf 4228341807)) (lf 66528037642313) (lf 3408225)) (node (node (lf 10478164982626875817996) (lf 1157552656710696968) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 57729259986953) (lf 134155988795496) (lf 57729259986953) (lf 57729259986953)) (lf 139104664330421) (lf 927853678659469347)) (node (node (lf 57727112224777) (lf 108856349040666) (lf 57727112224777) (lf 57727112224777)) (node (lf 185823505596499) (lf 1107994367903809606) (lf 185823505596499) (lf 185823505596499)) (lf 14093889002893577273406) (lf 9371657643955939688476)) (node (node (lf 64325524299827) (lf 108860778528776) (lf 64325524299827) (lf 64325524299827)) (lf 14832804045) (lf 3195173) (lf 8043618172535514284062))) (node (node (node (lf 9961593105863934074890) (lf 8855419042361449857082) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 516153) (lf 1098956382189273102) (lf 516153) (lf 516153)) (lf 9150634525732254580904) (lf 3244397)) (node (node (lf 122058542678175) (lf 88520215707662) (lf 122058542678175) (lf 122058542678175)) (node (lf 6107553869) (lf 108856349179930) (lf 6107553869) (lf 6107553869)) (lf 136905775308983) (lf 9150296708473952649232)) (node (node (lf 8560118009301034107016) (lf 141298384650278) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12618104422856315822162) (lf 2105585) (lf 7600896313666168111132)) (node (node (lf 135252279746726) (lf 891787497708077064) (lf 135252279746726) (lf 135252279746726)) (lf 14967038159) (lf 3227955) (lf 9298140884738121613342)))) (node (node (node (node (lf 4630618117) (lf 8043699245025388494892) (lf 4630618117) (lf 4630618117)) (node (lf 67624059232307) (lf 137448349712396) (lf 67624059232307) (lf 67624059232307)) (lf 2105561) (lf 3342661)) (node (node (lf 1745049) (lf 9372081008709192351820) (lf 1745049) (lf 1745049)) (node (lf 46734412161093) (lf 137449960325156) (lf 46734412161093) (lf 46734412161093)) (lf 139654084739246) (lf 3473785)) (node (node (lf 10773132750418740527108) (lf 11141390374) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436465223) (lf 891802890870865956) (lf 5436465223) (lf 5436465223)) (lf 69827377979483) (lf 6862900447727854010392)) (node (node (lf 12819226791) (lf 1157552660871446598) (lf 12819226791) (lf 12819226791)) (lf 51133398278171) (lf 3178765) (lf 9372080982320913285148))) (node (node (node (lf 900812294652559497) (lf 9297996781644673400884) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 4094009373) (lf 90169483231246) (lf 4094009373) (lf 4094009373)) (lf 1099005867796758692) (lf 3195219)) (node (node (lf 50029859676187) (lf 10805583898) (lf 50029859676187) (lf 50029859676187)) (node (lf 179225630408775) (lf 134153572876356) (lf 179225630408775) (lf 179225630408775)) (lf 68727597867061) (lf 3473791)) (node (node (lf 100067236446375) (lf 16375619700) (lf 100067236446375) (lf 100067236446375)) (node (lf 14027448525) (lf 1098969576328806438) (lf 14027448525) (lf 14027448525)) (lf 8389615709) (lf 6346391615862070296604)) (node (node (lf 16174686383) (lf 9076428662987640897544) (lf 16174686383) (lf 16174686383)) (lf 6241869909) (lf 3522841) (lf 8043591150937750011934))) (node (node (node (lf 112711552868493) (lf 9371927874227233570870) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228309023) (lf 891790796242960398) (lf 4228309023) (lf 4228309023)) (lf 1621361844068098088) (lf 3514795)) (node (node (lf 12684861581) (lf 88520081489932) (lf 12684861581) (lf 12684861581)) (node (lf 114912455614661) (lf 137455463252086) (lf 114912455614661) (lf 114912455614661)) (lf 9150688575524852891828) (lf 1135039055815114787)) (node (node (lf 92919941079177) (lf 141302814277658) (lf 92919941079177) (lf 92919941079177)) (lf 64327672045651) (lf 17114816703) (lf 8043555121041219354652)) (node (node (lf 12416622757) (lf 135249057988616) (lf 12416622757) (lf 12416622757)) (lf 6376087631) (lf 3326245) (lf 9371783745845017919518))) (node (node (node (lf 113261375897743) (lf 9298239979323086733370) (lf 113261375897743) (lf 113261375897743)) (node (lf 96718788214909369626001440) (lf 11140382746) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 8389533741) (lf 3285391)) (node (node (lf 270367) (lf 1157532865903755278) (lf 270367) (lf 270367)) (node (lf 181424653697034) (lf 135247849472026) (lf 181424653697034) (lf 181424653697034)) (lf 9372063017957968232630) (lf 9297969740255699828752)) (node (node (lf 1523884) (lf 1157560355305472038) (lf 1523884) (lf 1523884)) (lf 1108007568621101254) (lf 3219847) (lf 8855274910680699322396)) (node (node (lf 3825655833) (lf 8560172030501967134728) (lf 3825655833) (lf 3825655833)) (lf 17114587295) (lf 3391797) (lf 9372026940224896368670)))) (node (node (node (node (lf 22541666230281) (lf 9372026947921477763116) (lf 22541666230281) (lf 22541666230281)) (node (lf 67623924949019) (lf 1098955282677186572) (lf 67623924949019) (lf 67623924949019)) (lf 9445732885817342951584) (lf 3342663)) (node (node (lf 14295474329) (lf 9372081013107238862932) (lf 14295474329) (lf 14295474329)) (node (lf 1459208065542299652) (lf 11140743206) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 1974385) (lf 3219847)) (node (node (lf 125906229502117) (lf 13153894433) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027448519) (lf 9002902910864219226148) (lf 14027448519) (lf 14027448519)) (lf 1702429936701104218) (lf 9150296712871999160344)) (node (node (lf 1564847) (lf 141302814277714) (lf 1564847) (lf 1564847)) (lf 6376087579) (lf 3244303) (lf 7527046288075924013086))) (node (node (node (lf 1812062219) (lf 9372026952319524274228) (lf 1812062219) (lf 1812062219)) (node (lf 12685107373) (lf 127552879132686) (lf 12685107373) (lf 12685107373)) (lf 15638257831) (lf 3342675)) (node (node (lf 50029859659787) (lf 17248092168) (lf 50029859659787) (lf 50029859659787)) (node (lf 1035945575865450695) (lf 127556637229126) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1675407238955171892) (lf 1134990677302861848)) (node (node (lf 1384489) (lf 16778535034) (lf 1384489) (lf 1384489)) (node (lf 16174948557) (lf 1126008766681628722) (lf 16174948557) (lf 16174948557)) (lf 114852675792889672658288700) (lf 7379409283991684235292)) (node (node (lf 11879653521) (lf 639585919380340744) (lf 11879653521) (lf 11879653521)) (lf 8389369941) (lf 3375389) (lf 8855256897381701435422))) (node (node (node (lf 112161729937549) (lf 8043681238323460374586) (lf 112161729937549) (lf 112161729937549)) (node (lf 8523341855) (lf 882783597793673230) (lf 8523341855) (lf 8523341855)) (lf 128108474212521) (lf 3228003)) (node (node (lf 34636696870927) (lf 141296639819788) (lf 34636696870927) (lf 34636696870927)) (node (lf 128106595147913) (lf 1098968476816801818) (lf 128106595147913) (lf 128106595147913)) (lf 66528440148023) (lf 7526974222785304559632)) (node (node (lf 128104984289445) (lf 141303753916442) (lf 128104984289445) (lf 128104984289445)) (lf 14564368581) (lf 2105473) (lf 8043564128240474112028)) (node (node (lf 1098981675520925860) (lf 891787497707880456) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 8523604055) (lf 3424553) (lf 8043708244528061857822))) (node (node (node (lf 44533509398537) (lf 9372080998813587701818) (lf 44533509398537) (lf 44533509398537)) (node (lf 2105535) (lf 671770) (lf 2105535) (lf 2105535)) (lf 200119438671916) (lf 3539313)) (node (node (lf 1319071) (lf 1044923633766301710) (lf 1319071) (lf 1319071)) (node (lf 630853) (lf 1044942872669356058) (lf 630853) (lf 630853)) (lf 66528440393833) (lf 8043618164838932889616)) (node (node (lf 11068316686594672459788) (lf 17247649842) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 8120901719) (lf 3285391) (lf 8043681221830785957916)) (node (node (lf 3825541145) (lf 9076689871766028861448) (lf 3825541145) (lf 3825541145)) (lf 761937) (lf 3506491) (lf 8043618178033072422952))))) (node (node (node (node (node (lf 286725) (lf 9371927866530652176424) (lf 286725) (lf 286725)) (node (lf 16711622839) (lf 9076437672385918910476) (lf 16711622839) (lf 16711622839)) (lf 1827025) (lf 3473729)) (node (node (lf 79724190736521) (lf 9371909871923351961676) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515681) (lf 91270471270436) (lf 1515681) (lf 1515681)) (lf 17114734767) (lf 3252619)) (node (node (lf 319523) (lf 1125988427059118094) (lf 319523) (lf 319523)) (node (lf 121509793800333) (lf 1126008766681628698) (lf 121509793800333) (lf 121509793800333)) (lf 113643749955258445145505848) (lf 9372026932528314974224)) (node (node (lf 12684992653) (lf 141304022384690) (lf 12684992653) (lf 12684992653)) (lf 8120901705) (lf 3416479) (lf 8043708243428550230044))) (node (node (node (lf 92919001391241) (lf 9371783754641110941742) (lf 92919001391241) (lf 92919001391241)) (node (lf 1548349) (lf 8560172032700990390284) (lf 1548349) (lf 1548349)) (lf 16242229476) (lf 3195211)) (node (node (lf 1261056277933719577) (lf 9298276025712291807322) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 125908377215173) (lf 15570108466) (lf 125908377215173) (lf 125908377215173)) (lf 1153054011328954544) (lf 3473789)) (node (node (lf 1368103) (lf 17248600134) (lf 1368103) (lf 1368103)) (node (lf 5436465229) (lf 882796790993535014) (lf 5436465229) (lf 5436465229)) (lf 1144052860663513274) (lf 8043618169236979400728)) (node (node (lf 3288703017) (lf 1157560359734657128) (lf 3288703017) (lf 3288703017)) (lf 8255135771) (lf 3490065) (lf 8043564129339985739806))) (node (node (node (lf 24740957921293) (lf 7896125297933001785398) (lf 24740957921293) (lf 24740957921293)) (node (lf 12684992669) (lf 78068681228302) (lf 12684992669) (lf 12684992669)) (lf 16577781927) (lf 3539287)) (node (node (lf 1286173) (lf 1157532865501102088) (lf 1286173) (lf 1286173)) (node (lf 57729259987013) (lf 16375513170) (lf 57729259987013) (lf 57729259987013)) (lf 136905641074869) (lf 1135001672419213347)) (node (node (lf 57727112241161) (lf 10804936730) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033618231379) (lf 9002902928456405270596) (lf 50033618231379) (lf 50033618231379)) (lf 14093889002893577470046) (lf 8855148809891132719132)) (node (node (lf 1378133375436873762) (lf 91268592222216) (lf 1378133375436873762) (lf 1378133375436873762)) (lf 14832853205) (lf 3359007) (lf 7600896314765679738910))) (node (node (node (lf 43432789811215) (lf 8043708259921224646714) (lf 43432789811215) (lf 43432789811215)) (node (lf 17114325151) (lf 8560181040999756775438) (lf 17114325151) (lf 17114325151)) (lf 9150666052579048063176) (lf 3211625)) (node (node (lf 10551960982613844549646) (lf 1157562552583929868) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 7969930299079227113608) (lf 1098969576328445978) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 136905775538391) (lf 7600770206279531741200)) (node (node (lf 6789194545579406164104) (lf 1157560355171254308) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 48934106587207) (lf 2105599) (lf 8043600157037493141532)) (node (node (lf 104465954168998) (lf 738665111182671880) (lf 104465954168998) (lf 104465954168998)) (lf 14967070927) (lf 3359023) (lf 8043744273325080887326)))) (node (node (node (node (lf 2483101701) (lf 9371765739143089799212) (lf 2483101701) (lf 2483101701)) (node (lf 16711622825) (lf 107761535320076) (lf 16711622825) (lf 16711622825)) (lf 1810641) (lf 3178821)) (node (node (lf 7674638256168252833928) (lf 9372026965513663807564) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 2105505) (lf 11006525476) (lf 2105505) (lf 2105505)) (lf 15503843503) (lf 3408249)) (node (node (lf 10773132750418941878306) (lf 11007172644) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 120960037978252) (lf 1099005860212703258) (lf 120960037978252) (lf 120960037978252)) (lf 9445854497302006923448) (lf 7526974227183351070744)) (node (node (lf 11879702695) (lf 1157559257807093828) (lf 11879702695) (lf 11879702695)) (lf 14564384921) (lf 3547567) (lf 9298140883638609985564))) (node (node (node (lf 92369178460297) (lf 9372080992216517935150) (lf 92369178460297) (lf 92369178460297)) (node (lf 8389107771) (lf 1044912086343893004) (lf 8389107771) (lf 8389107771)) (lf 16443547845) (lf 3342667)) (node (node (lf 14563877001) (lf 9372081028500401651824) (lf 14563877001) (lf 14563877001)) (node (lf 125358554316997) (lf 108864805060676) (lf 125358554316997) (lf 125358554316997)) (lf 137455464251635) (lf 3383707)) (node (node (lf 1324087980348203042) (lf 17248878696) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 7583965257) (lf 1125991174495420454) (lf 7583965257) (lf 7583965257)) (lf 2072701) (lf 9372026936926361485336)) (node (node (lf 7583703057) (lf 1157562559563251828) (lf 7583703057) (lf 7583703057)) (lf 137453853442267) (lf 3424537) (lf 6862999530218191224862))) (node (node (node (lf 81000834017446539126980612) (lf 8855401025763917086774) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228341791) (lf 747675606824828942) (lf 4228341791) (lf 4228341791)) (lf 66528037642281) (lf 3440993)) (node (node (lf 10478164998020239958042) (lf 1157559253780561928) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 57729259970569) (lf 135255500439656) (lf 57729259970569) (lf 57729259970569)) (lf 9298276040563618513108) (lf 1080976068271767587)) (node (node (lf 89462576903014139050622984) (lf 10805198874) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1744981) (lf 9224416980828165046342) (lf 1744981) (lf 1744981)) (lf 14093889002893308837950) (lf 6862945485923151052828)) (node (node (lf 64324987412517) (lf 9127477256) (lf 64324987412517) (lf 64324987412517)) (lf 16980353229) (lf 3227941) (lf 8855274911780210950174))) (node (node (node (lf 95668115996815) (lf 9150566947541339553850) (lf 95668115996815) (lf 95668115996815)) (node (lf 516145) (lf 1107963581578231822) (lf 516145) (lf 516145)) (lf 9150666052579047833768) (lf 3260781)) (node (node (lf 999903581619609742) (lf 747686058359308302) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 6107537419) (lf 5503336474) (lf 6107537419) (lf 6107537419)) (lf 140204310192311) (lf 9297870661063897497616)) (node (node (lf 12550791341) (lf 141298384912422) (lf 12550791341) (lf 12550791341)) (lf 12618104422856315822150) (lf 3162371) (lf 7822257242551085383708)) (node (node (lf 1107989974287311014) (lf 74772294025224) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 17114587351) (lf 3277107) (lf 9371927861033094037534)))) (node (node (node (node (lf 4630814725) (lf 9298077842039919706156) (lf 4630814725) (lf 4630814725)) (node (lf 67624059232283) (lf 76969169600524) (lf 67624059232283) (lf 67624059232283)) (lf 1777825) (lf 3211591)) (node (node (lf 1482909) (lf 9372026966613175435342) (lf 1482909) (lf 1482909)) (node (lf 46734143692805) (lf 11140481062) (lf 46734143692805) (lf 46734143692805)) (lf 131956832059566) (lf 3506553)) (node (node (lf 99517413531813) (lf 17248337958) (lf 99517413531813) (lf 99517413531813)) (node (lf 6375989319) (lf 90165456814116) (lf 6375989319) (lf 6375989319)) (lf 69827377979451) (lf 7600770210677578252312)) (node (node (lf 11745419407) (lf 1098987168514752545) (lf 11745419407) (lf 11745419407)) (lf 6241869851) (lf 3244301) (lf 6862945487022662680606))) (node (node (node (lf 1006739467) (lf 9371864822732938641460) (lf 1006739467) (lf 1006739467)) (node (lf 8389107757) (lf 9529868302) (lf 8389107757) (lf 8389107757)) (lf 1908967) (lf 3227987)) (node (node (lf 32437539397643) (lf 141303619682337) (lf 32437539397643) (lf 32437539397643)) (node (lf 179226167279687) (lf 135253084520516) (lf 179226167279687) (lf 179226167279687)) (lf 66528305913909) (lf 3506559)) (node (node (lf 126455515512999) (lf 17248977012) (lf 126455515512999) (lf 126455515512999)) (node (lf 14027448521) (lf 891820483057057842) (lf 14027448521) (lf 14027448521)) (lf 8389615677) (lf 6420178592157042720796)) (node (node (lf 11879686313) (lf 639585917232857096) (lf 11879686313) (lf 11879686313)) (lf 8389369947) (lf 3277083) (lf 6863008537417445982238))) (node (node (node (lf 112711552966797) (lf 9372026953419035902006) (lf 112711552966797) (lf 112711552966797)) (node (lf 8523341879) (lf 78070828908558) (lf 8523341879) (lf 8523341879)) (lf 1621361843598065704) (lf 3539297)) (node (node (lf 14832345229) (lf 141296639623180) (lf 14832345229) (lf 14832345229)) (node (lf 119310502125765) (lf 882795691481792538) (lf 119310502125765) (lf 119310502125765)) (lf 9298262528114529304756) (lf 1144046255204073507)) (node (node (lf 128104447402149) (lf 134151224066074) (lf 128104447402149) (lf 128104447402149)) (lf 64327135158341) (lf 140204578693311) (lf 9371720694350722990108)) (node (node (lf 134702591025317) (lf 137448081276936) (lf 134702591025317) (lf 134702591025317)) (lf 8523604059) (lf 3211559) (lf 8043681222930297585694))) (node (node (node (lf 1187857) (lf 9372026955618059157562) (lf 1187857) (lf 1187857)) (node (lf 1564857) (lf 409626) (lf 1564857) (lf 1564857)) (lf 7583932461) (lf 3457393)) (node (node (lf 270365) (lf 891801246435426318) (lf 270365) (lf 270365)) (node (lf 181425459003402) (lf 137447141163034) (lf 181425459003402) (lf 181425459003402)) (lf 9372063017957162926262) (lf 7896026197850478526480)) (node (node (lf 1523886) (lf 1125991177113255974) (lf 1523886) (lf 1523886)) (lf 122060287959238) (lf 3227907) (lf 9150422815860589019164)) (node (node (lf 8120639543) (lf 9002893888271801679880) (lf 8120639543) (lf 8120639543)) (lf 778329) (lf 3424565) (lf 9298275992726942973982)))) (node (node (node (node (lf 40133852274697) (lf 9372080991117006307372) (lf 40133852274697) (lf 40133852274697)) (node (lf 11585104751533025091610) (lf 747674507313201164) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 2900002) (lf 3457353)) (node (node (lf 14295670937) (lf 9372026971011221946454) (lf 14295670937) (lf 14295670937)) (node (lf 1459212463588810756) (lf 134151559610406) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 7584161873) (lf 3244411)) (node (node (lf 98967590600869) (lf 13154656324) (lf 98967590600869) (lf 98967590600869)) (node (lf 14966972615) (lf 9224263839749136498724) (lf 14966972615) (lf 14966972615)) (lf 1702428837122097210) (lf 9297870665461944008728)) (node (node (lf 1433743) (lf 134148203888673) (lf 1433743) (lf 1433743)) (lf 67626341195803) (lf 3375377) (lf 8043555122140730982430))) (node (node (node (lf 122891) (lf 9372080995515052818484) (lf 122891) (lf 122891)) (node (lf 12685107357) (lf 134149948997646) (lf 12685107357) (lf 12685107357)) (lf 2023655) (lf 3391829)) (node (node (lf 50031738740763) (lf 74769005494280) (lf 50031738740763) (lf 50031738740763)) (node (lf 126457663258823) (lf 134153707094086) (lf 126457663258823) (lf 126457663258823)) (lf 139104664576213) (lf 1134992876326117404)) (node (node (lf 26940786663461) (lf 17249026170) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027432081) (lf 127550328815666) (lf 14027432081) (lf 14027432081)) (lf 1153060609606975676) (lf 7600770212876601507868)) (node (node (lf 16174686377) (lf 8559928836122088685576) (lf 16174686377) (lf 16174686377)) (lf 6241820701) (lf 3391773) (lf 9297978755151535980574))) (node (node (node (lf 918828892453732493) (lf 8043699252721969889338) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819325111) (lf 8560172033800502018062) (lf 12819325111) (lf 12819325111)) (lf 136905372803273) (lf 3260771)) (node (node (lf 52228882915343) (lf 882794047046451212) (lf 52228882915343) (lf 52228882915343)) (node (lf 128107132035269) (lf 1125990074983677978) (lf 128107132035269) (lf 128107132035269)) (lf 1684415537923154006) (lf 7600761199080276983824)) (node (node (lf 101716168319113) (lf 137449758998554) (lf 101716168319113) (lf 101716168319113)) (lf 14832804037) (lf 1056895) (lf 6862999529118679597084)) (node (node (lf 1499191) (lf 74772293828616) (lf 1499191) (lf 1499191)) (lf 6376054815) (lf 3457321) (lf 8855364983772758523934))) (node (node (node (lf 82208726765350394861289480) (lf 9371864833728054919240) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1548473) (lf 15570108442) (lf 1548473) (lf 1548473)) (lf 200118633070636) (lf 3178869)) (node (node (lf 1319069) (lf 1157552657113350158) (lf 1319069) (lf 1319069)) (node (lf 5167947789) (lf 1098986069003108378) (lf 5167947789) (lf 5167947789)) (lf 66528440393817) (lf 8043699229632225706000)) (node (node (lf 11879686309) (lf 127554154201138) (lf 11879686309) (lf 11879686309)) (lf 5973401625) (lf 3293443) (lf 8043699236229295472668)) (node (node (lf 8120639529) (lf 9224263824355973709832) (lf 8120639529) (lf 8120639529)) (lf 729169) (lf 3350935) (lf 9297996775047603634216))))) (node (node (node (node (node (lf 286731) (lf 9372026945722454507560) (lf 286731) (lf 286731)) (node (lf 12416622761) (lf 9395453964) (lf 12416622761) (lf 12416622761)) (lf 2105567) (lf 3506497)) (node (node (lf 97316511015049) (lf 8855419052257054507084) (lf 97316511015049) (lf 97316511015049)) (node (lf 2105529) (lf 11006263332) (lf 2105529) (lf 2105529)) (lf 16174932143) (lf 3277175)) (node (node (lf 417827) (lf 1157562552718147598) (lf 417827) (lf 417827)) (node (lf 120960239378628) (lf 127550328815642) (lf 120960239378628) (lf 120960239378628)) (lf 113643749955257345633878072) (lf 9372080975723843518480)) (node (node (lf 846773498580074636) (lf 1157533969039278148) (lf 846773498580074636) (lf 846773498580074636)) (lf 5973286937) (lf 3449251) (lf 8043744272225569259548))) (node (node (node (lf 110511187435657) (lf 9371864819434403758126) (lf 110511187435657) (lf 110511187435657)) (node (lf 4094124085) (lf 9076680866765797359628) (lf 4094124085) (lf 4094124085)) (lf 16443580645) (lf 3244363)) (node (node (lf 10330573028833030774792) (lf 9372063002007264231514) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 116561924391109) (lf 16375513138) (lf 116561924391109) (lf 116561924391109)) (lf 16577896691) (lf 3506557)) (node (node (lf 10846928735012546469922) (lf 1318994) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 5436465169) (lf 891803990382493734) (lf 5436465169) (lf 5436465169)) (lf 1144052860663316666) (lf 8043699234030272217112)) (node (node (lf 3288702993) (lf 1126027460996972648) (lf 3288702993) (lf 3288702993)) (lf 137453853442267) (lf 3522833) (lf 8855220868584682405918))) (node (node (node (lf 42333143965709) (lf 9371864823832450269238) (lf 42333143965709) (lf 42333143965709)) (node (lf 16980091053) (lf 78070828711950) (lf 16980091053) (lf 16980091053)) (lf 15503777959) (lf 3318163)) (node (node (lf 33537051025421) (lf 1157533965012746248) (lf 33537051025421) (lf 33537051025421)) (node (lf 40136939708425) (lf 16509747282) (lf 40136939708425) (lf 40136939708425)) (lf 139104664461525) (lf 1135007169977434147)) (node (node (lf 57727649128485) (lf 107756703195162) (lf 57727649128485) (lf 57727649128485)) (node (lf 185823237144659) (lf 1107993268392181828) (lf 185823237144659) (lf 185823237144659)) (lf 14093889002893577470014) (lf 9150296715071022415900)) (node (node (lf 1482805) (lf 9127215112) (lf 1482805) (lf 1482805)) (lf 14832853197) (lf 3490079) (lf 7822257243650597011486))) (node (node (node (lf 43433863553039) (lf 8043735281518988918842) (lf 43433863553039) (lf 43433863553039)) (node (lf 9371806279240076607646) (lf 9076689875064563744782) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 9150666052579048063144) (lf 3178861)) (node (node (lf 104464343359630) (lf 10805690382) (lf 104464343359630) (lf 104464343359630)) (node (lf 8560262142083443769480) (lf 1107976775717404698) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140204444672215) (lf 8043492064049366286352)) (node (node (lf 8560118009301034123428) (lf 1125990077601628196) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 52232641470535) (lf 2105597) (lf 9371765730346996776988)) (node (node (lf 1107989974287311014) (lf 747672308289945608) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 17114587355) (lf 3162419) (lf 8855419026968287068190)))) (node (node (node (node (lf 4630585349) (lf 8043618180232095678508) (lf 4630585349) (lf 4630585349)) (node (lf 1531963) (lf 9395912716) (lf 1531963) (lf 1531963)) (lf 2105565) (lf 3260741)) (node (node (lf 1286297) (lf 9298276018015710412876) (lf 1286297) (lf 1286297)) (node (lf 9445588753034933305504) (lf 134151425392676) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 17114456239) (lf 3424633)) (node (node (lf 10773096719422698307588) (lf 17248321572) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 990906280989720716) (lf 1126027458379579418) (lf 990906280989720716) (lf 990906280989720716)) (lf 9445854496202495295672) (lf 8043483061248158040088)) (node (node (lf 11879702671) (lf 1126007669787672644) (lf 11879702671) (lf 11879702671)) (lf 16711885001) (lf 3178761) (lf 9371927859933582409756))) (node (node (node (lf 109961364504713) (lf 9371765743541136310324) (lf 109961364504713) (lf 109961364504713)) (node (lf 4094074909) (lf 1098955282677645324) (lf 4094074909) (lf 4094074909)) (lf 16443547813) (lf 3359055)) (node (node (lf 972878685320454280) (lf 9372081032898448162936) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1630279) (lf 13154009156) (lf 1630279) (lf 1630279)) (lf 2007157) (lf 3408255)) (node (node (lf 100617059377319) (lf 16375513121) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436416017) (lf 882796791933206566) (lf 5436416017) (lf 5436416017)) (lf 8389615733) (lf 9372080980121890029592)) (node (node (lf 11879702701) (lf 1157562559697469558) (lf 11879702701) (lf 11879702701)) (lf 16779018459) (lf 3473689) (lf 7527082316872943042590))) (node (node (node (lf 95118293082253) (lf 9298122883533751631926) (lf 95118293082253) (lf 95118293082253)) (node (lf 8523341883) (lf 747675608972312590) (lf 8523341883) (lf 8523341883)) (lf 62129453998121) (lf 3473761)) (node (node (lf 85837127663781805736280076) (lf 1125988426656464904) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 99135754527527676485877768) (lf 137454523727976) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 9298276040563618513076) (lf 1135019264605519907)) (node (node (lf 89464347826477860678565896) (lf 17247649818) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 64327403610195) (lf 9224480031222948347974) (lf 64327403610195) (lf 64327403610195)) (lf 17114816759) (lf 8043537106642709839900)) (node (node (lf 93091568025198314593337380) (lf 127552476479496) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14832738461) (lf 3260709) (lf 9150422816960100646942))) (node (node (node (lf 113261375783055) (lf 9298140900131284402234) (lf 113261375783055) (lf 113261375783055)) (node (lf 1056831) (lf 9076842997451894620174) (lf 1056831) (lf 1056831)) (lf 9150666052578913616040) (lf 3309933)) (node (node (lf 999903581619609742) (lf 1157516373229092878) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 181425459019852) (lf 127550328553498) (lf 181425459019852) (lf 181425459019852)) (lf 9372063017957968363734) (lf 7600833256674315042832)) (node (node (lf 12483674284) (lf 1157552658723962918) (lf 12483674284) (lf 12483674284)) (lf 135804250415303) (lf 3187075) (lf 7896044218846057807900)) (node (node (lf 135252682399910) (lf 1125974681821003784) (lf 135252682399910) (lf 135252682399910)) (lf 14967038111) (lf 3309875) (lf 9150666011339979096094)))) (node (node (node (node (lf 1122313) (lf 9371864818334892130348) (lf 1122313) (lf 1122313)) (node (lf 67624193450035) (lf 882782497342177292) (lf 67624193450035) (lf 67624193450035)) (lf 2105553) (lf 3260743)) (node (node (lf 1745053) (lf 9372081009808703979598) (lf 1745053) (lf 1745053)) (node (lf 1459212463857270853) (lf 107763280150566) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 139654084542638) (lf 3539321)) (node (node (lf 125905692598437) (lf 1318962) (lf 125905692598437) (lf 125905692598437)) (node (lf 5302181903) (lf 1125990074983792676) (lf 5302181903) (lf 5302181903)) (lf 68727731871803) (lf 8043492068447412797464)) (node (node (lf 1433767) (lf 1098987169387544646) (lf 1433767) (lf 1433767)) (lf 67626206978075) (lf 3162383) (lf 8043537107742221467678))) (node (node (node (lf 1812045835) (lf 9298086853637220974644) (lf 1812045835) (lf 1812045835)) (node (lf 8389107741) (lf 107761669537806) (lf 8389107741) (lf 8389107741)) (lf 16577798375) (lf 3277139)) (node (node (lf 50029725442059) (lf 137449759055994) (lf 50029725442059) (lf 50029725442059)) (node (lf 179226167328839) (lf 137452107808836) (lf 179226167328839) (lf 179226167328839)) (lf 68727329169461) (lf 3539327)) (node (node (lf 126456052383911) (lf 16510099574) (lf 126456052383911) (lf 126456052383911)) (node (lf 16174948559) (lf 107757643006002) (lf 16174948559) (lf 16174948559)) (lf 8389566557) (lf 6641539521041959993372)) (node (node (lf 11879686289) (lf 7231763262812585050120) (lf 11879686289) (lf 11879686289)) (lf 6241869853) (lf 3293467) (lf 7896026205547059920926))) (node (node (node (lf 94568470151309) (lf 9372062982216054931510) (lf 94568470151309) (lf 94568470151309)) (node (lf 4228243487) (lf 1107963581577969678) (lf 4228243487) (lf 4228243487)) (lf 132506789404873) (lf 3162467)) (node (node (lf 990895282853224588) (lf 738678858970333196) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 128106595147973) (lf 891802890870751258) (lf 128106595147973) (lf 128106595147973)) (lf 9298276040562678857908) (lf 5829873768000938803216)) (node (node (lf 128104447402121) (lf 141303619682330) (lf 128104447402121) (lf 128104447402121)) (lf 12544308438262711230546) (lf 17114783935) (lf 6715398554930970476572)) (node (node (lf 12685058213) (lf 747672307484540936) (lf 12685058213) (lf 12685058213)) (lf 6376087583) (lf 3309863) (lf 8043699237328807100446))) (node (node (node (lf 9346855575561) (lf 9298276008120105762874) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564849) (lf 13153894426) (lf 1564849) (lf 1564849)) (lf 8389238829) (lf 3482023)) (node (node (lf 270361) (lf 88520216166414) (lf 270361) (lf 270361)) (node (lf 181425459019786) (lf 891820483057057818) (lf 181425459019786) (lf 181425459019786)) (lf 9372058511608756486326) (lf 9371765723749927010320)) (node (node (lf 1417261) (lf 1157562554328760358) (lf 1417261) (lf 1417261)) (lf 135254830153943) (lf 3252619) (lf 9297996768450533867548)) (node (node (lf 3825639449) (lf 9076680864566774104072) (lf 3825639449) (lf 3825639449)) (lf 778321) (lf 3359031) (lf 9372080983420424912926)))) (node (node (node (node (lf 40134926016521) (lf 7896026214343152943150) (lf 40134926016521) (lf 40134926016521)) (node (lf 16845873339) (lf 882782497342373900) (lf 16845873339) (lf 16845873339)) (lf 1892581) (lf 3490121)) (node (node (lf 14295670941) (lf 9372081014206750490710) (lf 14295670941) (lf 14295670941)) (node (lf 1459212463857246212) (lf 13153894450) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 7584161841) (lf 3277179)) (node (node (lf 125355869667493) (lf 13154394180) (lf 125355869667493) (lf 125355869667493)) (node (lf 13893165199) (lf 1107975676206137380) (lf 13893165199) (lf 13893165199)) (lf 1702429936633724986) (lf 9297969744653746339864)) (node (node (lf 11745419407) (lf 134149076582482) (lf 11745419407) (lf 11745419407)) (lf 8255135827) (lf 3408145) (lf 9371720695450234617886))) (node (node (node (lf 221195) (lf 8043618185729653817398) (lf 221195) (lf 221195)) (node (lf 16980091067) (lf 135249460641806) (lf 16980091067) (lf 16980091067)) (lf 1892551) (lf 3539285)) (node (node (lf 50031738707979) (lf 88519813054472) (lf 50031738707979) (lf 50031738707979)) (node (lf 126458200129735) (lf 135253218738246) (lf 126458200129735) (lf 126458200129735)) (lf 139104664576181) (lf 918828887084204067)) (node (node (lf 22542605918217) (lf 90170758299674) (lf 22542605918217) (lf 22542605918217)) (node (lf 16174948553) (lf 135247849734194) (lf 16174948553) (lf 16174948553)) (lf 1153060609606779068) (lf 7822131141761518780444)) (node (node (lf 32439284441139) (lf 9002650693891923230728) (lf 32439284441139) (lf 32439284441139)) (lf 8389369933) (lf 3440925) (lf 9371765731446508404766))) (node (node (node (lf 112161730035853) (lf 9150503897146556252218) (lf 112161730035853) (lf 112161730035853)) (node (lf 12819325087) (lf 9002893891570336563214) (lf 12819325087) (lf 12819325087)) (lf 136905372803241) (lf 3309923)) (node (node (lf 52231030431771) (lf 1157532865769537548) (lf 52231030431771) (lf 52231030431771)) (node (lf 119310502109321) (lf 882796790993436698) (lf 119310502109321) (lf 119310502109321)) (lf 1684415537923153974) (lf 8043483056850111528976)) (node (node (lf 128105521160357) (lf 141304022384666) (lf 128105521160357) (lf 128105521160357)) (lf 16443416773) (lf 1056893) (lf 8043591149838238384156)) (node (node (lf 31339772796967) (lf 1044909887320178696) (lf 31339772796967) (lf 31339772796967)) (lf 8523604047) (lf 3506473) (lf 9150512888952648220702))) (node (node (node (lf 82209907429036952849072140) (lf 9372026963314640552008) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1548465) (lf 16375513114) (lf 1548465) (lf 1548465)) (lf 200119438377004) (lf 3277173)) (node (node (lf 1319065) (lf 1098966829294845966) (lf 1319065) (lf 1319065)) (node (lf 761933) (lf 1107993268392067098) (lf 761933) (lf 761933)) (lf 66528440393785) (lf 9298077826646756917264)) (node (node (lf 11879686285) (lf 141302814277682) (lf 11879686285) (lf 11879686285)) (lf 5973385289) (lf 3318163) (lf 9150503880653881835548)) (node (node (lf 8120639513) (lf 1044909887320637448) (lf 8120639513) (lf 8120639513)) (lf 1056857) (lf 3375425) (lf 9371783751342576058408))))) (node (node (node (node (node (lf 141839281766404) (lf 9372080988917983051816) (lf 141839281766404) (lf 141839281766404)) (node (lf 16711622837) (lf 90169349013516) (lf 16711622837) (lf 16711622837)) (lf 1826977) (lf 3522881)) (node (node (lf 7674638256168252850316) (lf 9298140910026889052236) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1450145) (lf 107763145932836) (lf 1450145) (lf 1450145)) (lf 17114652879) (lf 3342711)) (node (node (lf 1351717) (lf 1318938) (lf 1351717) (lf 1351717)) (node (lf 114362968211596) (lf 134148203888666) (lf 114362968211596) (lf 114362968211596)) (lf 136905775554793) (lf 5829873772398985314328)) (node (node (lf 1433647) (lf 141300398178372) (lf 1433647) (lf 1433647)) (lf 8120901657) (lf 3482023) (lf 8855419025868775440412))) (node (node (node (lf 110512261177481) (lf 8043708253324154880046) (lf 110512261177481) (lf 110512261177481)) (node (lf 4094124077) (lf 8560181039900245147660) (lf 4094124077) (lf 4094124077)) (lf 15638241477) (lf 3260747)) (node (node (lf 10330573028833030774792) (lf 9372081016405773746266) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 125358017413317) (lf 16509747250) (lf 125358017413317) (lf 125358017413317)) (lf 16846332147) (lf 3539325)) (node (node (lf 1324083581899038754) (lf 2105426) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 5436448841) (lf 1044926379994791974) (lf 5436448841) (lf 5436448841)) (lf 1135045111048782010) (lf 9298077831044803428376)) (node (node (lf 3288670225) (lf 1157562558757945448) (lf 3288670225) (lf 3288670225)) (lf 14899970267) (lf 3375385) (lf 9150368773764572102686))) (node (node (node (lf 42334217707533) (lf 7896134305132256542774) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228341815) (lf 1098956382188814350) (lf 4228341815) (lf 4228341815)) (lf 1908841) (lf 3375457)) (node (node (lf 10478020867438799962124) (lf 141296371646472) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 57729796874311) (lf 16778215506) (lf 57729796874311) (lf 57729796874311)) (lf 139104664461493) (lf 1135017065582231587)) (node (node (lf 57728185999397) (lf 107762944606234) (lf 57728185999397) (lf 57728185999397)) (node (lf 185823505580115) (lf 1098987168514850886) (lf 185823505580115) (lf 185823505580115)) (lf 115457138711704186634616894) (lf 9297870667660967264284)) (node (node (lf 64325255864371) (lf 107761266884616) (lf 64325255864371) (lf 64325255864371)) (lf 16980353243) (lf 3178789) (lf 7896044219945569435678))) (node (node (node (lf 43433863667727) (lf 8043744288718243676218) (lf 43433863667727) (lf 43433863667727)) (node (lf 516157) (lf 1044913185855520782) (lf 516157) (lf 516157)) (lf 8855486620552901755048) (lf 3195245)) (node (node (lf 122056529404046) (lf 17248141326) (lf 122056529404046) (lf 122056529404046)) (node (lf 8560262142083443753096) (lf 107756703334426) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 140204444672183) (lf 8855148803294062952464)) (node (node (lf 8560118009301034123400) (lf 1157562554194542628) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 65426781003847) (lf 2105593) (lf 7379535384781250838556)) (node (node (lf 135252682408119) (lf 747672310437429256) (lf 135252682408119) (lf 135252682408119)) (lf 14967070879) (lf 3195187) (lf 9150566932148176764958)))) (node (node (node (node (lf 2483134469) (lf 9371783753541599313964) (lf 2483134469) (lf 2483134469)) (node (lf 33539064487963) (lf 135249326424076) (lf 33539064487963) (lf 33539064487963)) (lf 1810593) (lf 3293509)) (node (node (lf 1482905) (lf 9372062994310682837068) (lf 1482905) (lf 1482905)) (node (lf 1613893) (lf 135250937036836) (lf 1613893) (lf 1613893)) (lf 139654084739278) (lf 3449251)) (node (node (lf 10773132748219717271556) (lf 11140382753) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1695823) (lf 1126034055449444378) (lf 1695823) (lf 1695823)) (lf 2056315) (lf 6420178589958019465240)) (node (node (lf 1450159) (lf 1157562556342026308) (lf 1450159) (lf 1450159)) (lf 1794139) (lf 3211529) (lf 9372026939125384740892))) (node (node (node (lf 109962438312073) (lf 8043618184630142189620) (lf 109962438312073) (lf 109962438312073)) (node (lf 8389107765) (lf 9529671694) (lf 8389107765) (lf 8389107765)) (lf 15369543845) (lf 3162451)) (node (node (lf 32437673631771) (lf 88520216551438) (lf 32437673631771) (lf 32437673631771)) (node (lf 47834058006599) (lf 127556503011396) (lf 47834058006599) (lf 47834058006599)) (lf 68727597867093) (lf 3441023)) (node (node (lf 127005338443943) (lf 16375881844) (lf 127005338443943) (lf 127005338443943)) (node (lf 7583965201) (lf 1044926379995054118) (lf 7583965201) (lf 7583965201)) (lf 68727732084797) (lf 6198817663272125448220)) (node (node (lf 11879702697) (lf 630578717978099720) (lf 11879702697) (lf 11879702697)) (lf 16779034843) (lf 3490073) (lf 7822230222052832739358))) (node (node (node (lf 112710479126669) (lf 9298140897932261146678) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228309039) (lf 882783596854001678) (lf 4228309039) (lf 4228309039)) (lf 66527500509225) (lf 3490145)) (node (node (lf 10478164998020239958028) (lf 10805673996) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 99135754527527676485861384) (lf 137455329034356) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 9298276040563618382004) (lf 1144026463994478627)) (node (node (lf 101716168335525) (lf 127554154201114) (lf 101716168335525) (lf 101716168335525)) (node (lf 51132995625029) (lf 1108013059601662034) (lf 51132995625029) (lf 51132995625029)) (lf 140204578889919) (lf 7527046286976412385308)) (node (node (lf 11363716799950966136868) (lf 134149546344456) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 6376087639) (lf 3309861) (lf 9297996769550045495326))) (node (node (node (lf 927837191354318991) (lf 9371927876426256826426) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 466993) (lf 11006148634) (lf 466993) (lf 466993)) (lf 8389533773) (lf 3342701)) (node (node (lf 1318945) (lf 882794047180668942) (lf 1318945) (lf 1318945)) (node (lf 1486237360290627594) (lf 134148203626522) (lf 1486237360290627594) (lf 1486237360290627594)) (lf 9372063017957968363702) (lf 8043564121643404345360)) (node (node (lf 1425580) (lf 1157559255793827878) (lf 1425580) (lf 1425580)) (lf 135804653068487) (lf 3195139) (lf 8043618171436002656284)) (node (node (lf 3825655861) (lf 882780299258789896) (lf 3825655861) (lf 3825655861)) (lf 14966972575) (lf 3326259) (lf 9298239963929923944478)))) (node (node (node (node (lf 13745036271621) (lf 9371927868729675431980) (lf 13745036271621) (lf 13745036271621)) (node (lf 67624193450011) (lf 76971317084172) (lf 67624193450011) (lf 67624193450011)) (lf 1712289) (lf 3293511)) (node (node (lf 1745077) (lf 9372026969911710318676) (lf 1745077) (lf 1745077)) (node (lf 11953868503918762827780) (lf 108862791794726) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 139653413453998) (lf 3187075)) (node (node (lf 125906229469349) (lf 2105394) (lf 125906229469349) (lf 125906229469349)) (node (lf 12322848423588720590862) (lf 891802891676336164) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 69827243499579) (lf 8855148807692109463576)) (node (node (lf 12819226767) (lf 1157559257941311558) (lf 12819226767) (lf 12819226767)) (lf 6376087635) (lf 3211535) (lf 6862963501421172195358))) (node (node (node (lf 106507) (lf 9298140896832749518900) (lf 106507) (lf 106507)) (node (lf 12685107381) (lf 9530130446) (lf 12685107381) (lf 12685107381)) (lf 15638257863) (lf 3293523)) (node (node (lf 50031738724379) (lf 10805641224) (lf 50031738724379) (lf 50031738724379)) (node (lf 118211393167559) (lf 13288226886) (lf 118211393167559) (lf 118211393167559)) (lf 1675407239156768820) (lf 927820693310300176)) (node (node (lf 126456052433063) (lf 17248993398) (lf 126456052433063) (lf 126456052433063)) (node (lf 14027432137) (lf 108857154650162) (lf 14027432137) (lf 14027432137)) (lf 8389566525) (lf 6862900449926877265948)) (node (node (lf 16174686381) (lf 7305550239107557474312) (lf 16174686381) (lf 16174686381)) (lf 6241820749) (lf 3326235) (lf 8043600158137004769310))) (node (node (node (lf 112160656195725) (lf 9372080996614564446262) (lf 112160656195725) (lf 112160656195725)) (node (lf 8523341871) (lf 7305793436785970806798) (lf 8523341871) (lf 8523341871)) (lf 128108608430249) (lf 3195235)) (node (node (lf 1302559) (lf 1157515273583230988) (lf 1302559) (lf 1302559)) (node (lf 110514274869385) (lf 90165456699418) (lf 110514274869385) (lf 110514274869385)) (lf 2023543) (lf 6862891436130552741904)) (node (node (lf 97318121808009) (lf 135250735710234) (lf 97318121808009) (lf 97318121808009)) (lf 12544308438262711230532) (lf 9445881521099733975230) (lf 6862972507520915324956)) (node (node (lf 16443154597) (lf 74770146344968) (lf 16443154597) (lf 16443154597)) (lf 6376054863) (lf 3326247) (lf 9371864810638310735902))) (node (node (node (lf 44531361898509) (lf 9372062984415078187066) (lf 44531361898509) (lf 44531361898509)) (node (lf 1564833) (lf 13288128538) (lf 1564833) (lf 1564833)) (lf 200119438671948) (lf 3506545)) (node (node (lf 270353) (lf 141296774299662) (lf 270353) (lf 270353)) (node (lf 1679437) (lf 107757643005978) (lf 1679437) (lf 1679437)) (lf 2039929) (lf 7527109330774125920272)) (node (node (lf 3020201997) (lf 10805198898) (lf 3020201997) (lf 3020201997)) (lf 5973401685) (lf 3260675) (lf 9371783744745506291740)) (node (node (lf 8120639541) (lf 891787498513547272) (lf 8120639541) (lf 8120639541)) (lf 761945) (lf 3359035) (lf 9371765736944066543656)))) (node (node (node (node (lf 40134926082057) (lf 8043618181331607306286) (lf 40134926082057) (lf 40134926082057)) (node (lf 16845889723) (lf 891789696731332620) (lf 16845889723) (lf 16845889723)) (lf 1990885) (lf 3539273)) (node (node (lf 116560313417880) (lf 9298239996915272777818) (lf 116560313417880) (lf 116560313417880)) (node (lf 117111747322053) (lf 13288128562) (lf 117111747322053) (lf 117111747322053)) (lf 13577380161131920359472) (lf 3391869)) (node (node (lf 125356406538405) (lf 17248583748) (lf 125356406538405) (lf 125356406538405)) (node (lf 14966972559) (lf 1125990074984054820) (lf 14966972559) (lf 14966972559)) (lf 140204713140467) (lf 9371765728147973521432)) (node (node (lf 3288719405) (lf 141303753916498) (lf 3288719405) (lf 3288719405)) (lf 6107586587) (lf 3440913) (lf 6862972508620426952734))) (node (node (node (lf 1155085) (lf 9297996782744185028662) (lf 1155085) (lf 1155085)) (node (lf 12685058221) (lf 137448483930126) (lf 12685058221) (lf 12685058221)) (lf 1892519) (lf 3359063)) (node (node (lf 10404369013426366930954) (lf 74775447945224) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 126458200178887) (lf 137452242026566) (lf 126458200178887) (lf 126458200178887)) (lf 139104933028053) (lf 927836086473162787)) (node (node (lf 57727112241189) (lf 141298250317850) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027399313) (lf 137447141425202) (lf 14027399313) (lf 14027399313)) (lf 1153060609204125884) (lf 7895918118056491204636)) (node (node (lf 1378131176279400482) (lf 9127018504) (lf 1378131176279400482) (lf 1378131176279400482)) (lf 6241755165) (lf 3473693) (lf 7379535385880762466334))) (node (node (node (lf 1171471) (lf 9298077849736501100602) (lf 1171471) (lf 1171471)) (node (lf 12819292335) (lf 9076680867865308987406) (lf 12819292335) (lf 12819292335)) (lf 132506789159081) (lf 3342691)) (node (node (lf 10551960982613844549658) (lf 1157552656979132428) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 128106595131529) (lf 891803990382395418) (lf 128106595131529) (lf 128106595131529)) (lf 1684412239320891446) (lf 6420178585559972954128)) (node (node (lf 128104447385737) (lf 1157552658589745188) (lf 128104447385737) (lf 128104447385737)) (lf 1098999269854716100) (lf 1056889) (lf 9297969746852769595420)) (node (node (lf 65424633258023) (lf 1098953083653931016) (lf 65424633258023) (lf 65424633258023)) (lf 6375989279) (lf 3522857) (lf 9298086841542593069086))) (node (node (node (lf 82209907429036952849072136) (lf 9372081006510169096264) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1548449) (lf 16509747226) (lf 1548449) (lf 1548449)) (lf 17114734823) (lf 3309941)) (node (node (lf 1319057) (lf 1107974028549603342) (lf 1319057) (lf 1319057)) (node (lf 630797) (lf 1126007667169984538) (lf 630797) (lf 630797)) (lf 113643749955258445950943288) (lf 9371864802941729341456)) (node (node (lf 12684992677) (lf 141303619682354) (lf 12684992677) (lf 12684992677)) (lf 8120901717) (lf 3326211) (lf 9298077833243826683932)) (node (node (lf 12416639157) (lf 1098953083654389768) (lf 12416639157) (lf 12416639157)) (lf 106390194915959185433296928) (lf 3408193) (lf 9371864816135868874792))))))
set_option maxRecDepth 524288 in
private def p19886 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x111c3b28bf1109230443de84b1012e20b2608c5630ace21541c380910e3d1ef62b2856310ae08d41e0856910a60cbc0d580f70ace21542ac828b0f792fc62b2856310ae08d41e0856910a60cbc0d580f70ace21542ac828b095e0dfc3dec5050d161a342c185850b76167c32580cd00fa0ffc06d805f17e21ef2607c5630aca215c60b856710aa1564147829f109212bc1bf83b9181e111c282868b0b0618ec1ab4c0f9796005420a841105120a141728167088a30160ca81369797158c2b388550ad2214c2b28857082a10441448285181e111c22587f717960b9c0b4847108de10bc405884502260a7c41684d50962232a5e5c5630ad2214c2b28857181a158c2b488530ace2154607844b0fee009c37a80290e3e304c6088415081a306c186829f05422f2c602880b00862fec3b24c058ac615a4429856710aa112c3fb856505120a040c28c05022613525e5c5650ac6215c2b38855109212bc2b4885305120a04470847109aa2f2c4054c1b8ac615a4429832f0ace21541c380f5007e30660408c158b3e16142d580a6981f158c2b488530aca215c20a840d08e211bc4058845182e3054607830d007e014402986f50eca03dc0d583c1046a302c2ce85830b76033a60bc5630ace2154208828503fa304c5ddcbbb0e3d30562b1856710aa21241bf856510ae12bc2b4885308de2114238880b0ab20a2414085050d1a16142cf8c151192301c46586f5084a06ac26a84cb181610840c2811308c930562b1856710aa21241bf856510ae12bc2ac85050d22161c2ed868d0b0a167c2b4885308de2114238880b082a103414482811822302c186818505420b7c08389a1029a135408987f6981700fc02886f501ee302a609c1fb03fa1fdc014871e982306a40d587f7004e1bd2607c5630ad2214c2b28857053e3036237884498170cbc0404c098d421a7a603c41505160a24028808a8c1f19143074c058aca158c42b856710aa212425789328b63162c2d84c0383ae1332600c51512b92ffe20d860b17fb1a5c32a4bfb881a0a2c14080d497f30a0413c857504412fde01d82f097eb04fc4024bf3869215de00386350ce215da312c43b091d163634b858c8baf175c31282b2849f06cc089816283e70de42af81f3049e1364138850317ba18025f8c279080a03aa5eccbd907fd2fbe1ff8bd906ad2fb61ff85470d52191a5f5c5f1039d2fa6217811e91bb10a408f44a387c60f0c279433d8ad20cf425148db91b623741464be7880a101c1464be58952079a5f1c56909450f0e1e183c5055517fe2ff827089e70ccc279841897ab2f5413844f385a60c82278c4f1084213ca5f0c58b0ca52f7e09681e297bb16143464bdb87fe16ec3508648879b03ec1e6805301a92f663248bd78d4218ea327c5890c9e0ffa5eac5fd0d531aac3544b1f873e2c7a5e9c38d0a152f4621382a8979f0dfc1ab4bcd86ba07625e5c1130309235e230850c91ab235c46a828c92cf096c0b94965853e0d7a2f9c96512ce0a322dec0cf039e16f434785f2979312a42114bc7894e108a5e2c113047e07625e1c43908452f061e5853e977f07440a7811e977b111409b4bbb81fa02b2072c0f904ba03922cbc2f10b2e1a643114bb9974a18ca5dbc43b08451666341859889eb153421d84f48bef1aac2fb454b8ab6152a5dac55d078209c406785ff17671a842dd4b8f8ac2127c13886730cea180a23cc55d0ac211e25c5c6830d352e2616a82b8933f060402a467f885a108a31bc6ab0c7d18b6355862c8afb18dc25c857d0cfd199634b866492c72e5409349598cae106a412c5690aca158c415882908de209230bc41505160a2402880868ae7191430b40d78ae6001a060c0d701812406003857b8afa15ea2c0c5810bad18962c086188aeb048c2ba84a90bd310ec5c545758ad215942b18575083a107c2488523030e08342f48b89122d17a62ba89810aca158c20f8523041a15a420e8491030e17a22bac5690aca158c48b8575091e125421081870a4608342f4cb8f0255179e18a8b6e8257040c2f3812a8aeb245c08185690aca158c1878bad0a4a14841068421094e12440c3816b03362e244cf8959120226a401c839f05ea18942ba85e903822dec0e2812112c52e2608181df17122e0a5d8c1030ad2159c2318465058204e415881270c2e19142ea4baf8866118a5d6c40d080a0e9a5d5c5750c4a0bd25d4c367056a0d245d3c6130d3218c25d2c6830c492e8e305856d0ad715ac0034ba1830204825c1c10317052e7e2bc8b808ba316042e84b63800e2d8c0884b9d83be0d9c5c94b9b8c8a18da5ccc41b068e196c5cbc6710c692e5620d85d30d32195a5c9c34903862e4631b86450bd92e3e0ef8936971b040c0ef8b7788362ddc0e14b8b8ace158c142827903c613ba2f3c5d30ae2179c0e14b8982562e1e5ac85e6970b06fc2f385710ba604a25c1c1df03852e0632d841a96ff1a5c2e34b7d96f62ddc20d4b7b839607022c8c6970b212d6e5ad862496f307045bbc65b16eb19c42f54b7385e62dc600386250d0615ca5b7cb6905e918a6322862896db0be41794b6b85e62da65ae862496cf18845b2c6970c152d8e2e386970ad52d8632b8b5f8d32184a5aec5750cb3196420d4b5b8d0619625acc6990ba52d5e2b48563032a12425aac10302552d4e08281be96a30a24142812d02c9) (ReplayFast.packedGroup 6 0x29c30f80ce8d031a64340480b8ace158c22084ee8fff0a1413c81e28bd7040c5c244ff8e5217aa165c4cf059613fa2f5c7f7123d0de62b485650ac60de42f588aa899b133404b84ca8fef0be408c47d7885a047a00ec01d11911ef644a806311cd1e062b285630ace22b42b488ab082a1044173887f0892006c46446f589b2226a345c5670aca158c45684d91139182e2b285630ad222ac1448281030a17ae239881a86f315a42b1837889ff0b144c8401f8ad2159c235856311521cac402887d089e007c464437988de11d440c41198dea0464256860b007e17ac22385670ac6223c2b288910ab21044202828b04f203a43eb80f10eca1e041e08235019e16ec2c1868b0a0a13fc1bc84d706ea220a3b2c5670aca025404982ce8e530d745e546ff844205ca37ac5630ace223c0fe81f70e52023c41946cf8b5e028a08cc5670ac6223c2b2889102320a1414081d9106612c4499465b850a0a045e645a585be0a9a2c5c58b0b49182e14481190ac61594448856911160a040c2860a8bd7159c2b1888f0ad2222c2f587ff089624aa2f5c5670ac6223c2b4888b0bd60464144828502d2196c43d84491255196e1408289023206142b1803f002a159c44785691116009c01486ff0e5203dc0d5832f01020e1c32bc1fd182904662b18565112215a444581190c1518d65b0841a8233060408c45bd81e616f22bcc5a90145046608385670ac6223c2b4888b02321124225887b0ffe073437f857901ee17ac08988330ace158c44781f70aca224411785691116112c3ff844910f6073c2f885830b5218d400a80290e5219561c380a68c6b111c20a841105120a141728167088a2d5a2f5c5630ad2222c2b2860b1121174e21681d7024115e62b18567111e15a4445811908961ffc2b28891096218d441941cd882a0a2c1448027011504662b18565112215a444581cd106618d408c85710ac6073421486cf0ace223c2b288910ad2119421a85d3050a09e40f280990caa12bc296841b0cb615e432b89710bd625aa32bc1df0aea26b232ac9690a5a15d44c145d3823215a4214856708ca19542e9897e8cab158c0e681d7106518d6089860b88e220522b8c4290ad2159c21c815308c907362b385630aca071408c84290d9e15a4445841505160a241428279039a133421084a508ca118c0af81530116079437f809901ee06ac20d82c1038a15942b382cf0696158c2b4888b112211c440a822f111e104420286550cb615b42bc860b0c6a0a542b881bd10c205ac41281f311060d141b882d5130d15c61a589810f7a25e20e6c5630aca22442b3888f03ee08bc25881c5023210a408386cf0ab2195c0e685f10b061a2c282838310f6106c08f84570ae1195e08c85670ac6223c2b2889109621b3c2e985710835174e1428279087210d44b789a903ca077c04c45718cae15c430985d30caa15b430585670ac6223c2b28891096222cc470822f023210a4367856911161054145828908ca118c09c815f02a60b0404588cb12de1bfc0048127025206ac14c81f313160acc16a89968233159c2b1888f0aca22442b4888b08e2205437a842d0232268425888328deb158c2b288910d9e159c44786f5134212c429684af134e1d94254899912fa268c5cf85eb8bd618d40df87bd89b20d123b2c5650ac6148c106841b16f225f237ac5650ace1bd4601471f8caa106a37ac4ad0ac6159444888df020e159c44784a7134e075c2998833059e0d741a581f7133215644c48011053a073c30585f10ada160c317868b068a0de4282467388362d6c178461f8b761a842d4461b8b0e19ca26ac8610a2a2222236c5690ace26844b0815f08d711b420e846a899f231446182c311910b3e26a841f099d02662b1856910a6159442b880b0ac615a4429856510ae30342b1856710aa026438f81fd01ea2eec42083830ad2214c3b282cf00a21bd40d58c1518150b3e3b285630ace21542b288570c3612c441680990e3e07f42b4885317762104224838306561054206828905020c340c2828f020e044c16787f70c3e06a40a6858b0bbd186e2b1856710aa026438f81fd0ad2214c5dd884108920e0c195856510ae156420a840d0a0a11bc34888450b0e186c3b282cf18220a3c18647658ac6026438f8bbb1082005400d8c070de9026642485630ad2214c2b388551776210422483830aca215c2ac82890502304c5f8809b013220b43b2822f03ee14143de868b030a160c0838bea97e321242b1856710aa15945f888569827158c2b488530aca202c42b4bf189622fc2405c4711015304601f85630ad2214c2b38855177621042248383065615640fe85050d1a16143de80f50b3e1d9402686f5035602023dec03f0ac615a4429856710aa2eec42084490706159442b87bd08de1bd4028884497e3026c41648498ac615a4429856710aa2eec42084490aca215c42484af17e20aa45e8842b13412fc62b18849081a10542b1856510ae15a44298bbb108211bc422830d007e159c42a844908e2202c02880530dea1d945f881fd03ee1c7c047882c981f10842314bcb88560aaa5ddc5630ad2214c2b28857181a158c2b48853181e1fdc5e580150aca215c208828508e2202c60386f500322eea607cbcb002a158c2b388550ad2214c2b28857082a10442068471182e202c60386f5181e0c34173803f00a6)) (q (ReplayFast.packedGroup 6 0x8841d4807a89df007c23885f1094a13ba2f8c5650ac6159c4568411080a0a1413c837503ce227404c84d9126d13be2b18567088213bc5ab87fe8bcb064c03845e1803e15942b1847100861e422edc2d7054d16a607a81fd070e028c42a85048b0b19442e04583894a108a2bcc68b126d133e21584228297052c3c6877701761d22221c4ff082a1034184414b82961f44058886e877b0a24140842d03090a8e14f830c80f715942b1881b0f3a205c03d880e839f007c2b3856310ee112c3fe414b816e02bc3f5401f8ad2158c00f814b17f61e3a0e6c2ff11a506961bf80f303fa029c30f80ca82f30a1413c81e30886079a0a5c14b0b0616ec0d285630ad2007c140828902f2061440c8177121905e60e7814b0b0618ec2b285630ad222ac1e0801f0ace22a420a840d02f20c34147829f112e12bc5e741798296160c208840d077a05e427f835e82f3158c2b485651156159c4548179096220e40a58583012e0ef20bcc1cf0296160c1de82a302321a7c2dd85650ac615a445582350782007c2ac853902f2011438181cd099d05e628785650ac615a44558235078203cc00f828104f20334110817911b10ef608c85650ac615a445585671152225c257837f0c7616ec1e080f305960c041ab41cf8296160c31d85650ac615a445583c1003e159c4548415081a21f41c181cf112e12bc1bc830d02320a441ab4379885e0aa20e7c1070296160c2f885650ac615a445582350ace22a444784b103ee073a0d2c5630ad21594455823503470f0407980ce8297158c2b480f30ace22a42d4814b0e560e1c0fe80a28297158c2b4814b011e20e20a5c5650ac615a44558567115212c40e2801f082a103449982cf09fe0d74186401f8aca158c2b488ab0ace22a401f88830e5603d41c381fd06f215942b185691156159c454801f107212c43b28932813b03d41e082ca80f702c4600401f80f615a42b382850502027400f8571087215e40ec401f813a0a1414081a3003e076421783b8803f01ec2b48563013a105400f841102960b942228135034606943f885671152220c39581fd070e03d42b288ab0ab20a1413c84ad0856079c26b84a509da140426582b70d1a0a7c449858502320f7c191864b0779161e2d6856d8cea176a0a5c1a3002a052c300842b013a0ee60c0811c8347027400f807b082a104417382e1002a111409a814b095a068a0dfc0f51029068e2b185670ad222a4441872b070e03d42ac828504f2218426b81e68297158c2b4809d100a01ec09185671152220c39581fd070e03d4142828103b2041c05385ad0302161c40c85db0346052a00fc883005e007a04ec5630ad206fc2b288ab012e225c1dc809c837f04e40e285630ad2220c39584ad03ae18042b185670ad222a40fe838701ea1b4c2ac80a3122e243448f85af0026162408786930b8e14042b684d70bca17840df46018ace159414282790856196c26584a503ce02642f0c5630ace15a44548411080a24dc1ba86f48b2f1a3c2d54579884a11921bcc78f07820b2c30f80a2858f180413841a5880a0a2c13c80e882f308644394093850a0a040ec407b8ac615a4441872b0ace22a416388b3030e01ec473843d091e0c3c04988a102f217843508578812722cc144827900f60b1c2b48563087a123c187891311ce101414580ed0fe2061c2b388a911061cac0fe838701ea15641428015014a16a42d585830b0a17843008179121a06940498271027620140b287f705b208ce2138462812715942b18569115608d4117878f012620e20d2c0d9121105e601d803f0ad2158c2b288ab020e060440c823302f206941bc859700d115e60fe838701ea15e2459c2c7105315a42b1843d09211fde20a840d123e0c143fb42c78ac6159c2b488a911061cac0fe838701ea159445585591052005405285af0b121a4c16384470a0a12bc2588897111f025c41c42c78ac6159c2b488a911061cac0fe838701ea20a400a80a50b56161432585a90b0617842dd840504f20a2c03d80ed0fe2239c491891305120a1449582c702ca2fd448642c78ac6159c2b488a911061cac1c380f5007e15944558559020e060440c823302f206940a083790e06201408c8027009e21f43c782c70782033406d83fe9053158c2b4840504f20a2c03d80ed0fe2239c4918913110610541448089111e228445987030852061c0318433176101ee0cd85630ad220a4459805f0ac6159c2b488a911061cac0fe838701ea00fc00a8083014a1c0c2d581a10b0a167c03d48b3914206040b748a19172244c2b4856305120a140b1890d027a20121dec3bd07fd226e07a8c188d9f1a4c2c486ce911f10542088289050a059c172801e911710ac182409d8ac6159c2b488a911061cac0fe838701ea00fc2b288ab1266028c25784b10b52225c41c8583013a16ec165878e911310a423145f58d5617d2441c03f051615942b185691156159c4548559081a101413c8091011e0234074889710720b3c3c787f1077212bc11788b3059625542e080b10b12228435283a90a1e14e22cec1690b3a0054040487b97b60332430c1fd0a02029c42ac69310a719442d7401d889a0072267c097023d0b2e11a80ce85930b2c267898505922622424c58901ea16bc0534845905a191a420c5ab0d1e192a419c5870b4120b635585c2904b10442028372902b) (ReplayFast.packedGroup 6 0x159c456801f05ae01f4495844b100e0a141448167003a0ab42b2856305161044202827901d202b43fa872d01e201ec15b85e480fb15942b18567115a007c144828502d2201c225804e809b15a42b38025886e0b54119401d91ce00741458411050a013403e82d9015a0074026807d05aa00940298411081a0a14140835f03b2158c2b2883b0e5a01f42238567115a156444c84b30b5101f60268025003a15942b18567115a007c145840505120a1413c892b0896201c0b480270e0a03b43fa806100c620ac44a8b51056e0ef2027c0531342257c2b28563050a0a040ec897d039620ea026c5630aca007c2b388ad10fe1124026892b0ace15a400e843708c6109c20f82bd08d600742088405050a09e41ba804f101605540f1404d8aca158c43f828b082a10441448285002a0224382801b015a1cb2012c04d0ac6159420a828905160094044870501ee00741568411080a0a1413c80ad01da1cb43fa801b10fe01ec15b87bc80f715942b18567115a0e1c0fe8053050a09e444e83db1266028c2d386ab0c7e0dac26b84f90d1624ac42b857103d5013601285650ac6159c456828b08220a14056872d070e07f4026404f9186014c46585650ac6104420688c706be0d4c44c404d803e158c2b2841505120a2c01280890e0a0cbc0d58567115a028444d804d088e1124225878110fe01ec403404d8ac6159420a8289051600940448705003a232402682d50125009608385650ac6159c456801f002a013c0d4807d004e0094403872d089607ec04680f5070e161c053407d809e007416b83f9035200542b285630ace22b400f870500fa112c40380290e5a07f41c3889b012700fc2b28563082a10345fd830d0f220114448408d83f6053203ec01d009e0b64495404f802a041c00e82ad00a615942b18567115a007c2ac887f065611241c182cd08da18743288677009e1c140d5849e809f007402685650ac621fc14584150512021c027842f06f20a9c02880970241013e00f85650ac6159c456844900a61044206898906be226400f85650ac6159c456844906a62662026c5690ace10dc444401d8ac6159420a8289051601340448705009e007403e843916ad01f603e85630aca1054144828b009a0224382801d084e15a42b3828502c610cc232404f882a0134208804f05ca15c42c4404f809e158c2b2841505120a2c02680890e0a159c456801f10fe112404688fb119201d446f408d80fa10bc2b48567175d01f602785630aca105402685690ace1044171807d10fe0b242148bae80fb10542b28563081a0c343058890809f15942b1828b080a09e402780eb0fe9013e2b28563009e1e4401f801f082a0a24145804d01121c1419781ab0ad210342028321112a018c03e80b1114e0eac2ba88ed087e123a027c5650ac6023439685630aca1054144828b009a0224382803f003e06ac1978567115a0e1c0fe889b0032201c20288250b1217c4278812d064215e2026c5650ac6159c456801f002a0134224844b10fe201c0d48029004e1cb438281fd070e0cbc44d85630aca007c2b388ad009a112443f844b100e009c3828029082a104422382e1009e01ee01f85650ac62fec3c885e1008a206c4488113053e01ea027c03f003e158c2b28567115a0134224887f0896201c013870500521054208844705c2014c027809300f72fec04f404f8aca158c14f8891008a02543c8404d8aca158c2b388ad0b3601ec2cd81a912560b7c1fc85630aca013438280f7002a013c32885a3010213bc33c86090bbe16bc2b388ad07f6201c01486550e5913be00f8559093d0fee01f85650ac61054206828905020534083830d030a2244023881a809f166c1fc81a9003e1564277404d8b3624ac16f81a9002a014c2b285630ace22b414584150512021c0138025007e201c39681fb01ea0e1c02783fb1132167440d804d0f2206fc053822d0b5e20ec32880930bba041c0a6459d8ac615944488473003d0fee0298411081a0d7a027c5650ac6159c4568387007e014c208840d00a2013c40d8791046206fc1af8898837f0eec0df43f9802a15942b18567115a007c145841505120fec1fc832f06521c144488087004e0094028804f007e201c396881b0f2207ec11881be8353007c2b28563035206ac40380270e09166e2b48567125611ac0aa85898ace158c1428279104a078c27885f08af3158c2b4849489ff19442d144cd8ace158c21a84ec80f707ec0fe880700521cb2029c05300f6158c27f8567082210142f8837309e205e427643bd90ae13c42bc40538aca159c02983bd099a13fe25285f08887005444d40c9894a109421a8422818f115c21140538ac6159427f80510e0a014c3c8803f0b12032203ec0f700c60f7c03e859b0b421aac33a85c30b7e038413380c68193032422145898ace159420a840d03ae0c141ae82ce819315942b18bad114e0a2c2028279088e032407487f48193007c19781ab01ee15641da80b10192170432884ef8cee127a221c01f065e06ac07b85650ac6159c456828b081a1014144828504f20e9c07488a70fea0ed405880c912a216ec22586a10b3a201a00ec01f0aca158c20a841105120a140b482e5100e007443f407b895a110c01f85650ac61564206840505160a0413c876501d213bc40d8753046a03cc1e080cf0b82162435285390a1e))) (q (q (ReplayFast.packedGroup 6 0x35c34b8ba50bf90b4618c82d08d3f14a4290823d0a7d17c6101850883db0c542f841e983da09cc0f445f18be20ac234ec20d17051a6e21382d5054d17f616085fc8c67199438f460b868a18cc3178ba516ca0bc430582948d330b0415d469797460a62347c1c516a51a365dc83468d17129c21284228c270e7c309468585be2f42341c2ab06960d1a33fc2d705510b4616882ba8cfb10dc16a82ba8c3f04f430f4663886e198a33dc00b120119d65cb83488ce3171413846698b8a17e2331c2d5057919865cd834512020a4c15946358c6a0aca32fc34b0555197617c86728cb7109c211465783962d4a32ac2c106960aa2329c13d03d5113e26f844f025119460e281208c9b054408d45fb8bf6106a325cba70689074e0e9814f0fad192621781208c8f07540904645896a11f2181c303055519060e2811a8c7f0b14159463b9382003454345fd8bfa0aea30fc00b021918761b0830f057d185e1cf82bb057a0c3c1b0861385ea2ee42ec460b85820c3c15d460985ee0d2c152459380ea002406b85930095133e25384ce8c0f10f42f346058c9e1aca301c52b093211da300c42f055517f618782f08bf72e6c1a245f185e20b0417b82a68bdf2ee417945e7894e19fa2f1c2d70059178617f82f08bbf0bc45b382948bb30e7c1a440f5862a0ad2026c0f5009916f611685bc81e703cc5da45d782062e720dfc381037d06961dd81a4814f0e0405342cb81e60b2a2e3c56711ad14162af85048a07157c28140cd81e60332065c0f30195151e2ad85468a93156c2a445438ab6150a2a2c55b0a8914062af8500821b0404086411182020442087c101021d042e080810a810303dc04040a381ea028a052c0f5014914e62ae85388b8b19442e240078bf6001a2e1c5fb0bdd16de2fd85b68b6b19142da45c18d1e19022ddc6710cf916ce33885b28b5f1a0c33445938d06164a2d5c6990cc5163e34c858e8b531a5c33d45a78d2e198220dc65d08350ffe32983fe8b4b19341ff45a38c960ffa2d0c64907fd15fe32383fe84e31814138456f8c0609c2003c57f000d03c62b7800681bf03c406f40e181e2038203fc0f700fd167e0828b7a838304140e04129820604a2092c1030249049e081812681c703c4071459d8ace2f4a043c0ff010d02461da8090849f0814127459b8aca2f022abc2051789022e07f808a811303fc04440d581f60352074c0f901d114fe2b2853e8a1b159c286450b8ace142a284c5670a11039e07c80e681d703e4075453d8ac6155a29dc5650a790f362b2853a86e320a41b8424384860f322c4c43f16ad161e34785d88af7126418784928af309c41ff8be10c0d15c62fe82708ab309c4304860689df10f418e82be899b00f4262c2f916d512ee01d85e6893f061c0b944958d56178a027c103009d122e106846d82ea05c2235c1051725100e0c9813686e303b42b48563082a1014247849103360c82194c1050396042a171c4f909bd0a2e338868482f319c434e40ed887a10fc0bc840304f20a140f28411080a0dc4194805f05160b8407682e30652017c2b48565103a212c42687b50916211c03186f308d605c430b846f108511ae40e8565109a15a4425816b08e22022201c32900be15a42b18415080a061c1908494865310fc19441c3820a070a1fdc6990c260ac21fcc41b17fa171a1dfc39d0746253200fc5670ac6007c452844b100508ce206840507550266119801d0aca02641198513109d0ef62b48565003e227c289886886530ca42ba8912870700f41d182f486ff2d7434d436b820a2dda0bcc5670ac6104420281788657106c003857b0cb90ca613c88e70502066c37f42e392460b8c49b412b830e04aa0bcc17906e613c2171c367124d0b86489893703be245a166cb9502510b2632f841a8467159404c883d0a2220fa00ec5170a2a00720fdc1cd07460bfc47141eb8206258a033c1e30dca019c37741e380c601943d141a9910e22142388810814f03cc0fc80a682c712ec2628422810f06d404341558ac2127a067c565040e130428440ad884e1692050c40108060c2204ac3ff108a038a048c0f3045202dc065405381ee01141df80ce809b07f41c383ff1082028a00ec5630aca007439680530ace22b4047883b012222642598932803b0074026801500be15942b18567115a007c2ac80f503fa0e1c05385af0b56194434786930b3e17c426b85030892112c43f88070352009c382832f00fd013602685650ac6159c4568559051610542088285015a1cb407a81fd070e17c426b80a110fe0b9c2238094814315942b18567115a0e1c0fe80f5003e156422480958d9e140a027c5d702510136027804d084e158c2b48567050a0a0413c88250be210d426684f108ca12a45ef86fe809f007402f85650ac6159c456801f082a1044027809511320dfc4958449089621fc40382e5004e00a400a81a90e0a1cb407b832f0cae01fa04ac92b009e007402f85650ac6159c456801f082a1044224844b10fe201c172829f004e00540d4802911221c143968329012703dc0fe8387182a01fa03dc3090549013e00f85650ac6159c456807b10fe1124027842f003e15942b18567115a21fc224801d050a0a0413c809317f208844b684450326108c5f28136812725444be801d0aca158c43c8219134e15d44b6807d832605ca03dc5650ac6) (ReplayFast.packedGroup 6 0x6be10081af025a059a075c5730cc1009e1f880ea8007009c0ca8002829f06040b8400382e6009c3cc85670682062c0c8816b029e0a340018237025a046a0a7c799004e053c1dcc1d102350d063cc80270b8e05bc013843f0ace1e640bf817b051a096c09b802684fb14ec26940478302011a11fc429047b10d45e44047808e05ba11dc2c30531088e292821d8a52129c29f41b1891e01ce24b81b117c5011e0cc817103020ee40238073024106fe3c8853881130e741a34073846e06bc146405d8242081408e405983a2056c08f404783020ee41028120804f04140818a9280071e640bf80030c8d00160a8800480071e6402c879902fe10bc214842d00060c3c13d827d020a040c5948b2702e2009c11b81670235009e3cc8103020a2c8c0bf8171047608dc11e821d02362cac296802714360c0418386cc804f1e640828103133e009c38286c705862c92011c3c9077d001608e823f023d000e3cc817f044609f400281050006040c0238059068200fc11c8171030e066c11d8237047a0874525805500ba048408d8473165601cc19d842d085e01a40448b291646165400a80230a5a2d9435c86c50d760a740f881be86831e64023817f06821af4205c23d02e10d063cc817f060e10bc3234059832a102a023c79902fe09f408286c1024210a42178be306720cd41a086c90d7e016435b804705f22872360c1d50f31102e0bf816e8617073c0a8841d02690c1e185840b060d1af623986cb0d7a11c436644738d8211cc23786c28d831b0423a86d0858b0b1414c407d8e9e01f23ccc10502022a1211cc173047205ba3cbc19502dd1dee5dc83488ecb08740b845f3888a17ca3a7c13302de096c10085e88be704cc100817304b617cc0b946f587de0fc424b4645830e05b22f9c16f0bd306cc11c828c8b8f053c5df841d026504c64b381308b8b05ec0b74589856e0c822bac90b116e15a607f80fd02a200aa2b2c0ff01f215922b3c105122915960c9806a8ac706540b944ed8876153427644f396b22d7c15984d9025112f6219868a8947082c2e341f783ee12c42804459848a14ea063c459018d11565f1853b08aa1066345853e80ef1714327807701c1105625e8422815702ac16e802c882312a45db440d80ba015c0da8088803b00742514405803a13ca1dfc01d08310a3600e828c875704e40924371841a05ca170c0990fd10b360588774851320844118511103d035609c811e803b007406a893a850b0f8412c8bec8233046414e42818ef61f54057885a84f31cc43cd80b70f2d08ce0e5883683f7161406541cd8272114a08cc10117fd045608182cc81db19645d28b81172e0464176401d877e07342c480ed0ad2158c1b8819b091e0c3c00e8103020a25a200ec01d0cb22e645d2834b05ea0bb401d82f7055604520e6c0ed0ad2158c2c4837112d6066c247810311ee0c3c32c803b175506a617a8119861e1bd415f409990da02bc3c5401d8232007404c85690ac603b4248819b091e0c3c20f856505120a1414082790a4605c448285f302ea06a43f889a7084e1ed44c78bf7002618845bf8b650cca0444322829c835302642b4856301da12442c48975003a0a24142828104f217cc0c38818823303542b3401d803a060406a856702e1026628782330ace162414282790232079417080988233107c2c485e8822b1054208840d080a0be43b2401d803a03562ba8589122500760e6840d080a0eac20a8309003a045406a81a8822b07340fd40d5882a103418481cd0232158c0768569091e0c3c2b283a30a222044469401d81aa10a4216842f039a103420283ab082a0c242b4856301da124408a816b03f6007440541fb8b12158c0768569091e0c3c4ae8975007a205206ac1cd081a10141d5828101aa105418485690ac603b42488289050a09e40c281a903f617cc4ae88e302ee066c3a780eb01621e620fdc2810512061408c85650746144449f881302ee234a0d4c5690aca06a20e6c56301da15a4247830f039a07ec407803d05ea10bc17f8816903304fc0f5481784f20a04142828911aa04045b44815820619ca408c0370d9a19ca407c289050a0a0413c82ff05f2236a405c565134226244a8852d05f20e8c4434809873e0d1a403c03d05e920165b482ec9007004c14c47ff97ba168a14dc2c105351ff61a9829a8ff72e045ba8b528fef061c0b747f1934e10944d547bd8a6e15e21fdc31507f62fda3dac2f9131d1bd61b083488c6718cc23e467580260a721dec13f024d073e0a8811c803f04e437a401d877a073c00e801e8acf0a0413c8220877b15a42b38565077a0074288887110ea112c3fd43bd8aca0ef433a844b1002144c3fc46758ace1594451851310d5136e27c84da8c1b19d4306479d807224023c8cc090b4116fe30d85be8f1f0e741a4478d802604322c9c0330b251e0618782ec8c4717245ac812887f70fec311477782a204ca2d2c597014909be424827081ef03dc2d285a31066165c03f826f01491d9647788f10831114627c84508ea713dc26f4749925624a4146472d83b604d2395c1df02511676105859c8e0b10f415d4703929a252c14646ff83be2d4a37ac1c5023d1a3e0ef812902721a3c08f46f386ce0aca377cbd50a9106ee217833d037606dc08e46d385820d8415e42b586c20ad2367c41d05751aae17c829c8d43)) (q (ReplayFast.packedGroup 6 0x3bc2ac857104e21a5424a84ff0a0a112422587790e9a036c071806100c61d64246878281c703e407d874101de038c0c48763072a1d6206dc0fb01fe1b7407c87410826105c1ef83db01b61e0c3c2807f056e0054172439585060a1c244812d0bce059210ec0fb01ee1e2c207827f043a14ea136c40f04fe14ec29f84a70a52084e203827701921e4207bc0f901f61d0412580ff0dba1c54295822b01ee1e240fe8387042614941368447072a06840d5875909061e1a1cac52b0a4a07f42ae80fb01fe1b7407c874101de15642b88679092a1fc45c787870902120c3c1875900c60622136c1fd0aba03ec07f86dd01de105c1438be30f0e06ac138885304d90da6254852684db0e1c0fe80a28427157407d80ff0dba03e43a08079080e03bc20b828704ee084c29e814b07c209b42238be30f0e06ac377426d81f203ec3a083e10aba03fc36e80ef04da1e1c0d5832f0ab215e434a85350a0909b607c80fb0e820f842ae80ff0dba03bc2a486af0d661ad45ee85590a0a068429a87590c9e121419287828427157407d80ff0dba01e407c80ef09ae084c22385030d121a543548559034206ac3ac8787090615140a5421389ae01e42ae80fb01fe1b740778417050e2f8c4d287870356112c23885590e9a1d4434a850103ee12b42ab875c81ef14ac07b852500f224e20f0c0310032233207bc52b0826101c141827701ee14f428484a70a4d03de295807909c2149c49c4079880e09dc28780f70a7a078427384e500f2084c10c8914842703e407e840f04fe143c29d80ff01de03ec20b82870f921be4436876f0e46219c41e855d078208d41bd83db03e20944296892f0a0e2f8c43481ab065e15e203cc50f080e09dc29e84d7081e09fc29d80f901de0e541d0839b0426085c166855d00f202c413687c706f6168c2e0836880f3157407c80ff01de03ec39b86d70ec21db40f8825106f60da432186370a6616c42b8857f00f20292109c0f901f611720f0c0f7081e09fc287853b01f203ec0f0821308bb02ec05b85150e8d084e287840704ee14f426b80ff01f613ac109845d04da02c436b832f064a1dc4240876888bb085c1c381fd081e09fc287853b059a15741cd839501fe03bc07d8417050e117432784470d262f8c280852f0af20b8405886d703561dc2170c0ff01f21b840d587ca8427103c13f850f0a760b3410b840704ee14f426b82e1042513ae07c80fb0f9a02c43b942cd81f203ec16642e181fe03ec13680b104aa1b5c3ab832f09061dc2136c0ff01f21b8419783250f9612043e1421781f203ec07e870901621c42109c26904da0e6c1ca80ef070e193c34982e083c3143c203827701ee14f426b840f04fe14ec20b828701fa07845f185f5042621b4391886b03fa0e1c27585b10145084e07f80f901de084c10b8715015e1f9c3f486e50a621f922fac0ff01de03ec07e876f0f161e2436e870d0f0e084c10b85318aba07f41c381ab0ab213ae34a82e18a5a14020f0c50f080e09dc07b853d09ae103c13f853b01f203ec22382e10432084c10b853103c21e2405787e683c31c5426b80ff01de03ec2af81fd070e140c34486910d2a17d430d85590ffe117440580af07be0f6c36e87830f0a07840d0848d09d61d52405c0ff01f21b941a081a10fca120c3d147ff81fe03e43f880af0dca0d0419287e509021f623f8c0ff01f61b741a083250f0e12043c14531881e09fc287853b01f203ec3da85310f151ed605783c10fd11c5607c80fb01fa1c54057870c88bb157c0fe83870ffe140a170c0ff01f203bc07d80fd0f921be4436876f0e4621ac2ae83c103fa0e1c28186910d26186c1a088690902218c1ef83250c9d03de207827f0a1e14ec07f80f901f6105c14380fd0296156c17087b50f921be4436876f0e460f841e0854b0356069c0d088690ff20a245f1845d08be1214435885910c60e1c00d832d00c603da2a5c0fb0ede103c13f850f0a7621b41e0823501f21f241f0825901fa1c8c07f86f90ab603bc20b82870fe2156435a86950a96135c405886917c6111c407886b08b6216419683850af1203e207827f0a1e14ec43680fd0e460e1c2968504901703bc2ac867901fa1c8c07f86f908260a0c19783410af2111c1c3850b10d51fc607c87c907c2096407e872301fe1be42ad8413050603bc0fc81f103fa07d43fc883d10d620bc3388869065e1fc4285874f09ae13a4432854b10ce0ddc30247f1888e11840aa88590cee0e143274671882e0a1c22e8be28adf01fc419856e81c707c433880e285c303e407d85170a260b823dac0f901f61444166c2cd0f9d1e6e07f80fb04fe0a1c02b81848f330bfc4684635858618d23c8c4bd0a790fb61f680e88e9f081c261850c8da306d404546cd8072001a365c103000d184e01e86128d930f1418446c7816e0702162c2d70579065e00682c4831b065c0c6828c8d8b0444361c48b03811b0621a865a8cd3065c041828d015200aa070c24b043619a407046258a9a189235fcb5503861af60c383708d77049c4a046b981fe03ec02b46b780762392330c19b00d5191e45b813d1215171e0cd81728b2b14b431940df8196037c41685b8891f028c2cb82c688e708d429c42058696027a0ffc20503fe04d20bfc17f0c8d0fc616c82ba810f00ac017833f010d0d060d5832f02a908de030825501c5) (ReplayFast.packedGroup 6 0x3bc20b828700fe1dc45f1848308fe120406287570ed201bc05182cd0342018419289030aba153425e88ff0a1223f427584fb09fa1ef203fc04d00f2104c203828304ee01fc04a84eb12721534067409581fe03ec05886d70eae0184197856107aa085c0778387012a15fc4168236812b03fc07c83910146121c03788f480ff023402680ff01f602c436b832f0ac20f5410b80ef091212343b48063014601fc27580e30eda0dec04a407f870e01fa051c0fb04fe103c1d983b10eea1dac04cc1630a7d01fe07f80fb0dae0cbc0d58561082603bc20b864f0afe0ffc33b862d0b16055418b807f088e1124156801505ca1d9a046c0ff01f6013405886d70172085c03c856701f209ac12c80d904aa09440a587570ec2120c07b877109d60cbc0498019002e24043a585d5025a04944b9854d04dd013607c80fb011a1f2402688690132096412a814b0906207a04cc0fb011a1dbc07c87c9082e0a1c026886917c6031404c8235078203f439180a310d60e1c0fe80a701fe1be403c80ef01b6052c1f085490d661ad43278559064a06844318485103d036e07f86f901f21f2407784830902207c43181a107be0c942bc40c584fe103c29d80b3897a14fa026c0fd011a1c8c051886b070e07f405380fb0ede03fc37c80f90f920a0c077827f081e0a1c0d5832f009a026429d853f094e036c059822d04620314417880d1136131c00a80190ff2044c1278bc302d1036e07e872301fe1be407c87c901f6096406c825504a2052c049881f107a084c00a8019035e1fe2059c1ab091d01360d5838703fa08d402680dd091d01361e0832f0099028e053808d01fa1c8c07d876f01fe1be407c87c900f2104c14180ef04fe103c0d380a303f207c40fa87f9107a20bc33880f710d2052c19783e1016614fc28484a30132135c42c83c1070a0a12059c0fd0e4603ec3b780f90f9203bc25684c30982219404c83bb070206fa053c08d01f21f2403c80fb04fe105c20782870ac2156c2ae88b510d2052c04c8be308fe1062051c08d043a069c05980fd0e4603ec3b780ff0df203e43e4807908260a0c077827f081e0a1c13885ff058e13fc429812f1812161c42c80a30ff20064053886501b614fc2868099088e116c0a68869020e0cbc2388081101a00fc0c240a3811a08740d380b300f2028a10ec0f90f9203ec12c8251029603dc41e41a781f602343b780f90f9209fc207822d046a20bc10e8098814703f439180fb0ede03fc37c80f90f92104c07782710bfe214c604812f10b2128c06d88650702028a097c853070a062206dc4ad097e02641e08538816703fc37c81a703561fe43388868811b01e407f80f901de03ec38a80db015e08a4372808d07e60ff41fb838106f60e141c387e10fc61f4c3f380b301c6052c09782270ab2069c0d58795040a1f92113c41301f207e40fa87950f62130c251412f88260a0c07c86b50d4e151c26b8509095a12fc11340e38826101c141827709ca033e28587910a1102ce07c80fb048e09343db80f70295023607c80db015e03fc37282290e2a03bc07d80b30f2a00640d381f9019e052c09787e50ac20cbc07182470f6e03dc3f3844b113607e40d3801901f203ec13f8287007e010c13c80a5030a16b4083856d0119038e0fc80e2825f03fc07c86e501de120424187d900de1e8c19281e3049222bc2b740cf8e2a07e407f80f9015e1b9411480ef0ab6093407140b381f2036c05780ff0dca1c5403c80ef01f609fc207812f016609a40f881fd03ea1edc3f387b10ce21f9419780f70296033c26b84e90fc60f642a386b30c9e1ed410ec4c10a7d033e07c80af01fe1b9411484130506033c28585f10f6a1fa422384ad0a721a8c30d834081ef104c203828304ee139c28587910be102ce06d80af01f202cc07d80f70492091c12687a30f6e052c24187e5043a09b43f4426f850609dc0f2426d8ace11bc5b5421d84fe103c29d853f04260e5207bc0db015e04bc07f80f90dca01e407780fb04fe103c07b81a103561e8c3f28205090a120c3e987d90296088c19683dd0a7615243da860481ef036c057812f01fe03e437282290e2a01e420980ef0ab20b1c353859703121f4c07b87b1043a1f9c25184ad09821ed4113c5390fd1087606d80af01f203dc3d8871501fe1b94077812f04520b1c2cb827103121f4c10287e50b0a156431e86a70166159c13f840f043a14fc25684c90fc20eec02940f781de036c057812f04520b1c2cb871501ee0292029c0a500a60d5c00b8696843b036c11480af00f203e407d87b50fd214e42588471095a1ec42ab8278840b105c143845f17c5062600d80a4825f03e42b0855f0fca19c43f340f781f2036c05780ff0dca1c5413f8417081e0a1c00d87d301ee15842ae87e508aa1fa207bc0db01f202bc2b3871501fe1b940598017000e184400d87d3002a07141148079082603bc07d8417081e09c42c28053050203dc3f08297053e263417384570d160d7a07bc0fb01fa081206dc0fb04fe103c07e80f70f1614fc06d84c1097e027a071c019034e09ba06dc40f04fe03ec07b878b0a7614fc25380f90e82092c38a8417050e1e241368be30f0e087406d8227044a083c3a8875d098e108c071874d089625ea071c283050e044c0b2812f02e5036e07d80ff0dba0cbc0d5838703fa157c25680f90e82)))) (q (q (q (ReplayFast.packedGroup 6 0x5c45880ff00a600c437087cb00ca120c3cf405381fe03e437287e50906078a018c235078203e407780fd07a200c4029832500fe120c38780790f4d01fe11a83c101f203bc07e87170fda01e61c385a11766032a029c0ff01f21b7c24186e6806308d412480910b7217dc10d4017802a03e407d80ff082e0a1c39b87410daa005c3a18be3018a1d1c28a895b0a4a120c2408052802f03ec07f80f90daa005413f840f002e1d1c29d80a70062122424380538e6601bc39d804d80ca23a2018c40f04fe14fc07d80fd003700c403f4017893203e407d87410e6e005420982830a561454238895b0e6214942a6852712ae108420f84a70a12254c3a284b109f21cd44a7855708c90056209828301fe03e407780fb04fe103c07e8079009a014c05d80b70e0e1b5400d87430ac206ac1978015002e052c053824d0a7615243a386ad0d621aa41d9822b1812186c2bf853902aa0e1c25684470a1a1d1200bc01501f6013402980bb01fe03e405b86d500361d0c1978561017a03bc13f840f0102005c04683410cee0254327408d809a014c05d80b70102005407d80ff01f21b5400d8743065e158405e807908260a0c077827f081e111c04684d70a9a14ec3a383b3045611c42d085a304f230245ee8539095a14343a2844b03ee1cbc2ab8734811b111c00b80fb01f203f43838413050609fc207850b0e8a07f40468093012b0ecc1d8874701321cf2049c08101f603fc07c86d5065e158407e870701de16942d1408d81f603fc07c86d501fa1c1c2b380a2802f03ec07f80f90daa0cbc0d580fd0e0e159c2098283086610f421f843b0912121c285873300de1cec3a2806511fe23cc47c88eb0892112c27980f1002e024a040c0fb01f203f4383837b070e1cfc071874480ff058c04f401581f6013402980b7017603e41e8873b07a6052c13f840f090e005411582250e8e1cd429f8031898e105200ac053009a02ec05b80f901f60f4c0a583d10e761234399824901fa1c1c1e7873f01c61d140fe83f301fe1b5400d8743065e06ac2b0841301de105c5c78271088e11244298739056e0b9400a80a48037013402980b7017603e407d801b07a60f440a584810e75006e0268053017602dc040807f01f203ec20b828717c603143a3822b0766157407f86d501fa1c1c03c8413050603bc32783ff0d4a16c429c84ad011a1ce400d80950e8a19c4284803106d2233204ac0f901fa03ec38381fd0149023604080f901f603fc36a80fd0e0e023410287450e5e07f400c80a4810303e407e80fb0e0e0e141c38739011a1d1203fc05301f2013405d80b701f6105c1438be3018a1d1c115855d01fe1b5407e870700f203bc1fa8325065a1cec39c8481090a02340a587330e8a09340d081fd0ddd014e026807901fe03e407780fb04fe105c2078287042e01fc39b86e1013a014c27581fd01020fd41978325065a1f2c3e187bf0902121422a814b0f3e0b3412b81a1046a1bba040c04d042e014c275838703fa027407c80fb00fe1cdc1da80ff0dc203bc040814b07a60ffc2d880b1031202543df8019040a1e4a058c04d042e014c275838701de03e407d807f0e6e0ed404e808102960f4c32786770d4a1acc07f86e100f209fc20787cb0682029c2a485430a76099c27c85390599020604e804d042e014c275838701f203ec03f8737076a03bc04083ff03fa02d407f86e10ace0254051c017065502562d880a48103013407c807f07a21f0c246817280a7027407c807f009a03ec04a808100a60f3c1e987c701c6052a04ec0f900fe03ec13f8417081e0a1c2b0855b0aba1f2c0a587cf17c6084c29f408181f201fc07d8737009a085c209828307020dec1c287c50f8e1efc071814b011a0b8404e80810a1614343a784e9097e1eac3d982cd045e07d412980f28103023417080f90f96025407f86e1088e11843c98019010213fc33b8154813b03e407f86e101f61cdc20b840f007e011415187c0811b105c143808c812b03e407f86e1082e0a1c197832d0f961efc046c45b17c5014e02680f901f601fc39b83b501fe1b8410b80ef082e0a1c32785a107fe1a942ee8bb317ae16c402987cb17c619c422d87930f7e07e40c44053809a03e407d807f0e6e02d41da80ff0dc2085c03c8413050609fc20b840f093206ac02984ad0a7e143428482cd088e10d423784710f8209e404687c5012a1eac0fa809d031200fc15187be812b03e407d8737046a025401f81a2812b09fc20b840f050e0614186842902260a7c233408d81f203fc37080fb0e6e09fc14384b505961eac01f8185020e044c3c9801903f20532029c0f901fe1b8407d87370ace09fc20784730f9e14fc25f84c10f8a1eac0fa822d0312014a03fc0ff01f6013405886d7012a1dc419781ab01f201fc0a5855b011a0f5410b807908260a0c077827f081e152435886b30c36055422380a70a760b341d9864f070e13ac051850c814f09fc2078222814712b43568c090d6603bc07d83b30a72193c11783810eb6130c3b5409581f203ec03f814b0ab6023407f804d01621b5c1ea821700f2105c14380fd17c6111c0628549059a149435786b30d6a0ecc5ee809509d619c422d81e10e95025607f80fb0dae03bc0fe83870a0a193c29b83250ab21da40d084850ead01fe04680ff01f6013405886d707aa01e4209828301f2) (ReplayFast.packedGroup 6 0xea400a40b782fa063c0b740b58aee0d1a059c03b03d902c608287fa814f00f430b40a5820a2fca051c10116f9027608286cc8133004c08c4095820219ea049c191026102462f98bbc811b062c2e2406f886a01ba040c42b06ba0aa203fc4a909e901e625484ec80ef10dc1f8402784c6009a031c3cb08b1018621782a680a71bcc1b3864a809b0b0c4014045875e10041d64043894a2eda020cb87025100c60e5857d0689006e219865a80330c3c5b7401781fe03e43ec870100c2209a00ac46d0082006c07d80150086005c07f8045127a267c4688037003201344ad85270a5611f4333866d16b218a417982f100621b6437b83b50496014a018c30f01f2018c01888e90bca1aea026c0150086011449e85670c66143c020801b002a010c20382770a5a01dc4a9853d085a2eda00cc01501f603fc0208043002e013400c86d90dee1bec1da822904960f5406f404d808203ec00a8043002e03f439087250e16092c1da804d00a708a4029404d84fe103c07e850f0a2a14ec3934019827203fc07e8019009901de26a85110a26216a037c4250a0e118a022c10700821e6c0b840418036005413f8417081e0c14020842b008a256c1118423091205ca022c40f082e0c1402080fb061203fc02a8175002a267c49e801b0ace09fc287853b008a0fe407f80fd0216044409c800b009b00ac45e4045885607141ae84d2808303ec20b840f061203fc02a8175002a267c00d804304fe14fc4a9852712b614b423e866f0cd617442dd8953127a0a0c07f80fb04fe03f44a181d903961d7c418871d0de208a419484b9096e00640d2401b81f60054021828301fe09fc20b840f050e09dc00d84a9094a14ec4ad895312861c0c296839d110e0c244cf893d03b208ca00dc0fb002a010c00b8413050609fc20b840f050e09dc4ab80450a1e088c253851f12a614244a1870300822344184803700de006c0268887076a1dfa00dc9530a6a006a037c3d507b61dec17940418ace03fc07d899f127a05cc0e5819500dd006e4a9853701fe03ec03b80410036234203bc0ff01f61b6437b824b00a7086c0fd85f8808300dc2b380fb00a61df442e804101c2018c5b88bf680a7250c4a988b101de13ec0298b8d0ac62502029c24b00a501364a98043116203fc07780fb082e103c02688d10612217c3bf888d0dfa092c11484fb00a701dc2fc821a809b250c4a9828301fe03ec13f899f127a07640b985c703961234474883500c61bc2022c40704ee14f400a895b081e09fc29d895705060a1c3818943073a011400a80430ace0134289817102ea18ca026c01501fe1be45c6854b128206840ca8288808b00544a18957050609dc0b98195128207940ef8850802f0054021846d002d010e07f80fb05ee1e6400dc05b133e1e6a00bc0170a56159c3194017802e013411480450a82010c00d80f9002a22c42b38413050603bc07e854d12ae149c210841f094e14244a98053129e13e424e849b0fce1c641da89590d02137426d824703e20f3c1bd857880a7254c114849901fe03e4223846508c601e402987e70dd20ed41a085bf019501e64a18567050609fc0e281d902a601be4a081df0ff5014e07f80f900a61fa437583410cee16140484053882603e4207846f096212bc3d689650f5d013602180450a9a006c07c80ff0dc20cbc24c82e101fa1c443e4801508260a0c13f8417081e013429f80c5129e142c3e681fd070e11243df806f0f820c2401f805280df03e417482f90f86251c24384ce80a703e407f86e101fa1c442098417081e0c14267843d08860b92026c01501f2010c022854d003603fc370832f002e1f241da80fd0e2222c4209828301de09fc20b840f050e09dc3e78527046a11bc25387c10e06142418483970f9a00fc1c3887a808b029c021c0f9002a256c021852d12a6006c2378407082e103c13b849f009a1f243e0879f0a2201143e8404d880e03e420b840f04ee145428987d50f461fac022c53d091212944458422808703e400a895b081e09fc29d801b002e22c43f487cf076a145c11487f5009a010c10a8942808703e407f86eb0356159c07782710b0a033402180450c65013607e80f90e3607c40fe87bb01ee1fca018c18701fe03e4187804c8037005407c80ff04fe103c00d853b12b600c402987e90f9e1bac28b87f509061204037804d0f51014e143841701f2103c13f801b0a7600544ad803117c6101c13b852d12a601e43e4851100a61f4203cc40701f209dc28a85130fd6014e064853c80631f2c3f285150fdd006e07c8031014e006c241848d0fb5006e053803101f2006c3d084810f49006e0538031002e005407c80fb04fe103c07e805300de1f6c3f78487003614fa037c0f9082e0a1c5f18481018a1f7a029c54d01f222c4209828301fe03bc07e852b078208d429384a70a1201bc24087c30e261b8c02987dc80df08d41e080ff01f203bc07e87170f961b9c3f68053849206840fe81fb04e100c600a827f081e00c4111830f01fe03e420b828700a62f8c241806f11d201e437580650f5101e613f840f0165014e18780ff01f21b9c02987a5009b01bc0264053881e09fc07c87ef0a7e03f407d8489003500c62958525061e143c00a80f908260a0c07f854d12ae149c25389430a1200c4474806f090606744a0826f03be1ee2018c0f9002a)) (q (ReplayFast.packedGroup 6 0x15940c9809083572e340ef820d016205cc0e281870756047a0d1c75309a106264bb804681b7013406d8ab702b7000c0fc8a7681b7036c53981fb02b6036c539415b81b62a84542842d01ca2a920a7c1e101be106a06dc0db029e004c082807102b628ba0a7c0db14de036c2168a7d14f201c40f88a2e81b7036c00981a3007a107410081b081b7068c0728189001a00445458a0d139606040a7816f041a061c08280db03562a620c4c03d020a06220d1c03d020a068c00981888347041420e82f9039a068a068c0bf01a207020d1ca8b085a2b0a057c0af038101ce0d1807307d60dd20fec01303f9062620e818884030be410041fb807a0be4080841d083619cc30781fa841f0be401e86a08403183c31485fd1005056e17c815a81bf00043078b9b01be0a720fec101065506860e581a083e30d4c20e82f903e1063e5b288030cca2dfc0c740578106015a0fdc30f0d32200a0fcc39f099907c601d81e18c160d8415e82bf05820c3c2ef41cd873e03b20cbc0711481056e20e803b0d4104ae0b7820d0255036e185864d03b6071405840c185360af2038c31d0b8e13bc0cd807104ba0fb2026c04d018210bc54e804d15420304216804d0006036c5524145807a0e7c5b64131807a04c2060c0c1009a2a12072c2f9032d0306072804d028a040401e839f08362dbc25d85b5061e03045194145809a29ca072caa1009b03940a2804d085e2a2a026c0e5009a2ab20a6c21f02e5051e20f869e8237189403984a1067903960a2804d01ca10a42138a8681cb051408280e5085e046c1cf803d08362dbc25d85b5061e0304518411b885e051453740e5828a0134082814d073e00f407284ad0862106c164895916de2e645b58b9b0b8616ac17f85d9055e2abc08d81f0828b051402681471582109c5564147828a03940e58105083a0b2405180b10ba2160410681db02e205cc0ba818706520ef409c8135153105160e6815b084e07841cf800101ca072c082841d03f20b24051865901622e645b785d10b020834123820f0b5e076c1a8834d06220c4c0b8817302ea061c1948479077a04e40a28147026a243c2bc41f981ca041405184bb041a171c51c41ef83de05d40fc832883df05c40b7820d030e167c5c383bc83c303940e58212839b056c21380e50396041420e8a7b0592028c05885d10b0208340ed817102e605d40c38329077a04e409a8a7082b7039425681cb009a29d40ad85d10b8606842cf800f0016083410c817102e605d40d68329027229d41cf81051236271c5058ab5017a12ec33481e0829b013453a40e5809a04140fd80e5085608041cf803d08362dbc5b58b9917360c4418982fd0bb20d8c1ab8bd7125a24c42d040e5809a07ec0828a75007a0e7c20d8b6f16d62e645cd831106260bf42ec836306ae2f5c48e89190b4103060cd817300e208340604027829a0394013852881a307bc2de407d86a617ea026c07d0022013401e82f9020a07f421680d1058618d420d871f05922dac32e860f0b4e170c1cc839f07260c4414a8377042e283408dc181029e08340e081c50966073408d421786aa26744cd8bd881a3013417c807d03fa10a42168217001a004401e810513fa28ac0c0816f0cba034418a8a36842f065c56441fd80fa004c026803d05f204145b5839f1515065e01e839f0bde0d4c404407d820a0464026c105009a10a4216807d05f2065c06d841b0c1e2c1411d8011142d065e58581fd143101f60268429020a0be403e841b0c1e065c06d8b0513b60604161816f07f60344522407d809a0be4214842d020a2c2c1618181029e0fec0b7820d148e061c03e81ab15c507f601b801105861a5a026c04d14dd036e1a980da809b085c0fe81050099085e0e58013042704140d082c8809b0be40264205885a10ac569420194fa10ac53a41fd94fa109453d41fb958610ac55641f98b9217345ac8b75077a1af42cf40e987de03a20fbc30f056907d62a6852883e3281c2178a0a83db2b642178afa83cb04141d0821906fe05f20f1c5d50bda1afa0dbc1b717c5078651d80991469056e08282c881a3060402a815b010603440c641b1839606c20dfcbff047506c62e785ed0d8906be09f85cf0baa03ae08680eb077906ae16481eb0b8604e432081c0834f04dc1008132833b18bc31c8b7f0339056e0ad83b8834b153424840698fee01a2027c1df009d068e20e81b080fb159420e819300fa100a0d0c5d1033b170c362409986a6072c04c4191841a171a0b4c133026e08040b4403186a600c20c7c47b089a1e32026cbff009902d61cf803d016901ce20e854d00e618920c5c28d17ce104c1b9418985f21a820c1c2d9005d015607d80ff00a905f6296851a82c7063c146415597220d12068c0d1030601520a9c54d0a4105361f380e6829706540484131873e0bca088c131021d00c60e58013068a00c43178b7f16ca044423a8674826304e43968b52825f0404164812d8ba204f430f80eb03d504961b385fa823300f419540f7807a001a079c1cb0dfd03be09e861f024e03ae0ba87f681c70b6415e40e1873e00f45b940df85d60d1a04cc01302022e0416480990b76174425c84750221037636582c881b70be420d860f053a0a54000865d055e03aa06cc2f90131033e1ce8b98819b16041b580cb8d7a2d52062c20d014502f60c187648173) (ReplayFast.packedGroup 6 0x41c1bc860101720b0417b804b001222dc2ba86850bc600ac488850d1242062c09c804f00f224d2025c1f9038616442f686c3009500fe04b803e80930c0448d403f80ea00cc01681c5007e242c007804901ae166403440499216003c0198175043500fe02f803f005a03f40248175022624540438907124a22dc06a81ab12360bdc300404980ea012401980ff01fa00c448d85e306f210bc45b82c1023a002409c82488093017c2038417064201d4019802d038a03fc07c80fb0dda1b6c3718049122a070c48385ed015d01d601684ad08260a0c07f827f050e09dc07e8075116e24540ec802b120e249405c85690226045c06a89111236178c060818b0242094204bc097005b00b42568254806b0b041bc402d81f603f404f834b120e249405d8193119e00b401a822d101100b607e80bb0326233c2178be90272041c48a8925017203fc00488b70aea178c016891112420b040278411126902ee48a80fd01f6027c49289070696242c0e581350176042c0878175001e015446740bb81f203ec2e785cd17362dd41a38151038202ec39a413592160a0c07f827701fa04e401588b70c8e052448889290872109c09a823303cd095620980fb081e03f41af809e84a700dc2f04251926a24440ef8914849f03fc07c8660849704fc0854249804216340fc4247972e07b211dcb5f039908de1168348846b002c09e821d843a043a119cbc9017108c616a8bd0845f00240e1422d800e18e205cc407017108ae17f81ac84532e9406b422785c6089614581ec80cf0ac40038618802f03fc07c8067002d08760e185ce8007000c26241258006049203ec00300f9037600180dc8033000c00c40cf8006033a0dfc003037d086e0018b62842f000c3ce40e18006038205ac003016903de00180f68427000c31a420f80061652105c003065508160018b988407000c5b74201800617ea0ffc0030ce507ee001865c81e3000c07841f9800615aa06bc00301ad07c600182c883db000c5c041e180061c7a0e9c0030cb1073e001841a839b000c4ac41c380062402003c003000d06e600184ba835b000c5b541538952054a0d5c0030b2506a60018696833b2e6c31481a883330d641ad83be8307000c4024171841606cc0b3416387d20dd2045c1b90115055e0bd81570239053e222814e82ab1a045ac8b5f06ce077c22786f2809f0d9c02741518d8e0d1a095c19902c503a60748adb073a2b5a074c3a3163d01b603580e900d9048603c841100fe080c213850c80470aa415383890045047e0eb87d6820b08140f64101884a047a071c43f1809033621b80e281830484080811c812710f45e34053827e0302002c12b14e604ac0b88093020a001406d8a7b14fe0b0c029835314fa2f1c21f8a710de6077c0664105812605c4082812b000a29fc1b384bd00fa29f2029c2c300a5039630a861916ea03662c0868e811b0d9c04640d5820a07e2066c0cd0c31024e00280db0821001609580051501023604683450c6218e45ac85c301261bfa002c12b000a00c453b800301aa067453f40d5883615cc1b382b3052617ea049c1c5037a0352046c36702aa2e0a002c1710256000c06d818301ca29bc0ce8a7f06ce106c4ac80d90ae62d6431f81ab137e29c42b48151000a02340e980930519067606d804301b304ac00180d8830704ac53940e582e204ac00180db01ca010c53f836708362e6c3c741718062056a0a2c3670689011e49c80471421029601e839f014904ae00181f8823f129428384ca8233160404c4111873e201a086c175025605c2080c1c5027217aa065c0cb1705006620d8b9b0bb20e7c01e801881db072c082809516c617b436140eb873e1a3409840e594fa0e741a981cb033a0d1a00cc36100320afa06cca7d073a0d4c5cc40b984ee103c13f8221017103462208bc88183188c0864099827e03aa018c03101a2004c0808118806300c4539409183962c1a018c43d006229e406880130202083a018c43d035a10f404c803103be034408080db05f2030406c82c908362e041a185810c1e0a2c40184df058204a427b8139027e11a453d4031812229c40188a7c8123036c21184a714e20244068810101ca106c100803b147d026621e81ad14fe11040d680db0882108c25284a901a2039404c8b0e80630d4c01840e5873a030617c80e48063034400981cb006203b41b08611018103b62e185d102210396068801301ca0c3c17686210c4e2d945cb82990da60d22072c2bb057e0b041b0860d1005034621e80d101ca241c0a540e5835a060a068c0ed14e2036c0c180ed01a20be401e80e5028a029c0f086210696199408f8a9a835b000c0e7414f8ad206b2068c18301b62a1453782f9007a03940a280a703c22a34310862705820d3c5b285b316ea0a6400880d104322f1c54840d1807a0e7c06881c28207129428384d081db07c40c181cd05f2040c0a7835314fa179c076839d1501053e0c182f90206053a0f8c103039e060a08fc1d70ba6047c0ba847d0a56134c16784a508c216720e6c18305f229bc08181cc8387070c23585ed06c218a43c082be839f0be40e64183887a29e454581f11541023e0af88dd011e060a0d6c0050eee05440e78135023e06b412f81ff0519035606a81288313062451041f181b60414492820f0022011c50641b1808e064e0c080548123))) (q (q (ReplayFast.packedGroup 6 0x9060028a7884770d2c0674233857a08961b0878e842f077c539401785f600dc00b420783be07345ac8b55030e0dc45c6420195da03cc58541f3960a2bac0f7c1df03cf04fc08a41e3827a07160ef8114837f04f408a409f813e192206dc36701b500a60eb85d3010200a404f419f8a5a07040dd84b70422067c0f941bb841e14b417b865f0971038e21784a503ae0d74071817081cb0b7c0404035885e039401a409f86ba027c3004035885e023401a86f28357187411b418b873a062a0d3c34b0169022611882f706960bcc5dc8088832f279c4fe813f13c505f602582a682c71084249414b837601820a3c42f036104de21081030a1609ec103827c820710840be81030995018e031853b04821922086c52d14d1040e120853a8203012c15440ff84c205ca07ac2d5010103b621b868a81b7080432a80ba81a72a544e38143155d032e1b380f4810b0124034808500d902ae01d81c280a704340294067862a00ec033408b8b9e1754077407b85f2073c307829480e713e411284dc80ab077c0f1405183be032a025c04b01b610bc0268a8b14de03b4544404b809601340458a9e8097036c0458071009601445298aeb007204dc0e78095035a080c07f89ea80a31074028801915e5014620e839d01da073c521803b0339012e04580db020601c402d8427083a01cc18d804b057a0b141508055015610340288aa3011601ea055c0db084e022c0698051154601ee5398a9302d228ca028c00b001e26ba025c0db020601cc18d807900e210740df82a5020201440b1814b0095014606d807302060c6c03c8071037e0a940808361061e022c02d842b084e10241b6838b00f6051c2a0848d02de05d404f8051038a02ac0d38b2713ca065c0d541a78116036c2158427138a187c2e485cf0d0218a40d38aa309b62a920d3cb3d02222bc2039c103084e107415f870505a601ca0cbc03b007a29020b4c217035d04de1cf83a3167d029e09b81a702d209d40f3408b80b608ec045813f03de08ca045c04d152e022c053841d01b608cc11d8ae1032e275416b82bb061e0b141b080db040218240ff4197839606ac053c03b032d022e11980db083a2a6401e80a701160b5c4e1424386c20b1211dc2330476036c213841d1582091412183610492273416b82bb061e184a124c24504860d8406d84271582002c052424581b6109c0268ab88487036c213841d058a273401e808a8477036c2138a7a846708cc06d842b14f908ce06d842b1586036c215804d083a006455d422d839608260ef80b083f3016c54a404183be010206dc1f90412036c02680ed1555082606d8aac83f3036c53a41f58016271a0d5c1ab012a173a0ecc3610c2504662e8811881db107400c40418082195a045c00b01d901ae041808b04ba01aa075c2f701d506a61ce81a8813f090c04f406f85f21aac14c834b058201ba0eac30706122f8c1e48684837f0fa42c441ab8292002c0874177878e14fa04dc03d013504ce16b8176820710f416840e3884a040a02dc43f01c606543cb8133034e016c0b941a9848e0d220d2c335092d066656281df1541064e29383e50a4504061e283e3074d01be080860300dd005e0088016831f0aac153833300f104860c980131506063c0ea81d10241064e0098a8300220604504418f81b6004c541801117422822045c08300d900fe01f808b067e0a9a0c6c55b0ddd03ee19383b701f5062e01b81ac82e3075c2e9811f02e213420bec41d084213420b1c2bd02c60aea0a8c42702a1008e19c802281730c6c05c4177858a024c15d40ff85ee0c3c07f416b802600344e0406585f20192059c5730c5202ca04bc427019a1a142ed807707120f241f480970095059e21d81a482a707b40bc817c806b0d2c01a41518cc619f416a809281370e8c0d640218042049a017cbe9005e026c1bc414b8796054a09ac20902cd04ae02e8121802a05ba08bc2f9037d044e58b81cb168d019618a81fe80430194010410b85fe083a07fc5db05ae1b3a07cc0f9079903f621e842280b7096c02d40fb86fa0a445f740f9848a102a01fc33b007d035e1ce81ac81ab2dd45cb817903820d1c060c4b50a3502ee11d86f281730c6402540af895207d204bc33105b60a9a049c3e9054e0cc40114087873a080a00ac0150255008e00a802280f300540cc4075802a052a034c0150319016e00a85e8803b005400e4055802a1012025c015077d012600a828c807f0144368402d886e2e2200bc2c30351005600b802d125e0d74016892f08560054019c2f70555005e00b88cf0092005200bc01505ee1ae200ac017002a101c20783a6802f093c472803312420c5420384170642103c483803f074e005c440816b00aa0c22019c033120e00fe1cf89248067093c35b802d125e0bcc310862716ea00fc0498032807f00b4497828301fe03ec13f8417081e0a1c13b8425085a10ac3a4890b12360c140c7817502ee016c4674033805a24bc2038283081e09dc0218935122a079c1d280e3002a1a74488402d850603fc07d827f095a00b401988cf133e0762019c033049e2392019c03f009600cc01681c5124a001c0e186390bda0d1c1c78015041a070448a403f807e03fc07e80110012246c45b85e3062a2482025c075006600b40e284ad08260a0c07f827f050e09dc07e834b124a0d4c48d891503b2) (ReplayFast.packedGroup 6 0x19c0288077146e04240258411147901de03381b9158204fc025841101b90146033803d009601440d78a67014a0d9c03b405180ce012c0288315007a1b2c078406780ce004c0458a5300962a74037c0db00dd022e5508315073e2ea40374067807a019c04e803d00960e7c09381af00ef10445364067812e019c1608315007a1b2c3158619009600141cf80cb05de0bdc0be8076807300e4010808b016a2b0455b813f013203760e28ac4816b02d4066c13f0096104406680d1887a0062066c1c5157902d6025841103de2b2a045c0390016004c045409980960342045c04b153e2a7421e8133138900e6010803d0072027401e804b000a06bc5318a5b007a02d41a5867f011500e60108099007101460b480ab0bda17540288411169d02660b480ab0bda1754025841100a22b2a04bc169167500e601080ab0baa173c04c8aa28043008401c82150026002c04b8a5914a6044c4dc4097819a042404b40cd809603342088a54819b0d9c12385d8812f012c11e8a3c8073037401c8097009612f42088ac3045a2b1204bcaa100730c5400580130072012c1cf8ba9012e104410e89d0812f012c03bc411156501be0258411154d00860378021012e002c066815114b201dc4da40cd801629844db80eb14ad025e037803d0096025c09e81c30baa03340a88a4f0e5608f452f40cd807a070c2ea804b14a21cac11e8a64812f01bc04b815114b226d4527839f019a0d841a480ed0c72068452e409794c226dc0d38a56804301bc01e804b012e04f400580950baa00840a88437153a1cac11d82bf061e04042088b44820300f400380f18c560442010c03d001603c42c780070c5602542ea813d00de012c54f8233046a0e7c05a834b02020aac16082f700420bba04bc06f012e05445568151138e01de03b80cd061e076204bc2431556091404b89f6848b03ac4e4424393d22ccc0758b3684770d840528aac846b17b42ea804b047a01445a44233807a04a425e8b42834f069c342406f800a01bc0188a6080df0014018806e84130014550406f802600f403741a58a9a10ec0d28166839716042e1805082270b7c213808114d2072c05881df047a29aa084c3670212176207dc1ad04060734102832306262d7c1db80fb05660d8c5f74097884e025c16f823d01022d24089820883730e7c0dc4229802a05360a6804882ef0d2c0bb82aa81d702b40758684821318e42e1863116b21cac08486fe843b02b40bbc2f7035902be2a684a9015e05dc29141ef83be07ba10dc2f70d0502ce05981ce81bb00f406e409d835e299a037cb37013a04a405586110cde2d1c2ea85ed094e01445a4806f0d822d02070c0b506960aac17b80e0832f048c09e819681d70d2c0754217888204ca10ac03d04150846008820a840313dc27841ef8162042408a405383be014a0a2cac301922b1202ac0550ae62e6c0a24129838617b40e581290b3d05160a286550de501fe21d807e811706bc0e1808b137507760e58234810b0214034814c837f070c02a41a983e2000408c4155806606fc0fb81dd02aa00140d4841d087610fc06d8ae482ab07bc0e68155087629fa0f7c005083a2b9c21d80db15e1077601981bf15ae2bac0ee81ee83ef10f453b41f3887a2bd20f7c43f15c106be0e181ae83bb04fc21d81c5161106fe0c18a7a835310fc56e419f887a00ca0c8c43f087a2b7a0c1c433006504ee01b8a148067016c01941298916086a093c367046d043e005820a81eb00ec0fe404f8156073a019c03314e101062158042806729e4019804f008203d45378a7b027e07845bf810f14fa028c194820d02ea19140f5410f95e62ba4577839d0372054c0c88a4281eb29e4020824514de07b45cb824904aa2a0203fcb5916be1534094812703b6061c03f81f7092d0106020804b0821013e12280410856160a019ca79048a109c02080f514de03240278a731502078411d80cf03da16a41a58b75172e1e3c1bb8a7d0396028c1a88657042208540ee819f06ca00cc0f08b7f073a035c0c180010622043c09e813b117e22ec2bc419f83da2dd432b81cb084e111c4a489d9033e194a0b0c22905e9013e0278a8081eb109c5e440f3800e1842015c161005503960e5821c809f0b540f68b97046501065388a7f0082091453781f3009e06a40f885c301ea03940f885c3040207b45cb81bf14e603cc1288b00837f29cc079878f0486277a0d4c1f10b8603d411d80e513be03cc4eb40f595e603cc587404f809e03d40d48081058229ec09f81f103c207b42c085a7172e04a422984d90f1d06a65798b03161a05540e640f5885604cc07289dd03de275a072c217037d013e07a804f03520d9c072823b13b1039604082c1037e02ec0ef8ae8809f2c0c02780e513c1013e579813d009e0b04040425585ae08ca11dc23b0d09092609789be83e7091453781f304922bac0f180e513b509461b381550c621e3a127c1df024b050c08a404194fe04945378245099e094409f8041049d0946585822d15d9093e58581ef15dd024e16282d70576012c049412594fe09142138a6f049e095412b82510d0a0d2c09281ed16ea03cc06d8ae8824b0494580425184a2095e2138bc684ab025c16a808104a30954128822d13ad09564ef81e315dd094609e8041808229ca127c427178e092658381ed16ea03cc575424594ea)) (q (ReplayFast.packedGroup 6 0x171c106812f03da271406a89ce80e704bc4e94063873a109c09780b303da26cc4de8b750b7605e402ec0a50cad009600d802f0956008c012805581d6060a016c5cf0b9618a45c5851d0a82125c187831f05da0bdc0c7402580aa2722011c23106b20d6c05c802d06de138c011802480ab109c00580e10305011e01d8a64805f048c0238055005e00a40318072805f027c0178ac7024610bc0bf809d003e2b0c56080e300ba272c0448187019902765758075031100be04f80e5158e02a4017842f02fe01a40768ac3011310bc0e781ed003e2dd42dd89cb011202740e080cb141903b64f581cf013a0622072ca37013f027c078839d085e03b40728a7c81e30e7421780ed14e500be0af82df005d022610681bd011205b2072c39d085e03a40f281b1140902960ed81cf173614b40a983490a3206f41b0854101c9027e21780851501027601b822e80eb0bfc04d405580ea0274545842b008601545448a8f01062a1202acb1b162a0154590409d809e2a2c54885c7041a0e740a98a8c80eb0554078805f83a607b45d28b970205011e02f804f008e01d4079809d007610bc05980f501622d2204ec42f0166040203ac04700ea017c0278093024610bc03984ab01f901ce2e9811f013e06cc09a404780be013c02380f3085e043a02ec059085e055c024843b036200542aa8491013a052a023c05f009e048c0398047020a2b0c0a3842f02fe073c0e986290b5e28340858253014a05d4187849900ba2edc00a8162808f10bc10b803b041610bc023407580be01d4027408982ea06ea03ac07500c610bc044810f81662adc082c03b085e03d2080cb37073a03a40d88a1e811300ec044842f02fe1a6c17b8ac3041e05d4095404793a600240234075807601d4079c42f01662afa03ac69b05ee08c41a581ed03fe2e5c563830f00ea0d12031c35d0102047c39481d708c2018c16740e9806e08aa06ec037020902f60b580bc8033041c00c409f83ae027a054c15d0151029e20e813681070d9c0e580a6809f28c4545810f15120374041843d099e013c049863a8107024c027863b01ba10ac01d80e9010503760878a890222044c02d8155012618ec1cf843d0076040411b830f06c20ae41608a8d01e60372089c15500760e7c045411182222a42044c39d01121a6a088c111007610f41ce819d039d04460878b11021e2c6c58c81e515a9043e545803b062a080c1cf8154815f087c05740f381e61ff2084c315070501060208b348207012c098839f0435021601e808481eb0e7404140f180822c4a076c03d0105039610084b6811f0024105407586c200b200cc0ed003201d4020808f007a29fa047c10f0042023c0728a0081db0ab4076803d03ee00ca076c10300330ab4084807500820ab4076839f0032107404140e5873a021c0e78083061e2e6c20e80e480eb00c403a40e5844a0afa03ac075011e0394156820b007a03c2072c0010016040c4fa4075806201d454a40d183560582053c6390f1d025601b821080832a2c0388a37012a034401d80e503ba029c0208ac2814f0254053801b05aa034401080810955025606880a700e2023c04a80ab825e26e204ac08f007602542ea80ab027a07743958144815700ec04781fd13dd025601d80ab012a004c4f740d1814e034400580f505aa01c403a8a4d007604a40408b3081eb01c403a8b2d01ea2932053c0a7025e039604789ca814f023c053807513ce2cbc005814900e2293401d811100820394598411180622cb2053c2ad014e042601e80ec814f043c04789e7011e029a068c08f00ea279a049c093011e03440188ae6811f024c047410383de082a076c1910065023e01880ed01a20ab404780f115ee03ec50a80db02062bfc082c2ff01ad040e156810303e62f240588afc8207143c57c80fb01b628540838945083a041417f81ff061e0aec033811b15f903ee02581b081e307cc01940ed806203b2047c08f030503b607680d115b903b6025844501a2053c01940d18126034206cc5c301b1034606880311559038e0cc8a9881bb2a540108a8681b700f409d40cd828607aa065c1810ca102f60fa863a8163077c00fc115003e02c205ac1211529003600689f5002226c2006c009001a2892049c43d012502a60e888dc814f11140ca80a6814b14b417f8476813b0ce40ea4097820e065a03bc41d020501ce01480e280c70f2c03140298052047a010c107004101ae216817080470b5421380230d35019e0ef80b106d6089c03981150392071c12683d902820632028c207163900ae5428021805601ac010807709ae0142015c02b0042019c560406b954200860aa809d012e012c0158021014a019c007800b0212066c2e3841113a201ac50740a5873e012c2e38411041a175c565409d82aa00840158097019a01c455c409780562a8c033800114e60e7c0028a9d0117012c0414085873e020e0bb820480df028c07d4067835e00f40aa402b809600ac11e806f00ce01de0f78ac480cf019c015806f009608f40aa800b0026042455980eb13a1019e037802102aa002c0338151048901be10a815480cf00140388aaa80a3012c2088ac48057055401e8051004207c4003800f0016288401589ea80a3019c028804b00dd019e0288151153d01460028a9c80730d9c559402b817a020c04280a9005500860aa80210072) (ReplayFast.packedGroup 6 0x38005000600040fc40058482000c000800703e2016c05a80f68007000c005800702aa00f40028a87155601040498019073e02f422080d0800b0024001c0070006001401e8a74800b000c01e82408007082c006800500050036003820b00b602d4005891d12322a1c5568a7500420e7c55a821900dd002e00382091539001e02d800b000e017c538400b800e016c54c4009800a00c455b400380262a2a000c04b0362001c0018aad0006001c0008ab501ba282a001c04b036200140008a0d158e01d453c40018096000c0008007166a00c40d88a21006e004459b8009004e045c59d4009966e01945294003800a001c54e8001800200c40498007000606c40c084290015000e04c8009000e036c00140098132024c003800d03be002446081df0a1e181c4f98067003e10a44f84009801204945118429003d002e0b781870246034c0f54003837e2aca000c001156e0004003815b1555000607d8001000e2ab400180171419000e000800f012a28aa000c001000a129c0eb811f0272002c0038ab300fe0732000c00f000e000c000803915662abc55881df044d000e0078003000300045648353039e01f403d80df055e07ea001c007039a00540268002802b048c069807e800705fc057801480030b0c08b82130002000a00ac17f02ae0164024400b885a002a001c07b0686000a007c0a9085205fc00782288017077c046836701b20d2c34381a2800f002c0108007009e01c40058021000e00745444007801610bc0d88029003600540038aa1087a10bc0498085138a074c5d281cd0b56002c21784110362048c0118a1315da2bbc57880cd0286094c0c3857b08a10056217800b000e048c00e8b370822005421781b1143e27a400480e115d1006e217800b0362006a003c00700e200b40038093004a10bc0d88a3d141e00ac4e8402d885e02c2003c00b085e001c0d88028800f0074091800b004a005421781b1085e07c400380d9008d00ae01d808e800f036400389f9001228a200ec02d003a00ac005401d80160084016802f00a200bc00e800b005a00842e3820d02aa2a3c1cf85d6805f002c00e819b005e05ba016c147003a002c016819b0b8e05bc11c821f030a06d4036402f89521b040b381a5036d00b600e800b005310bc0bf819b0b8e04ac10f817b045201640e88be9007e01b2013c17f0152003c034814c804b00bc0054023894e00b41ae802900d500760058021009e10bc0d8801c802b10bc02c817f02ae0054024821f0aa207a4013401d803a0094519401d80160084027842f024605fc00e802900b2055c024821f004607a400a8551004f0994073802708421bd2012c00b004200940274023843e10bc254854f0a52148c1e1853e803b00cc0058021009e0074011802514d6299c12789b8804700d4012802314060e7c074403380160084027802f885e1042012c42f0165008e5248035148900760058021009e006e054842f02fe00bc01282db003618041ad80790042013c217800f0092154c10f853f0446064c00e84210045006e005802f05b610bc00d402580160084027842f02fe02a4017800f0092087c11f837900c20d641ad850901420c242cd83a7004900be253802d8102031c08f40258a4e0ce46074023802a125a00dc17f0152003c024821f0d92166c07f85248017002c083802e801f05ec0ac811c8017006c01781230016003c215804300462b0407181e680471ca417b8023004a06a406b4025804610ac0218aa301062b2a011c42b0086020416080bb15a1003e00d802f004607c456080250b020ef40c3813f0ba204640b7800f02ea28b41948a20804b00bc00580250036008c0f88581005a2b041de8187027e074c5d285d10b6e048c05b811902de05cc11c80f9000205d4106824b008a0884139816500660e8c04d8109100202fc17b810d0186015a019c09115d500b600d802f0046025c0f881eb030e04b40b989ff018a27aa012cac70047002c00d802f004600940f8839d02320004045402583da05e45cb81f10b8607842d4839d0f1e0d9c5518ac900ba2b2a011cacd027e07ac0c38173041a2aa40518ace8017006c01780230856010c012800b166e081c5a4400b8e520bdc55f800b01ae062c0f880010232289a005c00b157e020416e872905ee0d742158303014e00b2005c0810e520cdc1728409071a002c39482f706ba01dc016400b93f62ce45a58b4d0016014a012c023005e10ac0218019087a009439482f7005b026c0194025812604bc4f64023804600940498ab6804b00b4011c02f0036008c0498abf012607b40bc81f1039e2e6c0f08b7f073a0a3c067878f06ee2ae409f81eb0232061c000802501ae021c4ca899306460bf41eb8bee804b05bc0b98175041a03041254023804a073c3148b9b0206067c4ec401b8046006c1ae8685005b272c012c12f005d008e00d808105820d7434280c9005e008c09780bb13a1008e00d872905ee0d743428231019200bc011839d0866109c012819b0b8e05bc1068175005a187c4e44025835a04bc01d89b680472d3459c81e313f5006e012801b158e02b417b809b0305006e00d8025005e109c01181ed03c207c42e38b7516fe160410680ef13fe167c4f54023816602aa00dc025003612ac0118ab6804b006c01784ab004a0154039839d00c6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19886 : (runProg 6 (evenMask 217) (s19886,get4 s19886 0) p19886).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  intro h3 h9 h11 h37 h50 h51 h54 h57 h69 h73 h74 h75 h85 h101 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u37 Z2687 37) 49) 54)
  have u55 := (R u119 Z2787 119)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s19886 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5410,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1444 96),Z6883,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2472 112),Z3616⟩,⟨⟨Z379,Z5791,Z379,Z379⟩,⟨(R u96 Z1651 96),(R (R (R Z7306 u11 11) u75 75) u77 77),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u119 Z2821 119),Z3852⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6164,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u54 Z1943 54),(R Z7458 u77 77),(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z3075,Z4878⟩,⟨⟨(R u85 Z1127 85),(R Z6528 u89 89),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u48 Z2255 48),Z3328,Z5164⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5540,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R (R Z1515 u77 77) u89 89),(R (R Z6985 u89 89) u105 105),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,(R u113 Z2512 113),Z3661⟩,⟨⟨Z565,Z5865,Z565,Z565⟩,⟨Z1750,(R (R (R (R Z7346 u11 11) u75 75) u89 89) u105 105),Z1750,Z1750⟩,(R u119 Z2876 119),Z3875⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R (R Z6258 u11 11) u75 75),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R Z2025 u101 101),Z7566,(R Z2025 u101 101),(R Z2025 u101 101)⟩,(R Z3152 u117 117),Z5003⟩,⟨⟨(R u32 Z1209 32),Z6664,(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2314,Z3395,Z5227⟩⟩,⟨⟨⟨Z258,Z5671,Z258,Z258⟩,⟨(R u96 Z1558 96),(R Z7069 u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u113 Z2615 113),Z3719⟩,⟨⟨(R Z644 u9 9),Z5989,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1818,(R (R (R Z7377 u11 11) u75 75) u105 105),Z1818,Z1818⟩,Z2985,Z4353⟩,⟨⟨Z996,(R Z6298 u77 77),Z996,Z996⟩,⟨(R u112 Z2076 112),(R Z7734 u105 105),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3211,Z5068⟩,⟨⟨(R (R Z1279 u9 9) u57 57),(R (R Z6765 u11 11) u75 75),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,(R u48 Z2364 48),Z3456,Z5259⟩⟩,⟨⟨⟨Z308,Z5724,Z308,Z308⟩,⟨(R u96 Z1607 96),(R Z7138 u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2674,Z3793⟩,⟨⟨Z748,Z6092,Z748,Z748⟩,⟨Z1865,(R (R Z7416 u77 77) u105 105),Z1865,Z1865⟩,Z3026,Z4773⟩,⟨⟨Z1035,Z6392,Z1035,Z1035⟩,Z2189,(R u48 (R u32 Z3284 32) 48),Z5127⟩,⟨⟨(R Z1383 u11 11),(R Z6792 u77 77),(R Z1383 u11 11),(R Z1383 u11 11)⟩,(R u48 Z2411 48),Z3528,Z5293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5448,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1456 96),(R (R Z6919 u11 11) u75 75),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2477 112),Z3620⟩,⟨⟨Z404,Z5810,Z404,Z404⟩,⟨(R u96 Z1656 96),(R (R Z7311 u11 11) u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u119 Z2831 119),Z3858⟩,⟨⟨Z897,(R (R (R Z6236 u11 11) u75 75) u77 77),Z897,Z897⟩,⟨(R (R Z1974 u101 101) u118 118),(R (R Z7472 u77 77) u105 105),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,Z3101,Z4910⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z6548,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,(R u112 Z2269 112),Z3337,Z5184⟩⟩,⟨⟨⟨Z187,Z5583,Z187,Z187⟩,⟨(R u32 Z1522 32),Z7007,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u113 Z2552 113),Z3668⟩,⟨⟨(R u74 Z605 74),Z5870,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R (R Z7352 u11 11) u75 75) u89 89),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R u113 Z2930 113),Z3880⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R (R Z6270 u11 11) u75 75),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u48 Z2044 48),(R Z7585 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z3157 u117 117),Z5028⟩,⟨⟨(R u32 Z1219 32),Z6704,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R (R Z2344 u77 77) u105 105),Z3433,Z5233⟩⟩,⟨⟨⟨Z264,Z5692,Z264,Z264⟩,⟨(R u32 Z1574 32),(R Z7080 u77 77),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2645,Z3759⟩,⟨⟨(R Z693 u10 10),Z6008,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1828,(R (R Z7385 u11 11) u75 75),Z1828,Z1828⟩,Z2991,Z4589⟩,⟨⟨Z1005,(R Z6313 u77 77),Z1005,Z1005⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7780 u105 105),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R Z3235 u55 55),Z5072⟩,⟨⟨Z1314,(R (R Z6770 u11 11) u75 75),Z1314,Z1314⟩,(R u112 Z2385 112),Z3489,Z5263⟩⟩,⟨⟨⟨(R Z323 u3 3),Z5743,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1628 32),(R Z7155 u105 105),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2678,Z3813⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R Z6110 u77 77),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u37 Z1873 37),(R (R Z7435 u77 77) u89 89),(R u37 Z1873 37),(R u37 Z1873 37)⟩,Z3035,Z4781⟩,⟨⟨Z1041,(R Z6408 u89 89),Z1041,Z1041⟩,(R Z2212 u11 11),(R u112 (R u96 Z3310 96) 112),Z5140⟩,⟨⟨(R (R Z1410 u75 75) u89 89),(R Z6830 u89 89),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,(R u112 Z2432 112),Z3557,Z5305⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5476,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1473,(R (R Z6931 u11 11) u75 75),Z1473,Z1473⟩,(R u112 Z2482 112),Z3641⟩,⟨⟨(R u74 (R u73 Z489 73) 74),Z5816,(R u74 (R u73 Z489 73) 74),(R u74 (R u73 Z489 73) 74)⟩,⟨Z1723,(R (R Z7319 u11 11) u75 75),Z1723,Z1723⟩,(R u119 (R Z2835 u117 117) 119),Z3862⟩,⟨⟨(R Z908 u50 50),(R (R Z6242 u11 11) u75 75),(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u37 Z1978 37),(R Z7513 u89 89),(R u37 Z1978 37),(R u37 Z1978 37)⟩,Z3108,Z4926⟩,⟨⟨(R u85 Z1185 85),Z6580,(R u85 Z1185 85),(R u85 Z1185 85)⟩,Z2302,Z3372,Z5192⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5606,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1533 32),(R (R Z7054 u11 11) u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R Z2574 u118 118),Z3699⟩,⟨⟨Z622,(R Z5895 u77 77),Z622,Z622⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7359 u11 11) u75 75),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2959,Z3884⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R (R Z6283 u11 11) u75 75),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u112 Z2058 112),(R Z7615 u105 105),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u54 Z3166 54),Z5058⟩,⟨⟨(R u96 Z1236 96),Z6729,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2349 48),Z3439,Z5242⟩⟩,⟨⟨⟨Z289,Z5701,Z289,Z289⟩,⟨(R u32 Z1578 32),(R Z7119 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R (R Z2650 u50 50) u51 51),Z3763⟩,⟨⟨(R u74 Z714 74),(R Z6042 u77 77),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1845,(R (R Z7397 u11 11) u75 75),Z1845,Z1845⟩,Z2996,Z4713⟩,⟨⟨Z1018,(R Z6328 u77 77),Z1018,Z1018⟩,Z2142,(R u119 Z3252 119),Z5097⟩,⟨⟨(R u74 Z1347 74),(R (R Z6777 u11 11) u75 75),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u48 Z2403 48),Z3496,Z5267⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5748,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1642 32),(R (R (R Z7294 u11 11) u75 75) u77 77),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u54 Z2749 54),Z3823⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6132,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R Z7442 u77 77) u89 89),(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R u37 (R Z1894 u33 33) 37) u53 53)⟩,Z3048,Z4836⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z6444,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,(R Z2236 u105 105),Z3320,Z5144⟩,⟨⟨(R u32 Z1419 32),Z6842,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2437 112),Z3564,Z5309⟩⟩⟩,⟨⟨⟨⟨Z158,Z5505,Z158,Z158⟩,⟨Z1485,(R Z6943 u77 77),Z1485,Z1485⟩,(R u112 Z2487 112),Z3651⟩,⟨⟨(R u74 Z498 74),Z5852,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R (R Z7325 u11 11) u75 75) u105 105),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,Z2840,Z3868⟩,⟨⟨Z927,(R (R Z6253 u11 11) u75 75),Z927,Z927⟩,⟨(R u119 Z2009 119),Z7536,(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R (R Z3126 u53 53) u57 57),Z4934⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),(R Z6632 u105 105),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,(R u37 Z2310 37),Z3385,Z5213⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5649,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1547 96),(R (R Z7062 u11 11) u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2605 113),Z3706⟩,⟨⟨Z633,(R (R Z5968 u11 11) u75 75),Z633,Z633⟩,⟨(R Z1812 u97 97),(R (R Z7364 u11 11) u75 75),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R (R Z2971 u50 50) u57 57),Z4113⟩,⟨⟨Z989,(R (R Z6290 u11 11) u75 75),Z989,Z989⟩,⟨(R u112 Z2070 112),(R Z7704 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3181,Z5063⟩,⟨⟨(R u96 Z1244 96),(R Z6741 u105 105),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2360 48),Z3451,Z5254⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5712,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1582 32),(R Z7130 u105 105),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2670,Z3769⟩,⟨⟨Z738,(R Z6060 u89 89),Z738,Z738⟩,⟨Z1854,(R Z7408 u77 77),Z1854,Z1854⟩,Z3009,Z4759⟩,⟨⟨Z1028,(R Z6344 u77 77),Z1028,Z1028⟩,(R u74 Z2177 74),Z3264,Z5110⟩,⟨⟨(R Z1355 u89 89),(R Z6784 u77 77),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u48 Z2407 48),Z3510,Z5287⟩⟩,⟨⟨⟨Z372,Z5752,Z372,Z372⟩,⟨(R u96 Z1647 96),(R (R (R (R Z7300 u11 11) u75 75) u77 77) u105 105),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u54 (R (R Z2756 u50 50) u53 53) 54),Z3832⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6146,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u54 (R u37 Z1930 37) 54),(R Z7447 u77 77),(R u54 (R u37 Z1930 37) 54),(R u54 (R u37 Z1930 37) 54)⟩,Z3054,Z4854⟩,⟨⟨(R Z1116 u21 21),(R (R Z6508 u89 89) u105 105),(R Z1116 u21 21),(R Z1116 u21 21)⟩,(R u48 Z2248 48),Z3324,Z5152⟩,⟨⟨(R u32 Z1430 32),Z6854,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2462 48),Z3595,Z5368⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5411,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z1446 96),Z6899,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2474 112),Z3617⟩,⟨⟨Z380,Z5806,Z380,Z380⟩,⟨(R u96 Z1653 96),(R (R Z7307 u11 11) u75 75),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u119 Z2822 119),Z3854⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6166,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1968,(R Z7460 u77 77),Z1968,Z1968⟩,Z3077,Z4900⟩,⟨⟨(R u85 Z1129 85),(R Z6532 u89 89),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u48 Z2259 48),Z3331,Z5167⟩⟩,⟨⟨⟨Z184,Z5541,Z184,Z184⟩,⟨Z1519,Z6995,Z1519,Z1519⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z3663⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5866,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨Z1752,(R (R (R Z7347 u11 11) u75 75) u89 89),Z1752,Z1752⟩,(R Z2892 u118 118),Z3877⟩,⟨⟨Z936,(R (R Z6260 u11 11) u75 75),Z936,Z936⟩,⟨(R u48 Z2032 48),(R Z7578 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3153 u117 117),Z5007⟩,⟨⟨(R u32 Z1212 32),Z6668,(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u37 Z2315 37),Z3397,Z5230⟩⟩,⟨⟨⟨Z261,Z5674,Z261,Z261⟩,⟨(R u96 Z1559 96),(R (R Z7071 u77 77) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u113 Z2616 113),Z3724⟩,⟨⟨Z671,Z5992,Z671,Z671⟩,⟨Z1821,(R (R (R Z7380 u11 11) u75 75) u105 105),Z1821,Z1821⟩,Z2988,Z4361⟩,⟨⟨Z999,(R (R Z6306 u77 77) u89 89),Z999,Z999⟩,⟨Z2084,Z7738,Z2084,Z2084⟩,(R Z3232 u55 55),Z5069⟩,⟨⟨(R (R Z1280 u9 9) u57 57),(R (R Z6766 u11 11) u75 75),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,(R u112 Z2375 112),Z3460,Z5260⟩⟩,⟨⟨⟨Z309,Z5727,Z309,Z309⟩,⟨(R u96 Z1608 96),Z7139,(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2675,Z3794⟩,⟨⟨(R Z749 u11 11),Z6100,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1866,(R Z7420 u77 77),Z1866,Z1866⟩,Z3028,Z4776⟩,⟨⟨Z1036,Z6396,Z1036,Z1036⟩,Z2191,(R u112 (R u96 Z3300 96) 112),Z5133⟩,⟨⟨(R (R Z1407 u75 75) u89 89),(R Z6799 u105 105),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,(R u112 Z2429 112),Z3536,Z5298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5453,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1457 96),(R (R Z6922 u11 11) u75 75),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2478 112),Z3632⟩,⟨⟨Z405,Z5813,Z405,Z405⟩,⟨(R u96 Z1657 96),(R (R (R Z7313 u11 11) u75 75) u105 105),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u119 Z2832 119),Z3859⟩,⟨⟨(R Z905 u50 50),(R (R Z6238 u11 11) u75 75),(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R (R Z1975 u101 101) u118 118),(R Z7476 u77 77),(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,Z3103,Z4912⟩,⟨⟨(R u85 Z1175 85),Z6560,(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u112 Z2275 112),Z3339,Z5185⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5586,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1523 32),(R Z7016 u105 105),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u113 Z2556 113),Z3670⟩,⟨⟨(R u74 Z606 74),Z5871,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z7353 u11 11) u75 75),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R (R Z2942 u89 89) u105 105),Z3881⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R (R Z6272 u11 11) u75 75),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u48 Z2047 48),(R Z7587 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3158,Z5053⟩,⟨⟨(R u32 Z1221 32),Z6708,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R (R Z2345 u77 77) u101 101),Z3434,Z5236⟩⟩,⟨⟨⟨Z270,Z5694,Z270,Z270⟩,⟨(R u32 Z1575 32),(R Z7096 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2646,Z3760⟩,⟨⟨(R Z694 u10 10),Z6020,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1834,(R (R Z7386 u11 11) u75 75),Z1834,Z1834⟩,Z2993,Z4605⟩,⟨⟨Z1010,(R (R Z6322 u77 77) u105 105),Z1010,Z1010⟩,⟨Z2136,Z7786,Z2136,Z2136⟩,(R Z3236 u55 55),Z5077⟩,⟨⟨Z1316,(R (R (R Z6772 u11 11) u75 75) u105 105),Z1316,Z1316⟩,(R u112 Z2388 112),Z3491,Z5264⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5744,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1629 32),(R Z7156 u105 105),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2679,Z3814⟩,⟨⟨(R Z774 u77 77),Z6118,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u37 Z1880 37),(R (R (R Z7437 u77 77) u89 89) u105 105),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z3044,Z4782⟩,⟨⟨(R u85 Z1070 85),(R Z6424 u105 105),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R Z2214 u11 11),Z3317,Z5141⟩,⟨⟨(R Z1411 u75 75),(R (R Z6832 u89 89) u105 105),(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u112 Z2433 112),Z3559,Z5306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5479,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1476,(R (R Z6935 u77 77) u89 89),Z1476,Z1476⟩,(R u112 Z2483 112),Z3644⟩,⟨⟨(R u74 (R u73 Z491 73) 74),Z5834,(R u74 (R u73 Z491 73) 74),(R u74 (R u73 Z491 73) 74)⟩,⟨Z1727,(R (R (R Z7321 u11 11) u75 75) u89 89),Z1727,Z1727⟩,(R u119 (R Z2836 u117 117) 119),Z3863⟩,⟨⟨Z920,(R (R Z6244 u11 11) u75 75),Z920,Z920⟩,⟨(R u37 Z1988 37),(R (R Z7515 u89 89) u105 105),(R u37 Z1988 37),(R u37 Z1988 37)⟩,Z3109,Z4929⟩,⟨⟨(R u85 Z1186 85),Z6589,(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u37 Z2304 37),Z3375,Z5197⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5624,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1534 32),(R (R (R Z7057 u11 11) u75 75) u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u119 (R u113 Z2602 113) 119),Z3701⟩,⟨⟨Z626,Z5942,Z626,Z626⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7360 u11 11) u75 75),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2962,Z3885⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R Z6284 u11 11) u75 75),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u112 Z2061 112),(R Z7688 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u54 Z3167 54),Z5059⟩,⟨⟨(R u96 Z1238 96),(R Z6737 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2351 48),Z3446,Z5247⟩⟩,⟨⟨⟨Z293,Z5704,Z293,Z293⟩,⟨(R u32 Z1579 32),(R (R Z7121 u89 89) u105 105),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R Z2652 u50 50) u51 51),Z3764⟩,⟨⟨(R u74 Z715 74),(R Z6044 u77 77),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1846,(R Z7401 u77 77),Z1846,Z1846⟩,Z2997,Z4717⟩,⟨⟨Z1019,(R Z6338 u77 77),Z1019,Z1019⟩,Z2144,Z3253,Z5101⟩,⟨⟨Z1348,(R (R Z6778 u11 11) u75 75),Z1348,Z1348⟩,(R u48 Z2404 48),Z3500,Z5272⟩⟩,⟨⟨⟨Z353,Z5749,Z353,Z353⟩,⟨(R u96 Z1644 96),(R (R (R (R Z7296 u11 11) u75 75) u77 77) u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u54 Z2750 54),Z3829⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6134,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R u37 (R Z1896 u33 33) 37) u53 53),(R (R Z7443 u77 77) u89 89),(R (R u37 (R Z1896 u33 33) 37) u53 53),(R (R u37 (R Z1896 u33 33) 37) u53 53)⟩,Z3050,Z4843⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z6446,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,(R (R Z2237 u75 75) u105 105),Z3321,Z5145⟩,⟨⟨(R u32 Z1420 32),Z6845,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2457 48),Z3566,Z5310⟩⟩⟩,⟨⟨⟨⟨Z159,Z5508,Z159,Z159⟩,⟨(R Z1490 u21 21),(R Z6960 u89 89),(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),Z3656⟩,⟨⟨(R u74 Z501 74),Z5859,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z7329 u11 11) u75 75),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R u54 Z2852 54),Z3869⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R Z6254 u11 11) u75 75),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u119 Z2020 119),Z7538,(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R (R Z3130 u53 53) u57 57),Z4935⟩,⟨⟨(R u119 (R u85 Z1190 85) 119),(R Z6641 u105 105),(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,Z2311,Z3392,Z5217⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5652,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u96 Z1548 96),(R (R Z7065 u11 11) u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u119 (R u113 Z2612 113) 119),Z3708⟩,⟨⟨Z634,(R Z5969 u77 77),Z634,Z634⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R Z7367 u11 11) u75 75),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,Z2978,Z4181⟩,⟨⟨Z990,(R (R Z6292 u11 11) u75 75),Z990,Z990⟩,⟨(R u112 Z2071 112),(R (R Z7712 u89 89) u105 105),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3206 u118 118),Z5065⟩,⟨⟨(R u96 Z1245 96),Z6742,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2361 48),Z3452,Z5256⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5720,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1599 96),Z7131,(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2671,Z3771⟩,⟨⟨Z739,Z6062,Z739,Z739⟩,⟨Z1856,(R Z7410 u77 77),Z1856,Z1856⟩,(R (R Z3020 u51 51) u57 57),Z4760⟩,⟨⟨Z1029,(R Z6346 u77 77),Z1029,Z1029⟩,(R u74 Z2180 74),(R u48 (R u32 Z3274 32) 48),Z5116⟩,⟨⟨Z1360,(R (R Z6786 u77 77) u105 105),Z1360,Z1360⟩,(R u48 Z2408 48),Z3512,Z5288⟩⟩,⟨⟨⟨Z374,Z5760,Z374,Z374⟩,⟨(R u96 Z1648 96),(R (R (R Z7301 u11 11) u75 75) u77 77),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u54 (R (R Z2757 u50 50) u53 53) 54),Z3842⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6148,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u37 Z1931 37),(R Z7450 u77 77),(R u37 Z1931 37),(R u37 Z1931 37)⟩,Z3055,Z4871⟩,⟨⟨(R u85 Z1122 85),(R Z6510 u89 89),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u48 Z2249 48),Z3325,Z5160⟩,⟨⟨(R u32 Z1431 32),Z6855,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2465 48),Z3613,Z5371⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5414,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z1450 96),(R (R (R Z6917 u11 11) u75 75) u77 77),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2475 112),Z3618⟩,⟨⟨Z385,Z5807,Z385,Z385⟩,⟨(R u96 Z1654 96),(R (R (R Z7309 u11 11) u75 75) u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u119 Z2823 119),Z3855⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6168,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1971 u101 101) u118 118),(R (R Z7468 u77 77) u105 105),(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,Z3078,Z4903⟩,⟨⟨(R Z1147 u118 118),Z6536,(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u48 Z2260 48),Z3333,Z5178⟩⟩,⟨⟨⟨Z185,Z5558,Z185,Z185⟩,⟨(R u32 Z1520 32),Z6999,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u113 Z2550 113),Z3665⟩,⟨⟨(R Z590 u11 11),Z5867,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R (R Z7350 u11 11) u75 75) u89 89),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u113 Z2921 113),Z3878⟩,⟨⟨(R Z958 u51 51),(R (R (R Z6266 u11 11) u75 75) u105 105),(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u48 Z2039 48),(R Z7579 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3155 u117 117),Z5024⟩,⟨⟨(R u32 Z1215 32),Z6670,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R (R Z2342 u101 101) u105 105),Z3399,Z5231⟩⟩,⟨⟨⟨Z262,Z5679,Z262,Z262⟩,⟨(R u96 Z1560 96),(R (R Z7075 u77 77) u105 105),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u113 Z2617 113),Z3756⟩,⟨⟨Z679,Z5996,Z679,Z679⟩,⟨Z1822,(R (R (R Z7381 u11 11) u75 75) u105 105),Z1822,Z1822⟩,Z2989,Z4505⟩,⟨⟨Z1002,(R Z6309 u77 77),Z1002,Z1002⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7752 u105 105),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R Z3233 u55 55),Z5070⟩,⟨⟨Z1307,(R (R (R Z6768 u11 11) u75 75) u89 89),Z1307,Z1307⟩,(R u112 Z2376 112),Z3465,Z5261⟩⟩,⟨⟨⟨Z310,Z5733,Z310,Z310⟩,⟨Z1624,Z7143,Z1624,Z1624⟩,Z2676,Z3810⟩,⟨⟨(R (R Z771 u75 75) u77 77),(R (R Z6106 u11 11) u75 75),(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨Z1869,(R Z7421 u77 77),Z1869,Z1869⟩,Z3031,Z4779⟩,⟨⟨Z1037,Z6398,Z1037,Z1037⟩,Z2200,(R u112 (R u96 Z3306 96) 112),Z5137⟩,⟨⟨(R Z1408 u89 89),(R Z6807 u89 89),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u112 Z2430 112),Z3553,Z5303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5459,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1466,(R (R (R Z6925 u11 11) u75 75) u105 105),Z1466,Z1466⟩,(R u112 Z2479 112),Z3637⟩,⟨⟨(R u74 (R u73 Z486 73) 74),Z5814,(R u74 (R u73 Z486 73) 74),(R u74 (R u73 Z486 73) 74)⟩,⟨(R u96 Z1658 96),(R (R Z7317 u11 11) u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u119 Z2833 119),Z3860⟩,⟨⟨(R Z906 u50 50),(R (R Z6240 u11 11) u75 75),(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R Z1976 u118 118),(R Z7478 u77 77),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3104,Z4916⟩,⟨⟨(R u85 Z1177 85),Z6566,(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u112 Z2285 112),Z3351,Z5186⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5597,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1531 32),(R Z7019 u105 105),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u113 Z2557 113),Z3680⟩,⟨⟨(R Z616 u75 75),Z5872,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1765,(R (R (R Z7355 u11 11) u75 75) u105 105),Z1765,Z1765⟩,Z2946,Z3882⟩,⟨⟨Z967,(R (R Z6281 u11 11) u75 75),Z967,Z967⟩,⟨(R u48 Z2048 48),(R Z7590 u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u54 Z3163 54),Z5056⟩,⟨⟨(R u96 Z1229 96),Z6712,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R (R (R Z2346 u77 77) u101 101) u105 105),Z3436,Z5238⟩⟩,⟨⟨⟨Z287,Z5696,Z287,Z287⟩,⟨(R u32 Z1576 32),(R Z7100 u105 105),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2647,Z3761⟩,⟨⟨Z695,Z6026,Z695,Z695⟩,⟨Z1843,(R (R Z7387 u11 11) u75 75),Z1843,Z1843⟩,Z2994,Z4613⟩,⟨⟨Z1015,(R (R Z6324 u77 77) u105 105),Z1015,Z1015⟩,⟨Z2139,Z7796,Z2139,Z2139⟩,(R u119 Z3248 119),Z5083⟩,⟨⟨Z1329,(R (R Z6773 u11 11) u75 75),Z1329,Z1329⟩,(R u112 Z2389 112),Z3493,Z5265⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5745,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1631 32),Z7161,(R u32 Z1631 32),(R u32 Z1631 32)⟩,Z2680,Z3816⟩,⟨⟨(R Z775 u75 75),Z6120,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R Z7438 u77 77) u89 89),(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,Z3046,Z4805⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z6428,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,Z2223,Z3318,Z5142⟩,⟨⟨(R (R Z1412 u75 75) u89 89),(R Z6838 u89 89),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,(R u112 Z2434 112),Z3560,Z5307⟩⟩⟩,⟨⟨⟨⟨Z141,Z5480,Z141,Z141⟩,⟨Z1479,(R Z6936 u77 77),Z1479,Z1479⟩,(R u112 Z2484 112),Z3647⟩,⟨⟨(R u74 (R u73 Z492 73) 74),Z5837,(R u74 (R u73 Z492 73) 74),(R u74 (R u73 Z492 73) 74)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7322 u11 11) u75 75),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u119 (R Z2837 u117 117) 119),Z3864⟩,⟨⟨Z922,(R (R (R Z6250 u11 11) u75 75) u89 89),Z922,Z922⟩,⟨(R u37 Z1990 37),(R Z7521 u89 89),(R u37 Z1990 37),(R u37 Z1990 37)⟩,Z3115,Z4932⟩,⟨⟨(R u119 (R u85 Z1187 85) 119),Z6591,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,Z2305,Z3382,Z5203⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5630,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1535 32),(R (R Z7058 u11 11) u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2603 113),Z3703⟩,⟨⟨Z627,Z5951,Z627,Z627⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7361 u11 11) u75 75),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2965,Z3886⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R (R Z6286 u11 11) u75 75),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u112 Z2064 112),(R (R Z7690 u89 89) u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u54 Z3175 54),Z5060⟩,⟨⟨(R u96 Z1241 96),Z6738,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2352 48),Z3447,Z5252⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5706,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1580 32),(R Z7126 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2660,Z3765⟩,⟨⟨(R Z721 u77 77),Z6046,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1847,(R Z7402 u77 77),Z1847,Z1847⟩,Z2998,Z4751⟩,⟨⟨Z1025,(R Z6340 u77 77),Z1025,Z1025⟩,(R Z2159 u10 10),(R u119 Z3255 119),Z5103⟩,⟨⟨(R u74 Z1350 74),(R Z6780 u77 77),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u48 Z2405 48),Z3505,Z5280⟩⟩,⟨⟨⟨Z354,Z5750,Z354,Z354⟩,⟨(R u96 Z1645 96),(R (R (R Z7297 u11 11) u75 75) u77 77),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u54 Z2754 54),Z3830⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6142 u105 105),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R u37 (R Z1897 u33 33) 37) u53 53),(R Z7444 u77 77),(R (R u37 (R Z1897 u33 33) 37) u53 53),(R (R u37 (R Z1897 u33 33) 37) u53 53)⟩,Z3051,Z4848⟩,⟨⟨Z1095,Z6448,Z1095,Z1095⟩,(R (R Z2238 u75 75) u105 105),Z3322,Z5146⟩,⟨⟨(R u32 Z1425 32),Z6846,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2458 48),Z3572,Z5312⟩⟩⟩,⟨⟨⟨⟨Z160,Z5526,Z160,Z160⟩,⟨(R u85 Z1501 85),(R Z6982 u89 89),(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R u113 Z2506 113),Z3658⟩,⟨⟨(R u74 Z504 74),Z5862,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R (R Z7343 u11 11) u75 75) u89 89),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R u54 Z2853 54),Z3870⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R (R Z6255 u11 11) u75 75),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u119 Z2022 119),(R Z7550 u105 105),(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R (R Z3131 u53 53) u57 57),Z4989⟩,⟨⟨(R u119 Z1193 119),(R Z6643 u105 105),(R u119 Z1193 119),(R u119 Z1193 119)⟩,(R u37 Z2312 37),Z3393,Z5221⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5658,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u96 Z1549 96),(R (R Z7066 u11 11) u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u119 (R u113 Z2613 113) 119),Z3715⟩,⟨⟨Z638,(R Z5970 u77 77),Z638,Z638⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R Z7368 u11 11) u75 75),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,Z2979,Z4333⟩,⟨⟨Z992,(R Z6294 u77 77),Z992,Z992⟩,⟨(R u112 Z2073 112),(R (R Z7716 u89 89) u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3208 u118 118),Z5066⟩,⟨⟨Z1255,Z6745,Z1255,Z1255⟩,(R u48 Z2362 48),Z3454,Z5257⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5722,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1601 96),Z7134,(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2672,Z3773⟩,⟨⟨Z740,Z6064,Z740,Z740⟩,⟨Z1859,(R Z7413 u77 77),Z1859,Z1859⟩,(R (R Z3021 u51 51) u57 57),Z4763⟩,⟨⟨Z1030,(R Z6348 u77 77),Z1030,Z1030⟩,(R u74 Z2182 74),(R u48 (R u32 Z3280 32) 48),Z5122⟩,⟨⟨Z1362,(R Z6787 u77 77),Z1362,Z1362⟩,(R u48 Z2409 48),Z3514,Z5289⟩⟩,⟨⟨⟨Z377,Z5785,Z377,Z377⟩,⟨(R u96 Z1649 96),(R (R (R Z7304 u11 11) u75 75) u77 77),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u54 (R (R Z2759 u50 50) u53 53) 54),Z3847⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6158,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u54 (R u37 Z1932 37) 54),(R Z7451 u77 77),(R u54 (R u37 Z1932 37) 54),(R u54 (R u37 Z1932 37) 54)⟩,Z3056,Z4874⟩,⟨⟨(R u85 Z1124 85),(R Z6512 u89 89),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u48 Z2253 48),Z3326,Z5162⟩,⟨⟨(R u32 Z1432 32),(R Z6863 u105 105),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2466 48),Z3614,Z5372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z5417,(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨(R u96 Z1452 96),(R (R Z6918 u11 11) u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2476 112),Z3619⟩,⟨⟨Z403,Z5809,Z403,Z403⟩,⟨(R u96 Z1655 96),(R (R Z7310 u11 11) u75 75),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u119 Z2830 119),Z3857⟩,⟨⟨Z883,(R (R (R Z6234 u11 11) u75 75) u77 77),Z883,Z883⟩,⟨(R (R Z1973 u101 101) u118 118),(R (R Z7471 u77 77) u105 105),(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,Z3080,Z4904⟩,⟨⟨Z1148,(R Z6544 u105 105),Z1148,Z1148⟩,(R u48 Z2261 48),Z3335,Z5183⟩⟩,⟨⟨⟨Z186,Z5561,Z186,Z186⟩,⟨(R u32 Z1521 32),Z7003,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u113 Z2551 113),Z3666⟩,⟨⟨(R Z591 u10 10),Z5868,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R (R Z7351 u11 11) u75 75) u89 89),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u113 Z2924 113),Z3879⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R (R Z6268 u11 11) u75 75) u105 105),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u48 Z2041 48),(R Z7582 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z3156 u117 117),Z5027⟩,⟨⟨(R u32 Z1218 32),Z6672,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R (R (R Z2343 u77 77) u101 101) u105 105),Z3432,Z5232⟩⟩,⟨⟨⟨Z263,Z5681,Z263,Z263⟩,⟨(R u32 Z1573 32),(R Z7079 u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2628,Z3758⟩,⟨⟨(R Z692 u10 10),(R Z6004 u105 105),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1824,(R (R (R Z7382 u11 11) u75 75) u105 105),Z1824,Z1824⟩,Z2990,Z4581⟩,⟨⟨Z1004,(R Z6310 u77 77),Z1004,Z1004⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7779 u105 105),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3234,Z5071⟩,⟨⟨Z1311,(R (R Z6769 u11 11) u75 75),Z1311,Z1311⟩,(R u112 Z2377 112),Z3488,Z5262⟩⟩,⟨⟨⟨Z320,Z5738,Z320,Z320⟩,⟨(R u32 Z1627 32),(R Z7152 u105 105),(R u32 Z1627 32),(R u32 Z1627 32)⟩,Z2677,Z3811⟩,⟨⟨(R (R Z772 u75 75) u77 77),(R (R Z6108 u11 11) u75 75),(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨Z1870,(R (R Z7434 u77 77) u89 89),Z1870,Z1870⟩,Z3032,Z4780⟩,⟨⟨Z1040,Z6400,Z1040,Z1040⟩,Z2203,(R u112 (R u96 Z3309 96) 112),Z5138⟩,⟨⟨(R (R Z1409 u75 75) u89 89),(R Z6811 u105 105),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,(R u112 Z2431 112),Z3555,Z5304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5463,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1472,(R (R Z6930 u11 11) u75 75),Z1472,Z1472⟩,(R u112 Z2480 112),Z3639⟩,⟨⟨(R u74 (R u73 Z488 73) 74),Z5815,(R u74 (R u73 Z488 73) 74),(R u74 (R u73 Z488 73) 74)⟩,⟨Z1712,(R (R Z7318 u11 11) u75 75),Z1712,Z1712⟩,(R u119 (R Z2834 u117 117) 119),Z3861⟩,⟨⟨(R Z907 u50 50),(R (R Z6241 u11 11) u75 75),(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1977,(R Z7487 u77 77),Z1977,Z1977⟩,Z3105,Z4923⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),Z6568,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,Z2295,Z3352,Z5189⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5603,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1532 32),(R (R (R Z7053 u11 11) u75 75) u77 77),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u113 Z2558 113),Z3697⟩,⟨⟨Z621,Z5883,Z621,Z621⟩,⟨Z1770,(R (R Z7356 u11 11) u75 75),Z1770,Z1770⟩,Z2958,Z3883⟩,⟨⟨Z969,(R (R Z6282 u11 11) u75 75),Z969,Z969⟩,⟨(R u48 Z2050 48),(R Z7612 u105 105),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3165,Z5057⟩,⟨⟨(R u96 Z1232 96),(R Z6720 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R (R (R Z2347 u77 77) u101 101) u105 105),Z3437,Z5240⟩⟩,⟨⟨⟨Z288,Z5700,Z288,Z288⟩,⟨(R u32 Z1577 32),(R Z7118 u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2648,Z3762⟩,⟨⟨(R Z697 u10 10),(R (R Z6038 u11 11) u75 75),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1844,(R (R Z7396 u11 11) u75 75),Z1844,Z1844⟩,Z2995,Z4617⟩,⟨⟨Z1017,(R Z6326 u77 77),Z1017,Z1017⟩,⟨Z2141,(R Z7821 u105 105),Z2141,Z2141⟩,Z3250,Z5093⟩,⟨⟨(R Z1333 u10 10),(R (R Z6776 u11 11) u75 75),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u48 Z2402 48),Z3495,Z5266⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5746,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1636 32),(R (R (R Z7293 u11 11) u75 75) u77 77),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u54 Z2748 54),Z3817⟩,⟨⟨Z777,Z6130,Z777,Z777⟩,⟨(R u37 (R Z1893 u33 33) 37),(R (R Z7441 u77 77) u89 89),(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,Z3047,Z4821⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z6440,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,Z2232,Z3319,Z5143⟩,⟨⟨(R u32 Z1414 32),(R Z6841 u105 105),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2436 112),Z3561,Z5308⟩⟩⟩,⟨⟨⟨⟨Z152,Z5502,Z152,Z152⟩,⟨Z1482,(R (R Z6939 u77 77) u105 105),Z1482,Z1482⟩,(R u112 Z2485 112),Z3649⟩,⟨⟨(R u74 (R u73 Z495 73) 74),Z5849,(R u74 (R u73 Z495 73) 74),(R u74 (R u73 Z495 73) 74)⟩,⟨(R Z1734 u33 33),(R (R Z7323 u11 11) u75 75),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u119 (R Z2839 u117 117) 119),Z3866⟩,⟨⟨Z924,(R (R (R Z6252 u11 11) u75 75) u89 89),Z924,Z924⟩,⟨(R Z2002 u55 55),(R Z7532 u105 105),(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3121,Z4933⟩,⟨⟨(R u85 Z1188 85),Z6592,(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u37 Z2306 37),Z3384,Z5211⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5645,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u96 Z1546 96),(R (R (R Z7061 u11 11) u75 75) u105 105),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 Z2604 113),Z3704⟩,⟨⟨Z628,(R (R Z5966 u11 11) u75 75),Z628,Z628⟩,⟨Z1796,(R (R (R Z7363 u11 11) u75 75) u105 105),Z1796,Z1796⟩,(R (R Z2968 u50 50) u57 57),Z4017⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R (R Z6288 u11 11) u75 75),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u112 Z2067 112),(R (R Z7698 u89 89) u105 105),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u54 Z3176 54),Z5062⟩,⟨⟨(R u96 Z1242 96),Z6739,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2359 48),Z3449,Z5253⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5707,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1581 32),Z7128,(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2664,Z3767⟩,⟨⟨Z724,Z6048,Z724,Z724⟩,⟨Z1848,(R (R Z7404 u77 77) u105 105),Z1848,Z1848⟩,Z2999,Z4757⟩,⟨⟨Z1027,(R Z6342 u77 77),Z1027,Z1027⟩,(R Z2162 u10 10),Z3260,Z5104⟩,⟨⟨(R u74 Z1353 74),(R (R Z6782 u77 77) u89 89),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u48 Z2406 48),Z3506,Z5284⟩⟩,⟨⟨⟨Z357,Z5751,Z357,Z357⟩,⟨(R u96 Z1646 96),(R (R (R Z7298 u11 11) u75 75) u77 77),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u54 (R (R Z2755 u50 50) u53 53) 54),Z3831⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6144 u105 105),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1924,(R (R Z7446 u77 77) u105 105),Z1924,Z1924⟩,Z3052,Z4850⟩,⟨⟨(R u54 Z1114 54),(R (R Z6506 u89 89) u105 105),(R u54 Z1114 54),(R u54 Z1114 54)⟩,(R u48 Z2243 48),Z3323,Z5147⟩,⟨⟨(R u32 Z1426 32),(R Z6849 u105 105),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2461 48),Z3589,Z5362⟩⟩⟩,⟨⟨⟨⟨Z161,Z5537,Z161,Z161⟩,⟨(R u85 Z1507 85),(R Z6983 u89 89),(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u113 Z2508 113),Z3660⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5864,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1749,(R (R (R Z7344 u11 11) u75 75) u89 89),Z1749,Z1749⟩,(R Z2865 u55 55),Z3874⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R (R Z6256 u11 11) u75 75),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u119 Z2023 119),(R Z7551 u105 105),(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z3132,Z5001⟩,⟨⟨(R u32 Z1203 32),(R Z6648 u105 105),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u37 Z2313 37),Z3394,Z5224⟩⟩,⟨⟨⟨Z247,Z5661,Z247,Z247⟩,⟨(R u96 Z1556 96),(R (R Z7067 u11 11) u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u119 (R u113 Z2614 113) 119),Z3716⟩,⟨⟨(R Z643 u9 9),(R Z5971 u77 77),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z7369 u11 11) u75 75),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z2984,Z4337⟩,⟨⟨Z993,(R Z6296 u77 77),Z993,Z993⟩,⟨(R u112 Z2074 112),(R (R Z7717 u89 89) u105 105),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3210 u118 118),Z5067⟩,⟨⟨(R (R Z1278 u9 9) u57 57),(R (R (R Z6764 u11 11) u75 75) u77 77),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,(R u48 Z2363 48),Z3455,Z5258⟩⟩,⟨⟨⟨Z300,Z5723,Z300,Z300⟩,⟨(R u96 Z1603 96),Z7135,(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2673,Z3774⟩,⟨⟨(R Z747 u11 11),Z6080,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1860,(R Z7414 u77 77),Z1860,Z1860⟩,(R (R Z3023 u51 51) u57 57),Z4770⟩,⟨⟨Z1031,Z6380,Z1031,Z1031⟩,(R Z2183 u105 105),(R u48 (R u32 Z3283 32) 48),Z5125⟩,⟨⟨Z1375,(R Z6790 u77 77),Z1375,Z1375⟩,(R u48 Z2410 48),Z3515,Z5290⟩⟩,⟨⟨⟨Z378,Z5788,Z378,Z378⟩,⟨(R u96 Z1650 96),(R (R (R Z7305 u11 11) u75 75) u77 77),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u119 Z2818 119),Z3848⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6162,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u54 (R u37 Z1934 37) 54),(R Z7452 u77 77),(R u54 (R u37 Z1934 37) 54),(R u54 (R u37 Z1934 37) 54)⟩,Z3074,Z4875⟩,⟨⟨(R u85 Z1126 85),(R Z6524 u89 89),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u48 Z2254 48),Z3327,Z5163⟩,⟨⟨(R u96 Z1440 96),(R Z6866 u105 105),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2471 48),Z3615,Z5389⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19886 ok19886)
