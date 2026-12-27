import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s33608 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 1080953531236483100) (lf 2113540) (lf 2113540)) (node (lf 130854635831471) (lf 9371927861033094037534) (lf 130854635831471) (lf 130854635831471)) (node (lf 7583965201) (lf 945832894810177548) (lf 7583965201) (lf 7583965201)) (node (lf 1144052860059336890) (lf 108856349081636) (lf 1144052860059336890) (lf 1144052860059336890))) (node (node (lf 927837191354318991) (lf 981880387217866798) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825655861) (lf 1157533966220705818) (lf 3825655861) (lf 3825655861)) (node (lf 1108003719927611542) (lf 1107963581577969678) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3424537) (lf 111055641018406) (lf 3424537) (lf 3424537))) (node (node (lf 119307280507017) (lf 1144026466477916236) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228243487) (lf 9076428662987640897544) (lf 4228243487) (lf 4228243487)) (node (lf 1056857) (lf 115454224252948) (lf 1056857) (lf 1056857)) (node (lf 3539273) (lf 1107996566926999602) (lf 3539273) (lf 3539273))) (node (node (lf 1319071) (lf 7822131141761518780444) (lf 1319071) (lf 1319071)) (node (lf 12101460473106039078920) (lf 9002650696090946486284) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16175194289) (lf 1098960780235456534) (lf 16175194289) (lf 16175194289)) (lf 3473791))) (node (node (node (lf 4630814725) (lf 963877533244899358) (lf 4630814725) (lf 4630814725)) (node (lf 11879702697) (lf 9298113875234985246772) (lf 11879702697) (lf 11879702697)) (node (lf 185823505596499) (lf 675618012249899022) (lf 185823505596499) (lf 185823505596499)) (node (lf 14093889002893308837950) (lf 4563812388) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 97316510998665) (lf 963877534721294388) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622837) (lf 135247849357345) (lf 16711622837) (lf 16711622837)) (node (lf 14564368585) (lf 1071934784022609934) (lf 14564368585) (lf 14564368585)) (node (lf 3490079) (lf 1098993765584617510) (lf 3490079) (lf 3490079))) (node (node (lf 102815008792731) (lf 981902377450422358) (lf 102815008792731) (lf 102815008792731)) (node (lf 516145) (lf 675614714251886600) (lf 516145) (lf 516145)) (node (lf 958573) (lf 945866977925742612) (lf 958573) (lf 958573)) (node (lf 3424599) (lf 1071967769371164740) (lf 3424599) (lf 3424599))) (node (node (lf 161631296618535) (lf 7896026204447548293148) (lf 161631296618535) (lf 161631296618535)) (node (lf 1053962173263995074) (lf 7748308127873434304524) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 139104664576213) (lf 1107967979624628246) (lf 139104664576213) (lf 139104664576213)) (lf 954852740864573456))) (node (node (node (lf 900812294115631236) (lf 954870334661230632) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 31339638579237) (lf 88520216551438) (lf 31339638579237) (lf 31339638579237)) (node (lf 16376307922) (lf 78067876003854) (lf 16376307922) (lf 16376307922)) (node (lf 3162371) (lf 945864778902454308) (lf 3162371) (lf 3162371))) (node (node (lf 46730922074117) (lf 1135007172595253302) (lf 46730922074117) (lf 46730922074117)) (node (lf 12819325083) (lf 141300800766020) (lf 12819325083) (lf 12819325083)) (node (lf 12765570287955625000986) (lf 1071941381091704852) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3391789) (lf 7248314410) (lf 3391789) (lf 3391789))) (node (node (lf 85837127663781805736280076) (lf 1144052854756982908) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515697) (lf 1107960283042971656) (lf 1515697) (lf 1515697)) (node (lf 1925323) (lf 693636808805924886) (lf 1925323) (lf 1925323)) (node (lf 3309935) (lf 1107994367904022598) (lf 3309935) (lf 3309935))) (node (node (lf 163831125213227) (lf 9298113862040845713436) (lf 163831125213227) (lf 163831125213227)) (node (lf 44535523139655) (lf 1107962482066227212) (lf 44535523139655) (lf 44535523139655)) (node (lf 1684412239320891446) (lf 945840589646364698) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 819744752580083736))) (node (node (node (lf 918828891648401540) (lf 963864889196724268) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339772698647) (lf 4563673108) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511405016791359471638) (lf 1098956382188912654) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244303) (lf 135247849947172) (lf 3244303) (lf 3244303))) (node (node (lf 118208171548823) (lf 927851485340483656) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091067) (lf 1157559258746617938) (lf 16980091067) (lf 16980091067)) (node (lf 8389369885) (lf 111055640772628) (lf 8389369885) (lf 8389369885)) (node (lf 3375425) (lf 1108016358136594474) (lf 3375425) (lf 3375425))) (node (node (lf 86441664369572614550798350) (lf 8043483061248158040088) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 5167947781) (lf 1071931485487398920) (lf 5167947781) (lf 5167947781)) (node (lf 140203907735787) (lf 1107967979624366102) (lf 140203907735787) (lf 140203907735787)) (lf 3473785)) (node (node (lf 103365905588364) (lf 7527109338470707314718) (lf 103365905588364) (lf 103365905588364)) (node (lf 131405532684431) (lf 945832893065084940) (lf 131405532684431) (lf 131405532684431)) (node (lf 13872528070710125068344) (lf 1107970178647736346) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 756694358065217564)))) (node (node (node (node (lf 1597587) (lf 756694358199435294) (lf 1597587) (lf 1597587)) (node (lf 1450033) (lf 7822230229749414133804) (lf 1450033) (lf 1450033)) (node (lf 14027448465) (lf 1107962482066817036) (lf 14027448465) (lf 14027448465)) (node (lf 2072701) (lf 130849265991716) (lf 2072701) (lf 2072701))) (node (node (lf 26939175854089) (lf 1116988376039227438) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825639465) (lf 3355738145) (lf 3825639465) (lf 3825639465)) (node (lf 8120901719) (lf 1071934784022282254) (lf 8120901719) (lf 8120901719)) (node (lf 3277083) (lf 134148203773990) (lf 3277083) (lf 3277083))) (node (node (lf 972878685320454294) (lf 981897979403911246) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819325103) (lf 675614712372822024) (lf 12819325103) (lf 12819325103)) (node (lf 1777873) (lf 135247849472020) (lf 1777873) (lf 1777873)) (node (lf 3293515) (lf 1108000964973576242) (lf 3293515) (lf 3293515))) (node (node (lf 29140078370853) (lf 9150296715071022415900) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502125705) (lf 76968364245004) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007283) (lf 909809593067388950) (lf 2007283) (lf 2007283)) (lf 734172510832263184))) (node (node (node (lf 22541129293829) (lf 1116982328389730334) (lf 22541129293829) (lf 22541129293829)) (node (lf 11879686289) (lf 9371900852629469298742) (lf 11879686289) (lf 11879686289)) (node (lf 8929206034056095482002) (lf 7453160223793056235534) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17114783935) (lf 7248166948) (lf 17114783935) (lf 17114783935))) (node (node (lf 6493974569610265067656) (lf 1135006073083625524) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 9150418326558640242840) (lf 135250735710246) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564270233) (lf 9076897040647423164430) (lf 14564270233) (lf 14564270233)) (node (lf 3227943) (lf 135247849947174) (lf 3227943) (lf 3227943))) (node (node (lf 837756402579759250) (lf 1135024764781297750) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 499745) (lf 8781325793804024987656) (lf 499745) (lf 499745)) (node (lf 958501) (lf 115455969345556) (lf 958501) (lf 958501)) (node (lf 3539291) (lf 1108000964973576260) (lf 3539291) (lf 3539291))) (node (node (lf 26940786663461) (lf 7822257242551085383708) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 693631312992616460) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905641074869) (lf 9076689879462610255894) (lf 136905641074869) (lf 136905641074869)) (lf 1080953530431176720))) (node (node (node (lf 42333143965709) (lf 1116985077504344104) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987412517) (lf 88520081571852) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254343) (lf 891790796242845710) (lf 65426915254343) (lf 65426915254343)) (node (lf 3252619) (lf 1107994367903711268) (lf 3252619) (lf 3252619))) (node (node (lf 46732801122309) (lf 927843788759089210) (lf 46732801122309) (lf 46732801122309)) (node (lf 4094124077) (lf 141303216980036) (lf 4094124077) (lf 4094124077)) (node (lf 14698569883) (lf 2818867220) (lf 14698569883) (lf 14698569883)) (node (lf 3227955) (lf 945864778902454314) (lf 3227955) (lf 3227955))) (node (node (lf 103364831715482) (lf 6862873421732043227152) (lf 103364831715482) (lf 103364831715482)) (node (lf 2105521) (lf 74770146476040) (lf 2105521) (lf 2105521)) (node (lf 68727060930605) (lf 8781343815899115896854) (lf 68727060930605) (lf 68727060930605)) (node (lf 3441009) (lf 9076870052035007725642) (lf 3441009) (lf 3441009))) (node (node (lf 26941055131661) (lf 9371927859933582409756) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028197523471) (lf 76973062012940) (lf 61028197523471) (lf 61028197523471)) (node (lf 136905775308983) (lf 84666959052826) (lf 136905775308983) (lf 136905775308983)) (lf 918823944382414872))) (node (node (node (lf 43432789811215) (lf 1135001675037114412) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424633258023) (lf 134149076582420) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748119) (lf 891790796242894862) (lf 119311441748119) (lf 119311441748119)) (node (lf 3440913) (lf 4563746854) (lf 3440913) (lf 3440913))) (node (node (lf 963857191877664914) (lf 1080973872671359048) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12684992669) (lf 141303753916524) (lf 12684992669) (lf 12684992669)) (node (lf 6376087583) (lf 134148203528212) (lf 6376087583) (lf 6376087583)) (node (lf 3506497) (lf 115454224400434) (lf 3506497) (lf 3506497))) (node (node (lf 105014032031887) (lf 7822131139562495524888) (lf 105014032031887) (lf 105014032031887)) (node (lf 47834058006599) (lf 9076689871766028861448) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507191861423) (lf 909809593067290646) (lf 132507191861423) (lf 132507191861423)) (lf 3219847)) (node (node (lf 26941189316623) (lf 8043618172535514284062) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071971074416623758) (lf 891789696731480076) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16712130745) (lf 84669643653146) (lf 16712130745) (lf 16712130745)) (lf 810737553593761820)))) (node (node (node (node (lf 1409359877) (lf 819744752982736926) (lf 1409359877) (lf 1409359877)) (node (lf 7583703087) (lf 7822230230848925761582) (lf 7583703087) (lf 7583703087)) (node (lf 16174948553) (lf 78068681179150) (lf 16174948553) (lf 16174948553)) (node (lf 14020102025498824769596) (lf 4563746852) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 82209907429036952849072140) (lf 819754099167117364) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 8657600548) (lf 8120639529) (lf 8120639529)) (node (lf 5973385241) (lf 8781541969884674048014) (lf 5973385241) (lf 5973385241)) (node (lf 3391773) (lf 1071965570347876390) (lf 3391773) (lf 3391773))) (node (node (lf 32437673631771) (lf 1144027565989544014) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292319) (lf 74770146295816) (lf 12819292319) (lf 12819292319)) (node (lf 140751985574048) (lf 130849266237460) (lf 140751985574048) (lf 140751985574048)) (node (lf 3195219) (lf 1108016358136594482) (lf 3195219) (lf 3195219))) (node (node (lf 3557105701) (lf 6862963500321660567580) (lf 3557105701) (lf 3557105701)) (node (lf 1663051) (lf 891789696731086860) (lf 1663051) (lf 1663051)) (node (lf 1990867) (lf 1098960780235522070) (lf 1990867) (lf 1990867)) (lf 783715955024183312))) (node (node (node (lf 40134926016521) (lf 783718705078321192) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686353) (lf 8043735281518988918842) (lf 16174686353) (lf 16174686353)) (node (lf 64327135158293) (lf 693632410356760590) (lf 64327135158293) (lf 64327135158293)) (node (lf 1056895) (lf 108856349327396) (lf 1056895) (lf 1056895))) (node (node (lf 7674638256168252833928) (lf 918834390481076278) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 33539064422427) (lf 141300532297770) (lf 33539064422427) (lf 33539064422427)) (node (lf 51133398278219) (lf 82466727706644) (lf 51133398278219) (lf 51133398278219)) (node (lf 3375401) (lf 4563812394) (lf 3375401) (lf 3375401))) (node (node (lf 981886983952621714) (lf 1117012565295038554) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564857) (lf 74769609555976) (lf 1564857) (lf 1564857)) (node (lf 16174882985) (lf 130849266565140) (lf 16174882985) (lf 16174882985)) (node (lf 3440993) (lf 1099009158747635780) (lf 3440993) (lf 3440993))) (node (node (lf 31338833174537) (lf 9150422815860589019164) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551661581) (lf 76969169682444) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117027414004367540) (lf 9076743922658138800150) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 734172511369134104))) (node (node (node (lf 86321394720901) (lf 810742501865848876) (lf 86321394720901) (lf 86321394720901)) (node (lf 12617973941) (lf 88520216379406) (lf 12617973941) (lf 12617973941)) (node (lf 47834326425623) (lf 1098956382188896270) (lf 47834326425623) (lf 47834326425623)) (node (lf 3318163) (lf 1098989367538040868) (lf 3318163) (lf 3318163))) (node (node (lf 30238650343447) (lf 981886984287633466) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094074909) (lf 1157540566243360838) (lf 4094074909) (lf 4094074909)) (node (lf 6241869901) (lf 111055640756244) (lf 6241869901) (lf 6241869901)) (node (lf 3391797) (lf 111057922768938) (lf 3391797) (lf 3391797))) (node (node (lf 17044242358287) (lf 7822122127965194256400) (lf 17044242358287) (lf 17044242358287)) (node (lf 1728707) (lf 74771354501128) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 82466727821334) (lf 1957999) (lf 1957999)) (node (lf 3211639) (lf 9076897078030818508882) (lf 3211639) (lf 3211639))) (node (node (lf 59926403964941) (lf 8043555122140730982430) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405666967755) (lf 76970377691148) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144050661371822262) (lf 84665751126042) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 963859940656201752))) (node (node (node (lf 1216014783430770703) (lf 837765199141748782) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 135802102669463) (lf 141297311383574) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164807) (lf 1098956382188945422) (lf 135804116164807) (lf 135804116164807)) (node (lf 3178773) (lf 135247849406502) (lf 3178773) (lf 3178773))) (node (node (lf 1253401) (lf 927853684363739212) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 630578717172793352) (lf 1564735) (lf 1564735)) (node (lf 8523604047) (lf 108856349114388) (lf 8523604047) (lf 8523604047)) (node (lf 3342661) (lf 135247849619506) (lf 3342661) (lf 3342661))) (node (node (lf 855771900802187414) (lf 8043618169236979400728) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 118211393167559) (lf 639588115316588556) (lf 118211393167559) (lf 118211393167559)) (node (lf 1144046262788374702) (lf 1098960780235423766) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3441021)) (node (node (lf 61026049810447) (lf 9371783745845017919518) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436465225) (lf 1071933684510654476) (lf 5436465225) (lf 5436465225)) (node (lf 9445854497302812229816) (lf 7453376403172240179226) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 900809546141335580)))) (node (node (node (node (lf 2483134469) (lf 918823944785068062) (lf 2483134469) (lf 2483134469)) (node (lf 3288670225) (lf 9298239972726016966702) (lf 3288670225) (lf 3288670225)) (node (lf 1728595) (lf 1098956382188765198) (lf 1728595) (lf 1728595)) (node (lf 140754468896956) (lf 7248101412) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 97316511015053) (lf 927840490224205876) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639129) (lf 10805411876) (lf 12416639129) (lf 12416639129)) (node (lf 14564384981) (lf 8781559984283183562766) (lf 14564384981) (lf 14564384981)) (node (lf 3359007) (lf 1071967769371164710) (lf 3359007) (lf 3359007))) (node (node (lf 1270064574955225115) (lf 1080980469741125716) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 17114325151) (lf 1098953083653881864) (lf 17114325151) (lf 17114325151)) (node (lf 1990851) (lf 945864778902454292) (lf 1990851) (lf 1990851)) (node (lf 3342675) (lf 1071965570347876420) (lf 3342675) (lf 3342675))) (node (node (lf 3557072901) (lf 8043564128240474112028) (lf 3557072901) (lf 3557072901)) (node (lf 181425459019851) (lf 1098955282677137420) (lf 181425459019851) (lf 181425459019851)) (node (lf 8121131061) (lf 945838390623371286) (lf 8121131061) (lf 8121131061)) (lf 837759150552727568))) (node (node (node (lf 110511187435657) (lf 900812295390167080) (lf 110511187435657) (lf 110511187435657)) (node (lf 168228903354419) (lf 9298140900131284402234) (lf 168228903354419) (lf 168228903354419)) (node (lf 134704738771155) (lf 7305604285601620901902) (lf 134704738771155) (lf 134704738771155)) (node (lf 2105599) (lf 130849266237476) (lf 2105599) (lf 2105599))) (node (node (lf 115459056910483) (lf 963877534855512118) (lf 115459056910483) (lf 115459056910483)) (node (lf 11584834534455804051498) (lf 141301337702450) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 52232909905947) (lf 1071939182068416532) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244331) (lf 135247849472042) (lf 3244331) (lf 3244331))) (node (node (lf 51129237069837) (lf 1135039058432458864) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548473) (lf 909801896485879816) (lf 1548473) (lf 1548473)) (node (lf 16107765928) (lf 1108016358136594452) (lf 16107765928) (lf 16107765928)) (node (lf 3539297) (lf 9076707920249398837318) (lf 3539297) (lf 3539297))) (node (node (lf 12416524425) (lf 7822338307344378200092) (lf 12416524425) (lf 12416524425)) (node (lf 114362968260748) (lf 945832893064970252) (lf 114362968260748) (lf 114362968260748)) (node (lf 69827109511255) (lf 9076897045045469675542) (lf 69827109511255) (lf 69827109511255)) (lf 878296495538143256))) (node (node (node (lf 112710479093893) (lf 918828892922937388) (lf 112710479093893) (lf 112710479093893)) (node (lf 16376103093) (lf 1098956383061966862) (lf 16376103093) (lf 16376103093)) (node (lf 65427317907479) (lf 891790796242862094) (lf 65427317907479) (lf 65427317907479)) (node (lf 3482023) (lf 1098993765584617508) (lf 3482023) (lf 3482023))) (node (node (lf 1252030385236410391) (lf 1135009371618508858) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8389107741) (lf 141300801044554) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 134148203511828) (lf 8389369941) (lf 8389369941)) (node (lf 3391803) (lf 1108000964973576234) (lf 3391803) (lf 3391803))) (node (node (lf 52228882915343) (lf 6420223621556246741008) (lf 52228882915343) (lf 52228882915343)) (node (lf 5704851525) (lf 891787497708224520) (lf 5704851525) (lf 5704851525)) (node (lf 69826438094895) (lf 945838390623109142) (lf 69826438094895) (lf 69826438094895)) (lf 3375481)) (node (node (lf 12617908397) (lf 6862999530218191224862) (lf 12617908397) (lf 12617908397)) (node (lf 131405666967695) (lf 76973062045708) (lf 131405666967695) (lf 131405666967695)) (node (lf 66528440393817) (lf 84669643440154) (lf 66528440393817) (lf 66528440393817)) (lf 1134996726496591896))) (node (node (node (lf 113811198828687) (lf 927848737299611694) (lf 113811198828687) (lf 113811198828687)) (node (lf 135252279746710) (lf 88521021095962) (lf 135252279746710) (lf 135252279746710)) (node (lf 1108004270019068102) (lf 909805195020877838) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3293463) (lf 7248166950) (lf 3293463) (lf 3293463))) (node (node (lf 84628054252200188107210772) (lf 981896879892283468) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341883) (lf 7305541231908302716936) (lf 8523341883) (lf 8523341883)) (node (lf 778329) (lf 134148203560980) (lf 778329) (lf 778329)) (node (lf 3342663) (lf 1098987168514752562) (lf 3342663) (lf 3342663))) (node (node (lf 270367) (lf 6862900449926877265948) (lf 270367) (lf 270367)) (node (lf 117661570228418) (lf 639588117464072204) (lf 117661570228418) (lf 117661570228418)) (node (lf 111225898279995991998988336) (lf 891795194289405974) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3359103)) (node (node (lf 91277957943850287122137102) (lf 8043744273325080887326) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965261) (lf 8781541968785162420236) (lf 7583965261) (lf 7583965261)) (node (lf 16980336827) (lf 9076870025646728658970) (lf 16980336827) (lf 16980336827)) (lf 954870333855924252))))) (node (node (node (node (node (lf 1204357) (lf 1116982328255512604) (lf 1204357) (lf 1204357)) (node (lf 130853696299150) (lf 7379481348182792060968) (lf 130853696299150) (lf 130853696299150)) (node (lf 14027448525) (lf 9076743917160580661260) (lf 14027448525) (lf 14027448525)) (node (lf 1144052859522465978) (lf 111055640772644) (lf 1144052859522465978) (lf 1144052859522465978))) (node (node (lf 113261375897743) (lf 981891932828155950) (lf 113261375897743) (lf 113261375897743)) (node (lf 3825655849) (lf 141297579819034) (lf 3825655849) (lf 3825655849)) (node (lf 1777753) (lf 891790796243107854) (lf 1777753) (lf 1777753)) (node (lf 3490073) (lf 115454224400422) (lf 3490073) (lf 3490073))) (node (node (lf 119309428007063) (lf 954876381639639118) (lf 119309428007063) (lf 119309428007063)) (node (lf 8523341871) (lf 5534662808028219293704) (lf 8523341871) (lf 8523341871)) (node (lf 729121) (lf 7248166932) (lf 729121) (lf 729121)) (node (lf 3195211) (lf 115455969345586) (lf 3195211) (lf 3195211))) (node (node (lf 1319069) (lf 7895918118056491204636) (lf 1319069) (lf 1319069)) (node (lf 14027399367) (lf 9076437672385918910476) (lf 14027399367) (lf 14027399367)) (node (lf 16174948529) (lf 1107967979624415254) (lf 16174948529) (lf 16174948529)) (lf 3506559))) (node (node (node (lf 9463472261) (lf 981874339568369694) (lf 9463472261) (lf 9463472261)) (node (lf 11879702673) (lf 7822257256844736544822) (lf 11879702673) (lf 11879702673)) (node (lf 120410953392339) (lf 675618012786769934) (lf 120410953392339) (lf 120410953392339)) (node (lf 14093889002892771967038) (lf 108856349179940) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 114908697043081) (lf 981883685752750132) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416524441) (lf 135250735710244) (lf 12416524441) (lf 12416524441)) (node (lf 16711885013) (lf 1107963581578444814) (lf 16711885013) (lf 16711885013)) (node (lf 3522847) (lf 1108000964973576230) (lf 3522847) (lf 3522847))) (node (node (lf 120407194837147) (lf 1080981569252753494) (lf 120407194837147) (lf 120407194837147)) (node (lf 516129) (lf 675614715459846152) (lf 516129) (lf 516129)) (node (lf 892997) (lf 111057922768916) (lf 892997) (lf 892997)) (node (lf 3359067) (lf 115455969345604) (lf 3359067) (lf 3359067))) (node (node (lf 161631833489447) (lf 8043600157037493141532) (lf 161631833489447) (lf 161631833489447)) (node (lf 1053962173398212802) (lf 9076473701182937939980) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104664576181) (lf 7453376400973216923670) (lf 139104664576181) (lf 139104664576181)) (lf 963859940119330832))) (node (node (node (lf 900812294652502148) (lf 963862690173468712) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 31339638579221) (lf 10805583892) (lf 31339638579221) (lf 31339638579221)) (node (lf 16376332501) (lf 78068144439310) (lf 16376332501) (lf 16376332501)) (node (lf 3195139) (lf 108858899480612) (lf 3195139) (lf 3195139))) (node (node (lf 46732801155093) (lf 1144014371850010678) (lf 46732801155093) (lf 46732801155093)) (node (lf 104466222637210) (lf 115454224400417) (lf 104466222637210) (lf 104466222637210)) (node (lf 12765570287955624935450) (lf 1098962979258581012) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3359023) (lf 130849266237482) (lf 3359023) (lf 3359023))) (node (node (lf 85837127663781805736230924) (lf 5829855753602429288464) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1515681) (lf 74771354402824) (lf 1515681) (lf 1515681)) (node (lf 7584194637) (lf 693636809342795798) (lf 7584194637) (lf 7584194637)) (node (lf 3342703) (lf 9076870049835984470086) (lf 3342703) (lf 3342703))) (node (node (lf 163831125229611) (lf 8855419025868775440412) (lf 163831125229611) (lf 163831125229611)) (node (lf 61028197556295) (lf 76969169698828) (lf 61028197556295) (lf 61028197556295)) (node (lf 1684415537855774774) (lf 84669643391002) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 837759151089598488))) (node (node (node (lf 918828892453707908) (lf 981879287706239020) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65424767508519) (lf 111061479538708) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215052822) (lf 1107963581577871374) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293455) (lf 1099009158747635748) (lf 3293455) (lf 3293455))) (node (node (lf 118209782161559) (lf 954873083104755784) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058221) (lf 1157560358258262098) (lf 12685058221) (lf 12685058221)) (node (lf 6376087639) (lf 115454224154644) (lf 6376087639) (lf 6376087639)) (node (lf 3408193) (lf 1108019656671526954) (lf 3408193) (lf 3408193))) (node (node (lf 86441664369572614550765582) (lf 6420178589958019465240) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5704818693) (lf 1098953083654275080) (lf 5704818693) (lf 5704818693)) (node (lf 132507192090799) (lf 82466727837718) (lf 132507192090799) (lf 132507192090799)) (lf 3506553)) (node (node (lf 1433647) (lf 7600896314765679738910) (lf 1433647) (lf 1433647)) (node (lf 1071971074416656582) (lf 76973062111244) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16712130805) (lf 891797393312874522) (lf 16712130805) (lf 16712130805)) (lf 774708756574732316)))) (node (node (node (node (lf 106663500726404) (lf 774708756708950046) (lf 106663500726404) (lf 106663500726404)) (node (lf 3288719405) (lf 9297969755648862617644) (lf 3288719405) (lf 3288719405)) (node (lf 14027432137) (lf 9076870017950147264524) (lf 14027432137) (lf 14027432137)) (node (lf 68727329366077) (lf 134148203528228) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 44531361898505) (lf 1135002774548742190) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825639449) (lf 8657453092) (lf 3825639449) (lf 3825639449)) (node (lf 5973401625) (lf 1098956382189158414) (lf 5973401625) (lf 5973401625)) (node (lf 3293467) (lf 135247849619494) (lf 3293467) (lf 3293467))) (node (node (lf 7969822190145161576584) (lf 1080977171206242382) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325087) (lf 74769206771720) (lf 12819325087) (lf 12819325087)) (node (lf 2105561) (lf 108856349327380) (lf 2105561) (lf 2105561)) (node (lf 3342667) (lf 134148204101682) (lf 3342667) (lf 3342667))) (node (node (lf 24741763391493) (lf 9297870667660967264284) (lf 24741763391493) (lf 24741763391493)) (node (lf 13490512009) (lf 76968632680460) (lf 13490512009) (lf 13490512009)) (node (lf 16443662547) (lf 945838390623223830) (lf 16443662547) (lf 16443662547)) (lf 734173610343907344))) (node (node (node (lf 40134925950981) (lf 1134996726899245086) (lf 40134925950981) (lf 40134925950981)) (node (lf 16174686381) (lf 9298276005921082507318) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 7748308128972945932302) (lf 1744981) (lf 1744981)) (node (lf 17114718399) (lf 130849266090020) (lf 17114718399) (lf 17114718399))) (node (node (lf 7674566190327676371080) (lf 1144013272338382900) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1531963) (lf 4563746849) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 82465788182548) (lf 16711884953) (lf 16711884953)) (node (lf 3260711) (lf 1099009158747635750) (lf 3260711) (lf 3260711))) (node (node (lf 981871590655615122) (lf 1144031964036055126) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 401441) (lf 9002686722688942260232) (lf 401441) (lf 401441)) (node (lf 565285) (lf 1071972167417741332) (lf 565285) (lf 565285)) (node (lf 3318163) (lf 130849266565188) (lf 3318163) (lf 3318163))) (node (node (lf 31338833174565) (lf 7896044218846057807900) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132458688525) (lf 693631315676971020) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104664330421) (lf 909809595349286934) (lf 139104664330421) (lf 139104664330421)) (lf 1116982327450206224))) (node (node (node (lf 42334217707533) (lf 1134999476013858856) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987412501) (lf 693632416597884942) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106488855) (lf 909805195020763150) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260675) (lf 945866977925742628) (lf 3260675) (lf 3260675))) (node (node (lf 10182981059645284720644) (lf 954865386523361338) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4094124061) (lf 134148203773985) (lf 4094124061) (lf 4094124061)) (node (lf 14698504347) (lf 3355738132) (lf 14698504347) (lf 14698504347)) (node (lf 3277107) (lf 108858899480618) (lf 3277107) (lf 3277107))) (node (node (lf 846764701413228684) (lf 7600743184681767469072) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9445588753034933305504) (lf 74771354435592) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 62129722466349) (lf 9076491721079005593622) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457393) (lf 1071972167417954386) (lf 3457393) (lf 3457393))) (node (node (lf 33538124898341) (lf 6862945487022662680606) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644900102929465358) (lf 1071933684510408716) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140204310421719) (lf 84669643407386) (lf 140204310421719) (lf 140204310421719)) (lf 927831143637172248))) (node (node (node (lf 43433863553039) (lf 1144008874291871788) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424633258007) (lf 82472029437974) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804250415303) (lf 909805195020812302) (lf 135804250415303) (lf 135804250415303)) (node (lf 3457297) (lf 108856349114406) (lf 3457297) (lf 3457297))) (node (node (lf 963870386017198226) (lf 1117002669690388552) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16980091053) (lf 1157560360539963508) (lf 16980091053) (lf 16980091053)) (node (lf 6376054863) (lf 135247849373716) (lf 6376054863) (lf 6376054863)) (node (lf 3522881) (lf 7248314418) (lf 3522881) (lf 3522881))) (node (node (lf 105014031999119) (lf 8043492068447412797464) (lf 105014031999119) (lf 105014031999119)) (node (lf 179225630408775) (lf 9076743914961557405704) (lf 179225630408775) (lf 179225630408775)) (node (lf 140203773485263) (lf 945838390623125526) (lf 140203773485263) (lf 140203773485263)) (lf 3375485)) (node (node (lf 34637770743847) (lf 8855274911780210950174) (lf 34637770743847) (lf 34637770743847)) (node (lf 1071970524325265550) (lf 909804095509397516) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16712114393) (lf 1071941381092048922) (lf 16712114393) (lf 16712114393)) (lf 819744752848519196)))) (node (node (node (node (lf 2483101701) (lf 837759151492251678) (lf 2483101701) (lf 2483101701)) (node (lf 3288703017) (lf 8855256906177794457646) (lf 3288703017) (lf 3288703017)) (node (lf 14027399313) (lf 78069889138702) (lf 14027399313) (lf 14027399313)) (node (lf 14020102025498287898684) (lf 108856349114404) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 82209907429036952849072136) (lf 837768497676632116) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639513) (lf 17247535140) (lf 8120639513) (lf 8120639513)) (node (lf 8120901705) (lf 9076689875064563744782) (lf 8120901705) (lf 8120901705)) (node (lf 3440925) (lf 1098987168514752550) (lf 3440925) (lf 3440925))) (node (node (lf 50029859676187) (lf 963886879429279828) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325175) (lf 74771354255368) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 134148203773972) (lf 1990891) (lf 1990891)) (node (lf 3227987) (lf 1108019656671526962) (lf 3227987) (lf 3227987))) (node (node (lf 29140078338053) (lf 8043555121041219354652) (lf 29140078338053) (lf 29140078338053)) (node (lf 50033081294923) (lf 909804095509004300) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007157) (lf 1107967979624480790) (lf 2007157) (lf 2007157)) (lf 878297594512916496))) (node (node (node (lf 40134926082057) (lf 810740302842593320) (lf 40134926082057) (lf 40134926082057)) (node (lf 8855234388183685070992) (lf 9371900854828492554298) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 64327135043605) (lf 693632410490978318) (lf 64327135043605) (lf 64327135043605)) (node (lf 1056893) (lf 111055641018404) (lf 1056893) (lf 1056893))) (node (node (lf 10403111059) (lf 927841589735833654) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115755) (lf 7248101409) (lf 34638576115755) (lf 34638576115755)) (node (lf 51133398278171) (lf 82467935666196) (lf 51133398278171) (lf 51133398278171)) (node (lf 3424553) (lf 108856349179946) (lf 3424553) (lf 3424553))) (node (node (lf 1286173) (lf 1135026963804553306) (lf 1286173) (lf 1286173)) (node (lf 1564849) (lf 74770146426888) (lf 1564849) (lf 1564849)) (node (lf 16711753897) (lf 134148204101652) (lf 16711753897) (lf 16711753897)) (node (lf 3473761) (lf 1108016358136594500) (lf 3473761) (lf 3473761))) (node (node (lf 10920724719606218145800) (lf 9297996768450533867548) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 114912724082829) (lf 76970377641996) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135041812513849524) (lf 1107967979624955926) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 734173610880778264))) (node (node (node (lf 95118293082253) (lf 819749701120606252) (lf 95118293082253) (lf 95118293082253)) (node (lf 134153036562613) (lf 1071934784021995534) (lf 134153036562613) (lf 134153036562613)) (node (lf 65426781003799) (lf 1107963581577854990) (lf 65426781003799) (lf 65426781003799)) (node (lf 3326211) (lf 1107996566926999588) (lf 3326211) (lf 3326211))) (node (node (lf 47830836387863) (lf 981891933633462330) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107765) (lf 141300532609094) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 115454224138260) (lf 8389369947) (lf 8389369947)) (node (lf 3359031) (lf 1107996566926999594) (lf 3359031) (lf 3359031))) (node (node (lf 34636696870935) (lf 8043483056850111528976) (lf 34636696870935) (lf 34636696870935)) (node (lf 46734412161093) (lf 891787497708077064) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826572574799) (lf 82467935780886) (lf 69826572574799) (lf 69826572574799)) (node (lf 3252619) (lf 1099009158747635820) (lf 3252619) (lf 3252619))) (node (node (lf 59926403915789) (lf 6715398556030482104350) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858300559) (lf 891789696731267084) (lf 114912858300559) (lf 114912858300559)) (node (lf 1117028513516011702) (lf 84666959085594) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 981874339165716504))) (node (node (node (lf 96217938927759) (lf 900815593925050414) (lf 96217938927759) (lf 96217938927759)) (node (lf 135802505322647) (lf 1098966829831716886) (lf 135802505322647) (lf 135802505322647)) (node (lf 118211661586583) (lf 1107963581577904142) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277077) (lf 4563812390) (lf 3277077) (lf 3277077))) (node (node (lf 13745439023113) (lf 954875282128011340) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341815) (lf 630578717441228808) (lf 4228341815) (lf 4228341815)) (node (lf 6375989279) (lf 115454224187412) (lf 6375989279) (lf 6375989279)) (node (lf 3211591) (lf 909835981346619442) (lf 3211591) (lf 3211591))) (node (node (lf 855771900802187406) (lf 6346391615862070296604) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 963883583378350274) (lf 639588115450806284) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1080995317913600174) (lf 1107967979624382486) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3473789)) (node (node (lf 61027123585063) (lf 8043681222930297585694) (lf 61027123585063) (lf 61027123585063)) (node (lf 7583965263) (lf 1098955282677530636) (lf 7583965263) (lf 7583965263)) (node (lf 17114833131) (lf 909811794372542490) (lf 17114833131) (lf 17114833131)) (lf 918823944650850332)))) (node (node (node (node (lf 4630618117) (lf 927831144039825438) (lf 4630618117) (lf 4630618117)) (node (lf 7583703081) (lf 9372026949020989390894) (lf 7583703081) (lf 7583703081)) (node (lf 50033618231379) (lf 5682272792713718054926) (lf 50033618231379) (lf 50033618231379)) (node (lf 2089087) (lf 130849266024484) (lf 2089087) (lf 2089087))) (node (node (lf 114908697059469) (lf 954862087988478004) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622839) (lf 17247862820) (lf 16711622839) (lf 16711622839)) (node (lf 14564384969) (lf 8781596013080202592270) (lf 14564384969) (lf 14564384969)) (node (lf 3408159) (lf 1107996566926999590) (lf 3408159) (lf 3408159))) (node (node (lf 1270064576834273307) (lf 1117009266760155220) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 9371806279240076607646) (lf 1107960283042840584) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1990819) (lf 108858899480596) (lf 1990819) (lf 1990819)) (node (lf 3375445) (lf 1107994367903711300) (lf 3375445) (lf 3375445))) (node (node (lf 10773132750418941878276) (lf 6862999529118679597084) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 120410416455883) (lf 1107962482066096140) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528305913909) (lf 82470620397590) (lf 66528305913909) (lf 66528305913909)) (lf 900809545336029200))) (node (node (node (lf 110512261243017) (lf 918826693899681832) (lf 110512261243017) (lf 110512261243017)) (node (lf 168229171789875) (lf 9371927876426256826426) (lf 168229171789875) (lf 168229171789875)) (node (lf 134154915848402) (lf 7453178238191565750286) (lf 134154915848402) (lf 134154915848402)) (node (lf 2105597) (lf 134148203773988) (lf 2105597) (lf 2105597))) (node (node (lf 29139004497941) (lf 981884785264377910) (lf 29139004497941) (lf 29139004497941)) (node (lf 11584834534455804051482) (lf 17247862834) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 52232909840411) (lf 1098960780235292692) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260715) (lf 108856349327402) (lf 3260715) (lf 3260715))) (node (node (lf 85835946946058649289785356) (lf 1144046257687216240) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548465) (lf 74774038741000) (lf 1548465) (lf 1548465)) (node (lf 16644636840) (lf 1108019656671526932) (lf 16644636840) (lf 16644636840)) (node (lf 3211631) (lf 9002956972751445442630) (lf 3211631) (lf 3211631))) (node (node (lf 101166882300040) (lf 8043699236229295472668) (lf 101166882300040) (lf 101166882300040)) (node (lf 13758972044) (lf 76973061996556) (lf 13758972044) (lf 13758972044)) (node (lf 69827109511223) (lf 84665214205978) (lf 69827109511223) (lf 69827109511223)) (lf 783715955561054232))) (node (node (node (lf 112711552966797) (lf 927836092177694764) (lf 112711552966797) (lf 112711552966797)) (node (lf 134153036562613) (lf 1107974028549603342) (lf 134153036562613) (lf 134153036562613)) (node (lf 65426780905495) (lf 909805195020779534) (lf 65426780905495) (lf 65426780905495)) (node (lf 3514795) (lf 1108000964973576228) (lf 3514795) (lf 3514795))) (node (node (lf 1252047979033067543) (lf 1144016570873266234) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685107381) (lf 1071967769371164705) (lf 12685107381) (lf 12685107381)) (node (lf 6241820701) (lf 135247849357332) (lf 6241820701) (lf 6241820701)) (node (lf 3506491) (lf 130849266565162) (lf 3506491) (lf 3506491))) (node (node (lf 52231030431771) (lf 8043618164838932889616) (lf 52231030431771) (lf 52231030431771)) (node (lf 46734143692805) (lf 909801896486141960) (lf 46734143692805) (lf 46734143692805)) (node (lf 1648386740367253550) (lf 82470620135446) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3408249)) (node (node (lf 11812577420) (lf 8043591150937750011934) (lf 11812577420) (lf 11812577420)) (node (lf 131405532717255) (lf 1071933684510441484) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528440393785) (lf 84666959151130) (lf 66528440393785) (lf 66528440393785)) (lf 1144003925751349272))) (node (node (node (lf 95668115996815) (lf 954858789453594670) (lf 95668115996815) (lf 95668115996815)) (node (lf 1107989974287310998) (lf 84671052677146) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 972895731106496662) (lf 78072573739022) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3326231) (lf 130849266090022) (lf 3326231) (lf 3326231))) (node (node (lf 84628054252200188107210760) (lf 1080976071694614604) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228309039) (lf 7453115184498247565320) (lf 4228309039) (lf 4228309039)) (node (lf 778321) (lf 135247849406484) (lf 778321) (lf 778321)) (node (lf 3375433) (lf 1107994367903711282) (lf 3375433) (lf 3375433))) (node (node (lf 270365) (lf 7379409283991684235292) (lf 270365) (lf 270365)) (node (lf 1646665) (lf 7305550241306580729868) (lf 1646665) (lf 1646665)) (node (lf 13577380161132323012656) (lf 909809593067323414) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3383707)) (node (node (lf 131403519221903) (lf 8855419026968287068190) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436448785) (lf 9076689873965052117004) (lf 5436448785) (lf 5436448785)) (node (lf 17114554555) (lf 2818883620) (lf 17114554555) (lf 17114554555)) (lf 963859940924637212))))) (node (node (node (node (node (lf 1335429) (lf 1134996726765027356) (lf 1335429) (lf 1335429)) (node (lf 1071961176731410574) (lf 8043618178033072422952) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027448521) (lf 1071933684510982156) (lf 14027448521) (lf 14027448521)) (node (lf 1135040162709586106) (lf 115454224154660) (lf 1135040162709586106) (lf 1135040162709586106))) (node (node (lf 1187857) (lf 1080959579020197934) (lf 1187857) (lf 1187857)) (node (lf 3825655833) (lf 10804838436) (lf 3825655833) (lf 3825655833)) (node (lf 5973401685) (lf 909805195021025294) (lf 5973401685) (lf 5973401685)) (node (lf 3522841) (lf 7248314406) (lf 3522841) (lf 3522841))) (node (node (lf 119309428007049) (lf 963883580894396494) (lf 119309428007049) (lf 119309428007049)) (node (lf 8523341855) (lf 639585916427550728) (lf 8523341855) (lf 8523341855)) (node (lf 663585) (lf 130849266090004) (lf 663585) (lf 663585)) (node (lf 3244363) (lf 1071972167417741362) (lf 3244363) (lf 3244363))) (node (node (lf 1319065) (lf 8043492070646436053020) (lf 1319065) (lf 1319065)) (node (lf 114912455614601) (lf 675616911396077580) (lf 114912455614601) (lf 114912455614601)) (node (lf 1153054011731607728) (lf 82467935895574) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3539327))) (node (node (node (lf 9396355205) (lf 981891931754414110) (lf 9396355205) (lf 9396355205)) (node (lf 16174686383) (lf 8043618185729653817398) (lf 16174686383) (lf 16174686383)) (node (lf 8929188018558074372242) (lf 675618013994729486) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 115457138711701987074490430) (lf 111055640870948) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 114910844559501) (lf 1080962877555081268) (lf 114910844559501) (lf 114910844559501)) (node (lf 16711622825) (lf 135248588226596) (lf 16711622825) (lf 16711622825)) (node (lf 14564368537) (lf 9003083042754686468110) (lf 14564368537) (lf 14564368537)) (node (lf 3309861) (lf 130849266565158) (lf 3309861) (lf 3309861))) (node (node (lf 120409073885339) (lf 1080981571400237142) (lf 120409073885339) (lf 120409073885339)) (node (lf 499769) (lf 7305586267904576503816) (lf 499769) (lf 499769)) (node (lf 892965) (lf 1071967769371164692) (lf 892965) (lf 892965)) (node (lf 3391835) (lf 1071972167417741380) (lf 3391835) (lf 3391835))) (node (node (lf 161631833538599) (lf 7527109337371195686940) (lf 161631833538599) (lf 161631833538599)) (node (lf 1679437) (lf 693631310845132812) (lf 1679437) (lf 1679437)) (node (lf 139104933028053) (lf 7748524306153106620438) (lf 139104933028053) (lf 139104933028053)) (lf 963877532305375248))) (node (node (node (lf 1155085) (lf 981877088682983464) (lf 1155085) (lf 1155085)) (node (lf 33538661834789) (lf 630578723279699976) (lf 33538661834789) (lf 33538661834789)) (node (lf 1761367) (lf 78068681310222) (lf 1761367) (lf 1761367)) (node (lf 3219847) (lf 1071965570347876388) (lf 3219847) (lf 3219847))) (node (node (lf 46731190509573) (lf 900822190994817082) (lf 46731190509573) (lf 46731190509573)) (node (lf 1548349) (lf 10805411908) (lf 1548349) (lf 1548349)) (node (lf 14698569931) (lf 1107970178647539732) (lf 14698569931) (lf 14698569931)) (node (lf 3457327) (lf 134148203773994) (lf 3457327) (lf 3457327))) (node (node (lf 103914386186381) (lf 6346364587667236257808) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105529) (lf 1098953083654029320) (lf 2105529) (lf 2105529)) (node (lf 7584194605) (lf 693636810550755350) (lf 7584194605) (lf 7584194605)) (node (lf 3375473) (lf 9076897071433748742214) (lf 3375473) (lf 3375473))) (node (node (lf 1417261) (lf 9150566931048665137180) (lf 1417261) (lf 1417261)) (node (lf 43435743043599) (lf 76970377658380) (lf 43435743043599) (lf 43435743043599)) (node (lf 140204444672215) (lf 1098962979258662938) (lf 140204444672215) (lf 140204444672215)) (lf 878304192119652376))) (node (node (node (lf 1171471) (lf 1080958479508570156) (lf 1171471) (lf 1171471)) (node (lf 34638307680295) (lf 115454224113684) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311441748167) (lf 78068681359374) (lf 119311441748167) (lf 119311441748167)) (node (lf 3375377) (lf 1108016358136594468) (lf 3375377) (lf 3375377))) (node (node (lf 118209782210711) (lf 963880282359513160) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058205) (lf 141303216980076) (lf 12685058205) (lf 12685058205)) (node (lf 6376087631) (lf 7248068628) (lf 6376087631) (lf 6376087631)) (node (lf 3440961) (lf 108856349327410) (lf 3440961) (lf 3440961))) (node (node (lf 87421577519247) (lf 6862900447727854010392) (lf 87421577519247) (lf 87421577519247)) (node (lf 11953868503918762827780) (lf 1107960283043233800) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 140203907735759) (lf 82467935797270) (lf 140203907735759) (lf 140203907735759)) (lf 3539321)) (node (node (lf 26941189349415) (lf 7822257243650597011486) (lf 26941189349415) (lf 26941189349415)) (node (lf 936862535504150670) (lf 1098955282677383180) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 136905775554777) (lf 909811792090791962) (lf 136905775554777) (lf 136905775554777)) (lf 783715955829489692)))) (node (node (node (node (lf 1089541) (lf 783715955963707422) (lf 1089541) (lf 1089541)) (node (lf 3288719401) (lf 8043618180232095678508) (lf 3288719401) (lf 3288719401)) (node (lf 16174948557) (lf 78067741655054) (lf 16174948557) (lf 16174948557)) (node (lf 14020102025498824900700) (lf 135247849373732) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 82208726765350394861289480) (lf 1135014320159031342) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8120639541) (lf 4563697697) (lf 8120639541) (lf 8120639541)) (node (lf 5973385289) (lf 7453376396575170412558) (lf 5973385289) (lf 5973385289)) (node (lf 3326235) (lf 945864778902454310) (lf 3326235) (lf 3326235))) (node (node (lf 972878685320454280) (lf 1117005968225271886) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325179) (lf 74769340989448) (lf 17114325179) (lf 17114325179)) (node (lf 1777825) (lf 115454224400404) (lf 1777825) (lf 1777825)) (node (lf 3359055) (lf 135247849947186) (lf 3359055) (lf 3359055))) (node (node (lf 3020234789) (lf 9371657643955939688476) (lf 3020234789) (lf 3020234789)) (node (lf 14027399305) (lf 76969169551372) (lf 14027399305) (lf 14027399305)) (node (lf 2023667) (lf 82470620250134) (lf 2023667) (lf 2023667)) (lf 756694357259911184))) (node (node (node (lf 22541666230281) (lf 1144003926154002462) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879653521) (lf 8043681238323460374586) (lf 11879653521) (lf 11879653521)) (node (lf 64327135158341) (lf 8781325797102559870990) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204310388927) (lf 134148203626532) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7674638256168252850316) (lf 837769597188259894) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33539064487979) (lf 8657600554) (lf 33539064487979) (lf 33539064487979)) (node (lf 9150562459341049888920) (lf 82465922400276) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3309863) (lf 1108016358136594470) (lf 3309863) (lf 3309863))) (node (node (lf 981886983952629915) (lf 1144031966183538774) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 96718788214909369626001440) (lf 693629113969360904) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16712081609) (lf 1098993765584617492) (lf 16712081609) (lf 16712081609)) (node (lf 3375457) (lf 134148204101700) (lf 3375457) (lf 3375457))) (node (node (lf 22542605918217) (lf 8043618171436002656284) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710733) (lf 9076491715581447454732) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135043461982863572) (lf 9076707893861119770646) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 1134996725959720976))) (node (node (node (lf 42333143932933) (lf 1144006675268616232) (lf 42333143932933) (lf 42333143932933)) (node (lf 64324987297813) (lf 78073982910478) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254295) (lf 78072573624334) (lf 65426915254295) (lf 65426915254295)) (node (lf 3285391) (lf 111057922768932) (lf 3285391) (lf 3285391))) (node (node (lf 10182981059645553156100) (lf 963872585778118714) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8389107771) (lf 141303619682372) (lf 8389107771) (lf 8389107771)) (node (lf 120410617757850) (lf 4563697684) (lf 120410617757850) (lf 120410617757850)) (node (lf 3309875) (lf 1098987168514752554) (lf 3309875) (lf 3309875))) (node (node (lf 103364831715468) (lf 5829873768000938803216) (lf 103364831715468) (lf 103364831715468)) (node (lf 1630403) (lf 1098953083654062088) (lf 1630403) (lf 1630403)) (node (lf 7315497005) (lf 82465922514966) (lf 7315497005) (lf 7315497005)) (node (lf 3482023) (lf 9003083080138081812562) (lf 3482023) (lf 3482023))) (node (node (lf 24741897609229) (lf 8043537107742221467678) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929432590) (lf 1107962482066243596) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140204310192311) (lf 1071941381091803162) (lf 140204310192311) (lf 140204310192311)) (lf 954852741401444376))) (node (node (node (lf 43433863667727) (lf 810743601377476654) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424633159703) (lf 88520752709654) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441649815) (lf 78072573673486) (lf 119311441649815) (lf 119311441649815)) (node (lf 3490065) (lf 111055640805414) (lf 3490065) (lf 3490065))) (node (node (lf 963870386419859607) (lf 1135017068199903304) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16980091037) (lf 630578715964833800) (lf 16980091037) (lf 16980091037)) (node (lf 8523604055) (lf 3355787284) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 130849266237490) (lf 3547567) (lf 3547567))) (node (node (lf 7010483411371519295630) (lf 6420223625954293252120) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 179226167279687) (lf 9003083039456151584776) (lf 179226167279687) (lf 179226167279687)) (node (lf 140203773255855) (lf 82470620151830) (lf 140203773255855) (lf 140203773255855)) (lf 3391869)) (node (node (lf 25841409253391) (lf 9150422816960100646942) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712209) (lf 945832893065232396) (lf 1712209) (lf 1712209)) (node (lf 16712114361) (lf 1098962979258925082) (lf 16712114361) (lf 16712114361)) (lf 837759151358033948)))) (node (node (node (node (lf 4630585349) (lf 878304192522305566) (lf 4630585349) (lf 4630585349)) (node (lf 3288702993) (lf 9371765740242601426990) (lf 3288702993) (lf 3288702993)) (node (lf 16174948497) (lf 945833992576466958) (lf 16174948497) (lf 16174948497)) (node (lf 114852675792886373586534460) (lf 111055640805412) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 82209907429036952849055752) (lf 900818892459933748) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639157) (lf 111055640756257) (lf 12416639157) (lf 12416639157)) (node (lf 5973286937) (lf 7748542316153569624078) (lf 5973286937) (lf 5973286937)) (node (lf 3473693) (lf 1107994367903711270) (lf 3473693) (lf 3473693))) (node (node (lf 50031738724379) (lf 963886881576763476) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819226783) (lf 74774038609928) (lf 12819226783) (lf 12819226783)) (node (lf 1925315) (lf 135247849619476) (lf 1925315) (lf 1925315)) (node (lf 3277139) (lf 945864778902454340) (lf 3277139) (lf 3277139))) (node (node (lf 3557138469) (lf 9297933718055750565916) (lf 3557138469) (lf 3557138469)) (node (lf 181424653697099) (lf 76973061865484) (lf 181424653697099) (lf 181424653697099)) (node (lf 68727597867093) (lf 891795194289618966) (lf 68727597867093) (lf 68727597867093)) (lf 810737552788455440))) (node (node (node (lf 84122371432581) (lf 819747502097350696) (lf 84122371432581) (lf 84122371432581)) (node (lf 32439284441139) (lf 8855419042361449857082) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400632852) (lf 693632410759413774) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1056889) (lf 115454224400420) (lf 1056889) (lf 1056889))) (node (node (lf 14161207443) (lf 954863187500105782) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 17247862826) (lf 34638576050203) (lf 34638576050203)) (node (lf 51133398212635) (lf 891795194289242132) (lf 51133398212635) (lf 51133398212635)) (node (lf 3522857) (lf 115454224252970) (lf 3522857) (lf 3522857))) (node (node (lf 15944730714125) (lf 1144034163059310682) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564833) (lf 74771354386440) (lf 1564833) (lf 1564833)) (node (lf 16644964552) (lf 135247849947156) (lf 16644964552) (lf 16644964552)) (node (lf 3490145) (lf 909835983628353606) (lf 3490145) (lf 3490145))) (node (node (lf 10920724719606218129416) (lf 9371783744745506291740) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13960323274) (lf 891789696731217932) (lf 13960323274) (lf 13960323274)) (node (lf 1135043461982617780) (lf 9003083047152732979222) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 756694357796782104))) (node (node (node (lf 112710479126669) (lf 837764099630121004) (lf 112710479126669) (lf 112710479126669)) (node (lf 134153036562613) (lf 1071934785297694734) (lf 134153036562613) (lf 134153036562613)) (node (lf 65427317907527) (lf 78068681326606) (lf 65427317907527) (lf 65427317907527)) (node (lf 3350935) (lf 115455969345572) (lf 3350935) (lf 3350935))) (node (node (lf 47832447000599) (lf 1080966176089964602) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094009373) (lf 1157560357452955718) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 7248052244) (lf 6241869853) (lf 6241869853)) (node (lf 3424567) (lf 1071972167417741354) (lf 3424567) (lf 3424567))) (node (node (lf 52228882915351) (lf 6862900443329807499280) (lf 52228882915351) (lf 52228882915351)) (node (lf 5167980613) (lf 1071931485487251464) (lf 5167980613) (lf 5167980613)) (node (lf 69826572574767) (lf 891795194289356822) (lf 69826572574767) (lf 69826572574767)) (node (lf 3277175) (lf 1108016358136594540) (lf 3277175) (lf 3277175))) (node (node (lf 90673421238059478307602444) (lf 6862972508620426952734) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 131405666967751) (lf 909804095509184524) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144050111280234678) (lf 891797393312661530) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 1080953530968047640))) (node (node (node (lf 113810124972175) (lf 918829992434565166) (lf 113810124972175) (lf 113810124972175)) (node (lf 104465954168982) (lf 1107967979624341526) (lf 104465954168982) (lf 104465954168982)) (node (lf 135804116164759) (lf 78069889384462) (lf 135804116164759) (lf 135804116164759)) (node (lf 3211543) (lf 108856349179942) (lf 3211543) (lf 3211543))) (node (node (lf 84626873552489231146975240) (lf 954875284275494988) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4228341807) (lf 630578717978099720) (lf 4228341807) (lf 4228341807)) (node (lf 8523603999) (lf 7248101396) (lf 8523603999) (lf 8523603999)) (node (lf 3260743) (lf 108858899480626) (lf 3260743) (lf 3260743))) (node (node (lf 855771900802154638) (lf 6420178592157042720796) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 113263121064130) (lf 639588115719241740) (lf 113263121064130) (lf 113263121064130)) (node (lf 1144045712696787118) (lf 82466727870486) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3506557)) (node (node (lf 61026049777679) (lf 8043708244528061857822) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465169) (lf 1107962482066489356) (lf 5436465169) (lf 5436465169)) (node (lf 17114833115) (lf 8781559990880253329434) (lf 17114833115) (lf 17114833115)) (lf 927831143905607708)))) (node (node (node (node (lf 2483200005) (lf 954852741804097566) (lf 2483200005) (lf 2483200005)) (node (lf 7583703057) (lf 8043618184630142189620) (lf 7583703057) (lf 7583703057)) (node (lf 185823237144659) (lf 675618011847245838) (lf 185823237144659) (lf 185823237144659)) (node (lf 14093889002893308969054) (lf 134148203560996) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 114908697059465) (lf 954870335466537012) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416622761) (lf 134148203511841) (lf 12416622761) (lf 12416622761)) (node (lf 16711885015) (lf 9002956941965119864846) (lf 16711885015) (lf 16711885015)) (node (lf 3440927) (lf 115455969345574) (lf 3440927) (lf 3440927))) (node (node (lf 1270064576834289691) (lf 1135023665269669972) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 516157) (lf 675614713312362504) (lf 516157) (lf 516157)) (node (lf 1597603) (lf 1098987168514752532) (lf 1597603) (lf 1597603)) (node (lf 3391829) (lf 945866977925742660) (lf 3391829) (lf 3391829))) (node (node (lf 30239724216359) (lf 8043591149838238384156) (lf 30239724216359) (lf 30239724216359)) (node (lf 981897982156300482) (lf 675616914483101708) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8389566517) (lf 1071939182068793366) (lf 8389566517) (lf 8389566517)) (lf 918823943845543952))) (node (node (node (lf 756688309946753156) (lf 927833893154439208) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 168229171806259) (lf 8043735291414593568844) (lf 168229171806259) (lf 168229171806259)) (node (lf 14497259730) (lf 8781343811501069385742) (lf 14497259730) (lf 14497259730)) (node (lf 2105593) (lf 135247849619492) (lf 2105593) (lf 2105593))) (node (node (lf 46731190542357) (lf 1080963977066709046) (lf 46731190542357) (lf 46731190542357)) (node (lf 11584834534455803985946) (lf 141303619682354) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 50033349713947) (lf 1107967979624251412) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309867) (lf 111055641018410) (lf 3309867) (lf 3309867))) (node (node (lf 85837127537679366701088780) (lf 1135043456478969976) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1548449) (lf 1071931485487136776) (lf 1548449) (lf 1548449)) (node (lf 1958123) (lf 693636808403271702) (lf 1958123) (lf 1958123)) (node (lf 3244399) (lf 9076743949046417866822) (lf 3244399) (lf 3244399))) (node (node (lf 32438747504683) (lf 9298077833243826683932) (lf 32438747504683) (lf 32438747504683)) (node (lf 13960323212) (lf 1071933684510392332) (lf 13960323212) (lf 13960323212)) (node (lf 66528440148023) (lf 84666959036442) (lf 66528440148023) (lf 66528440148023)) (lf 878297595049787416))) (node (node (node (lf 774704907479523460) (lf 954857689941966892) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1499191) (lf 10804822036) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 78072573640718) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3547567) (lf 130849266565156) (lf 3547567) (lf 3547567))) (node (node (lf 1252047979033116695) (lf 918844286085726280) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685107373) (lf 141301337915474) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 3355754516) (lf 8389369933) (lf 8389369933)) (node (lf 3522875) (lf 134148204101674) (lf 3522875) (lf 3522875))) (node (node (lf 86440483642843358226989070) (lf 5829873772398985314328) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4899512325) (lf 945830694041976840) (lf 4899512325) (lf 4899512325)) (node (lf 1648379043718479918) (lf 1071939182068531222) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3424633)) (node (node (lf 103365905588364) (lf 8043600158137004769310) (lf 103365905588364) (lf 103365905588364)) (node (lf 113813078204559) (lf 1107962482066276364) (lf 113813078204559) (lf 113813078204559)) (node (lf 113643749955258445950812216) (lf 891797393312727066) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 734173611149213724))) (node (node (node (lf 113260302041231) (lf 963865988708352046) (lf 113260302041231) (lf 113260302041231)) (node (lf 135252682399894) (lf 88521021358106) (lf 135252682399894) (lf 135252682399894)) (node (lf 1108004270019068054) (lf 1071934784022134798) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3375385) (lf 134148203626534) (lf 3375385) (lf 3375385))) (node (node (lf 84628054252200188107194376) (lf 1117004868713644108) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228309023) (lf 630578721870413832) (lf 4228309023) (lf 4228309023)) (node (lf 778273) (lf 4563812372) (lf 778273) (lf 778273)) (node (lf 3424585) (lf 111057922768946) (lf 3424585) (lf 3424585))) (node (node (lf 270361) (lf 7526983236581629083676) (lf 270361) (lf 270361)) (node (lf 40136939708425) (lf 639588120148426764) (lf 40136939708425) (lf 40136939708425)) (node (lf 13577380161132188794928) (lf 945838390623158294) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3408255)) (node (node (lf 131404458745999) (lf 9150566932148176764958) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583965257) (lf 909804097791148044) (lf 7583965257) (lf 7583965257)) (node (lf 1144052860059467994) (lf 3355754532) (lf 1144052860059467994) (lf 1144052860059467994)) (lf 981874339434151964))))) (node (node (node (node (node (lf 1335443) (lf 1144003926019784732) (lf 1335443) (lf 1335443)) (node (lf 130854635823246) (lf 6862999537914772619308) (lf 130854635823246) (lf 130854635823246)) (node (lf 16174948559) (lf 1098955282677858316) (lf 16174948559) (lf 16174948559)) (node (lf 1144047361964327098) (lf 7248068644) (lf 1144047361964327098) (lf 1144047361964327098))) (node (node (lf 9346855575561) (lf 1080971124630487086) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639543) (lf 10804871204) (lf 8120639543) (lf 8120639543)) (node (lf 5973401673) (lf 78072573886478) (lf 5973401673) (lf 5973401673)) (node (lf 3244315) (lf 130849266237478) (lf 3244315) (lf 3244315))) (node (node (lf 828750302635278472) (lf 963883583041880142) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819325111) (lf 639585916695986184) (lf 12819325111) (lf 12819325111)) (node (lf 106390194915959185433296928) (lf 134148203626516) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3260747) (lf 1098993765584617522) (lf 3260747) (lf 3260747))) (node (node (lf 1319057) (lf 8855148809891132719132) (lf 1319057) (lf 1319057)) (node (lf 14564270279) (lf 76968230027276) (lf 14564270279) (lf 14564270279)) (node (lf 16577896691) (lf 891795194289471510) (lf 16577896691) (lf 16577896691)) (lf 734170311808974864))) (node (node (node (lf 1122313) (lf 1080953531370700830) (lf 1122313) (lf 1122313)) (node (lf 11879686313) (lf 9150539923744552026166) (lf 11879686313) (lf 11879686313)) (node (lf 8929206032956583854226) (lf 7305586271203111387150) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 17114783983) (lf 115454224252964) (lf 17114783983) (lf 17114783983))) (node (node (lf 114910844559497) (lf 1116991674574110772) (lf 114910844559497) (lf 114910844559497)) (node (lf 16711622809) (lf 130849265991713) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 9076870019049658892302) (lf 16711885001) (lf 16711885001)) (node (lf 3211559) (lf 134148204101670) (lf 3211559) (lf 3211559))) (node (node (lf 120409073901723) (lf 1117010366271782998) (lf 120409073901723) (lf 120409073901723)) (node (lf 499761) (lf 7453160220494521352200) (lf 499761) (lf 499761)) (node (lf 958533) (lf 1107996566926999572) (lf 958533) (lf 958533)) (node (lf 3440987) (lf 1098993765584617540) (lf 3440987) (lf 3440987))) (node (node (lf 1384489) (lf 7600896313666168111132) (lf 1384489) (lf 1384489)) (node (lf 59928551710789) (lf 693631311247785996) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104933028021) (lf 9002902903167637831702) (lf 139104933028021) (lf 139104933028021)) (lf 981874338628845584))) (node (node (node (lf 24740957921293) (lf 1080956280485314600) (lf 24740957921293) (lf 24740957921293)) (node (lf 29140480991253) (lf 76974471151628) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106587207) (lf 78069889269774) (lf 48934106587207) (lf 48934106587207)) (node (lf 3227907) (lf 1098987168514752548) (lf 3227907) (lf 3227907))) (node (node (lf 46732801187861) (lf 918836589504331834) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124085) (lf 17247862852) (lf 4094124085) (lf 4094124085)) (node (lf 120410684874907) (lf 2550431764) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195187) (lf 135247849619498) (lf 3195187) (lf 3195187))) (node (node (lf 87971467575436) (lf 6420151563962208682000) (lf 87971467575436) (lf 87971467575436)) (node (lf 1450145) (lf 1107960283042988040) (lf 1450145) (lf 1450145)) (node (lf 68727060930637) (lf 693636813235109910) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408241) (lf 1071967769371443274) (lf 3408241) (lf 3408241))) (node (node (lf 26941055131685) (lf 9298140883638609985564) (lf 26941055131685) (lf 26941055131685)) (node (lf 61028197556239) (lf 909804095509151756) (lf 61028197556239) (lf 61028197556239)) (node (lf 140204444672183) (lf 84665751093274) (lf 140204444672183) (lf 140204444672183)) (lf 900809545872900120))) (node (node (node (lf 25840603766799) (lf 1116987276527599660) (lf 25840603766799) (lf 25840603766799)) (node (lf 30239992635415) (lf 134148203487252) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415315) (lf 78069889318926) (lf 135804250415315) (lf 135804250415315)) (node (lf 3408145) (lf 1108019656671526948) (lf 3408145) (lf 3408145))) (node (node (lf 819742003801809042) (lf 981894680869027912) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16980091061) (lf 141303619682412) (lf 16980091061) (lf 16980091061)) (node (lf 8523604059) (lf 130849265991700) (lf 8523604059) (lf 8523604059)) (node (lf 3473729) (lf 111055641018418) (lf 3473729) (lf 3473729))) (node (node (lf 105014032031895) (lf 7600770210677578252312) (lf 105014032031895) (lf 105014032031895)) (node (lf 1630279) (lf 891787500258377736) (lf 1630279) (lf 1630279)) (node (lf 140203907735727) (lf 891795194289373206) (lf 140203907735727) (lf 140203907735727)) (lf 3187075)) (node (node (lf 26941189349391) (lf 7896044219945569435678) (lf 26941189349391) (lf 26941189349391)) (node (lf 1071971074416656526) (lf 1107962482066341900) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16712130777) (lf 945840589646626842) (lf 16712130777) (lf 16712130777)) (lf 878297595318222876)))) (node (node (node (node (lf 872488965) (lf 810737553727979550) (lf 872488965) (lf 872488965)) (node (lf 3288719377) (lf 9298113870836938735660) (lf 3288719377) (lf 3288719377)) (node (lf 14027432081) (lf 78068144308238) (lf 14027432081) (lf 14027432081)) (node (lf 14020102025498824900668) (lf 3355787300) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 82209907356971112272592904) (lf 1144009973803499566) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825541145) (lf 10805084196) (lf 3825541145) (lf 3825541145)) (node (lf 8120901717) (lf 891790798793261070) (lf 8120901717) (lf 8120901717)) (node (lf 3375389) (lf 108858899480614) (lf 3375389) (lf 3375389))) (node (node (lf 1269787) (lf 1135020366734786638) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 74769609424904) (lf 12819292335) (lf 12819292335)) (node (lf 1712289) (lf 7248314388) (lf 1712289) (lf 1712289)) (node (lf 3457359) (lf 1099009158747635762) (lf 3457359) (lf 3457359))) (node (node (lf 29139809902597) (lf 8043537106642709839900) (lf 29139809902597) (lf 29139809902597)) (node (lf 14564270217) (lf 76970377510924) (lf 14564270217) (lf 14564270217)) (node (lf 16577880275) (lf 1071939182068645910) (lf 16577880275) (lf 16577880275)) (lf 774708755769425936))) (node (node (node (lf 40133852274697) (lf 774711505823563816) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174686377) (lf 8043708259921224646714) (lf 16174686377) (lf 16174686377)) (node (lf 46734814781461) (lf 9076473702282449567758) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153061708850118846) (lf 135247849472036) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 7674638256168252850312) (lf 900819991971561526) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 33539064487963) (lf 17247535146) (lf 33539064487963) (lf 33539064487963)) (node (lf 1794139) (lf 82466190835732) (lf 1794139) (lf 1794139)) (node (lf 3326247) (lf 1108019656671526950) (lf 3326247) (lf 3326247))) (node (node (lf 981886983818403986) (lf 1080983768276009050) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564861) (lf 74769341120520) (lf 1564861) (lf 1564861)) (node (lf 16712081577) (lf 1108000964973576212) (lf 16712081577) (lf 16712081577)) (node (lf 3408225) (lf 135247849947204) (lf 3408225) (lf 3408225))) (node (node (lf 26940786663433) (lf 8855274910680699322396) (lf 26940786663433) (lf 26940786663433)) (node (lf 59929625468997) (lf 76968632811532) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135043461982863540) (lf 9002956946363166375958) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 1144003925214478352))) (node (node (node (lf 42334217805837) (lf 783720904101576748) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568025198314593337380) (lf 78073983025166) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426781003847) (lf 1071934784022020110) (lf 65426781003847) (lf 65426781003847)) (node (lf 3293443) (lf 1071967769371164708) (lf 3293443) (lf 3293443))) (node (node (lf 1237015) (lf 963877535123947578) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 141303753916484) (lf 4094074925) (lf 4094074925)) (node (lf 6241869909) (lf 108856349065236) (lf 6241869909) (lf 6241869909)) (node (lf 3326259) (lf 1107994367903711274) (lf 3326259) (lf 3326259))) (node (node (lf 1302559) (lf 6862891436130552741904) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 1107960283043020808) (lf 1663171) (lf 1663171)) (node (lf 68726792233005) (lf 82466190950422) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506545) (lf 9076870056433054236754) (lf 3506545) (lf 3506545))) (node (node (lf 59926403964965) (lf 6862963501421172195358) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912858300615) (lf 76969169731596) (lf 114912858300615) (lf 114912858300615)) (node (lf 1144050661371822294) (lf 1107970178647638042) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 954870333587488792))) (node (node (node (lf 1216014783430656015) (lf 819750800632234030) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 93696104730989123407855638) (lf 88520753250326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 1071934784022069262) (lf 135804250415255) (lf 135804250415255)) (node (lf 3522833) (lf 7248101414) (lf 3522833) (lf 3522833))) (node (node (lf 963870386419851410) (lf 1144024267454660680) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9298010295745849426076) (lf 630578717038575624) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6376054815) (lf 4563746836) (lf 6376054815) (lf 6376054815)) (node (lf 3293509) (lf 134148203774002) (lf 3293509) (lf 3293509))) (node (node (lf 720663361889681550) (lf 7600842268271616311320) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 179226167328839) (lf 5682236762817187397644) (lf 179226167328839) (lf 179226167328839)) (node (lf 1144046262788374734) (lf 1071939182068547606) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3416479)) (node (node (lf 61026049810471) (lf 9297996769550045495326) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436465229) (lf 76973062258700) (lf 5436465229) (lf 5436465229)) (node (lf 16711884985) (lf 1107970178647883802) (lf 16711884985) (lf 16711884985)) (lf 878304192388087836)))) (node (node (node (node (lf 1409392645) (lf 900809546275553310) (lf 1409392645) (lf 1409392645)) (node (lf 7583703085) (lf 8043618181331607306286) (lf 7583703085) (lf 7583703085)) (node (lf 8855378520966094717072) (lf 1071934784021889038) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16980549821) (lf 115454224187428) (lf 16980549821) (lf 16980549821))) (node (node (lf 79724190736521) (lf 918833290969448500) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639145) (lf 111059332055076) (lf 12416639145) (lf 12416639145)) (node (lf 8120901657) (lf 909805197302775822) (lf 8120901657) (lf 8120901657)) (node (lf 3490077) (lf 111057922768934) (lf 3490077) (lf 3490077))) (node (node (lf 50031738740763) (lf 981901277938794580) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325167) (lf 1071931485487005704) (lf 17114325167) (lf 17114325167)) (node (lf 1925283) (lf 909835981346619412) (lf 1925283) (lf 1925283)) (node (lf 3293523) (lf 108858899480644) (lf 3293523) (lf 3293523))) (node (node (lf 3020201989) (lf 6862972507520915324956) (lf 3020201989) (lf 3020201989)) (node (lf 181425459003467) (lf 1071933684510261260) (lf 181425459003467) (lf 181425459003467)) (node (lf 68727597867061) (lf 909809593067536406) (lf 68727597867061) (lf 68727597867061)) (lf 819744752043212816))) (node (node (node (lf 92919001391241) (lf 837761900606865448) (lf 92919001391241) (lf 92919001391241)) (node (lf 1378133375436881971) (lf 9150566947541339553850) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 102762974726248130400518164) (lf 693632412504244238) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1056881) (lf 7248314404) (lf 1056881) (lf 1056881))) (node (node (lf 14161240211) (lf 963870386754863158) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 141300532297778) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909905995) (lf 945838390622994452) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195179) (lf 130849266090026) (lf 3195179) (lf 3195179))) (node (node (lf 51129237069845) (lf 1117024659922944112) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105535) (lf 891787497707962376) (lf 2105535) (lf 2105535)) (node (lf 16644964520) (lf 1099009158747635732) (lf 16644964520) (lf 16644964520)) (node (lf 3514795) (lf 9002920943954426413126) (lf 3514795) (lf 3514795))) (node (node (lf 11879653513) (lf 8043681221830785957916) (lf 11879653513) (lf 11879653513)) (node (lf 114362968260748) (lf 909804095509135372) (lf 114362968260748) (lf 114362968260748)) (node (lf 2023543) (lf 9076870023447705403414) (lf 2023543) (lf 2023543)) (lf 774708756306296856))) (node (node (node (lf 112711552868493) (lf 900814494413422636) (lf 112711552868493) (lf 112711552868493)) (node (lf 16376070325) (lf 1098966829294845966) (lf 16376070325) (lf 16376070325)) (node (lf 52232641372183) (lf 78069889286158) (lf 52232641372183) (lf 52232641372183)) (node (lf 3449251) (lf 1071972167417741348) (lf 3449251) (lf 3449251))) (node (node (lf 47832447049751) (lf 1116994973108994106) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107757) (lf 945866983227408458) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 130849265975316) (lf 6241820749) (lf 6241820749)) (node (lf 3359035) (lf 1098993765584617514) (lf 3359035) (lf 3359035))) (node (node (lf 34636696870927) (lf 8043492064049366286352) (lf 34636696870927) (lf 34636696870927)) (node (lf 42336097181701) (lf 1098953083654127624) (lf 42336097181701) (lf 42336097181701)) (node (lf 62129856700463) (lf 909809593067274262) (lf 62129856700463) (lf 62129856700463)) (lf 3309943)) (node (node (lf 103365905588364) (lf 8043564129339985739806) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912858267791) (lf 945832893065019404) (lf 114912858267791) (lf 114912858267791)) (node (lf 2039929) (lf 945840589646413850) (lf 2039929) (lf 2039929)) (lf 1116982327987077144))) (node (node (node (lf 113811198713999) (lf 927837191689322542) (lf 113811198713999) (lf 113811198713999)) (node (lf 135252682408119) (lf 1107967980363235350) (lf 135252682408119) (lf 135252682408119)) (node (lf 135804116066455) (lf 891790796242960398) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277079) (lf 111055640870950) (lf 3277079) (lf 3277079))) (node (node (lf 84628054144109948558278664) (lf 963882481382768716) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 4228341791) (lf 630578719186059272) (lf 4228341791) (lf 4228341791)) (node (lf 778333) (lf 130849266024468) (lf 778333) (lf 778333)) (node (lf 3293511) (lf 1071965570347876402) (lf 3293511) (lf 3293511))) (node (node (lf 1318945) (lf 6641539521041959993372) (lf 1318945) (lf 1318945)) (node (lf 117661167575234) (lf 639588116256112652) (lf 117661167575234) (lf 117661167575234)) (node (lf 1974385) (lf 82467935830038) (lf 1974385) (lf 1974385)) (lf 3539325)) (node (node (lf 91277957943850287122169870) (lf 8043735266125826129950) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436448841) (lf 891789699281633292) (lf 5436448841) (lf 5436448841)) (node (lf 17114833083) (lf 1071941381092376602) (lf 17114833083) (lf 17114833083)) (lf 954852741669879836)))) (node (node (node (node (lf 4630683653) (lf 963859941058854942) (lf 4630683653) (lf 4630683653)) (node (lf 11879702701) (lf 9297996781644673400884) (lf 11879702701) (lf 11879702701)) (node (lf 185823505580115) (lf 675618011981463566) (lf 185823505580115) (lf 185823505580115)) (node (lf 14093889002893308969022) (lf 135247849406500) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 114910844559503) (lf 963869287243235380) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416622745) (lf 134149076582436) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 9076743918260092289038) (lf 14564384921) (lf 14564384921)) (node (lf 3473695) (lf 1071972167417741350) (lf 3473695) (lf 3473695))) (node (node (lf 87421711769747) (lf 1144030864524427348) (lf 87421711769747) (lf 87421711769747)) (node (lf 516153) (lf 675614713446580232) (lf 516153) (lf 516153)) (node (lf 133056612024482) (lf 1107994367903711252) (lf 133056612024482) (lf 133056612024482)) (node (lf 3359063) (lf 111057922768964) (lf 3359063) (lf 3359063))) (node (node (lf 1324087980348211239) (lf 6863008536317934354460) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1053955576194228418) (lf 7305586270103599759372) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 68727329169461) (lf 1098960780235669526) (lf 68727329169461) (lf 68727329169461)) (lf 927831143100301328))) (node (node (node (lf 900803498022609028) (lf 954855490918711336) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1482805) (lf 9298113888429124780108) (lf 1482805) (lf 1482805)) (node (lf 134154915848402) (lf 9002704740385986658318) (lf 134154915848402) (lf 134154915848402)) (node (lf 2105585) (lf 909835981346619428) (lf 2105585) (lf 2105585))) (node (node (lf 29138736029701) (lf 1116992774085738550) (lf 29138736029701) (lf 29138736029701)) (node (lf 12685107355) (lf 135247849472033) (lf 12685107355) (lf 12685107355)) (node (lf 12765570287955625001034) (lf 84664811470868) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326251) (lf 115454224400426) (lf 3326251) (lf 3326251))) (node (node (lf 85837127663781805736280084) (lf 1144050655733727352) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105533) (lf 1098953083654012936) (lf 2105533) (lf 2105533)) (node (lf 16040943819) (lf 693636808537489430) (lf 16040943819) (lf 16040943819)) (node (lf 3285391) (lf 1071965570348187718) (lf 3285391) (lf 3285391))) (node (node (lf 163830319906859) (lf 8043735265026314502172) (lf 163830319906859) (lf 163830319906859)) (node (lf 1695823) (lf 1098955282677268492) (lf 1695823) (lf 1695823)) (node (lf 69826975031351) (lf 909811792090529818) (lf 69826975031351) (lf 69826975031351)) (lf 810737553325326360))) (node (node (node (lf 918820095555379332) (lf 954870334929666092) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 31339772796967) (lf 17247272980) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 1071934784022036494) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211535) (lf 134148204101668) (lf 3211535) (lf 3211535))) (node (node (lf 100615985504407) (lf 918844288233209928) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685107357) (lf 1098993765584617505) (lf 12685107357) (lf 12685107357)) (node (lf 6241755165) (lf 4563714068) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 135247849947178) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614550798358) (lf 6862891440528599253016) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 5704884293) (lf 74774039003144) (lf 5704884293) (lf 5704884293)) (node (lf 1648386740299874350) (lf 1098960780235407382) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3449251)) (node (node (lf 12617883788) (lf 7379535385880762466334) (lf 12617883788) (lf 12617883788)) (node (lf 131405532717199) (lf 76970377756684) (lf 131405532717199) (lf 131405532717199)) (node (lf 13872528070710259286072) (lf 1098962979258777626) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 878288799225069596))) (node (node (node (lf 113261375783055) (lf 963877534318641198) (lf 113261375783055) (lf 113261375783055)) (node (lf 1515577) (lf 891797397272313882) (lf 1515577) (lf 1515577)) (node (lf 1108004270018969750) (lf 1098956382189010958) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3408153) (lf 135247849472038) (lf 3408153) (lf 3408153))) (node (node (lf 101715094462601) (lf 1135019267223158860) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523341879) (lf 8781280757807751200776) (lf 8523341879) (lf 8523341879)) (node (lf 761945) (lf 108856349179924) (lf 761945) (lf 761945)) (node (lf 3457353) (lf 1071967769371164722) (lf 3457353) (lf 3457353))) (node (node (lf 270353) (lf 7600770212876601507868) (lf 270353) (lf 270353)) (node (lf 12101460473106039095304) (lf 8781289767206029213708) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16175194321) (lf 82470620184598) (lf 16175194321) (lf 16175194321)) (lf 3441023)) (node (node (lf 104465417232526) (lf 9298140884738121613342) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436416017) (lf 8781559983183671934988) (lf 5436416017) (lf 5436416017)) (node (lf 1144052860059467962) (lf 4563714084) (lf 1144052860059467962) (lf 1144052860059467962)) (lf 981891931620196380))))))
set_option maxRecDepth 524288 in
private def p33608 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8742008090940313847ea89c90c2927c60be8293092e03e47eb85e093931dd434bc7370d2d26d62c3851e8dc71db4371498d93e227244da8117131927c650089f1022628ea7f3c34d0a3d197632e86a2956f2adc2be4a01822a04445004fe582f603f4348813e9f870b6427086111f8617727f1c17d09c202ec7ea4fcf82fa3f3a7f0c0b300153f7e19680fb0dca1a063af86809fbb1b941964fb19f620cb27edc17d01fa0254340875f0cd11b4e3bd86d29fb33e440a04fd78ec61a0e39b86829fab0b640a14fc58b2e3f127e9c6990e5919ae340875f0e61196632c866a8e5319743944fd18e8a1a663bd86989f9f03f434881429f9b1da43a84fcb883a3df411c4ab18a0e178432b873095372ac454d4ac78cba19ba558c52b158d1b0655886c08d231a443b7867e8e9719643a54fc98ec21bfe3a686fe8e931bf43af87488d6b197435a4fc7843a10042be4fc585a618527e1c75b0edb1dbc3b646ef8e561bba7e0c65d0d0909ee2c8827a9f7f10847dec0010e2a1cfc3254fbb82ca04aa389c6b90e2509ee31d86390bfa132413d4fb984ce0cfa7dbc47306f13ed605b800a9f6718e4288499585f60a04196499193220b3416489949323264416b89b29f63195c3724faf85ca05260c181488ebb141c3ae87308e6b141c39a84369f57141c7d586209f5b141c5608fab8ef21cb27d4c35108f53e9e196875d0dc93e960c182df060e0d2a7cccf990999258e035806912c53e8e2c4851e9f431bcc1b64f9f894210fa5e1c26b04da2f0a52fc39b0769297652f8a5d069525be1cd83e492cf259c033896e9f3b1b8c1964f9b844207fa7ccc59108493e367c6832c9f2f0d0419881fe9f2b099c6754f938b1a173a7b8c65d0e7119d67b886748ebb177c32bc6570eb93e4628386910ede1cba7b9cf730275016e0c1805b02951cd6397871d8ede1c7232dc65b0e6a141a7c7c32d15823e3637087798ef61de27c5c39b09993e263b486748da31dbc36846878ea61a1a7c2c58d0a3d3e0e17182529f030cbc19981d89eeb0b8c113834a820f0614083416d830205b27b9c697065a196c3744f678022005466f4aeb860e0b0a285c50b0ce91aee39f86ba821706140854ae9872e0d161a2871295cb01c43548ae38ea6198236bc77b0dad2b5629e851e95a3178c2e94acf8c4e17521bcc34d06f1192633086490d5206821b9c34d06e5189631884f10c492b06318862495771dbc3484ab98c6e15ec55bc32d0e961d343734ab18ede1d1a38fc77b0e3d2a063a2870d8ef61c32513c58d0ba5284e35586778e7e19da37bca2706d51afe39586f68d5f07b40e146558caa1afa328c6bd0c9f0004328864e8d4f0e6450981c28c8b195435743378d5e0dbc32a86f884f709ec29e863f0c7a18ec31c83370b1a17f42ff8ae50ade173c2e884af055613341df844504ba0f6c353823d1efe1b1c56886450de60dba353cab90e0a2ada32fc7690cbd0cfe56081a4866f09ec29e863f0c7215bc19b827b0a7a18ec31c833f0d4e0b0c3014a278dee1cac35646a7877e2aec13d863f0c7a12bc51384c507b61a9c5588ae3159e19143798a80959f18f431d8711083e10ac567842d15d616242d64ab18a7a18fc31e863904d215c40f181a50d5a194437b8a819ece0daa353c63f0c7a2b54540826915622af436386450a6e1a9c7c44ab1856e2ac2513c33704f614f431d8639067e289c2664add8e060e6255dc27b0a7a2aea515c64d06dd289e2c88f808ecf113c382c36f08421936379850b8ed21c421a2c7530e0909ee31d863904f6193430185fd0b1216342c887670a1610ec19b834504ee0aac56e8a2b15d218f431c8abd04d21b3432887170a42289c5634abd84d208f2513c42d083a289c2dc8a288c9b193413d8abb9ee616243b3cabd0a422aea338c7670ce13db6134844f1efd2b9e3958716959b1cfc38a464d9eea3e0c2c4858d15ba1934515cae70a462b32326cf85066e0d1413b84af0c7e18f4515864d0d563db27c4c1a703453e1e0f781be945718f431d86cb0e2a08e4515841e9f0b09a45758ae98a422ba27c1c27b1ee718ec31c8f729f030b0c2ff4f7f884208f47bec7170e561b327bdc1f503493dd613d863b0c7216447b9cf730bfd3dc63b486c695cb18f431c8345066e173c2e8847504e92b4e09a8017019928ae2cd859f14552b0635386450d8e08f255ac2390d8e191435381a2955f092411d4a838e7e1b2a538c397143300043828a158ea6191a509c6bd0e131cac3844349874e0e5a13dc63b0c72144c2a08f730c022b0426684af066e0d2410085150a2628645418ab515ca07bc13d83990e12194435e8f71056e2aea13dc63f0c720d1419b83bf07862b4c7ba837915d211cc538827b04da284c2a98a14943328645574f7987863dde1cc8ac986de3da43814aaf8a462aba50ccac1066e0d241008a190a462b227bac63d0c7211c42e74f6b856e08f256cc09700fd286625781ef14321914353863f0c7a3dac0d04a198d6e1c0c0df83970c7e18ec2a5854f14312b0656c852315813dce19f833705853dc655a8f5b15c93dbe291852515253db60d18f6b834e14da7b4c7690de51ae63a986b895c33d8c0e14add95c2148456e4f6786f614d27b2c1ef1eb63d8e0d28f618d6e3d7e3b486a69ebb0f0c1b74f5b83de070a7acc1ef03493d5e1fe821b0af5) (ReplayFast.packedGroup 6 0x3882810c6a106591d5e29e852500521afc0de81e30eae41b44b1c5231c411d5e29280290d7e07b40f185230a9a354c6238e3115d240c235fc1ed088a113c837907080531494014826d20ca09b422980cf0a7a10642db81e303da148c2908c471c76162483a8e310b861adc38881c10556258c3ab86bf0cf2408406e9079877e41de0a78082a0eb41bc839c3e10ceb0dd424d847c805314940148675037e1adc7af81a50a461d461348e208ceb113c2a881ed03d607942918d53188e19d47104715895e0e6233aca8d152209a43a882ad05560adc38a8dbd095e404a014c5250a7a00a483981bf0d6e1af47e68ae70a46148471d85891c4209a433a8750a0e741c40f681e30a46354c62383e1201e36f471082691ee940c68188dbc80531114838837706f241bc1c583bf03da148c0df8b350d6e1af432f8f5f00de0684014864ea0e3148c718506f86f20f843aac523188d1aae0d286cb0d5a1aac1558ae70eaa258a836c269047a1b1c2e1cf691f9a170c1b7506b8cae1dfa834c6a10db5419e0f681a4a0cb3d8c0df506387261082830c70f0e5d417e24e85f0a0bb1494700505b8a4a41662918dfea0af00840098b42a0ab0764435505383da06fa828c0970081413e801903a95930f145648394a09b0db4825c64d083941260798011208f036c33b864aa08b193c3668238a087194c3858394a0830044329503f82ca01ea81ec74b0af5400e15f9002a077162429e86070c0a18ac30b834aa01b08e4061841ca00b103c057500385820d2a7ffc2ed02993fe63ad876d0c213fce215823f0b613fb658e80151aa5170e1df85c30c3615d27f5c3991fd311141df83789f8f12f41ba8377077e11141cc834513e12ba625e8ae913e13f1617586189f8710c41258fca9f43078c0df4f75856e1d427b9c65b0f0519d6155896281933e8432140c18192030411c867501b53dc625e82b7073208f4367870a940315d4257900c93e312f421049678af21d2c39749638b86108430d84af0c0d1dee0bd8f728edf0ffc802475f8c663f0a3a6c17d1fd91cfe0bd8a008e7312447f4473792c6259a380c4910e011cce31a89f08e6318cc7f9472b8c6a3f12376c29d1ee91b7e14b82748bc318d42f045df8c6a177a0a0c17b028104fe0bd813e827705ec09d413d82f604f20a1c17b0285188631886208c4718c4311461d8c62187230fc6310c3d02360bf808c811f05fc04745dd8c6a1772307c6330c1d02560bf8094812305fc048457d8c6e15f207ec17d01f903de0be80f681f305f407c40f582fa03d207dc17d01f5184631986108c1b18cc30646138c66184a2bcc6370af11b7637686dc8d431cdc35046538dbe194a367c6df0d9d1a3636f868c8cf71b7c33d468b8e561a2a33cc72b0cf11c3e3a6870e8d8b1d3436247218ebe1c8237ec75f0df91b563af86d48e4b1dbc39246d98ede1b62391c77b0e451a2639f86888ce71cfc33945078e72141a397c7330a0d1cb639885068dd31cbc28346e78e5a141a196c6e906591906373832c8003190400046538ca60002321c6430001057e0bc815e82c305e40b0415d82f20572049c17f0125058e0bc81629eaf061c8014a3b830e3fe23b4c1851fd51ca60bf8a3a8c7f1354394463d8c6e3f1a31dc29d1f0502c60c380b08157061c05540a9830e02a2057c187015d02b60c380ac828f060c0a3414b8306052a1cfc34f073d05d60c0817482e306040b845858c7e1612212c351084918e631b8f5686ef0d341bb4375869a0dd2213c351084d10a61a8842887470d3c1d1410d830a0432084c18502110e761a7839c87430d3c1d046198c761862317c6390c5d17c631e85f082df06040b74173830205ca372c1871ffd016e174805a8d670cb4372875f0d651d4611e86bb03811bae19685071ee21baa370c32d05761b5c37047178dc20cb238ac4210e221c5438b87690e7e1cac3a887070d9a170c2e08399047213c4311828d1f1940e619686ed0dd51b2e11e81c30d771aec365503782ca01f281ac3e106f140ce04b8060a02702cc809503187c2403a817c09700f540b61cc8e6b868a1082103c1f503e239aa101c2030666081a815c58b0a3d1b0e3bd86c2a053164428f464b8c960002813c08700dd40960118fe0a0470974222900a8cc71cac331502188b60dba323c64700011d5639f87548ea73da435b46f78dee069239ec7530e79407e50c8398a03b0efc808501b834a406632786aca02f00040e186b90c8d4056059816501dd404e0b28130a0230dbc379c0010de61da43214fa18ed23e82807c16501051cee3b4873aa01b0efc1cc500b866e0692804c44506dd401e034806b13ad28560a8866180e2000450a86608e0305ec05e828f01f91a163808684a00b00bc10a80471fb516862d0851ea00708a405650018aba0e5438487409fff105411880ae92df100c4b74ffd881614422bdc6370af53fee0c280e102e93fe620980ac9fef18ec15085a70be105360c1814c9feb08a40ee4ff385b2184a7e9c49b080a14424cac52d0a5e0102371c5071fa6058a30ac2d30c66082c2a789950dc61852394c17b0596045409f46a38e521a8a7f8c17b05aa011c0a146158c6613642cf86149fdf09241268cfe9fdb0a4c24b866b8a0e19ac07c4feb893e0422337c66f0e031bb43804fe9817a136c7e74fd58e9e19b639b866c9477)) (q (ReplayFast.packedGroup 6 0x45a6204916883bf0e2c1ba41db83b60cec0ef5191878a40428c7c043007a126c209834aa31b08b4110807ea31708841128536a3130874200857aa30f14642d685b105ce0a7412c5185862a159c317518386a20d341a783e50a1211e28c0c351069a45fe24d8478a2fb019c1808162a2f70d341a7840507c945e614985dca2ef0c2c0b95175894212641bb517386261734317517187ba0e7a8b7c45108393bfe209853898f331e477f83c707923bca77fceff078a3bda8b6c31902e545ae2cb8d9098f331f463b83c318f145a61118077015943c618b90f0a2cf180430385890c3145961ba915706f1458e87c86108d1b1a34385516188060f9a8afc037021945762629080a2b710548acc2310b09455e24d8fd2a2ab0b7c0928148a2a70c440728174a2a3089c16e82588e0b1144382467b81ba0dbc33d86f8a29f12641a5514d8c4e173a8a5c4c5074145261d38394a1eb099c87a5147812e008c819805f228b0ba40a451438ade01dc2b851418b924252899c5492265436629e8fa28a0713fc280850305f2436289fc0b508ea163c212513d8176122c07c513b85e60a047ce513989c2013c2a781411392184a89bc0df021144d614685970bb944ce10b8578a26312ac153810ca25f126c25480eaa25b12ac08445638ac61612895c585225314f4893cfa30c31449623b83788d231a4407c45a38b462b52845c06300be08a4057504f9b1610b46c24a9b9536422a35fca9b0d7d40ee54d904ea0072a6c81d4ffd9536400a7e9ca9b1ff93e9654d8fd28ddb2a6c376451195363e921a5ca9b0a21096654d834a84af096419c8256a247008c080910ea24312bc1df83a2a23f044c4d9511da14208f2879d0f30af5446e1a6800aa23307440df51179096211c2a4882e9f5713d41828faaa22b0c1431140d9a0fa19dc06c4f6f840201ea54dcf6f153527463bc8622939f02dc264812a92e725cc4e88115139d444e21184cca223145c28d85fd024e17fa887c097007d44360a087292217196434a51098af63f54049510784ce08e251cca390222271a819c023206519be337837ea20b131c1d046638cc601c2881c1d900b9182e30586ea9fb305ec16a804f1fb144060af865d0a0d43fe134900aa0c7418c1ca50fd83ea068287dc88f0aa6221287cc76d0dd143de31e8fd50e5143d680c81a2a1e71d2c3c050f18ada18ba877c31502e543b601d82a3021943ae2c884c9016e109a379c6f306d543a61bd8538a1cf0c3c872c29904ed438e2eb85c0a1c30f0c1ca50df83de2ba286ec3c30a852ba615b8ae8a1b70f1c0f88542a1b3184486bc76d1f3943560de823aa1a707b419f50d186160b0a867c4c9016e4202866c26b0479432e1368c22a1930b6c1614fb586a23ed2863c4c90c0d43161e68a810af5430e2c485ab0c0943061348238a17f0ed402f50bd8ca206fa85dc3ad074e2f7a85cc24b208942de2168ce8a16b0a7c859c4a5021142c61158584a15f160429b50ad8cae1782855c14f01b942a630584d30dd5429e227836ca14b148c74350899f1a188a836c26d209109ee2b9823100fd00a6292827b0052148c71883c30a8607bc6ff4a1994321bcc8445063a0da1c2a2a6c445209100a6014852504f6148c6ff81ef0a860efc7db837506f2354c1c5844504da418c59a4545856e1b2a2a1c5450a8615342ae81bf0caa1d0a844c3c31eba42241cc46bf88e63edc1bb84050d7d428e00a86468d7f1afc1bb50a19506192a84fd09f002a0044666509f966a007c585509d8c0e17f484dc2e10c3142660118042a12f0b9c30c5095853617c282dd08d00bd2af61ea875187060dd22e1c6bb047509ee292827b20b6148c0148e390a4614f4718859106a2147c3a88e2104d2170c25784c9072e36f42a68f748b87388413480070a7a16442db8427210212642228ccd0b861b1c55e82390c86424c15580bf1b7a04c423f80e501c21f023a8c59106a214f428f87030e0e2a0c84a84450ea2170a84ac0072102132471090931b7900a62918525005109f645b827984fa0cc413c5093856e2af2848c01f1995423e25a86ea8b873d7c2e181a4a11b0ba40ec45c383c6170a13dc52320b614940148e390a7a09ec547908b06ea0ddc1ea84650a21422e1c186be805300a471a5089895e111484050878a7214d415285f08dff0e0437f872ea10b001c28f5083803a337a840c591085141fe04c805ca0fb0044325507b9ed23d7283ac40d0b0941c629a8f63880e1612549c345083d1ade1a283988cc7198c35e455b9f7a1072014c02920b6149483781ef0ab61adc2918545077e0f1c6238751078638c41ba838b166a3d8c0e182ab1526354c1369063a092333235bc1ef088a113c2918e3106f20efc2a2455ba0b600a4292906f03de156c2a68543037e1adc35e873b15ce418c2ae455b83de15342a181bf0ab61ada837c5231c71400611182008a8b0e54800870b0a8a41b632a81be8c070a4c37546018c06144c3005031a0821c2a2adcf5f0e7606942df855a9cd707c40df47578026193a355c26d034900a682d80290a4a14f43ab85230a4238ec2c486aa95d309a43654a9395d236f480984af1cd60e5a355ce2104d21aaa3abc525088a113c2918a8f152638c41bb8379080a1afe1c38510805300a4292853d083216dc0f181ed037a1afc3ab80cf0a46311c83a8e3120da) (ReplayFast.packedGroup 6 0x4dc51c82d909c215440c2897103c228dc24b8293063e061c4ad817702aa263427a86230f061e1432d903907ea083c5178569142d055628783470b0a061c4ad818113d205dc31d8565142e28bc10784f307ea1baa0a9c4f5222904e67fc85e0826f0cf48944135830a09544b881e1146e125c149831f030626b40c3895b030227a40bb833d068e04d451c8619027204dc16a81d9141904e646888d3030227a40c183050c12263209bc15308020874375832d026e04e433686830e52054407c4153843a054a09ac21d092e0a4c16c813502a7056c0ac8155065a19b434191c8826b0b642708401043a125c14986eb0a0e055c0a98ac70e5204d43a641e1863e095446888d3030a25c40c189ad030e256c0c089e90a1a0d0c0bb833d0ac607841478285051628145128a1d0a5e267451a898d080213d427c86190be214cc51c85b7145a138424a8faa89f306144b88183135a06044f481770b2616a42d38a311472136c2489162863f095446888d3030227a40c1833d0c6218cc4c68a390be6449a0f0c2550ffa158c18f818512e2060c4d6818712b606044f48177067a0d1c1968f9d0cda1a0c27f876d145a1404502802d0e0228c427c8619147214b42708731146a10042a48095141a01140f0450184aa1ff42b1831f0a011ff646888d3030227a40c1830505fa26344ce8a248ac7060c12a89ad030227a419e82d105b228744db8a388a0306144b88183135a061c4ad8177065a13fc2998a2c89ff1a0c336849512a513e62c985a514721384308431f830e256c10c821d140a14bc51a4255830e06040bb818312c2095408882cb104a255c411831f09f2140427f84910916125424b89f713f227cc4fe85630da626343fe87ff2072086410e89cd0a6227ea3ffc181051e14cc4e647fd8a1a0d0c0c087850eee18842db85f10b2616944c746d38a1a0d0c19a85c50cd346e42f845638302208c412818305e60be44ee899d13190c7e0c082550222208c0c38957104a0b2c4b0834302ee060c19e831f139a00b410c828f0ac6263436989fb0c6e10043fe82f313ba26744fe87ff1fb6025405d866913b6195c2f0859304b51ffe0c08183067a0d1c022804703c225ca3fec28f043200b419687fd0cda1ffa369c1870302255c0bb850f068e16142b2863b13ea02044eb83f5200e0bd452091c48ac725841478187030204444ab8219005a0b2c0bb850f068e18c417c87fd20720cb409a87850cda025427d84010c4627ec2a88584863f060412a81111046061c4ab882512c205dc0c1833d0da6158c18f828505260a2c4ee89fd13b614bc4fd8401133a26344d185b70b9227e427686210f06196c4b589b78b4e18624d1c18102222094411899d0a1a3fdc300499d8a1a0cd42e391b92129158e12a81110302060c2b182f505e60be44eb89dd131a26668e3862706860cd413b49938c12186231dc50f068e159c2c2456384aa04440c3818112ae0cf428783470c76083c10e89d713f6158c2c2856722cd18ee12a81110da6061c0c08957059625840bb8fdd065a1a04336895313e618ec29989fc931f18444ff463b84aa04440c08961030e255c0bb86d305963f74340832d0cda254c4f9853113f640e43bb8765067a18ec30c89858b26178231dc255059604440c0818312d627fc39886110b2e15242c989db0c7625ca4a9c02f07fe03f607e87ff826a0252369c1810c6e18d44fd852f13f909564b08187030205dc0c1833d130a254c17b8255138e186436985a70b4a26744df82c70516030c2488a430ffa263c29789c3043a3f7434080fd005e14cc4db47fd805a08648cc80fc8da7060c12a89c712c2271414984970306271431a833d0c32164c0c0898505ee061c4a987ff0ffa05dc287834721b217842c287651386087481c82c903b2264a304c3350be626d48dc42558302060c4c282f7030e254c4b0850f0c120b3436989c50c02095410a820f043a264c4cc89c30ace42c212ac497052618cc0c1834302ee0cf481c87650bc2164c2cb825513391b4e30486010c1214341a183350da618bc2f8853d0b121812369c2cd0c6606040c1898505ee061c4a9896102ee143c1a381850b6e171c2e289a301da034414286270b0a270c536821d056e1c5c369826ea39b1cb488fc72108bd27b60c3818112aa08744f549b18302060c4f68113136125960c08183223d257e0c08183030a257c0898964a39705dc3ae51c98e5204d407c496b822213844ff49618302060c0c2896b022225823aec6350526125c3ae51c7868e0cd410051c58126470e32c8640a3830344142902102c5447e88f89eea37f46fc66c842f1c7546fe2168431199946f60f8855c95432afc1248aa0a377048c0a551b9a1b218ba8dbc0e502e142660569099015d46d61bb840506f146ce1718250a3630bac10f81d68cc7198c0e151af8742100c1d151ad83b621627ddc0031f75144e2898428a13b150484e51ab88061644840914f084d46a6217841ea34f14fc1d151a58046002a8d1c6270add440e002818703060cf41a39102a34311441338fc2a33f11441338f7ea33b0dec8cdc1a70a752b160c3818107ba01f2547ca8f0a4a2b1253ec13f02be1a643474a7994f229f28ccc6811fb9465e27a830502c1297619e8343068e0cd42958a5ca32b0b643084a798a5629e254cc52b0a462a628c9c5e30a75))) (q (q (ReplayFast.packedGroup 6 0x262c4c086190be616820aac33d02aa18643008183026a020408b8181022a0cf430c898b059a134c09b8187129a03f44c384010c6e05dc1a381590dd21db4309854903b225ca0acc18303021f7c0c2895d0fba122c24b89830da626220aac137030604d40408117030e060408a894d01fa261c200821d0c6e1f7c0c2895d0fba05dc2c981551316134c16686110eea196c248848b092e26044c189890b521b4c4bb898d0516140a0aac593026e060c09a8081022e061c0c08115129a03f44c384010c6e06144ae817702aa169c2d5898913020a4c24b84cf1561055619e8137030604d40408117030e060408a894d01fa261c10e8637030a25740bb850f068e0cd44bb82c7051605544c6916705f2150419690390cda1e14311855512ea08140328729008a0ee40ee897d009625ca0aac183030216243ef87dd0be6147a09bc1350102045c0c18181022a1f7c3ee833509c6139c25d84b909ca260c4c6897f04aa060c09a8081022a045c0c087df0fba0cf409b82cd058e262c4bb85a30c3104de0408135022e04540c0818309ce2634272897f0ada25d417a8551030a25743ef87dd09c6260c36989890526061c4a680fd130e100410e8177157103f609a8081022a045c0c081830a1e0d1c2c280fd09ce13944c6856512fd03f609a8081022e04540aa80fd0302060c3ef87dd0a1e0d1c2c2813713160b3426986330a1a0d0c0bb865b0eea18442c98159131217c4313860082b3164c0c081830a1a1654221898082ab06040c2818312ba125424b897b0a5a262207ec081030204d408b811503061f7c3ee850f068e161409b898b059a18cc2a88187129a06144ae817709f60fd41ff897f12f6056c2b4852d131a25d44c482f9041e0a4c8444081826a061c0c0817703060cf4287834712be020440a897912aa204c12d815513620a4c07e84fb08020fd44f589e30b0a056c2b4912b0aa226344ea89650606083c16c908881fb04d44af81551362125c149825b0302060c040897909aa061c4aa81770a1e0d1c0ac898d09ce196c2838783158e3f040f085850aa2188c190895301fa277c01685311395078609a895f02aa26c424b81770302060c040897909aa096c0ac898d09ce196c3a787630526061c4aa89eb0bc2148431e4159826a257c0aa89b10302060c040897909aa05dc19a815903c218bc2db875c83c3096c09a895f02aa26c424b8181030602044bc84d502ee05642838ac7030e25541b889e3063e18ec4ea820f00d60784048431f830202042a8825b026a257c0aa89b1092e060c4bc84d502ee056432d874f063d0dc62a8825b026a257c0aa89b1092e06040c1808112f213540bb81590cb61d3c0ad831f93d627b42bd40fd9f822b1c07e42558c5e172c12a85410a3d095628783e308e22b5a0acc081030204d427289e302b627b427189e712be05544d884970526204c0c38955030625e440a833d0a1e0cd40ac862f0b6e172c2ef876309fe277c1b883e30a8226d430c860482b302040c0813512be05544d884970526060c4bc84d51026205409b896505b204e42c9859702b227620adc50f068e15942c2415584b606040408813102a04d40c1815b04aa055427184e713ce1b4c4c6425b83020204409881503060cf43188633131a264c4f74255830202044098183102a04d44af848b092a279c4ef86d3131a078429689ed030227ac0ad818712aa0d1c19a8533139600b404a866d0e9e15ec2a88555040227520f0c181030e25540c189790a1e011402483bd13c1056e0c0818712aa10041ff89eb0a5a277a0aac1350302060c040897909aa061c4aa895f02ee196c37485070eea2aec38e8ac71f8205544f5852f0a5a272c4ef8219051e254a0aac1350302060c040897909aa257c19e850f02aa164c30c89650e62151c4f0815913b23f8c02283bc82b30d0c19e825a82ab06040c18979067a46544f786190b4a279405e8a5d086d020609a895f030e06040bb8183067a044c274894f010226343188155135e10040ac861922ce164c2a0815b136216942d389a91336133c24880c30dd2298c38e84bd0869056e0c1813502260554274818101022634318833d02b218642c991670a82257c1498497030e060c4a789af080205dc28785e10ec6196c26883b513490566040860082af43cc31141558306020409a81130fde1fb428783470b0a04dc300408182aa061c0c181350226253c3f787ed09d214341a1818102ee143c1a38157135e161431d85650ac204dc4cb89a7010205644b2820f00ce0fd452886330c4e436452d85f114ae26c42ec85db0c15055e0c1813502261fbc3f6850d06860cd40ad81571362189c33441578aa2061c0c18113129e100410e863709d2257c0bb849702ae060c3f787ed09a604dc4d9415b826a044c0c18155066a18bc2db815b1362078426989b30be605620f0c13512be061c0c18113129e100427491ca82b70cd431781870306044c4a78401043a18dc3f787ed09d2257c0c08177067a06144ce86d3133e03b44d580d1050a29bc24585e30c3229cc854896482b3060c3f787ed067a134c26789b31352168430c41578cb61d3c2bd4155830604d40898181060a0c0417e898d132e26644cf41358302060c12a89e9026a28d40aa83050602263431d8a1682ab060c12a89ad030227a446988d10a1e0d1c09a8a350b0a) (ReplayFast.packedGroup 6 0x386289ec5230a56381a89dc5230a563972851c26703de406a72ac52b1c952a4e2958e5492d712f4549896a9fef099c88e4687a146192c7df868715063fda0e1c1f103853fae3298fbf0e163faa892c52b0a4633521a2c52b0689348e38f8462868b0d14672c5231ca90d166e5834519c933d625e901e868b44941df8009000e44ac3ae913b0a46348c768834519e9348e29182b71a460d147264d239a4634c425e86a783de1a9a89dc0b3224f148c6e14dcb8a46356a6b6c5231ad933962918009000e44ac6e58e9d1d2e33946b691270689372e2918d6d0166372a860c6cf218143b613590eca27310f4894513782a2425684a864a9eeb073c7ba4fe382a23f8c325512d8bc605dc29d822f1ec5425633b80dc958b11dc84a4ac188a6269c86645cb8b0e44a2286cac102c60d1e32e8784866b0f6c29f896706f2147c19a83470a1a2b140ff847d0b9615d2895c5411f0944a62f185b0a24f0efc89251218bc6173a88ac43d0b61443e1f081dea2170f740ef510784da068a87fc30d0c5d270e2a089c292cf14fc4b350ed9a96099c6e750298a8240a27b2c2b704ce3d927adc267203519463288f5aa153092c7235095a2da1752848c267208941e60fa8070a0a7092c11c4fc98bbe3f241bf466382a20adc331504b839e06fa804c43319e528560f88a148d1b0f5c1a54397872e1a3408e4a2f945e08f27d0c1c51f41401e25e87190e163fac4f84345897a0e641a291a8a00b132c1d049fb8c9e27ea801c1cf03e242f27fbc11d01ae08f27f1c68902393f7e1c58fc69fb30adc7ad4fab958a3eaa7e0c2671ef53ef60e789f29f5745c41ee9164869312f41a44fa7899a181a7cec3c5203d3df618581709eef00646f3c01d171d35161e28f769a7b351405b80b51a7935166e080b31ab131fe71a80b51aa530ee6a980b31b7930e605b80b31b31306e65980b51a1930466bb80b51d7d2b5e6f380b51a892b4e0f190788d77073c35d46c38c3217fa35dc2b713e61aec55741f98d8607e2567c4b91fae03ea563ccab016a334a55bc0b719a52ac672a80b51ab529e638590e094e7008400d8bb694df296c5d94a5180362942536c1d10381298e1df900894bb189c3034a5b8032005c6664a57849a3c2a4fbc9f70ba9294600f8b86863f093418f464d93aa19348b749fd8c9e0adc4fe4a43975e006c7084a31885e28c2520c42f085a34ca51ccfc10eed28de1238b98946b09241238cf8946310b467c4a2f823a1a2c3664a2d8942129438e4a2b9c42007467e4a259a26007471d4a1d8042424250bc021003e331a506c021003e3362502c4cb074527fe14a825093fb1af40e049fb8d7a414a4fccf7d084127de30d855e93eb025c02e49f3856e07024f7d01122423efa4afc6f90e32257a4f6c2cb0e7127ae237863a93d33da485349e786fa0daa4f2c4510191234e25e88d293c707644e245a18b4201024e5c9cb00792786111825893bf004c00e8b1293bb11441b749db83de42f24ecc451145645ba4ebc31502e12756228836c939b113c1b749cb820e04242548040938f126421e49c5829201724e1c99b06960f3c1cf49b388060ed24d8c22b046201824d7c05d200a018a4d6c2e303b126ae24c844293530b6c12949a79efa10724d2c38d0081268e18b85d0933f0ed4031499d860e09624cdc3b3069526661be836c932f4514030499385be05224c7d1af06952636284844293170c542ba498989ba196a4c3cc3b187a0f0c61c49839846308415b8c1a93030f0c64b497f862a05d24becc7d049232924bdc223015d25ce4b98c19048e31fa4bcc46512ef0e1c1bb49758c322bac2ff49738492093460849718c4e17424b5c4bd072d142e28580da92cf0f6c8b2839e92cb0e1c236837692c30924883495f86de44842104669898a19a48d583a292bb0e2c1bb495b897a29c24abc47706ed255615b90a1155d254e1ed81de929f10b42178c18929b11442ad48d39f7a107a0c1c17d030520960be91c086e305f41b8434382fe0d0a0c2c17f030903f60be80fc8fff129422147fd82f23eaa3f7c4df1fb1140e17985028fbf0b1c89d40818102400a3b7c4950edd1cfe16c873e8ac708742b14501842214023aec53d1f091d36145913c8e630b5c89c471d8046443a25cc4970971061e20081868e0313848ca46df8a7a468a36ec49722f11b4e14c91368cd315048a5463d8b1a2b3a31dc58d2299182e27087308c130c3c36f4603862246da300c31902e9176e24e91408bb30a9c89645a7895243b22d1c4af088a10a22d0c2a3021115ee199834104e9158e20080911faa061a2b0c21f03fd143e108857a8a070b1c14086408a03155c2bd44ff844213e618781fe89770d0419d825089730a4c2ef44378d0203ea1b8c49705263f7a1a1c21d08022ada19ec4bd1f7d0c7e56986710001096e36e877684ab163c238842883c30f7c8d34187843a15e20c2c21d0802259a0c1c4970c0506061a783b4825b442c04a40818302060c096808114f105de2f1853482b7178c29b415985161ce20aad04b06dd04de22790fe826b078c03d40fd8526125c7d34081830e06040c181350102045c08a894d01fa261c10e8401026e05542a88159131a0be40ab415982aa154409b8183026a020408b8187030204544a680fd130e100431b87df0fba05dc19e815923121d3c32d84d3099e)) (q (ReplayFast.packedGroup 6 0x44a2895c5bd1ac144a61448716a21701d40b75103846202b2866c30f044a0962065c0f30022032a828c10d01cd3f067e085aca05310142038534a04f152447d5009881a102c29a41038202040c7f9c53b1fc714d411781ba9f830b9c1284fb9862209da4ffc5af0ba60b944ff4f6b852a0a6c2d74e6f9cde14946fd4ee385b60942769c5a90a753ade2958e689d3f0a74150853a9d27225444c8369113d39c676181f51cd12a1e0f681f11d3d2926442884f0a92222a378c42d20111a1e0f681f51d6d0cfe5719026866b0d6c19a833f0a2e0034377436b8a462c5219fc33523be0cd400f802100360d6c19f8ccf001a0d3c4b38a4900150cfe19a802123ce0d6c19a800d1f560d24010801506ba148c84f8203069e002c19f8e5d03de0e2c439433593ca1504295868723ce0dac00280cf08320d3c7d583351ce11a1e295868723ce2a1c4b346878a56479c664842f1f561a1c378436b93ca0daa343c6450d0d209617e8824830b18dc0c243438c6e0d0a3fec6310ff928961a79028941b28345124ad798722b5a334c5410cd11cfe319873e94b7006c52d450187e61402730c02320a10dae1ad852b1cc20dac74985170ddd3a4e7d585231eb607b46264e71a1463d6c0f68c4e9c03148c70c4d1783ea3d6a5a6c29f04a52d1e155814f02610cfe1338dbb16622a1c621895d12ce111410186871c361ab40fa8ae7067e21bc21082ab22a612bc0984b4583da3d6a560c52316752a8e0f68fb8950b089c17581dc92a70b74161468798863f0470d434993ca14ac2918687069200541b1836112d6007c68b8e03232a3b421a4c953150a0d221afc8d306be256a542c9530d0e148c5428e9723823b42542c0cf1699254e34385270a56254c5a28e5092a7149c8e4468793ca1a1c291852b15462a14293834912a52a1634385230a562a14551c01516752a162958aa31552043c06785171f5605bc88191c1150a31044b38151040645047044aa9869e44aa551ce13238238024a9d0cd1dc51a1e55480cf04f20d6c2958953001a0d8c1ae8aa307161a1c13588af22352a8e5518e4892a714ac293802712a62aa41a4cac1219a0d22560d0cd22512aa629585230a4e2aa41b18b47158210725a3c7190d9e2d1a68dc2b70d5d2d1e7038e1904ce3daa4a9c0cf12a6346a554caa9158311144ae8e429553009c55485870bc6381c8488ff30ab52aa606789531d252a8e56082b71c251a1e00f8ceb0042099c8a6802115450d260678279069239c415b8aa91d3612f43438fdf168d2aa615b8aa91da612bc2a08fab0746259c63183bf142a3ab2769cfe30d0e318c8858b46869347048b88ed30ca61c2c1a48edea2e34704133834d021e033c2a08fa31f5605bc639815110214536729914d1c3d2a8e5518e1f1eca259c73251299d2a47047674953967e254c8b84ee39d5e47047714b4d8bc6163419e88d3088a10ac7c985d3225218a414a8274968b12f419e8653088a1c2c4ae8349168a1a1c15b8edc968b2d148e08b4ca393033c7495195856e099c11e86cd15ce1074222895d167144962f1863aa2072a1c4b391249493440c52451258406386c6fd9125188545c670e8e0b1eca398a8a0c1f1101944960a881f51019346e72380211d251bbe1a7800a86cb1bbc1b2435b86b6346c8ca49ef84d2419a1adc52306b527a61c79122934f0d8c1ae904c86b70d6c4d38d03003e10bc8e849a786b6340c8e48ef5003e1504004800713de113c7c28f0c86b74494217852b06b6148c00f88d31c990d6e29585231c0e398429189e90a8214ac004800706b6269a730c523228127a629591c91c0214ac8e48e130a82002400385271c8e43647c28e4521be39224d3cf851cc10dae29591e686b7113c4d3909313de0d6c4f486c686cb3da47af836b06ca06827a0c44f13dd346e68d8f40a00b15048024a058a8228127a0c9e52392475c291917123aa10bc8e48f40a2e3472400480070eba148c7658f3f21463a3a7a0d1711e8127968ef845113ca156a8f5c6d70579346e00f91c90a460d8c1ae864d1a3547a624c85d2a3cf148c72151e5834e14e28f1c53b23c308bc2c251d5a39247524d3c44f134e424a8efc36306ba19328eec69902c5476e00d8652a3b3149c2918edc9d9b148c7534e939d9a369c8e08e92a3af148c77a49e586b227928eac5231a35472620c91c8a3a71ab487e51d191a63bf28e7c4bd0731472e3299006a3930d1429591a98a4638a21a2c52b068943a68509092868b0d146724365834e43a21a2d125085e007c89e834506ca46a48b8c4530ab50d9629591a722e2148c8e483650d9a424c70c43658a460d9472651c9885e007c46951c7852e09da8e2c3190c5d470615b8ff6a373149c70550cd88a609ac3258fbf0cee2a0c06e8117219946de29585230a4e397a8d5c009000e43628d4c52b234f148c7304e678a4e399a377c5770ab90d96217801f0dde2b9c8d4841d095e11141bb837b06ca0e942a083a0a347148c70351718a4645c28cac52322f314ac8b8cd5b0166370a7bdd0191ef5274e0a881f513a5459e1348f7a8de31c6437891a9083a12bc22283a106ee0e941bd8364a2cb03cc06d4dab8a4636aa8b1c5231d2d453625e82b71ee23fa47bf514b8b0e44e2549c523152544ee2918e4c868b44941a28009000e1d7400f8523227644f485191418a56) (q (ReplayFast.packedGroup 6 0x1d143a7870d0cda196c1e583ab01214b562f7834aa5a709a4968cd87089e362a967cd931ac209246dc52cd88121014965c78d005e20e2964c7970f5e1e9c11a85fb0f314b1e47084130f3d4b1601887c6909722ec451823511a11cfe419884b1076211c41787e10a8e48bc39f4b1ba58a09a458d8b40a58b2cbc1238b0ca58700bc3c64b1b848e09a458d52c1805a00cc3cd44918922125447149ed906622543f4889b006627b239fc0bb0e7d4afe0888d42a57b20c40c4884ea577099c1348cbca57320d401988aea56f20d406a8842a56b216c1b48860a5674acc45b80d1103d4ace06980d510212c260d68b08a5631fc43fd83690fe94abe06180bb0fed4ab66b38d73089e35aa955c7b5033a1eea4f6c7bf13da224a952c85300a61faa159c2b309ea4a92946c29725194aa624f92a78afe0d2a952c2b7068f057c1a38620a54718dc10d8716a54313bc27a892aa53f166c14685dca53b03bc94dc0e925330c1c872529788a23d3a943ce2f1e1b1494786528384ce21ba911d2831c3d33ee28d8007250d2ad61238ab4969f2d3c70f8eb919f6091c73782791b06099c079889124461f0294ac4bb23a20802949c24719f54a46003851701d2439c0778575251f0a64946c31304ed4a2e24c846921d605c2944ce1f0a563b1a943c4a109361092942c37507aa0d2a941c01d19f5439e00380e921ce03ba940d27d1ac149fe2948db8a4fb14ac6d0527b835a004c4b650bd839a006485e4667805e00b444a853310650fee1fd84dd0122184c3b68666a4f3100c0305277818e030c3d85275800a145c1d9839f0812017a92dd25b10a149ce49e891d0b3622a2938c51b04ae0a7c7e0526f89520a8c7f1512b800e03ac48d89130f9a22d406a912aa4db089c0dd526b921a0da44754f8f9f1e05ca934c8db0ab221c2933c5271c4149961258e28a4c733540e88b86a4c346fc71a8e590866334a4e4c9c9027d497e1268b8ca4bb074c1d691aca4b7217406387e2a4b314ac75846f18de23afc2188ceea4af013c5ec525594623b12603c00500c62fbc603843317291dc601b81ba8e570a3439585970ee1494e1758d2984560762520cd0f148234a252bd253048e295a929cd03049234ca928c00505ba076c02f822903b1493e0ed882ea49b0fbc1c983caa49722a4063891ca493087c10049578716255a91fd23f1c31416682c8e06a48f272438052459dd60ea477e4bb39766073c5e883a717a92ece5d983a7176d490e5d38ba4a4832f8c15b8bd8a47f148c708523d8b2a04e291dc8d911ae16544654dd98fee0d4c3f94ba7974e074c0e68dd8974f2eac0e78ba6a47300ec0dd523790ba013c4795235808e012442c523389ca0fbc1bf52318a563c7a917d22f039a3b441d48ec0a45f38dc1d48e4ca45b2fbc2958bbaa45720142a787f2a4530c2c8645227997633a41338d06a44b08740495223853e041a572c6ab02a22b92904c0e901de1294904522182ca03a290fd1b5069540360d28a1301b92d5e363871120192cfe176814896332c645998b3f04962c2a58ccb1916ae09345884b198492091c58c4a5d8b1a14f452e521d8a5614946f4521b893211e290cc5251b79485e6e98dbaa42b14ac75f47b98f721f1439988d68f7348543dc81bd0e66219a90ac7bb0e6622226e9c52b1ba5484e2a08faa8c9b0df43265211866e0682547c40508221b7a46fc8dd11be147a4f0ca8f13c1433654790cc931f2a3c4c7514f951e453a4ceca8f13391a36547868c93872a3c4e14669951e19a24cdca8f1335259e5478966a30f2a3c8c3518f951e463a8abca8f22ad4546547915095372a3c54d46bf951e1afa81dca8f20753ff65478ffc9fa72a3c7e94fa5951e3e927d9ca8f1f651bb654786ec86972a3c1a54259951e0962907c3c50de548362278ac8a417059480a80e924130a6408652078d9e257a54cc471219d2a3e54c8a8ea40b0aac80b433f867e191a901c1ed109d48062c28534940710bc2ad496da03206824acca0312b200bc4b65067a0ce1aba88ec2b7223947fe1239044a3fb07b457446498c9201ba8fdcaaf002642828fcd0a1047547de1289114a3eb07341238850a0cf3d8483351f3837614e28f8c1ef0786418a8f7d1df021147b62518424a3bf127c2528424a3af08b405851d598b6317c1e18c5881eb05e40688285233203d28e8c33123930cbc1284f8f862203ac0b7494989e218c410e85531f1d19be07581708a0b0a7c08444fd892600c4337809286ff0e4c26886e90e4a130a0d9c1b30bbd0cae1b4837e86470da41e641578a0a0cac19184fd0aa6055a4a2c0df02e91ef63e287b98f721ef400546b5928e25140de8948836706cc35a87648f7b1edc0de87ba8f731ee40de87bc8f8b1f0c3e2800a93c30c3c4f05195881e0eda881c32f029120564098815001542b616f82c29eaf088c0ff4adf80a63d5a565c05502952b0e532853894cf103c02a83b88ee342b43b84119897a0462532c415220529865308ac314ca10cc56f4a6194ce29842188aca94cf10b42178a6695670b941284aab9566148c555517185ca05328a6c30102c1267614a899c8b870adc2e189f2a16f07bc0d04195856e1af436689f3032a08ea750ce971d020ec45e34e839d423a0c744843119bd3a8675090b719c53a86219842f1d4119d633a8480a28305c403d5129858e) (ReplayFast.packedGroup 6 0x135c39a4b618c6242224acc1ef03ea308235ac959006600c435a4b1796c22c5c2198b6c9daf1bc492a8ed69a5b3404683842d19f92f966698d2d049234025dfc18924c128de5df8a3717c94d3e5ea934d97fa073c5db49d18c620be44e89128a6970c143105247a48e4bca9a4cb2b073d4d1e284847aa68b10341a5412d842a04b24cbc99700bd4d0e25d899ca6831014209807ca67f0e2c5a5533d92ca0d2a986cfbb261a404a08cc17b02f2046299dc24920894ce60d68ab492f710244bd53378a7a1b7c2ba822509f125ae1b0836312d50dae00a801f06d54cd6136900ca667403c531901495ab16441a88ad4a6634cc400f801b002a2bb2998d3311626003c5c75331802e004457b4ac9875a2b22997c50907c94cb610f81d8a657053c22280eea65311c4993c425236a45d41a55325848e3c1c2178eeea6470b1c11a87df0db20aea990ce83035a498298fc213059e0cb298ec28501aa03e298dc30922a14c6631783e907ce11ac4e14205844615b418b8204933b0b6c4ce53178bea3e4a98ac403069547a625191e8a62700a45af5311865e0cec0ff530f826204ac986c2df029925ee03b897aa6170a5413b832f04a54c2611680a8a60f0a8413885d2a60b0e3401f4dad82564b240974da386760d0412944739b4636b42398f389b4711c423a8da2a607027403e5301a36a3eca97fc31902e14b8627692e08af313b42bc52fd845e0a5c12c4691817a136c348813e825b3fc4023812ca5f7189c29e8570a5f30ffc4df432387e20c8a335c17d09b602f433545e18b36178297bc0750c014bd627a806d0ab21432862c2a303750eae280806d06020eaa540c3f321890f361f985570a022a041e644e789ce0bfc2dd906b8c4241ac2ef52f389c20b640a052f185fa13cc0b14ea1a5763a8465652ef848e092c6e252ed84d24112975c30722a13f6e1ff8495005e0a2c05d8fda9fab46247ea8bf6a5d305ec27090f90c151cd624683530e692b2e1768aca8bc30a342f052e78bce0d2a972c5eb06954b8e17b8160a5c316e43104ba78b4a17c251ecba7174a36ec0e88dc2937f019c1078092937728f44df89b9099e26ea4dfc4d109ae26fa51ec4db09be135451e52df81a20a1407d529f891e4a7a96ec17907ea01a496b52db8836138c8e652d789e61b8a96ac11109de1fba2dac23f0bae10ac2cd85b506a6031c68952cd854e12ac08552c9861605d2962c0df02e13eee7dd8fe0a573008c81982e900bd489625582a70be115e62df862087f30fe42bc432389d60c8a721c5c520bd2fde200922497a7390c5fb8ecb03a62f4a721ce43176a07447094bf7839e07345fb52ab8a9e0d4c5f7526785b60c2412c51d792f20d2a353c3c30d4d442620491d69fa3092444f4b2b894e10141a545ef96560d2a150c2a1054a17bc9664f95a5824b143c34ea184d63e52716c21b0426219258ec8771216155448847bd800e00143de47af9166067443b4667a5561f02150c2a125a9186e16382d311b117b62b3820087573f440b142a187560a84153861b0bda1efc33380330f2a104c44a461b854a1ebc30d87c5882a14e230dc2a705420a9430d8b1d0f5e0a6c44883ab06820cc43e292d904011ebe15382a1054a186c58e829b11220fb41d5841308221e5445282190f5e1f163ca889910da01fc0ce806b16091ebe1a083311f2e080403285512211186e002803d0826010a2f6c3ab0bda145c152829b054e0ce419892b90f5e4b5c7cb92db06f6104c205841100fa15bc2f4861b035a1f141348e671c791f169338e2c8c37186c11a81911bf9186e28b839f0f8a00b496387990f3a186c16181271cee0e4c3d347c58a2e0e7c00380050f961f143e482c3024e048475087d28c37186c28b839f000a4b1c3cc879d25920b0c0908ea18726017c75052db8f5e0a9496cc57f0a714b5e59087aea3f71eec016879096ab31042948c608f5f0a9c15283ab06820cc4100829b25722d542f685170bd218bc96b837b0826102c1c1807f073e4b6496387af0f2231e42ac82351d5647ec70452d9805a1f2c96187baa5af145c29c8375082a1034960807f073e1f2c3dd8787258701ac8ea52b98f824ae401684130f2d2d56955819d006600b443984130f212cf60f7886e9643145c2bf8572963b17b458c47458a2e15fc2b743ab8bda001415282a105360a9c1a0833110664b0c2f48b1d25ae20f496c83ab0e8a463c100862f106221342ac8b3d16422d5296ccb1d06954b5e58e82a5259b4b341a54b1da5860a8415288330bda001414d82a7093a129c0218b1ca59b1014595c4070a712c861248b6c96071e34002803d107a1ed441a800701ce202403e80d100d22c0a58ec7b5000e03ac95b8b1d1642092459552c38bd24b0a4bec8470f1a20f428b884d0ade154c100883100fe01ac4be8c4ea5870a9415387b525aa4b3441e85ef054220cc14d88350bda0d041988745040218bc418884d0ab24b5c29c8839082a4b0a96bc831107a145c209840b07061e3403f839f00d631e462f8269194d1d161d587b502fa20d4003851706720cc42a88abd0afe15cc23f8847210e3e5c0738637082605943c682c3043a462441b874b0a050eae41e83ed0f6a05f441a80070a2e0cc40758843256e13ac24592cf0b7e213431785510afe15cc42390871f2e18dc209840b00ca1e3441d821d2312))))) (q (q (q (ReplayFast.packedGroup 6 0x1e0432c881b2262169c013803910121e2c03e83f504324cdc101809300d62032026c5b7030a17e428d85d51f260a8413a80cf08c6001c099812901d212ac495882d12220134242891f02831694221404d8bf2236c08882f70596146c2ea8f93054209d4067892b09de057c34d86d905762aec34c817b04ba3f4c48084df07de29f40a086e7009a47fc53d446389f624ac41688db122223bc27782f702220da4243815f08c61c8434e44fb89f641d450f88c51e62205a83ac81f119a3cc60888346943f001c00284871e62205440d82f906d2287c3104f31890e0d1c9a581110efe2324390836908c506167c982a10a3617542db80070a2e17fc2fe830704ea033c07484ab030a4c5479890ad1fa613ec9b3907511da24a4415890f090e0da450f934aa6cf1f743fd84fb25621fc49a58487143d42b609290ac89f713dc27d50759e62145c28d8f93000e175415085ff060e09d407484ab030a4c542db84e11fa641d427dc4fb09da13c49b588e4a0eb3e4c28b851b0bfe17541838007054209d407484ab030a4c547e984e105b205ec7988631019e16dc87d8347060a4d2c3be87830eda1a84309816300ca4cdc08782c312a60cec03284f920ea292429c92cb00ce06ec01b879ea1f7207c40d8d23102d3cc628b851b0bfa3e4c00385d5054217fc183827501d212ac0c29315019e16dc495882d1282244427781790c6643ec16182df1e61348e243836907e2348a87dc633262a24440928f319fa60d2c40388ef07da138424383691a47348c37341858a3617547c982a10a2e17fc1838275019e17f42db9369030a0cec161810f024a252c798834710d6201c3988940929720644808347a5420c141a34185830a154428b8f930542146c2ff85fd0baa0c1c9b4800704ea03a425585b7000a14444ce820100c643ec9bc8b1d06962cac1f685e3087626e49ba93671296237a9b3d37b14ae226c45487e9112a4d9c428537b949249942aa8864a4cb152c2a7893894af295c66a92651cbd4dd648f890110d6201c4558941018e153c52050fb8a36175428b85ff060e3e4c150937504e92c7658e90fb0ab2155c49d536b920a206c9b58910a6eb44fc00380e90bc61ffa9b5c4870ff9061628b8f930542146c2ff85d5060e001c13a80e9030a44fc9b587fea6e315fc9b8458199422dfc1d88c88875f02142048413258e205c47792cb10e506167c985170a3617fc2ea8307054209d400380e9030a12ac1d7833b26e90ebe15082590b024df20c2c51b22423e4c28b851b0bfe175418382a104ea17f49b483af000e03a4255843b26f64df416f82bf030a14e49a484cc830b12ac150853322be06129bec4ab054209649be834b0a724db61c69130875f146c89083ae9e63202c41587310fb90ebe28b8f930542146c2ff85d5060e001c13a80e90956110c7c980070a36175415085170bfe0c1c13a80e909564db41bd85fd0b6e10949bd8539144e4df428881bb137200dc79883af11f60ff44a54f319c7214a479843af86a60ebc48f830310f54df60db9130a6f74de42c1834aa6f3145c7fe8f6326ef0e7c266536d86f63e4c15085170a3617fc2ea8307000e09d407484ab26da4dd69539370977f213448f886b177e22aa9b9c48d090e244a9b8d2fb0dbe07fc9b7c3d906954db62c0853904424bea9b5c51b22414da64a9812524a126f626e84df1009252e4798819129624021d7c3f706a6244c3d0881d1232247c243817f09de4d2c4de8781075e1d2c0c35367809e4aaa46ec6370c6a24da0c2c8dd10ae238c3cd88170fe2239447484db09de12142a58184a6cb0c5c18485fe995b0c2c093817294370bec17f8a1a961332b45848caaa10706742ab8c5e879b0da41e64fe5860e09da374c4eb0eda1ba26ccc06d02c5252e24687fc928f053c22292b301ae1f02286c8070fca4b2c3fa44f589ea1432374c17f090e1ba24a1c45304da22da39bc7371296250c03689469a4314ac6ca4d199ab214ac6cc4ce399c633cc6958d190d4e34827ebc21707fa15f26a4c6271a9112e625c84971fae03e26d7c0232235367e5b881d1189935b651b824b04922e1a6b2c58f085132de6b68d64996b285c8418dfe94c3025c8a04a2784420c3c100473d8bc64484513862904e91aa613481a28abb0f2487e81f50d521cf42ae49d780fa275c03f4a3f9cb2092c7134a29996a28a465e4a0f941e32ec6cf842f1b5d283e5078cb708663662510cd5f1aa2092c6554a1f8efe1c842314a0f886210b465940ed81da03ac05981728cfb1c7c33e4a0b80ea05d2503ca0714160b2450f4a0785ae0b4c1668a069413282450782cf1441282616b82d314111ba61ff86e894670da40348c929453113c65b4a2394460bcc17c8a28944728cc17f8a2293830b441458fe492a305fc0bd8950937b13b49aa49b9938226e426c84db137926e64e089b909c228fa4e0c4d709ba137c4e0496982f205f45308968a6c70afc2ff5361869a0d3c03a83e4a6bf01cc877535d82fe196a9adc5a508754d66123824d1b214d5e9908b18a6ab18c47d649b785ce26da9a9c1790e694d464558899101e4b2c43652f5a57a0624405886b10b64b2e18092f4a4ab00cc99088e2960702ec05e889a81e303c49658b02a113202c8be878e99634aec6584b6d84f223bc4718895115e1f1c47280c301aa16fc65e473587ee) (ReplayFast.packedGroup 6 0x97414c84a506063f942ff8607102a2e9c25788290b721224970877f0f0a195c390845f030a39fc75c81ef037a3c4440583afa4a615c20c2c41f0e321b3c11c828d058e17745508249207238340f28e1e828320b440f804d0a36001c28b842b084a06140a086071046106c17c929b04f10be640f800701de20442df8f0905973a8c1338db0830b20b440f804d0a36001c28b85ff105606141508fe501de20442df82cb0b26167c4d4880e859710ac28d82cb1dc616ca0c2c82b0856207c28d80070b5a20a42ca85b9030a0b2c94c80ee85973c4c75782791b72099c4084185800e03a43d98279256636e20a0c0070a3610ac212881f090a20b402680050bf2205417c8141105216e4970877f0cae1a0494f880f030a03a43d9827925661b741498db1086203e20c2c42b24e105064168007000a17e440a851b0856109440f804d054226dc40781410b7e204413c827721ce03a41978333101a076440581bd2262061475a8e17048e33ca0c2c44f12ba3aec2178cf0828326dc4078007000a17e440a851b0856109440f804d028203bc40882351b263c2495984510f663bec0abc95d25990506416881f09da001c00285f9102a0be431087810e961e0c4db880f05421214318804d04f209dc06790e701d20cbc199880d09560ff40ec92911036202c1658559037a202497a8e1a809b146c00380050b6e17547c982a1030a01340ab881f105a13b43188141103a12141d785f9102a0be431087830bce0ff698a834b10320fb420484d726ba1e2a1d7c485105a13b428d85170c0e208c17083070586133c20d8275021e1304067911f0e4d05060c28f93094605020abc04d030a3e4c150851b0baa16dc28e800702ae0c3c13a80cf01d212ac23183fd075e0d2c1e684ff123e3e64087834689ff001c07485a50ffd0ebe2db851b0baa3e4c150818502ae001c187827501d212ac23183fd019e145c3038d6505c20b0c0878347075d118e1f6834a87fb146c2ea8f930542055c1878275019e05e40c285b70a2e0ff430382e1058643340878347125624d449d8485099e18dc96d43fd800e146c21584251f2617541508157061e09d407484ab019e4a840bc804d030a16dc2fc93150696101c1e684cd021e0d1c4a5892b11b624ec26b848505ee18dc88043cd87a20f4c1014157a54201347c98185136e0a8428d85d50b6e001c0ab832f06760b1417682e104ea033c07484ab16560d2c98a837707da10249b8807b07d6457421e83cd11b622ac403891f05ee044426d80c714f90f361a383cd119604443fb43cd879a1ff4242937311c90f3626d84d70fe50ebe9ad891e82af3e4c2318184809b3e4c0c289b70542146c2ea85b7000e145c1bc804d0c0e0e8c1708307058609d408780cf01d212ac1a583af0aea020c0ab935102f24a841a38911111e31e4180806d02be1a6435083cd109a0a241fe925310d64bd4526931e87fb0a24488888f00da0c0428b8575163a13fc1228c4e879b145c2ba830704b2082497592fd10d62c741678a550b4e313a0abc0830a2e15d41838275019e09641d183791046207c416881b101e138c406815718f20c0c2ac880925d64bf4116880b104e1e2c167817f00d625241208c4e875f2784866807d0dbe080a0abc81b105a0fb410485170aea020c40683030ab218843c086590e96055c3c5806b0126313c0d68c5e82af08c41d78639104d01367c98185136e146c2ea85b7000e001428b85f9009a0bc4199830f0aea020c0ab8815103e20b440d880f101a13b431085590f021d2c1658809041a27445558a5303da2a9a165c52f0a02209a0abc5170aea0a8495081570376009c299852f163a0f349a5877f0f021e0c37e874b0d420b2c43b88e112160ff428742cb859621f4439848707e20caa165c2cb0a0223521e6d2a11256244444788ef127601b41e64157a54205e428b8575136e055c46d891111562134447820d00da287c894869925c6043c0888a7b967e201a50fc1911499055e0bc863126961e0c3bc86a102ae143403685590596313c62f8c7d112620dc12281a90b4f090438b450d90da20c450f821b04262214929884e859701b42ac92e318de0adc63e41579192226441e8877041a44a2026c1850bf23e4c4db82a10a3617542db8275019e01340ab817925420b2c2d38631060a4d2c3c187790d42058c0329337040614349a882ed04b2082450f92cb119244a441e4a1f90e244a441845a78b6e236c48888ab100e213417b82c705da0a2427f9253219a21ac447808325ea01b40de8c4289ff24440bc86df12764a8c34c816300ca01b4101888e8597055c0c28f930542146c2ea84ff11b6244440382ed04b24bf411382210dbe2c74435888f010601b416544ffa542146c2ea82a104ea033c2db830526961e0c350816300ca13fc28684fb85da118e2f1861882af3e4c0c289b70542146c2ea85b7000e001440a881f105a1f7440d880f05f213b4176862104b21de40ab880925fa089c110822d0dbe202c0418b1d101a1e2c03582cb837a31ba0abc2090c620be4894817f02ae1e2c1188826809b001c28d85d51f260a8413a80e9019e06142fc85b7000a118c026907509da13ec16585b7060a4d2c088878311921a84965816310e2019499b820289f716dc067907509da118c00380e91f26146c2ea8005068e0b2e40a82f90c42)) (q (ReplayFast.packedGroup 6 0xefc03e840f082a23dc8a1892306ae154c7764125a6822394482836f0806102437c88f700f619141ab81e321ce36143558e72818b0504950804d000e031473f8e2f024a03bc6c992b3030a035c13087d112564d2c3bf8657037e487c77d82b302a232041a38f010696143c16590108a1f145c1df83c300fa3c44231c4150add0d1e28b834720220efc1cf807d081e0d2a1a3ce2f0597007468442b3824a0314026800701de364c9598141030a035c3e892a112564d2c3c186a1232e019473f8eb903da21f47cb82610efe195c08481bf890612ac2ef8926830b03140268007024a03bc6c98141116e251c0c28de1219e3c2422885a71df506160268141018a049400380ef1b26061446188b7128e146c08789930fd6044c45d85f90b4e230477d84e108a2112c3fe8f0907da477c1a54185916e251c28d85170bfe22b42d38efb08a23c248678de102222cfc3f54125809a031475c8e7f0282146c003851704f2033c87380e905323f9413b85ff05e2049408784630222439c0678eb91cfe4a8453d934b0f061a840b181ed167e1f92092c00704f203a414c8277065e0bc47f280cf25420d1c0af88db0d36094436c88ab058e0aea062c141009a001c09281bf05664a7415580070a3610949508279030a230c45b894726961e0c35080c5232e0b2c22885a71d9e434c74a42cb9db2434c75140c5a54209e4461934b0efa2aec3b68305116e061445a82ab000e146c21281790a3a145c087928902a203147518e5b193e3d943658f4f03c607942ba83fd07be22447cc82db029222ec08987ea818b0aac20d823d11761b3436485f90d16193c35c88c10236136416c860b018a29b40a142b3800e146c0928425009a097407782cb2502099c15983491d150ace0a092a1009a06fc155800704ba03bc94080d712564d2c3c186a104ce383473782fd02f2465c159801d1d410ace3259017150607c40f383fd0475090e3278194837f01340038125028206fc12e80ef0486233406b9280848708d494080d101ae1f4444f85d924e106fe02682b302824a8420f911d0a1e193c35686bd0d9a08e411e82c705ee17745528cdb048606fc0de81a48b4f0ddc254921e837f05e44fd85a7037d177632786cd0472091c2928d348b4f0794810914c8a1f013427ac4ff1c19107e20f8cdb003e38f220fc02105bb007468a42c18a563ca2159c04d2446387c9499044824b0504950804d0a36001c28b8125058217fc16e80ef118622dc9a587830f0a1de43509289115a0acc4a390b511220b1c182863102f20adc8cb8065216609fc1518f972072079c28642b38566360a16ec5170a360b0430384af0bfe04942158141009a001c13c80cf21ce03a414c84a504ee2e9c178832f06660b7420f9289056e118e46d887103de07b427a441f9cde383415b8ea903b2073c42a42dda54205e41a3815f1256223c46d893f0d361a7434c863509121b6432b872108be107c38c86cf04720b1c1468717057a17740f282491c190b060268007253a0aac0928141254205e40268279118622dc318830526961e0c3c286a1030a251c85a889105ba465c16090d32526387a160c0651cde38346e78241048a0b0481c820903ce07fc43742dd824a013413c8141116e251c85a889125120b74706824719d50b760a08151009a09e44618305254205e47b286cb03c6079416e43fd848209145b042dd84f208f47fb86c71ebe068c144818f16c2314c16282d1059e01ec42992a51fe90616950827911864d2c3c186a1060a35cc6c1834702c6043c03281ed05f221ba092c14102f20134003825d05fa03bc231892b01ae35cc12f83fd024a043c16e886b0a1e4b3c0c288aa8a1f360c6b081cf038e29dc2c9850f12820b5c86b860e85bb360c6b982dd12a60cc4199830903ae223c0ce81ed109a30bc81781ba8a1f35846c182e1058636cc19981cf20a9049649592a11a96057c34d869d0eda195c2878593024a16942d3893e824b146c28b85fd1282049438088068a1f49fc6b043fd8a36145c2ff88db046a0ff44554463a542146c28b934b0efe195c2878d731b063584231825f056617fc46685291b72169446b85a789121772287c0d101ae099c3e88e0d216a0e5c44f44ff8a563a2a231d2a126961e0c35082fd1ae6360c6b0834702c6043c03281ed030a0be41cb886c85f30c2498882c2830b0b6c161833104a10506026881f105a050440e818504f2204417f85bf0af21dfc340846305f213fc3d992b309160a1498e80fb1ae635840d682471012203c14e8ee289ff01344168141103a061423182f9103e09e440882ff0af21e142df8631216a203c27f827910220a0453a8d731ac2091481c8d8303ca071c0d4880d10162024151931a89ff207c13c88110b7e099c7068397848e3a8217cc2ab103e09e440882ff0af21e0c2df863109da001c55f8d9325661ecc252921f1df6114422582f9219e4574840834b1bc23c0425785f907da0e5c4c4882a88c7207c416804d030a09e440882ff0af21e142df8141103a18c428d8007000a145c2ff881508c64acc3d990b5101e0b1c1408235157e39fc75c8e2f207208240e381a91016202492990c5006e209c10e878a88c7001c002881504f220446c98235101e0ff62d58256830b050440e882d0c62207c276804d0a36001c0028517019e439c07780e9101a) (ReplayFast.packedGroup 6 0xe5a0a0c157028204244958305030a4a84026851b000e145c06790e701de03a443e82991fca17fc46682b7037a057c43086a124a61e0c49185550c45055e0a0810912560c140628185254201340038e6f04d222dc13c80cf01d20a647f28277119a0cbc0ab889f058e16e4087811102921fea0abc299239209da084c0c5030a0504950804d0a36001c28b810902ae09e406790e701d20a647f282770bfe0bc419783330b4e0be41a389b703b210d4286824110e221b416385b9021e04440a487e48483033c120889310a20b242dc810f022209160a487e88483033c7378241048a21542dc810f022205243f14241848218c40bc82cf04160ff438b81f523b91436709844f1c2d10d606792a111b621ac45582cf0b72043c0888149100d0d1e00380e90b4e033c950850d086a09441a382c70b72043c0a445b982be41a415e44358a1a001c09484350222201c2dc88028a1b236c2dc88d6886b37542278dd685f301340ab800704f203a414c827706660cbc17885170a363f942ff90e7021203140a08179219e10948ef8ba7086a18d42dc88db111e0be42d5834703b20524163828d10d6201c1058111098347ac38b42f9809a055c13c800705f110d602680070a3610940ab827901d20a6428b8fe50bfe477c5d38277065e04240a088d7219e05244018111242d055e0c280c5021239bc1348141009a146c003851701de0e641ab82a1086a128c2f88ba70b5217fc448827d097e055c86791ef1326251c3e087eb017632ba25fc44f08a635e221ac51b000e10940ab844f08a609f46bc41579afa116c4a381571d9104260c280c502824a84026851b000e143413c839906ae1c9c3c083050b7e1e1431c8593021217e42d28429117622d4242841b099e12fc38d8435018617643e044bf8ef21c8c31184bf0982437c0148e9c821309e41cc83570f0216fc3c2823f0c72164c150851b0a2e17f42d988c1094604248aa89470f821fac3808a390e991e162df839906ae0a8477188908f0309e41cc83570542146c00388c304d209ac1cb88ab135216a4212827d25590e5e1cb8d4c8e4f0314026850d04f20e641ab81850a36145c2ff89b70e4e230c46d823511551c9e062804d0a1a09e41cc83570a2e146c13e85ff136e050400385bf0c72169421285d90e4d1dfe34c91288efb00dc29c472784f222d444889470f82030c5144639854209e428d8007244a17c44a384a3084a283c45a450d830a03140a092a1009a146c0038517019e439c07780e905323f9413b85ff05e20cbc19981d90c721c9c3be89b70a1a224a3bec72702f208fc286887110aa082c167877d02a62d843c182890d4220dc8be81bb006e1e623bec8710aa249a42aa88c91ec62352286c63102f20adc0af869f0d321a8432c874b0f06188c3be850d109e06ec91c80370a5e009c4398791110a3f5c10a83ff03a202523bec551037a15642aa885b1ec62192393c8db111e06f443546398c721c9c2dc88db037a223a393c8d7037a2222355c6ab048e092468e46aba152333a310cbe5147e091c5f24347915616e445342f981d20a6413b832f0a2e146c7f286c2830b0134062818505f20d1c00380e901de0a647f28277065e0ccc310844f03b218e435592591c1d1aae00380e90a3600143938e291e060734867842523be0d2c3558be28e4f001c074851b000a073c0e88e271762433c21291df06961aae4e280a3241118e643585b910cd188628b851b0bfe113c00384ab174e10942eecf030a4a389a1a3c45b04c10be60c280c50282013417c8279068e0ddc1bc839916560d5a287cd8d1b1200a46ba43998b7216f44614357927e16fc45f434784f2361c1598947118616e42ec88be85f3013428d80070a2e439c07780e905323f9413b8607065e0ccc25785a71d66388c17c8ef503b2073c42742f99cea3acc28b81ef03da3bdc63b857507b20efc1ef834b1de604041cc8cff20622d4a0c2c0c5009a146c0038517030a0be487380ef01d221f414c8fe50bfe23342d38eb31cea06f40f78861075e3bda17cc92b04f222dc2dd82b304fa249a159cd8704da39d213ec377094e487a0c2c14112560c1406292a1009a146c0038517030a457417c827d019e439c07780e910fa0a647f282770c0e23341978333095e0acc0ec886085670b240de82b91d6a1b6c3b386a11b3109f64958279116e16ec49382a1056609f217cc2cb04f222dc2dd8927094612ac48987d101a2413c2f58d908597146c00382f901d1061649580c50282013428d8007030a0b2c07491df05f3129408084ab24e2244c937889f0b624d5c42142cb84f222dc2dd892709561f44159c0d104c336142958d50830b0314026818504c2439c13c88b70566432c62a42b3828224ac0c28261040615440a987830d42013487383052542146c28b82b31b12057c6a2810f095e0be430342b3809a09848738279116e06147cb814101a209f608487d084c3061449580c502824a84026887d04c20c146328c5503de054c3c186a102c6033c136827c84c3050443e806d00ce24143d18409069506160c280c5009a0984159901d01050ace062804d03c6439c13c88b7056639e473780291ced0ace13686471aea363435c904a84c337f432190111ebe0efc04181e321ce1aac6a84185818a01340c2834a837f0a744d441859256145c9a088e5024a))) (q (q (ReplayFast.packedGroup 6 0x9441728257058a0b9c3fd8593057a24a412d870082bb0c0431a8179051a0b1c15e86db0dae1a8438b81e902b9055e493851b0bee4d0c49485af0283227c2cb8a351c39029e40f804d000e0314077831301d20a6413b8627021221f418085c7124e029c46685f70bf64d0c4948921113e134c169859709d208ec1468156814f009c1f689270c6a207c0bc82ab05ee0adc15681bd10c246cc44f828d0282096410480a70c821e8c32c89be8283227c493851b000e0bac17489290b5e04a42cb92ef198504260a08200818b207c026851b030a04243148275116e174c0f280c48483027403d420d8d0e31920f3c1ef18f905060538005040608849a08040818b061402681090c5209d445b8627103e031446682f7028235d46a88d631b1e07bc43e820124920884111822510c2210c3d18923039e072c1418342828304240c2804d0c5209d445b80c5119a207c11a889f0282044455987fa828304240c2804d0c5209d406288cd116e08d444f8007028209046a04141818a233428d8109030a013431482750ba622dc11a889f136e145c302827d0c4e001c0a08ab3025235240f7929510f905062578d3f1ace35bc86784cb1ad635a421083c30d6d04260c280c5119a001c13c88b70282249c0f38109046a227c09282b7041a09065598128824b39bc1348d82821303140a08927009a04242fa81e7119a24a4166863304fa12bc13c88b7103e0bdc0bc8d931aea35446b18d8704c6090408887fb04de049434c87170412071c846886084df01940f6887d062e43c40ff8223120a01a43d141259b2609e445b881f0a36001c61192f120221d9c0928fb323da362a120c4af05ee350c15d84cb0db636243508d4502b9079e13c824083cb03440f2410984f222dc466881f000e24840988109060a09ba0a0c279116e061406288cd103e013400381e7028217d4490813102120c1608b90ec8283175c13c88b7119a146c4948305113e16bc11a859702810c16494881f04f222dc06887d10bae233428d8007216a2acc48985ad02521fec2ca811121da377a0f3c185018a233440f804d000e09bc2fa830503ce2acc09492bf0ff5079e49485d70a36079c44f430584f222dc466881f000e08d444f8ab302521fec088820c84df09e445b88cd103e001c49081310212045c106cd3f04d2352a0c2c81f018a233417b8179009a0cc41a0827f0542249c0c287d104de227c14e8843041a0c1416482cd10c224a410dd2530a6d0836106821b10fa17b44914305892e18d481c8765130a095a137c1850fa20a84493863506820cc440f80c5119a0bdc02682c704de09e414b85b70c4e210c100887d041a03f2137c23f030a1f441508927018a2334026851b116e4acc2e98235021217d449481e78b5e45aa0c2c2a1124e0314466804d0a360a6414f88b70ba6227c11a81090bea24a42d785971b22050673e826d1e250426466881f000e248409881171bc2350c1368dc6818b01342fb8929018a06140a092b30fa2079c150829f0211079e062804d0bee24a40c2814125661f442c989a9113e167c8598912830b061440f804d061a17ec490823b09d217dc49484d303ce249c1508275116e0bf4771889f05a60a040ab41e7830a031440f804d061a17ec490823b09d217dc49484d304de22dc95982fd050e1f441828157058a0b4c128889e82af18cc0bc86110ed61ddc34c903902c2082403281e702ad0c163198179053e0a8c44f884305a618443b587770d3240e40b0820d0426019443e856110c109be2fb89290c660c340bc82790af609d414b85b70c4e2674100827f0532210c44f887d0fa20b4c180820d1f621b720c2c0c5009a0c342fd89210bee24a4269818504de249c17c88b70af609d44ce827f0532227c3e882d3092e04e217cce6f0a360974133826d0ba63ae2137c2a104ea090695981e58bb21f420c2ce6f018a207c026830d0bf6248411d85f71252146c0a088b72566099c13687d11ba23ae415f85d3054212ac966825906960e340db85830a71050613c857b0b8e2674084c9270b2e227a062c81f009a0c342fd8921047617dc49480070a3610a415581091afa35d46a78d41025605042c980c48283146c6c08141116e09e42e389fe828336046ba8e6f0a3609741348ad11b05042640f804d061a17ec490823b0bee24a40a08185116e164c08481e48477043c08982c305be1fea0f2c2fd09d2134c0af869b0d3a1db439286d50c2218342618325005209ba0c2c04d103e050445b81091aa214a46c841418bf624842fb892909a60c340bc851b04f215ec13a85c70c4e2674100827f124e227c2d7887d0b2e0b4c18081e51ae1042617e825d0bf624842fb892909a60c340bc81090282097c0c28257113e4b3c16986270b3a079631986111b6a1ddc0f7903910fa0824100418589d224a426982ab0b26061444f82db0586043c0af823b0d361b243b686b90c220b5c0e041858b2624a431981790a3608fc16985af0c220a843b587770d3240e40b1820903ca01940abc259262221f20a0c51b1ae6174c15085e31a9a35c44d48fd0821309a465b40c584922abc44f86cd13522b9c150841d0b2a249a026c51b000e145c02680c5030a0424495814104f222dc134826b0b76249c1508157113e26dc2ff85fd055626a425785a9084a35ac4fc823a82af09e445b826b04d2) (ReplayFast.packedGroup 6 0x238c43988e10f36136418092dc885b05e4216887b10ee10d626c8d22885b05e418083ab12061e7c26c80670dc5106e415890f12720eac445431d872e001c07780e905320fb418e882b123a201449e88ff02f213bc26b8ab30c6a1cb44548657253d0c761cb800701de03a414c82b3063a13bc1a388290fba20642038ab3104e203c2a3872a863b001c07780e90532033c1f68517063a043c2669029073d0ff62028534865318cc453889b101e22542ca9352863b146c2d68007000a0c745598f830252018c51e87e2863b0acc18e8179065220a440e880f226a16547fc43978912121448d434789de13ac40d431d8c660acc283872d0cb6197432b8775063a20a489a880e863b057c18e82f724761842159c4d909ba23ca0f4c5090879049602685fb0bea001c077831301d20a6413b85c70c4e033c08d80d3014e1064867915d227e04940f482b30fba20140bc84ef100618d41f6845f0e3e1b9c26e90090fe50ace28d89ff131907a60028489090e200c47584130816265c0a34125819e46d41f6812503d213bc08882f702be1a6c34e876d0e42117c244893d0e02164c4c641e982f60fb4414882b0c6a122427091cd09d6206c201840708120fac40c88270f1601942a3804921ed04960bd881311ae23642778635091213848e6411b809a001c2db811b01de4a3c074411b8b6e034c8da83ed014e013428d800704f2049420c90cf22ba420421284af0bea17ec08d815708b6116422681e9068e0acc6ee8811115a04443f5434784d6204446088ad0c661fac08892e91baa00a46f841e982920ce4859411b8b6e0fb40f483471cde359c6b48d3f14d6358c6a6844908aa00a40ca82b70d162364974811a868f09a428741e984f2204445681e9116643c4204886f0f2e01ec192c067130507a640882f703d2260c036834683d3204427780652682058c457869d090e0da4390845c824b16dc13c80d3236a029c026826f047620440f48125089e12fc19288b3072e01f404d8bd303b6214a1cbcc2703da0d1e034886f0f2e0c5c7ab432584f243c4204886f00f607b4613412584de09e46be8da5024a22bc1b488b321e21024437807b03da30aa092c8112682104c2028125185507a606991b5064a029a092c79700d222ca069c0a7009a146c00380d301de04940f48377069612ac8ef85d304de0aec16383259286116c182ce41059714ac78a42c78a36001c8ef826f0476129425592d1058e356429d8a29034e2ad2163c8b50a36113c20d8d95117610b42fa85ad1b4d0aee28d84ab0ba6001c8ef837704de129415d8d931ac236c46d08a2924e210bc123889a8577129428d800723be0aec7248f3d1e363bec19a802104ce3ce445788b506a6106c53842bb8a36001c8ef845105230b0472d426fa55a09bc74a84511d4509be229845b1d1908ee134826d25a107a609281e589520d2a0d9d2ad25a64a02092c04d024a0ddc1c39300824b07a402680d303ce029c0ab800701de08ec29d8535045e09bc09284890365049613781e9047614d402680d303ce029c0ab800701de0a4409292ad03ca359a148c1e9047614d402680d303ce029c0ab800701de364c6c392d103cb49ac8ae856507c5049613481251b5249ac8788565111207bc6db41b3834e16f41438d931b0635cc6b08da90bbe09943ac869903ca1ecc3e384ef06d2058c0d981ed0c9107962ef87630d061d6425c80fb048e009c0f281bb053a203a137c0d30f8207a445f8293014e122c40884ef047622bc29d8535045e01340f38157000e03bc13788b321e21594437862f07d20c0419880650376058c01384370d3909be1b4825b9a42355211dc1e9009a034c0f380a702ae001c077815d047617d42fd834b0906128412d87c1117e22d446088ad05260b3426c923c84b7146c2d692ad04fa09bc12d904f085a09a46d0427d9b2209a46dc423b814e034c0ab81e7000e03bc0ae823a84df246c89585bd24f908ee956928125a209a411d88ba84c708b40dd425b9b6209a46c5423b8696128445a841b1a3107a606981e7014e055c00380ef03d20d2a106c2010406088c03e41e98a36001c25384a30bd60ddc2128a2904ae283c44d93591441079e28d92e70ba50796277869902c607b493d41b382c645f403487bb21e21f2a0aeccfb0695055e4a392b30f65034e053804d000e0c4c0ab834105420a5c14a829901d209e4313834b0402034c67d853a81a7146c29d84a1071e16c40698a0f113620fc51093591611034e0ae81b324c23a0c76b81ef162e06b440480d30f6906ce40e80d30f99057640680d30f75055e0268313000e09d413b80e90b8e0d2c062c4a90205029e28d8007018a03a4053834b23be0b2a053c04d000e0314077831301d20a6413b85c7124e189c2db80a702ae06140ae81ba830b14ec208853682bb0cec43e881f000a4bf4116822712461e8c03d88612012019c47b80610a96012c5be415787da09740f18203144e08041118065268201f442182090f4623941df829109fa124c018900b0365029e0268007018a03bc18980e9053209dc313810910fa029c12081418282055c0f38c5482af07b40f88e7a8283083473740a7809a001c06280ef062603a414c82770c4e042443e85c7124e033c40f851b014e055c466815d021e04443fd8b3f12522acc4ff814082bb39bc180815d113e)) (q (ReplayFast.packedGroup 6 0x15fc2a8850904120c8419382591ffa035c177841b0be216a44dc86110ed61dcc3ba86d70e961a5c15e843725e648d40e4878e886f20048c48788864b145c204832500e615ca21ac0070bee17d4097439792721eb447f839710d110b65e9804b06fd106e46c88c70fda1cc442a43f99152225c42887310fd10f2e31b83ab85e64c8a1cbc04b0a962f4c1bfcc09089e3002192c51708123d5c2b9431d8cb21c3c3a5809107960eb40c3424184ca470a103c1ad1fa9055e92684d120c1046e1ec851700fe10542b9410b87b207ec04f807e81e3248c3d1892923121fec3a3876d0e01035e2bf85370a6a0e340dd40d3800a14e40dd80a78bb200fa024c70109c2272201dc0a702360124085803b04f24a042ec8156809b08840dd930303fd00ee08582a10092034c8da80a7009a18a431385c70076035c078820704820c06110820084831024202840307da001c002851703d20fac8d790050bea17ec1208827103220ac40a85471b1a351c15b8d7e84830c741928241060221c2120c4ef02f2260c033887310ea222c24382cd04810c9646a832511090c7627781790f3a1e6c3d68799090e0b343d4824189ba18dc2a390f90c25081e10681e9040e206c43b890b0c6e0844120879f0603019c6108c1f03de30b2120c8b310ee0bec0bc8085045a4b1c0dd8259090e009c01b82c50f964b7c1429198840f08340f483ed040e0494209822d037609640138037058a0904036886f10e61eec243832b0d0a4b7a120c811101a209c3d982fb0422155c0be828515710496092880d00d61e2a103c517184e307c61683690786256461488730213102c1cf40f181a646d4024810b009a18a431385c70076035c00280f102122692092c06d00d21e42084c0490216034c8da804d0c4e171c01d862901ae3bfa078d2cd1dfe145c29c9341080a102c101839f0212049410380f1005a47ec3cf85570f5103c658f8b2501e22c9a103c6670e6e307a092cd6f1aba06b45944109840620243c68847107a20c42ab80691859035e28b8407081a1054208820d073e024c966852f01ae3e5458f8b25164e2ca4078c3c30f5d035e07887b48127105400289948077013408585c70c4e18a402480d3236a029c0ab92cd004e04241208125007600dc29780d7101a205c3c58827090e024c40d855706d201ac64840938c6e083c0bf83ed000e001428b840307d620648d785f50bf620ac40a84dd0a8e0b3430987730eea19643a5865b01260fe422b820681af0fb428b817909de035c43788bd115e1e5c31b848700ce4be433286590e1a1cbc18088b308060fac45891af09ba17d446043018aae0c8a092c241004e0fb40028301022e049406b886f117a0c7402088af0812121c459832b0e92140218ec413080a1e5c459806705a7155c7ea41258a2e2044406819d0a72104c202840b0f16206c1cf92c2822f001420a84110081042e02480d3009a146c08b82d3024a012408d80d3236a1424053827902ae0614151810b004e00ec01b831d01ae22bc3cb8535080e28cc459431d863a20444148817050e14d41f6840710360d1e1b48fc885a7012406982d300990c0641a80d71011049602480d3009a0494169d34103d20c5c16985670a690496069804d024a0c5c0afc1ff04420612092c1250092046c0698509014e0d1c6c182791b2635846b9830110de21c4406888905fa0a1c11a82b709de122493d886d02be1a74282868101f61eea1a3c04901a6013428d81178c52045a180cd831ae607b461742d38a3618bc100857b0ba507a603d840901050496069804d0a360c34024811b2502045e2e98275052e0612024c11b01a646d428483ed014e013428d80070a2e033c07780e906260a6413b86270b8e012421481170c0a049477186330b5e07a44118931114605e42778489226a1d8c32d84d9087e245a0f4c50907da134c0f4830109121214169430182f2134c27186330e5a4b6c32b82d3226a10fc44d42d3887e246a0f4c829101e122416991350b2e3fe208bc3130bee40a480480070262145c8d783ed000a083404181e9082a10449298061022e208c48488e70f4e23e4431836900d2012c5bd411781060d1c08b88291032205c40d878b0c6a13440bf8d22822f0c74180863511ae49ac08b8a7e83d30d1c00381310a2e46bc1f6837f082607a424489311052235c444890d11fa24dc08b83930aae37d20f4c8dd000e04c40f480830602206440d88270f1620341c9855700d632621bfc8dd01060d1c0038131063a07a41808819102e206c413880d09a20e4c2ab8adb1a450c060bc8301119223c408b82f709a24402180c179060221c443a811706fd0c76244848711d50c060bc830100da1b8c4c384b5096632520f4c823121224bc1d58880824b14241f6851b0a2e1814499893d1dc6138c31a84890b5e0494201840d041a106a092c82b02f223fc26892db087e2472024c04d000e03bc18980e9053209dc2e38627019e046c06983ed014e145c2fa85fb024a07a41cb842d063a04cc09484cd073e0f3493a8407080a10240ed88dd009220ac46c88ff25aa21a2024c133137210d4277881d1032205c3c5880b00924aaa21ac17b0a0e4ba432e8a492112153c813442d872e14241f68fd308061034207820d068e237420d842d103a1e2c26c817f21f510b60bc8437085a246421a890a886f) (q (ReplayFast.packedGroup 6 0x4d3a076c319236a104c204832b074a180407680372611106e3d487ad0f121e9c3c78547009e4d3c39884bd1801029e28d805b0ba6024c313803b063246d40028517014e104c202840b2692017c24782d30f1a0c0419342d383b6106c3f187f517a6499402582d28837076c91a841b096b21a44878bd324ca0b4a20dc1db08360194101916d021e1cc442d806b109d123e002805f03b61e7447d88f111fe1fcc8d68549246a2f4c169d34f07863012053c51b0a2e1814049805b0c4e46d401d800505a6100c204805f03b6123c0328079014e12d43ce88fb11fe231c3f98875235a152491a81bd17b112d6002805f03b60c9c25a87e31322201402583ca896b076c91a841b10d2236493292411479106e0ed9235137a0b641e5886510aa106c2a392408797085493283fa864f076c3d487910f5a1e643c4878f037a151c92b40a780760b4c8da805b0c4e146c28b8605091e01e400284090806017c0ed85d30126043c0b283cb0a72029c193441b90ca1f8c91a910c864f001402f81db0836146c2e982a1259a06ec39e82091b460fe452b8b19149212cc93281bd15560c9a259c78f005e1eda247d16d09960faa169c51b00b6174c15080930b6e00ec18c82d3081e0cac30080ed019e11644238843107620f441c87e10c6e13ac4de817b1a4511661168770865746d404f809d013606ec0ed83a485a746d401d831900b6189c244807f22da043c01d91b50632016c3138093091201fc8b690cf0a36174c150850907da1164013848f04b20b142f18257087e0bbc16981db008a04ec34986950dfa196425987a30f3e1e6c243832a8967025410e820f110904ee09d92f324950b4e3c487f510021f9403582d2891f00140db804089171f8c9588bd28913001410082032492088483f83a488b3146c02d85d3054200ec18c850900fe180408680ec872f24a4434824f11d9024e02d862700760c64284851b080e1054069807f0c02160c22a83970ba603b4049810c872f105420383190c4e034c03f85c7128a0e5a22ac51b260d0f2e28d851710ae237c3f8873111d90e96421882f107a093c41c4397882a0014208803f030f06ec0c240d3844a080202dc03b238a15fc01d8319238a016c15083410a2e034c032848a81a7016c15080d306720d040c381d910cd061e02d82a101a624dc1e5803b238a15440c3900911f9061e025854b0ac5034e1e5817f00b60a8446e803b06324714192833906820fb40038005030e1d3c3a5866d08aa0e94259806507b212d40698489219e42042fa81d900c2052c4de84be81a7016c1e581870e9e19b422a84b300ca12d401d91c507b20e943a582a111ba0c6419280d306720d048da850907da00142478397008a018439481c508b10e5e1d2817f03ae18641cb84dd097f1cbc275885b1216012c39444b586720d044918729008a012c0eb8860891f1224247843f122512ce01d8319238a016c15083410a2e122e0ff83fd0ae511560c3805b06720d0422a848b03b22162245c2a1201111563a3876d00760c648e2832501a6016c15083392012115222ec1210c0911560e2800511f6018430c88ff0a920b5c30586130fe6134c8dd88f8830f0f2c01d91c500b6061c2a891890542402447d41878796016c01d8319238a0c940698339068215441f68005074a11740e282150096115403087730c3219649328091030e2f645e4806503da07fc442445d86720d0422c81870a8e076430c886888b30ce41a081d910c911561d28005038a012c030861924ca061c5ec8bbb1272072c26e8612889b21942a388688797016c01d8319238a0c94069833906820f2c0ec878e88930a8c0c243cb85421eac3d483390aa20fb41e586190f590f2e2a482d722661d1c3b6860f0b2e095c3ca4325882a0c92069c05b067200ec8da80050a2e034c203840d08224614694839f00c201fc8b690cf05720dfc43088f7120a21f4025806b17662df21bfc517073e0dfc42b885b109e4ad40358c93191e31a40148c8c86ff145c1cf851b17a60dfc46f836911e10dfe0258bb306fd0ae63d1878f0f3e1e6c127c36917a503c606a81b281a7016c06980070a3617d421482a10a1214dc14e911481af035c2a588c70816231206bc2c9043a05fc17982350a061f7c3a586d10db2061c12781cf0571034e02d82a10a3616bc14e818480b700ec8e285510632001c13b857f064a0c842c980d322da19bc03283d90216096406b8617079646d41f6840b0a7206ec01380f100b6051c17282df008a11247ea808f1246242c47486650e1a0c8a224c7a30f2e1ea43d6879f0f321e6c3c7879506d2152411a8ef481e303c422487a90f121eb43cf879b0c6e05ec270870109d6121c87c44499faa200449c890b11d2138438086330dd107263c492470f59034e01d91c5063215fc19285170392100c20590090ae614e411081ff02ca034a0e4c03b238a0c642bf8325000a0724216825905d210de02f81da885b087c1138b21080a4b620e4c03b238a0c8418c857f064a001403081c9024640ec19d814c87974db420b4327916223ec46383cb112d072601d91c50642164c18c843503910c862bf85090a2e17c4843853701ae1014110857283930014031857f219e043c01d83250aa246d41f680f1072e072415e87f30f121f8c915842c857b491c38092350ee640f43d441c9821e) (ReplayFast.packedGroup 6 0x87403f8289a20605ca10ec03b00b60ff410e406b8126102c01d805b07fa01ac10ec0a70a7101ae01d91b500b60ff4049840308160a240ed82b900fe01ac023848b0466052c197817280d72c74435886110ca216c42b884f09da087495a806b15010a260ed8539014e2c745fc85550a0d024e01d805b05a60ff415085090a36024c2ea85f10512076c21b8489096a121c2aacbbd17b6073c6024487a36a076c24484b517a6146c2ea83ed0a9e2c74202859d0aaa24ec49187a911d223ec45e8a1b100218c4276817f090e15e426f8f728aab152c480855510e916766048bc917b22f8c1348b3c8a9f145c101859d00ca0e7c9a783c30f3e242c478854b21ed12d628d85d510d6218443288530b7e302c2a785530b3a216a244c4b509122162287c4d1171510de28d85170466052c30b82df0bfd0a26002806100be0ba411981d90666089c10f81730a72101403f409385a60a8401d8005062209d406f80930512101401f8303a4da14e2144c03b00b60ff418880932492001403f8173086e08ce28d851702460484303409385a60a8401d831104ea016c1fe851d0a36001c28b850f073e024c03f816504020cec57585ff0c0e18642d28f988127143c20b838d00760c440b990cf00b60b4c1fe8203163a0a8413a80df04ee16dc28483ed0a36145c299823304b23ff416285ff136e0bb430b843f177e169c716809316320a248fd9321060625443d089191292240a049c89f114a13b404945a792fa20ca287c03b0622016c1fe91b50a1e0fac80281728a1f001401d82d305420c4413a80df080a00fc28b827700b6146c0b291210a7206ec19d897487fb145c2b8856f07b20c5420281ff044214e2169c05b0a2e0b4c1fe856e85a7016c01d851b0b9e0b4c1ab83010a8e0ff42878b1c8b3b01e4101454f90d621942aa884e8a8f39942958f328a1f029c29b410980fe04221abc31121c904268da8517194e3b847a18ead03da21f443b8369078a21cc0848f4886030c041ab89268a1b3c447328f431a7213661238e9285a704541694399862a4002169c51b00b6173c01d8007000a14dc16980eb260a145c29a84050ade029c26c817506620ccc0dd4301873224ac2dd88b685a70c448e340a7862a0c02049d0f30c39016e01d805b0c4e024c05385c705a645b4286853689730a4c25c450d944e045426cc3fd00fd0b4e02d80a70b8e024c01d831905a6059413a82970a6d093e3e887c7049e1eda169c2d300760f2c176805b0c02115486780a70b8e142428d91f70c31123e7ff83ca87f7001c00287b885a7016c05385c704ba024c31391b50076145c1fd84d92012061429a838d052e289c202926d073e01fc8b68435091e0b4c226848905560c9c5e4906717b1141e95a88568a0b1f8c42880bb0f6d14065d58447248220da244c4b509121f8a193cc97190e0ea45be42d38a2e0e7c24782d3064d13661fd805b014e171c002900900bd0fee02d80a70b8e024c08ac4130a69029e02d803b0632142428d80070ba60a8405385f50bee0fec097916d0cde045404e810c822b00ec18c8007014e17d42fb83fb025e19bc8b6851b0852016c2e989b70542024c3138509000a136408a924905d601fc12c8405044e010408641158a2e46bc27e84ef08061fd43cf890b119222cc484889902f6085431b8115075513f643288530fc621543c7885110c618dc10e82f302f6045499144ef800a0174003812f147a12d4277934d09f612f460081cf177113ee47c88d1125e152c92044ef97aa2f3c5eb84bd1095136601d8319000e029c2fa85f707f604bc337916d0a36016c2e982a10c4e142400283bf00fe080411089a5021912d626c8047096913663c4804b0fe5134693181cd039e2e5225fc797046a1e621fdc05b07f6029a22ec5a50c310fee28d84fb0ba5029e02d862700760c6405383cb22da0fec22e809b028d1176002845d00c2051a22ec40300fe080419d814887f700ec8a283cb8a36145c091845c814f024c00280a7034e0fec1e581db1dfe017a1e5c093014e069c1e584050a7112d6244879c889b4994226444797922eec0d68afc8797001401d805b0c4e024c05383fb00c646d428b839f088e0dec209848f096a1e243f187f5100a2f4c02582d7269e0f141e544b58a2e0e7c247800500c6122425a8517073e123c244800500c612fc5e9934f0a9e30145dd83c303161bca25fc517073e123c00280630f1e219442d82d30a8e17ec5fe839310c5122691a804f0f1d111e04991e5014d0fee0d380ed881614e2053c517014e17ec8d7851b00b6174c15080930c4e16dc01d8319236a001407684030816103c244807f22da18040878ffd019e08241fd805d0837089c29c43fba36a0fb40ed848b057205ec1cb863309c20fec430885b10ae13ac69143fb97a6011c1fd934e872f076c1cb890e87f7011c97986950d2e19643ba80910c160f142a4890a81db001c28d8429054246d41f6800524a2018c07683fb0f3a23ec47b88ff0fe623e48d686370a9248d42718bd31802111c97443fb8542001403180ed0a2e46bc003851b085246d420d84bf07d6019403c84d10fc6201410a926500960b5c1fd44d1a46a13444328869043a151c16c83fa89a3085493282d5180a2f645e483fb03de222a25fc2a1000a018c0768517235e105c299883d0fc220bc4228393246a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16fc3058b188c1f226c3e687f706560b4491b8fce8c1b39bc74188cb10ba06f443d460b8f9a20fc01687a08bdb34dc78782471cc516fe76b8e830b7a1ed442488310186166c0f78d368b7b4c841c78b1888ab1284419886d11364c8476b8e8303de0e3c58b40d5800e03ac28d85d305a603543eb87bf0f9a1f042cd832b244d035606a88bf112222d42cd80c31a75035606a8d7319624b3c58187e885a7001c0758927116e244c44f859b24ee489a13ec0f1117e224445a859b0186347465d845b1a7505761ef8a048213001c075851b0ba61f443eb87bf0f9a1f04137859b0b7a3d147a8845104f901ae150833906820cc402d803b000e076403584550b0a18ec0ae91850aca04241a58297053a14c424180eb0cde180408790cf02460484502807f14ce0b4c0be85b909b216fa2dcc8bf117622c431a9233116513661bc826f047603546d48d611b26136465842d3800e03ac1bc87d10f8e1f2c3e087bd06d20be46bc415d807613b4169410980b60a841a084550a7605742c2863b00d60ce401d851b000e46142b2834b06f2120c25085b9021e048c1e58a050c320ed42d8829501d604242f685f98fa2199c13745ed86f205f42f685bf924e248448285bf11ed17b60be826f0f5e03c445f88bb116216fe31a92328213001c07581088b730ce40a4445580d60ce415083310076001c2dc861905a60f2c97f866f08aa4a3429b45b98b72146c150829d0b62016c1fec34b0553128429a41098f6a20d442192b7036501ae19c82a100b600ec28d810905520a541a5806b05a60ff430c406b80d604241a085b90aca3d8a2dcc2a10a6d15263ea87b70a921f621fec3fd0b6101ae154829502120a8402d851b00d616c42c1c3fd069501ae01d833900d64344154829502120d040ec82a104fe016c30c834b090614ec1c7815d0942160c2d3c8a70fd222a4503889b09b648f22c1c3390c320d040ec8a570c362c642ae932124c23b5c0e7882e8abb0a8413f87f7123a246c270859702710cae93b92af0f9901ae08483410542016c0358f930c4e160a035c05b00760a84154834b140a043c002829502120ce41a081d90662146c13c816503fe0cac21a85af0a760e3c05789af076a122403583f88657016c15081090682145c2d342a982120ce41a081d90662016c01d8007000a0d2c337832b140a157415484a10086267c05842a9800e03ac198803b02ea1574039866f0656016c08482a10552146c1a0851704ae16b421a85a78aea160e2c285368abb00ec19880070cde0cac5028379219e03ac0ba805b0542042419c834103b2001402e803d00fe0ee4244851b0ba614dc8c2830117462e6c6018b0117ea2fec217864c88930a8429d432b8212016c1a582a10552146c12b832b0b5a0ff6250853a865704241508005000e03ac198803b02ea01d401e83390682076402e80790cde016c28d85d3086a0c041de8489179a2e8c5cd8b0101e6199a084c3310076001c14b80eb0212282c19542b98b0a0ae2195c00506720d040ec803b00b6001c084832b00c60a5c198866f140a0ed21bfca2106fe37f44a18e2686ff2884310837f1286331a1ccc89f112208ec137437f947e288412589431c150cae1a081b901610ae628b857306ee146c2e98301163a1432084c005000e0a7414b80eb0a360a842e983390682076402d803b00ba0ef42448109060230242928bc08213146c97f810f086a0fe42d7806b9ada28dc92f8bb080b700ec28d80070a12016c035810905720cc419c82a105a618640c292fd053a19bc8679114857301ac20a80050822042401f8583081a145c203839f00b646d401d81bb05720cac929861700c209641278437074a0c549608489088e15d45798afb15ee2be45788aef15fe073c1d391f0865701ac2c18415000a1044084803f0376103428b840700b646d401d851b0bfe17f418590ad26d2017c244824f074a4b04223852515dd0ae60358583082a00142088109007e06ec2068517080e0e7c02d85090a3a146c00382b90bfe17f47fe84431f310ae620a8005082200fc2068407236a494c30c909700c20b14176824f074a1224245828f25821ce44c68b19113504260358583000a10342088415080e016c8da85090076146c19581090732494c30c8061065e0bb415c84890afe080403f894502e6175486785f108760dfc18088e511ee244c1a98bf4873301ac20a840700b60e6401d410980d6101c20a805b007604241ccc74501250426195806b0b061054206805b0076001492986170212018421b4109881a10546948489000a018428b84070aee46d428d825906220c542ea857500fe0e640d3852f060204245e68bfb0aba2e0a1ccc509022e0432195c2a108910b4e19c83310a36145c2ff85fd024e0b0a049c51b0a2e17fc185809280d7016c8da85090076001c16982a107fa01ac209840f08120e6458e832b136e14e422c822d037602740518f8f219e08cc9ad859d8a2e0e7c542848b0a0e093c5818d311a4a49745cb424f849e1f2a283d06f1cb90cae02d803b05a601ac20484130542146c28b85ff0bfa32b48f2832a89db08cc59f421d972e155492d40938a36145c2ff85fd024e32b4868807f06760802035c0930816016c16982a1000a01ac10e805d1f0212d629c84878a36145c8a882270bfe0bac12c421d8816100c02d803b0466) (ReplayFast.packedGroup 6 0x16c1a5817b0942129c01d8233063201ac1278259041204840918049219e043c28d816500ea01e413a85d30c5e40d42b2827d11ba04ec07881b30fa103c6149818301e22184466887d05920bcc0de84c0830722dc42988ad10de22f445d8797116a0b2417a84e3099e10040c141b38a36174c3e087bd05f206ca0bfc7d10f8208ec137413b82fe04ea0bdc03b04660c64035824f07960484091804900b60d2c1bb810702ca09d40bd83190a36128c8f482a98c5e0a3e2b2853482f7016c1a5817b095904ee0be8786820f01ac02d803b000e0fa43008a5d1f7203aa024c05b00d600ec15c816902ca09d4147804904b209ec0f3862e8093016c1a58107094e12ac15c806b067601240ed871d037614e419d806b0572016c1a58107094e12ac0248a05007605a4147824f086a076c38e81bb000a128c1da805f00e601148d982c502ca09d40328379219e043c85881e70aa217e428d85b305522c0c09d868f0e1a0b4c45b89291226227c2cf922685a713644598323115d0aa63fd84d90fd5012601d8049049f0bb41e54049940a001402d834b020e129c25183b5057e0b1414784ab06f2043c21a806305de0e5c127848b04ae164c9238049017a48da147c00500b60d2c08384a7094612ac01d82b902d228141bc90cf0a2e08cc88889b702f60cec175861705c20ed4031828f0a5e15bc1008b1d0b390a3e1bc800500c6093c02183a501620a3c92a8489163227b20bdc05b069617ac30c41398452087c03f410780760ae40b4806b02ca09d450290cf021e016c1a58483000a041c154813904660b8c12c907f077205ec49387fb1256241443082d311ed0b8e28d85170c2e4d8a09cc2a9020e164c28d803b057205a4035816504ea174c1bc90cf00b60d2c241862f04f63ff412c903b058a185c09185ad094a128417181bb0a6a1c74127848b072e4614270827d052604e2171c05b020e146c01d82b902d201ac0b282750ba618bc13d82590c2e160c2d642a9820e146c01d82b902d201ac0b282750ba60aa4317827b04b20bac17185ae855300ec15c816900d6121c1fe8536820f146c01d82b902d201ac0b282750ba60de4867805b0696120c28b810706020aa41f983fd0ade492458e8f43252e36da1fec51b0a2e494c1158ffd0bfd0fce18083f2855300ec15c816900d6059413a81070602016c1a5848305520fce49388b71256241414382ff09e241aa154c03b020e08cc15c816900d6059413a8a05219e043c02d834b076a05ee1bc851b0ba609bc1808483000a018c1f982a9091201cc0bd88671006013c47e417b800a018c1bc826f0552120c31a828707fa216c3f1884f10b221ac278817b05f615641f784df1f590ff61bc8bd307fa4ac425480f10f610ff60bd82d5009e23c443a890109e20bec2ac820b16c10fce45f88b311861fac42988b105a718d427883ef0fdd041e12b8106847708ec154cba304ce2f9a13ec51b0ba6249c45f888911ae219c13781bd04760be46c14107820e016c1a5827d095214d213ec2b9007605a4035816504ea0fcc1e58379219e016c1a582a90213146c2e98108820f00ec03582b902d2146c0b282750ba618bc1f983cb04f63ff412c82ef06f2433c02d834b230a076c56c926d0a76041c2508109821209f4169427b8a2e07ec13d43f3886a0bb430c42b980b60d2c01d82b90c020fcc06f861c87e700ec15c86010632016c035800701d609dc31383f307fa12ec2c2450d83ea07c473743fd87e6095c003803b05721804075806b063209dc2e383f300b6146c1fe85ad086a0bb412843fd863209dc2e383fc87e70ae4035803b0632001c30080eb04ee171c502805b0696146c00283f30b6216bc30b84a1076a10d47ff8259136214d21f9c2b900d600ec18c80070c0203ac13b86270406171c2db80cf140a0de4867805b0696120c28684a10b7e0fcc310890310f6246463c85570bda09241258cd68c43080c310890d0f9621dc2cd80c30bda33e40f88c188c4331e431086ab0c4617b4218824919ad188e1e483c312e6312a1f9c8dd113e229c3df889b11322294149817d09d60fcc33587e90246228c26792da8b7f0e3c29884a104061b942df450d800e00ec15c860101d601ac18c82770b8e14d4003803b05721804075806b063209dc02d862723c2001c01d82b90c0203ac035831904ee171c29d42b980b60d2c15c84498bce3e4a178c32b16061efa15cc449007608cc50290cf00b60d2c035851b0a2e3ee430e817525920bc41978333062a17fc311850d057216ac12942b980b60d2c25084a30a2e15d415c450d8696187428d82510a1a129c2d880d48a1b001428b857506f20d2c256850d16da2c74929852f25ca0ed484c80430c1a018c2448b4f160207bc35a4623890612a425282bb11ca244c3fd892b120a21f40bd84db07e213c42ac93548c3b001c309c0eb225e12ac0814449807608cc50290cf00b60d2c035851b0a2e16dc22481270bfe3ee41a583570b6e0de4003851701d60c040ba89b709460ccc18a83990aea0cac3098b1d19ce32e44a18d2a8c270d2c251832b000a129c00380eb24a614bc97283b521322f9430680630912250c5c243578b6e12ac1ab8300889316dc003812f1b5a3f9407584ab0601079628b856f04062c746738cf7182e3414134906680d7016c03581e500d60a8c22445bf88aa)) (q (ReplayFast.packedGroup 6 0x10948ef8cfb0872128c8ba82570b9e4c5c1f185fb02fe03ec49388a724d606ce35581d71df103ee12b80fb1252227c4669135059a165c3ad876d0c2213741da88f681f70a4c12b81b30476225410d8e9301f619f4230423b8b2e23b448783690d56075e7f78e2283671b743ac875b0e3e1db4230845f1d2613dc275861b0c22243a0bfc2570fa21f5c3df87c70fb21f2c2cb83690d563be2069c03b02fe0c64024851b00d6016c1a580d501e2001c0d985d3258a45b42db848301a6075c3e887d7051a08ec7f987c7000a009c01f80750f960fc41a3423b8fae08fc032851b09421f342d8929f0b361d842f686590476289c29887bb0faa155c3e580750f0e2fdc3948027008a49b40a382e2847712843e6823f0a3616c42de87b483af00ec18c80490a3601ac02d834b01aa03c400381b30ba64b140eb84ad071e01ac02d834b00920354067803b01e216dc8b6800703660c6428d85d3258a075c256823b047e16c428b8b19048a0cac0618149028e2cfc16f860b00aa181403a9376848b0a2c24180f90d061d8c2ef823f0a3616c448d85bd109108ee1458483071e06ec936833b045a052419580f9097219fc55d81e79236200c3d5886709b63fc20ebc34b01e2001c0d984a10a763f8c0db920081a700ec0bf83190092146c035805b0696035407880070366174c96285b7019e120c06981d70942079c45387bf112a0a4c567821b804e00cc017883304c61e520f3c05b0696128401d804900d603540788007036612ec90041d784fa226a069c03b02fe0c64024851b00d6016c1a580d501e2001c0d985d3258a16dc067842b04fa229c25687bf01a60e3c25c81bb16060cec12240d380d6001c01d805b0696012406a80f102fe06cc13e83190a36174c96284ad0b6214dc069845483670c6425585c70cdd05fe01d806b00b60d2c06a844901e3001c7dc861281ab012402d834b0076146c003851725fe05c47be85ff065e0ccc18883150c0e175425780c501aa457410d910b1f1603c40bf81b31e1239fc75c8efb1b2607bc228887c836700ec02d834b00923df428b851b25fe17fc0b8832f06660c4430380c5000e03548ae84af0436442c7c5817f01e217540a4800500be075c2448bad17462f747b28bcc82ff4bfc28d85d5000a0d5c18084a7094626dc0a4899703ae12240bf40f1800e03548ae80c50a2e146c01d804925fe3df430384af02e20c442ea85ff00b60d2c07881e709da06ca10dd2ff0a3605c418885d5062a0ccc0b7834b0a2e275c1cf8acb0b0a2c7407881b303cf079c6fc41b3860226dc0d941e79d5a3d0c6db8ee11e9e0adc8cf41b38a361754078835706020e64251832b1a56339c6888335197103c67888d8f1e0a250c73d40d58076012497f851b02e2145c7be8607065e17fc02d834b0a3a001c2668f9908721862062c5170a3600ec02492ff1efa181c0b7805b06961474003917524263e62024c03b009208cc18c806b01e20ba412c82270796494c02d834b018a129c29c40c580760124119831900d603c41748259044e086c1e5404981e2016c1a5806b0076146c00380c503ce129c25091b30b6206cc024863b1f7203ac06a8601060101260d9805b0696079c024838707d106ce02d834b03ce128428d84a700d603c406291b30b6200ec0b4816504ea06cc15480d5206a18bc18041e7807601241bb80c500b60d2c0f384a304760ae403a806b01e2001401f82c7a4da14ea11dc04900d6016c01d800702ce059407583e90c7609da0f3c377018a012402d834b00d600ec28d8007095a079c0b3816501d60fa41f282770996189c2f2909c83cf01ac02d837700760ae40b4827503ce03c403580c5000a012401d8377057201d401f926d02d214e41fe85650c5d031602d834b09520ddc25590cf018a08ea078c05b069603c416380c589560312163c007007603c40b2805b00920b1c1f48167069601ac07582770bce18ea163c0f100b64cf2078c05b069625dc078427d8a360b1a078c0f100b60d2c035851b04fa12a425384a105520b1e7e082568577185c2d642a980d600ec15c816904ea433c28d85b1021109f6035803b01e20ae40b4827500b6079c13e800501e2012401d82b900ea0174867805b069601ac0038fb90552128c163812f057e09440bf83bd091105fe002803f00ba05fc15d812d07320cac7508b8c858f001402d834b009200ec07882b900ea0aa4251806b1f7209f401f805d077e433c25784cb076e12240bf82bb058e2f0c096c7eb10a622bc45a879707fe02f426d802f02590b1e5d08767173d0ae6024805b000e0f942658dac855300ec154806b1f720c0413e805b069612b421580f100920efc867800500ba00fc5a782b904a20aec17182c71ac2364c8fa8cbc858f0b1c16942e38f621edc023878685a72dac4ec8b68858f003c0798d2f129a347a15dc17f17462c040798b9a85730b8c22042a98076012418c82a884fb03c4867805b069612ac11dc107036701ac28d8f930c5209d42e9410780b60d2c252851b095649c42d8806b00763ee40d9826f0576041c16383568367146c2d88927116e1fec489889f018e060e2cd922681e3016c1a5806b0076146c1e5824f01e212ac252825102f716c430c410787320dfc136894317ca093499288b481e300ec11981210246012402d834b01e218044b2810681e3) (ReplayFast.packedGroup 6 0x3165238187171209943bd406b805a001401f805b00d6035c0788fe3045e0ce414e81dd0206031447587c7115e1fc43cd8895008e02ec0c381751711031602d802d00d6035c0788005007e3f8c14e822f0672077408180d50fae1eac40180c5114e08547ed40d580b600b4002803f021e01ac06b80f11fc609fc14e822f06720774081815f027618d42498109043a1e1c17187bf042a0eac3e181270fa6139c3ed843501aa165c3ec421d805e1e243ca80bb0393061c0ba8e6f171207346634187971a332c0e68cec82eb099c13484b882bf1f043cb87eb112202ec3b7410982ae04e42498635027604243c387b107fe02520abce6f165e0734578413996662d240e68af48213099c1348ace8207001401f885310ce215c28288510f6e12cc5858b0d16220924133873281e3001401f813b109220d441c87b50f1a1f8431a8293005e0ffc927809585aa0854023809515e2090457a40d7805a466a062c7ab1006011c0ed886680d714d4016c0c500d605940b3810f02ea00ec07081c901e200b428b8fa509360d2c205839f0822146c0ed848901ae15cc1228b1d086a18bc2d783f908ea11dc3108d6d087e31e448140d78076126c1a580c500d605940b3802d02bd01ae0e4806b01e200ec24d834b082200b446e8175018a038428b8fa508160e7c1f6837b00b6146c08490d10c0a181c18c916d00ca01fc8d88619091213f42c98a3d269e13bc27d8475020647142a8827b0272055c12c8bb304fe22c406b88968213126c1a5833b067204240c341c981e2024e247814680d703c4016817500760314070849b0696102c28d806b0bea16bc0498123028d024e0ed85171f4a0e7c244809303ae143c5c98b8f172a0e9c42c409388463e7a035c0f1005a05d401d849b069610447d2851b0a2e15bc049806b067618642d884232229055e09d87ab0f0e1e7c3ce849709ca055a09cc1030ac61e7c1c9879c8207242c1c988fa81e3001401d849b0696102c030805f05d200b40ba80c508223e9428d85171f02076409c821f02e615cc11983cb0c5e3f1423a9114805b145c01d8fa509360d2c2058411000a00b402f806105d23e040ec8139043e05cc2b9817f046500b60ba803b018a145c7d2849b0696102c1cf84110a36076c078833b005a15bc0498619086e16942448103163a080c0b290d10c0e13347db81c90a9e2f4a0e4c85b10ca154c435410383b60872016c0f106760ccc0ed82a102ea00ec06280e10a2e3e9424d834b08160e7c20885c51c8605fc2c9857302160e3455e853321de040c8bf810f21d62e9c0a684890e7e08ec01681c881e3076c15081750076031407085171f4a126c1a5840b073e104408481bb00d6171418c8e4302fe09642c985730c2e4c440818165028e122439f844701e208ea035c1db0076126c1a5840b08223e9428b856f00d6024c03f8b1d048a122411982ed029509160ed8b7f17b615549018bca81e30a8401d80c501c204240dd81db0a2e3e9424d834b08160e7c20883191c86096430b80f1020505d601d80c501c2145c7d2849b0696102c1cf84110a3600140ba82a1136e46cc03084bb22e20944244832f05b617fc2e2817f021215cc0dd823b02064c440b2850101e3445c22680f084772bcc57e8b0100522bea0bac1750076145c7d2849b0696102c1cf84110a3608ec2b7831904ae09142d691132192430a122c03b09360d2c0ba85171f4a104411d856f04ae1b7c28d80070b5617d4213838308f108ee01d8fa504764a5403f423ba3a205ca0bac0c502ca059c01d85171f4a126c1a5840b073e104402d851b000a095c25d81ff135a15cc0309171091205d488885ad0c5e11d44e341758a2e15cc28d84350ba22c746058bdb17fe00a4602410383b61edc3da87c901f61e1a062c0c506760d04128803b093603147d2833302ea09ec0b8833b0a36040c0bf91110c32169487591390ce9075e19582f10fd105fe2e2862e8213126c083c38d0695040e01d849b069603147d2833302ea09ec03f80a7030903ee0258bb3088d031601d849b069603141c1847e81e300b43ce40d58fb2491c3d840d38a36145c0b786012592431a062c03b09360d2c7d2851b0a2e2a3c035807f02de1804964860709920e0c9a3406b862a080202dc03b01ca454c188857b04f2016c7d2849b06962a3c209820100fd016e01d80e504f20c4413a82970b9214ea024c3d706e900ee01d805b00d60d2c06284ab00920c442f382768093035406980490076146c00385171f1e03ac97f8f7d01f60f7c7d340c5807601ac069863b1f720354024805b0696001c081825701e212a4250912f0cde031419781490211040e01d806b01a618ec7dc80d50092016c1a5851b000e145c08181070c2e434412885b1094a3e3c07583df25fe3e9a083c51b000e16b42d784a504a20cbc33740f1807601ac069863b1f72012402d834b01e2040e30e80fb8a2e4bfc4c5817081e3035406980490076146c28b80f101f617fc302916d07be133207dc03b00d6034c31d8fb90092016c1a5800706163df4081866e81e3012459f837701a618ec06a805b069603c42568103020d03c622080d581a6012402d834b00d600ec28d80070a2e10948ef8439094618ec7dc80eb0cde4bfc7be832f0d85034e02d834b090601ac01d851b000e035406780f10b6e034c20c915d2102))) (q (q (ReplayFast.packedGroup 6 0x1c747f9803b013e126428d849d0b5a095c07c849f018a0c649458483005a01cc19c827f00ea033c0b281490586075c2d3861b0aba498476b8d2d04920fea03ac03b013e126c24e80930a6a00b404c80c506324a2c28480750cea189c2c240f9805a024c04c81d90076027c24f849d0126126c38e80b186723fca049c1db0076027c24c851b093a02c42d680c506324a2c24d849f005a01d428b813f04ae024c0eb82ef01f2055c2fd83a3232a13448d6885710ba219c3f185b510a104fe01d809f0932146c24e80b10b5a031418c928b093e120c02d813f006603e40af87b710a621a442e88670fc6214414285971d0609a43af415f8076027c24c80c506324a2c28d849d016216b424f813f006603e40eb84d102af332476b8a35113504fe1e5814a81f3146c2d6803302bd02c601d809f018a0c64945802d0936127c24e8499016203e40ab813f05da0b9c30b815f83ae034a0abc2eb1fe903e6058802d0076027c24d80c50632127407c82e7027f0964116853a82171f040be85b881f300b403a8517018a17d41d185f70076027c18c928b093e127424c807300b6146c2d880931096075c21a92ff019e11bc317857324a618340858269117e1f0444888b50b361cca058c02d0076027c002850900ea145c06285f5074646542fb83192516127c24e8499090601cc02d851b06820ce413f80b11fea009c8c7829d0b62024c30681d7086a26ec06992ff0c1e212c067846f1dae1ef407b867f157603e4134810b998a349c25e8d2e81f31fac31f88ac81a7061c696885c818b00b403a851700e615d401d809f0936142424e91590a69027e016834b0826105404f809d01f1029e0bf8534805f001c12c8ffd049e04ba016c0c5007600bc24f834b01c200b429a8185080e15fc1ba80a708f601fc06940c5807600bc07085d880d7444428d851725fe3df42ff402f805a00ec28d8517005e01ac172813f0542127406289b7069648a42ff831902fe45b40858258827f00b4002803f00d604ee74f8ff281e32dcc5bb8269170501ae017802d0076146c03582ed01e208cc09d90eb02f6025618c849d012904ee017806b05da186401d802f00d6453c176802d0b4a0534002813b2012018209dd2530a6903c60178b3f00d700bc0168005007e00ec28d8517079601ac24c834b01e216bc15089930bfe0c648b6817f021606ec96c40d78932035a078c9ab007501ae002803f0076146c28b85b30292264c19d83390bfe06ec035402f805a001401f803b005e017c02e80f1045610340ec834b0672127416340f1883603c208dc2a1060500ce28d85ad04ad00be019802f04ad035e211843a805f00cc0168005007e035c01789b70a7500be01d802f006648a40168005007e035c28d85170bfe181418c916d0a72046c2d6914f222604b6203840d073d046e24e817f0696159c08d40f1800a04b2019c03301e20014016812d807e03e629a80bd854247ca019c02f0076146c28b803309320d2c203840d073e10f48898443017a16bc30b90d10c0e4bfc8b68475230a01fa05ec03b0a2e12641a5840d080e0e7c889851b0b4a18142fe830b22ee05fc2b3807e806702f40e2803b0a36075c01985b10a1e12749a284888067146c28b8033065e0c2c18c86c28067075c05e81c500660d2c20684890a1d00ce017803b02e2033c05e81c50066016c016812d093a075c142849101f219fc55d81c50392079a078c02f005a00ec199817301e208bc112807f080e04e61a58109893a14ea078c02f0676434401d833302e6001405e802d007e111428d85170a6a12741a5804902162f4c0bf85ff0c3216940eb933109a22c3c677837d01910356002803f1fe502f60ed8033005a001401f88570fc612cc07880d704ae035405e8ed310b903c628280d5962a1494585406b9c8614ea019c02f005a016c3e080d50f8e1e1c1ff87b1000a00fc09d804700d6035c3da8f95050600ca06bc29d097606ea035c7870f62011c10a81c50f8e0ffc002803f02761efc06b8f950f6a01ac0dd833106720a840b990d10fae01943e1863501221964281406b8676088486887bd0f8608d45e7402f805a001401f805b021e01ac15080c5005e1f043c387b10f7e0a0416880f1038a085402380d71f2a1ed429781bb04421f5419d87bb0c6e0bec3bd834303ae11742a440f1805e03560ed87b6805f0014016806b018a00ec01f805b005e035488880f10bc60a84002803f0206494c1814103800a00fc42b885109662c62078c03b093a0a84087805b174e43ac24881db08fa214c42887e310ba033c14282d10d21035601d849d06960fb4150810f005a001c2e283191c8605fc21a85930aa24a1496c857f08f249b40dd86690fc621a410483bb0579031601d849d0542095c4db82510b52444419790eb012b17140bf928508f100be24e834b07da0a84002803f027600bc44a88910fd21e5410d8285008e00ce5228094805f0a840878005007e00cc01787f1008e1e6a017c49d069607142448403081a0b3c14583ed0276057c24a80c5005e011c09c815716361fd4400826504d217144a48806818b0b3c08787890f521e7c05d8637030e12fc09387a709aa13947c8813e80670b3c1458005007e03540af80d7006600bc3c68789037602ec10480c481af04e4577824715d90356167828b115e1fc43cd80bb042a) (ReplayFast.packedGroup 6 0x126424f8055093a00cc07c40a990da2264036880e8127024c01680830152186401680830126145c1cf80a905860cc44d4830d0556014c01d851b0bfa444c4c98005000e018c04a824501ce122422c8ac281530aac029802d0076001c002833b06720b6c16f8063048a12240568a650152263404a877d01cd02563b480948127014c016813906760b7c04980f6827300ec016805305860ccc24d81491fa603da07cc0e7012b075c04a40f7810600140318a3b00d612245bf40959a0a339c67b8cb91546305a029c03b012a014c04dc49b08260d2a039c811116601b4437405383b6025403980a30076014c0a9853480a7076c04a8073014608a4029858480af31e40a0887680a7076c04a8073012e026c01d80a324a60d2c24e853b0372127c02984990066075c28d85b100ae26e42418027008a00b47c08d2924a2121c162856501ee22644078897115213cc19440f781f203dc6668cfd0492344a07cc7c70fe2056447140f79bb2050c34786930d32195c07b881d10f6240c465806d09e6044497140f786a605ca04dc2030ad204f2039c07324da03dc07c407383b60254039897b027a026c09c803a82a712741a5413d82a6080a039c09500e600b401d81e90696127409e417b82be337a0b9c5e111f9057e68881ef19dd01ce372807281f303e4936415786ea055c0af817306fa315c0bac1ef18cd05ce62c81ef18d1057e474855711c1056e2958c8882af2c1c0f78b04812b00ec04a849b093a001424f803f027b04f429d41538a36145c2b093650c56494c2b7413d89361274936853501ef0ce46944095812a494c17580f7265a04f209fc5291e6d04f628b85711f6610b40ec4125988607bc620411b98e207bc63040f78076025492980f71f4a0bac29c822703b103de04a82eb24a600b403e820300d603dc58e8c4f18be31f47c081d91f8a0d04113815b04ee329c1348797117a081c41a40f7812a494c01d80f7023614d207bc09506960bac929838d01ee00ec936853702373e040bf40f786820762062d36f00f902960a9861f105216ec408409583b600141a58095081a26c482d4095869600b401d85171f020254049840300fa15842b99009054205fc25a409583b63e0401d800500be0ba40ec8227012a027c0bf8536813f146c28b85fd215a17fa04ac1db000a017c17481d9085a0d2a049d157007501d620183e908d60d2a039c11b0a6901ae092881b0f3e019c43b405b994a14a4627402f991214ac627402d80d600b4002803b00e601d404c841314ca00bc04a84c9012600b4039803b005e01ac03a8095000a0264284841306ea132423d81671eae299423c86df01c2048c28b840f073e016c28d9111163a174412289b726b6075c2838d2524ba34c204ac517000a0264207839f14ca05bc9af817322da133488980e10ae60cbc1988b1d08ea051c12881d7198233dc68282b7018901d6039802f005a001403a834b081e025403181230511025603980951f0205ca04ac02d00d600ec03a834b08260dd4052802f00b6146c264847b08f2059c04a85f505d617441508258812b00ec03a802d0696104c01784c9082a4444049c0950a6901d6022806b005e01cc02d803b0a36001428484830932127424f849b00ea043c2648123013e033c0b3809300c6422c013918f0dda075c09f8435137204f407b87c90fae1ec43df87cd0b6a1f1a09ec67f0d062aec3b1813d0fd2200c2f087f6827f06e4243409f8cea18042e8409380ea01ac502809280eb00ec24d849d0a1201ac039802d0a2e4d7c0b9916d0aea0ccc900406b80e600bc656802d0076146c002851708120d2c04c806b02de4d7c0b9916d08d211b419785ff02923e2c1f483af00c501ae002803b005a01cc2048099069600bc28b84cb02460f9c997846d25ee01ac4bf857124a6267a017c073005a00ec01784091f4a0d2c24e8075013e1b9429a4075800a00ec0168073005e102404c834b00ea145c119805525ee0e84236932e813f001401d802d00e600bc20480990142027c1a5849f231e127424c80750a36001c09782e11ffa0a740bd409f800a00ec0168073005e102404c834b093201d4003851b084e127c24e84830a2e444430283cb0b5a0c6497b82051ffa00cc237846d03ae18bc1f285650742015c04f8ed71d06290452481ed182a253c609409f9412157444d40998696127c04f402f80ea00b401d802f22220c6404c834b0826105419280a6815711344794099805a01cc03a802f22220c647ab803b000e0f2c6d680e10a36145c302800508de18bc2b986e50462463c0dc8ffc805f01cc04c802d063200ec7fd8075000a02ac3728231231e06e4017410b9a5a10c42198ee8815702640398601005a0c647ab803b0a2e15cc8e2817f08de04541a540998a2e01d428d860701320d2c0168415082602ac7fe80f9854214d2062c1e51a7102ae20a8413045a14e204cc02d00e6145c28d860706163d5c01d8ffb000a142404c809f815a02ac116918e813301d4119800500e600ec28b851b0c0e0c2c7fd84990a124b24237849d09060e8c087805b0aea024c84580630216463c92986ed163a075c6828d3904d2339a049c509076901d6039851b0a2e05cc8b6830b0c0d01ce01d809f0126127c24d871d00e6127424c851b0a7604ec7f185b106721862039c03b013e127424f849b0126)) (q (ReplayFast.packedGroup 6 0x3e640788510fd2228c0899242817b45a42448257017a26ac0eb849f069603e41e6889b180e225c5d9925a81f335b451b824d176102f624480bc814f00dc01d80331f4a00e4029802d000e029c1a58499093a127c073825703ae02f407c817b022a48dc08d8353009e215a08dc257112e22c40c188fc822b37643f840f9909e1f940278874817b2e642948b86814f102420381e90912091402b884f110a21d42a58a570179015e2868b7303de2dd201bc039007600cc7d2802d00ae00dc884807300f6029c7f181bb1c860ccc19d80a98c32027a053c03b1f4a0ce4150814b0a6a401420383e680e708840dd8331040100de02b851b0a2e06dc0398037040101ce01d8057000a00cc7d2803900e6102401f82a3080e1424843802d00f61da401d847707d640140a340a59c3607b4704409583a6073476d40759016019c3c740739f4a0d2c24e849f007e08b49004057807600cc7d28057093a17ba02bc03b00663e9429d4047869611ac1f14039806600b400384030072011c0a383b707364c3a023c039007600cc201834b093e12747d2800500aa00fc7f9802d06620d047b78046807300ec0198fa508060d2c08483bd0076100c1a5849d1f4a014c002803900b9011e01d851b22c201d41cd862f213900e61169070806700b428d85170066083401bc32f0c324d92019c053005a020c019810f006e00e4039884f101a21dc437879102f20bf427983f5042a058434f86990cb2024402387e5012a015c43682cf05021c5c52c8a4f0492293204ac86f101a001c07387bb014a03440e68c2080e700dc016808300e5015e1728b4c807300dc0198a05005a020c01d8007007204a404d837500ae0254039c0730125025604d886f10e208d443682e51d3e094a02dc175191100e60168083006600dc0878007057e00e413f82a1012a016c5a680e7014a029c039c52900e5029e0168083000e039c0528053109e203443b886f014e22243dd84f30c6a034441281cb184102966208c4501264a0c60e409580720a840168083006e025462880930b32222204ac039054200dc019802d0106014c04a884f101a21dc43780a711124af416784f30c6a0a8c41287ba812b0504124807280b700b4041805310da2264407889110a2229c049817905fa13cc1058635229a1a7c34c86c50e2e0b5c0e588a903ee17dc2ac88aa807300dc019810f005a020c02989a91ffa08b4118803900b601cc0498249114a226444890831065024e0928c4e80e7046c652405b909e203443b886f10da20c4442817905fa13cc14082cf25461a640b04039988a050495e886c806f00cc502802d010600ec03580370126015a01bc02d00e600dc11a805a806f00b4039806b0066020c0298037101a21dc43882fd014a029c04a803904fe0a044d480a8814f014c42782090426085c7fe8831110a06e437240a5805a21dc0358a0500760f241e3809b06ea04fc71f4095909e0b3c02dc257015100e6016880d09e605e401d8b61111e43fc2fb85fb0b8a026c4458881111221cc31984d307e2124c3754037805a01cc0358033140a014c01d850d05f600dc01c881b1016082c02d8809033a3a641e28e910127026c1ba405b80a600b4405806b045a3ff413f82a105460a7441487b3015218d40be8497059e1c5c7ee87790cae029441690ff0bee16dc89a882a80731434016807300d600cc041805300da216c01c805b1ffa0a8429b81b9022a02ba02dc50d00d608b46d1883d015206740c48e08807300b400386e504623ff415081b90a7620f401c819d01ce1f2c0688d6e806f016c4094033805a00dc019915b00d5016e03688c8806700b40418053027a00cc016808300a6016c04a8093109e203443b886f09e608d443680a7186a04447d787e4814f0bf40bc82c9056e30cc6188a4b02c2097c0e390208127024c15b81ef186502564388b5503de024e6388529188500de019802d0106014c01b80930286025402d80a701f2216c43b88b3037a08d47378899033a0a7441e4143805a020c029813d988a0504632884f039e31ea04ac033006e024c016808300a6025405380f910b621dc40d88b3037a08d461a88990222094c17287f481f3237407c8827126e219445e888502f213cc17e82870592082c0de832d1cde1a84133816281f3155c4378235017b095c43640a791aa21c42ab88c8812b30f46378c4f194a1aec6504093805a020c01d82a11c862c7402d4037806600b401d806b013600dc04982a11c860c6c29c822d04b1024e01d802d00d6026c29a4037807600cc016806b0136146c28b832f006e0b9c05385fe806f0ce419d803b006600b4035809b06ea01cc041851b000e145c0548535093a390c05e834b0bfe2c743038539081e035c1768037073e039c02b8235012900ce016808300a600ec0028033012603e458e830d02fe0b0c19d82df00c604e451d853482730014031808300d612245bb8b8116e22dd45be86bb16dd03e604180051326018c532806b09122e042948b70812700cc049803b076a103458e830d02fe4022049c02d0076146c00385170cd20e7c1d185fb01ee4d1458e4033805a020c01d851b000e145c04980330cd20e8c2fd80f70696103c0358ca1187a31f46378c4f0d76329207bc49d093e174407386748067024c155802d010600ec003805b00d6103c84d834b076e) (q (ReplayFast.packedGroup 6 0x2a2031c0070a3600ec0168499009e095c24f81d7006e0524875806301ee053424d849d007200cc0028fe3007e028429a82591ffa15a418d406380c600e428d8517052e3f9409f85fe80c7013c12b803b0932127c0eb8037093a00e4019851b0a2e27ac04f857b052e1444361404f809e018c01b8076808f02c40234037865e00da03bc61900c6013c28d85170bfa45542ff4063809e00e4019802d0076001c28b862b0c4e4a3403b806306820ce4151810901ce0d2c071849901570524875805c80c700ec019862700ee018c01c928d0c56013c029802d0a36001c28b80990932127c24d80e71fc6095c06a802704b214d416282ed0aca159c30280fd0cea132405580ad1a0e336467c8cc31a66489c7ba40ad81a649cc2ca88a68157217440e88b50f9a21ec17e820b01e90266190834a80ef0a8482f4063806618ac02782df058617dc01c81bf215a0aac313928d0076014c01684450a36001c28b806306820a8c08480e70696038c24c842712d2044c33a84810aca259c1da8a57024a02aa031c0330c4e00ec01c851b000e001428b8ffd044208b411785731f4a3f8c01f849f250a11e44d58426809f00e4019802d0076146c0038099022a013c31385fb015e4a3424c849d0936039c213805d851e19d2027c099007200cc016803b0162127402e8309009e0a5c05691c6809f017401d802d00a600cc01c8099037e0454058849b009e0c247ab8077093a035424c851b000e03dc33489cf05860ce40dd871d232a018c09c405d807600b40198039013202c424e81150a36001c28b857500ba0f8406b833106720a5c16180e70ba2273c24040d78066145c2ba805d07be00ec0168053007202640df81150162126c027849d01aa12640dd871d232a04e40318fe5060e02b64f5827480c7146c00380e70ba2046a02ec517006615d401d802d00a600e404c81bf022a02c424d80050a12013c24e80d50a3602b403180d7065e186402e40d7800a014c01c803b005a00cc04c80b10936045424e80d50a1206fc02780ad00c6145c2b886e50aea146c0dc825905c2017652f85fc809f126c24e84990a12146c003800500ba00fc0818fe3052e039c2e883bd009e046c47940b18a2e0d2c09480d7016104a61ec84630189045604c8039006600b401d8517093e0a8c057915f018a4aa42b880d786123e6a057c039006600b401d862b0c4e04541a54099807602bc023849b093e127428b851b0c0e17fc003802d025200e402980d701aa026409f80e70276050c09e84cc828700b401d851b000e19a41cd80f6827f471c1978618813300ec24d849f093a142401c803300a6001428b89eb08ce027c30484cd052e15d41ef839b0376018c04c803e808f00e4019802d00760d2c023832f06764dc4084413d8a1212742338469076a04ee13c8257000a018c08d813b1195046e002806304f2095c08d804f10a6219c0c18850809f09e412b81871d4222443f5804f1ad904ee42e889b116a08d40c34139800a018c42e87f711e6013c28740af805a00e4019803b0c56189c08a834b093a126c29a803b005a014c01980390c56189c08a834b0932127424d8007238e127c073825701aa04ec09485650ace19d43348083037202bc1da8138827700cc313862b00a600ec28d800704b20bbc29a85f50aca109c33a40d5868208b406a411582120d0419041098a12471c003851706420a8c07380e3250a11fa07ec6330c6a24f2071cfa50936026c1a5807d082207fc2b94039807600e424d834b0a2e3e942088033151e00b49a085731f2e0c82069c59f24e502f68758148816315c4053c4070ae9027e28d8970807300ec084803325b20d2a01bc2ed013d00ce01d80330bb600dc14b80390696126c29d4039806e00cc14b803b0bb6061201bc03b006645cc01b85db04ba014c222851b000a145c01c8333067615ec13b80e308de11d423b834b01620aac1618619013e17f425784cb087e075c0538ce300c63dfc06940b1806600ec8b980390676011e28d85170d8500e601c85170a3600cc12c83070d8500e6019803b0bb600b428d80070a2e0cbc13a827701c611bc23a834b008e0b841768607025213340538038808f00cc1978277007609d4237834b08ea038c2ed851b0a2e17f42ff82bf099a011c053c40f08160352023c03304ee00ec13a846f0696038c2ed851700730e7c7d2840901a900de01d851b0a2e368c14a930b133a094c2e682e70bfd00ce0298005006600e401b806100c6102402383e7200a00ec0a48b3f065e4c6404f4047807600cc0028053007200dc03084090696127c24e8fa50e3a02c401b803b00663e94002805300720184204834b093e1c7424e80bd027600cc0028053007200dc03080a7000e00b401d84090696127c073849d0932018c7d2844502924014875804712d218bc0898b19022a0aac07e9261024a093499241259d0649846968be502364aec1248811115e3dfc53484e90e6903f642e887b103a22d43e6891b123e0b3c10582fd01f9045600380e7026212bc08a885d10f622d43e6891b123e288c167820b01fb16ec31a80fc822b3b5c50792610f7a03cc0098fbf17c9044e00380e7101e224444d87bf01a2283a05ec037007600cc7d2800500a600e403084090696127c38e849d06623fca053c077040500de01d8053006600e401b80bd014d) (ReplayFast.packedGroup 6 0x12e01b803b00ae0134035802f805e00dc029802d00760d2c076804b268214e2025c517073e080c427887710ea22142a5805d06ea0e1404d804a80d70134017803700a600b428b834b082a045c206807d073e080c025404d809a4d14026803701da0d2a026c037005a00ec02680c500d6026c29c406b805a01340628415069501361a580530a2e0e7c2a8802d000a0fb42bf86df0ade15cc3158f9726223d5c0ff827700c2082402680671016216c3c7886510b2214c279831d01e20bf434f848902c2043c0a540679b3e07340e78b7c809700140308831109e21d407d8790805f145c0f18063005e4a9c2b9402f805e0d2a01cc2510b6100be01681e300c6020c01c803700a600bc20680ec805f001428b839f009601840518413082a055c0174063806e00ec02bcfa50bdd01366218c6b18da49745ba403983c600dc016803b00720d2c0238fa525b1011e28b8573082a01aa01cc04d0a1a01940f1803700a600b4002834b00721024201806100ea0254122403983c601ac20987c4806f00e40f18037005a00ec22280070a2e0d2c0f48141008e19a44c784af0996018c049805700ce1494636406783de149462e4057994231bc64d80571879018e0038669028200ec222850d009a018c76a8fbf00423b0a031c1ed150e3734752805788421c4c7de404d8a1a0292023c02d0072078c1a581e900a600dc00280470812100c030804b00ea14342aa80951cba074470d404b83c6024c02680570092216419383ad07623212024c1cd03a631b2023c047005a00e40f1834b03d2014c01b803b000a01241bd809b081601ac0308093009a015c2ab885b258e012c478404d9942326492e82448093011c016803903c60d2c0f48053006e0dd4024804d00ba152c03181e300d601b42078818809b00b4029803700720d2c023804903c60134035850d081e23c42a58edb03da3a92026c02d00a600dc01c834b008e01240f181e9009a103c478854b18ba31b40f78ca0809b00dc016803903c60d2c0f4809300a6011c02482110aee0fb420b879f07760114048866d0e9e23842928fd68093078c0f4880b10b601b42ab815b0125011e016803903c60d2c0f48053006e0014024806700e614c4203841506ea01ac0308093008e216442d83270b02475402b81ef24ba31aa023c04d11e2011c3cf407383c607a4002882710ca23ec039840900c2011c3d44073921601b404987510099019e0f181e922c21034205840f121621941ba806b00c7013404940498066014c1a58039006e00b401d80070cd20124206931500e501260f181e9000a145c1cf8409080e018441388650f5223ec033804b00ae160201cc0330076001c28b8039009219a41a58063025a2212031c34b0aee01dc43b8fa5079e018a03bc5770696145c1df839f00e7102c1ba806382ee11e2024c0530072213c01b802d069607a40248413081e10542048875110a21dc1ba854b00bb01740318f3f078e3cd2031c3c9078a3d1a02ec04d189901260f4884f00924584205887700d60dd40268c4f18960f0c624404d809a31a40e78c8e809b01340e78c6f078631aa026c981194101263c8884f000a018443a804780962ecc9164039806e069c0198053005a00ec222851b000a145c101822100e60804197833126ca0d2c9a08049013a01f41df8f63079a44b498a853500c22e9c4db814d091201349088e6f179a2f240148bc6806f069c016803b0a36145c01b8039077e02c41a585ff0c0e04a4204840708060f44257857103c63e5c7d2800500a60184019861700761114942853502ee2e9c4db847921d605342448047009a484465a8f9d178d013e15b9016809b2f4c92d8b90808f2e0c5bb8b7316ea2ba45b74039806e1d141a54037805a00ec003862b0c4e4a341a58037044243c40ff804d2682012415180e708fd00de1a58b21005a00ec1a581e90066014c313928d0c56111400380051f4a1594204840307a20f54030847908fe039c151803704b2185c0238489139e013c287934f17a600e42fd82db01f201548c88b71048e2dda02ac01d003e29ba01cc02d139e00cc029803b0102108c01c404f90a6213c03a80f0808f00cc16f81470992020201bc007005a4a3401b80e68073490c02392410072113440c4047918a232c46c92ab118d00e6088922b248100de15181b7021900ce0198037008e189c01c8341013100e601b8039006600b401d862b0c4e04241a54047807200dc019802d008d00de0278257007200cc016803b000e001424c849f0936075c01b862b0c4e471c0738063007e08b402a90f103fe19d404b90eb028d0156029804f04ae00ec24c849f013e00b403b8063004e00cc01b8627007218ac8e381d700aa017408982c50179027e42887b70186217203bc17902fa1eca031c007005a00ec24f8033006e189c01c862b238e039c02782570932075c24d849d1fc60ce4055405d806600dc31380390c56471c01d849f093a095c0168055101e224445387bf10da0bf4068863504160dc202ac007005a00ec24f8033006e189c01c862b238e039c02782570932075c24d849d0906001458c803f00ba19a423290eb028e2cfc530805501fa4cbc03187c10fb21f343e486150f75018e061881d116a238c481887b123a0bf406883f100da0acc96b4037809e095c01d8499093e075c01b80630662))))) (q (q (q (ReplayFast.packedGroup 6 0xd3c0f2835b03ee33bc763824721820422163c18f04710b1668a80fb1a210b0e01089de857f014c2a0834f03ee15047868109057e042400e8652857f194c0108cfc857b14ac2928f2e850b14945ec41e1848e4bb208ac115050a0af42958bd117be2fb4262866903c202d45f88f6517390af614280530a56379c29585410ca604240f38bf4850b045414280190c9e1af429582bd039a3e1c4f98ee91dda13140f042bd8a823afc2c8805d0cd10a16029852b0a82006432981090c9e1af41a782bd039a27cc14242bd8a82194c08481e71d8d0ae679381dd1e490ace0fb8d148553042432286a88503149465141158a820d3c08a82a903ee0a045bb8b8304d23dd45be4281869e150408a82a9003207dc14081dd056643a44aa8ca88567149463d42a998ca2dd400c81f70c9e31cc36682690472091c60742878a4a340a08ac541069e07dc08a8287052647f4150c52518110a4e2928be2850f09ec08a428583ee3bc208ac52b00a60d3c758823b050a0a1c75f805b1d863d6c1e48c11022a4042142c653069e0a1c2a0834f050a0a3e0fb8ec6851b14ac145c5251d810a262928b7c850f07742948ec4850b1be44e683c91d850a0632786bd050243a410b8c7c850332047ec8ca681330e24284809884fb14945af405384a609f40298013004215041a7813d04fe14a45b1405380a6094c4b392130a56016c32786bd2096085c795427f93860e1c2848967013302644ae427d84a6484c13e89670a820d3c09e852b00b614a485e8bf284fb08ec029c2532426259c029852b16963b0c1278c6680a7014c129895d069e150409e864b159a111420c827d1d8a1bc420e427d888a28c420e427b8032098a132c0190329098e0e689fa84ab07347c3418d93f6063406d42538a5609062928f168467008451542318a563c620cac52b17d1024e2958f1a80a715041a78233027a07a4118819524260d3c2a081e7027a043c02989c312ca05bc129824104f215441018ed91afa09a44e940538126014c120c5291939014e12086ad22ce300c7a88f291a5e10cc0294195869e15040f3813d032a270c4b2825321be3d946d8419584a609040ca42538a523c1a127c1ad0eae474a122c5251e05024e5f08f070126014c68042418c9e008400c8bec82932b140a4423b804200645e842338a820d3c09e81e90466259c2948f4c84670d3c2a0813d046314a479d422f889e3efa116c0291bed08ae0f1904a84530d2c1c1815a84473d7c7b486270a7a068c0d0825d03c618f45318574843b0f0c0e58adc8437073c4ed42178c86276c7af818d216d085612382388423194c53c4005800a40aa106c0051b5d082e002930c841300147dd4207800a446a102c0050ddd07de0028f8483d3001451241e7800a2aa20f2c0052349077600290d883b7001481241d7800a3ed20e9c0051fc1074600289b48017001400541cb83de0f0c0e5418384ba060a0e5c73b06c9072600283511f0a178c2c686bf08e201cc2e986290be63dac13a41bf835a06fa0e2cfcd0389071e0c89044838b438c0c1415b82b60dda09dc13b0a56449a0dfd019216d06f6229826d22ca284c88341bb800a3f9a0c3c0050a3d061600890b8809b013412885ca83073da47af836d233a068a0bfc17f1bc9026624e809882b7056c1ba417f8a4637ca0bec58f265103e600280f882f700347f541778b4200fa0bac4a5094200fa0b9c101069505c62958eee82c7091c8fc41618a56320a023c04700c1056e232868c82b3099c19b81a282af14945b341538a563b920a6c52b1dcd03a67c780e88297403c8009036829311dc0774147816e144c8824143880a3eca0a0c3d3069504fe0028ad4823709b408d413d800a3e8a09cc1391b3504ee90c8de8827314946a9412d8a4614842928e3a80cf3ac463a81ed1ce501260338b750092310a094c097257104962f89225093a03aa08dc15103da403208bce251b7e392c1a48d56822706941df8112822b11148ae411383c6403a088c4452029042e0a893348213113c4af41038992095207ec45101b903ee002875c81f3008c37740f581c205c2078c34d1f5103b614e926681c7126c23d40db83da25b206bd0950ca61be41b7806d20350356227904c81a70f2437940d18a4e3962065cce51c6902f68d38e3c816319e4057cb5701b502b613380dc8157127c38e40a983e2198a052cde90166366a04fc25d13ed026e83e8673019502668f1853480b7026402d8c56813339c40f681f11d0d025610f82231389024e2c9810a812302ec4e040778166482a03ac40d076901ce2c3912080d702cc910406385fe15e202ec0092109015e2c4911480a7005c18f404d8bc6161c2d682e70b95012e15b8236808f076c113905a80773a142928dfe806f3bac2928e20806717542e8934702a500be2928c86805b14946874007862a0c3c073400580760014019849d0a3612642d885ad0c2e126c74f8250800b014c016803b088a001428b80370096018c003802f073e0d2c20a8117082201841ba804d17a6011c02b922f269e111c1e2883c80af23c440c80690f39011e5e98517073e011c0e981d115923852026c80b10b601a43c740478a2e0e7c5e98bb3269e0f14478402fa68a001e1a5804d071a018c017804b00ca145c2b7862b0dbe00b40238f9704ee00ec0038abd20a211fa026c0370a71) (ReplayFast.packedGroup 6 0xc400d804901660d3c0ed8a05077e132c0438523189a2cec00a827a813300c48d440879c0200c600d8049200a28141df84cb00620d3c043809902ba0164295828b022a14946cd82851e55026650283bf0a820e4404c852b01b60424166845104ce1c144ec82810cf613a426781ed229a1a8c26141099b0a019c77589dd0ea6412a06dcc671aee3ac4228826702b2257c15f80d681330d3c0ed852b051609f40d6801301b600ba043c049140a021c1ee825280b3074c02c8208810f006c043828d0a5609044b389c30132277c084802f13f62d140e78d9a821331d45a8824f1dd9021e00d8049069e076c178819504820bc40ab81ad0042036c0b04049827a00c490e401b8036098c8028a0507a60ef200dc04905be04242a88087003628141df9011089e01241714109810e006c8028a0508060d9c1f4401b809200c46188dbd04aa012401881ed174a006c32786bd2232370a043c08703ee01241318a0502ba132c1ee8bb51c62388c722801b066a07bc6aa92052025021e0fb80490062098c50284cb077e021c5b881091761021e1318a05099607dc0248289010e15441ed82ed1c62006c32786ad13de0baa084c2df03da04247ad814f261e06ce1ad8c3a810f07dc101804904c628142658289077e08ec20c82df04ae46fc220828f03da194c084864714221c640a78ae303661074987806f088a0d14043895d16690a3e62882ed181a092c0f78a1085130efc6228e2100360d6c13dc1ed202e2d1c0844263809204f60188541069e36f4293813d1b8907de02481f704aa28141ee8e1283ef01246218e0f14860ba47bd826903ee387a12ac031009236ea0fbc58d05c106562928eca809301240fb8195140a0efc265815d0a8214ac1318255016609ec5f88bdf173a0a160f7828084f7006413d4255877e4c3c0a78165040a003413d8bdf04aa2e7213dc1cd0c9e404435e84511f0e3672131ccef1d62091c131930f016635dc1338451240e08e2131c14f02ca35dc12ac26708a219ea0cac1f7009228141ee8195003201240fb8a0507ba05742958ebb1e3207344ed423b8a820d3c09e41f78062098c018823b069e14ac0e680190c8e1ae47c385291bd607746f640498092095413d8a05077e0a141498541069e07dc14481ed026e0a82140c26708a2402a13dc03104aa098e2958ba884ab09545028049077e0064808844f04f600641318541069e07dc140427b80320efc808844f0a820d3c147425580620d3c11d8019039a098c32786bd1f0e30f40ee8529187d08ee0188dd28093012413d852b0552259c02d823b1eee09547ad8c2484ab2d143278b9d1b3a1af412a423b847635dc7618d1718cd0aa65f48c831b2a00645a28eba84f714ac7588ee517be259c00c8071839a276c77640498062012429582a90166281426583bf00e209ec5bc8205001a063213dc4cb140a0efc0388541069e09ec294813d191501c6059823b18ce3aec4b3864700b62b8c038814f261d0aa661b8de31752259c00c864f1bd61ab41279167165a255c6f7410983da1982024c52b1d622f7c03390bc8063014c20c803102120b4c024810f069e0b5c84f41499b96354a024c2e500a615040a4804905520be217ed1e71c610bd66ad8f651cb90426084805305bd042617a82e500a6042487482f98c9e1af47ec82e28213042470842f580a6012416fca5114dd086686f8d6080930b9402480530c9e43a435e8fd905d5021671883491aa9012601880530a823eac7094031810a0b940298541069e01240188219055207dc16f421980a6086401842ef869e03ea16fce3d06b6005407c8b40843338441ad801505bd00c62a080531e820d3c10c854100a63d04329895f05c6193c3568f7b04be00c2024c2e500a615041a7814900920bd48fe81f705dd0bd6623801b16e101261728149056e193c35e86af009227ca177ce3d00362f02171c541069e07dc1a78e3d1cca0774733421983ee314a018c64715c6194c3a190fd079207d4379806f006208640da86b10ef2018c2af414980a648fa042c2e500a60bbc0a48c471c62259c4e18e3903ea0b8c04282f51aa50216006846d213e04041c48043007e0dcc0d38085077e1922171c1f51eb625946a9414986b60b8c0a442f192ca270a177c2e500a60bbc7188a6f05e10bd64b38e391eca3842178c05312ce38e432786bd1fb23842177c05314a20522175c34f05d5052602982e502920bb432786bd1a360ba2176cc4912ce313a175c2e10b1a0bac4b38e6485d7392407d8e4485d3384c4b38e1a82930b940a482e7856e19420a4c2e506920d6c029810f02910b862a0834f03760b820a4cc431c26353c7bd825d04d2387c2c6814885cb014c710805323510b8e0068204821315041a78baf23b60422170c1f71c910b7e07c8b3085b7007c6064109821207dc70f4017976a005c667405383d2014a02ec5410b2201720e8cebf12aa43a479381d11e510b5e0f289e9017105d604b8174843714ac7768eb104363baa029c05305ab14ac16742d38a8205044cd839e85a30084167c5251e450b362928d9a858f0efc0f19210857f1b3c16342b38a5604562928eea80a7014c15f81150a820aa41a782430042007415942a982121b3c849411580a6045415f8541069e0b34154828f8a560a3a154c109055209a436781ad0472091c58742cd8a82)) (q (ReplayFast.packedGroup 6 0x14a4066864f21d2013c35e81ef1f7a3d540e48f52819b04fc02781ef046102b60ca80b50c9e1b3405685231aee2584762816103923b1a056c64f0d9a35fc4b081611dba072476f409b8482000413d805300e201dc04d8021003a004c78a8c1b16ba3d948878f24813714a416583451e4e46ac32786bd00ee3f6414740779d920d1475f407186b601c400981571d764cfc7e3407186b60024038864f0d9a12f47df8445206a03ec0cc90931e3501c611581ce80a705c4000800903ba08cc10d405184c63af2016cefd0a463b9a000c13500a643ac21590cf088a13241a8824100a201c4016852b13be01dc123864300023e243388525019a04cc4e78209029e02b46cd407793be01dc589402da1d610ac867844509920d440f281d704160034295802d048e190c0008f890ce214940668d9b0266099c85589ce80e30144120813500a643ac21590cf00e214ac4ef8109022a091c0ad809b25da2d640818b6482b70a146ca411593be2c4c0d681be8213277c20c80cf0d7e07dc0f0823a80e313241a881e5022a075c105800d0a56342c0ae8d9480a30a3400d8241026a014c0a690eb0856433c22284c906a201c40848287003a14ac5a881ad00a2361404d8a19049a0672084c01b026a05348678445021214ac5a88ee502061afc778906d1b09042667f81031a1200a4681407186a207940eb800d0a560424038405182ca074c104820b00a201ec163807c822b0e2c0ad410d835a004c87a4053831a0454029810d0a56343475f8b5d048e06b40d0410d848a014e08a8135048214ac0de805304fa06b403b8247156a09741338269021a49ec32786a50d9a43540cd410d9aee3b1c0b2901501ce11bc0868529053e452c7624077835a49ec321816102be088c68a405380a604d403b81ad037e091c14581a18c9e1a9435686cd033643540d041bf9a1633bc1a6864f0d5a42dc35482c480ef09045a58b591626091c8488b2312ca01dc23b8288837b04542958135048206fc13e81ad005a3ac4820927b0c9e190c37c81e303de1ab477681a3044609747789333037a36120dfc27d035a3ac4772834d0c9e1ab429490b7033b3bbc0ee8eec8323099c32190911ebe05d60c881a282a70f0c0f7900a822b09ec12081350526054c29581150a4a05842948d0f048e42445f781e5012e3cb46cd8f2f037e05d20a9c1530c9e149435686bd0a563b040e6819d0382064411a81a282a714ac75881cd0ca6193c85e870b0d7a078c0f781c11dda0aac0e381531de10a4e13d824100360a4c295852517de083478b4293851a14ac13f8293048e06760e6819c852707340228ee5221e077c77683bf03de418c85d924484ff342c88781df1a22057c1df85431a1d06fe2f1851902ca40dc03d83bf03c647448c5813d0c4e08020bac023229605d42e5419d8c9e411435290bd033a066a0acc1e320ed04d60ac802113be05640108019003a04d4168835103ca2e3a0acc52b04fe06fc00d81591432149409f8f2a82b33af41a8864f0d5a0a4c0f28b5b035a42dc0ac42938c9e1af45f581cd1f0e0562147cf051f7a3d2a0dfc241037e0a1413f4289a6262d92142ca9b02b509fe09a82d4837f09fc142852b16b23aec0df813f1e310a1609a82ca84ff09ec09a82410a56094c88781df071608341df815b04fd01c6758807117bd09fe75f8f2517da07340f79063075a3c8a09ac18d026908760ab8021051504d609d827b097a04d419e822f0a4a11140dd852b010e449479741bb8ca61c2c0cb85250a563caa09ac27b026a04ec10e8525045606ec2958086837714f42928589037614ac78b422b8a4a14ac78b90070caa3f64795421d84f6073c09d4199833214f42c481bb0329073e8e5819481b7189c2f180da829b149491841358036053400c802100263b9c00682071dca49645ef8b5103ca14640b88021027612f4120801316a200645ef821d1dda025c0a98ef10c4e178c77580730ba2073c12e8603026a41920a9c0291dd5053600d813b24b2054c0a6864f0d7a194c38584bd203e065c117852b077e3bb4778853d0c4e3bac115857482a749640a9827e8213077408442818b1206ea13fc52b042e3bb213dc52b00a7006c02942638a463b4212ac52b15ad093e05b9214848300bc0c6c01d004200b2017c52b005e0634146423b9b2a11d478d41f79a16343435f8cb2838f14f43138a0114b9054e0a98525069a07742948f0a82e314a40b841998a4a14a476e41978786473a0c1cf2501f63ca2053c53d0c4e029c97d41618c863d7c13481c70d510576123909082b304fc7904157832e06642e1413d8bc601cc81185d0821314a477740db8c76174422281828133097499540878a523cb2029c5251e3d0126667801f1c6100c61df8a14803707a400d80cb00a600c433480b7243900c616a801b869e006c0248a05200a132c1df803101b6021c0ae8059013238447108e39050a354a043c0db06ce00c400d8049200a0ecc50283bf010e38446238e2103da04dc71e82ef07d1021e01880870133026419a8dca81b700c400d8049200a132c502834f01b60f7402c8e311c460cd46aa40db8062006c06d81091c62311c7108d5312ce099c71c8f7b04fe427a084c0310092036c00d8a05077e132c1ad810901320cd460e80f91fda09ea084ce0f066a353a06dc01b0062021c1788e30810f) (ReplayFast.packedGroup 6 0x30e0008e20806b00bc2ee402d8266006608d802f069a07040e681c71c660d140f28019176e073c0168e530392257485184771aad00b608d81c71c6600b40bf81c1039a06fc017834500320d340f28bb7039e312c668842f0b6e09a40618d57006a1114236841d1f963f0c388823f1ca23f342e085d700ad073e0f6864f0d7a446472641cd823638540e3c11b0299070608d80a8837f00bc0bece551e39046e08b817d0236070400081bf075225740ef8445077e0e543838acd083a070e29181bc837f00040df41c1805e0d1410641bf8a462eea08dc11b02f906f62178cd482fb045c0be8001069a077c1df81bd01f638e40f785431c6d06f60008e3d005238da0bec1bf022f44f401d402d82fa00b40be81bd0382070c0e381cd1ca605f4087802f12ae045a0e6d0df23fa0726727910f1895071e0be8e14838706f40be8e32838306f40be8e02837b0004295817d1d01066670a8fd91c9d05f67ef810b805e042c08dc02f1525042e1678e3480a325ac1af403582ca074c035901501fe00d413b830f00f500be35f802f08e246d48eb402f833604fc0179281005e046c94485472146014400681d680a300040de402f805e05f408d8051021605fc86f81988217000402881bd00520bd4085417d8382046a017c02f02f907060df80011c0106fe0008e10823713d40df8e6e8207040c123811a837f07a489e8e8100523a120dec13b1eca08620bed0cf135643aa0adc01f21d1042e116817e80a325e4028834a805f02dc0ad802e8153458c7404051879e1d42017c02f12ce014200cce33003200541068b3880e7148c5584067848e3382028c0670062019c0a64031a27638ca00cca7317d60064719402f80ce07a401780b7016a04ec085817d015201cc2388379033200c4028407380ce02a405a807302f902a662d8001189501ce1b38067016a02dc09d810b00e600b41bc819900a20efc05441999e42148c7a3417d9b56365a017c17d0d7e019c0f481bd037e00b40e0802f1ca6380c1358198805f07040178e991cda400c74b41c198b600bc62541bf9aae00bc6b44073888a01cc2398d891af647f46b44073a26e01cc74d826b1ced06f603381e90217042c00081a99c66007c668410b9c06008474040738002393c7298d5703ea042a033c07300cd046e1258e0a8207331c1248ce880cf040c0d48a1d0352040c0068c751de2075c75880671ce6376c08d86bf1b09046e08d8fe915c906b60df8021003e32aa0d4c103001a075c09d8cb5000206a40d68c46835306f400f8cdb23fa06a20dec1bd23fa06aa0dfcd53003a32ca0dec2dd1c7906ee6ff8019178906ce161909e835b008416d405594b601540b08b8e835706a4677801d1c2106a6010801f199106861b58b51002233f20cec52119a9040e0818001033a31140818001033a068435f8c1c8343040c09f8001033a313c8518c42833b040c09f80010b22068423886bf033a357404fc653078e07d47bd8743013d067654c813b000205443238ae3035238ac0ce8e3883530f1c83c419d8002099c0ce41a1820600040d08e211c7a040c134813f034200047bd8e388343040c00081a10d7e372a0d0c103027e06820cccf5b1ef606620d0c001034238bc68b8e64834309b40cec5231ef63972096c2bd017901ce043839108e204b4039419b856606420ccc1ed1c35061e6af85271aa504b62c78471069a061c1bc91b50331021e096819b010e38da0cdc5270a56397a0ccc56b07cd06464b18e28831b0a3491f410382661afc65b90591cde063409d813f0322072408184f483230adc32389550d723aac0e18c60831b39bc1a68a99031a07740c881038052040a0c8cea918c6400c756418d89fe09ac014933b1d4d060e2918c5682f3189c99b4095867602520b8c1b31a7902968bc80a482c300845284147898e051a002c351000903b611080ec82bf10249b0415d82f21b8a0adc58b264e11941144157a37237fa0a7c1350a52416209acecd1d1104ce73985231cf1045629581098a4a3a12081c52b1d0903063aa8c4c815b078c05640bf81823f2c20e80bf0a1502be37a8f690cee02ba061c45304ce424482380c30ab50336850804a815b0aac0e3409b812e272c198833922823e844e240778992082a038c4bd056e15147b88ad3145d014e0e685c2800301dc00e802100a600040388cef02ae04ec05b8d0c80e301dc00e802100e2014c13d80010012087409d80b3196633bc133845102a614a468881dd141901de038805304f600040048077013604ec05b80ad0c9e1b3412a90a312c214ac15c40ad800209ec029807100ee026c127813a813700240568243013502b629e813f0a56074204dcaab0c9e1b3432986f90136099c7ad90f5035606a42958aad19de3b0c12383c304223d740f98237203e1bcc1fb84e308960abc847409b8a56304203bc07100a609ec000800906b601dc09d80b30a4a06446cd4077897a08bc0dd80fb04863b1a038c27b048201c4010801d13be09fc6774071800201c409d80b700a6002404d807705960d1461c8d0d048e4bb4851818281370004038813b016602dc029800904820d6c04d81dd01f602b48399034815b3654355909081370d6c145809b0a4a029204dd091048e085c688407180a609ec000824100e2026c09f80ad0042007460d8cef1eca3442056c13f015a))) (q (q (ReplayFast.packedGroup 6 0x22402e814904b246341ec83b480670d4428c834d0092052c0008025012e01ec0b482750066189c04a414b809205ec09ec3510a320d3404b8a6100f6064497f8032809301241018023027a07fc0508221139504f61a88519069a0c3c316813d022501261a88519069a000402480150c4e07f413a80328093078c1a68e231aaa099c02486ad0296067a024c34d0092193a0ccc6270065065e14c829700dd065614f829d00dd0646187831100f5060e113808882ff259c00c417b80020092007c00f1c11040e081813282f31204741826f122902ee12b802300de00f40128adf00023a0c44e87cf0ff2040c05d8cdc82eb025c0b280c482e3060c62e416784ce00940ba823882c7000402e4155800238c206ac1c106ba0d8c06a4095812e079c0aa8095207e2b641f18403228d02560aa8097004602540b1816702ca40cc73093410769055604b802302aa2b641f181618a1210140bb415582aa05820b3c22102c1058e10f8161812e0804197831503b201f44d9903282ab0d041108088812b0254100832f13c5054e8528ea48297069c044409d869602740624113861e268a088cf69022604444cc411d897a04720a4c09703fa01ec0b489c4828f01ec0b289ca817f099c22880be82273da47af811313cd04f62ea85e708f504de05383e4805700ac1b640c184ce358200bc265002d009601280c0817b059c12c4025804a0bf40a0834d03ba021a012c0c3019641640a3813d017a0f14012844f2022070c71040259c7a107c01240bd878a02f409b81ed031904f600a8087031a07b409e4147810e005400d8e1503da38cc09e8147003606a209ec5890c4e178c09e85d1077e05e2061c13f0185051e01281c11ca501361e2804c800b14fc00240218042004c5ac4141801e141a08dc02f04a5046600a8e448217005471f40f3801e38e206cc2531c61034e00e8162813f0054720409981e60362045c1951c25022604b8023139501be04b80230079003e2a880c300ba003c00c801b20b1003e0c880d3013206340d980c1013e07c41e3864f001e405c32186bd0e820ab432f8e6b00de022c04483c721b646f40ea86c10af9034e02e80310a82006c140815681330644069805d021604646dd80991bf6006c8e58e148233017408580d3023204ec80386551fb2416208cd2130061034e08780d315162a2459981a11c1e37f40f7864f202e1ab435e90b7034a3e1c0d781b105e60b2437040d380ba48fc0d9810f0216034c1038171068a428c6ff40d3a42600c482c81ef214605ec80b84af0556404c0a440c3805e017204fcac1166902666648011166101ae6678011166d017600a82fc809b46442d1901e804b0f140a5920e803f0404237806a802b005400f80250a0e02640268a1d00ba194c712870b0786452471440998356017470a86530e1643841d38e18809b02d420c804d005a3d9402e8cb51eca0664701404d9a7a06b4069402d816e04ea012c015003e02dc20c8e391c2231fc71080251b79007e00a80c3002a007c710835b1c4d007e00a809f005a0d6c00f804d1c9602646e08f651c0902661e1835b01322ada00fc35b1a7a2b1c00f811a805b00540168e330392027a061ce3906b6395a04fce1106b6385a00ac0150a0d016602c80c2802b00541a8809f00170034005409f813e286400a40d385ce353203bc35100ed030e1a884c70415027e061913b0cd2005202cc351098e01640a3839d08d2050200ac5070196063400a809f13ca372a04fcd531c4237fc228826702a6018e00d8e32802b005471a80631c960f0c6698099803e05fa031c015009b006c702401581a60f0c00a80631c2237ec0268dbb12d633d2026ce11078606ac664842f0132055470f844523b2161c2f1809f0ba6310c138806b009a040421e4099889e06d2031c0d30786058409d8197097a1c0c383870b1ebe1cec34486550232018c15b8f71205a026408e416181a607240b08a1d0331058600a80d303920f0c1c88367037a0fac10181c703de066443c81db02c1071e65a817e837b06f42228523038e381a0dec523037907266ff81ef21ba38da0e3c1ef0786405412e8f590d961ab415587090e2a404a0e1c361241906f60de81b5883a41ec38840d3831a030c00a80d3001a007c1028cd081a7034c7128a95152e009c32386430d723d7c70181ef1eb242dc7c3901705e6097c10981b505921aca0e0c6530df2113c85381bf86b2156a061c02d1c650056283818d002a030c0d98199878605fe379814b86aa410a061c0151bfe06cc0e58642804b3d946ff4015804a030c7198b390276005432786bd1c060664712411b8c8e1ae47ec8e048187030c069c01b2345030e1a7800b001a36f432786bd1c423f646ff4025804a38cc7258b39002a0df40698c4b0236355c061864c823700947198b3906fa392c0a58b3906fa046a0a5c445089e40547298e0304ba09cc0f786f7077e052a08dc36d0dea2b3420e80c3885e3342012c025005a33945608dcb03861932016c01b1bfd00960168367004a281480283b307d100960128204805b030c016411184ba0442061c34f200a132c02c402d869e00b2031c3c3151637f40f786a71eb242dc7c38f790abe0ac415a828304263e34031400f801e0cfa01ac26713aa1144057402d804a074a00cc019005a00d44ae8445018628742958a031995) (ReplayFast.packedGroup 6 0x189c01c800f0066025c03e8515004615bc01f80df007900fe28a800f006615bc04b80070a32008c4ca85d08073003c0198ad903fa001c1a88519069a021413a8198800f00cc0078551003e0d441a68045004e001c032809715b200e465b848104f209bc48388b90f4a0fd404786650ef200fc49685671faa249201fc2ff0c4a09ac0994039800e003c0198ad9015603fc080809700fa1b4c81b801f001201bc092834b03fa07ec12c861702520d4428c834f0816133421e8e61010203b42d94007801e008c00380a1036e42bc02084a7020d001e0038033001e145401c8573062e07fa01cc049001e15fc0b9800f0afe001c024801f06a200241a6834f004e00fc02b916d021e010c04f80eb04b211e490d81450906127401c83b51d06095c47a889d0f9e1fe426f80908087001c0048049007e009413b829b052a454c044804280af00240038049007e0094073827705360a540dc8042807f0c6418980e6807b00fc298803c8093001c00f835102e200cc1a6848104de1804483882100da01a443f87a5062e02840ff4007803e00cc00785150aea15bc988822509f207fc184833106a205c4012834d069e0944003848104de241c45c88cf114208d403383c51ce9001e18a835100120d3400380ef020211e2019c057009200cc02b806100be04049b7800e80df0d4404980391d06095c04e40618066015c03c800f0a321454030809700f605ac313857100fe03d4301806f0a5e174203fc0970a3214540118571132a173a030c05700930d341a7802307ca10242018996806700cc1a7805700f2003c1a68049027a4cbc03080f10c7901861a68515069e09d4189807e8093015c09d8079001e154400f8351069a0114013848104f209bc43f804900ca025c0464049869a0d441378481196e05c40a8816f104100ce02b813b00f2003c00f8351069a0cc40248cb714c205c40b6815100c212040194061869a0d3c09b404980ae003c07f804900bf0024055918301d1015e1a6834f014e017c03c800f0aa2007c1a88519069a0114013806100ca01ec81f816900ae09d40cc808d86a20d34240826f0f4a22e4107808d05f607e4332405786a2015c516843c80ff15c420383e480c30d341a783e50046100c202804680bf00241a6834f0046017c04a80bb026204bc0a2807f265e0f948bd8403008200fc0bb80610546089c05e407f8012017c05d812f028a003c03c8131012a007c01183d9207e05a41a58a2d0302018402b8259044e051a02bc19500fe021402b40bb812a01e4007834f004602ec1ec807b024642fa05dc095069a008c4b7917b008f011c0204095869a0d3c053405f869a0d3c05380790046003c02f834d0a2a0d3c03d932f012a051405d8061018215c41868143008200fc1519150818326c40ec40bb869e26ca04ac009012a04aa02fc10f069a14541a7804502be049c090879300be220c3f3840309aa0f9403280bb0ae2221c2fb910d05b2223205dc34f00e902561a6805f00f625ba03cc023012a0d341a7831502be01e42b0927907c902561a6834f012a029e051809707c902561a6834f004602548bd83e50082100c0234095801e15b400f83d903f607f4062809504b2065451680090a32041403f819701ce174402b406780ce39da02bc3510a320d342d88178801f007c08a800e8087008c0218351014e11042508056814f008c01e80a3003e0d4428c85b11d0602ec44e88410312217a04fc0ff06820cc400f835100120d3401180eb08f2127424c918f230e0a74741809d82062272024c51904e217a44b8403384de208200fc19b009205ec01983510a320d34000801f0276029c04f8e35031a189c15b809d0ba2178c068409d93d2025c011825d013a2b8431d81e3132a4bea00fc001009205ec019834d003e05d402e40a7800205ec1a6834f0276030412e80a7021601c40c640a7809205ec01980a72246129c4f540a78092030412e813b031a0adc36581e3014e0d2a04ec0e501390306000804902f600cc1a680c102c611bc07180e10139038e037871d0a32189c29985d0818318f402e404982f6025c0198351069a0d3c05580ff02020124060847901c600040be8e3f1ca6113c13488b881c7059409d80e306a20d34000818d02aa38f471a82b7097a3db2071c13b06a200040c680511cb6056c66940c186a200241a6847901dd02ae04b800900de1c748c080eb011201260c8827680731464024803881270d4421e4089801203fc14b80ea8093146415d4033806601240bd808586a214641a6807f032e174c23d80e3015501fe15282a700dd01261a8834d090209e4024807f00920d4413c8d1906a20d34240808480934a041a88279069a120404980891df6392413380491171024e1a882908113114445c8267250d021612d844f117209a4130407f86a20d3413688b908b6114c182404986a249f4160834d08a2024a019c03302f60004024813b00fe29840f1818d03360adc3658ae9018101fe024813b000205ec1a8834d033601fc00a8085013d01fe04b83510a3214541a781fd0c5601ec7be8fa6809305ec04b8001069a01240b4807b03fa0172024c17b0002012404b8023011201fc10f81d902520254284840b02ed02260bd8097004605840bd8089012b0d3c1da8128811305ec000804903060962024c34d069e008c81989f5028a)) (q (ReplayFast.packedGroup 5 0x4401780170c9e007c366803d20a62584667403d805e0004723803d0231005e017801680830044017808a80230044043803d007f000400a40118022053a011c5290029004605480110b1600f401f8a171686001c0dd4011807600c4008803d00463d9c2c5803f805a054a011c10d0029004601d814f04ce06340088185021a06340ce8011821a002454f8a9d19b2099c0089045003a008a01dc03f0076149c2958015007a357a01fc03b059a00540c3803d86a20772018c14d006100ee017825a8073001c02a400f805e003a016c3c3203e404422284af0059000e001804c8017000c00540378006286201ac00301f100ce0018206800f000c003402d800610a2010c02100d5007e851819a803b47040cd400980ca0092001c00306b600ec004800306b600e2004c009003e099c001802d08a200743568f5f016100760168037003e000c00491a106b638ec012826708a202bc1b783bf006a0dec20c80cf017200741b381a50346078c0d380832326047c13c84810066031c4d040378012000c00f803504ce1144057836f07e2106406780b9003a123405f80d7021e0d6c10a80370d8e1b341c08f891ebe2b9c37d80fd034a108434c84e9229900b6004801f04ce000401640378012007c1339338805b000c1ad801f004a38c4079817f206a153459a401d8012007c133800308a245bc4ec87110e320efc7c48f5f0d9e03740d2815902cd0026001835b006d000e0cd818d00121b34001864e801300f405b803f003a00b465f802f00ba002484980fb19b5000e01f802d003e099c36386c91ebe1ae40d181a7004a00f405b801f019e000c0d9809b00a900b601f801f04ce00b4020804300961b1c3648f5f0d72068c0c589f28087099c0c9818f13e63d840d14041803e099c4fe80cd031243d2016c02d0079007600e80c3007900fe01e8115018500f616a80ca80470044133904901323fdc87a845725c60bdc0d7877e803b0acc08a8247003a008a019c01f04ce08e409686c708b60712011d091003f008c00f80b500660b3c63f4033804614ac03940238046007c019803d003206cc059835b027600048e58e32807b006c019c35b007e37fa011c18d007a008c019803f86b6042201ec02300660d6c6ff403386b6007c05980331b7a1494052403386b600cc01cc001199900ce0cd82b706b6034c031819b056e034c00a835b001212f47b680fb1c79008e1ad80d8803f04e4291852b1ab5003e82e8e8e800f07941a880090a3214541a78023001e00cc003801f00ca00e42ba856f044a07fc27c83150226175407b80750a5a0d2c05180468073001c313800e803f001c007801f02e2) (q (ReplayFast.packedGroup 4 0xe440068007001e001400c8ac0801f06fc0644007800e269c002400d828200242228025206a001406a91b7224a04b2004c00b02820e440cd8009004a2a4459a8019000a0034329864b0c86003c3858a831ebe04ec008844508a2113c6a98e3d202a097411e80ad034900465488a8d1f7e40442ad80c9096212dc1e0848d0dfd003600580391669002e0c6814103360024012800b02760adc25e80511522003c0068033000a3db471e807104ba18f422289f10e223da40158222801f06340cd82b70c9600744ad8cf511a60cf4027868907de135c24284eb03d6057408e400b831a009c0d98643028214f40438589050200140058e370052036c096400b8c8600944f281111b95001e1a6800a800b094c17e4003827e0014001819a800b00bc08d805c800700542958015000e000c01f8eb7168600140098529026a162c743802d015201641218dc88007005400081e902e2001c00a80a920ae000c011858b0269001e003803f002a39a4743805b217a2f1401a80a9196a00da003c03f002a3adc0038015000a2f1466f824700a601dc6e44005800a006c00840058022003c08a8015000a055a008c0170022003a00bc011002e14ac0178154802f005c008802f000e00840178011008200ec133864f003e1b3401e9053199d005e01d82670082) (ReplayFast.packedGroup 0 0x8b800120b2000c0658005003600c2002c0090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33608 : (runProg 6 (evenMask 217) (s33608,get4 s33608 0) p33608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h67 h69 h74 h82 h83 h85 h89 h98 h110 h111 h115 h116 h118 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u61 := (R u125 Z3105 125)
  have good : Claims4 f s33608 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4174,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1196 u83 83) u85 85),Z5306,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u48 Z2050 48),(R Z7017 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u125 Z3154 125),(R (R Z7492 u82 82) u83 83),(R u125 Z3154 125),(R u125 Z3154 125)⟩⟩,⟨⟨(R Z351 u67 67),Z4402,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1414 32),Z6316,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2241 u111 111),(R Z7126 u89 89),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3434,(R (R Z7589 u83 83) u98 98),Z3434,Z3434⟩⟩,⟨⟨Z600,Z4618,Z600,Z600⟩,⟨(R u32 Z1580 32),Z6729,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2466 48),(R (R Z7241 u74 74) u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3660,(R Z7710 u89 89),Z3660,Z3660⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5066,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1844 u52 52),Z6898,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2873 116),(R Z7340 u85 85),(R u116 Z2873 116),(R u116 Z2873 116)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4232,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1232 96),Z5636,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7056 u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z3234 u61 61),(R (R (R Z7512 u82 82) u89 89) u98 98),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z391,Z4448,Z391,Z391⟩,⟨(R u96 Z1452 96),(R Z6393 u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2279 112),(R Z7163 u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3465,(R Z7615 u83 83),Z3465,Z3465⟩⟩,⟨⟨Z647,Z4674,Z647,Z647⟩,⟨(R u32 Z1629 32),(R Z6768 u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7265 u74 74),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3719,(R Z7744 u98 98),Z3719,Z3719⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5132,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1922 u69 69),Z6925,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2978,(R Z7360 u98 98),Z2978,Z2978⟩,Z4022⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4288,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1309,Z5883,Z1309,Z1309⟩,⟨(R (R (R Z2187 u74 74) u98 98) u110 110),(R (R Z7082 u82 82) u83 83),(R (R (R Z2187 u74 74) u98 98) u110 110),(R (R (R Z2187 u74 74) u98 98) u110 110)⟩,⟨Z3317,(R Z7532 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z474,Z4506,Z474,Z474⟩,⟨(R u125 Z1508 125),(R Z6540 u98 98),(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R Z2318 u61 61),(R Z7198 u74 74),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3528,(R (R (R Z7647 u85 85) u98 98) u118 118),Z3528,Z3528⟩⟩,⟨⟨Z695,Z4730,Z695,Z695⟩,⟨(R u96 Z1652 96),(R Z6804 u82 82),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u125 (R u113 Z2724 113) 125),(R Z7295 u85 85),(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩,⟨Z3824,(R Z7789 u118 118),Z3824,Z3824⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5176,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1978,(R Z6957 u82 82),Z1978,Z1978⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7404 u82 82),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4074⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4346,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1368,(R (R Z6193 u74 74) u98 98),Z1368,Z1368⟩,⟨Z2213,(R Z7104 u83 83),Z2213,Z2213⟩,⟨Z3385,(R (R Z7559 u82 82) u118 118),Z3385,Z3385⟩⟩,⟨⟨Z545,Z4558,Z545,Z545⟩,⟨(R u96 Z1549 96),Z6644,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2364 48),(R (R Z7219 u74 74) u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3614,(R Z7683 u85 85),Z3614,Z3614⟩⟩,⟨⟨Z748,Z4916,Z748,Z748⟩,⟨(R u50 Z1731 50),(R Z6844 u98 98),(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨Z2815,(R Z7318 u82 82),Z2815,Z2815⟩,Z3862⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5259,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z2022,(R Z6985 u89 89),Z2022,Z2022⟩,⟨(R Z3078 u52 52),(R Z7442 u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4190,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1201,Z5436,Z1201,Z1201⟩,⟨(R u112 Z2065 112),(R Z7029 u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3158,(R (R Z7497 u82 82) u83 83),Z3158,Z3158⟩⟩,⟨⟨Z359,Z4410,Z359,Z359⟩,⟨(R u32 Z1424 32),(R (R Z6357 u82 82) u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2248 48),(R Z7133 u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3446,(R (R Z7594 u83 83) u98 98),Z3446,Z3446⟩⟩,⟨⟨(R Z614 u74 74),Z4630,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1600 96),(R Z6748 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2481 112),(R (R Z7246 u74 74) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3668,(R Z7716 u89 89),Z3668,Z3668⟩⟩,⟨⟨Z894,Z5070,Z894,Z894⟩,⟨Z1853,(R (R Z6904 u74 74) u83 83),Z1853,Z1853⟩,⟨(R u125 (R u113 Z2924 113) 125),(R Z7345 u89 89),(R u125 (R u113 Z2924 113) 125),(R u125 (R u113 Z2924 113) 125)⟩,Z3978⟩⟩,⟨⟨⟨Z153,Z4242,Z153,Z153⟩,⟨(R u96 Z1241 96),Z5692,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2135,Z7060,Z2135,Z2135⟩,⟨(R u125 Z3250 125),(R (R (R Z7517 u82 82) u89 89) u118 118),(R u125 Z3250 125),(R u125 Z3250 125)⟩⟩,⟨⟨Z400,Z4462,Z400,Z400⟩,⟨Z1463,(R Z6442 u83 83),Z1463,Z1463⟩,⟨(R u112 Z2286 112),Z7170,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3501,(R (R Z7625 u83 83) u118 118),Z3501,Z3501⟩⟩,⟨⟨(R Z665 u69 69),Z4686,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1634 32),Z6775,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z7273 u74 74) u118 118),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3741,(R Z7752 u98 98),Z3741,Z3741⟩⟩,⟨⟨Z990,Z5141,Z990,Z990⟩,⟨Z1931,(R Z6936 u98 98),Z1931,Z1931⟩,⟨Z2988,Z7368,Z2988,Z2988⟩,Z4034⟩⟩,⟨⟨⟨Z262,Z4302,Z262,Z262⟩,⟨Z1316,(R Z6046 u82 82),Z1316,Z1316⟩,⟨Z2197,(R Z7086 u82 82),Z2197,Z2197⟩,⟨Z3322,(R Z7537 u82 82),Z3322,Z3322⟩⟩,⟨⟨Z479,Z4522,Z479,Z479⟩,⟨(R u32 Z1521 32),(R Z6556 u98 98),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u125 Z2340 125),(R (R (R Z7203 u74 74) u82 82) u85 85),(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨Z3557,(R Z7653 u85 85),Z3557,Z3557⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4740,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1656 96),(R (R Z6818 u85 85) u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2749,Z7303,Z2749,Z2749⟩,⟨Z3828,Z7813,Z3828,Z3828⟩⟩,⟨⟨Z1098,Z5186,Z1098,Z1098⟩,⟨Z1996,(R (R Z6966 u83 83) u118 118),Z1996,Z1996⟩,⟨Z3035,(R (R Z7413 u83 83) u98 98),Z3035,Z3035⟩,Z4086⟩⟩,⟨⟨⟨Z309,Z4362,Z309,Z309⟩,⟨Z1375,(R Z6223 u74 74),Z1375,Z1375⟩,⟨Z2219,(R Z7109 u85 85),Z2219,Z2219⟩,⟨Z3394,(R (R (R Z7568 u83 83) u85 85) u98 98),Z3394,Z3394⟩⟩,⟨⟨(R Z560 u67 67),Z4574,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1559 96),(R Z6684 u118 118),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2405 48),(R (R Z7224 u74 74) u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3618,(R (R Z7690 u89 89) u98 98),Z3618,Z3618⟩⟩,⟨⟨Z764,Z4930,Z764,Z764⟩,⟨Z1770,Z6854,Z1770,Z1770⟩,⟨Z2823,(R Z7324 u83 83),Z2823,Z2823⟩,Z3868⟩,⟨⟨Z1154,Z5263,Z1154,Z1154⟩,⟨(R Z2028 u111 111),(R Z6992 u98 98),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u116 Z3087 116),(R (R Z7448 u98 98) u118 118),(R u116 Z3087 116),(R u116 Z3087 116)⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4206,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u32 Z1210 32),Z5514,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2073 112),(R (R Z7042 u74 74) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3181 u61 61),(R (R (R Z7502 u82 82) u85 85) u98 98),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z377,Z4422,Z377,Z377⟩,⟨(R u32 Z1431 32),(R (R Z6363 u82 82) u98 98),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2255 48),Z7141,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3452,(R Z7601 u83 83),Z3452,Z3452⟩⟩,⟨⟨Z621,Z4646,Z621,Z621⟩,⟨(R u96 Z1604 96),(R (R Z6753 u74 74) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),(R (R Z7253 u74 74) u98 98),(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3699,(R Z7728 u89 89),Z3699,Z3699⟩⟩,⟨⟨(R u50 Z898 50),Z5091,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1871,(R Z6908 u74 74),Z1871,Z1871⟩,⟨(R u125 (R u113 Z2936 113) 125),(R Z7350 u89 89),(R u125 (R u113 Z2936 113) 125),(R u125 (R u113 Z2936 113) 125)⟩,Z3994⟩⟩,⟨⟨⟨Z160,Z4258,Z160,Z160⟩,⟨(R u96 Z1247 96),Z5733,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2146,(R Z7068 u82 82),Z2146,Z2146⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7522 u82 82) u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z405,Z4478,Z405,Z405⟩,⟨Z1474,(R Z6460 u85 85),Z1474,Z1474⟩,⟨Z2300,(R (R Z7177 u74 74) u89 89),Z2300,Z2300⟩,⟨Z3508,(R (R (R Z7633 u85 85) u89 89) u98 98),Z3508,Z3508⟩⟩,⟨⟨(R Z670 u69 69),Z4698,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1644 96),(R (R Z6794 u82 82) u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u116 Z2673 116),(R (R Z7283 u74 74) u118 118),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3760,(R Z7763 u98 98),Z3760,Z3760⟩⟩,⟨⟨Z997,Z5145,Z997,Z997⟩,⟨Z1943,(R (R Z6948 u82 82) u89 89),Z1943,Z1943⟩,⟨(R Z2996 u114 114),Z7381,(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4050⟩⟩,⟨⟨⟨Z284,Z4318,Z284,Z284⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z6150 u118 118),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2204,(R Z7092 u82 82),Z2204,Z2204⟩,⟨Z3326,(R Z7543 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z518,Z4534,Z518,Z518⟩,⟨(R u32 Z1531 32),Z6576,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2350 48),(R (R Z7207 u74 74) u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3564,(R (R Z7662 u85 85) u118 118),Z3564,Z3564⟩⟩,⟨⟨Z735,Z4761,Z735,Z735⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6829 u89 89) u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2787,(R (R Z7309 u82 82) u89 89),Z2787,Z2787⟩,⟨Z3852,Z7830,Z3852,Z3852⟩⟩,⟨⟨Z1105,Z5217,Z1105,Z1105⟩,⟨Z2006,(R (R Z6972 u85 85) u98 98),Z2006,Z2006⟩,⟨(R Z3047 u115 115),(R (R Z7423 u85 85) u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4098⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4378,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1396,(R Z6276 u118 118),Z1396,Z1396⟩,⟨Z2229,(R Z7115 u85 85),Z2229,Z2229⟩,⟨Z3412,(R (R Z7576 u83 83) u85 85),Z3412,Z3412⟩⟩,⟨⟨Z565,Z4590,Z565,Z565⟩,⟨Z1572,(R Z6718 u83 83),Z1572,Z1572⟩,⟨(R u48 Z2409 48),(R (R Z7229 u74 74) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3641,(R (R Z7695 u89 89) u98 98),Z3641,Z3641⟩⟩,⟨⟨(R Z773 u111 111),Z5007,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1796,(R Z6887 u82 82),Z1796,Z1796⟩,⟨(R Z2835 u115 115),(R Z7329 u83 83),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3876⟩,⟨⟨Z1164,Z5267,Z1164,Z1164⟩,⟨(R u48 Z2035 48),(R Z6997 u98 98),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3101,Z7453,Z3101,Z3101⟩,Z4150⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4218,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1218 32),Z5582,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2083,(R Z7050 u74 74),Z2083,Z2083⟩,⟨(R (R Z3210 u110 110) u118 118),(R (R (R Z7507 u82 82) u85 85) u118 118),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z382,Z4438,Z382,Z382⟩,⟨(R u96 Z1445 96),(R (R Z6382 u82 82) u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2269 112),Z7148,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3460,(R Z7608 u83 83),Z3460,Z3460⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4658,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1608 96),(R Z6761 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2518 113),(R Z7258 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3706,(R Z7737 u98 98),Z3706,Z3706⟩⟩,⟨⟨(R u50 Z903 50),Z5110,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6914 u74 74),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u50 Z2961 50),(R Z7355 u98 98),(R u50 Z2961 50),(R u50 Z2961 50)⟩,Z4006⟩⟩,⟨⟨⟨Z185,Z4274,Z185,Z185⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5745,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2165,Z7073,Z2165,Z2165⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7527 u82 82) u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4492,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R Z1488 u61 61),(R Z6508 u89 89),(R Z1488 u61 61),(R Z1488 u61 61)⟩,⟨Z2308,(R Z7184 u74 74),Z2308,Z2308⟩,⟨Z3521,(R (R Z7641 u85 85) u89 89),Z3521,Z3521⟩⟩,⟨⟨Z680,Z4714,Z680,Z680⟩,⟨(R u96 Z1648 96),(R Z6798 u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7288 u74 74),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3764,Z7774,Z3764,Z3764⟩⟩,⟨⟨(R u116 Z1035 116),Z5158,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6952 u82 82),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3005,Z7395,Z3005,Z3005⟩,Z4064⟩⟩,⟨⟨⟨Z291,Z4334,Z291,Z291⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z6159,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2208,(R Z7098 u83 83),Z2208,Z2208⟩,⟨Z3335,(R Z7549 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4546,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1535 32),(R Z6612 u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2360 48),(R (R Z7212 u74 74) u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3591,(R Z7671 u85 85),Z3591,Z3591⟩⟩,⟨⟨Z739,Z4785,Z739,Z739⟩,⟨(R u50 Z1726 50),(R Z6839 u98 98),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨Z2807,(R Z7313 u82 82),Z2807,Z2807⟩,Z3858⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5236,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z2013,(R (R Z6977 u85 85) u118 118),Z2013,Z2013⟩,⟨Z3055,(R (R Z7429 u85 85) u118 118),Z3055,Z3055⟩,Z4114⟩⟩,⟨⟨⟨Z346,Z4392,Z346,Z346⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z6294 u82 82),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R Z2236 u111 111),(R Z7120 u89 89),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3428,(R (R (R Z7583 u83 83) u89 89) u118 118),Z3428,Z3428⟩⟩,⟨⟨Z588,Z4602,Z588,Z588⟩,⟨(R u32 Z1576 32),Z6722,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2457 48),(R (R Z7235 u74 74) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3651,(R Z7702 u89 89),Z3651,Z3651⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5062,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6891 u98 98),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2864,(R Z7334 u85 85),Z2864,Z2864⟩,Z3880⟩,⟨⟨Z1173,Z5298,Z1173,Z1173⟩,⟨(R u48 Z2044 48),Z7005,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u125 Z3141 125),Z7484,(R u125 Z3141 125),(R u125 Z3141 125)⟩,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4178,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1197 u83 83) u85 85),Z5330,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u112 Z2058 112),Z7020,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u125 Z3155 125),(R (R Z7493 u82 82) u83 83),(R u125 Z3155 125),(R u125 Z3155 125)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4404,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1418 32),(R Z6332 u118 118),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2242,(R Z7128 u98 98),Z2242,Z2242⟩,⟨Z3437,(R (R Z7590 u83 83) u98 98),Z3437,Z3437⟩⟩,⟨⟨Z601,Z4622,Z601,Z601⟩,⟨(R u32 Z1581 32),Z6732,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2467 48),(R (R (R Z7243 u74 74) u89 89) u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3663,(R (R Z7713 u89 89) u118 118),Z3663,Z3663⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5067,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u116 Z1850 116),Z6899,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2885 116),(R Z7341 u85 85),(R u116 Z2885 116),(R u116 Z2885 116)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4234,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1235 96),Z5656,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2110,(R Z7057 u89 89),Z2110,Z2110⟩,⟨(R Z3235 u61 61),(R (R Z7513 u82 82) u89 89),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z392,Z4450,Z392,Z392⟩,⟨(R u96 Z1456 96),(R Z6394 u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2280 112),(R Z7165 u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3467,(R Z7616 u83 83),Z3467,Z3467⟩⟩,⟨⟨Z648,Z4678,Z648,Z648⟩,⟨(R u32 Z1630 32),(R Z6769 u98 98),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R (R Z7267 u74 74) u118 118),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3733,(R (R Z7749 u98 98) u118 118),Z3733,Z3733⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5133,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1923 u69 69),Z6930,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2979,Z7362,Z2979,Z2979⟩,Z4026⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4290,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1310,(R Z5887 u74 74),Z1310,Z1310⟩,⟨(R (R (R Z2188 u74 74) u98 98) u110 110),(R (R Z7083 u82 82) u85 85),(R (R (R Z2188 u74 74) u98 98) u110 110),(R (R (R Z2188 u74 74) u98 98) u110 110)⟩,⟨Z3319,(R (R Z7534 u82 82) u118 118),Z3319,Z3319⟩⟩,⟨⟨Z475,Z4510,Z475,Z475⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6541 u98 98),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R Z2319 u61 61),(R Z7199 u74 74),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3536,(R (R Z7648 u85 85) u98 98),Z3536,Z3536⟩⟩,⟨⟨Z697,Z4734,Z697,Z697⟩,⟨(R u96 Z1653 96),(R (R Z6808 u83 83) u98 98),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u50 Z2746 50),(R Z7296 u89 89),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3825,Z7792,Z3825,Z3825⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5183,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1989,(R (R Z6960 u83 83) u89 89),Z1989,Z1989⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7406 u82 82) u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4078⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4350,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1369,(R Z6202 u74 74),Z1369,Z1369⟩,⟨Z2214,(R Z7105 u83 83),Z2214,Z2214⟩,⟨Z3388,(R Z7561 u82 82),Z3388,Z3388⟩⟩,⟨⟨Z548,Z4562,Z548,Z548⟩,⟨(R u96 Z1556 96),Z6648,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2402 48),(R (R Z7220 u74 74) u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3615,(R Z7685 u85 85),Z3615,Z3615⟩⟩,⟨⟨Z749,Z4923,Z749,Z749⟩,⟨(R u50 Z1732 50),(R Z6845 u98 98),(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨Z2817,(R (R Z7321 u83 83) u89 89),Z2817,Z2817⟩,Z3863⟩,⟨⟨Z1148,Z5260,Z1148,Z1148⟩,⟨(R Z2024 u111 111),(R (R Z6987 u89 89) u118 118),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u116 Z3080 116),(R Z7444 u98 98),(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4194,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u32 Z1203 32),Z5441,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2067 112),Z7032,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3176,(R (R Z7498 u82 82) u83 83),Z3176,Z3176⟩⟩,⟨⟨Z360,Z4414,Z360,Z360⟩,⟨(R u32 Z1425 32),(R (R Z6359 u82 82) u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2249 48),(R Z7134 u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3447,(R (R Z7595 u83 83) u98 98),Z3447,Z3447⟩⟩,⟨⟨Z616,Z4634,Z616,Z616⟩,⟨(R u96 Z1601 96),(R (R Z6750 u74 74) u82 82),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2482 112),(R (R Z7248 u74 74) u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3670,(R (R Z7724 u89 89) u118 118),Z3670,Z3670⟩⟩,⟨⟨Z895,Z5071,Z895,Z895⟩,⟨(R u116 Z1854 116),(R (R Z6905 u74 74) u85 85),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2927 113),(R Z7346 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3982⟩⟩,⟨⟨⟨Z157,Z4246,Z157,Z157⟩,⟨(R u96 Z1242 96),Z5705,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2136,Z7061,Z2136,Z2136⟩,⟨(R u125 Z3252 125),(R (R Z7518 u82 82) u89 89),(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨Z401,Z4466,Z401,Z401⟩,⟨Z1466,(R (R Z6453 u85 85) u98 98),Z1466,Z1466⟩,⟨(R u112 Z2287 112),(R (R Z7174 u74 74) u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3503,(R Z7627 u83 83),Z3503,Z3503⟩⟩,⟨⟨(R Z666 u69 69),Z4690,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1639 32),Z6776,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z7274 u74 74),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3756,(R (R Z7759 u98 98) u118 118),Z3756,Z3756⟩⟩,⟨⟨Z991,Z5142,Z991,Z991⟩,⟨Z1933,(R Z6941 u118 118),Z1933,Z1933⟩,⟨Z2991,(R Z7372 u118 118),Z2991,Z2991⟩,Z4038⟩⟩,⟨⟨⟨Z263,Z4306,Z263,Z263⟩,⟨Z1317,Z6111,Z1317,Z1317⟩,⟨Z2198,(R Z7087 u82 82),Z2198,Z2198⟩,⟨Z3323,(R Z7539 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R Z483 u9 9),Z4526,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1522 32),(R Z6557 u98 98),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u125 Z2341 125),(R (R (R Z7204 u74 74) u82 82) u89 89),(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3559,(R (R Z7655 u85 85) u118 118),Z3559,Z3559⟩⟩,⟨⟨(R Z721 u110 110),Z4743,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u96 Z1658 96),(R (R Z6819 u85 85) u98 98),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2750,Z7305,Z2750,Z2750⟩,⟨Z3829,(R Z7823 u118 118),Z3829,Z3829⟩⟩,⟨⟨Z1100,Z5197,Z1100,Z1100⟩,⟨Z2001,(R Z6967 u83 83),Z2001,Z2001⟩,⟨Z3037,(R (R Z7418 u83 83) u118 118),Z3037,Z3037⟩,Z4090⟩⟩,⟨⟨⟨Z310,Z4366,Z310,Z310⟩,⟨Z1376,(R Z6243 u83 83),Z1376,Z1376⟩,⟨Z2223,(R Z7110 u85 85),Z2223,Z2223⟩,⟨Z3395,(R (R Z7569 u83 83) u85 85),Z3395,Z3395⟩⟩,⟨⟨(R Z562 u67 67),Z4578,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1560 96),Z6704,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2406 48),(R (R Z7225 u74 74) u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3619,(R (R (R Z7692 u89 89) u98 98) u118 118),Z3619,Z3619⟩⟩,⟨⟨Z767,Z4932,Z767,Z767⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6867,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2827,(R Z7325 u83 83),Z2827,Z2827⟩,Z3873⟩,⟨⟨Z1159,Z5264,Z1159,Z1159⟩,⟨(R Z2029 u111 111),(R Z6993 u98 98),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u116 Z3092 116),(R Z7449 u98 98),(R u116 Z3092 116),(R u116 Z3092 116)⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4210,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1212 32),Z5528,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2074 112),(R (R Z7043 u74 74) u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3182 u61 61),(R (R Z7503 u82 82) u85 85),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z378,Z4426,Z378,Z378⟩,⟨(R u32 Z1432 32),(R (R Z6364 u82 82) u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2259 48),Z7143,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3454,(R Z7602 u83 83),Z3454,Z3454⟩⟩,⟨⟨Z622,Z4650,Z622,Z622⟩,⟨(R u96 Z1605 96),(R (R Z6754 u74 74) u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2515 113),(R (R Z7254 u74 74) u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3701,(R Z7730 u89 89),Z3701,Z3701⟩⟩,⟨⟨Z900,Z5097,Z900,Z900⟩,⟨Z1873,(R Z6909 u74 74),Z1873,Z1873⟩,⟨Z2946,(R Z7351 u89 89),Z2946,Z2946⟩,Z3996⟩⟩,⟨⟨⟨Z161,Z4262,Z161,Z161⟩,⟨Z1250,Z5737,Z1250,Z1250⟩,⟨Z2156,(R Z7069 u83 83),Z2156,Z2156⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7523 u82 82) u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u65 Z443 65),Z4482,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1477,(R (R Z6473 u85 85) u118 118),Z1477,Z1477⟩,⟨Z2302,(R (R Z7178 u74 74) u98 98),Z2302,Z2302⟩,⟨Z3510,(R (R Z7634 u85 85) u89 89),Z3510,Z3510⟩⟩,⟨⟨Z671,Z4702,Z671,Z671⟩,⟨(R u96 Z1645 96),(R (R Z6795 u82 82) u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u116 Z2674 116),(R (R Z7284 u74 74) u118 118),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3761,(R Z7764 u98 98),Z3761,Z3761⟩⟩,⟨⟨(R Z1014 u52 52),Z5146,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1954,(R (R Z6949 u82 82) u98 98),Z1954,Z1954⟩,⟨(R Z2997 u114 114),(R Z7390 u118 118),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4054⟩⟩,⟨⟨⟨Z287,Z4322,Z287,Z287⟩,⟨(R (R Z1355 u82 82) u89 89),Z6153,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2205,(R Z7093 u82 82),Z2205,Z2205⟩,⟨Z3327,(R Z7544 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z519,Z4536,Z519,Z519⟩,⟨(R u32 Z1532 32),(R Z6584 u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2351 48),(R (R Z7208 u74 74) u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3572,(R Z7665 u85 85),Z3572,Z3572⟩⟩,⟨⟨Z736,Z4763,Z736,Z736⟩,⟨Z1723,(R Z6830 u89 89),Z1723,Z1723⟩,⟨Z2795,(R (R Z7310 u82 82) u98 98),Z2795,Z2795⟩,⟨Z3854,(R Z7843 u118 118),Z3854,Z3854⟩⟩,⟨⟨Z1114,Z5223,Z1114,Z1114⟩,⟨Z2007,(R Z6973 u85 85),Z2007,Z2007⟩,⟨(R Z3049 u115 115),(R (R Z7424 u85 85) u98 98),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4102⟩⟩,⟨⟨⟨Z334,Z4382,Z334,Z334⟩,⟨Z1405,Z6282,Z1405,Z1405⟩,⟨Z2230,(R Z7116 u85 85),Z2230,Z2230⟩,⟨Z3417,(R (R (R Z7578 u83 83) u89 89) u98 98),Z3417,Z3417⟩⟩,⟨⟨Z567,Z4594,Z567,Z567⟩,⟨(R u32 Z1573 32),(R Z6719 u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2410 48),(R (R Z7231 u74 74) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3644,(R Z7697 u89 89),Z3644,Z3644⟩⟩,⟨⟨(R Z774 u111 111),Z5058,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R Z1812 u115 115),(R Z6888 u83 83),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R Z2836 u115 115),(R Z7330 u83 83),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3877⟩,⟨⟨Z1166,Z5272,Z1166,Z1166⟩,⟨(R u48 Z2038 48),(R Z6998 u98 98),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u125 Z3133 125),(R Z7463 u118 118),(R u125 Z3133 125),(R u125 Z3133 125)⟩,Z4154⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4222,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1219 32),Z5583,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2084,Z7053,Z2084,Z2084⟩,⟨Z3211,(R (R Z7508 u82 82) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z383,Z4442,Z383,Z383⟩,⟨(R u96 Z1446 96),(R (R Z6384 u82 82) u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2273 112),Z7154,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3462,(R Z7610 u83 83),Z3462,Z3462⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4662,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1624,(R Z6762 u74 74),Z1624,Z1624⟩,⟨(R u113 Z2519 113),(R (R Z7260 u74 74) u118 118),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3707,(R Z7739 u98 98),Z3707,Z3707⟩⟩,⟨⟨(R Z904 u17 17),Z5116,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1899,(R Z6915 u74 74),Z1899,Z1899⟩,⟨Z2962,(R (R Z7357 u98 98) u118 118),Z2962,Z2962⟩,Z4010⟩⟩,⟨⟨⟨Z187,Z4278,Z187,Z187⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5746,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2183 u98 98) u110 110),Z7074,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7528 u82 82) u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z471,Z4494,Z471,Z471⟩,⟨(R Z1489 u61 61),(R (R Z6516 u89 89) u118 118),(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨Z2310,(R Z7185 u74 74),Z2310,Z2310⟩,⟨Z3522,(R (R Z7643 u85 85) u98 98),Z3522,Z3522⟩⟩,⟨⟨Z692,Z4718,Z692,Z692⟩,⟨(R u96 Z1649 96),(R (R Z6801 u82 82) u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7290 u74 74),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3820,Z7779,Z3820,Z3820⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z5160,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R Z6954 u82 82) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨Z3006,(R (R Z7399 u82 82) u85 85),Z3006,Z3006⟩,Z4066⟩⟩,⟨⟨⟨Z293,Z4338,Z293,Z293⟩,⟨(R (R Z1359 u74 74) u82 82),Z6162,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2209,(R Z7099 u83 83),Z2209,Z2209⟩,⟨Z3337,(R Z7550 u82 82),Z3337,Z3337⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4550,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1546 96),Z6613,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2361 48),(R (R Z7213 u74 74) u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3595,(R (R Z7678 u85 85) u118 118),Z3595,Z3595⟩⟩,⟨⟨Z740,Z4854,Z740,Z740⟩,⟨Z1727,(R Z6840 u98 98),Z1727,Z1727⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z7315 u82 82) u118 118),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3859⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5242,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z2015,(R Z6978 u85 85),Z2015,Z2015⟩,⟨Z3056,(R (R Z7434 u89 89) u98 98),Z3056,Z3056⟩,Z4118⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4394,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R Z1411 u83 83),(R Z6295 u82 82),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R Z2237 u111 111),(R (R Z7123 u89 89) u118 118),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3430,(R (R Z7584 u83 83) u89 89),Z3430,Z3430⟩⟩,⟨⟨Z590,Z4606,Z590,Z590⟩,⟨(R u32 Z1577 32),Z6723,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2458 48),(R (R Z7236 u74 74) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3652,(R Z7703 u89 89),Z3652,Z3652⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5063,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1818,Z6892,Z1818,Z1818⟩,⟨(R Z2865 u52 52),(R Z7335 u85 85),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3881⟩,⟨⟨Z1184,Z5303,Z1184,Z1184⟩,⟨(R u48 Z2045 48),Z7007,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u125 Z3147 125),(R (R (R Z7489 u82 82) u83 83) u85 85),(R u125 Z3147 125),(R u125 Z3147 125)⟩,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4182,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1198 u85 85),Z5368,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2061 112),(R Z7027 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u125 Z3156 125),(R (R Z7494 u82 82) u83 83),(R u125 Z3156 125),(R u125 Z3156 125)⟩⟩,⟨⟨Z353,Z4406,Z353,Z353⟩,⟨(R u32 Z1419 32),(R (R Z6350 u82 82) u83 83),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2243 48),(R Z7129 u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3439,(R (R (R Z7592 u83 83) u98 98) u118 118),Z3439,Z3439⟩⟩,⟨⟨Z611,Z4626,Z611,Z611⟩,⟨(R u32 Z1582 32),(R Z6735 u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2469 48),(R (R Z7244 u74 74) u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3665,(R Z7714 u89 89),Z3665,Z3665⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5068,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1851,(R Z6901 u74 74),Z1851,Z1851⟩,⟨(R Z2890 u118 118),(R (R Z7343 u89 89) u98 98),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3886⟩⟩,⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z4236,(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨(R u96 Z1236 96),Z5658,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2133,(R Z7058 u98 98),Z2133,Z2133⟩,⟨Z3236,(R (R Z7514 u82 82) u89 89),Z3236,Z3236⟩⟩,⟨⟨Z395,Z4454,Z395,Z395⟩,⟨(R u96 Z1457 96),(R Z6395 u82 82),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2281 112),Z7167,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3495,(R (R Z7623 u83 83) u118 118),Z3495,Z3495⟩⟩,⟨⟨Z654,Z4680,Z654,Z654⟩,⟨(R u32 Z1632 32),Z6770,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7268 u74 74),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3735,(R Z7750 u98 98),Z3735,Z3735⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5139,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1924,(R Z6932 u82 82),Z1924,Z1924⟩,⟨Z2984,Z7363,Z2984,Z2984⟩,Z4028⟩⟩,⟨⟨⟨Z247,Z4294,Z247,Z247⟩,⟨Z1312,Z5955,Z1312,Z1312⟩,⟨Z2189,(R (R Z7084 u82 82) u89 89),Z2189,Z2189⟩,⟨Z3320,(R Z7535 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z477,Z4514,Z477,Z477⟩,⟨Z1519,(R (R Z6550 u98 98) u118 118),Z1519,Z1519⟩,⟨(R u125 Z2338 125),(R Z7200 u74 74),(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨Z3540,(R (R Z7649 u85 85) u98 98),Z3540,Z3540⟩⟩,⟨⟨Z705,Z4736,Z705,Z705⟩,⟨(R u96 Z1654 96),(R Z6815 u83 83),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u50 Z2747 50),(R Z7297 u98 98),(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3826,Z7794,Z3826,Z3826⟩⟩,⟨⟨Z1095,Z5184,Z1095,Z1095⟩,⟨Z1990,(R (R Z6961 u83 83) u98 98),Z1990,Z1990⟩,⟨Z3031,(R Z7408 u82 82),Z3031,Z3031⟩,Z4080⟩⟩,⟨⟨⟨Z300,Z4354,Z300,Z300⟩,⟨Z1371,(R Z6205 u74 74),Z1371,Z1371⟩,⟨Z2217,(R (R Z7107 u85 85) u89 89),Z2217,Z2217⟩,⟨Z3392,(R Z7562 u82 82),Z3392,Z3392⟩⟩,⟨⟨Z557,Z4566,Z557,Z557⟩,⟨(R u96 Z1557 96),(R Z6676 u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2403 48),(R (R (R Z7222 u74 74) u83 83) u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3616,(R (R Z7688 u89 89) u98 98),Z3616,Z3616⟩⟩,⟨⟨Z761,Z4926,Z761,Z761⟩,⟨(R Z1734 u33 33),(R Z6846 u98 98),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2821,(R (R Z7322 u83 83) u98 98),Z2821,Z2821⟩,Z3864⟩,⟨⟨Z1149,Z5261,Z1149,Z1149⟩,⟨(R Z2025 u111 111),(R Z6989 u89 89),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3081,(R Z7445 u98 98),Z3081,Z3081⟩,Z4134⟩⟩⟩,⟨⟨⟨⟨Z35,Z4198,Z35,Z35⟩,⟨(R u32 Z1206 32),Z5459,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2070 112),(R (R Z7039 u74 74) u82 82),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3179 u61 61),(R (R Z7499 u82 82) u83 83),(R Z3179 u61 61),(R Z3179 u61 61)⟩⟩,⟨⟨Z374,Z4416,Z374,Z374⟩,⟨(R u32 Z1426 32),(R (R Z6361 u82 82) u98 98),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2253 48),Z7137,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3449,(R Z7598 u83 83),Z3449,Z3449⟩⟩,⟨⟨(R Z617 u74 74),Z4638,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1602 96),(R (R Z6751 u74 74) u83 83),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2483 112),(R (R Z7250 u74 74) u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3680,(R (R Z7725 u89 89) u118 118),Z3680,Z3680⟩⟩,⟨⟨(R u50 Z896 50),Z5072,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u116 Z1863 116),(R (R Z6906 u74 74) u89 89),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u125 (R u113 Z2930 113) 125),(R (R Z7348 u89 89) u118 118),(R u125 (R u113 Z2930 113) 125),(R u125 (R u113 Z2930 113) 125)⟩,Z3986⟩⟩,⟨⟨⟨Z158,Z4250,Z158,Z158⟩,⟨(R u96 Z1244 96),Z5712,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2144,Z7064,Z2144,Z2144⟩,⟨Z3255,(R (R Z7519 u82 82) u89 89),Z3255,Z3255⟩⟩,⟨⟨Z403,Z4470,Z403,Z403⟩,⟨Z1471,(R (R Z6455 u85 85) u98 98),Z1471,Z1471⟩,⟨Z2292,(R (R Z7175 u74 74) u83 83),Z2292,Z2292⟩,⟨Z3505,(R Z7628 u83 83),Z3505,Z3505⟩⟩,⟨⟨(R Z668 u69 69),Z4692,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1642 32),(R Z6783 u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u116 Z2671 116),(R Z7275 u74 74),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3758,(R (R Z7760 u98 98) u118 118),Z3758,Z3758⟩⟩,⟨⟨Z992,Z5143,Z992,Z992⟩,⟨Z1934,Z6944,Z1934,Z1934⟩,⟨(R Z2993 u114 114),Z7375,(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4042⟩⟩,⟨⟨⟨Z265,Z4310,Z265,Z265⟩,⟨Z1327,(R Z6115 u82 82),Z1327,Z1327⟩,⟨Z2199,(R (R Z7090 u82 82) u118 118),Z2199,Z2199⟩,⟨Z3324,(R (R Z7541 u82 82) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R Z484 u9 9),Z4530,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1523 32),(R Z6560 u98 98),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R Z2343 u110 110) u111 111),(R (R (R Z7205 u74 74) u82 82) u98 98),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3560,(R Z7657 u85 85),Z3560,Z3560⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4751,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6826 u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u50 Z2753 50),(R (R Z7307 u82 82) u83 83),(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3830,Z7827,Z3830,Z3830⟩⟩,⟨⟨Z1101,Z5203,Z1101,Z1101⟩,⟨Z2002,(R Z6969 u83 83),Z2002,Z2002⟩,⟨Z3044,(R Z7419 u83 83),Z3044,Z3044⟩,Z4094⟩⟩,⟨⟨⟨Z320,Z4370,Z320,Z320⟩,⟨Z1380,(R Z6246 u85 85),Z1380,Z1380⟩,⟨Z2224,(R (R Z7113 u85 85) u118 118),Z2224,Z2224⟩,⟨Z3397,(R (R Z7570 u83 83) u85 85),Z3397,Z3397⟩⟩,⟨⟨(R Z563 u67 67),Z4582,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1561 96),(R Z6714 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2407 48),(R (R (R Z7227 u74 74) u85 85) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3620,(R (R Z7693 u89 89) u98 98),Z3620,Z3620⟩⟩,⟨⟨Z771,Z4938,Z771,Z771⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6878,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2833,(R (R Z7327 u83 83) u118 118),Z2833,Z2833⟩,Z3874⟩,⟨⟨Z1160,Z5265,Z1160,Z1160⟩,⟨Z2030,(R Z6994 u98 98),Z2030,Z2030⟩,⟨(R u116 Z3093 116),(R Z7450 u98 98),(R u116 Z3093 116),(R u116 Z3093 116)⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4212,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1215 32),Z5531,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2076 112),(R Z7046 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3184,(R (R Z7504 u82 82) u85 85),Z3184,Z3184⟩⟩,⟨⟨Z379,Z4430,Z379,Z379⟩,⟨(R u96 Z1440 96),(R Z6369 u82 82),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2260 48),Z7145,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3455,(R Z7603 u83 83),Z3455,Z3455⟩⟩,⟨⟨Z628,Z4652,Z628,Z628⟩,⟨(R u96 Z1606 96),(R (R Z6759 u74 74) u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2516 113),(R (R Z7255 u74 74) u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3703,(R Z7734 u98 98),Z3703,Z3703⟩⟩,⟨⟨(R u50 Z901 50),Z5100,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6912 u74 74) u118 118),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2958,(R Z7353 u98 98),Z2958,Z2958⟩,Z3998⟩⟩,⟨⟨⟨Z178,Z4266,Z178,Z178⟩,⟨Z1255,Z5743,Z1255,Z1255⟩,⟨Z2159,(R Z7070 u85 85),Z2159,Z2159⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7524 u82 82) u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u65 Z447 65),Z4486,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1480,(R (R Z6476 u85 85) u118 118),Z1480,Z1480⟩,⟨Z2304,(R Z7179 u74 74),Z2304,Z2304⟩,⟨Z3515,(R (R Z7636 u85 85) u89 89),Z3515,Z3515⟩⟩,⟨⟨Z676,Z4706,Z676,Z676⟩,⟨(R u96 Z1646 96),(R (R Z6796 u82 82) u98 98),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R Z7285 u74 74) u118 118),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3762,(R Z7771 u118 118),Z3762,Z3762⟩⟩,⟨⟨(R Z1015 u52 52),Z5147,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z6950 u82 82),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R Z2998 u114 114),Z7392,(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4058⟩⟩,⟨⟨⟨Z288,Z4326,Z288,Z288⟩,⟨(R (R Z1356 u74 74) u89 89),Z6155,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2206,(R (R Z7096 u83 83) u89 89),Z2206,Z2206⟩,⟨Z3328,(R (R Z7547 u82 82) u118 118),Z3328,Z3328⟩⟩,⟨⟨Z522,Z4538,Z522,Z522⟩,⟨(R u32 Z1533 32),Z6596,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2352 48),(R (R (R Z7210 u74 74) u82 82) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3575,(R Z7669 u85 85),Z3575,Z3575⟩⟩,⟨⟨Z737,Z4773,Z737,Z737⟩,⟨(R u50 Z1724 50),(R Z6835 u89 89),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨Z2796,(R Z7311 u82 82),Z2796,Z2796⟩,⟨Z3855,(R Z7844 u118 118),Z3855,Z3855⟩⟩,⟨⟨Z1121,Z5224,Z1121,Z1121⟩,⟨Z2009,(R Z6974 u85 85),Z2009,Z2009⟩,⟨(R Z3051 u115 115),(R Z7425 u85 85),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4106⟩⟩,⟨⟨⟨Z335,Z4386,Z335,Z335⟩,⟨(R (R Z1407 u83 83) u89 89),Z6285,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2231,(R (R Z7118 u89 89) u98 98),Z2231,Z2231⟩,⟨Z3424,(R (R Z7579 u83 83) u89 89),Z3424,Z3424⟩⟩,⟨⟨Z586,Z4596,Z586,Z586⟩,⟨(R u32 Z1574 32),(R Z6720 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2411 48),(R (R (R Z7233 u74 74) u85 85) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3647,(R (R Z7700 u89 89) u118 118),Z3647,Z3647⟩⟩,⟨⟨(R Z775 u111 111),Z5059,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6889 u85 85),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R Z2839 u115 115),(R (R Z7332 u85 85) u89 89),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3878⟩,⟨⟨Z1167,Z5287,Z1167,Z1167⟩,⟨(R u48 Z2039 48),(R Z6999 u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u125 Z3134 125),Z7464,(R u125 Z3134 125),(R u125 Z3134 125)⟩,Z4158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4226,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z1221 32),Z5603,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7054 u82 82),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3232 u61 61),(R (R Z7509 u82 82) u85 85),(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨Z386,Z4444,Z386,Z386⟩,⟨(R u96 Z1450 96),(R Z6389 u82 82),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2274 112),Z7155,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3463,(R (R Z7613 u83 83) u118 118),Z3463,Z3463⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4666,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1627 32),(R Z6765 u82 82),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2520 113),(R Z7262 u74 74),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3708,(R Z7741 u98 98),Z3708,Z3708⟩⟩,⟨⟨Z941,Z5122,Z941,Z941⟩,⟨(R Z1919 u69 69),(R Z6922 u98 98),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u50 Z2964 50),(R Z7358 u98 98),(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z4014⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4282,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5797,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2184 u74 74) u98 98) u110 110),Z7078,(R (R (R Z2184 u74 74) u98 98) u110 110),(R (R (R Z2184 u74 74) u98 98) u110 110)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7529 u82 82) u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z472,Z4498,Z472,Z472⟩,⟨(R Z1490 u61 61),(R Z6524 u89 89),(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨Z2313,(R Z7186 u74 74),Z2313,Z2313⟩,⟨Z3524,(R (R Z7644 u85 85) u98 98),Z3524,Z3524⟩⟩,⟨⟨Z693,Z4722,Z693,Z693⟩,⟨(R u96 Z1650 96),(R Z6802 u82 82),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u125 (R u113 Z2718 113) 125),(R Z7293 u82 82),(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩,⟨Z3821,Z7780,Z3821,Z3821⟩⟩,⟨⟨Z1044,Z5163,Z1044,Z1044⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R Z6955 u82 82),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨Z3009,(R (R Z7401 u82 82) u98 98),Z3009,Z3009⟩,Z4068⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4342,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1360,(R (R Z6178 u74 74) u82 82),Z1360,Z1360⟩,⟨Z2211,(R (R Z7102 u83 83) u118 118),Z2211,Z2211⟩,⟨Z3339,(R (R Z7557 u82 82) u118 118),Z3339,Z3339⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4554,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1547 96),(R Z6636 u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2362 48),(R (R (R Z7216 u74 74) u83 83) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3596,(R (R Z7679 u85 85) u118 118),Z3596,Z3596⟩⟩,⟨⟨Z745,Z4904,Z745,Z745⟩,⟨(R u50 Z1728 50),(R Z6841 u98 98),(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7316 u82 82),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3860⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5253,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2016,(R Z6980 u85 85),Z2016,Z2016⟩,⟨Z3075,(R Z7435 u89 89),Z3075,Z3075⟩,Z4122⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4398,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z6310 u98 98),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R Z2238 u111 111),(R Z7124 u89 89),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3432,(R (R Z7585 u83 83) u89 89),Z3432,Z3432⟩⟩,⟨⟨Z591,Z4610,Z591,Z591⟩,⟨(R u32 Z1578 32),(R Z6726 u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2460 48),(R (R (R Z7238 u74 74) u89 89) u98 98),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3654,(R (R Z7707 u89 89) u118 118),Z3654,Z3654⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5064,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1822,(R Z6896 u118 118),Z1822,Z1822⟩,⟨(R Z2866 u52 52),(R Z7336 u85 85),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3882⟩,⟨⟨Z1194,Z5304,Z1194,Z1194⟩,⟨(R u48 Z2047 48),(R Z7011 u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u125 Z3152 125),(R (R (R Z7490 u82 82) u83 83) u89 89),(R u125 Z3152 125),(R u125 Z3152 125)⟩,Z4170⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4186,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1200 u83 83) u85 85),Z5432,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u112 Z2064 112),(R Z7028 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u125 Z3157 125),(R (R (R Z7496 u82 82) u83 83) u118 118),(R u125 Z3157 125),(R u125 Z3157 125)⟩⟩,⟨⟨Z354,Z4408,Z354,Z354⟩,⟨(R u32 Z1420 32),(R (R Z6354 u82 82) u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2247 48),(R (R Z7132 u98 98) u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3445,(R (R Z7593 u83 83) u98 98),Z3445,Z3445⟩⟩,⟨⟨(R Z612 u74 74),Z4628,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1599 96),(R Z6736 u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2471 48),(R (R Z7245 u74 74) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3666,(R Z7715 u89 89),Z3666,Z3666⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5069,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u116 Z1852 116),(R (R Z6903 u74 74) u82 82),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2921 113),(R Z7344 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3974⟩⟩,⟨⟨⟨Z141,Z4238,Z141,Z141⟩,⟨(R u96 Z1238 96),Z5690,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2134,Z7059,Z2134,Z2134⟩,⟨(R u125 Z3248 125),(R (R Z7515 u82 82) u89 89),(R u125 Z3248 125),(R u125 Z3248 125)⟩⟩,⟨⟨Z398,Z4458,Z398,Z398⟩,⟨(R u96 Z1458 96),(R Z6433 u83 83),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2285 112),Z7168,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3500,(R (R Z7624 u83 83) u118 118),Z3500,Z3500⟩⟩,⟨⟨Z660,Z4682,Z660,Z660⟩,⟨(R u32 Z1633 32),Z6771,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7270 u74 74),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3737,(R Z7751 u98 98),Z3737,Z3737⟩⟩,⟨⟨Z989,Z5140,Z989,Z989⟩,⟨Z1930,(R Z6934 u85 85),Z1930,Z1930⟩,⟨Z2985,Z7367,Z2985,Z2985⟩,Z4030⟩⟩,⟨⟨⟨Z261,Z4298,Z261,Z261⟩,⟨Z1315,(R Z6035 u74 74),Z1315,Z1315⟩,⟨Z2191,(R (R Z7085 u82 82) u98 98),Z2191,Z2191⟩,⟨Z3321,(R Z7536 u82 82),Z3321,Z3321⟩⟩,⟨⟨Z478,Z4518,Z478,Z478⟩,⟨(R u32 Z1520 32),(R (R Z6552 u98 98) u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2339,(R (R (R Z7202 u74 74) u82 82) u83 83),Z2339,Z2339⟩,⟨Z3555,(R (R Z7650 u85 85) u98 98),Z3555,Z3555⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4737,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u96 Z1655 96),(R Z6816 u83 83),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2748,(R Z7302 u118 118),Z2748,Z2748⟩,⟨Z3827,(R Z7808 u118 118),Z3827,Z3827⟩⟩,⟨⟨Z1096,Z5185,Z1096,Z1096⟩,⟨Z1993,(R Z6963 u83 83),Z1993,Z1993⟩,⟨Z3032,(R (R Z7412 u83 83) u89 89),Z3032,Z3032⟩,Z4082⟩⟩,⟨⟨⟨Z308,Z4358,Z308,Z308⟩,⟨Z1374,(R Z6221 u74 74),Z1374,Z1374⟩,⟨Z2218,(R (R Z7108 u85 85) u98 98),Z2218,Z2218⟩,⟨Z3393,(R Z7564 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R Z559 u67 67),Z4570,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1558 96),(R Z6680 u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2404 48),(R (R Z7223 u74 74) u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3617,(R (R Z7689 u89 89) u98 98),Z3617,Z3617⟩⟩,⟨⟨Z762,Z4929,Z762,Z762⟩,⟨Z1765,(R Z6851 u118 118),Z1765,Z1765⟩,⟨Z2822,(R Z7323 u83 83),Z2822,Z2822⟩,Z3866⟩,⟨⟨Z1151,Z5262,Z1151,Z1151⟩,⟨(R Z2027 u111 111),(R Z6990 u89 89),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u116 Z3086 116),(R Z7446 u98 98),(R u116 Z3086 116),(R u116 Z3086 116)⟩,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4202,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1209 32),Z5492,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2071 112),(R (R Z7041 u74 74) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3180 u61 61),(R (R (R Z7501 u82 82) u85 85) u89 89),(R Z3180 u61 61),(R Z3180 u61 61)⟩⟩,⟨⟨Z375,Z4418,Z375,Z375⟩,⟨(R u32 Z1430 32),(R (R Z6362 u82 82) u98 98),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2254 48),(R Z7140 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3451,(R (R Z7600 u83 83) u118 118),Z3451,Z3451⟩⟩,⟨⟨Z618,Z4642,Z618,Z618⟩,⟨(R u96 Z1603 96),(R (R Z6752 u74 74) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2485 112),(R (R (R Z7252 u74 74) u98 98) u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3684,(R Z7727 u89 89),Z3684,Z3684⟩⟩,⟨⟨Z897,Z5083,Z897,Z897⟩,⟨(R u116 Z1864 116),(R (R Z6907 u74 74) u98 98),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2933 113),(R Z7349 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3990⟩⟩,⟨⟨⟨Z159,Z4254,Z159,Z159⟩,⟨(R u96 Z1245 96),Z5727,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2145,Z7066,Z2145,Z2145⟩,⟨(R Z3262 u111 111),(R (R Z7520 u82 82) u89 89),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z404,Z4474,Z404,Z404⟩,⟨Z1472,(R (R Z6456 u85 85) u98 98),Z1472,Z1472⟩,⟨Z2295,(R (R Z7176 u74 74) u85 85),Z2295,Z2295⟩,⟨Z3506,(R Z7630 u83 83),Z3506,Z3506⟩⟩,⟨⟨(R Z669 u69 69),Z4694,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1643 96),(R (R Z6793 u82 82) u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u116 Z2672 116),(R Z7276 u74 74),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3759,(R (R Z7761 u98 98) u118 118),Z3759,Z3759⟩⟩,⟨⟨Z995,Z5144,Z995,Z995⟩,⟨Z1941,(R (R Z6947 u82 82) u85 85),Z1941,Z1941⟩,⟨(R Z2994 u114 114),Z7380,(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4046⟩⟩,⟨⟨⟨Z267,Z4314,Z267,Z267⟩,⟨Z1329,(R Z6127 u89 89),Z1329,Z1329⟩,⟨Z2203,(R Z7091 u82 82),Z2203,Z2203⟩,⟨Z3325,(R Z7542 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z512,Z4532,Z512,Z512⟩,⟨(R u32 Z1530 32),(R Z6564 u98 98),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2349 48),(R (R Z7206 u74 74) u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3561,(R Z7658 u85 85),Z3561,Z3561⟩⟩,⟨⟨Z724,Z4757,Z724,Z724⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6827 u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2754,(R (R Z7308 u82 82) u85 85),Z2754,Z2754⟩,⟨Z3831,Z7828,Z3831,Z3831⟩⟩,⟨⟨Z1102,Z5211,Z1102,Z1102⟩,⟨Z2004,(R (R Z6971 u85 85) u89 89),Z2004,Z2004⟩,⟨(R Z3046 u115 115),(R Z7421 u83 83),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4096⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4374,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1383,(R Z6274 u118 118),Z1383,Z1383⟩,⟨Z2225,(R Z7114 u85 85),Z2225,Z2225⟩,⟨Z3399,(R (R (R Z7573 u83 83) u85 85) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R Z564 u67 67),Z4586,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1570,(R Z6717 u82 82),Z1570,Z1570⟩,⟨(R u48 Z2408 48),(R (R (R Z7228 u74 74) u85 85) u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3639,(R (R Z7694 u89 89) u98 98),Z3639,Z3639⟩⟩,⟨⟨(R Z772 u111 111),Z4971,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6886,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R Z2834 u115 115),(R Z7328 u83 83),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3875⟩,⟨⟨Z1161,Z5266,Z1161,Z1161⟩,⟨(R u48 Z2032 48),(R (R Z6996 u98 98) u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u116 Z3098 116),(R Z7451 u98 98),(R u116 Z3098 116),(R u116 Z3098 116)⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4214,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u32 Z1216 32),Z5537,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2079,(R Z7049 u74 74),Z2079,Z2079⟩,⟨(R u125 Z3191 125),(R (R Z7505 u82 82) u85 85),(R u125 Z3191 125),(R u125 Z3191 125)⟩⟩,⟨⟨Z380,Z4434,Z380,Z380⟩,⟨(R u96 Z1444 96),(R Z6371 u82 82),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2261 48),(R Z7147 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3456,(R (R Z7607 u83 83) u118 118),Z3456,Z3456⟩⟩,⟨⟨Z634,Z4654,Z634,Z634⟩,⟨(R u96 Z1607 96),(R Z6760 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2517 113),(R Z7257 u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3704,(R (R Z7736 u98 98) u118 118),Z3704,Z3704⟩⟩,⟨⟨(R u50 Z902 50),Z5104,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6913 u74 74),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2959,(R Z7354 u98 98),Z2959,Z2959⟩,Z4002⟩⟩,⟨⟨⟨Z184,Z4270,Z184,Z184⟩,⟨(R (R Z1275 u9 9) u17 17),Z5744,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2162,(R Z7072 u98 98),Z2162,Z2162⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7526 u82 82) u98 98) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u65 Z450 65),Z4490,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1483,(R Z6500 u89 89),Z1483,Z1483⟩,⟨Z2306,(R Z7181 u74 74),Z2306,Z2306⟩,⟨Z3519,(R (R Z7639 u85 85) u89 89),Z3519,Z3519⟩⟩,⟨⟨Z678,Z4710,Z678,Z678⟩,⟨(R u96 Z1647 96),(R Z6797 u82 82),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z7287 u74 74),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3763,Z7773,Z3763,Z3763⟩⟩,⟨⟨(R u116 Z1034 116),Z5152,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z1972 u98 98) u110 110),(R Z6951 u82 82),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨Z2999,Z7393,Z2999,Z2999⟩,Z4062⟩⟩,⟨⟨⟨Z289,Z4330,Z289,Z289⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z6158,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2207,(R (R Z7097 u83 83) u98 98),Z2207,Z2207⟩,⟨Z3333,(R Z7548 u82 82),Z3333,Z3333⟩⟩,⟨⟨Z531,Z4542,Z531,Z531⟩,⟨(R u32 Z1534 32),Z6602,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2359 48),(R (R Z7211 u74 74) u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3589,(R Z7670 u85 85),Z3589,Z3589⟩⟩,⟨⟨Z738,Z4779,Z738,Z738⟩,⟨Z1725,(R Z6836 u89 89),Z1725,Z1725⟩,⟨Z2797,(R Z7312 u82 82),Z2797,Z2797⟩,Z3856⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5230,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2010,(R Z6975 u85 85),Z2010,Z2010⟩,⟨Z3052,(R Z7427 u85 85),Z3052,Z3052⟩,Z4110⟩⟩,⟨⟨⟨Z336,Z4390,Z336,Z336⟩,⟨(R (R Z1408 u83 83) u89 89),Z6287,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2235,(R Z7119 u89 89),Z2235,Z2235⟩,⟨Z3427,(R (R Z7580 u83 83) u89 89),Z3427,Z3427⟩⟩,⟨⟨Z587,Z4598,Z587,Z587⟩,⟨(R u32 Z1575 32),(R Z6721 u98 98),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2456 48),(R (R Z7234 u74 74) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3649,(R Z7701 u89 89),Z3649,Z3649⟩⟩,⟨⟨Z777,Z5060,Z777,Z777⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6890 u89 89),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2840,(R (R Z7333 u85 85) u98 98),Z2840,Z2840⟩,Z3879⟩,⟨⟨Z1172,Z5293,Z1172,Z1172⟩,⟨(R u48 Z2041 48),(R Z7004 u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u125 Z3135 125),(R Z7479 u118 118),(R u125 Z3135 125),(R u125 Z3135 125)⟩,Z4162⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4230,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 Z1229 96),Z5606,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7055 u83 83),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z3233 u61 61),(R (R Z7510 u82 82) u85 85),(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨Z389,Z4446,Z389,Z389⟩,⟨(R u96 Z1451 96),(R Z6391 u82 82),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2275 112),Z7156,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3464,(R Z7614 u83 83),Z3464,Z3464⟩⟩,⟨⟨Z645,Z4670,Z645,Z645⟩,⟨(R u32 Z1628 32),(R Z6766 u83 83),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z7263 u74 74),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3716,(R (R Z7743 u98 98) u118 118),Z3716,Z3716⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5127,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R Z1920 u69 69),Z6923,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2965,(R Z7359 u98 98),Z2965,Z2965⟩,Z4018⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4286,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1307,Z5800,Z1307,Z1307⟩,⟨(R (R Z2185 u74 74) u110 110),Z7079,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7531 u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z473,Z4502,Z473,Z473⟩,⟨(R u125 Z1502 125),(R Z6525 u89 89),(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R Z2316 u61 61),(R (R Z7188 u74 74) u82 82),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3525,(R (R Z7645 u85 85) u98 98),Z3525,Z3525⟩⟩,⟨⟨Z694,Z4726,Z694,Z694⟩,⟨(R u96 Z1651 96),(R Z6803 u82 82),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2719 113),(R Z7294 u83 83),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3823,(R Z7787 u118 118),Z3823,Z3823⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5173,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1977,(R Z6956 u82 82),Z1977,Z1977⟩,⟨Z3018,(R Z7403 u82 82),Z3018,Z3018⟩,Z4070⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4344,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1362,(R (R Z6180 u74 74) u82 82),Z1362,Z1362⟩,⟨Z2212,(R Z7103 u83 83),Z2212,Z2212⟩,⟨Z3384,(R (R Z7558 u82 82) u118 118),Z3384,Z3384⟩⟩,⟨⟨Z544,Z4556,Z544,Z544⟩,⟨(R u96 Z1548 96),Z6641,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z7217 u74 74) u83 83) u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3613,(R (R Z7680 u85 85) u118 118),Z3613,Z3613⟩⟩,⟨⟨Z747,Z4910,Z747,Z747⟩,⟨(R u50 Z1729 50),(R (R Z6843 u98 98) u118 118),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7317 u82 82),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3861⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5258,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2019,(R (R Z6982 u89 89) u98 98),Z2019,Z2019⟩,⟨(R Z3077 u52 52),(R Z7441 u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z4124⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4400,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1413,Z6315,Z1413,Z1413⟩,⟨(R Z2240 u111 111),(R Z7125 u89 89),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3433,(R (R Z7586 u83 83) u89 89),Z3433,Z3433⟩⟩,⟨⟨Z599,Z4614,Z599,Z599⟩,⟨(R u32 Z1579 32),Z6727,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2461 48),(R (R Z7239 u74 74) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3656,(R Z7708 u89 89),Z3656,Z3656⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5065,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1843 u52 52),Z6897,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2872 116),(R (R Z7338 u85 85) u118 118),(R u116 Z2872 116),(R u116 Z2872 116)⟩,Z3883⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5305,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2048 48),Z7012,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u125 Z3153 125),(R (R (R Z7491 u82 82) u83 83) u98 98),(R u125 Z3153 125),(R u125 Z3153 125)⟩,Z4172⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33608 ok33608)
